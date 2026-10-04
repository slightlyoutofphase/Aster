/**
 * @file CacheManager.ts
 * @module asterc.driver.cache
 *
 * Evaluates SRI/AMU hashes and caches individual query results.
 *
 * Per §18.5 of the AsterToCTranspilerImplementationMasterPlan, the `.amu`
 * binary format is the persistent, disk-backed cache of the Query Database
 * itself. The `CacheManager` owns:
 *  - The on-disk `.aster-cache/<package_hash>/` directory containing `.amu`
 *    files for each compiled package, plus the compiler build stamp sidecar
 *    that records which compiler generation produced them.
 *  - The in-memory record of query demand edges (§18.5.1), which the
 *    `AmuWriter` serializes into AMU Section 6 for fine-grained incremental
 *    invalidation across cold CLI boots.
 *  - The reconstructed reverse-dependency DAG loaded from AMU Section 6 on
 *    cold boot (§18.5.1), used by {@link CacheManager.invalidateBySignatureChange}.
 *  - The Merkle-style Package Identity Hash computation (§14.6.5), used by
 *    Phase 1's `SriValidator`.
 *  - The Taint Barrier check (§14.10): before serializing any module to
 *    `.amu`, the manager queries the {@link DiagnosticEngine}'s Taint Registry
 *    to guarantee that poisoned in-memory structures are never written to disk.
 *  - Query-interception counters for diagnostics (§18.5).
 *
 * Executable linkage uses only partitioned Spec §14.3.1 Canonical IDs.
 * Cold-boot and same-process AMU readers are treated identically; there is
 * no session-DefId or TypeInterner-portability exception path.
 */

import { createHash } from "node:crypto";
import {
  mkdirSync,
  readFileSync,
  writeFileSync,
  existsSync,
  readdirSync,
  statSync,
  renameSync,
  unlinkSync,
} from "node:fs";
import { join } from "node:path";
import type { DiagnosticEngine } from "./DiagnosticEngine";
import { writeAmuBuffer } from "../amu/AmuWriter";
import { AmuReader } from "../amu/AmuReader";
import type { MirModule } from "../mir/MirNodes";
import {
  AMU_CURRENT_VERSION,
  AMU_IR_BLOCK_SENTINEL,
  AMU_MAGIC,
  type AmuConformanceEntry,
  type AmuExportEntry,
  type AmuQueryEdge,
} from "../amu/AmuFormat";
import type { ModuleId } from "../common/Symbol";
import { COMPILER_STAMP_SIDECAR_FILENAME, compilerBuildStamp } from "../common/CompilerBuildStamp";
import { ok, err, notFound, type Result, type NotFound, type LookupResult } from "../common/Result";

/**
 * A recorded query demand edge: `caller -> demanded`.
 *
 * Per §18.5.1, when `ctx.demand("signature_of", B)` is called from within the
 * execution of `typecheck_body(A)`, the manager records a directed edge
 * `A -> depends_on -> B`. These edges are serialized into AMU Section 6.
 *
 * Per Master Plan §18.5, the edge also records the
 * `queryKind` so that IR-only Section 5 changes can limit invalidation
 * to IR-body dependents (`mir_of` / `ctfe_eval` / `monomorphize`)
 * without forcing `signature_of` dependents to re-run (Master Plan §18.5).
 */
export interface DemandEdge {
  /** The caller canonical ID. */
  readonly caller: number;
  /** The demanded canonical ID. */
  readonly demanded: number;
  /**
   * The query kind that created this edge (e.g. "signature_of",
   * "mir_of", "ctfe_eval", "monomorphize"). Used to
   * distinguish signature-only dependents from IR-body dependents
   * during incremental invalidation (Master Plan §18.5).
   */
  readonly queryKind: string;
}

/**
 * The result of an AMU cache read.
 */
export interface AmuCacheResult {
  /** The loaded {@link AmuReader}, or `null` if no valid cache existed. */
  readonly reader: AmuReader | null;
  /** Whether the cache was a hit (a valid `.amu` existed and parsed). */
  readonly hit: boolean;
}

/**
 * Failure reason when {@link CacheManager.getReaderForPackage} cannot supply
 * a validated {@link AmuReader}.
 */
export type AmuReaderLookupError = "missing" | "invalid_header";

/**
 * Kind of query interception counted for §18.5 diagnostics.
 */
export type InterceptKind = "resolve" | "signature" | "mir" | "mono";

/**
 * Snapshot of query-interception counters maintained by {@link CacheManager}.
 */
export interface InterceptCounts {
  /** Number of `resolve_module` intercepts served from AMU. */
  readonly resolve: number;
  /** Number of `signature_of` intercepts served from AMU. */
  readonly signature: number;
  /** Number of `mir_of` intercepts served from AMU. */
  readonly mir: number;
  /** Number of `monomorphize` intercepts served from AMU. */
  readonly mono: number;
}

/**
 * Mask used to compare Package Identity Hash / `moduleHash` values as low
 * 64-bit unsigned integers (§18.2 Section 0).
 */
const HASH_LOW64_MASK: bigint = 0xffff_ffff_ffff_ffffn;

/**
 * The cache manager: owns the disk AMU cache, demand-edge recording, reverse
 * DAG reconstruction, and Merkle hash computation.
 */
/**
 * Result of writing one package `.amu` (Master Plan §18.5 / §14.10).
 *
 * `written` and `unchanged` are successful outcomes. `unchanged` means
 * the bytes already on disk are the bytes this compile produced.
 * `blocked` means the taint barrier refused the write. `failed` means
 * the temp-file rename did not land; that is not a cache hit.
 */
export type AmuWriteOutcome =
  | { readonly status: "written" }
  | { readonly status: "unchanged" }
  | { readonly status: "blocked" }
  | { readonly status: "failed" };

export class CacheManager {
  /** The root directory for the on-disk AMU cache (default `.aster-cache`). */
  private readonly cacheRoot: string;
  /** The diagnostic engine, consulted for the Taint Barrier. */
  private readonly diagnostics: DiagnosticEngine;
  /** In-memory recorded demand edges (§18.5.1). */
  private readonly edges: DemandEdge[] = [];
  /**
   * Dedupe set for the forward Section 6 edge list, keyed
   * `caller|demanded|queryKind` (the reverse dep map dedupes internally).
   */
  private readonly seenForwardEdges: Set<string> = new Set();
  /** In-memory AMU readers keyed by module ID, for hot access. */
  private readonly hotReaders: Map<number, AmuReader> = new Map();
  /**
   * In-memory AMU readers keyed by the hex package-hash path segment
   * (`0x` + 16 hex digits of the low-64-bit AMU identity).
   */
  private readonly hotReadersByHash: Map<string, AmuReader> = new Map();
  /**
   * Reverse-dependency DAG reconstructed from AMU Section 6 (§18.5.1):
   * `demandedCanonicalId -> Array<{ caller, queryKind }>`.
   * Edges include the query kind so that
   * `invalidateByIrChange` can skip signature-only edges.
   */
  private readonly reverseDepMap: Map<
    number,
    Array<{ readonly caller: number; readonly queryKind: string }>
  > = new Map();
  /** Query-interception counters for diagnostics (§18.5). */
  private readonly intercepts: {
    resolve: number;
    signature: number;
    mir: number;
    mono: number;
  } = { resolve: 0, signature: 0, mir: 0, mono: 0 };
  /**
   * Stable package-key → last known package-hash directory key, for §14.3.2
   * structural diff when the identity hash path changes after a source edit.
   */
  private readonly packageKeyToHashKey: Map<string, string> = new Map();
  /**
   * §11.4.5 Witness UUID stamp table: hex UUID → dependent Canonical IDs that
   * monomorphized using that witness.
   */
  private readonly witnessStampDependents: Map<string, number[]> = new Map();
  /** Count of Canonical IDs invalidated via Sec6 / structural diff this session. */
  private invalidationCount: number = 0;

  /**
   * Construct a `CacheManager`.
   *
   * @param cacheRoot  - The root directory for the `.aster-cache` tree.
   * @param diagnostics - The diagnostic engine (for Taint Barrier checks).
   */
  public constructor(cacheRoot: string, diagnostics: DiagnosticEngine) {
    this.cacheRoot = cacheRoot;
    this.diagnostics = diagnostics;
  }

  /**
   * Record a demand edge `caller -> demanded` with a query kind (§18.5.1).
   *
   * Called by the {@link Driver}'s `QueryContext` whenever a query demands
   * another query. The recorded edges are serialized into AMU Section 6 by the
   * `AmuWriter` so that cold-boot incremental invalidation can reconstruct the
   * reverse-dependency DAG.
   *
   * Per Master Plan §18.5, the `queryKind` enables
   * `invalidateByIrChange` to restrict invalidation to IR-body dependents
   * only, leaving signature-only dependents untouched on IR-only changes.
   *
   * @param caller    - The caller canonical ID.
   * @param demanded  - The demanded canonical ID.
   * @param queryKind - The name of the demanded query (e.g. "signature_of",
   *                    "mir_of", "ctfe_eval", "monomorphize").
   */
  public recordDemandEdge(caller: number, demanded: number, queryKind: string = ""): void {
    // Dedupe the forward edge: `evaluate` records on every demand, and a
    // memo hit re-demands the same (caller, demanded, kind) triple many
    // times. Section 6 wants each edge once — the reverse map below was
    // already deduped, the serialized forward list was not.
    const edgeKey: string = `${caller}|${demanded}|${queryKind}`;
    if (!this.seenForwardEdges.has(edgeKey)) {
      this.seenForwardEdges.add(edgeKey);
      this.edges.push({ caller, demanded, queryKind });
    }
    // Also populate the reverse dep map so invalidateByIrChange
    // can query both in-session and cold-boot edges uniformly.
    this.addReverseEdge(demanded, caller, queryKind);
  }

  /**
   * All recorded demand edges (for AMU Section 6 serialization).
   *
   * @returns A snapshot of the recorded edges.
   */
  public get demandEdges(): readonly DemandEdge[] {
    return this.edges;
  }

  /**
   * Return the demand edges as {@link AmuQueryEdge} records ready for
   * serialization into AMU Section 6.
   *
   * @returns The query-edge records.
   */
  public toAmuQueryEdges(): readonly AmuQueryEdge[] {
    return this.edges.map((e) => ({
      callerCanonicalId: e.caller,
      demandedCanonicalId: e.demanded,
    }));
  }

  /**
   * Compute the Merkle-style Package Identity Hash (§14.6.5).
   *
   * The hash is a deterministic SHA-256 over:
   *  - The structural byte representation of the `package.manifest` (with the
   *    `hash` field's own value excluded).
   *  - The canonically alphabetically-sorted filesystem paths of all `.aster`
   *    files enclosed by the `modules` Namespace Firewall boundary.
   *  - The exact UTF-8 byte contents of those files, in sorted-path order.
   *
   * @param manifestBytes - The structural bytes of the manifest (hash field
   *                        excluded).
   * @param files          - A map from canonical path to UTF-8 file bytes.
   * @returns The 64-bit Package Identity Hash (the low 64 bits of the SHA-256
   *          digest), as a `bigint`.
   */
  public computePackageIdentityHash(
    manifestBytes: Uint8Array,
    files: ReadonlyMap<string, Uint8Array>,
  ): bigint {
    const sortedPaths: string[] = Array.from(files.keys()).sort();
    const hasher = createHash("sha256");
    hasher.update(manifestBytes);
    for (const p of sortedPaths) {
      hasher.update(p, "utf8");
      hasher.update("\u0000");
      const contents: Uint8Array | undefined = files.get(p);
      if (contents !== undefined) {
        hasher.update(contents);
      }
      hasher.update("\u0000");
    }
    const digest: Buffer = hasher.digest();
    // Take the low 64 bits of the SHA-256 digest as the Package Identity Hash.
    return digest.readBigUInt64LE(digest.length - 8);
  }

  /**
   * Public path helper: absolute/relative path to `module.amu` for a package.
   *
   * @param packageHash - The package identity hash.
   * @returns The path `.aster-cache/0x…/module.amu` under {@link cacheRoot}.
   */
  public amuPathFor(packageHash: bigint): string {
    return join(this.cacheRoot, this.hashKey(packageHash), "module.amu");
  }

  /**
   * Locate the on-disk `module.amu` a lookup for this package hash would
   * consume (canonical low-64 directory first, then same-low-64 siblings),
   * generation-stamped like every other disk lookup.
   *
   * Exposed for the §18.5 item 5 artifact manifest: the reuse validation
   * hashes the exact bytes the interceptor would serve, so the manifest's
   * recorded AMU hash proves content identity of the resolve output.
   *
   * @param packageHash - The package identity hash.
   * @returns `ok(path)` when a current-generation `module.amu` exists;
   *          `notFound` otherwise.
   */
  public amuFileForHash(packageHash: bigint): LookupResult<string> {
    return this.findAmuFileForHash(packageHash);
  }

  /**
   * The canonical cache-directory key for a package hash (the low-64-bit
   * `0x…` form used for `.aster-cache` directories).
   *
   * Exposed so the §18.5 item 5 artifact manifest keys its package
   * entries with the exact same identity the AMU cache uses.
   *
   * @param packageHash - The package identity hash.
   * @returns The cache key string.
   */
  public cacheKeyFor(packageHash: bigint): string {
    return this.hashKey(packageHash);
  }

  /**
   * Write a compiled module's {@link MirModule} to the on-disk AMU cache,
   * subject to the Taint Barrier (§14.10).
   *
   * Per Spec §14.10: "Before the CacheManager invokes AmuWriter, it MUST
   * explicitly query the DiagnosticEngine's Taint Registry. If the target
   * ModuleId is flagged as Tainted... the serialization is strictly aborted."
   *
   * The Taint Barrier is a **single cohesive system** (§14.2 / §14.10)
   * with TWO conjunctive gates, both of which ALWAYS run:
   *
   *  1. File-level check (`anyFileDirty`): the package's own source
   *     files produced no error diagnostics. Robust to cross-module
   *     diagnostic attribution drift in the `Diagnostic.module` field.
   *  2. Module-level check (`isTainted`): the module itself is not
   *     tainted, including DEPENDENCY taint — `propagateTaint()`
   *     marks every module of a package whose dependency failed
   *     (§14.10 item 3: "because it, or one of its dependencies,
   *     generated an error-level diagnostic"). A module whose own
   *     files are clean can still be structurally poisoned by a
   *     failed dependency, so this gate is NOT skipped when file IDs
   *     are present: skipping it let dependency-tainted modules
   *     serialize AMUs that "look valid" on the next run.
   *
   * @param moduleId   - The module being written.
   * @param module     - The compiled MIR module.
   * @param packageHash - The package identity hash (determines the cache path).
   * @param sourceFileIds - The FileIds of the package's modules' source files,
   *                        used for the file-level taint check.
   * @returns Which of the four outcomes occurred. `unchanged` is a stable
   *          cache hit. `failed` is a rename that did not land and is not
   *          a hit. `blocked` is the taint barrier.
   */
  public writeAmu(
    moduleId: ModuleId,
    module: MirModule,
    packageHash: bigint,
    sourceFileIds: readonly number[] = [],
  ): AmuWriteOutcome {
    // Single cohesive Taint Barrier (§14.2 / §14.10) — both gates are
    // conjunctive and unconditional:
    // Gate 1: file-level check (robust to attribution drift).
    if (sourceFileIds.length > 0 && this.diagnostics.taintRegistry.anyFileDirty(sourceFileIds)) {
      return { status: "blocked" };
    }
    // Gate 2: module-level check, including dependency taint propagated
    // by `propagateTaint()` (§14.10 item 3). Never skipped.
    if (this.diagnostics.taintRegistry.isTainted(moduleId)) {
      return { status: "blocked" };
    }
    const key: string = this.hashKey(packageHash);
    const dir: string = join(this.cacheRoot, key);
    mkdirSync(dir, { recursive: true });
    const path: string = join(dir, "module.amu");
    const bytes: Buffer = writeAmuBuffer(module);
    // Do not rewrite identical bytes. Compare the newly
    // assembled content with the existing on-disk AMU. If the bytes
    // are identical, the AMU is a stable cache artifact and there is
    // no need to perform temp-write + rename. This avoids unnecessary
    // disk I/O and ensures the AMU is treated as a stable cache
    // artifact keyed by package hash (§18.5 / §14.10).
    if (existsSync(path)) {
      try {
        const existingBytes: Buffer = readFileSync(path);
        if (existingBytes.length === bytes.length && existingBytes.equals(bytes)) {
          // Content is identical — register the reader but skip the write.
          const reader: AmuReader = new AmuReader(new Uint8Array(bytes));
          this.hotReaders.set(moduleId, reader);
          this.hotReadersByHash.set(key, reader);
          // Refresh the generation stamp even on the skip path: the bytes
          // were just produced by the running compiler, so the on-disk
          // artifact is current regardless of which generation left it.
          this.writeGenerationStamp(dir);
          return { status: "unchanged" };
        }
      } catch (readErr: unknown) {
        // Read failed (file may be corrupt or locked) — proceed to write.
        void readErr;
      }
    }
    const tmpPath: string = join(dir, `module.amu.tmp.${process.pid}.${Date.now()}`);
    // §14.10 Successful Emission: write atomically (temp file + rename).
    writeFileSync(tmpPath, bytes);
    try {
      renameSync(tmpPath, path);
    } catch (renameErr: unknown) {
      // Windows may leave a stale destination; remove then retry rename.
      void renameErr;
      try {
        unlinkSync(path);
      } catch (unlinkErr: unknown) {
        // Destination may already be absent; proceed to retry rename.
        void unlinkErr;
      }
      try {
        renameSync(tmpPath, path);
      } catch (retryErr: unknown) {
        // A persistent host failure must not escape writeAmu as an
        // exception. A failed rename is not a stable cache hit: drop any
        // reader that still points at the previous bytes.
        void retryErr;
        try {
          unlinkSync(tmpPath);
        } catch (cleanupErr: unknown) {
          void cleanupErr;
        }
        this.hotReaders.delete(moduleId);
        this.hotReadersByHash.delete(key);
        return { status: "failed" };
      }
    }
    // Mark the directory with the running compiler's generation stamp now
    // that the AMU content is durably in place.
    this.writeGenerationStamp(dir);
    const reader: AmuReader = new AmuReader(new Uint8Array(bytes));
    this.hotReaders.set(moduleId, reader);
    this.hotReadersByHash.set(key, reader);
    return { status: "written" };
  }

  /**
   * Remember the package-hash directory key for a stable package identity
   * string (name or path) so §14.3.2 can locate the previous AMU after a
   * source edit changes the identity hash.
   *
   * @param packageKey - Stable package name/path.
   * @param packageHash - Current package identity hash.
   */
  public rememberPackageKey(packageKey: string, packageHash: bigint): void {
    this.packageKeyToHashKey.set(packageKey, this.hashKey(packageHash));
  }

  /**
   * Load the previous AMU for a package key (if any) from the last remembered
   * hash directory or by scanning the cache for a matching moduleHash. The
   * remembered directory is accepted only when it carries the running
   * compiler's build stamp; a foreign-generation artifact is reported as
   * `notFound` so downstream diffing treats the package as freshly built.
   *
   * @param packageKey - Stable package name/path.
   * @returns A `LookupResult` of the previous reader; `notFound` if no prior
   *   AMU exists for this package key.
   */
  public getPreviousReaderForPackageKey(packageKey: string): LookupResult<AmuReader> {
    const prevKey: string | undefined = this.packageKeyToHashKey.get(packageKey);
    if (prevKey !== undefined) {
      const hot: AmuReader | undefined = this.hotReadersByHash.get(prevKey);
      if (hot !== undefined) {
        return ok<AmuReader, NotFound>(hot);
      }
      const dir: string = join(this.cacheRoot, prevKey);
      const path: string = join(dir, "module.amu");
      if (existsSync(path) && this.isCurrentGenerationDir(dir)) {
        return ok<AmuReader, NotFound>(new AmuReader(new Uint8Array(readFileSync(path))));
      }
    }
    return notFound<AmuReader>();
  }

  /**
   * Record that a downstream Canonical ID stamped/used a Witness UUID
   * (§11.4.5).
   *
   * @param witnessUuid - The 16-byte UUID.
   * @param dependentCanonicalId - The downstream item that depended on it.
   */
  public recordWitnessStamp(witnessUuid: Uint8Array, dependentCanonicalId: number): void {
    const hex: string = Buffer.from(witnessUuid).toString("hex");
    let deps: number[] | undefined = this.witnessStampDependents.get(hex);
    if (deps === undefined) {
      deps = [];
      this.witnessStampDependents.set(hex, deps);
    }
    if (!deps.includes(dependentCanonicalId)) {
      deps.push(dependentCanonicalId);
    }
  }

  /**
   * Canonical IDs that stamped a given Witness UUID.
   *
   * @param witnessUuid - The 16-byte UUID.
   * @returns Dependent Canonical IDs.
   */
  public getWitnessStampDependents(witnessUuid: Uint8Array): readonly number[] {
    const hex: string = Buffer.from(witnessUuid).toString("hex");
    const deps: number[] | undefined = this.witnessStampDependents.get(hex);
    return deps !== undefined ? deps : [];
  }

  /**
   * Structurally diff a newly written AMU against a previous reader and return
   * Canonical IDs whose signature hashes changed (§14.3.2 Signature Diffing).
   *
   * @param previous - Previous AMU reader, or `null`.
   * @param next - Newly written AMU reader.
   * @returns Changed export Canonical IDs.
   */
  public diffSignatureHashes(previous: AmuReader | null, next: AmuReader): number[] {
    if (previous === null) {
      return [];
    }
    // Master Plan §18.4: zero-allocation production
    // path. Walk both AMUs' Section 3 export tables via the cursor API
    // (`forEachExport`) instead of materializing the full export arrays
    // (`readExports`). The `prevById` map is a per-entry lookup, not a
    // full-section materialization; it is the minimal allocation required
    // to compare two sorted sections by Canonical ID.
    const prevById: Map<number, bigint> = new Map();
    previous.forEachExport((_index: number, e: AmuExportEntry): void => {
      prevById.set(e.canonicalId, e.signatureHash);
    });
    const changed: number[] = [];
    next.forEachExport((_index: number, e: AmuExportEntry): void => {
      const prev: bigint | undefined = prevById.get(e.canonicalId);
      if (prev === undefined || prev !== e.signatureHash) {
        changed.push(e.canonicalId);
      }
    });
    return changed;
  }

  /**
   * Diff executable Section 5 MIR body hashes independently of signature
   * hashes (Phase 8 item 13). A meta-body-only change returns only those
   * Canonical IDs whose Sec5 MIR payload bytes changed.
   *
   * @param previous - Previous AMU reader, or `null`.
   * @param next - Newly written AMU reader.
   * @returns Canonical IDs whose IR bodies changed.
   */
  public diffIrHashes(previous: AmuReader | null, next: AmuReader): number[] {
    if (previous === null) {
      return [];
    }
    // Master Plan §18.4: zero-allocation production
    // path. Walk the previous reader's Section 3 via `forEachExport` and
    // resolve each non-sentinel IR block via `hashIrPayloadAt` (a DataView
    // helper). Never materialize `readExports()`.
    const prevById: Map<number, bigint> = new Map();
    previous.forEachExport((_index: number, e: AmuExportEntry): void => {
      if (e.irBlockOffset === AMU_IR_BLOCK_SENTINEL) {
        return;
      }
      const hRes: LookupResult<bigint> = previous.hashIrPayloadAt(e.irBlockOffset);
      if (hRes.ok) {
        prevById.set(e.canonicalId, hRes.value);
      }
    });
    const changed: number[] = [];
    next.forEachExport((_index: number, e: AmuExportEntry): void => {
      if (e.irBlockOffset === AMU_IR_BLOCK_SENTINEL) {
        if (prevById.has(e.canonicalId)) {
          changed.push(e.canonicalId);
        }
        return;
      }
      const hRes: LookupResult<bigint> = next.hashIrPayloadAt(e.irBlockOffset);
      if (!hRes.ok) {
        return;
      }
      const h: bigint = hRes.value;
      const prev: bigint | undefined = prevById.get(e.canonicalId);
      if (prev === undefined || prev !== h) {
        changed.push(e.canonicalId);
      }
    });
    return changed;
  }

  /**
   * Invalidate only reverse dependents of IR-body Canonical IDs
   * (Phase 8 item 13). Per Master Plan §18.5,
   * IR-only Section 5 changes must NOT force downstream modules that only
   * depend on `signature_of` to re-run AST/MIR. This method restricts
   * invalidation to callers that demanded the changed canonical ID
   * via IR-body queries (`mir_of`, `ctfe_eval`, `monomorphize`,
   * `typecheck_body`), excluding signature-only dependents
   * (`signature_of` edges).
   *
   * @param changedIrCanonicalIds - Canonical IDs whose Sec5 MIR changed.
   * @returns Invalidated Canonical IDs (roots + IR-body reverse dependents).
   */
  public invalidateByIrChange(changedIrCanonicalIds: readonly number[]): number[] {
    // IR-only changes must not force downstream modules
    // that only depend on signatures to re-run AST/MIR (§18.5).
    // Only follow reverse edges whose queryKind is an IR-body query
    // (mir_of, ctfe_eval, monomorphize, typecheck_body), NOT
    // signature-only queries (signature_of).
    const IR_QUERY_KINDS: ReadonlySet<string> = new Set([
      "mir_of",
      "ctfe_eval",
      "monomorphize",
      "typecheck_body",
      "mir_of_module",
    ]);
    const invalidated: number[] = [];
    const seen: Set<number> = new Set();
    const queue: number[] = [];
    for (const id of changedIrCanonicalIds) {
      if (!seen.has(id)) {
        seen.add(id);
        queue.push(id);
      }
    }
    while (queue.length > 0) {
      const shifted: number | undefined = queue.shift();
      if (shifted === undefined) {
        break;
      }
      const current: number = shifted;
      invalidated.push(current);
      // Walk reverse edges from both in-session and cold-boot paths.
      // When the queryKind is empty (old AMU format), conservatively
      // include the edge (signature-only status is unknown).
      for (const revEdge of this.getReverseDependentsWithKind(current)) {
        if (revEdge.queryKind !== "" && !IR_QUERY_KINDS.has(revEdge.queryKind)) {
          continue;
        }
        if (!seen.has(revEdge.caller)) {
          seen.add(revEdge.caller);
          queue.push(revEdge.caller);
        }
      }
    }
    return invalidated;
  }

  /**
   * Diff IR hashes / Witness UUIDs in Section 4 (§14.3.2 Body/IR + Witness Diffing).
   *
   * @param previous - Previous AMU reader, or `null`.
   * @param next - Newly written AMU reader.
   * @returns `{ irChanged, uuidChanged }` lists of (targetTypeId, interfaceId) keys as strings.
   */
  public diffConformances(
    previous: AmuReader | null,
    next: AmuReader,
  ): { irChanged: string[]; uuidChanged: Uint8Array[] } {
    const irChanged: string[] = [];
    const uuidChanged: Uint8Array[] = [];
    if (previous === null) {
      return { irChanged, uuidChanged };
    }
    const prevMap: Map<string, { irHash: bigint; uuid: string }> = new Map();
    // Master Plan §18.4: zero-allocation production
    // path. Walk the previous reader's Section 4 via `forEachConformance`
    // instead of materializing `readConformances()`.
    previous.forEachConformance((_index: number, c: AmuConformanceEntry): void => {
      const key: string = `${c.targetTypeId}:${c.interfaceId}`;
      prevMap.set(key, {
        irHash: c.irHash,
        uuid: Buffer.from(c.witnessUuid).toString("hex"),
      });
    });
    next.forEachConformance((_index: number, c: AmuConformanceEntry): void => {
      const key: string = `${c.targetTypeId}:${c.interfaceId}`;
      const prev = prevMap.get(key);
      if (prev === undefined) {
        return;
      }
      if (prev.irHash !== c.irHash) {
        irChanged.push(key);
      }
      if (prev.uuid !== Buffer.from(c.witnessUuid).toString("hex")) {
        uuidChanged.push(c.witnessUuid);
      }
    });
    return { irChanged, uuidChanged };
  }

  /**
   * Number of Canonical IDs invalidated so far in this session.
   */
  public get invalidations(): number {
    return this.invalidationCount;
  }

  /**
   * Record that invalidation ran for `n` Canonical IDs.
   *
   * @param n - Count to add.
   */
  public addInvalidationCount(n: number): void {
    this.invalidationCount += n;
  }

  /**
   * Read a module's `.amu` from the hot cache or on-disk cache.
   *
   * Lookup order (§18.5):
   *  1. Hot reader by `moduleId`
   *  2. Hot reader by package-hash key
   *  3. Disk at {@link amuPathFor}
   *
   * Every candidate is validated: magic `AMU\0`, `version === AMU_CURRENT_VERSION`,
   * and `moduleHash` matches `packageHash` (low 64 bits). On-disk candidates
   * must additionally carry the running compiler's build stamp sidecar — an
   * AMU produced by a different compiler generation is a miss and gets
   * rebuilt. On mismatch returns `{ reader: null, hit: false }`.
   *
   * @param moduleId    - The module being read.
   * @param packageHash - The package identity hash (determines the cache path).
   * @returns An {@link AmuCacheResult}; `hit` is `true` iff a valid `.amu`
   *          existed and passed header validation.
   */
  public readAmu(moduleId: ModuleId, packageHash: bigint): AmuCacheResult {
    const key: string = this.hashKey(packageHash);

    const hotByModule: AmuReader | undefined = this.hotReaders.get(moduleId);
    if (hotByModule !== undefined) {
      if (!this.validateHeader(hotByModule, packageHash)) {
        return { reader: null, hit: false };
      }
      this.hotReadersByHash.set(key, hotByModule);
      return { reader: hotByModule, hit: true };
    }

    const hotByHash: AmuReader | undefined = this.hotReadersByHash.get(key);
    if (hotByHash !== undefined) {
      if (!this.validateHeader(hotByHash, packageHash)) {
        return { reader: null, hit: false };
      }
      this.hotReaders.set(moduleId, hotByHash);
      return { reader: hotByHash, hit: true };
    }

    const pathRes: LookupResult<string> = this.findAmuFileForHash(packageHash);
    if (!pathRes.ok) {
      return { reader: null, hit: false };
    }
    const bytes: Buffer = readFileSync(pathRes.value);
    const reader: AmuReader = new AmuReader(new Uint8Array(bytes));
    if (!this.validateHeader(reader, packageHash)) {
      return { reader: null, hit: false };
    }
    this.hotReaders.set(moduleId, reader);
    this.hotReadersByHash.set(key, reader);
    return { reader, hit: true };
  }

  /**
   * Obtain an {@link AmuReader} for a package hash from hot cache or disk,
   * with full header validation. Disk lookups accept only current-generation
   * directories (see {@link findAmuFileForHash}).
   *
   * Returns {@link Result} rather than a null sentinel, per §1.3 / §3.3.
   * Callers that want the optional-reader shape can use
   * `r.ok ? r.value : null` at the call site, or prefer {@link readAmu}.
   *
   * @param packageHash - The package identity hash.
   * @returns `ok(reader)` when a validated AMU is available; otherwise
   *          `err("missing")` or `err("invalid_header")`.
   */
  public getReaderForPackage(packageHash: bigint): Result<AmuReader, AmuReaderLookupError> {
    const key: string = this.hashKey(packageHash);
    const hot: AmuReader | undefined = this.hotReadersByHash.get(key);
    if (hot !== undefined) {
      if (!this.validateHeader(hot, packageHash)) {
        return err<AmuReaderLookupError, AmuReader>("invalid_header");
      }
      return ok<AmuReader, AmuReaderLookupError>(hot);
    }
    const pathRes: LookupResult<string> = this.findAmuFileForHash(packageHash);
    if (!pathRes.ok) {
      return err<AmuReaderLookupError, AmuReader>("missing");
    }
    const bytes: Buffer = readFileSync(pathRes.value);
    const reader: AmuReader = new AmuReader(new Uint8Array(bytes));
    if (!this.validateHeader(reader, packageHash)) {
      return err<AmuReaderLookupError, AmuReader>("invalid_header");
    }
    this.hotReadersByHash.set(key, reader);
    return ok<AmuReader, AmuReaderLookupError>(reader);
  }

  /**
   * Scan `.aster-cache` package-hash directories for `module.amu` files, validate
   * each header, read Section 6 query edges via {@link AmuReader.readQueryEdges},
   * and rebuild {@link reverseDepMap} (demanded → callers) for cold-boot
   * invalidation (§18.5.1).
   *
   * Only directories carrying the running compiler's build stamp participate:
   * reverse edges recorded by a different compiler generation do not describe
   * this generation's query behavior.
   *
   * Valid readers are also registered in {@link hotReadersByHash}.
   */
  public loadQueryDagFromCache(): void {
    this.reverseDepMap.clear();
    if (!existsSync(this.cacheRoot)) {
      return;
    }
    let entries: string[];
    try {
      entries = readdirSync(this.cacheRoot);
    } catch {
      return;
    }
    for (const entry of entries) {
      const dirPath: string = join(this.cacheRoot, entry);
      let isDir: boolean;
      try {
        isDir = statSync(dirPath).isDirectory();
      } catch {
        continue;
      }
      if (!isDir) {
        continue;
      }
      if (!entry.startsWith("0x")) {
        continue;
      }
      const amuPath: string = join(dirPath, "module.amu");
      if (!existsSync(amuPath)) {
        continue;
      }
      if (!this.isCurrentGenerationDir(dirPath)) {
        continue;
      }
      let packageHash: bigint;
      try {
        packageHash = BigInt(entry);
      } catch {
        continue;
      }
      const bytes: Buffer = readFileSync(amuPath);
      const reader: AmuReader = new AmuReader(new Uint8Array(bytes));
      if (!this.validateHeader(reader, packageHash)) {
        continue;
      }
      this.hotReadersByHash.set(this.hashKey(packageHash), reader);
      // Master Plan §18.4: zero-allocation production
      // path. Walk Section 6 via `forEachQueryEdge` instead of
      // materializing `readQueryEdges()`.
      reader.forEachQueryEdge((_index: number, edge: AmuQueryEdge): void => {
        this.addReverseEdge(edge.demandedCanonicalId, edge.callerCanonicalId);
      });
    }
  }

  /**
   * Return the reverse dependents of a canonical ID from the reconstructed DAG.
   *
   * @param canonicalId - The demanded canonical ID.
   * @returns The caller canonical IDs that demanded `canonicalId`, or an empty
   *          array if none are recorded.
   */
  public getReverseDependents(canonicalId: number): readonly number[] {
    const deps: Array<{ readonly caller: number; readonly queryKind: string }> | undefined =
      this.reverseDepMap.get(canonicalId);
    if (deps === undefined) {
      return [];
    }
    return deps.map((d) => d.caller);
  }

  /**
   * Return the reverse dependents of a canonical ID with their query kinds.
   *
   * Used by {@link invalidateByIrChange} to skip signature-only edges.
   *
   * @param canonicalId - The demanded canonical ID.
   * @returns The caller edges with query kinds, or an empty array.
   */
  public getReverseDependentsWithKind(
    canonicalId: number,
  ): ReadonlyArray<{ readonly caller: number; readonly queryKind: string }> {
    const deps: Array<{ readonly caller: number; readonly queryKind: string }> | undefined =
      this.reverseDepMap.get(canonicalId);
    if (deps === undefined) {
      return [];
    }
    return deps;
  }

  /**
   * Propagate signature-change invalidation through the reverse-dependency DAG
   * (§18.5.1).
   *
   * Performs a BFS starting from `changedCanonicalIds`, collecting every
   * transitive reverse dependent. The returned set includes the originally
   * changed IDs and all callers that transitively demanded them.
   *
   * Callers (typically the Driver) clear corresponding query memo entries for
   * each returned canonical ID.
   *
   * @param changedCanonicalIds - Canonical IDs whose signatures changed.
   * @returns All invalidated canonical IDs (changed roots plus reverse deps).
   */
  public invalidateBySignatureChange(changedCanonicalIds: readonly number[]): number[] {
    const invalidated: number[] = [];
    const seen: Set<number> = new Set();
    const queue: number[] = [];
    for (const id of changedCanonicalIds) {
      if (!seen.has(id)) {
        seen.add(id);
        queue.push(id);
      }
    }
    while (queue.length > 0) {
      const shifted: number | undefined = queue.shift();
      if (shifted === undefined) {
        break;
      }
      const current: number = shifted;
      invalidated.push(current);
      const dependents: readonly number[] = this.getReverseDependents(current);
      for (const dep of dependents) {
        if (!seen.has(dep)) {
          seen.add(dep);
          queue.push(dep);
        }
      }
    }
    return invalidated;
  }

  /**
   * Record a query interception event for diagnostics (§18.5).
   *
   * @param kind - Which query kind was served from the AMU cache.
   */
  public recordIntercept(kind: InterceptKind): void {
    this.intercepts[kind] += 1;
  }

  /**
   * Snapshot of query-interception counters.
   *
   * @returns A readonly copy of the current intercept counts.
   */
  public get interceptCounts(): InterceptCounts {
    return {
      resolve: this.intercepts.resolve,
      signature: this.intercepts.signature,
      mir: this.intercepts.mir,
      mono: this.intercepts.mono,
    };
  }

  /**
   * Prime the hot cache and reverse DAG from disk (§18.5 cold boot).
   *
   * Calls {@link loadQueryDagFromCache} and returns how many AMU readers were
   * loaded into {@link hotReadersByHash}.
   *
   * @returns The number of validated AMUs now resident in `hotReadersByHash`.
   */
  public primeFromDisk(): number {
    this.hotReadersByHash.clear();
    this.loadQueryDagFromCache();
    return this.hotReadersByHash.size;
  }

  /**
   * Clear all recorded demand edges (between independent compilations).
   */
  public clearEdges(): void {
    this.edges.length = 0;
  }

  /**
   * Format the hex path segment for a package hash.
   *
   * AMU Section 0 `module_hash` and Section 2 dependency hashes are
   * `uint64` (Spec §14.3.1 / Master Plan §18.2). Cache directories are
   * therefore keyed by the low 64 bits of the manifest SHA-256 identity
   * hash so a Foreign-Symbol remap that reads a Section 2 `U64` can
   * open the same AMU that was written from the 256-bit manifest field.
   *
   * @param packageHash - The package identity hash (64-bit or 256-bit).
   * @returns The directory name under the cache root (`0x` + 16 hex digits).
   */
  private hashKey(packageHash: bigint): string {
    const low: bigint = packageHash & HASH_LOW64_MASK;
    return `0x${low.toString(16).padStart(16, "0")}`;
  }

  /**
   * Locate `module.amu` for a package identity on disk.
   *
   * Prefers the canonical low-64-bit directory from {@link hashKey}. If
   * that path is absent, scans sibling `0x…` directories whose names
   * match the same low 64 bits (full 256-bit manifest hashes used as
   * directory names still identify the AMU required by Section 2).
   *
   * Both the canonical directory and every scanned sibling must carry the
   * running compiler's build stamp: an identity-hash match from a different
   * compiler generation is a stale artifact by definition and is skipped,
   * so the caller rebuilds instead of linking pre-generation code.
   *
   * @param packageHash - Package identity hash (64-bit or 256-bit).
   * @returns `ok(path)` when a current-generation `module.amu` exists;
   *          `notFound` otherwise.
   */
  private findAmuFileForHash(packageHash: bigint): LookupResult<string> {
    const canonicalDir: string = join(this.cacheRoot, this.hashKey(packageHash));
    const canonical: string = join(canonicalDir, "module.amu");
    if (existsSync(canonical) && this.isCurrentGenerationDir(canonicalDir)) {
      return ok<string, NotFound>(canonical);
    }
    if (!existsSync(this.cacheRoot)) {
      return notFound<string>();
    }
    const want: bigint = packageHash & HASH_LOW64_MASK;
    let entries: string[];
    try {
      entries = readdirSync(this.cacheRoot);
    } catch {
      return notFound<string>();
    }
    for (const entry of entries) {
      if (!entry.startsWith("0x")) {
        continue;
      }
      let dirHash: bigint;
      try {
        dirHash = BigInt(entry);
      } catch {
        continue;
      }
      if ((dirHash & HASH_LOW64_MASK) !== want) {
        continue;
      }
      const candidateDir: string = join(this.cacheRoot, entry);
      const candidate: string = join(candidateDir, "module.amu");
      if (existsSync(candidate) && this.isCurrentGenerationDir(candidateDir)) {
        return ok<string, NotFound>(candidate);
      }
    }
    return notFound<string>();
  }

  /**
   * Record the running compiler's build stamp in `dir` as the generation
   * marker of the `module.amu` it contains.
   *
   * Called after every successful AMU materialization. A failed stamp write
   * is deliberately swallowed: the generation gate is fail-closed, so a
   * missing marker can only cost one rebuild on a subsequent lookup — it
   * can never cause a stale hit.
   *
   * @param dir - Cache directory that owns the freshly written `module.amu`.
   */
  private writeGenerationStamp(dir: string): void {
    try {
      writeFileSync(join(dir, COMPILER_STAMP_SIDECAR_FILENAME), compilerBuildStamp(), "utf8");
    } catch (writeErr: unknown) {
      void writeErr;
    }
  }

  /**
   * Whether `dir` carries the running compiler's build stamp, i.e. whether
   * its `module.amu` was produced by this compiler generation. Any read
   * failure counts as a mismatch (fail-closed): unmarked directories are
   * artifacts of an earlier compiler generation and must be rebuilt.
   *
   * @param dir - Cache directory to check.
   * @returns `true` iff the stamp sidecar exists and equals the current
   *          compiler build stamp.
   */
  private isCurrentGenerationDir(dir: string): boolean {
    let bytes: Buffer;
    try {
      bytes = readFileSync(join(dir, COMPILER_STAMP_SIDECAR_FILENAME));
    } catch {
      return false;
    }
    return bytes.toString("utf8") === compilerBuildStamp();
  }

  /**
   * Validate an AMU reader's Section 0 header against an expected package hash.
   *
   * Checks magic `AMU\0`, `version === AMU_CURRENT_VERSION`, and low-64-bit
   * equality of `moduleHash` and `packageHash`.
   *
   * @param reader      - The reader whose header to validate.
   * @param packageHash - The expected package identity hash.
   * @returns `true` iff the header is valid for `packageHash`.
   */
  private validateHeader(reader: AmuReader, packageHash: bigint): boolean {
    const header = reader.header;
    if (header.magic.length !== AMU_MAGIC.length) {
      return false;
    }
    for (let i: number = 0; i < AMU_MAGIC.length; i++) {
      if (header.magic[i] !== AMU_MAGIC[i]) {
        return false;
      }
    }
    if (header.version !== AMU_CURRENT_VERSION) {
      return false;
    }
    const moduleLow: bigint = header.moduleHash & HASH_LOW64_MASK;
    const packageLow: bigint = packageHash & HASH_LOW64_MASK;
    return moduleLow === packageLow;
  }

  /**
   * Append a reverse edge `demanded -> caller` with query kind into
   * {@link reverseDepMap}, deduplicating callers for the same demanded ID.
   *
   * @param demanded - The demanded canonical ID.
   * @param caller   - The caller canonical ID.
   * @param queryKind - The query kind that created this edge.
   */
  private addReverseEdge(demanded: number, caller: number, queryKind: string = ""): void {
    let callers: Array<{ readonly caller: number; readonly queryKind: string }> | undefined =
      this.reverseDepMap.get(demanded);
    if (callers === undefined) {
      callers = [];
      this.reverseDepMap.set(demanded, callers);
    }
    if (!callers.some((c) => c.caller === caller && c.queryKind === queryKind)) {
      callers.push({ caller, queryKind });
    }
  }
}
