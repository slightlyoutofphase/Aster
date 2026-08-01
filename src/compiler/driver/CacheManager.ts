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
 *    files for each compiled package.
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
  type AmuQueryEdge,
} from "../amu/AmuFormat";
import type { ModuleId } from "../common/Symbol";
import { ok, err, type Result } from "../common/Result";

/**
 * A recorded query demand edge: `caller -> demanded`.
 *
 * Per §18.5.1, when `ctx.demand("signature_of", B)` is called from within the
 * execution of `typecheck_body(A)`, the manager records a directed edge
 * `A -> depends_on -> B`. These edges are serialized into AMU Section 6.
 */
export interface DemandEdge {
  /** The caller canonical ID. */
  readonly caller: number;
  /** The demanded canonical ID. */
  readonly demanded: number;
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
export class CacheManager {
  /** The root directory for the on-disk AMU cache (default `.aster-cache`). */
  private readonly cacheRoot: string;
  /** The diagnostic engine, consulted for the Taint Barrier. */
  private readonly diagnostics: DiagnosticEngine;
  /** In-memory recorded demand edges (§18.5.1). */
  private readonly edges: DemandEdge[] = [];
  /** In-memory AMU readers keyed by module ID, for hot access. */
  private readonly hotReaders: Map<number, AmuReader> = new Map();
  /**
   * In-memory AMU readers keyed by the hex package-hash path segment
   * (`0x${packageHash.toString(16).padStart(16, "0")}`).
   */
  private readonly hotReadersByHash: Map<string, AmuReader> = new Map();
  /**
   * Reverse-dependency DAG reconstructed from AMU Section 6 (§18.5.1):
   * `demandedCanonicalId -> callerCanonicalId[]`.
   */
  private readonly reverseDepMap: Map<number, number[]> = new Map();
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
  /**
   * Hash keys of AMU readers loaded from disk on cold boot (as opposed to
   * written in this session). MIR TypeIds in cold AMUs are not portable across
   * TypeInterner sessions until full Canonical-ID remapping is applied; mir_of
   * intercepts must skip these readers (§14.3.1 linkage).
   */
  private readonly coldLoadedHashKeys: Set<string> = new Set();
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
   * Record a demand edge `caller -> demanded` (§18.5.1).
   *
   * Called by the {@link Driver}'s `QueryContext` whenever a query demands
   * another query. The recorded edges are serialized into AMU Section 6 by the
   * `AmuWriter` so that cold-boot incremental invalidation can reconstruct the
   * reverse-dependency DAG.
   *
   * @param caller    - The caller canonical ID.
   * @param demanded  - The demanded canonical ID.
   */
  public recordDemandEdge(caller: number, demanded: number): void {
    this.edges.push({ caller, demanded });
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
   * Write a compiled module's {@link MirModule} to the on-disk AMU cache,
   * subject to the Taint Barrier (§14.10).
   *
   * If the module is tainted (it or a dependency produced an error-level
   * diagnostic), the write is strictly aborted and `false` is returned —
   * poisoned structures are NEVER written to disk.
   *
   * On success the reader is registered in both {@link hotReaders} (by module
   * ID) and {@link hotReadersByHash} (by hex package-hash path segment).
   *
   * @param moduleId   - The module being written.
   * @param module     - The compiled MIR module.
   * @param packageHash - The package identity hash (determines the cache path).
   * @returns `true` iff the `.amu` was written; `false` if the Taint Barrier
   *          blocked the write.
   */
  public writeAmu(moduleId: ModuleId, module: MirModule, packageHash: bigint): boolean {
    if (this.diagnostics.taintRegistry.isTainted(moduleId)) {
      return false;
    }
    const key: string = this.hashKey(packageHash);
    const dir: string = join(this.cacheRoot, key);
    mkdirSync(dir, { recursive: true });
    const path: string = join(dir, "module.amu");
    const tmpPath: string = join(dir, `module.amu.tmp.${process.pid}.${Date.now()}`);
    const bytes: Buffer = writeAmuBuffer(module);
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
      renameSync(tmpPath, path);
    }
    const reader: AmuReader = new AmuReader(new Uint8Array(bytes));
    this.hotReaders.set(moduleId, reader);
    this.hotReadersByHash.set(key, reader);
    this.coldLoadedHashKeys.delete(key);
    return true;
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
   * hash directory or by scanning the cache for a matching moduleHash.
   *
   * @param packageKey - Stable package name/path.
   * @returns The previous reader, or `null`.
   */
  public getPreviousReaderForPackageKey(packageKey: string): AmuReader | null {
    const prevKey: string | undefined = this.packageKeyToHashKey.get(packageKey);
    if (prevKey !== undefined) {
      const hot: AmuReader | undefined = this.hotReadersByHash.get(prevKey);
      if (hot !== undefined) {
        return hot;
      }
      const path: string = join(this.cacheRoot, prevKey, "module.amu");
      if (existsSync(path)) {
        return new AmuReader(new Uint8Array(readFileSync(path)));
      }
    }
    const absent: AmuReader | null = null;
    return absent;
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
    const prevExports = previous.readExports();
    const prevById: Map<number, bigint> = new Map();
    for (const e of prevExports) {
      prevById.set(e.canonicalId, e.signatureHash);
    }
    const changed: number[] = [];
    for (const e of next.readExports()) {
      const prev: bigint | undefined = prevById.get(e.canonicalId);
      if (prev === undefined || prev !== e.signatureHash) {
        changed.push(e.canonicalId);
      }
    }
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
    const prevById: Map<number, bigint> = new Map();
    for (const e of previous.readExports()) {
      if (e.irBlockOffset === AMU_IR_BLOCK_SENTINEL) {
        continue;
      }
      const h: bigint | null = previous.hashIrPayloadAt(e.irBlockOffset);
      if (h !== null) {
        prevById.set(e.canonicalId, h);
      }
    }
    const changed: number[] = [];
    for (const e of next.readExports()) {
      if (e.irBlockOffset === AMU_IR_BLOCK_SENTINEL) {
        if (prevById.has(e.canonicalId)) {
          changed.push(e.canonicalId);
        }
        continue;
      }
      const h: bigint | null = next.hashIrPayloadAt(e.irBlockOffset);
      if (h === null) {
        continue;
      }
      const prev: bigint | undefined = prevById.get(e.canonicalId);
      if (prev === undefined || prev !== h) {
        changed.push(e.canonicalId);
      }
    }
    return changed;
  }

  /**
   * Invalidate only reverse dependents of IR-body Canonical IDs
   * (Phase 8 item 13). Does not treat the body IDs themselves as signature
   * roots beyond recording them; callers still clear query keys for the set.
   *
   * @param changedIrCanonicalIds - Canonical IDs whose Sec5 MIR changed.
   * @returns Invalidated Canonical IDs (roots + reverse dependents).
   */
  public invalidateByIrChange(changedIrCanonicalIds: readonly number[]): number[] {
    // Same reverse-DAG walk as signature invalidation: anyone who demanded
    // the body (ctfe_eval → mir_of edges) must re-run.
    return this.invalidateBySignatureChange(changedIrCanonicalIds);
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
    for (const c of previous.readConformances()) {
      const key: string = `${c.targetTypeId}:${c.interfaceId}`;
      prevMap.set(key, {
        irHash: c.irHash,
        uuid: Buffer.from(c.witnessUuid).toString("hex"),
      });
    }
    for (const c of next.readConformances()) {
      const key: string = `${c.targetTypeId}:${c.interfaceId}`;
      const prev = prevMap.get(key);
      if (prev === undefined) {
        continue;
      }
      if (prev.irHash !== c.irHash) {
        irChanged.push(key);
      }
      if (prev.uuid !== Buffer.from(c.witnessUuid).toString("hex")) {
        uuidChanged.push(c.witnessUuid);
      }
    }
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
   * and `moduleHash` matches `packageHash` (low 64 bits). On mismatch returns
   * `{ reader: null, hit: false }`.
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

    const path: string = this.amuPathFor(packageHash);
    if (!existsSync(path)) {
      return { reader: null, hit: false };
    }
    const bytes: Buffer = readFileSync(path);
    const reader: AmuReader = new AmuReader(new Uint8Array(bytes));
    if (!this.validateHeader(reader, packageHash)) {
      return { reader: null, hit: false };
    }
    this.hotReaders.set(moduleId, reader);
    this.hotReadersByHash.set(key, reader);
    this.coldLoadedHashKeys.add(key);
    return { reader, hit: true };
  }

  /**
   * Obtain an {@link AmuReader} for a package hash from hot cache or disk,
   * with full header validation.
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
    const path: string = this.amuPathFor(packageHash);
    if (!existsSync(path)) {
      return err<AmuReaderLookupError, AmuReader>("missing");
    }
    const bytes: Buffer = readFileSync(path);
    const reader: AmuReader = new AmuReader(new Uint8Array(bytes));
    if (!this.validateHeader(reader, packageHash)) {
      return err<AmuReaderLookupError, AmuReader>("invalid_header");
    }
    this.hotReadersByHash.set(key, reader);
    this.coldLoadedHashKeys.add(key);
    return ok<AmuReader, AmuReaderLookupError>(reader);
  }

  /**
   * Scan `.aster-cache` package-hash directories for `module.amu` files, validate
   * each header, read Section 6 query edges via {@link AmuReader.readQueryEdges},
   * and rebuild {@link reverseDepMap} (demanded → callers) for cold-boot
   * invalidation (§18.5.1).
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
      this.hotReadersByHash.set(entry, reader);
      this.coldLoadedHashKeys.add(entry);
      const queryEdges: AmuQueryEdge[] = reader.readQueryEdges();
      for (const edge of queryEdges) {
        this.addReverseEdge(edge.demandedCanonicalId, edge.callerCanonicalId);
      }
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
    const deps: number[] | undefined = this.reverseDepMap.get(canonicalId);
    return deps !== undefined ? deps : [];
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
    this.coldLoadedHashKeys.clear();
    this.loadQueryDagFromCache();
    return this.hotReadersByHash.size;
  }

  /**
   * Whether the AMU for `packageHash` was loaded from disk on cold boot
   * (not written in this compilation session).
   *
   * @param packageHash - The package identity hash.
   * @returns `true` iff the reader is cold-loaded.
   */
  public isColdLoaded(packageHash: bigint): boolean {
    return this.coldLoadedHashKeys.has(this.hashKey(packageHash));
  }

  /**
   * Clear all recorded demand edges (between independent compilations).
   */
  public clearEdges(): void {
    this.edges.length = 0;
  }

  /**
   * Format the hex path segment for a package hash:
   * `0x${packageHash.toString(16).padStart(16, "0")}`.
   *
   * @param packageHash - The package identity hash.
   * @returns The directory name under `.aster-cache`.
   */
  private hashKey(packageHash: bigint): string {
    return `0x${packageHash.toString(16).padStart(16, "0")}`;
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
   * Append a reverse edge `demanded -> caller` into {@link reverseDepMap},
   * deduplicating callers for the same demanded ID.
   *
   * @param demanded - The demanded canonical ID.
   * @param caller   - The caller canonical ID.
   */
  private addReverseEdge(demanded: number, caller: number): void {
    let callers: number[] | undefined = this.reverseDepMap.get(demanded);
    if (callers === undefined) {
      callers = [];
      this.reverseDepMap.set(demanded, callers);
    }
    if (!callers.includes(caller)) {
      callers.push(caller);
    }
  }
}
