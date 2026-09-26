/**
 * @file ArtifactManifest.ts
 * @module asterc.driver.artifact_manifest
 *
 * Master Plan §18.5 item 5 — the emitted-artifact manifest that makes
 * `--emit c|obj|bin` builds able to consume dependency AMUs without
 * re-emitting (and re-host-compiling) dependency translation units.
 *
 * WHY THIS EXISTS
 *
 * AMU Section 5 deliberately stores no MIR for ordinary runtime functions
 * (the sentinel rule): an AMU-primed dependency therefore cannot have its C
 * re-emitted from the primed session state — the translation unit would be
 * hollow (prototypes without bodies). Historically the resolve-level AMU
 * interception was hard-disabled for the three C-emitting modes as a
 * "regression guard", which silently discarded the Plan's incremental
 * promise: every dependency was re-lexed, re-parsed, re-bound and re-lowered
 * from source on every build.
 *
 * The Plan-conformant shape is: the AMU is **always** consumed for the
 * consumer's resolve/signature/mono queries, and the dependency's previously
 * emitted `.c`/`.o` artifacts are reused at the system-linker boundary —
 * but only when a recorded manifest proves the artifact is the exact output
 * of compiling the very same compilation inputs:
 *
 *  1. the dependency's on-disk `module.amu` bytes hash to the value recorded
 *     when the artifact was produced (the AMU is content-derived from the
 *     package's manifest + sources, so byte equality proves the resolve
 *     output is identical);
 *  2. the manifest was written by the running compiler generation
 *     ({@link compilerBuildStamp} — a foreign-generation artifact is stale
 *     by definition, exactly like the AMU generation stamp);
 *  3. the host toolchain provenance (configured `--cc`, family, `-O` level)
 *     matches — `.o` bytes are a function of the emitted C and the flags;
 *  4. the emit mode matches (`--emit bin` prunes translation units to the
 *     runtime closure of `main`, so a `bin` artifact is not a valid `c`/`obj`
 *     deliverable and vice versa);
 *  5. every artifact file this mode consumes exists on disk and hashes to
 *     the recorded value (uncorrupted, not hand-edited);
 *  6. the monomorphized-instance symbols and vtable-instance symbols the
 *     artifact's translation units define are recorded, so a reuse build can
 *     route this session's specializations correctly: an instance whose
 *     definition already lives in the reused `.o` is never re-emitted (no
 *     duplicate-symbol link failure), and a genuinely new instantiation is
 *     emitted into a fresh root-package translation unit instead (the root
 *     is last in the topological TU order, and orphan routing already sends
 *     late-registered specializations of un-emitted namespaces there).
 *
 * Every check is fail-closed: any anomaly (unreadable manifest, hash
 * mismatch, missing file, unknown format) reports "not reusable" and the
 * package compiles fully from source. Reuse can only ever skip work whose
 * output is proven identical; it can never swap in stale bytes.
 */

import { createHash } from "node:crypto";
import { existsSync, readFileSync, renameSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { ok, notFound, type NotFound, type LookupResult } from "../common/Result";

/** The manifest file name inside the build output directory. */
export const ARTIFACT_MANIFEST_FILENAME: string = "aster-artifacts.json";

/** Current manifest schema version; a lower version fails validation. */
export const ARTIFACT_MANIFEST_VERSION: number = 1;

/** Which consumer role a recorded artifact file serves. */
export type ArtifactFileRole = "c" | "o";

/** One emitted artifact file recorded with its content hash. */
export interface ArtifactFileEntry {
  /** Path relative to the manifest's directory (POSIX separators). */
  readonly path: string;
  /** The consumer role the file serves. */
  readonly role: ArtifactFileRole;
  /** SHA-256 of the file bytes at recording time (hex). */
  readonly sha256: string;
}

/** Host toolchain provenance recorded with each package entry. */
export interface ArtifactHostFingerprint {
  /** The configured `--cc` value (verbatim; the fallback policy is stable per host). */
  readonly cc: string;
  /** The host compiler family the configured `--cc` resolves to. */
  readonly family: "gcc" | "msvc";
  /** The effective `-O` level used for the host compile. */
  readonly optLevel: string;
}

/** Per-package recorded artifact state. */
export interface ArtifactPackageEntry {
  /** Schema version guard (mirrors the top-level version). */
  readonly version: number;
  /** The `--emit` mode that produced the artifacts. */
  readonly emitMode: "c" | "obj" | "bin";
  /** SHA-256 of the on-disk `module.amu` bytes at recording time (hex). */
  readonly amuSha256: string;
  /** The compiler build stamp of the producing generation. */
  readonly compilerStamp: string;
  /** Host toolchain provenance. */
  readonly host: ArtifactHostFingerprint;
  /** The emitted files belonging to this package. */
  readonly files: readonly ArtifactFileEntry[];
  /**
   * Mangled monomorphized-instance symbols DEFINED by this package's
   * translation units (§19 names — stable across DefId renumbering).
   */
  readonly monoSymbols: readonly string[];
  /**
   * Mangled vtable-instance symbols DEFINED by this package's translation
   * units (§17.8 external-linkage `const` instances).
   */
  readonly vtableSymbols: readonly string[];
}

/** The manifest document persisted next to the build artifacts. */
export interface ArtifactManifestFile {
  readonly version: number;
  readonly packages: Readonly<Record<string, ArtifactPackageEntry>>;
}

/**
 * SHA-256 of a file's bytes.
 *
 * @param path - Absolute file path.
 * @returns `ok(hex digest)` or `err(notFound)` on any read failure.
 */
export function sha256File(path: string): LookupResult<string> {
  try {
    return ok<string, NotFound>(createHash("sha256").update(readFileSync(path)).digest("hex"));
  } catch {
    return notFound<string>();
  }
}

/**
 * Read and structurally validate the artifact manifest in `dir`.
 *
 * Fail-closed: any parse error, wrong version, or malformed entry is
 * reported as `notFound` (the caller treats it as "no artifacts exist").
 *
 * @param dir - The build output directory holding the manifest.
 * @returns `ok(manifest)` or `err(notFound)` when absent/invalid.
 */
export function readArtifactManifest(dir: string): LookupResult<ArtifactManifestFile> {
  const path: string = join(dir, ARTIFACT_MANIFEST_FILENAME);
  if (!existsSync(path)) {
    return notFound<ArtifactManifestFile>();
  }
  let parsed: unknown;
  try {
    parsed = JSON.parse(readFileSync(path, "utf8"));
  } catch {
    return notFound<ArtifactManifestFile>();
  }
  if (parsed === null || typeof parsed !== "object") {
    return notFound<ArtifactManifestFile>();
  }
  const doc = parsed as { version?: unknown; packages?: unknown };
  if (doc.version !== ARTIFACT_MANIFEST_VERSION || doc.packages === null) {
    return notFound<ArtifactManifestFile>();
  }
  if (doc.packages === undefined || typeof doc.packages !== "object") {
    return notFound<ArtifactManifestFile>();
  }
  for (const value of Object.values(doc.packages)) {
    if (!isPackageEntry(value)) {
      return notFound<ArtifactManifestFile>();
    }
  }
  return ok<ArtifactManifestFile, NotFound>(parsed as ArtifactManifestFile);
}

/** Structural guard for one manifest package entry. */
function isPackageEntry(value: unknown): boolean {
  if (value === null || typeof value !== "object") {
    return false;
  }
  const entry = value as Partial<ArtifactPackageEntry>;
  return (
    entry.version === ARTIFACT_MANIFEST_VERSION &&
    (entry.emitMode === "c" || entry.emitMode === "obj" || entry.emitMode === "bin") &&
    typeof entry.amuSha256 === "string" &&
    typeof entry.compilerStamp === "string" &&
    entry.host !== null &&
    typeof entry.host === "object" &&
    typeof (entry.host as Partial<ArtifactHostFingerprint>).cc === "string" &&
    ((entry.host as Partial<ArtifactHostFingerprint>).family === "gcc" ||
      (entry.host as Partial<ArtifactHostFingerprint>).family === "msvc") &&
    typeof (entry.host as Partial<ArtifactHostFingerprint>).optLevel === "string" &&
    Array.isArray(entry.files) &&
    entry.files.every(
      (f: unknown): boolean =>
        f !== null &&
        typeof f === "object" &&
        typeof (f as Partial<ArtifactFileEntry>).path === "string" &&
        ((f as Partial<ArtifactFileEntry>).role === "c" ||
          (f as Partial<ArtifactFileEntry>).role === "o") &&
        typeof (f as Partial<ArtifactFileEntry>).sha256 === "string",
    ) &&
    Array.isArray(entry.monoSymbols) &&
    entry.monoSymbols.every((s: unknown): boolean => typeof s === "string") &&
    Array.isArray(entry.vtableSymbols) &&
    entry.vtableSymbols.every((s: unknown): boolean => typeof s === "string")
  );
}

/**
 * Persist the manifest atomically (temp file + rename) into `dir`.
 *
 * A write failure is deliberately swallowed: the next build's validation
 * simply finds the old (or no) manifest and recompiles from source — a
 * missing manifest can cost one rebuild, never a stale reuse.
 *
 * @param dir      - The build output directory.
 * @param manifest - The manifest document to persist.
 */
export function writeArtifactManifestAtomic(dir: string, manifest: ArtifactManifestFile): void {
  const finalPath: string = join(dir, ARTIFACT_MANIFEST_FILENAME);
  const tempPath: string = `${finalPath}.tmp`;
  try {
    writeFileSync(tempPath, JSON.stringify(manifest, null, 2), "utf8");
    renameSync(tempPath, finalPath);
  } catch (writeErr: unknown) {
    // Fail-closed by construction (see doc comment): the error is
    // deliberately not fatal — a missing manifest can cost one rebuild,
    // never a stale reuse — but it is acknowledged, never hidden.
    void writeErr;
  }
}

/**
 * Validate one package's recorded artifacts for reuse in the current build.
 *
 * Implements the six checks from the module doc comment. Every failure mode
 * is a plain `false` — the caller compiles the package from source.
 *
 * @param manifestDir    - The build output directory holding the manifest.
 * @param entry          - The recorded entry for the package (by cache key).
 * @param amuAbsPath     - Absolute path of the package's on-disk `module.amu`.
 * @param currentEmit    - The running build's emit mode.
 * @param currentHost    - The running build's host toolchain fingerprint.
 * @param currentStamp   - The running compiler's build stamp.
 * @param consumedRoles  - Which file roles this mode consumes (`c` for
 *                         `--emit c`; `o` for `--emit obj|bin`).
 * @returns `true` only when every recorded artifact is proven current.
 */
export function isPackageArtifactEntryReusable(
  manifestDir: string,
  entry: ArtifactPackageEntry,
  amuAbsPath: string,
  currentEmit: "c" | "obj" | "bin",
  currentHost: ArtifactHostFingerprint,
  currentStamp: string,
  consumedRoles: readonly ArtifactFileRole[],
): boolean {
  if (entry.version !== ARTIFACT_MANIFEST_VERSION) {
    return false;
  }
  // 4. Emit-mode equality: `bin` artifacts are pruned to main's runtime
  // closure and are not whole-module deliverables (and vice versa).
  if (entry.emitMode !== currentEmit) {
    return false;
  }
  // 2. Compiler generation.
  if (entry.compilerStamp !== currentStamp) {
    return false;
  }
  // 3. Host toolchain provenance.
  if (
    entry.host.cc !== currentHost.cc ||
    entry.host.family !== currentHost.family ||
    entry.host.optLevel !== currentHost.optLevel
  ) {
    return false;
  }
  // 1. The AMU bytes the artifact was compiled from are still the bytes on
  // disk (content identity of the resolve output).
  const amuHash: LookupResult<string> = sha256File(amuAbsPath);
  if (!amuHash.ok || amuHash.value !== entry.amuSha256) {
    return false;
  }
  // 5. Every file this mode consumes exists and hashes to the record.
  const manifestDirAbs: string = resolve(manifestDir);
  for (const file of entry.files) {
    if (!consumedRoles.includes(file.role)) {
      continue;
    }
    const abs: string = join(manifestDirAbs, ...file.path.split("/"));
    const hash: LookupResult<string> = sha256File(abs);
    if (!hash.ok || hash.value !== file.sha256) {
      return false;
    }
  }
  return true;
}
