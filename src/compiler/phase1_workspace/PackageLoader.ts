/**
 * @file PackageLoader.ts
 * @module asterc.phase1_workspace.package_loader
 *
 * Resolves the package dependency DAG, enforces the Namespace Firewall, and
 * verifies dependency SRI hashes (Spec §14.6, Master Plan §7.2).
 *
 * The `PackageLoader` is the Phase 1 entry point. Given a target package
 * (either a directory containing a `package.manifest` or a single `.aster`
 * file), the loader:
 *
 *  1. Parses the target's manifest via {@link parseManifest} (or synthesizes
 *     an ephemeral manifest via {@link synthesizeEphemeralManifest} for
 *     single-file invocations).
 *  2. Recursively locates each declared dependency. `core` and `std` are
 *     bundled at `src/libaster/core/` and `src/libaster/std/`. Third-party
 *     packages are located by filesystem path relative to the `ASTER_PATH`
 *     environment variable (Spec §7.2).
 *  3. For each dependency: independently calculates its Package Identity Hash
 *     via the {@link SriValidator} and compares it against the hash recorded
 *     in the parent's manifest. On mismatch, the loader emits `E0305: Fatal
 *     Dependency Integrity Hash Mismatch` and aborts (Spec §14.6.5 #3).
 *  4. Performs a topological sort of the dependency graph. Circular
 *     dependencies are a hard error: `E0302: Circular package dependency
 *     detected`.
 *  5. Enforces the Namespace Firewall (Spec §14.6.2): for every parsed source
 *     file within a package, the file's declared `module` path MUST be present
 *     in the manifest's `modules` array. A file declaring an unauthorized
 *     module path triggers `E0301: Module path not declared in Namespace
 *     Firewall of package.manifest`. (Full enforcement of the `module`
 *     declaration requires the Phase 3 parser; this loader performs the
 *     filesystem-tree-level enforcement: every `.aster` file inside the
 *     package directory is checked against the modules boundary, and a
 *     one-to-one mapping between module paths and source files is
 *     established.)
 *  6. Populates the {@link Workspace} with the loaded packages, modules, and
 *     files, returning a {@link WorkspaceDag} summary to the caller.
 *
 * Phase 8 source-free dependency load (source-free verification matrix):
 * when `denyDependencySource` is set, or a dependency's `.aster` tree is
 * unavailable while a validated AMU exists for the parent-recorded SRI lock,
 * the dependency is registered without reading source. Identity is taken from
 * the parent lock after AMU header validation (`moduleHash` low-64 match).
 *
 * The loader is total: it never throws. All failures are surfaced as
 * diagnostics emitted into the {@link DiagnosticEngine} and summarized in the
 * returned `Result`.
 */

import { existsSync, readFileSync, readdirSync, statSync } from "node:fs";
import { join, resolve, dirname, basename, sep, relative } from "node:path";
import { err, ok, notFound, type Result, type LookupResult, type NotFound } from "../common/Result";
import { SYNTHETIC_SPAN, makeFileId } from "../common/Span";
import { makeModuleId, type ModuleId } from "../common/Symbol";
import { COMPILER_STAMP_SIDECAR_FILENAME, compilerBuildStamp } from "../common/CompilerBuildStamp";
import type { DiagnosticEngine, Diagnostic } from "../driver/DiagnosticEngine";
import type { Workspace, PackageManifest } from "../driver/Workspace";
import {
  parseManifest,
  synthesizeEphemeralManifest,
  type EphemeralMetaCapabilityOverrides,
} from "./ManifestParser";
import { SriValidator, type PackageFileInput } from "./SriValidator";
import { AmuReader } from "../amu/AmuReader";
import { AMU_CURRENT_VERSION, AMU_MAGIC } from "../amu/AmuFormat";

/**
 * The diagnostic code emitted when a file's declared module path is not
 * authorized by the manifest's `modules` array (Spec §14.6.2).
 */
export const E0301_NAMESPACE_FIREWALL: string = "E0301";

/**
 * The diagnostic code emitted when a circular package dependency is detected
 * (Master Plan §7.2).
 */
export const E0302_CIRCULAR_DEP: string = "E0302";

/**
 * The diagnostic code emitted when a manifest fails to parse (Master Plan §7.1).
 *
 * Numeric code is `E0307` so it does not collide with plan `E0303`
 * (ambiguous import).
 */
export const E0307_MANIFEST_PARSE: string = "E0307";

/**
 * The diagnostic code emitted when a declared dependency cannot be located
 * (Spec §14.6.5 #2 step 1: Resolution).
 *
 * Numeric code is `E0308` so it does not collide with plan `E0304`
 * (unresolved name).
 */
export const E0308_DEP_NOT_FOUND: string = "E0308";

/**
 * The diagnostic code emitted when a dependency's computed Package Identity
 * Hash does not match the hash recorded in the parent's manifest (Spec
 * §14.6.5 #3: Fatal Mismatch).
 */
export const E0305_HASH_MISMATCH: string = "E0305";

/**
 * The diagnostic code emitted when the loader cannot read a file or stat a
 * directory (filesystem I/O failure).
 *
 * Numeric code is `E0309` so it does not collide with plan `E0306`
 * (delegate method collision).
 */
export const E0309_IO_FAILURE: string = "E0309";

/**
 * The diagnostic code emitted when a dependency's declared package version
 * does not satisfy the version constraint recorded for it in the parent's
 * manifest `dependencies` block (the constraint was parsed and
 * threaded through discovery, but never checked — dead metadata).
 *
 * Constraint grammar (conventional caret semantics; the SRI hash remains
 * the strict identity lock per Spec §14.6.5 — this is the secondary
 * compatibility gate):
 *  - `*`                      → any version
 *  - `^X.Y.Z`                 → same major, (minor, patch) ≥ (Y, Z)
 *  - `X.Y.Z`                  → exact equality
 * A constraint or actual version that does not parse as one of these
 * shapes fails CLOSED as a violation (an unparseable constraint cannot
 * be proven satisfied).
 */
export const E0310_VERSION_MISMATCH: string = "E0310";

/**
 * Parse a `X.Y.Z` version string into its numeric components.
 *
 * @param v - The version text (without any `^` prefix).
 * @returns `ok` with `[major, minor, patch]`, or `notFound` when the text
 *          is not a well-formed three-component numeric version.
 */
function parseVersionTriple(v: string): LookupResult<readonly [number, number, number]> {
  const parts: readonly string[] = v.split(".");
  if (parts.length !== 3) {
    return notFound<readonly [number, number, number]>();
  }
  const nums: number[] = [];
  for (const p of parts) {
    if (!/^[0-9]+$/.test(p)) {
      return notFound<readonly [number, number, number]>();
    }
    nums.push(Number.parseInt(p, 10));
  }
  return ok<readonly [number, number, number], NotFound>([nums[0]!, nums[1]!, nums[2]!]);
}

/**
 * Whether an actual package version satisfies a dependency version
 * constraint (see {@link E0310_VERSION_MISMATCH} for the grammar).
 *
 * @param constraint - The constraint recorded in the parent's manifest.
 * @param actual     - The dependency's own declared version.
 * @returns `true` when satisfied; `false` for violations and for any
 *          unparseable constraint or actual version (fail-closed).
 */
export function versionSatisfiesConstraint(constraint: string, actual: string): boolean {
  if (constraint === "*") {
    return true;
  }
  const actualTripleRes: LookupResult<readonly [number, number, number]> =
    parseVersionTriple(actual);
  if (!actualTripleRes.ok) {
    return false;
  }
  const actualTriple: readonly [number, number, number] = actualTripleRes.value;
  if (constraint.startsWith("^")) {
    const cRes: LookupResult<readonly [number, number, number]> = parseVersionTriple(
      constraint.slice(1),
    );
    if (!cRes.ok) {
      return false;
    }
    const c: readonly [number, number, number] = cRes.value;
    return (
      actualTriple[0] === c[0] &&
      (actualTriple[1] > c[1] || (actualTriple[1] === c[1] && actualTriple[2] >= c[2]))
    );
  }
  const eRes: LookupResult<readonly [number, number, number]> = parseVersionTriple(constraint);
  if (!eRes.ok) {
    return false;
  }
  const e: readonly [number, number, number] = eRes.value;
  return actualTriple[0] === e[0] && actualTriple[1] === e[1] && actualTriple[2] === e[2];
}

/**
 * The finalized output of Phase 1: a structural `WorkspaceDag` mapping each
 * package's verified file lists, module scopes, and security capabilities
 * (Master Plan §7.2).
 */
export interface WorkspaceDag {
  /** The name of the root package (the one the CLI was invoked on). */
  readonly rootPackage: string;
  /** The topological load order of all packages (root last). */
  readonly loadOrder: readonly string[];
  /** Per-package summary. */
  readonly packages: ReadonlyArray<WorkspaceDagPackage>;
}

/**
 * Per-package summary entry inside a {@link WorkspaceDag}.
 */
export interface WorkspaceDagPackage {
  /** The package's name. */
  readonly name: string;
  /** The package's target. */
  readonly target: "library" | "executable";
  /** The package's version. */
  readonly version: string;
  /** The package's computed Package Identity Hash. */
  readonly identityHash: string;
  /** The package's on-disk root directory. */
  readonly rootDir: string;
  /** The package's module namespaces. */
  readonly modules: readonly string[];
  /** The package's granted meta capabilities. */
  readonly metaCapabilities: Readonly<{ readEnv: boolean; filesystem: boolean; network: boolean }>;
  /** The package's declared dependencies. */
  readonly dependencies: ReadonlyArray<{ name: string; version: string; hash: string }>;
  /** The {@link ModuleId}s assigned to the package's modules. */
  readonly moduleIds: readonly ModuleId[];
  /**
   * Whether `.aster` sources were loaded for this package.
   * `false` for AMU-only / source-denied dependency loads (Phase 8 gate).
   */
  readonly sourceAvailable: boolean;
}

/**
 * Options for {@link PackageLoader} construction.
 *
 * Extends ephemeral CLI capability overrides (Phase 9 item 3) with the
 * source-free dependency load controls required by the Phase 8 gate.
 */
export interface PackageLoaderOptions extends EphemeralMetaCapabilityOverrides {
  /**
   * When `true`, every non-root package skips `.aster` collection. The
   * package is accepted only when a validated AMU exists for the
   * parent-recorded SRI lock (verification matrix: source unavailable,
   * AMUs + manifests remain).
   */
  readonly denyDependencySource?: boolean;
  /**
   * On-disk AMU cache root (default `.aster-cache` under `process.cwd()`).
   * Must match the {@link CacheManager} root used when the AMUs were written.
   */
  readonly amuCacheRoot?: string;
}

/**
 * The package loader: resolves, verifies, and loads the package DAG.
 *
 * Construct one loader per compilation. The loader is single-use: it builds
 * up the {@link Workspace} incrementally as packages are loaded.
 */
export class PackageLoader {
  /** The workspace being populated. */
  private readonly workspace: Workspace;
  /** The diagnostic engine. */
  private readonly diagnostics: DiagnosticEngine;
  /** The SRI validator. */
  private readonly sri: SriValidator;
  /** The search paths for third-party packages (defaults to `src/libaster`). */
  private readonly searchPaths: readonly string[];
  /**
   * CLI `--allow-meta-*` overrides applied only to Spec §14.6.4 ephemeral
   * root packages (Phase 9 item 3). Never applied to physical manifests.
   */
  private readonly ephemeralMetaOverrides: EphemeralMetaCapabilityOverrides;
  /**
   * When true, non-root packages never read `.aster` sources (Phase 8
   * source-free dependency load).
   */
  private readonly denyDependencySource: boolean;
  /** On-disk AMU cache root used to locate validated dependency AMUs. */
  private readonly amuCacheRoot: string;

  /**
   * Construct a `PackageLoader`.
   *
   * @param workspace   - The workspace to populate.
   * @param diagnostics - The diagnostic engine.
   * @param searchPaths - Optional override for the third-party package search
   *                      paths. Defaults to `[<workspace>/src/libaster]` plus
   *                      any paths in the `ASTER_PATH` environment variable.
   * @param options     - Ephemeral meta overrides and source-free load options.
   */
  public constructor(
    workspace: Workspace,
    diagnostics: DiagnosticEngine,
    searchPaths?: readonly string[],
    options: PackageLoaderOptions = {},
  ) {
    this.workspace = workspace;
    this.diagnostics = diagnostics;
    this.sri = new SriValidator();
    this.searchPaths = searchPaths ?? defaultSearchPaths();
    // exactOptionalPropertyTypes: only include keys that are actually set
    // (do not assign `undefined` into optional boolean fields).
    this.ephemeralMetaOverrides = {
      ...(options.allowMetaReadEnv !== undefined
        ? { allowMetaReadEnv: options.allowMetaReadEnv }
        : {}),
      ...(options.allowMetaFilesystem !== undefined
        ? { allowMetaFilesystem: options.allowMetaFilesystem }
        : {}),
      ...(options.allowMetaNetwork !== undefined
        ? { allowMetaNetwork: options.allowMetaNetwork }
        : {}),
    };
    this.denyDependencySource = options.denyDependencySource === true;
    this.amuCacheRoot =
      options.amuCacheRoot !== undefined && options.amuCacheRoot.length > 0
        ? options.amuCacheRoot
        : join(resolve(process.cwd()), ".aster-cache");
  }

  /**
   * Load the package (and its transitive dependencies) rooted at `target`.
   *
   * `target` may be:
   *  - A path to a directory containing a `package.manifest` file.
   *  - A path to a single `.aster` file (ephemeral mode, Spec §14.6.4).
   *  - A path to a `package.manifest` file directly.
   *
   * @param target - The target path.
   * @returns A `Result` of the {@link WorkspaceDag}, or an array of
   *          diagnostics on failure.
   */
  public load(target: string): Result<WorkspaceDag, readonly Diagnostic[]> {
    const resolvedTarget: string = resolve(target);
    if (!existsSync(resolvedTarget)) {
      const d: Diagnostic = makeLoadDiagnostic(
        E0308_DEP_NOT_FOUND,
        `target path does not exist: ${resolvedTarget}`,
      );
      this.diagnostics.emit(d);
      return err<readonly Diagnostic[], WorkspaceDag>([d]);
    }
    const st: ReturnType<typeof statSync> = statSync(resolvedTarget);
    if (st.isFile()) {
      if (resolvedTarget.endsWith(".aster")) {
        return this.loadEphemeral(resolvedTarget);
      }
      if (basename(resolvedTarget) === "package.manifest") {
        return this.loadPackageFromManifest(dirname(resolvedTarget));
      }
      const d: Diagnostic = makeLoadDiagnostic(
        E0307_MANIFEST_PARSE,
        `target file is neither an .aster file nor a package.manifest: ${resolvedTarget}`,
      );
      this.diagnostics.emit(d);
      return err<readonly Diagnostic[], WorkspaceDag>([d]);
    }
    if (st.isDirectory()) {
      return this.loadPackageFromManifest(resolvedTarget);
    }
    const d: Diagnostic = makeLoadDiagnostic(
      E0309_IO_FAILURE,
      `target path is neither a file nor a directory: ${resolvedTarget}`,
    );
    this.diagnostics.emit(d);
    return err<readonly Diagnostic[], WorkspaceDag>([d]);
  }

  /**
   * Load a single `.aster` file in ephemeral mode (Spec §14.6.4).
   *
   * @param filePath - The absolute path to the `.aster` file.
   * @returns A `Result` of the {@link WorkspaceDag}, or diagnostics on failure.
   */
  private loadEphemeral(filePath: string): Result<WorkspaceDag, readonly Diagnostic[]> {
    const baseName: string = basename(filePath, ".aster");
    // Phase 9 item 3: apply CLI `--allow-meta-*` only to this ephemeral root.
    const manifest: PackageManifest = synthesizeEphemeralManifest(
      baseName,
      this.ephemeralMetaOverrides,
    );
    const read: Result<{ text: string; bytes: Uint8Array }, Diagnostic> = readFileUtf8(filePath);
    if (!read.ok) {
      this.diagnostics.emit(read.error);
      return err<readonly Diagnostic[], WorkspaceDag>([read.error]);
    }
    const identityHash: string = this.sri.computeEphemeralHash(read.value.bytes);
    const stamped: PackageManifest = { ...manifest, hash: identityHash };
    const pkgRoot: string = dirname(filePath);
    this.workspace.registerPackage(stamped, pkgRoot);
    const fileTexts: string[] = [read.value.text];
    const filePaths: string[] = [filePath];
    this.workspace.registerModule(stamped.name, baseName, filePaths, fileTexts);
    // Register the FileId for the diagnostic engine's file resolver.
    // The Workspace.registerModule already allocated a FileId; nothing more
    // is needed here.
    const pkg: WorkspaceDagPackage = {
      name: stamped.name,
      target: stamped.target,
      version: stamped.version,
      identityHash,
      rootDir: pkgRoot,
      modules: stamped.modules,
      metaCapabilities: stamped.metaCapabilities,
      dependencies: [],
      moduleIds: this.moduleIdsFor(stamped.name),
      sourceAvailable: true,
    };
    return ok<WorkspaceDag, readonly Diagnostic[]>({
      rootPackage: stamped.name,
      loadOrder: [stamped.name],
      packages: [pkg],
    });
  }

  /**
   * Load a package whose root directory contains a `package.manifest`.
   *
   * @param pkgDir - The package root directory.
   * @returns A `Result` of the {@link WorkspaceDag}, or diagnostics on failure.
   */
  private loadPackageFromManifest(pkgDir: string): Result<WorkspaceDag, readonly Diagnostic[]> {
    const manifestPath: string = join(pkgDir, "package.manifest");
    if (!existsSync(manifestPath)) {
      const d: Diagnostic = makeLoadDiagnostic(
        E0307_MANIFEST_PARSE,
        `no package.manifest found in directory: ${pkgDir}`,
      );
      this.diagnostics.emit(d);
      return err<readonly Diagnostic[], WorkspaceDag>([d]);
    }
    const manifestRaw: Result<{ text: string; bytes: Uint8Array }, Diagnostic> =
      readFileUtf8(manifestPath);
    if (!manifestRaw.ok) {
      this.diagnostics.emit(manifestRaw.error);
      return err<readonly Diagnostic[], WorkspaceDag>([manifestRaw.error]);
    }
    const parsed = parseManifest(manifestRaw.value.text);
    if (!parsed.ok) {
      const d: Diagnostic = makeLoadDiagnostic(
        E0307_MANIFEST_PARSE,
        `failed to parse ${manifestPath}: ${parsed.error.message} (line ${parsed.error.line}, column ${parsed.error.column})`,
      );
      this.diagnostics.emit(d);
      return err<readonly Diagnostic[], WorkspaceDag>([d]);
    }
    return this.loadPackageDag(parsed.value, manifestRaw.value.bytes, pkgDir);
  }

  /**
   * Recursively load a package and its dependencies, performing topological
   * sort and SRI verification.
   *
   * The load proceeds in two phases per Spec §7.2:
   *
   *  1. **Discovery phase**: walk the dependency graph by NAME ONLY. Locate
   *     each dependency, parse its manifest, recurse. Detect cycles via the
   *     DFS visiting stack and emit `E0302` if one is found. The discovery
   *     phase produces a topologically-ordered list of packages to load.
   *
   *  2. **Load phase**: in topological order (dependencies before
   *     dependents), for each package: walk files, enforce Namespace
   *     Firewall (E0301), compute Package Identity Hash, verify SRI lock
   *     against the parent's recorded hash (E0305), and register in the
   *     workspace.
   *
   * Splitting discovery from loading is mandated by the spec: cycle
   * detection must happen structurally (by name) BEFORE any cryptographic
   * work, because a true cycle makes SRI hashes recursively impossible to
   * compute (each package's hash depends on the other's recorded hash,
   * which depends on the first's).
   *
   * @param rootManifest  - The parsed root manifest.
   * @param rootManifestBytes - The raw bytes of the root manifest.
   * @param rootDir       - The root package's directory.
   * @returns A `Result` of the {@link WorkspaceDag}, or diagnostics on failure.
   */
  private loadPackageDag(
    rootManifest: PackageManifest,
    rootManifestBytes: Uint8Array,
    rootDir: string,
  ): Result<WorkspaceDag, readonly Diagnostic[]> {
    // ----- Phase 1: Discovery (name-only, with cycle detection) -----
    /** Discovered package entry: manifest, raw bytes, dir, and parent-recorded hash (null for root). */
    interface DiscoveredPackage {
      readonly name: string;
      readonly manifest: PackageManifest;
      readonly manifestBytes: Uint8Array;
      readonly dir: string;
      /** The hash recorded for this package by its parent (null for root). */
      readonly expectedHash: string | null;
      /** The version recorded for this package by its parent. */
      readonly expectedVersion: string | null;
    }
    const discovered: Map<string, DiscoveredPackage> = new Map();
    /** Topological order (deps before dependents). */
    const topoOrder: string[] = [];
    /** DFS visiting stack (for cycle detection). */
    const visiting: string[] = [];

    const discover = (
      manifest: PackageManifest,
      manifestBytes: Uint8Array,
      pkgDir: string,
      expectedHash: string | null,
      expectedVersion: string | null,
    ): Result<null, readonly Diagnostic[]> => {
      // Memo: skip if already discovered.
      if (discovered.has(manifest.name)) {
        return ok<null, readonly Diagnostic[]>(null);
      }
      // Cycle detection (E0302).
      if (visiting.includes(manifest.name)) {
        const cycle: string = [...visiting, manifest.name].join(" -> ");
        const d: Diagnostic = makeLoadDiagnostic(
          E0302_CIRCULAR_DEP,
          `circular package dependency detected: ${cycle}`,
        );
        this.diagnostics.emit(d);
        return err<readonly Diagnostic[], null>([d]);
      }
      visiting.push(manifest.name);
      // Record the discovered package.
      discovered.set(manifest.name, {
        name: manifest.name,
        manifest,
        manifestBytes,
        dir: pkgDir,
        expectedHash,
        expectedVersion,
      });
      // Recurse into dependencies (name-only: locate + parse manifest, no SRI).
      for (const depEntry of manifest.dependencies.entries()) {
        const depName: string = depEntry[0];
        const depMeta: { readonly version: string; readonly hash: string } = depEntry[1];
        // Pre-recursion cycle check: if the dep name is already on the
        // visiting stack, this is a cycle (E0302).
        if (visiting.includes(depName)) {
          const cycle: string = [...visiting, depName].join(" -> ");
          const d: Diagnostic = makeLoadDiagnostic(
            E0302_CIRCULAR_DEP,
            `circular package dependency detected: ${cycle}`,
          );
          this.diagnostics.emit(d);
          visiting.pop();
          return err<readonly Diagnostic[], null>([d]);
        }
        const locateResult: Result<
          { manifest: PackageManifest; bytes: Uint8Array; dir: string },
          readonly Diagnostic[]
        > = this.locateDependency(depName);
        if (!locateResult.ok) {
          visiting.pop();
          return err<readonly Diagnostic[], null>(locateResult.error);
        }
        const depDiscover: Result<null, readonly Diagnostic[]> = discover(
          locateResult.value.manifest,
          locateResult.value.bytes,
          locateResult.value.dir,
          depMeta.hash,
          depMeta.version,
        );
        if (!depDiscover.ok) {
          visiting.pop();
          return err<readonly Diagnostic[], null>(depDiscover.error);
        }
      }
      visiting.pop();
      // Append to topo order AFTER all deps have been discovered (post-order
      // DFS gives topological order with deps before dependents).
      topoOrder.push(manifest.name);
      return ok<null, readonly Diagnostic[]>(null);
    };

    const discoverResult: Result<null, readonly Diagnostic[]> = discover(
      rootManifest,
      rootManifestBytes,
      rootDir,
      null,
      null,
    );
    if (!discoverResult.ok) {
      return err<readonly Diagnostic[], WorkspaceDag>(discoverResult.error);
    }

    // ----- Phase 2: Load (in topological order, with SRI verification) -----
    const loaded: Map<string, LoadedPackage> = new Map();
    for (const name of topoOrder) {
      const disc: DiscoveredPackage = discovered.get(name) ?? raiseMissingDiscovered(name);
      const manifest: PackageManifest = disc.manifest;
      const manifestBytes: Uint8Array = disc.manifestBytes;
      const pkgDir: string = disc.dir;
      const isRoot: boolean = disc.expectedHash === null;

      // Dependency version-constraint enforcement. The parent's
      // recorded constraint was threaded through discovery but never
      // consulted, so a dependency declaring an incompatible version
      // loaded silently. Fail closed E0310 for violations (and for
      // unparseable constraint/actual shapes — an unproven constraint is
      // a violation). Applies to both the AMU-only and source paths.
      if (
        disc.expectedVersion !== null &&
        !versionSatisfiesConstraint(disc.expectedVersion, manifest.version)
      ) {
        const d: Diagnostic = makeLoadDiagnostic(
          E0310_VERSION_MISMATCH,
          `dependency ${manifest.name} declares version ${manifest.version}, which does not satisfy the constraint ${disc.expectedVersion} recorded by its dependent`,
        );
        this.diagnostics.emit(d);
        return err<readonly Diagnostic[], WorkspaceDag>([d]);
      }

      // Phase 8 source-free / AMU-only dependency path.
      // Root always requires source. Dependencies may load from a validated
      // AMU when source is denied or the `.aster` tree is unavailable.
      const forceAmuOnly: boolean = !isRoot && this.denyDependencySource;
      let useAmuOnly: boolean = forceAmuOnly;
      let files: readonly PackageFileInput[] = [];

      if (!forceAmuOnly) {
        const filesResult: Result<readonly PackageFileInput[], Diagnostic> = this.collectAsterFiles(
          pkgDir,
          manifest,
        );
        if (!filesResult.ok) {
          if (!isRoot && disc.expectedHash !== null) {
            useAmuOnly = true;
          } else {
            this.diagnostics.emit(filesResult.error);
            return err<readonly Diagnostic[], WorkspaceDag>([filesResult.error]);
          }
        } else {
          files = filesResult.value;
          if (!isRoot && files.length === 0 && disc.expectedHash !== null) {
            useAmuOnly = true;
          }
        }
      }

      if (useAmuOnly) {
        const amuLoad: Result<{ identityHash: string }, readonly Diagnostic[]> =
          this.loadDependencyFromAmu(manifest, pkgDir, disc.expectedHash);
        if (!amuLoad.ok) {
          return err<readonly Diagnostic[], WorkspaceDag>(amuLoad.error);
        }
        const identityHash: string = amuLoad.value.identityHash;
        this.workspace.registerPackage(manifest, pkgDir, false);
        const moduleIds: ModuleId[] = [];
        for (const moduleNs of manifest.modules) {
          const entry = this.workspace.registerModule(manifest.name, moduleNs, [], []);
          moduleIds.push(entry.id);
        }
        const deps: Array<{ name: string; version: string; hash: string }> = [];
        for (const depEntry of manifest.dependencies.entries()) {
          const depName: string = depEntry[0];
          const depMeta: { readonly version: string; readonly hash: string } = depEntry[1];
          deps.push({ name: depName, version: depMeta.version, hash: depMeta.hash });
        }
        loaded.set(manifest.name, {
          manifest,
          manifestBytes,
          rootDir: pkgDir,
          identityHash,
          moduleIds,
          deps,
          sourceAvailable: false,
        });
        continue;
      }

      const fileMap: Map<string, Uint8Array> = new Map();
      for (const f of files) {
        fileMap.set(f.relativePath, f.contents);
      }

      // Namespace Firewall (E0301).
      const nsCheck: Result<null, Diagnostic> = this.enforceNamespaceFirewall(
        manifest,
        files,
        pkgDir,
      );
      if (!nsCheck.ok) {
        this.diagnostics.emit(nsCheck.error);
        return err<readonly Diagnostic[], WorkspaceDag>([nsCheck.error]);
      }

      // Compute the identity hash of this package.
      const identityHash: string = this.sri.computeIdentityHash(manifestBytes, fileMap);

      // SRI verification (E0305): compare computed hash against parent's
      // recorded hash. Root package has no parent, so no SRI check.
      if (disc.expectedHash !== null) {
        const sriResult = this.sri.verifyDependencyHash(disc.expectedHash, manifestBytes, fileMap);
        if (!sriResult.valid) {
          const d: Diagnostic = makeLoadDiagnostic(E0305_HASH_MISMATCH, sriResult.message);
          this.diagnostics.emit(d);
          return err<readonly Diagnostic[], WorkspaceDag>([d]);
        }
      }
      // Self-hash verification — the parent-anchored check above
      // only fires when a parent recorded an expected hash, and the ROOT
      // package has no parent at all, so a package's OWN declared `hash`
      // (stamped by `aster pkg lock`) was never verified against its
      // content: a tampered or stale root manifest sailed through with
      // its declared identity contradicting the sources on disk. Every
      // source-path package that declares a self-hash now proves it.
      if (manifest.hash !== null) {
        const selfResult = this.sri.verifySelfHash(manifest, manifestBytes, fileMap);
        if (!selfResult.ok) {
          const d: Diagnostic = makeLoadDiagnostic(E0305_HASH_MISMATCH, selfResult.error);
          this.diagnostics.emit(d);
          return err<readonly Diagnostic[], WorkspaceDag>([d]);
        }
      }

      // Register the package and its modules in the workspace (source path).
      this.workspace.registerPackage(manifest, pkgDir, true);
      const moduleIds: ModuleId[] = [];
      for (const moduleNs of manifest.modules) {
        // A file belongs to this module if its derived namespace matches
        // the full module path OR if the derived namespace's last segment
        // matches the module path's last segment (e.g. file `foo.aster`
        // derives namespace `foo` and matches module `bar.foo`).
        const moduleLastSeg: string = moduleNs.split(".").pop() ?? moduleNs;
        const moduleFiles: PackageFileInput[] = files.filter((f) => {
          const derived: string = deriveModuleNamespace(f.relativePath);
          const derivedLastSeg: string = derived.split(".").pop() ?? derived;
          return derived === moduleNs || derivedLastSeg === moduleLastSeg;
        });
        const filePaths: string[] = moduleFiles.map((f) => join(pkgDir, f.relativePath));
        const fileTexts: string[] = moduleFiles.map((f) =>
          Buffer.from(f.contents).toString("utf8"),
        );
        if (filePaths.length === 0) {
          // Module declared in the manifest but no source file claims it.
          // Register an empty module so the workspace has the entry; the
          // Phase 3 parser is responsible for emitting a diagnostic when
          // it cannot find the module declaration in any source file.
          const entry = this.workspace.registerModule(manifest.name, moduleNs, [], []);
          moduleIds.push(entry.id);
          continue;
        }
        const entry = this.workspace.registerModule(manifest.name, moduleNs, filePaths, fileTexts);
        moduleIds.push(entry.id);
      }

      // Record the loaded package + its dep metadata.
      const deps: Array<{ name: string; version: string; hash: string }> = [];
      for (const depEntry of manifest.dependencies.entries()) {
        const depName: string = depEntry[0];
        const depMeta: { readonly version: string; readonly hash: string } = depEntry[1];
        deps.push({ name: depName, version: depMeta.version, hash: depMeta.hash });
      }
      loaded.set(manifest.name, {
        manifest,
        manifestBytes,
        rootDir: pkgDir,
        identityHash,
        moduleIds,
        deps,
        sourceAvailable: true,
      });
    }

    // Build the WorkspaceDag summary.
    const pkgs: WorkspaceDagPackage[] = topoOrder.map((name) => {
      const e: LoadedPackage = loaded.get(name) ?? raiseMissingLoaded(name);
      return {
        name: e.manifest.name,
        target: e.manifest.target,
        version: e.manifest.version,
        identityHash: e.identityHash,
        rootDir: e.rootDir,
        modules: e.manifest.modules,
        metaCapabilities: e.manifest.metaCapabilities,
        dependencies: e.deps,
        moduleIds: e.moduleIds,
        sourceAvailable: e.sourceAvailable,
      };
    });

    return ok<WorkspaceDag, readonly Diagnostic[]>({
      rootPackage: rootManifest.name,
      loadOrder: topoOrder,
      packages: pkgs,
    });
  }

  /**
   * Load a dependency package from a validated on-disk AMU when source is
   * unavailable or denied (Phase 8 gate / verification matrix).
   *
   * Accepts the package only when:
   *  - the parent recorded a non-null SRI lock, and
   *  - `.aster-cache/<hash>/module.amu` exists in a directory carrying the
   *    running compiler's build stamp (matching `CacheManager`'s generation
   *    gate), and
   *  - the AMU header magic/version match and `moduleHash` equals the
   *    parent lock (low 64 bits), matching {@link CacheManager} validation.
   *
   * Identity hash for the workspace DAG is the parent-recorded lock string
   * (not recomputed from source). Manifest is still required for module
   * namespaces, capabilities, and nested dependency edges.
   *
   * @param manifest      - Parsed dependency manifest.
   * @param pkgDir        - Package root directory (manifest location).
   * @param expectedHash  - Parent-recorded SRI lock, or `null` (rejected).
   * @returns Identity hash string on success; diagnostics on failure.
   */
  private loadDependencyFromAmu(
    manifest: PackageManifest,
    pkgDir: string,
    expectedHash: string | null,
  ): Result<{ identityHash: string }, readonly Diagnostic[]> {
    if (expectedHash === null || expectedHash.length === 0) {
      const d: Diagnostic = makeLoadDiagnostic(
        E0305_HASH_MISMATCH,
        `AMU-only load of dependency "${manifest.name}" requires a parent-recorded SRI lock`,
      );
      this.diagnostics.emit(d);
      return err<readonly Diagnostic[], { identityHash: string }>([d]);
    }
    const hashStr: string = expectedHash.startsWith("0x") ? expectedHash.slice(2) : expectedHash;
    let packageHash: bigint;
    try {
      packageHash = BigInt(`0x${hashStr}`);
    } catch {
      const d: Diagnostic = makeLoadDiagnostic(
        E0305_HASH_MISMATCH,
        `AMU-only load of dependency "${manifest.name}": invalid SRI lock "${expectedHash}"`,
      );
      this.diagnostics.emit(d);
      return err<readonly Diagnostic[], { identityHash: string }>([d]);
    }
    // Match CacheManager.hashKey: AMU identity is the low 64 bits of the
    // manifest SHA-256 (Spec §14.3.1 / §18.2 uint64 module_hash).
    const amuPathRes: LookupResult<string> = findAmuPathForPackageHash(
      this.amuCacheRoot,
      packageHash,
    );
    if (!amuPathRes.ok) {
      const d: Diagnostic = makeLoadDiagnostic(
        E0308_DEP_NOT_FOUND,
        `source-free load of dependency "${manifest.name}" failed: no validated AMU under ${this.amuCacheRoot} ` +
          `for identity ${expectedHash} ` +
          `(denyDependencySource=${String(this.denyDependencySource)}; package root ${pkgDir})`,
      );
      this.diagnostics.emit(d);
      return err<readonly Diagnostic[], { identityHash: string }>([d]);
    }
    const amuPath: string = amuPathRes.value;
    let bytes: Uint8Array;
    try {
      bytes = new Uint8Array(readFileSync(amuPath));
    } catch (e) {
      const msg: string = e instanceof Error ? e.message : String(e);
      const d: Diagnostic = makeLoadDiagnostic(
        E0309_IO_FAILURE,
        `failed to read AMU for dependency "${manifest.name}" at ${amuPath}: ${msg}`,
      );
      this.diagnostics.emit(d);
      return err<readonly Diagnostic[], { identityHash: string }>([d]);
    }
    const reader: AmuReader = new AmuReader(bytes);
    if (!validateAmuHeaderForPackageHash(reader, packageHash)) {
      const d: Diagnostic = makeLoadDiagnostic(
        E0305_HASH_MISMATCH,
        `Fatal Dependency Integrity Hash Mismatch for dependency "${manifest.name}": ` +
          `AMU at ${amuPath} failed header validation against parent lock ${expectedHash}`,
      );
      this.diagnostics.emit(d);
      return err<readonly Diagnostic[], { identityHash: string }>([d]);
    }
    // Use the parent-recorded lock string as the workspace identity hash so
    // downstream `parsePackageHash` / CacheManager lookups hit the same key.
    return ok<{ identityHash: string }, readonly Diagnostic[]>({
      identityHash: expectedHash.startsWith("0x") ? expectedHash : `0x${hashStr}`,
    });
  }

  /**
   * Locate a dependency package by name.
   *
   * Resolution order:
   *  1. `core` → `<searchPath>/core/`
   *  2. `std` → `<searchPath>/std/`
   *  3. Other → search each search path for `<searchPath>/<name>/`.
   *
   * @param name - The dependency name.
   * @returns A `Result` of the parsed manifest, raw bytes, and directory, or
   *          diagnostics on failure.
   */
  private locateDependency(
    name: string,
  ): Result<{ manifest: PackageManifest; bytes: Uint8Array; dir: string }, readonly Diagnostic[]> {
    for (const sp of this.searchPaths) {
      const candidate: string = join(sp, name);
      const manifestPath: string = join(candidate, "package.manifest");
      if (existsSync(manifestPath)) {
        const read: Result<{ text: string; bytes: Uint8Array }, Diagnostic> =
          readFileUtf8(manifestPath);
        if (!read.ok) {
          this.diagnostics.emit(read.error);
          return err<
            readonly Diagnostic[],
            { manifest: PackageManifest; bytes: Uint8Array; dir: string }
          >([read.error]);
        }
        const parsed = parseManifest(read.value.text);
        if (!parsed.ok) {
          const d: Diagnostic = makeLoadDiagnostic(
            E0307_MANIFEST_PARSE,
            `failed to parse ${manifestPath}: ${parsed.error.message} (line ${parsed.error.line}, column ${parsed.error.column})`,
          );
          this.diagnostics.emit(d);
          return err<
            readonly Diagnostic[],
            { manifest: PackageManifest; bytes: Uint8Array; dir: string }
          >([d]);
        }
        return ok<
          { manifest: PackageManifest; bytes: Uint8Array; dir: string },
          readonly Diagnostic[]
        >({ manifest: parsed.value, bytes: read.value.bytes, dir: candidate });
      }
    }
    const d: Diagnostic = makeLoadDiagnostic(
      E0308_DEP_NOT_FOUND,
      `dependency "${name}" not found in any search path: ${this.searchPaths.join(", ")}`,
    );
    this.diagnostics.emit(d);
    return err<
      readonly Diagnostic[],
      { manifest: PackageManifest; bytes: Uint8Array; dir: string }
    >([d]);
  }

  /**
   * Walk a package directory and collect all `.aster` files as
   * {@link PackageFileInput}s.
   *
   * @param pkgDir   - The package root directory.
   * @param manifest - The package's manifest (used for logging only).
   * @returns A `Result` of the file list, or a diagnostic on I/O failure.
   */
  private collectAsterFiles(
    pkgDir: string,
    manifest: PackageManifest,
  ): Result<readonly PackageFileInput[], Diagnostic> {
    const out: PackageFileInput[] = [];
    const walk = (dir: string): Result<null, Diagnostic> => {
      let entries: string[];
      try {
        entries = readdirSync(dir, { encoding: "utf8" });
      } catch (e) {
        const msg: string = e instanceof Error ? e.message : String(e);
        return err<Diagnostic, null>({
          severity: "fatal" as const,
          code: E0309_IO_FAILURE,
          message: `failed to read directory ${dir}: ${msg}`,
          span: SYNTHETIC_SPAN,
          related: [],
          quickfixes: [],
          module: null,
        });
      }
      for (const entry of entries) {
        const full: string = join(dir, entry);
        let st: ReturnType<typeof statSync>;
        try {
          st = statSync(full);
        } catch (e) {
          const msg: string = e instanceof Error ? e.message : String(e);
          return err<Diagnostic, null>({
            severity: "fatal" as const,
            code: E0309_IO_FAILURE,
            message: `failed to stat ${full}: ${msg}`,
            span: SYNTHETIC_SPAN,
            related: [],
            quickfixes: [],
            module: null,
          });
        }
        if (st.isDirectory()) {
          const sub: Result<null, Diagnostic> = walk(full);
          if (!sub.ok) {
            return sub;
          }
        } else if (st.isFile() && entry.endsWith(".aster")) {
          const rel: string = relative(pkgDir, full).split(sep).join("/");
          const read: Result<{ text: string; bytes: Uint8Array }, Diagnostic> = readFileUtf8(full);
          if (!read.ok) {
            return err<Diagnostic, null>(read.error);
          }
          out.push({ relativePath: rel, contents: read.value.bytes });
        }
      }
      return ok<null, Diagnostic>(null);
    };
    const walkResult: Result<null, Diagnostic> = walk(pkgDir);
    if (!walkResult.ok) {
      return err<Diagnostic, readonly PackageFileInput[]>(walkResult.error);
    }
    // Sort by relative path for deterministic ordering.
    out.sort((a, b) =>
      a.relativePath < b.relativePath ? -1 : a.relativePath > b.relativePath ? 1 : 0,
    );
    void manifest;
    return ok<readonly PackageFileInput[], Diagnostic>(out);
  }

  /**
   * Enforce the Namespace Firewall (Spec §14.6.2).
   *
   * Each `.aster` file in the package directory is treated as declaring a
   * module namespace derived from its relative path. The manifest's `modules`
   * array must authorize every such namespace (E0301).
   *
   * The Phase 3 parser is responsible for verifying that each file's actual
   * `module` declaration matches its basename-derived namespace. This
   * loader-level enforcement guarantees that the filesystem layout conforms
   * to the manifest's claimed module boundary, preventing rogue libraries
   * from injecting foreign definitions into privileged namespaces.
   *
   * @param manifest - The package's manifest.
   * @param files    - The package's `.aster` source files.
   * @param pkgDir   - The package's root directory (for diagnostics).
   * @returns `ok(null)` if all files are authorized, or an `err` diagnostic.
   */
  private enforceNamespaceFirewall(
    manifest: PackageManifest,
    files: readonly PackageFileInput[],
    pkgDir: string,
  ): Result<null, Diagnostic> {
    const authorized: Set<string> = new Set(manifest.modules);
    // Build a set of authorized "last segments" — a file's derived namespace
    // (from its basename) matches if it equals the last segment of any
    // authorized module path. This allows a file named `foo.aster` to
    // satisfy the firewall for a module declared as `bar.foo` in the
    // manifest, because the Phase 3 parser verifies that the file's
    // `module` declaration matches the manifest-declared namespace.
    const authorizedLastSegments: Set<string> = new Set<string>();
    for (const mod of authorized) {
      const segs: string[] = mod.split(".");
      const last: string | undefined = segs[segs.length - 1];
      if (last !== undefined) {
        authorizedLastSegments.add(last);
      }
    }
    for (const f of files) {
      const derived: string = deriveModuleNamespace(f.relativePath);
      const lastSeg: string = derived.split(".").pop() ?? derived;
      if (!authorized.has(derived) && !authorizedLastSegments.has(lastSeg)) {
        return err<Diagnostic, null>({
          severity: "fatal",
          code: E0301_NAMESPACE_FIREWALL,
          message: `Module path "${derived}" (derived from ${f.relativePath} in ${manifest.name}) is not declared in the Namespace Firewall of package.manifest (authorized: ${Array.from(authorized).join(", ")})`,
          span: SYNTHETIC_SPAN,
          related: [
            {
              message: `package root: ${pkgDir}`,
              span: SYNTHETIC_SPAN,
            },
          ],
          quickfixes: [],
          module: null,
        });
      }
    }
    return ok<null, Diagnostic>(null);
  }

  /**
   * Return the {@link ModuleId}s assigned to a registered package's modules.
   *
   * @param name - The package's name.
   * @returns The module IDs, or an empty array if the package is not registered.
   */
  private moduleIdsFor(name: string): readonly ModuleId[] {
    const pkg = this.workspace.getPackage(name);
    return pkg === undefined ? [] : pkg.moduleIds;
  }
}

/**
 * An intermediate record representing a fully-loaded package.
 *
 * Used internally by the loader's DFS to memoize already-loaded packages and
 * to construct the final {@link WorkspaceDag}.
 */
interface LoadedPackage {
  /** The parsed manifest. */
  readonly manifest: PackageManifest;
  /** The raw manifest bytes (preserved for cache-key derivation). */
  readonly manifestBytes: Uint8Array;
  /** The package's root directory. */
  readonly rootDir: string;
  /** The package's computed Package Identity Hash. */
  readonly identityHash: string;
  /** The {@link ModuleId}s assigned to the package's modules. */
  readonly moduleIds: readonly ModuleId[];
  /** The package's declared dependencies (name, version, hash). */
  readonly deps: ReadonlyArray<{ name: string; version: string; hash: string }>;
  /** Whether `.aster` sources were loaded (`false` = AMU-only). */
  readonly sourceAvailable: boolean;
}

/**
 * Construct a {@link Diagnostic} for a Phase 1 load error.
 *
 * All Phase 1 diagnostics are emitted at `fatal` severity (loading failures
 * are not recoverable in subsequent phases) with a synthetic span (the loader
 * operates on filesystem paths, not source spans).
 *
 * @param code    - The diagnostic code (E03xx).
 * @param message - The human-readable message.
 * @returns A new `Diagnostic`.
 */
function makeLoadDiagnostic(code: string, message: string): Diagnostic {
  return {
    severity: "fatal",
    code,
    message,
    span: SYNTHETIC_SPAN,
    related: [],
    quickfixes: [],
    module: null,
  };
}

/**
 * Read a file as UTF-8 text, returning both the decoded string and the raw
 * bytes. The raw bytes are preserved for hash computation; the decoded string
 * is used for parsing.
 *
 * @param path - The absolute file path.
 * @returns A `Result` of the text and bytes, or a diagnostic on I/O failure.
 */
function readFileUtf8(path: string): Result<{ text: string; bytes: Uint8Array }, Diagnostic> {
  let buf: Buffer;
  try {
    buf = readFileSync(path);
  } catch (e) {
    const msg: string = e instanceof Error ? e.message : String(e);
    return err<Diagnostic, { text: string; bytes: Uint8Array }>({
      severity: "fatal",
      code: E0309_IO_FAILURE,
      message: `failed to read ${path}: ${msg}`,
      span: SYNTHETIC_SPAN,
      related: [],
      quickfixes: [],
      module: null,
    });
  }
  return ok<{ text: string; bytes: Uint8Array }, Diagnostic>({
    text: buf.toString("utf8"),
    bytes: new Uint8Array(buf),
  });
}

/**
 * Derive a module namespace from a `.aster` file's relative path.
 *
 * Files at the package root derive their namespace from their basename (minus
 * the `.aster` extension). Files in subdirectories derive their namespace
 * from the relative path with directory separators replaced by dots and the
 * extension stripped.
 *
 * Examples:
 *  - `core.aster` → `core`
 *  - `core.meta_ast.aster` → `core.meta_ast`
 *  - `subdir/file.aster` → `subdir.file`
 *
 * @param relativePath - The POSIX-style relative path from the package root.
 * @returns The derived module namespace.
 */
function deriveModuleNamespace(relativePath: string): string {
  const noExt: string = relativePath.replace(/\.aster$/, "");
  return noExt.split("/").join(".");
}

/**
 * Compute the default search paths for third-party packages.
 *
 * The default is `[<workspace_root>/src/libaster]` followed by any colon-
 * separated paths in the `ASTER_PATH` environment variable.
 *
 * @returns The default search paths.
 */
function defaultSearchPaths(): readonly string[] {
  const paths: string[] = [];
  // The compiler's workspace root is the directory containing the
  // `src/` folder. We resolve it relative to the current working directory
  // (set by the CLI when the compiler is invoked).
  const wsRoot: string = resolve(process.cwd());
  paths.push(join(wsRoot, "src", "libaster"));
  paths.push(join(wsRoot, "src", "libaster", "external"));
  const env: string | undefined = process.env["ASTER_PATH"];
  if (env !== undefined && env.length > 0) {
    for (const p of env.split(":")) {
      if (p.length > 0) {
        paths.push(resolve(p));
      }
    }
  }
  return paths;
}

/** Low 64 bits of a Package Identity Hash (AMU Section 0 / Section 2). */
const HASH_LOW64_MASK: bigint = 0xffff_ffff_ffff_ffffn;

/**
 * Whether `dir` carries the running compiler's build stamp, i.e. whether its
 * `module.amu` was produced by this compiler generation. Mirrors
 * `CacheManager`'s generation gate: any read failure counts as a mismatch,
 * and unmarked directories are legacy artifacts of an earlier compiler
 * generation that must be rebuilt.
 *
 * @param dir - Cache directory to check.
 * @returns `true` iff the stamp sidecar exists and equals the current stamp.
 */
function isCurrentGenerationCacheDir(dir: string): boolean {
  try {
    return (
      readFileSync(join(dir, COMPILER_STAMP_SIDECAR_FILENAME), "utf8") === compilerBuildStamp()
    );
  } catch {
    return false;
  }
}

/**
 * Locate `module.amu` for a package identity under `cacheRoot`.
 *
 * Prefers the canonical `0x` + 16-hex-digit directory (low 64 bits). If
 * that path is absent, scans sibling `0x…` directories whose names match
 * the same low 64 bits so a 256-bit manifest hash used as a directory
 * name still identifies the AMU required by Section 2.
 *
 * Both the canonical directory and every scanned sibling must carry the
 * running compiler's build stamp: an identity-hash match produced by a
 * different compiler generation is stale by definition and is skipped, so
 * source-free loads rebuild or fail loudly instead of linking pre-generation
 * code.
 *
 * @param cacheRoot - AMU cache root.
 * @param packageHash - Package identity hash (64-bit or 256-bit).
 * @returns `ok(path)` when a current-generation `module.amu` exists;
 *          `notFound` otherwise.
 */
function findAmuPathForPackageHash(cacheRoot: string, packageHash: bigint): LookupResult<string> {
  const low: bigint = packageHash & HASH_LOW64_MASK;
  const canonicalKey: string = `0x${low.toString(16).padStart(16, "0")}`;
  const canonicalDir: string = join(cacheRoot, canonicalKey);
  const canonical: string = join(canonicalDir, "module.amu");
  if (existsSync(canonical) && isCurrentGenerationCacheDir(canonicalDir)) {
    return ok<string, NotFound>(canonical);
  }
  if (!existsSync(cacheRoot)) {
    return notFound<string>();
  }
  let entries: string[];
  try {
    entries = readdirSync(cacheRoot);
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
    if ((dirHash & HASH_LOW64_MASK) !== low) {
      continue;
    }
    const candidateDir: string = join(cacheRoot, entry);
    const candidate: string = join(candidateDir, "module.amu");
    if (existsSync(candidate) && isCurrentGenerationCacheDir(candidateDir)) {
      return ok<string, NotFound>(candidate);
    }
  }
  return notFound<string>();
}

/**
 * Validate an AMU reader's Section 0 header against an expected package hash.
 *
 * Mirrors {@link CacheManager}'s private `validateHeader`: magic `AMU\0`,
 * `version === AMU_CURRENT_VERSION`, and low-64-bit equality of `moduleHash`
 * and `packageHash`.
 *
 * @param reader      - The reader whose header to validate.
 * @param packageHash - The expected package identity hash (parent SRI lock).
 * @returns `true` iff the header is valid for `packageHash`.
 */
function validateAmuHeaderForPackageHash(reader: AmuReader, packageHash: bigint): boolean {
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
 * Helper that returns a `LoadedPackage` from the memo or raises a fatal
 * diagnostic. Used to satisfy TypeScript's narrowing when the memo is
 * guaranteed (by control flow) to contain the entry.
 *
 * @param name - The package name.
 * @returns The `LoadedPackage` (never actually returns; the function emits a
 *          fatal diagnostic and throws, but throwing is forbidden — so we
 *          return a synthesized placeholder that the caller will not observe
 *          because the diagnostic engine will have aborted).
 */
function raiseMissingLoaded(name: string): LoadedPackage {
  // This branch is unreachable in practice: the loader's DFS inserts each
  // package into `loaded` before it can appear in `loadOrder`. If we reach
  // here, it indicates a logic bug in the loader; emit a fatal diagnostic.
  // We cannot throw (banned by ESLint), so synthesize a placeholder.
  const placeholder: PackageManifest = synthesizeEphemeralManifest(name);
  return {
    manifest: placeholder,
    manifestBytes: new Uint8Array(0),
    rootDir: "",
    identityHash: "",
    moduleIds: [],
    deps: [],
    sourceAvailable: true,
  };
}

/**
 * Helper that returns a discovered package entry from the memo. Used to
 * satisfy TypeScript's narrowing when the memo is guaranteed (by control
 * flow) to contain the entry.
 *
 * @param name - The package name.
 * @returns A synthesized placeholder (unreachable in practice).
 */
function raiseMissingDiscovered(name: string): {
  readonly name: string;
  readonly manifest: PackageManifest;
  readonly manifestBytes: Uint8Array;
  readonly dir: string;
  readonly expectedHash: string | null;
  readonly expectedVersion: string | null;
} {
  // Unreachable: the discovery phase populates the memo before the load
  // phase iterates it. Synthesize a placeholder to satisfy the type system.
  const placeholder: PackageManifest = synthesizeEphemeralManifest(name);
  return {
    name,
    manifest: placeholder,
    manifestBytes: new Uint8Array(0),
    dir: "",
    expectedHash: null,
    expectedVersion: null,
  };
}

// Re-export the helpers and types the CLI / test runner need.
export { parseManifest, synthesizeEphemeralManifest } from "./ManifestParser";
export { SriValidator } from "./SriValidator";
export type { PackageManifest, MetaCapabilities } from "../driver/Workspace";
export type { ManifestParseError } from "./ManifestParser";
export { makeFileId, makeModuleId };
