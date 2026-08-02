/**
 * @file Workspace.ts
 * @module asterc.driver.workspace
 *
 * Memory representation of packages, modules, and file assets.
 *
 * Per §6.5 and §7 of the AsterToCTranspilerImplementationMasterPlan, the
 * `Workspace` is the in-memory representation of the loaded package DAG, the
 * module table, and the file table. It is constructed by Phase 1
 * (`PackageLoader`) and consumed by every subsequent phase via the
 * {@link Driver}'s query providers.
 *
 * The workspace owns three interlocking tables:
 *  - {@link Workspace.fileTable}: maps a {@link FileId} (the file index stored
 *    in every {@link SourceSpan}) to its absolute path and UTF-8 source text.
 *  - {@link Workspace.moduleTable}: maps a {@link ModuleId} to its
 *    {@link ModuleEntry} (owning package, namespace path, source files).
 *  - {@link Workspace.packageTable}: maps a package name to its
 *    {@link PackageEntry} (manifest, modules, dependency edges).
 *
 * Phase 1 (Milestone 1) populates this structure from disk. For Milestone 0,
 * the structure and the file-table resolver are provided so the
 * {@link DiagnosticEngine} and {@link Driver} can operate.
 */

import { FileId, makeFileId } from "../common/Span";
import { ModuleId, makeModuleId } from "../common/Symbol";

/**
 * The security capabilities a package is granted (Spec §14.6.1 / §14.6.3).
 *
 * These are the meta-function escape hatches a package's `meta fun`s may use.
 * They default to `false` and must be explicitly granted in the
 * `package.manifest`.
 *
 * Phase 9 item 1: the active capability set for a meta function is always
 * taken from the **defining package** of that function, never from the
 * build-root package. CLI `--allow-meta-*` overrides (Phase 9 item 3 /
 * Spec §14.6.4) apply only to synthesized ephemeral single-file packages.
 */
export interface MetaCapabilities {
  /** Whether `meta fun`s may read environment variables. */
  readonly readEnv: boolean;
  /** Whether `meta fun`s may access the filesystem. */
  readonly filesystem: boolean;
  /** Whether `meta fun`s may access the network. */
  readonly network: boolean;
}

/**
 * All-denied capability set (Phase 9 default / fail-closed).
 */
export const DENIED_META_CAPABILITIES: MetaCapabilities = {
  readEnv: false,
  filesystem: false,
  network: false,
};

/**
 * The structural record parsed from a `package.manifest` (Spec §14.6.1, §7.1).
 *
 * `package.manifest` files are NOT Aster source code; they are evaluated by the
 * dedicated `ManifestParser` (Phase 1).
 */
export interface PackageManifest {
  /** The package's name. */
  readonly name: string;
  /** The Package Identity Hash (Merkle lock, §14.6.5); absent until computed. */
  readonly hash: string | null;
  /** The SemVer version string. */
  readonly version: string;
  /** Whether the package builds a library or an executable. */
  readonly target: "library" | "executable";
  /** The allowed module namespace list (Namespace Firewall, §14.6.2). */
  readonly modules: readonly string[];
  /** The dependency SRI hash locks (§14.6.5). */
  readonly dependencies: ReadonlyMap<string, { readonly version: string; readonly hash: string }>;
  /** The granted meta capabilities. */
  readonly metaCapabilities: MetaCapabilities;
}

/**
 * A single source file registered in the workspace.
 */
export interface FileEntry {
  /** The file's {@link FileId}. */
  readonly id: FileId;
  /** The absolute filesystem path. */
  readonly path: string;
  /** The raw UTF-8 source text. */
  readonly text: string;
}

/**
 * A single module registered in the workspace.
 *
 * A module corresponds to one `module` declaration and owns one or more
 * `.aster` source files (§6.1).
 */
export interface ModuleEntry {
  /** The module's {@link ModuleId}. */
  readonly id: ModuleId;
  /** The owning package's name. */
  readonly packageName: string;
  /** The module's namespace path (e.g. `"core.meta.ast"`). */
  readonly namespace: string;
  /** The {@link FileId}s of this module's source files, in load order. */
  readonly fileIds: readonly FileId[];
}

/**
 * A single package registered in the workspace.
 */
export interface PackageEntry {
  /** The package's manifest. */
  readonly manifest: PackageManifest;
  /** The {@link ModuleId}s of this package's modules. */
  readonly moduleIds: readonly ModuleId[];
  /** The on-disk directory the package was loaded from. */
  readonly rootDir: string;
  /**
   * Whether `.aster` source files were loaded for this package.
   *
   * `false` when the package was loaded AMU-only (Phase 8 source-free
   * dependency path: source tree unavailable / denied; Sec5 intercepts only).
   */
  readonly sourceAvailable: boolean;
}

/**
 * The in-memory workspace: the loaded DAG of packages, modules, and files.
 */
export class Workspace {
  /** Maps package name -> {@link PackageEntry}. */
  private readonly packages: Map<string, PackageEntry> = new Map();
  /** Maps {@link ModuleId} (as number) -> {@link ModuleEntry}. */
  private readonly modules: Map<number, ModuleEntry> = new Map();
  /** Maps {@link FileId} (as number) -> {@link FileEntry}. */
  private readonly files: Map<number, FileEntry> = new Map();
  /** The next file ID to allocate. */
  private nextFileId: number = 1;
  /** The next module ID to allocate. */
  private nextModuleId: number = 0;
  /** The name of the root package (the one the CLI was invoked on). */
  private rootPackageName: string | null;

  /**
   * Construct an empty workspace.
   */
  public constructor() {
    this.rootPackageName = null;
  }

  /**
   * Register a package and return its {@link PackageEntry}. If a package with
   * the same name is already registered, the existing entry is returned
   * unchanged.
   *
   * @param manifest - The package's manifest.
   * @param rootDir  - The on-disk directory the package was loaded from.
   * @returns The registered {@link PackageEntry}.
   */
  public registerPackage(
    manifest: PackageManifest,
    rootDir: string,
    sourceAvailable: boolean = true,
  ): PackageEntry {
    const existing: PackageEntry | undefined = this.packages.get(manifest.name);
    if (existing !== undefined) {
      return existing;
    }
    const entry: PackageEntry = { manifest, moduleIds: [], rootDir, sourceAvailable };
    this.packages.set(manifest.name, entry);
    if (this.rootPackageName === null) {
      this.rootPackageName = manifest.name;
    }
    return entry;
  }

  /**
   * Register a module under a package and return its {@link ModuleEntry}.
   *
   * @param packageName - The owning package's name.
   * @param namespace   - The module's namespace path.
   * @param filePaths   - The absolute paths of the module's source files.
   * @param fileTexts   - The UTF-8 source text of each file, parallel to
   *                      `filePaths`.
   * @returns The registered {@link ModuleEntry}.
   */
  public registerModule(
    packageName: string,
    namespace: string,
    filePaths: readonly string[],
    fileTexts: readonly string[],
  ): ModuleEntry {
    const id: ModuleId = makeModuleId(this.nextModuleId);
    this.nextModuleId += 1;
    const fileIds: FileId[] = [];
    for (let i: number = 0; i < filePaths.length; i++) {
      const fid: FileId = makeFileId(this.nextFileId);
      this.nextFileId += 1;
      const text: string = fileTexts[i] ?? "";
      this.files.set(fid, {
        id: fid,
        path: filePaths[i] ?? "",
        text,
      });
      fileIds.push(fid);
    }
    const entry: ModuleEntry = {
      id,
      packageName,
      namespace,
      fileIds,
    };
    this.modules.set(id, entry);
    const pkg: PackageEntry | undefined = this.packages.get(packageName);
    if (pkg !== undefined) {
      const updated: PackageEntry = {
        manifest: pkg.manifest,
        rootDir: pkg.rootDir,
        sourceAvailable: pkg.sourceAvailable,
        moduleIds: [...pkg.moduleIds, id],
      };
      this.packages.set(packageName, updated);
    }
    return entry;
  }

  /**
   * Look up a {@link PackageEntry} by name.
   *
   * @param name - The package name.
   * @returns The entry, or `undefined` if not registered.
   */
  public getPackage(name: string): PackageEntry | undefined {
    return this.packages.get(name);
  }

  /**
   * Look up a {@link ModuleEntry} by {@link ModuleId}.
   *
   * @param id - The module ID.
   * @returns The entry, or `undefined` if not registered.
   */
  public getModule(id: ModuleId): ModuleEntry | undefined {
    return this.modules.get(id);
  }

  /**
   * Look up a {@link FileEntry} by {@link FileId}.
   *
   * @param id - The file ID.
   * @returns The entry, or `undefined` if not registered.
   */
  public getFile(id: FileId): FileEntry | undefined {
    return this.files.get(id);
  }

  /**
   * Resolve a {@link FileId} to its display path (for the diagnostic
   * formatter). Returns `"<unknown>"` for unregistered IDs.
   *
   * @param id - The file ID as a raw number.
   * @returns The display path.
   */
  public resolveFilePath(id: number): string {
    const entry: FileEntry | undefined = this.files.get(id);
    return entry === undefined ? "<unknown>" : entry.path;
  }

  /**
   * All registered packages, in insertion order.
   */
  public get allPackages(): readonly PackageEntry[] {
    return Array.from(this.packages.values());
  }

  /**
   * All registered modules, in insertion order.
   */
  public get allModules(): readonly ModuleEntry[] {
    return Array.from(this.modules.values());
  }

  /**
   * The name of the root package (the one the CLI was invoked on), or `null`
   * if no package has been registered.
   */
  public get rootPackage(): string | null {
    return this.rootPackageName;
  }

  /**
   * Whether a registered package has loadable `.aster` sources.
   *
   * Unregistered names return `true` (fail-open for callers that have not
   * yet consulted the package table); AMU-only packages return `false`.
   *
   * @param packageName - Package name as registered by {@link registerPackage}.
   * @returns `true` when source is available or the package is unknown.
   */
  public isPackageSourceAvailable(packageName: string): boolean {
    const entry: PackageEntry | undefined = this.packages.get(packageName);
    if (entry === undefined) {
      return true;
    }
    return entry.sourceAvailable;
  }

  /**
   * The total number of registered files.
   */
  public get fileCount(): number {
    return this.files.size;
  }
}
