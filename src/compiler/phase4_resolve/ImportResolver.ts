/**
 * @file ImportResolver.ts
 * @module asterc.phase4_resolve.import_resolver
 *
 * File-local import resolution (Master Plan §10.1, Spec §6.2).
 *
 * The `ImportResolver` processes a single `RawModule`'s top-level `use`
 * declarations and produces a `FileLocalScope` capturing every name the
 * file imports. Per Spec §6.2, imports are strictly file-scoped — even when
 * a module spans multiple files, each file must explicitly import the names
 * it uses.
 *
 * Supported import forms (Spec §18 `ImportDecl`):
 *
 * - `use Module.path` — binds the final segment of `path` to the path itself.
 * - `use Module.path.{Item1, Item2 as Renamed}` — selective import with
 *   optional renaming. Each `Item` becomes a top-level name in this file.
 * - `use Module.path as Alias` — binds `Alias` to the path.
 * - `pub use ...` — re-exports the imported name (still recorded here as a
 *   local binding; the `pub` modifier is preserved on the declaration for
 *   the module-level scope).
 *
 * Collision handling (Spec §4.6 / Plan §10.1): two imports binding the same
 * name into the SAME namespace of the same file-local scope produce
 * `E0303: Ambiguous import — use 'as' to rename`. Because an import's
 * namespace is only knowable after cross-module resolution, the collision
 * check runs in `NameBinder` at bind time, per resolved namespace.
 *
 * AMU interaction (§14.2, §14.3.1): when an import targets an upstream
 * precompiled package, the query engine automatically loads its `.amu` file
 * via `AmuReader`. For Milestone 3, we record the import path; the actual
 * AMU section-1/3 read happens when `signature_of` or `lswr_resolve` demands
 * the imported item (Phase 5+).
 */

import type { ImportDecl, Path, PathSegment, RawModule } from "../phase3_parser/AstNodes";
import type { SourceSpan } from "../common/Span";
import type { DefId, ModuleId } from "../common/Symbol";
import { builtinDefIdByName } from "../common/Builtins";

/**
 * A single resolved import binding introduced by a `use` declaration.
 *
 * Records the local name, the namespace the binding belongs to, the path
 * being imported, and (for selective imports) the specific item name within
 * the path. The actual `DefId` is resolved lazily by the `NameBinder` when
 * it walks the import list against the module's `DefTable`.
 */
export interface ImportBinding {
  /** The local name introduced by this import (post-rename). */
  readonly localName: string;
  /** The path being imported. */
  readonly path: Path;
  /**
   * For selective imports (`use Path.{Item}`), the specific item name within
   * the path. `null` for whole-path imports (`use Path` or `use Path as Alias`).
   */
  readonly itemName: string | null;
  /** Where the `use` declaration appears. */
  readonly span: SourceSpan;
  /** Whether the import was `pub use` (re-export). */
  readonly isPub: boolean;
  /**
   * Whether the `use` declaration carries `@allow(unused)`, silencing
   * Spec §14.5.2 unused-import warnings for every name it introduces.
   */
  readonly allowUnused: boolean;
}

/**
 * The set of imports introduced by a single file, plus a flag indicating
 * whether any import collisions were detected.
 *
 * The `NameBinder` consumes the `bindings` array and resolves each to a
 * `DefId` (possibly by demanding `surface_def_table` of the imported module).
 */
export interface FileLocalScope {
  /** The module ID this file-local scope belongs to. */
  readonly moduleId: ModuleId;
  /** All import bindings introduced by the file's `use` declarations, in source order. */
  readonly imports: readonly ImportBinding[];
}

/**
 * The diagnostic code emitted when two imports bind the same name into the
 * same namespace of the same file-local scope (Spec §4.6, §6.2).
 */
export const E0303_AMBIGUOUS_IMPORT: string = "E0303";

/**
 * The diagnostic code emitted when a `use` declaration names a module path
 * that does not resolve to any registered module in the workspace.
 */
export const E0310_UNRESOLVED_IMPORT: string = "E0310";

/**
 * A single import-resolution diagnostic.
 *
 * The `ImportResolver` collects these and returns them alongside the
 * `FileLocalScope`; the `NameBinder` propagates them through the query
 * result.
 */
export interface ImportResolveError {
  /** The diagnostic code. */
  readonly code: string;
  /** Human-readable message. */
  readonly message: string;
  /** Source span of the offending `use` declaration. */
  readonly span: SourceSpan;
}

/**
 * Determine whether a `use` declaration is `pub use` (re-export) by inspecting
 * its modifiers.
 *
 * @param decl - The `ImportDecl`.
 * @returns `true` iff the declaration has a `pub` visibility modifier.
 */
function isPubUse(decl: ImportDecl): boolean {
  for (const m of decl.modifiers) {
    if (m.kind === "Visibility") {
      return m.visibility.kind !== "Private";
    }
  }
  return false;
}

/**
 * Extract the final segment name of a `Path`, used as the default local name
 * for `use Path` imports (Spec §6.2: "use Module.path" binds the final path
 * segment).
 *
 * @param path - The path.
 * @returns The final segment name, or `""` if the path is empty.
 */
function finalSegmentName(path: Path): string {
  const segs: readonly PathSegment[] = path.segments;
  if (segs.length === 0) {
    return "";
  }
  return segs[segs.length - 1]!.name;
}

/**
 * Process a single `ImportDecl` and append its `ImportBinding`s to `out`.
 *
 * @param decl   - The `use` declaration.
 * @param out    - The accumulator for import bindings.
 * @param errors - The accumulator for resolution errors.
 */
/**
 * Whether a `use` declaration carries `@allow(unused)`.
 *
 * @param decl - The import declaration.
 * @returns `true` when unused-import warnings for its names are silenced.
 */
function importAllowsUnused(decl: ImportDecl): boolean {
  for (const attr of decl.attributes) {
    if (attr.name !== "allow") {
      continue;
    }
    for (const arg of attr.args) {
      if (
        arg.kind === "Path" &&
        arg.path.segments.length === 1 &&
        arg.path.segments[0]!.name === "unused"
      ) {
        return true;
      }
    }
  }
  return false;
}

function processImport(decl: ImportDecl, out: ImportBinding[], errors: ImportResolveError[]): void {
  const pub: boolean = isPubUse(decl);
  const allowUnused: boolean = importAllowsUnused(decl);
  const path: Path = decl.path;
  if (path.segments.length === 0) {
    errors.push({
      code: E0310_UNRESOLVED_IMPORT,
      message: "use declaration has an empty path",
      span: decl.span,
    });
    return;
  }
  if (decl.items !== null) {
    // Selective import: `use Path.{Item1, Item2 as Renamed}`.
    for (const item of decl.items) {
      const localName: string = item.alias ?? item.name;
      out.push({
        localName,
        path,
        itemName: item.name,
        span: item.span,
        isPub: pub,
        allowUnused,
      });
    }
    return;
  }
  if (decl.alias !== null) {
    // Whole-path rename: `use Path as Alias`.
    out.push({
      localName: decl.alias,
      path,
      itemName: null,
      span: decl.span,
      isPub: pub,
      allowUnused,
    });
    return;
  }
  // Plain `use Path`: binds the final segment name.
  const localName: string = finalSegmentName(path);
  out.push({
    localName,
    path,
    itemName: null,
    span: decl.span,
    isPub: pub,
    allowUnused,
  });
}

/**
 * Resolve all `use` declarations in a `RawModule` into a `FileLocalScope`.
 *
 * The resolution is purely lexical at this stage: it walks the import
 * declarations and extracts their bindings. The actual `DefId` resolution of
 * each binding's target happens in `NameBinder` (which has access to the
 * global `DefTable`), and it is ALSO where import-vs-import collisions are
 * detected: the namespace of an import is only knowable
 * after cross-module resolution, so the check runs per resolved namespace at
 * bind time (Plan §10.1 / Spec §4.6: two imports collide only when they bind
 * the same local name into the SAME namespace). The earlier lexical pre-pass
 * keyed on the local name alone over-rejected legal cross-namespace pairs
 * (a type `Foo` and a value `Foo` imported from two packages).
 *
 * Per Spec §6.2 ("Redundant Core Prelude Imports"), importing intrinsic types
 * like `I32`, `Text`, `Bool` from `core` is syntactically permitted but
 * semantically a no-op: the `NameBinder` always prefers the builtin `DefId`
 * over an imported one for these names. This resolver records the binding
 * unconditionally; the binder applies the prelude override.
 *
 * @param module   - The parsed module.
 * @param moduleId - The module's workspace ID.
 * @returns A `Result` of `FileLocalScope` or `ImportResolveError[]`.
 */
export function resolveFileImports(
  module: RawModule,
  moduleId: ModuleId,
): { readonly scope: FileLocalScope; readonly errors: ImportResolveError[] } {
  const bindings: ImportBinding[] = [];
  const errors: ImportResolveError[] = [];
  for (const decl of module.decls) {
    if (decl.kind === "Import") {
      processImport(decl, bindings, errors);
    }
  }
  return {
    scope: { moduleId, imports: bindings },
    errors,
  };
}

/**
 * Resolve a local import name to its `DefId` by looking up the imported
 * module's `DefTable` entry.
 *
 * This is the lazy resolution step performed by the `NameBinder` when it
 * walks the `FileLocalScope.imports` list. For prelude intrinsics (Spec §6.2
 * "Redundant Core Prelude Imports"), the builtin `DefId` is returned
 * directly, bypassing the imported module's table.
 *
 * @param binding       - The import binding.
 * @param moduleDefTable - Lookup function: `(moduleName, itemName) => DefId | null`.
 *                        Returns the `DefId` of `itemName` within `moduleName`,
 *                        or `null` if not found.
 * @returns The resolved `DefId`, or `null` if the import target could not
 *          be resolved.
 */
export function resolveImportTarget(
  binding: ImportBinding,
  moduleDefTable: (moduleName: string, itemName: string) => DefId | null,
): DefId | null {
  // Prelude override: if the import targets `core` and the item name is a
  // builtin, return the builtin DefId directly.
  const firstSeg: PathSegment | undefined = binding.path.segments[0];
  if (firstSeg !== undefined && firstSeg.name === "core") {
    const target: string = binding.itemName ?? finalSegmentName(binding.path);
    const builtin: DefId | null = builtinDefIdByName(target);
    if (builtin !== null) {
      return builtin;
    }
    // Also handle the case where the path is exactly `core.U8` etc.
    if (binding.itemName === null && binding.path.segments.length === 2) {
      const secondName: string = binding.path.segments[1]!.name;
      const b2: DefId | null = builtinDefIdByName(secondName);
      if (b2 !== null) {
        return b2;
      }
    }
  }
  // General case: look up the module's exports.
  if (binding.itemName !== null) {
    return moduleDefTable(firstSeg?.name ?? "", binding.itemName);
  }
  // Whole-path import: the final segment name is the item within the parent
  // module path.
  if (binding.path.segments.length < 2) {
    return moduleDefTable(firstSeg?.name ?? "", finalSegmentName(binding.path));
  }
  // For `use a.b.c`, look up `c` within `a.b`. The module-lookup API takes
  // only the top-level package name; deeper resolution is the binder's job.
  const moduleName: string = binding.path.segments[0]!.name;
  const itemName: string = binding.path.segments[binding.path.segments.length - 1]!.name;
  return moduleDefTable(moduleName, itemName);
}
