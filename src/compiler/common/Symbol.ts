/**
 * @file Symbol.ts
 * @module asterc.common.symbol
 *
 * Global `DefId` allocation, symbol tracking, and taxonomy.
 *
 * Per §3.4 of the AsterToCTranspilerImplementationMasterPlan, every named
 * entity in the program receives a globally unique {@link DefId} (an opaque
 * branded integer). All cross-phase references use `DefId`, never raw string
 * names — this mirrors Aster's compiler-internal canonical ID model from
 * Spec §14.3 and is what makes demand-driven query memoization possible.
 *
 * The ID space is partitioned into two regions:
 *
 *  1. **Canonical space** (`>= 0`): top-level exports and canonical module
 *     items. These map 1:1 to AMU Canonical IDs and are serialized into the
 *     `.amu` Section 3 Export Interface.
 *  2. **Ephemeral space** (`< 0`): local variables inside function blocks,
 *     closures, and expression-level macro expansions. Ephemeral IDs are never
 *     serialized to the `.amu` — they exist only in the in-memory query graph
 *     for the duration of a single compilation.
 *
 * Partitioning prevents identifier collisions during concurrent expression-level
 * typechecking and macro expansion.
 */

import { SourceSpan, SYNTHETIC_SPAN } from "./Span";

/**
 * A globally unique identifier for a named entity (function, struct, local,
 * generic parameter, interface, etc.).
 *
 * Branded so a raw `number` cannot be accidentally substituted. The numeric
 * value is non-negative for canonical (serializable) entities and strictly
 * negative for ephemeral (local, non-serialized) entities.
 */
export type DefId = number & { readonly __brand: "DefId" };

/**
 * An opaque identifier for a single compiled module within the workspace.
 *
 * A `ModuleId` indexes into the {@link Workspace}'s module table. It is used
 * by the query engine as a cache key (e.g. `mir_of_module(ModuleId)`) and by
 * the {@link DiagnosticEngine}'s Taint Registry to track which modules have
 * produced error-level diagnostics (§6.3, §14.10).
 *
 * Defined here (rather than in `driver/Workspace.ts`) to avoid a circular
 * dependency: `DiagnosticEngine` needs the type for its Taint Registry, while
 * `Workspace` needs `DiagnosticEngine` for error reporting.
 */
export type ModuleId = number & { readonly __brand: "ModuleId" };

/**
 * Construct a branded {@link ModuleId} from a raw numeric index.
 *
 * @param raw - The raw module-table index.
 * @returns A branded `ModuleId`.
 */
export function makeModuleId(raw: number): ModuleId {
  return raw as ModuleId;
}

/**
 * The lowest canonical {@link DefId}. Canonical IDs are non-negative.
 */
export const FIRST_CANONICAL_DEF_ID: DefId = 0 as DefId;

/**
 * The first ephemeral {@link DefId} (the start of the negative ID space).
 *
 * Ephemeral IDs count downwards from `-1` so they never collide with canonical
 * IDs and never need to be reconciled with the AMU Canonical ID space.
 */
export const FIRST_EPHEMERAL_DEF_ID: DefId = -1 as DefId;

/**
 * Construct a branded {@link DefId} from a raw integer.
 *
 * @param raw - The raw integer (negative for ephemeral IDs, non-negative for
 *              canonical IDs).
 * @returns A branded `DefId`.
 */
export function makeDefId(raw: number): DefId {
  return raw as DefId;
}

/**
 * Determine whether a {@link DefId} is in the canonical (serializable) space.
 *
 * @param id - The DefId to test.
 * @returns `true` iff `id` is non-negative.
 */
export function isCanonical(id: DefId): boolean {
  return id >= 0;
}

/**
 * Determine whether a {@link DefId} is in the ephemeral (local-only) space.
 *
 * @param id - The DefId to test.
 * @returns `true` iff `id` is negative.
 */
export function isEphemeral(id: DefId): boolean {
  return id < 0;
}

/**
 * A monotonic allocator for {@link DefId} values.
 *
 * The compiler maintains a single canonical allocator (for top-level / module
 * items) and one ephemeral allocator per function body / macro expansion
 * (for locals). Allocators are intentionally plain monotonic counters; they hold mutable
 * state but the {@link DefId} values they mint are immutable.
 */
export class DefIdAllocator {
  /** The next ID this allocator will hand out. */
  private next: number;

  /**
   * Construct an allocator.
   *
   * @param start - The first ID to allocate. Use {@link FIRST_CANONICAL_DEF_ID}
   *                for canonical allocators, or {@link FIRST_EPHEMERAL_DEF_ID}
   *                for ephemeral allocators (which count downwards).
   * @param descending - When `true`, the allocator counts downwards (used for
   *                     the ephemeral space). Defaults to `false`.
   */
  public constructor(start: DefId, descending = false) {
    this.next = start;
    this.descending = descending;
  }

  /** Whether this allocator counts downwards (ephemeral space). */
  private readonly descending: boolean;

  /**
   * Allocate the next fresh {@link DefId}.
   *
   * @returns A new, previously-unissued `DefId`.
   */
  public alloc(): DefId {
    const id: DefId = this.next as DefId;
    this.next = this.descending ? this.next - 1 : this.next + 1;
    return id;
  }

  /**
   * The ID this allocator will hand out next (without allocating it).
   */
  public peek(): DefId {
    return this.next as DefId;
  }
}

/**
 * High-level taxonomy of named entities.
 *
 * Used by the name binder and diagnostic engine to produce precise messages
 * (e.g. "cannot find function `foo` in this scope" vs "cannot find type `foo`").
 * Mirrors the declaration categories defined in Spec §6.
 */
export type SymbolKind =
  | "module"
  | "function"
  | "struct"
  | "enum"
  | "union"
  | "interface"
  | "typeAlias"
  | "opaqueType"
  | "constant"
  | "static"
  | "local"
  | "field"
  | "enumVariant"
  | "genericParam"
  | "associatedType"
  | "ffiDecl"
  | "intrinsic";

/**
 * A resolved symbol: the DefId, its kind, its source name, and where it was
 * declared.
 *
 * The {@link DefTable} (built by Phase 4) is a `Map<DefId, SymbolEntry>`.
 */
export interface SymbolEntry {
  /** The globally unique ID of this symbol. */
  readonly defId: DefId;
  /** The high-level kind of this symbol. */
  readonly kind: SymbolKind;
  /** The source-level name of this symbol (e.g. `"main"`, `"Vec"`). */
  readonly name: string;
  /** Where this symbol was declared; {@link SYNTHETIC_SPAN} for intrinsics. */
  readonly span: SourceSpan;
  /**
   * The DefId of the enclosing module, or `null` for symbols that are not
   * lexically nested inside a module (e.g. the module itself).
   */
  readonly parentModule: DefId | null;
}

/**
 * Construct a {@link SymbolEntry}.
 *
 * @param defId        - The symbol's globally unique ID.
 * @param kind         - The symbol's high-level kind.
 * @param name         - The source-level name.
 * @param span         - The declaration span.
 * @param parentModule - The enclosing module's DefId, or `null`.
 * @returns A new `SymbolEntry`.
 */
export function makeSymbolEntry(
  defId: DefId,
  kind: SymbolKind,
  name: string,
  span: SourceSpan,
  parentModule: DefId | null,
): SymbolEntry {
  return { defId, kind, name, span, parentModule };
}

/**
 * Construct a synthetic {@link SymbolEntry} for a compiler intrinsic that has
 * no physical source location.
 *
 * @param defId - The symbol's globally unique ID.
 * @param kind  - The symbol's high-level kind.
 * @param name  - The source-level name.
 * @returns A `SymbolEntry` whose span is {@link SYNTHETIC_SPAN} and whose
 *          `parentModule` is `null`.
 */
export function makeIntrinsicSymbolEntry(
  defId: DefId,
  kind: SymbolKind,
  name: string,
): SymbolEntry {
  return { defId, kind, name, span: SYNTHETIC_SPAN, parentModule: null };
}
