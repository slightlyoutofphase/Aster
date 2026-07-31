/**
 * @file Builtins.ts
 * @module asterc.common.builtins
 *
 * Hardcoded `DefId` allocations for intrinsic language primitives.
 *
 * Per §4.1 of the Aster language specification, a fixed set of types and
 * operations are intrinsically defined by the compiler and universally
 * available in every Aster module (the "Implicit Prelude"). Per the module map
 * (§4), this module owns the hardcoded `DefId` allocations for those
 * intrinsics.
 *
 * The {@link BUILTINS} table reserves a contiguous block of canonical DefIds
 * starting at {@link FIRST_BUILTIN_DEF_ID}. These IDs are stable across all
 * compilations, which lets the AMU Section 3 Export Interface refer to them
 * directly without a per-module name lookup.
 *
 * The 32-bit AMU Canonical ID space is explicitly partitioned via bit-masking
 * (§18.2 Section 5): Intrinsic Space (compiler primitives), Local Space, and
 * Foreign Space. {@link INTRINSIC_SPACE_BIT} is the high bit that marks an ID
 * as belonging to the intrinsic space.
 */

import { DefId, makeDefId } from "./Symbol";
import { PrimitiveType } from "./Types";

/**
 * The first DefId reserved for builtin intrinsics.
 *
 * Canonical module-item DefIds are allocated starting from `0` by the
 * {@link DefIdAllocator}, so the builtin block is placed at the top of the
 * canonical space to keep it well clear of ordinary module items.
 */
export const FIRST_BUILTIN_DEF_ID: DefId = makeDefId(0x4000_0000);

/**
 * The high bit marking an AMU Canonical ID as belonging to the Intrinsic Space.
 *
 * Per §18.2 (Section 5), the 32-bit integer space is partitioned via
 * bit-masking: IDs with this bit set are intrinsics, local IDs are plain
 * indices into Section 3, and foreign IDs are indices into the Foreign Symbol
 * Table.
 */
export const INTRINSIC_SPACE_BIT: number = 0x8000_0000;

/**
 * Determine whether a Canonical ID belongs to the Intrinsic Space.
 *
 * @param canonicalId - The raw 32-bit canonical ID from an AMU file.
 * @returns `true` iff the intrinsic-space bit is set.
 */
export function isIntrinsicSpace(canonicalId: number): boolean {
  return (canonicalId & INTRINSIC_SPACE_BIT) !== 0;
}

/**
 * Strip the intrinsic-space bit from a Canonical ID, yielding the local index
 * into the {@link BUILTINS} table.
 *
 * @param canonicalId - A raw 32-bit canonical ID known to be in intrinsic space.
 * @returns The zero-based index into {@link BUILTINS}.
 */
export function intrinsicIndex(canonicalId: number): number {
  return canonicalId & ~INTRINSIC_SPACE_BIT;
}

/**
 * Encode a builtin index as an AMU Canonical ID in the Intrinsic Space.
 *
 * @param index - The zero-based index into {@link BUILTINS}.
 * @returns The 32-bit Canonical ID with the intrinsic-space bit set.
 */
export function encodeIntrinsicId(index: number): number {
  return (index | INTRINSIC_SPACE_BIT) >>> 0;
}

/**
 * The kinds of builtin entities the compiler intrinsically defines.
 */
export type BuiltinKind = "primitiveType" | "intrinsicFn" | "intrinsicType";

/**
 * A single builtin entry: its reserved DefId, its kind, its name, and (for
 * primitive types) the corresponding {@link PrimitiveType}.
 */
export interface BuiltinEntry {
  /** The reserved DefId for this builtin. */
  readonly defId: DefId;
  /** Whether this builtin is a primitive type, an intrinsic function, etc. */
  readonly kind: BuiltinKind;
  /** The source-level name of the builtin (e.g. `"U8"`, `"panic"`). */
  readonly name: string;
  /** For primitive types, the {@link PrimitiveType}; `null` otherwise. */
  readonly prim: PrimitiveType | null;
  /**
   * For intrinsic types that are generic (e.g. `Maybe[T]`, `Span[T]`,
   * `Bytes`, `Task[T]`, `MutBypass[T]`, `Type[T]`), the list of generic
   * parameter names the type accepts. The binder uses this to bind the
   * generic params into the Self scope when entering an `extend` block
   * for a builtin type (Spec §6.10 "Implicit Generic Inheritance").
   * Empty for non-generic builtins.
   */
  readonly genericParamNames: readonly string[];
}

/**
 * The reserved DefId for each builtin primitive type, keyed by name.
 *
 * These are allocated contiguously immediately after {@link FIRST_BUILTIN_DEF_ID}.
 */
const PRIMITIVE_BUILTIN_NAMES: readonly (readonly [PrimitiveType, string])[] = [
  ["Bool", "Bool"],
  ["I8", "I8"],
  ["I16", "I16"],
  ["I32", "I32"],
  ["I64", "I64"],
  ["I128", "I128"],
  ["U8", "U8"],
  ["U16", "U16"],
  ["U32", "U32"],
  ["U64", "U64"],
  ["U128", "U128"],
  ["Isize", "Isize"],
  ["Usize", "Usize"],
  ["F32", "F32"],
  ["F64", "F64"],
  ["Char", "Char"],
];

/**
 * The names of the compiler intrinsic functions (operations whose lowering is
 * hardwired by the C code generator, per §17).
 *
 * These are allocated contiguously after the primitive-type block.
 *
 * This list MUST stay in sync with the `INTRINSIC_FN_NAMES` constant in
 * `src/compiler/phase4_resolve/NameBinder.ts` so that every name
 * registered in the global `DefTable` via `registerIntrinsics` is also
 * present in `BUILTINS_BY_NAME` for `CfgBuilder.extractCalleeDefId`'s
 * builtin-table fallback. A name present in one list but not the other
 * causes calls to that intrinsic to fail to resolve, producing
 * unknown-callee placeholders in the generated C.
 */
const INTRINSIC_FN_NAMES: readonly string[] = [
  "panic",
  "array_len",
  "span_len",
  "span_ptr",
  // `clone` / `drop` are not compiler intrinsics. Copying goes through
  // the `Duplicate` interface (`duplicate`); cleanup goes through
  // `Finalizer` (`finalize`). Hardcoding them as identity / no-op
  // intrinsics skipped user conformances.
  "size_of",
  "align_of",
  "type_info",
  "spawn",
  "await",
  "yield_now",
  // C-like intrinsics (Master Plan §16.3.1). These are recognized by
  // the parser and typechecker inherently (registered as builtin DefIds
  // in BUILTINS_BY_NAME and bound in the prelude module scope by
  // NameBinder.bindPrelude). Each is hardwired by the C code generator
  // via IntrinsicRegistry.registerBuiltinIntrinsics.
  "addr",
  "offset_of",
  "volatile_read",
  "volatile_write",
  // Architectural intrinsic (Master Plan §17.20 #4). Lowers to a
  // direct MutBypass[T] struct initialization via the
  // `@intrinsic("mut_bypass_new")` attribute path.
  "mut_bypass_new",
];

/**
 * A compiler intrinsic type that is NOT a primitive scalar. Each entry pairs
 * the type's source-level name with the list of generic parameter names the
 * type accepts (empty for non-generic types).
 *
 * The generic parameter names are used by the Phase 4 name binder to bind
 * the type's generic params into the Self scope of any `extend` block that
 * targets the builtin (Spec §6.10 "Implicit Generic Inheritance"). Given
 * `extend Maybe do ... end`, the binder binds `T` in the extend's scope,
 * since `Maybe[T]` is the canonical intrinsic form (Spec §4.1).
 */
const INTRINSIC_TYPES: readonly (readonly [name: string, genericParamNames: readonly string[]])[] =
  [
    ["Void", []],
    ["Never", []],
    ["Text", []],
    // `Bytes` is structurally a `Span[Byte]` view (Spec §4.1) but has its
    // own `TypeRepr` variant. It carries no generic parameters of its own.
    ["Bytes", []],
    // `Span[T]` is a fat-pointer view over a contiguous run of `T`.
    ["Span", ["T"]],
    // `Task[T]` is the async task handle for a task producing `T`.
    ["Task", ["T"]],
    // `Type[T]` is the reflective type-handle of `T` (used by `T.info()`).
    ["Type", ["T"]],
    // `MutBypass[T]` is the interior-mutability cell (Spec §6.7).
    ["MutBypass", ["T"]],
    // `Maybe[T]` is the optional-value enum (Spec §4.1, §6.5).
    ["Maybe", ["T"]],
    // `Byte` is a core compiler type alias for `U8` (Spec §4.1). It is
    // provided purely for semantic signaling in API signatures (e.g.,
    // distinguishing raw memory/string buffers from standard numeric
    // integers), but is structurally and mathematically identical to
    // `U8`. The builtin is registered so that `Byte` is universally
    // available without an explicit `use` from `core`.
    ["Byte", []],
    // `Self` is a special intrinsic type name that resolves, within the
    // body of a struct / enum / union / interface / extend / conform
    // declaration, to the implementing type's `DefId`. Surface binding
    // (Phase 4) binds `Self` to this reserved placeholder `DefId` so that
    // boundary type-resolution does not emit spurious `E0312` diagnostics;
    // signature checking (Phase 5) rewrites `Self` references to the
    // correct per-context `DefId` when computing canonical `TypeRepr`s.
    ["Self", []],
    // `Nat` is a compile-time natural number type for const generics
    // (Spec §4.1). It is NOT a runtime primitive and must not lower to C.
    ["Nat", []],
  ];

/**
 * The full, ordered table of builtin entries.
 *
 * Primitive types come first, then intrinsic types, then intrinsic functions.
 * The order is fixed so that the AMU Canonical ID encoding is stable across
 * compiler versions.
 */
function buildBuiltinTable(): readonly BuiltinEntry[] {
  const entries: BuiltinEntry[] = [];
  let next: number = FIRST_BUILTIN_DEF_ID;

  for (const [prim, name] of PRIMITIVE_BUILTIN_NAMES) {
    entries.push({
      defId: makeDefId(next),
      kind: "primitiveType",
      name,
      prim,
      genericParamNames: [],
    });
    next += 1;
  }

  for (const [name, genericParamNames] of INTRINSIC_TYPES) {
    entries.push({
      defId: makeDefId(next),
      kind: "intrinsicType",
      name,
      prim: null,
      genericParamNames,
    });
    next += 1;
  }

  for (const name of INTRINSIC_FN_NAMES) {
    entries.push({
      defId: makeDefId(next),
      kind: "intrinsicFn",
      name,
      prim: null,
      genericParamNames: [],
    });
    next += 1;
  }

  return entries;
}

/**
 * The immutable builtin table.
 */
export const BUILTINS: readonly BuiltinEntry[] = buildBuiltinTable();

/**
 * A map from builtin name to its {@link BuiltinEntry}.
 */
export const BUILTINS_BY_NAME: ReadonlyMap<string, BuiltinEntry> = (() => {
  const m: Map<string, BuiltinEntry> = new Map();
  for (const e of BUILTINS) {
    m.set(e.name, e);
  }
  return m;
})();

/**
 * A map from {@link PrimitiveType} to its {@link BuiltinEntry}.
 */
export const PRIMITIVE_BUILTINS: ReadonlyMap<PrimitiveType, BuiltinEntry> = (() => {
  const m: Map<PrimitiveType, BuiltinEntry> = new Map();
  for (const e of BUILTINS) {
    if (e.prim !== null) {
      m.set(e.prim, e);
    }
  }
  return m;
})();

/**
 * A map from a builtin's reserved {@link DefId} to its {@link BuiltinEntry}.
 *
 * Used by Phase 5 (`SignatureCheck`) to look up a builtin intrinsic type's
 * `genericParamNames` when resolving the signature of an extend-block method
 * that targets the builtin (Spec §6.10 "Implicit Generic Inheritance").
 * For builtin intrinsic generic types like `Maybe[T]`, `Span[T]`, `Task[T]`,
 * `MutBypass[T]`, and `Type[T]`, the builtin's reserved DefId is the only
 * stable identifier available; the type's `T` parameter has no source-level
 * declaration, so its name must be retrieved from this table.
 */
export const BUILTINS_BY_DEFID: ReadonlyMap<DefId, BuiltinEntry> = (() => {
  const m: Map<DefId, BuiltinEntry> = new Map();
  for (const e of BUILTINS) {
    m.set(e.defId, e);
  }
  return m;
})();

/**
 * Look up the reserved {@link DefId} for a named builtin.
 *
 * @param name - The builtin's source-level name.
 * @returns The DefId, or `null` if no builtin has that name.
 */
export function builtinDefIdByName(name: string): DefId | null {
  const e: BuiltinEntry | undefined = BUILTINS_BY_NAME.get(name);
  return e === undefined ? null : e.defId;
}

/**
 * Look up the reserved {@link DefId} for a {@link PrimitiveType}.
 *
 * @param prim - The primitive type.
 * @returns The DefId for that primitive.
 */
export function builtinDefIdForPrim(prim: PrimitiveType): DefId {
  const e: BuiltinEntry | undefined = PRIMITIVE_BUILTINS.get(prim);
  if (e === undefined) {
    return FIRST_BUILTIN_DEF_ID;
  }
  return e.defId;
}

/**
 * Determine whether a {@link DefId} falls within the reserved builtin range
 * (`[FIRST_BUILTIN_DEF_ID, FIRST_BUILTIN_DEF_ID + BUILTINS.length)`).
 *
 * Used by the Phase 4 name binder to detect when a scope binding was
 * introduced by the prelude (rather than by a user declaration), so that a
 * user declaration with the same name can override the prelude binding
 * silently (per Spec §6.2 "Redundant Core Prelude Imports").
 *
 * @param defId - The DefId to test.
 * @returns `true` iff `defId` is one of the reserved builtin DefIds.
 */
export function isBuiltinDefId(defId: DefId): boolean {
  const raw: number = defId;
  return raw >= FIRST_BUILTIN_DEF_ID && raw < FIRST_BUILTIN_DEF_ID + BUILTINS.length;
}
