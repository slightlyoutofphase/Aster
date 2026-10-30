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

import { notFound, type NotFound, type LookupResult, ok } from "./Result";
import { DefId, makeDefId } from "./Symbol";
import { PrimitiveType } from "./Types";

/**
 * The first DefId reserved for builtin intrinsics in the **session** DefId
 * space (not an AMU Canonical ID).
 *
 * Canonical module-item DefIds are allocated starting from `0` by the
 * {@link DefIdAllocator}, so the builtin block is placed well clear of
 * ordinary module items. At AMU write time these are remapped into
 * Spec §14.3.1 Intrinsic-Space Canonical IDs via {@link encodeIntrinsicId}.
 */
export const FIRST_BUILTIN_DEF_ID: DefId = makeDefId(0x7000_0000);

/**
 * Spec §14.3.1 / Master Plan §18.2 high-2-bit partition of a 32-bit
 * Canonical ID (AMU Section 5 linkage):
 *
 *  - `00` Intrinsic Space — compiler primitives (payload = primitive index)
 *  - `01` Local Space — index into this AMU's Section 3 export interface
 *  - `10` Foreign Space — index into the Foreign Symbol Table (Section 2b)
 *
 * Prefer {@link CANONICAL_SPACE_MASK} / {@link isIntrinsicCanonicalId} over
 * the legacy single-bit {@link INTRINSIC_SPACE_BIT} alias.
 */
export const CANONICAL_SPACE_MASK: number = 0xc000_0000;
/** Intrinsic Canonical ID space tag (`00`). */
export const CANONICAL_INTRINSIC: number = 0x0000_0000;
/** Local (Section 3) Canonical ID space tag (`01`). */
export const CANONICAL_LOCAL: number = 0x4000_0000;
/** Foreign (Section 2b) Canonical ID space tag (`10`). */
export const CANONICAL_FOREIGN: number = 0x8000_0000;
/** Payload bits of a partitioned Canonical ID. */
export const CANONICAL_PAYLOAD_MASK: number = 0x3fff_ffff;

/**
 * Legacy alias of {@link CANONICAL_FOREIGN} retained for call sites that
 * previously treated a single high bit as the space marker. New code must
 * use the three-way Spec §14.3.1 partition helpers above.
 */
export const INTRINSIC_SPACE_BIT: number = CANONICAL_FOREIGN;

/**
 * High-2-bit space tag of a Canonical ID as an unsigned 32-bit value.
 *
 * JavaScript's `&` operator converts operands to signed i32, so
 * `x & 0xC000_0000` for a Foreign ID is `-2147483648`, which is not
 * `===` {@link CANONICAL_FOREIGN} (`2147483648`). Always unsigned-shift
 * the mask result before comparing to the space constants.
 *
 * @param canonicalId - Raw 32-bit ID.
 * @returns `CANONICAL_INTRINSIC`, `CANONICAL_LOCAL`, or `CANONICAL_FOREIGN`.
 */
function canonicalSpaceTag(canonicalId: number): number {
  return ((canonicalId >>> 0) & CANONICAL_SPACE_MASK) >>> 0;
}

/**
 * Determine whether a Canonical ID belongs to the Intrinsic Space
 * (Spec §14.3.1 high bits `00`).
 *
 * @param canonicalId - The raw 32-bit canonical ID from an AMU file.
 * @returns `true` iff the ID is in Intrinsic Space.
 */
export function isIntrinsicSpace(canonicalId: number): boolean {
  return canonicalSpaceTag(canonicalId) === CANONICAL_INTRINSIC >>> 0;
}

/**
 * Whether `canonicalId` is a partitioned Intrinsic-Space ID with a
 * non-zero payload (compiler primitive). Session DefId `0` is also
 * Intrinsic-tagged with payload 0 and is **not** treated as a primitive.
 *
 * @param canonicalId - Raw 32-bit ID.
 * @returns `true` for Intrinsic-space primitives.
 */
export function isIntrinsicCanonicalId(canonicalId: number): boolean {
  const raw: number = canonicalId >>> 0;
  return (
    canonicalSpaceTag(raw) === CANONICAL_INTRINSIC >>> 0 && (raw & CANONICAL_PAYLOAD_MASK) !== 0
  );
}

/**
 * Whether `canonicalId` is a Local-Space ID (Section 3 index).
 *
 * @param canonicalId - Raw 32-bit ID.
 * @returns `true` for Local Space.
 */
export function isLocalCanonicalId(canonicalId: number): boolean {
  return canonicalSpaceTag(canonicalId) === CANONICAL_LOCAL >>> 0;
}

/**
 * Whether `canonicalId` is a Foreign-Space ID (Section 2b index).
 *
 * @param canonicalId - Raw 32-bit ID.
 * @returns `true` for Foreign Space.
 */
export function isForeignCanonicalId(canonicalId: number): boolean {
  return canonicalSpaceTag(canonicalId) === CANONICAL_FOREIGN >>> 0;
}

/**
 * Strip the space tag from a Canonical ID, yielding the payload index.
 *
 * @param canonicalId - A partitioned Canonical ID.
 * @returns The payload (intrinsic index, Sec3 index, or Sec2b index).
 */
export function canonicalPayload(canonicalId: number): number {
  return (canonicalId >>> 0) & CANONICAL_PAYLOAD_MASK;
}

/**
 * Strip the intrinsic-space tag from a Canonical ID, yielding the primitive
 * index (Spec §14.3.1 Intrinsic Space payload).
 *
 * @param canonicalId - A raw 32-bit canonical ID known to be in intrinsic space.
 * @returns The zero-based intrinsic primitive index.
 */
export function intrinsicIndex(canonicalId: number): number {
  return canonicalPayload(canonicalId);
}

/**
 * Encode a primitive index as an AMU Canonical ID in the Intrinsic Space.
 *
 * @param index - Non-zero intrinsic primitive index (0 is reserved / invalid).
 * @returns The 32-bit Intrinsic-Space Canonical ID.
 */
export function encodeIntrinsicId(index: number): number {
  const payload: number = index & CANONICAL_PAYLOAD_MASK;
  return (CANONICAL_INTRINSIC | payload) >>> 0;
}

/**
 * Encode a Section 3 export index as a Local-Space Canonical ID.
 *
 * @param section3Index - Zero-based index into the sorted Section 3 table.
 * @returns Local-Space Canonical ID.
 */
export function encodeLocalCanonicalId(section3Index: number): number {
  return (CANONICAL_LOCAL | (section3Index & CANONICAL_PAYLOAD_MASK)) >>> 0;
}

/**
 * Encode a Section 2b foreign-symbol index as a Foreign-Space Canonical ID.
 *
 * @param foreignTableIndex - Zero-based index into the Foreign Symbol Table.
 * @returns Foreign-Space Canonical ID.
 */
export function encodeForeignCanonicalId(foreignTableIndex: number): number {
  return (CANONICAL_FOREIGN | (foreignTableIndex & CANONICAL_PAYLOAD_MASK)) >>> 0;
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
  /**
   * When `false`, the entry is only an extend/conform key for a built-in
   * type constructor (`ptr T`, `ref T`, `mut T`, `[T; N]`, Spec §4.2 /
   * §6.10). It is registered in the DefTable but not inserted into the
   * prelude scope, because those spellings are type constructors rather
   * than nominal type names.
   */
  readonly visibleInPrelude: boolean;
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
    // `Bytes` is structurally a `Span[Byte]` view (Spec §4.1). Like `Text`,
    // it resolves to the `Span[U8]` TypeRepr in both annotation position
    // (`SignatureCheck.builtinTypeRepr`) and as the builtin's self type
    // (`SignatureCheck.intrinsicTypeRepr`). It carries no generic
    // parameters of its own.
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
 * Built-in type constructors that have no nominal declaration.
 *
 * Spec §4.2 / §6.10: `extend ptr T`, `extend ref T`, `extend mut T`, and
 * `extend [T; N]` bind the canonical parameter `T` (and `const N: Nat`
 * for arrays) on the constructor itself. These entries are appended
 * after every pre-existing builtin so Intrinsic-Space indices of the
 * primitives, intrinsic types, and intrinsic functions stay stable.
 *
 * They are not prelude names (`visibleInPrelude: false`).
 */
const CONSTRUCTOR_TYPES: readonly (readonly [
  name: string,
  genericParamNames: readonly string[],
])[] = [
  ["ptr", ["T"]],
  ["ref", ["T"]],
  ["mut", ["T"]],
  ["array", ["T", "N"]],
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
      visibleInPrelude: true,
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
      visibleInPrelude: true,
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
      visibleInPrelude: true,
    });
    next += 1;
  }

  for (const [name, genericParamNames] of CONSTRUCTOR_TYPES) {
    entries.push({
      defId: makeDefId(next),
      kind: "intrinsicType",
      name,
      prim: null,
      genericParamNames,
      visibleInPrelude: false,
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
 * @returns The DefId for that primitive, or `null` when no builtin entry
 *   is registered for it (callers fail closed).
 */
export function builtinDefIdForPrim(prim: PrimitiveType): DefId | null {
  const e: BuiltinEntry | undefined = PRIMITIVE_BUILTINS.get(prim);
  // The previous miss path returned FIRST_BUILTIN_DEF_ID —
  // Bool's DefId — silently. `PrimitiveType` is a closed union and
  // `BUILTINS` registers an entry for every member, so a miss is an
  // internal invariant violation; returning Bool's ID made every
  // conformance lookup for the offending primitive resolve against
  // Bool's methods (silent wrong behavior). The lookup is now total
  // over the registered set and callers fail closed on `null`.
  return e !== undefined ? e.defId : null;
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

/**
 * Intrinsic-space payload index of the single compiler-internal AST-arena
 * construction primitive / Phase 7 item 2).
 *
 * Placed high in the 30-bit payload so it cannot collide with sequential
 * session DefIds (`0…N`) that share the Intrinsic high-bits tag `00` before
 * AMU remapping. This is **not** a source-level language keyword and is
 * **not** listed in {@link INTRINSIC_FN_NAMES}; QuoteExpander emits MIR
 * Calls to {@link AST_ARENA_CONSTRUCT_DEFID} only.
 */
export const AST_ARENA_CONSTRUCT_INTRINSIC_INDEX: number = 0x3f00_0100;

/**
 * Canonical DefId of the single AST-arena construction primitive in
 * Intrinsic Canonical-ID Space Phase 7 item 2).
 *
 * Quote-constructor MIR calls this DefId with:
 * `(categoryCode: Int, variantKind: Str, ...fieldOperands)`.
 * MetaVm executes it; there is no per-AST-variant intrinsic.
 */
export const AST_ARENA_CONSTRUCT_DEFID: DefId = makeDefId(
  encodeIntrinsicId(AST_ARENA_CONSTRUCT_INTRINSIC_INDEX),
);

/**
 * Builtin-table index encoded as an Intrinsic-Space Canonical ID
 * (Phase 7 item 2). Session {@link FIRST_BUILTIN_DEF_ID} values are mapped
 * through this at AMU write time.
 *
 * @param builtinTableIndex - Index into {@link BUILTINS} (0-based).
 * @returns Intrinsic Canonical ID for that builtin.
 */
export function encodeBuiltinIntrinsicCanonicalId(builtinTableIndex: number): number {
  // Builtin primitives occupy payload slots 1..BUILTINS.length (slot 0 unused).
  return encodeIntrinsicId(builtinTableIndex + 1);
}

/**
 * Resolve an Intrinsic-Space payload to a session builtin DefId, if it
 * encodes a {@link BUILTINS} entry.
 *
 * @param payload - Canonical payload from {@link intrinsicIndex}.
 * @returns `LookupResult<DefId>` — succeeds with the session builtin DefId
 *   if the payload encodes a {@link BUILTINS} entry (or the AST-arena
 *   construction primitive), or fails with `NotFound` otherwise.
 */
export function sessionBuiltinDefIdFromIntrinsicPayload(payload: number): LookupResult<DefId> {
  if (payload === AST_ARENA_CONSTRUCT_INTRINSIC_INDEX) {
    return ok<DefId, NotFound>(AST_ARENA_CONSTRUCT_DEFID);
  }
  if (payload >= 1 && payload <= BUILTINS.length) {
    return ok<DefId, NotFound>(BUILTINS[payload - 1]!.defId);
  }
  return notFound<DefId>();
}

/**
 * Map a session builtin DefId to its Intrinsic-Space Canonical ID payload
 * index (for AMU write).
 *
 * @param defId - Session DefId.
 * @returns `LookupResult<number>` — succeeds with the builtin table index
 *   (or the AST-arena construction intrinsic index) if `defId` is a
 *   {@link BUILTINS} entry, or fails with `NotFound` otherwise.
 */
export function builtinTableIndexOfDefId(defId: DefId): LookupResult<number> {
  if (defId === AST_ARENA_CONSTRUCT_DEFID) {
    return ok<number, NotFound>(AST_ARENA_CONSTRUCT_INTRINSIC_INDEX);
  }
  for (let i: number = 0; i < BUILTINS.length; i++) {
    if (BUILTINS[i]!.defId === defId) {
      return ok<number, NotFound>(i);
    }
  }
  return notFound<number>();
}
