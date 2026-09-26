/**
 * @file Types.ts
 * @module asterc.common.types
 *
 * Canonical `TypeRepr` and `TypeId` representation schemas.
 *
 * Per §3.5 of the AsterToCTranspilerImplementationMasterPlan, after name
 * resolution every type is represented as a {@link TypeRepr} discriminated
 * union. `TypeRepr` values are interned (identical structural types always map
 * to the same canonical {@link TypeId}), enabling O(1) type equality.
 *
 * The set of variants here is the LITERAL set mandated by §3.5. No variant is
 * absent and none are invented: every Aster type-system construct maps to
 * exactly one of these variants.
 */

import { DefId } from "./Symbol";

/**
 * An interned handle to a canonical {@link TypeRepr}.
 *
 * `TypeId` is the currency of the type system: two types are structurally equal
 * iff their `TypeId`s are equal. The {@link TypeInterner} is the sole producer
 * of `TypeId` values.
 */
export type TypeId = number & { readonly __brand: "TypeId" };

/**
 * Construct a branded {@link TypeId} from a raw integer.
 *
 * @param raw - The raw integer handle.
 * @returns A branded `TypeId`.
 */
export function makeTypeId(raw: number): TypeId {
  return raw as TypeId;
}

/**
 * The implicit-prelude primitive types that are NOT given their own `TypeRepr`
 * variant. Per Spec §4.1, these are intrinsically defined and universally
 * available in every Aster module.
 *
 * `Void`, `Never`, `Task`, `MutBypass`, `Maybe`, and `Span` each have their own
 * dedicated `TypeRepr` variant (see {@link TypeRepr}); the remaining scalars
 * live here. `Byte` is structurally identical to `U8` (Spec §4.1) and is
 * therefore represented as `Primitive("U8")`.
 */
export type PrimitiveType =
  | "Bool"
  | "I8"
  | "I16"
  | "I32"
  | "I64"
  | "I128"
  | "U8"
  | "U16"
  | "U32"
  | "U64"
  | "U128"
  | "Isize"
  | "Usize"
  | "F32"
  | "F64"
  | "Char";

/**
 * A specific instantiated interface (e.g. `Parser[Text]`).
 *
 * The `args` array carries the interface's generic parameters, if any.
 */
export interface InterfaceInstance {
  /** The DefId of the base interface declaration. */
  readonly defId: DefId;
  /** Generic arguments, in declaration order. */
  readonly args: TypeId[];
}

/**
 * A bound on an associated type (e.g. `Element == U8`).
 *
 * Required to track generic associated type (GAT) instantiations.
 */
export interface AssocBound {
  /** The DefId of the `type Element` declaration inside the interface. */
  readonly assocDefId: DefId;
  /** Required to track GAT instantiations. */
  readonly args: TypeId[];
  /** The concrete type the associated type is bound to (e.g. `U8`). */
  readonly type: TypeId;
}

/**
 * The canonical type representation.
 *
 * This is the discriminated union mandated by §3.5 of the implementation
 * plan. Every variant is `readonly` to satisfy the §3.1 "plain
 * discriminated-union object" architectural constraint, and every Aster
 * type-system construct maps to exactly one of these variants.
 *
 * **Documented deviation from the §3.5 letter**: the
 * plan's literal union listing predates variant-qualified enum types and
 * does not include `EnumVariant`. The implementation requires per-variant
 * identity — `Maybe.some[T]` must be a distinct type from the full
 * `Maybe[T]` (variant constructors produce it; exhaustiveness and
 * layout consult it) — and `EnumVariant` is that representation. It is
 * interned like every other variant and is NOT an invented construct in
 * the §3.1 sense: it maps a real Aster type-system construct the plan's
 * listing simply predates. Every other variant below is exactly the §3.5
 * letter.
 */
export type TypeRepr =
  | { readonly kind: "Primitive"; readonly prim: PrimitiveType }
  | { readonly kind: "Struct"; readonly defId: DefId; readonly args: TypeId[] }
  | { readonly kind: "Enum"; readonly defId: DefId; readonly args: TypeId[] }
  | { readonly kind: "Ref"; readonly inner: TypeId; readonly mutable: boolean }
  | { readonly kind: "Ptr"; readonly inner: TypeId }
  | { readonly kind: "Tuple"; readonly elems: TypeId[] }
  | { readonly kind: "Array"; readonly elem: TypeId; readonly length: bigint }
  | { readonly kind: "Span"; readonly elem: TypeId }
  | {
      readonly kind: "Fn";
      readonly params: TypeId[];
      readonly ret: TypeId;
      readonly raises: TypeId[];
    }
  | { readonly kind: "Sum"; readonly arms: TypeId[] }
  | {
      readonly kind: "StructRecord";
      readonly fields: ReadonlyMap<string, TypeId>;
      readonly open: boolean;
    }
  | {
      readonly kind: "Any";
      readonly interfaces: ReadonlyArray<InterfaceInstance>;
      readonly assocBounds: ReadonlyArray<AssocBound>;
    }
  | { readonly kind: "Never" }
  | { readonly kind: "Void" }
  | { readonly kind: "TypeVar"; readonly id: number }
  | { readonly kind: "Task"; readonly result: TypeId }
  | { readonly kind: "MutBypass"; readonly inner: TypeId }
  | { readonly kind: "Maybe"; readonly inner: TypeId }
  | { readonly kind: "Union"; readonly defId: DefId; readonly args: TypeId[] }
  | { readonly kind: "Opaque"; readonly defId: DefId; readonly args: TypeId[] }
  | {
      readonly kind: "EnumVariant";
      readonly enumDefId: DefId;
      readonly variantName: string;
      readonly args: TypeId[];
    }
  | { readonly kind: "Error" };

/**
 * The {@link TypeRepr} discriminant string. Used as a type guard tag.
 */
export type TypeReprKind = TypeRepr["kind"];

/**
 * The interner that mints canonical {@link TypeId} handles for {@link TypeRepr}
 * values.
 *
 * Identical structural types always map to the same `TypeId`, so type equality
 * reduces to integer equality (O(1)). The interner maintains a deterministic
 * insertion order so the resulting `TypeId`s are stable across runs for a
 * given input program.
 *
 * Canonicalization rules enforced during construction (per §3.5):
 *  - `Any.interfaces` is canonically sorted FIRST by `defId` and THEN
 *    recursively by the `args` array.
 *  - `Any.assocBounds` is canonically sorted by `assocDefId`.
 *  - `Sum.arms` is normalized sorted — canonically, ALPHABETICALLY by
 *    each arm's structural fingerprint (Master Plan §17.5: "the variant
 *    ordering MUST be determined by sorting the canonical names of the
 *    types alphabetically to ensure stable layouts across module
 *    boundaries"). The canonical order is applied to the STORED repr,
 *    not merely the fingerprint key: layout tag numbering and every MIR
 *    arm-index consumer read the stored array, so an insertion-order
 *    stored array made `_tag` values depend on which module first
 *    constructed the sum.
 */
export class TypeInterner {
  /** Maps a structural fingerprint string to its canonical {@link TypeId}. */
  private readonly byKey: Map<string, TypeId> = new Map();
  /** Maps a {@link TypeId} back to its {@link TypeRepr} for inspection. */
  private readonly byId: TypeRepr[] = [];

  /**
   * Intern a {@link TypeRepr}, returning its canonical {@link TypeId}.
   *
   * @param repr - The structural type to intern.
   * @returns The canonical `TypeId` for `repr`.
   */
  public intern(repr: TypeRepr): TypeId {
    // Master Plan §17.5 / §3.5: a Sum's canonical form carries its arms
    // in alphabetical order of the arms' structural fingerprints. The
    // canonicalization happens HERE — on the stored repr — so the
    // fingerprint key and the stored array can never diverge: layout
    // (`layoutSum`) and MIR (`findSumArmIndex`, variant injection) all
    // index into the stored array and must agree on ONE order regardless
    // of which construction order reached the interner first (`I32 | Text`
    // vs `Text | I32`, module processing order). The Sum fingerprint
    // is order-independent (an arm-multiset key), so the canonicalized
    // repr's key equals the key of any insertion order — every order
    // unifies to the single canonical TypeId.
    const canonical: TypeRepr =
      repr.kind === "Sum"
        ? { kind: "Sum", arms: canonicalSumArmOrder(repr.arms, this.byId) }
        : repr;
    const key: string = fingerprintTypeRepr(canonical);
    const existing: TypeId | undefined = this.byKey.get(key);
    if (existing !== undefined) {
      return existing;
    }
    const id: TypeId = makeTypeId(this.byId.length);
    this.byId.push(canonical);
    this.byKey.set(key, id);
    return id;
  }

  /**
   * Look up the {@link TypeRepr} for a given {@link TypeId}.
   *
   * @param id - The canonical type handle.
   * @returns The `TypeRepr` for `id`.
   */
  public resolve(id: TypeId): TypeRepr {
    const repr: TypeRepr | undefined = this.byId[id as number];
    if (repr === undefined) {
      return { kind: "Error" };
    }
    return repr;
  }

  /**
   * The total number of interned types.
   */
  public get size(): number {
    return this.byId.length;
  }
}

/**
 * The canonical ordering key for a Sum arm: the arm's own structural
 * fingerprint (its canonical identity text, resolvable because arms are
 * interned before the sum that contains them). Alphabetical comparison
 * of these keys implements the Master Plan §17.5 mandate ("sorting the
 * canonical names of the types alphabetically") at the identity layer
 * the interner owns.
 *
 * @param arm  - The arm's TypeId (already interned).
 * @param byId - The interner's TypeId → repr table.
 * @returns The arm's canonical sort key.
 */
function sumArmSortKey(arm: TypeId, byId: readonly TypeRepr[]): string {
  const repr: TypeRepr | undefined = byId[arm as number];
  return repr !== undefined ? fingerprintTypeRepr(repr) : `?${arm as number}`;
}

/**
 * Canonicalize a Sum's arm order (Master Plan §17.5): arms sorted
 * alphabetically by their canonical keys, with the arm numeral as the
 * total-order tie-break so duplicate arms still order deterministically.
 * Pure — the input array is not mutated.
 *
 * @param arms - The Sum's arm TypeIds in construction order.
 * @param byId - The interner's TypeId → repr table.
 * @returns A new array with the arms in canonical order.
 */
function canonicalSumArmOrder(arms: readonly TypeId[], byId: readonly TypeRepr[]): TypeId[] {
  const keyed: { readonly arm: TypeId; readonly key: string }[] = arms.map((arm) => ({
    arm,
    key: sumArmSortKey(arm, byId),
  }));
  keyed.sort((a, b) =>
    a.key < b.key ? -1 : a.key > b.key ? 1 : (a.arm as number) - (b.arm as number),
  );
  return keyed.map((k) => k.arm);
}

/**
 * Compute a deterministic structural fingerprint string for a {@link TypeRepr}.
 *
 * Two `TypeRepr` values produce the same fingerprint iff they are structurally
 * identical (after canonical sorting of `Any` and `Sum` components). This is
 * the key used by {@link TypeInterner}.
 *
 * @param repr - The type to fingerprint.
 * @returns A deterministic string fingerprint.
 */
export function fingerprintTypeRepr(repr: TypeRepr): string {
  switch (repr.kind) {
    case "Primitive":
      return `P:${repr.prim}`;
    case "Struct":
      return `S:${repr.defId as number}[${repr.args.map((a) => a as number).join(",")}]`;
    case "Enum":
      return `E:${repr.defId as number}[${repr.args.map((a) => a as number).join(",")}]`;
    case "Union":
      return `U:${repr.defId as number}[${repr.args.map((a) => a as number).join(",")}]`;
    case "Opaque":
      return `O:${repr.defId as number}[${repr.args.map((a) => a as number).join(",")}]`;
    case "Ref":
      return `R:${repr.inner as number}:${repr.mutable ? "m" : "s"}`;
    case "Ptr":
      return `*:${repr.inner as number}`;
    case "Tuple":
      return `T:${repr.elems.map((a) => a as number).join(",")}`;
    case "Array":
      return `A:${repr.elem as number}:${repr.length.toString()}`;
    case "Span":
      return `Sp:${repr.elem as number}`;
    case "Fn":
      // raises is a SET: sort numerically so two spellings of the same
      // raise set unify to one key regardless of construction order.
      return `F:(${repr.params.map((a) => a as number).join(",")})->${repr.ret as number}{${repr.raises
        .map((a) => a as number)
        .sort((a, b) => a - b)
        .join(",")}}`;
    case "Sum": {
      // defId-numeric sort: bare `.sort()` on numbers is lexicographic
      // (`[1,10,2]`), so the canonical order was string-ordered, not
      // defId-ordered. The stored Sum repr is already canonicalized by
      // `canonicalSumArmOrder`; the numeric sort keeps this key
      // order-independent even for a caller that bypasses interning.
      const sorted: string[] = repr.arms
        .map((a) => a as number)
        .sort((a, b) => a - b)
        .map((n) => n.toString());
      return `Su:${sorted.join("|")}`;
    }
    case "StructRecord": {
      const pairs: string[] = [];
      for (const [name, tid] of repr.fields) {
        pairs.push(`${name}:${tid as number}`);
      }
      pairs.sort();
      return `Sr:${repr.open ? "+" : "-"}{${pairs.join(",")}}`;
    }
    case "Any": {
      // defId-numeric canonical order (string sorts compared defIds
      // lexicographically: defId 10 before defId 9). Full key string is
      // the deterministic tie-break for a repeated defId.
      const ifacePairs: { readonly defId: number; readonly key: string }[] = repr.interfaces.map(
        (i) => ({
          defId: i.defId,
          key: `${i.defId as number}[${i.args.map((a) => a as number).join(",")}]`,
        }),
      );
      ifacePairs.sort((a, b) => a.defId - b.defId || (a.key < b.key ? -1 : a.key > b.key ? 1 : 0));
      const boundPairs: { readonly defId: number; readonly key: string }[] = repr.assocBounds.map(
        (b) => ({
          defId: b.assocDefId,
          key: `${b.assocDefId as number}[${b.args.map((a) => a as number).join(",")}]=${b.type as number}`,
        }),
      );
      boundPairs.sort((a, b) => a.defId - b.defId || (a.key < b.key ? -1 : a.key > b.key ? 1 : 0));
      return `An:${ifacePairs.map((p) => p.key).join("&")}|${boundPairs.map((p) => p.key).join(";")}`;
    }
    case "Never":
      return "N";
    case "Void":
      return "V";
    case "TypeVar":
      return `Tv:${repr.id}`;
    case "Task":
      return `Tk:${repr.result as number}`;
    case "MutBypass":
      return `Mb:${repr.inner as number}`;
    case "Maybe":
      return `My:${repr.inner as number}`;
    case "EnumVariant":
      return `Ev:${repr.enumDefId as number}.${repr.variantName}[${repr.args.map((a) => a as number).join(",")}]`;
    case "Error":
      return "Err";
  }
}

/**
 * Convenience constructor for a primitive {@link TypeRepr}.
 *
 * @param prim - The primitive type name.
 * @returns A `Primitive` `TypeRepr`.
 */
export function primType(prim: PrimitiveType): TypeRepr {
  return { kind: "Primitive", prim };
}

/**
 * Convenience constructor for the `Error` (poison) {@link TypeRepr}.
 *
 * Per §6.3, any operation involving an `Error` type natively evaluates to
 * `Error` without emitting new diagnostics, allowing the compiler to continue
 * analyzing the rest of the AST.
 *
 * @returns The `Error` `TypeRepr`.
 */
export function errorType(): TypeRepr {
  return { kind: "Error" };
}

/**
 * Convenience constructor for the `Void` {@link TypeRepr}.
 *
 * @returns The `Void` `TypeRepr`.
 */
export function voidType(): TypeRepr {
  return { kind: "Void" };
}

/**
 * Convenience constructor for the `Never` {@link TypeRepr}.
 *
 * @returns The `Never` `TypeRepr`.
 */
export function neverType(): TypeRepr {
  return { kind: "Never" };
}
