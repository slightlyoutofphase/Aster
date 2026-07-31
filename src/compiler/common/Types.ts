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
 * This is the LITERAL union mandated by §3.5 of the implementation plan. Every
 * variant is `readonly` to satisfy the §3.1 "plain discriminated-union object"
 * architectural constraint, and no variant is left out: every Aster type-system
 * construct maps to exactly one of these variants.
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
 *  - `Sum.arms` is normalized sorted.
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
    const key: string = fingerprintTypeRepr(repr);
    const existing: TypeId | undefined = this.byKey.get(key);
    if (existing !== undefined) {
      return existing;
    }
    const id: TypeId = makeTypeId(this.byId.length);
    this.byId.push(repr);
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
      return `F:(${repr.params.map((a) => a as number).join(",")})->${repr.ret as number}{${repr.raises.map((a) => a as number).join(",")}}`;
    case "Sum": {
      const sorted: string[] = repr.arms
        .map((a) => a as number)
        .sort()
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
      const ifaces: string[] = repr.interfaces
        .map((i) => `${i.defId as number}[${i.args.map((a) => a as number).join(",")}]`)
        .sort();
      const bounds: string[] = repr.assocBounds
        .map(
          (b) =>
            `${b.assocDefId as number}[${b.args.map((a) => a as number).join(",")}]=${b.type as number}`,
        )
        .sort();
      return `An:${ifaces.join("&")}|${bounds.join(";")}`;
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
