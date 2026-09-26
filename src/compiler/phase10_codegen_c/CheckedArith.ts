/**
 * @file CheckedArith.ts
 * @module asterc.phase10_codegen_c.checked_arith
 *
 * Single source of truth for §17.11 checked-arithmetic lowering (Master
 * Plan §1.1 bullet 1: "checked arithmetic MUST physically include runtime
 * overflow-checking logic"; §17.20 #1).
 *
 * Every route that inlines an `@intrinsic("+" | "-" | …)` operator — the
 * expression lowering's direct/generic/witness call paths AND the vtable
 * trampoline builder's existential-slot inlining — MUST dispatch through
 * {@link lowerCheckedArithHelper} BEFORE consulting the raw
 * `IntrinsicRegistry` callbacks. The registry's operator callbacks are
 * raw C `(a + b)` forms and its wrapping forms hardcode 64-bit casts;
 * both are correct ONLY for float operands (IEEE semantics, no overflow
 * trap mandated) and wrong for every integer width.
 */

import type { TypeId, TypeInterner, TypeRepr } from "../common/Types";
import { ok, notFound, type LookupResult, type NotFound } from "../common/Result";
import type { CTypeLayout } from "./CTypeLayout";

/**
 * Arithmetic operator intrinsic names that MUST route through the §17.11
 * checked runtime helpers (`_aster_add_<suffix>`, `_aster_wrap_add_<suffix>`,
 * …) — never the IntrinsicRegistry's raw C operator callbacks (Master Plan
 * §1.1 bullet 1: "checked arithmetic MUST physically include runtime
 * overflow-checking logic"; §17.20 #1).
 */
export const CHECKED_ARITH_INTRINSICS: ReadonlySet<string> = new Set([
  "+",
  "-",
  "*",
  "/",
  "%",
  "<<",
  ">>",
  "+%",
  "-%",
  "*%",
]);

/**
 * Map a C primitive type name to the `_aster_*_<suffix>` helper suffix
 * used by the RuntimeHeaders checked-arithmetic helpers.
 *
 * @param cTypeName - The C type name (e.g. `"int32_t"`, `"aster_I128_t"`).
 * @returns The helper suffix, or `NotFound` when the type is not an
 *          integer width with a dedicated helper.
 */
export function checkedArithHelperSuffix(cTypeName: string): LookupResult<string> {
  switch (cTypeName) {
    case "int8_t":
      return ok<string, NotFound>("i8");
    case "int16_t":
      return ok<string, NotFound>("i16");
    case "int32_t":
      return ok<string, NotFound>("i32");
    case "int64_t":
      return ok<string, NotFound>("i64");
    case "aster_I128_t":
      return ok<string, NotFound>("i128");
    case "intptr_t":
      return ok<string, NotFound>("isize");
    case "uint8_t":
      return ok<string, NotFound>("u8");
    case "uint16_t":
      return ok<string, NotFound>("u16");
    case "uint32_t":
      return ok<string, NotFound>("u32");
    case "uint64_t":
      return ok<string, NotFound>("u64");
    case "aster_U128_t":
      return ok<string, NotFound>("u128");
    case "size_t":
      return ok<string, NotFound>("usize");
    default: {
      return notFound<string>();
    }
  }
}

/**
 * The VALUE TypeId of an operand that arrives in pointer form.
 *
 * `Ref`/`MutBypass`/`Ptr`-typed conformance parameters lower to C
 * pointers; the intrinsic callbacks and the checked helpers operate on
 * VALUES, so the helper-dispatch TypeId must name the pointee. Applies
 * recursively (a `ref ref I64` parameter still names `I64` values).
 *
 * @param interner - The type interner.
 * @param tid      - The parameter's declared TypeId.
 * @returns The pointee TypeId, or `tid` when it is already a value type.
 */
export function valueTypeIdOf(interner: TypeInterner, tid: TypeId): TypeId {
  const repr: TypeRepr = interner.resolve(tid);
  if (repr.kind === "Ref" || repr.kind === "MutBypass" || repr.kind === "Ptr") {
    return valueTypeIdOf(interner, repr.inner);
  }
  return tid;
}

/**
 * Whether the given TypeId names a float primitive (F32/F64).
 *
 * Float operands are the ONLY legitimate fall-through from the checked
 * helpers to the IntrinsicRegistry's raw operator callbacks: §17.11
 * mandates overflow traps for integer arithmetic only, and IEEE +,-,*
 * on floats has no integer-wrap semantics to preserve.
 *
 * @param interner - The type interner.
 * @param tid      - The operand TypeId.
 * @returns True when the type is an F32/F64 primitive.
 */
export function isFloatOperandType(interner: TypeInterner, tid: TypeId): boolean {
  const repr: TypeRepr = interner.resolve(tid);
  return repr.kind === "Primitive" && (repr.prim === "F32" || repr.prim === "F64");
}

/**
 * Emit a checked arithmetic helper call for an `@intrinsic` operator.
 *
 * This is the SINGLE dispatch every `@intrinsic` arithmetic inlining must
 * consult BEFORE the IntrinsicRegistry callback (§17.11 / §1.1 bullet 1 /
 * §17.20 no-fallback). Integer widths dispatch to the width-correct
 * runtime helper — including the wrapping `+%`/`-%`/`*%` helpers for all
 * ten widths, i128/u128 included — instead of the raw C operators and
 * 64-bit-hardcoded wrap casts the registry callbacks emit.
 *
 * @param interner      - The type interner.
 * @param layout        - The C layout helper (TypeId → C type name).
 * @param intrinsicName - The intrinsic name (e.g. `"+"`, `"<<"`
 * @param args          - The lowered C value arguments (exactly 2).
 * @param argTypeIds    - The VALUE TypeIds of the arguments (see
 *                      {@link valueTypeIdOf}); index 0 (the LHS) selects
 *                      the helper width.
 * @returns The checked helper C expression, or `NotFound` when the
 *          intrinsic is not an arithmetic intrinsic, the arity/type
 *          information is missing, or the LHS has no dedicated helper
 *          (callers then consult {@link isFloatOperandType}: a float
 *          operand may use the registry's IEEE callback; anything else
 *          must fail closed per §17.20).
 */
export function lowerCheckedArithHelper(
  interner: TypeInterner,
  layout: CTypeLayout,
  intrinsicName: string,
  args: readonly string[],
  argTypeIds: readonly TypeId[],
): LookupResult<string> {
  if (args.length !== 2 || argTypeIds.length < 2) {
    return notFound<string>();
  }
  const lhsExpr: string = args[0]!;
  const rhsExpr: string = args[1]!;
  // Resolve the operand type from the first argument (the LHS).
  const lhsTypeId: TypeId = argTypeIds[0]!;
  const lhsRepr: TypeRepr = interner.resolve(lhsTypeId);
  if (lhsRepr.kind !== "Primitive") {
    return notFound<string>();
  }
  const lhsLayout = layout.layoutOf(lhsTypeId);
  const cTypeName: string = lhsLayout.cTypeName;
  const suffixRes: LookupResult<string> = checkedArithHelperSuffix(cTypeName);
  if (!suffixRes.ok) {
    return notFound<string>();
  }
  const suffix: string = suffixRes.value;
  switch (intrinsicName) {
    case "+":
      return ok<string, NotFound>(`_aster_add_${suffix}(${lhsExpr}, ${rhsExpr})`);
    case "-":
      return ok<string, NotFound>(`_aster_sub_${suffix}(${lhsExpr}, ${rhsExpr})`);
    case "*":
      return ok<string, NotFound>(`_aster_mul_${suffix}(${lhsExpr}, ${rhsExpr})`);
    case "/":
      return ok<string, NotFound>(`_aster_div_${suffix}(${lhsExpr}, ${rhsExpr})`);
    case "%":
      return ok<string, NotFound>(`_aster_rem_${suffix}(${lhsExpr}, ${rhsExpr})`);
    case "<<":
      return ok<string, NotFound>(`_aster_shl_${suffix}(${lhsExpr}, ${rhsExpr})`);
    case ">>":
      return ok<string, NotFound>(`_aster_shr_${suffix}(${lhsExpr}, ${rhsExpr})`);
    case "+%":
      return ok<string, NotFound>(`_aster_wrap_add_${suffix}(${lhsExpr}, ${rhsExpr})`);
    case "-%":
      return ok<string, NotFound>(`_aster_wrap_sub_${suffix}(${lhsExpr}, ${rhsExpr})`);
    case "*%":
      return ok<string, NotFound>(`_aster_wrap_mul_${suffix}(${lhsExpr}, ${rhsExpr})`);
    default: {
      return notFound<string>();
    }
  }
}
