/**
 * @file SumInjection.ts
 * @module asterc.phase10_codegen_c.sum_injection
 *
 * Spec §6.4 anonymous-sum injection — the single shared implementation used
 * by every value-consumption site that must store an arm-typed value into a
 * Sum-typed destination:
 *
 *   - assignment destinations (`CStmtLowering.tryAssignSumInjection`),
 *   - synchronous returns of Sum-declared functions (sync half),
 *   - async poll `_result` / Result-record `_ok` stores (async half),
 *   - aggregate-literal fields whose declared type is a Sum.
 *
 * Every site that consumes an arm-typed value into a Sum destination MUST go
 * through {@link buildSumArmInjection}; a raw scalar/pointer store into a Sum
 * C struct is either invalid C (gcc: "incompatible types when assigning") or,
 * inside a brace initializer, silently brace-elided into the struct's first
 * member (the discriminant) — a wrong-data store. There is no context in
 * which storing an arm value into a Sum destination without the tag stamp is
 * correct.
 */

import type { PrimitiveType, TypeId, TypeInterner, TypeRepr } from "../common/Types";
import type { Operand } from "../mir/MirNodes";
import type { CTypeLayout } from "./CTypeLayout";
import { ok, notFound, type LookupResult, type NotFound } from "../common/Result";

/**
 * Whether a primitive is an integer (signed or unsigned), used for the
 * sum-injection arm fallback when a literal's stamped width differs from
 * the destination arm (e.g. an `I64`-stamped literal into a `U32` arm).
 *
 * @param prim - Primitive kind.
 * @returns `true` for integer primitives.
 */
export function isIntegerPrimitive(prim: PrimitiveType): boolean {
  switch (prim) {
    case "I8":
    case "I16":
    case "I32":
    case "I64":
    case "I128":
    case "Isize":
    case "U8":
    case "U16":
    case "U32":
    case "U64":
    case "U128":
    case "Usize":
    case "Char":
      return true;
    case "Bool":
    case "F32":
    case "F64":
      return false;
  }
}

/**
 * Structural equality for Sum arm matching: TypeId identity, then
 * primitive / Span / Maybe / Ref-Peeled structural equality.
 *
 * @param interner - The type interner.
 * @param a - First TypeId.
 * @param b - Second TypeId.
 * @returns `true` when the arms should be treated as the same.
 */
export function sumArmTypesEqual(interner: TypeInterner, a: TypeId, b: TypeId): boolean {
  if ((a as number) === (b as number)) {
    return true;
  }
  let aRepr: TypeRepr = interner.resolve(a);
  let bRepr: TypeRepr = interner.resolve(b);
  while (aRepr.kind === "Ref" || aRepr.kind === "Ptr") {
    aRepr = interner.resolve(aRepr.inner);
  }
  while (bRepr.kind === "Ref" || bRepr.kind === "Ptr") {
    bRepr = interner.resolve(bRepr.inner);
  }
  if (aRepr.kind === "Primitive" && bRepr.kind === "Primitive") {
    return aRepr.prim === bRepr.prim;
  }
  if (aRepr.kind === "Span" && bRepr.kind === "Span") {
    return sumArmTypesEqual(interner, aRepr.elem, bRepr.elem);
  }
  if (aRepr.kind === "Maybe" && bRepr.kind === "Maybe") {
    return sumArmTypesEqual(interner, aRepr.inner, bRepr.inner);
  }
  if (
    (aRepr.kind === "Struct" ||
      aRepr.kind === "Enum" ||
      aRepr.kind === "Union" ||
      aRepr.kind === "Opaque") &&
    (bRepr.kind === "Struct" ||
      bRepr.kind === "Enum" ||
      bRepr.kind === "Union" ||
      bRepr.kind === "Opaque")
  ) {
    if (aRepr.defId !== bRepr.defId || aRepr.args.length !== bRepr.args.length) {
      return false;
    }
    for (let i: number = 0; i < aRepr.args.length; i += 1) {
      if (!sumArmTypesEqual(interner, aRepr.args[i]!, bRepr.args[i]!)) {
        return false;
      }
    }
    return true;
  }
  return false;
}

/**
 * Find the index of `target` in a Sum arm list (TypeId identity, then
 * structural equality).
 *
 * @param interner - The type interner.
 * @param arms - Sum arm TypeIds.
 * @param target - Candidate arm type.
 * @returns Arm index, or `-1` when absent.
 */
export function findSumArmIndex(
  interner: TypeInterner,
  arms: readonly TypeId[],
  target: TypeId,
): number {
  const identity: number = arms.findIndex(
    (candidate: TypeId): boolean => (candidate as number) === (target as number),
  );
  if (identity >= 0) {
    return identity;
  }
  for (let i: number = 0; i < arms.length; i += 1) {
    if (sumArmTypesEqual(interner, arms[i]!, target)) {
      return i;
    }
  }
  return -1;
}

/**
 * Arm selection for Spec §6.4 sum injection. Prefer an exact /
 * structural match; when the source is an integer primitive and the
 * destination Sum has exactly one integer arm (e.g. `1` into
 * `Text | U32`), inject into that arm.
 *
 * @param interner - The type interner.
 * @param arms - Sum arm TypeIds.
 * @param target - Source value TypeId.
 * @returns Arm index, or `-1` when injection is not applicable.
 */
export function findSumArmIndexForInjection(
  interner: TypeInterner,
  arms: readonly TypeId[],
  target: TypeId,
): number {
  const exact: number = findSumArmIndex(interner, arms, target);
  if (exact >= 0) {
    return exact;
  }
  const targetRepr: TypeRepr = interner.resolve(target);
  if (targetRepr.kind !== "Primitive" || !isIntegerPrimitive(targetRepr.prim)) {
    return -1;
  }
  const intArmIndices: number[] = [];
  for (let i: number = 0; i < arms.length; i += 1) {
    const armRepr: TypeRepr = interner.resolve(arms[i]!);
    if (armRepr.kind === "Primitive" && isIntegerPrimitive(armRepr.prim)) {
      intArmIndices.push(i);
    }
  }
  if (intArmIndices.length === 1) {
    return intArmIndices[0]!;
  }
  return -1;
}

/**
 * The result of building a §6.4 injection in the Master Plan §17.4
 * MANDATED form (memset + tag + copy):
 *
 * ```c
 * sum_t _aster_inj_1;
 * memset(&_aster_inj_1, 0, sizeof(sum_t));   // clean-zero the whole footprint
 * _aster_inj_1._tag = N;
 * _aster_inj_1._data._arm_N = payload;       // safe copy, no stack leakage
 * ```
 *
 * `preLines` must be emitted verbatim (in order) before the statement that
 * consumes the value; `expr` is the consuming expression (`tempName`).
 */
export interface SumInjectionSequence {
  /** Statement lines that must precede the consuming statement. */
  readonly preLines: readonly string[];
  /** The C expression naming the injected value (the temp itself). */
  readonly expr: string;
}

/**
 * Build the Spec §6.4 injection for `srcType`-typed data (whose lowered
 * scalar/pointer form is `payload`) into a value of Sum type `destSumTid`,
 * in the Master Plan §17.4 mandated memset+tag+copy form.
 *
 * `payload` must be the already-lowered C expression for the source value
 * in its own (arm) type. When the selected arm is a Span/Text arm and the
 * source operand is a raw pooled string/byte literal pointer, the payload
 * is wrapped into the full `{ .data_ptr, .len }` span aggregate (a bare
 * pointer into a span arm would lose `.len` — silently-empty Text).
 *
 * @param interner - The type interner.
 * @param layout - The layout computer (C type names, ZST detection).
 * @param destSumTid - The destination Sum TypeId.
 * @param srcType - The source value's TypeId (must not itself be a Sum).
 * @param payload - The already-lowered source C expression.
 * @param operand - The MIR operand the payload was lowered from (used to
 *   recover string/byte literal contents for span-arm lengths), or `null`
 *   when unavailable (length then falls back to 0, the pre-existing
 *   behavior for non-const sources).
 * @param tempName - A caller-unique compiler-reserved temp identifier
 *   (from the shared {@link freshInjectionTempName} counter).
 * @returns `ok` with the mandated statement sequence + consuming
 *   expression, or `notFound` when the source cannot be injected into any
 *   arm of `destSumTid`.
 */
export function buildSumArmInjection(
  interner: TypeInterner,
  layout: CTypeLayout,
  destSumTid: TypeId,
  srcType: TypeId,
  payload: string,
  operand: Operand | null,
  tempName: string,
): LookupResult<SumInjectionSequence> {
  const destRepr: TypeRepr = interner.resolve(destSumTid);
  if (destRepr.kind !== "Sum") {
    return notFound<SumInjectionSequence>();
  }
  const srcRepr: TypeRepr = interner.resolve(srcType);
  if (srcRepr.kind === "Sum") {
    return notFound<SumInjectionSequence>();
  }
  const armIndex: number = findSumArmIndexForInjection(interner, destRepr.arms, srcType);
  if (armIndex < 0) {
    return notFound<SumInjectionSequence>();
  }
  const destLayout = layout.layoutOf(destSumTid);
  const armLayout = layout.layoutOf(destRepr.arms[armIndex]!);
  const destCName: string = destLayout.cTypeName;
  // Mandated form (Master Plan §17.4): clean-zero initialize the ENTIRE
  // memory footprint first, then stamp the tag, then copy the payload.
  // A compound literal `((sum_t){ ... })` leaves the struct's PADDING
  // bytes indeterminate (stack leakage into the destination); memset
  // first makes every byte defined.
  const preLines: string[] = [
    `${destCName} ${tempName};`,
    `memset(&${tempName}, 0, sizeof(${destCName}));`,
    `${tempName}._tag = ${armIndex};`,
  ];
  if (!armLayout.isZst) {
    let finalPayload: string = payload;
    const armRepr: TypeRepr = interner.resolve(destRepr.arms[armIndex]!);
    // String / byte literals lower to pointers even when their MIR type
    // is stamped as Span[U8]/Text. Wrap those into `{ data_ptr, len }`.
    // Already-materialized Span locals (Use of a place) assign as-is.
    const srcIsSpanLocal: boolean =
      srcRepr.kind === "Span" && operand !== null && operand.kind === "Use";
    if (armRepr.kind === "Span" && !srcIsSpanLocal && !payload.includes("{")) {
      const elemLayout = layout.layoutOf(armRepr.elem);
      let lenExpr: string = "0";
      if (operand !== null && operand.kind === "Const" && operand.value.kind === "Str") {
        lenExpr = `${[...operand.value.value].length}`;
      } else if (operand !== null && operand.kind === "Const" && operand.value.kind === "Bytes") {
        lenExpr = `${operand.value.value.length}`;
      }
      // Strip `(const char*)` cast from string literals and cast directly
      // to the element pointer type to avoid `-Wdiscarded-qualifiers`.
      const rawPtr: string = payload.replace(/^\(const char\*\)\s*/, "");
      finalPayload =
        `((${armLayout.cTypeName}){ .data_ptr = (${elemLayout.cTypeName}*)${rawPtr}, ` +
        `.len = ${lenExpr} })`;
    }
    preLines.push(`${tempName}._data._arm_${armIndex} = ${finalPayload};`);
  }
  return ok<SumInjectionSequence, NotFound>({ preLines, expr: tempName });
}

/**
 * Reserve a fresh compiler-reserved temp identifier for an injection
 * sequence. ALL injection sites share ONE counter per function-lowering
 * session (the CExprLowering instance is shared with CStmtLowering), so
 * nested sequences can never collide.
 *
 * @param counter - The session counter object.
 * @returns A unique `_aster_inj_N` identifier.
 */
export function freshInjectionTempName(counter: { next: number }): string {
  counter.next += 1;
  return `_aster_inj_${counter.next}`;
}
