/**
 * @file PrimitiveOperatorTables.ts
 * @module asterc.phase7_body_type.primitive_operator_tables
 *
 * Primitive-classification tables and operator name mappings used by the
 * body type checker (Phase 7).
 *
 * Two kinds of static knowledge live here:
 *
 *  - Primitive tables: the integer range limits per `PrimitiveType`
 *    (Spec §2.1), the numeric-suffix spellings accepted on literals,
 *    and the arithmetic operators the floating-point primitives
 *    actually support.
 *  - Operator name mappings: the binary-operator → operator-interface
 *    name table (Spec §6.9, `core.aster`) and the binary-operator →
 *    interface method name table (Spec §7.7) used when operators on
 *    non-primitive types desugar to interface method calls.
 *
 * Every member is a total, side-effect-free table or predicate with no
 * `this` context, so the checker logic that consumes them stays focused
 * on type-rule decisions rather than name tables.
 */

import type { AssignOp, BinOp } from "../phase3_parser/AstNodes";
import type { PrimitiveType, TypeRepr } from "../common/Types";
import { notFound, ok, type LookupResult, type NotFound } from "../common/Result";

/**
 * The integer range limits for each primitive integer type.
 */
export const INT_LIMITS: ReadonlyMap<PrimitiveType, readonly [bigint, bigint]> = new Map<
  PrimitiveType,
  readonly [bigint, bigint]
>([
  ["I8", [-128n, 127n]],
  ["U8", [0n, 255n]],
  ["I16", [-32768n, 32767n]],
  ["U16", [0n, 65535n]],
  ["I32", [-2147483648n, 2147483647n]],
  ["U32", [0n, 4294967295n]],
  ["I64", [-9223372036854775808n, 9223372036854775807n]],
  ["U64", [0n, 18446744073709551615n]],
  ["Isize", [-9223372036854775808n, 9223372036854775807n]],
  ["Usize", [0n, 18446744073709551615n]],
  ["I128", [-(2n ** 127n), 2n ** 127n - 1n]],
  ["U128", [0n, 2n ** 128n - 1n]],
]);

/**
 * Whether a `PrimitiveType` is an integer type.
 */
export function isIntegerPrimitive(prim: PrimitiveType): boolean {
  return INT_LIMITS.has(prim);
}

/**
 * Whether a `TypeRepr` is a floating-point primitive type.
 */
export function isFloatRepr(repr: TypeRepr): boolean {
  return repr.kind === "Primitive" && (repr.prim === "F32" || repr.prim === "F64");
}

/**
 * The binary arithmetic operators the primitive floating-point types
 * support.
 *
 * The core operator implementation surface defines `Rem`, shift, and
 * bitwise conformances for integer primitives only, so the primitive
 * fast path must reject every other arithmetic-class operator on
 * F32/F64 operands instead of emitting C that does not compile (C's
 * `%` is a constraint violation on floating operands).
 */
export const FLOAT_PRIMITIVE_ARITH_OPS: ReadonlySet<string> = new Set<string>(["+", "-", "*", "/"]);

/**
 * Whether a `TypeRepr` is a numeric type (integer or float).
 */
export function isNumericRepr(repr: TypeRepr): boolean {
  if (repr.kind !== "Primitive") {
    return false;
  }
  return INT_LIMITS.has(repr.prim) || repr.prim === "F32" || repr.prim === "F64";
}

/**
 * Determine whether a binary operator is a comparison or logical
 * operator (i.e. one whose result is `Bool`, not the type of either
 * operand). These operators do not benefit from `expected`-type
 * propagation because their result type is fixed regardless of the
 * operand types.
 *
 * @param op - The binary operator.
 * @returns `true` if the operator is a comparison or logical operator.
 */
export function isComparisonOrLogicalBinOp(op: BinOp): boolean {
  return (
    op === "==" ||
    op === "!=" ||
    op === "<" ||
    op === ">" ||
    op === "<=" ||
    op === ">=" ||
    op === "and" ||
    op === "or"
  );
}

/**
 * Map a binary operator token to its corresponding operator interface
 * name (Spec §6.9, core.aster §151+).
 *
 * Aster's binary operators on non-primitive types desugar to interface
 * method calls. This function returns the interface name to look up
 * in the ConformanceEnv Σ. Fails with `NotFound` for operators that
 * have no corresponding interface (logical operators, which always
 * return Bool and don't require a conformance lookup).
 *
 * @param op - The binary operator.
 * @returns `LookupResult<string>` — succeeds with the interface name
 *   (e.g. `"Add"`), or fails with `NotFound`.
 */
export function binOpInterfaceName(op: BinOp): LookupResult<string> {
  switch (op) {
    case "+":
      return ok<string, NotFound>("Add");
    case "-":
      return ok<string, NotFound>("Sub");
    case "*":
      return ok<string, NotFound>("Mul");
    case "/":
      return ok<string, NotFound>("Div");
    case "%":
      return ok<string, NotFound>("Rem");
    case "+%":
      return ok<string, NotFound>("WrapAdd");
    case "-%":
      return ok<string, NotFound>("WrapSub");
    case "*%":
      return ok<string, NotFound>("WrapMul");
    case "&":
      return ok<string, NotFound>("BitAnd");
    case "|":
      return ok<string, NotFound>("BitOr");
    case "^":
      return ok<string, NotFound>("BitXor");
    case "<<":
      return ok<string, NotFound>("Shl");
    case ">>":
      return ok<string, NotFound>("Shr");
    case "==":
    case "!=":
      return ok<string, NotFound>("Equatable");
    case "<":
      return ok<string, NotFound>("Less");
    case ">":
      return ok<string, NotFound>("Greater");
    case "<=":
      return ok<string, NotFound>("LessEq");
    case ">=":
      return ok<string, NotFound>("GreaterEq");
    case "and":
    case "or":
      // Logical operators do not desugar to interface method calls;
      // they always return Bool and require Bool operands.
      return notFound<string>();
  }
}

/**
 * Map a source binary operator to the Spec §7.7 interface method name
 * (`Add::add`, `Equatable::eq`, `Less::lt`, …).
 *
 * @param op - The binary operator.
 * @returns `LookupResult<string>` — succeeds with the method name, or
 *          fails with `NotFound` for logical `and`/`or`.
 */
export function binOpMethodName(op: BinOp): LookupResult<string> {
  switch (op) {
    case "+":
      return ok<string, NotFound>("add");
    case "-":
      return ok<string, NotFound>("sub");
    case "*":
      return ok<string, NotFound>("mul");
    case "/":
      return ok<string, NotFound>("div");
    case "%":
      return ok<string, NotFound>("rem");
    case "+%":
      return ok<string, NotFound>("wrap_add");
    case "-%":
      return ok<string, NotFound>("wrap_sub");
    case "*%":
      return ok<string, NotFound>("wrap_mul");
    case "&":
      return ok<string, NotFound>("bit_and");
    case "|":
      return ok<string, NotFound>("bit_or");
    case "^":
      return ok<string, NotFound>("bit_xor");
    case "<<":
      return ok<string, NotFound>("shl");
    case ">>":
      return ok<string, NotFound>("shr");
    case "==":
    case "!=":
      return ok<string, NotFound>("eq");
    case "<":
      return ok<string, NotFound>("lt");
    case ">":
      return ok<string, NotFound>("gt");
    case "<=":
      return ok<string, NotFound>("le");
    case ">=":
      return ok<string, NotFound>("ge");
    case "and":
    case "or":
      return notFound<string>();
  }
}

/**
 * Convert a numeric suffix string to its `PrimitiveType`.
 *
 * @returns `LookupResult<PrimitiveType>` — succeeds with the matching
 *   primitive, or fails with `NotFound` if the suffix is unknown.
 */
export function suffixToPrimitive(suffix: string): LookupResult<PrimitiveType> {
  const map: ReadonlyMap<string, PrimitiveType> = new Map<string, PrimitiveType>([
    ["i8", "I8"],
    ["u8", "U8"],
    ["i16", "I16"],
    ["u16", "U16"],
    ["i32", "I32"],
    ["u32", "U32"],
    ["i64", "I64"],
    ["u64", "U64"],
    ["isize", "Isize"],
    ["usize", "Usize"],
    ["i128", "I128"],
    ["u128", "U128"],
    ["f32", "F32"],
    ["f64", "F64"],
  ]);
  const prim: PrimitiveType | undefined = map.get(suffix);
  if (prim === undefined) {
    return notFound<PrimitiveType>();
  }
  return ok<PrimitiveType, NotFound>(prim);
}

/**
 * Convert a compound assignment operator (e.g. `+=`, `-=`) to its
 * corresponding binary operator (`+`, `-`). Used by `checkAssign` to
 * reuse `checkBinOpTypes` for type validation.
 *
 * Per Spec §7.7: compound assignments desugar to interface method
 * calls (e.g. `AddAssign::add_assign`); the binary form is used here
 * only for type-compatibility checking.
 *
 * @param op - The compound assignment operator.
 * @returns The corresponding binary operator.
 */
export function compoundAssignToBinOp(op: AssignOp): BinOp {
  switch (op) {
    case "+=":
      return "+";
    case "-=":
      return "-";
    case "*=":
      return "*";
    case "/=":
      return "/";
    case "%=":
      return "%";
    case "+%=":
      return "+%";
    case "-%=":
      return "-%";
    case "*%=":
      return "*%";
    case "&=":
      return "&";
    case "|=":
      return "|";
    case "^=":
      return "^";
    case "<<=":
      return "<<";
    case ">>=":
      return ">>";
    case "=":
      // Plain `=` is not compound; fall through to return `+` as a
      // no-op binary operator (this case is unreachable because the
      // caller only invokes this function for non-`=` operators).
      return "+";
  }
}
