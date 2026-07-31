/**
 * @file Precedence.ts
 * @module asterc.phase3_parser.precedence
 *
 * Operator-precedence tables for the Aster recursive-descent parser
 * (Master Plan §9.2, Language Spec §3.6, §18 EBNF).
 *
 * Precedence (highest to lowest), per §3.6:
 *
 * ```text
 *   mul > add > shift > bitwise > comparison > logical_and > logical_or
 *        > range > pipeline > assign
 * ```
 *
 * All binary operators are left-associative except `assign`, which is
 * right-associative. The `is` type-check operator is a comparison-level
 * production. Range (`..` / `..=`) is non-associative at the expression level
 * (a range's endpoints are themselves `LogicalOrExpr` productions, so chained
 * ranges parse as `a .. (b .. c)`-shaped AST via the right-endpoint slot).
 *
 * This module exports:
 *
 * - `Precedence` enum: numeric precedence levels (higher binds tighter).
 * - `ASSIGN_OPS`: the set of assignment-operator token kinds.
 * - `BINOP_PRECEDENCE`: maps a binary-operator token kind to its
 *   `(precedence, associativity)` tuple.
 * - `UNARY_OPS`: the set of unary prefix operators.
 * - `precedenceOf`, `isRightAssociative`, `isLeftAssociative` helpers.
 */

import type { TokenKind } from "../phase2_lexer/Token";

/**
 * Numeric precedence levels. Higher numbers bind tighter. The values are
 * spaced by 10 so future fine-grained operators can be inserted between
 * existing levels without renumbering.
 */
export const enum Precedence {
  /** Atomic (literals, paths, parenthesized). */
  Atomic = 100,
  /** Postfix (call, field access, index, cast). */
  Postfix = 90,
  /** Unary prefix (`*`, `-`, `!`, `ref`, `mut`, `move`, `try`, `spawn`, `await`). */
  Unary = 80,
  /** Multiplicative (`*`, `/`, `%`, `*%`). */
  Mul = 70,
  /** Additive (`+`, `-`, `+%`, `-%`). */
  Add = 60,
  /** Shift (`<<`, `>>`). */
  Shift = 50,
  /** Bitwise AND / OR / XOR (`&`, `|`, `^`). */
  Bitwise = 40,
  /** Comparison (`==`, `!=`, `<`, `>`, `<=`, `>=`, `is`). */
  Comparison = 30,
  /** Logical AND (`and`). */
  LogicalAnd = 20,
  /** Logical OR (`or`). */
  LogicalOr = 10,
  /** Range (`..`, `..=`). */
  Range = 5,
  /** Pipeline (`|>`). */
  Pipeline = 4,
  /** Assignment (`=`, `+=`, ..., `>>=`). Right-associative. */
  Assign = 1,
  /** Sentinel: lower than any real operator. */
  None = 0,
}

/**
 * Operator associativity.
 */
export type Associativity = "left" | "right" | "non";

/**
 * A binary operator's precedence and associativity.
 */
export interface BinOpInfo {
  readonly precedence: Precedence;
  readonly associativity: Associativity;
}

/**
 * The set of assignment-operator token kinds (right-associative).
 *
 * Per §18 `AssignExpr`:
 * `=`, `+=`, `-=`, `*=`, `/=`, `%=`, `+%=`, `-%=`, `*%=`, `&=`, `|=`, `^=`,
 * `<<=`, `>>=`.
 */
export const ASSIGN_OPS: ReadonlySet<TokenKind> = new Set<TokenKind>([
  "=",
  "+=",
  "-=",
  "*=",
  "/=",
  "%=",
  "+%=",
  "-%=",
  "*%=",
  "&=",
  "|=",
  "^=",
  "<<=",
  ">>=",
]);

/**
 * Map every binary-operator token kind to its `(precedence, associativity)`.
 *
 * The `is` operator is handled as a comparison-level production in the parser
 * (it is structurally different from the other comparisons because its
 * right-hand side is a `Type`, not an `Expr`); it is not included in this
 * table. Likewise `..` / `..=` are handled in the `RangeExpr` production.
 */
export const BINOP_PRECEDENCE: ReadonlyMap<TokenKind, BinOpInfo> = new Map<TokenKind, BinOpInfo>([
  // Multiplicative
  ["*", { precedence: Precedence.Mul, associativity: "left" }],
  ["/", { precedence: Precedence.Mul, associativity: "left" }],
  ["%", { precedence: Precedence.Mul, associativity: "left" }],
  ["*%", { precedence: Precedence.Mul, associativity: "left" }],
  // Additive
  ["+", { precedence: Precedence.Add, associativity: "left" }],
  ["-", { precedence: Precedence.Add, associativity: "left" }],
  ["+%", { precedence: Precedence.Add, associativity: "left" }],
  ["-%", { precedence: Precedence.Add, associativity: "left" }],
  // Shift
  ["<<", { precedence: Precedence.Shift, associativity: "left" }],
  [">>", { precedence: Precedence.Shift, associativity: "left" }],
  // Bitwise
  ["&", { precedence: Precedence.Bitwise, associativity: "left" }],
  ["|", { precedence: Precedence.Bitwise, associativity: "left" }],
  ["^", { precedence: Precedence.Bitwise, associativity: "left" }],
  // Comparison
  ["==", { precedence: Precedence.Comparison, associativity: "left" }],
  ["!=", { precedence: Precedence.Comparison, associativity: "left" }],
  ["<", { precedence: Precedence.Comparison, associativity: "left" }],
  [">", { precedence: Precedence.Comparison, associativity: "left" }],
  ["<=", { precedence: Precedence.Comparison, associativity: "left" }],
  [">=", { precedence: Precedence.Comparison, associativity: "left" }],
  // Logical
  ["and", { precedence: Precedence.LogicalAnd, associativity: "left" }],
  ["or", { precedence: Precedence.LogicalOr, associativity: "left" }],
  // Pipeline
  ["|>", { precedence: Precedence.Pipeline, associativity: "left" }],
  // Range
  ["..", { precedence: Precedence.Range, associativity: "non" }],
  ["..=", { precedence: Precedence.Range, associativity: "non" }],
]);

/**
 * The set of unary-prefix operator token kinds.
 *
 * Per §18 `UnaryOp`: `*`, `-`, `!`, `ref`, `mut`, `move`, `spawn`,
 * `await`. The `try` keyword is intentionally excluded from this set:
 * `parsePrimaryExpr` produces a dedicated `Try { expr }` AST node for
 * `try expr`, which is the form `checkTry` (the dedicated typechecker
 * handler in `phase7_body_type/ExprChecker.ts`) expects. If `try`
 * were included here, `parseUnaryExpr` would instead produce
 * `UnaryOp { op: "try", operand }`, routing through `checkTryExpr`,
 * which (incorrectly) requires the operand to be function-typed —
 * emitting a spurious E0619 diagnostic for the spec-cited form
 * `try some_call(args)` (the operand is the call's return type, not a
 * function value).
 */
export const UNARY_OPS: ReadonlySet<TokenKind> = new Set<TokenKind>([
  "*",
  "-",
  "!",
  "ref",
  "mut",
  "move",
  "spawn",
  "await",
]);

/**
 * Look up the precedence of a binary-operator token kind.
 *
 * @param kind - The token kind.
 * @returns The precedence (or `Precedence.None` if `kind` is not a binary
 *          operator).
 */
export function precedenceOf(kind: TokenKind): Precedence {
  const info: BinOpInfo | undefined = BINOP_PRECEDENCE.get(kind);
  return info === undefined ? Precedence.None : info.precedence;
}

/**
 * Check whether a binary-operator token kind is right-associative.
 *
 * Only assignment operators are right-associative in Aster.
 *
 * @param kind - The token kind.
 * @returns `true` if `kind` is a right-associative binary operator.
 */
export function isRightAssociative(kind: TokenKind): boolean {
  if (ASSIGN_OPS.has(kind)) {
    return true;
  }
  const info: BinOpInfo | undefined = BINOP_PRECEDENCE.get(kind);
  return info !== undefined && info.associativity === "right";
}

/**
 * Check whether a binary-operator token kind is left-associative.
 *
 * @param kind - The token kind.
 * @returns `true` if `kind` is a left-associative binary operator.
 */
export function isLeftAssociative(kind: TokenKind): boolean {
  const info: BinOpInfo | undefined = BINOP_PRECEDENCE.get(kind);
  return info !== undefined && info.associativity === "left";
}
