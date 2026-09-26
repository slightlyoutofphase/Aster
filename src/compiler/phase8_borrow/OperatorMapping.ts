/**
 * @file OperatorMapping.ts
 * @module asterc.phase8_borrow.operator_mapping
 *
 * Pure AST↔MIR operator-mapping helpers used by the CfgBuilder during
 * The Great Lowering (Master Plan §14.1).
 *
 * Every function in this module is a total, side-effect-free mapping
 * between the parser's operator vocabulary (`AstNodes`) and the MIR
 * instruction vocabulary (`MirNodes`). They are extracted into their own
 * module so the CFG construction logic can stay focused on control-flow
 * lowering rather than operator tables.
 */

import type { AssignOp, BinOp as AstBinOp, UnaryOp as AstUnaryOp } from "../phase3_parser/AstNodes";
import type { BinaryOp, UnaryOp } from "../mir/MirNodes";
import type { LookupResult, NotFound } from "../common/Result";
import { notFound, ok } from "../common/Result";

/**
 * Map an AST `BinOp` to its MIR `BinaryOp`.
 *
 * @param op - The AST binary operator.
 * @returns The MIR binary operator.
 */
export function astBinOpToMir(op: AstBinOp): BinaryOp {
  switch (op) {
    case "+":
      return "Add";
    case "-":
      return "Sub";
    case "*":
      return "Mul";
    case "/":
      return "Div";
    case "%":
      return "Rem";
    case "+%":
      return "WrapAdd";
    case "-%":
      return "WrapSub";
    case "*%":
      return "WrapMul";
    case "&":
      return "BitAnd";
    case "|":
      return "BitOr";
    case "^":
      return "BitXor";
    case "<<":
      return "Shl";
    case ">>":
      return "Shr";
    case "==":
      return "Eq";
    case "!=":
      return "Ne";
    case "<":
      return "Lt";
    case ">":
      return "Gt";
    case "<=":
      return "Le";
    case ">=":
      return "Ge";
    case "and":
      return "And";
    case "or":
      return "Or";
  }
}

/**
 * Map a MIR arithmetic/bitwise {@link BinaryOp} to the Spec §7.7
 * operator-overload method name (e.g. `Add` → `"add"`).
 *
 * @param op - The MIR binary operator.
 * @returns The method name, or `null` when the operator does not
 *          desugar to an interface method call.
 */
export function mirBinOpMethodName(op: BinaryOp): LookupResult<string> {
  switch (op) {
    case "Add":
    case "AddChecked":
      return ok<string, NotFound>("add");
    case "Sub":
    case "SubChecked":
      return ok<string, NotFound>("sub");
    case "Mul":
    case "MulChecked":
      return ok<string, NotFound>("mul");
    case "WrapAdd":
      return ok<string, NotFound>("wrap_add");
    case "WrapSub":
      return ok<string, NotFound>("wrap_sub");
    case "WrapMul":
      return ok<string, NotFound>("wrap_mul");
    case "Div":
      return ok<string, NotFound>("div");
    case "Rem":
      return ok<string, NotFound>("rem");
    case "BitAnd":
      return ok<string, NotFound>("bit_and");
    case "BitOr":
      return ok<string, NotFound>("bit_or");
    case "BitXor":
      return ok<string, NotFound>("bit_xor");
    case "Shl":
      return ok<string, NotFound>("shl");
    case "Shr":
      return ok<string, NotFound>("shr");
    case "Eq":
    case "Ne":
    case "Lt":
    case "Le":
    case "Gt":
    case "Ge":
    case "And":
    case "Or": {
      return notFound<string>();
    }
  }
}

/**
 * Map an AST `UnaryOp` to its MIR `UnaryOp`.
 *
 * @param op - The AST unary operator.
 * @returns The MIR unary operator.
 */
export function astUnaryOpToMir(op: AstUnaryOp): UnaryOp {
  switch (op) {
    case "-":
      return "Neg";
    case "!":
      return "Not";
    // The AST `*` (deref), `ref`, `mut`, `move`, `try`, `spawn`, `await`
    // are not MIR `UnaryOp`s — they are handled by dedicated MIR
    // instructions or `Expr` variants. The BitNot case is unreachable
    // here because there is no AST `BitNot` unary operator; we map
    // `!` to `Not` (logical not). Bitwise not is spelled `~` in Aster
    // and would be added as a separate AST variant if needed.
    case "*":
    case "ref":
    case "mut":
    case "move":
    case "try":
    case "spawn":
    case "await":
      return "Not";
  }
}

/**
 * Map a compound-assign operator to its corresponding `BinOp`.
 *
 * @param op - The operator string (e.g. `"+="`).
 * @returns The `BinOp`, or `null` if not a compound-assign.
 */
export function compoundAssignOpToBinOp(op: AssignOp): LookupResult<AstBinOp> {
  switch (op) {
    case "+=":
      return ok<AstBinOp, NotFound>("+");
    case "-=":
      return ok<AstBinOp, NotFound>("-");
    case "*=":
      return ok<AstBinOp, NotFound>("*");
    case "/=":
      return ok<AstBinOp, NotFound>("/");
    case "%=":
      return ok<AstBinOp, NotFound>("%");
    case "&=":
      return ok<AstBinOp, NotFound>("&");
    case "|=":
      return ok<AstBinOp, NotFound>("|");
    case "^=":
      return ok<AstBinOp, NotFound>("^");
    case "<<=":
      return ok<AstBinOp, NotFound>("<<");
    case ">>=":
      return ok<AstBinOp, NotFound>(">>");
    case "+%=":
      return ok<AstBinOp, NotFound>("+%");
    case "-%=":
      return ok<AstBinOp, NotFound>("-%");
    case "*%=":
      return ok<AstBinOp, NotFound>("*%");
    case "=": {
      // Plain assignment is not a compound-assign.
      return notFound<AstBinOp>();
    }
  }
}
