/**
 * @file MirConstFold.ts
 * @module asterc.phase10_codegen_c.mir_const_fold
 *
 * MIR-level integer constant folding for the codegen-only body clone
 * (same clone contract as {@link ./MirCleanup} — the input body is
 * never mutated; callers pass the clone produced by `cloneMirBody`).
 *
 * Scope (v1):
 *
 * 1. `BinOp` with `Add` / `Sub` / `Mul` and two `Const` `Int` operands
 *    whose types equal the operator's result type: the checked runtime
 *    helpers (`_aster_add_usize`, `_aster_mul_i32`, …) trap on
 *    overflow (§1.1), so the fold fires only when the exact bigint
 *    result is provably inside the result type's range — the trap is
 *    then unreachable and the helper call is replaced by the folded
 *    constant. Overflow-possible shapes, `Div` / `Rem`
 *    (division-by-zero and `MIN / -1` traps), `Shl` / `Shr` (range
 *    traps), and the wrapping variants (`WrapAdd`, `WrapSub`,
 *    `WrapMul`) are left untouched — their runtime semantics have no
 *    compile-time shortcut here.
 * 2. `Cast` of a `Const` `Int` operand to an integer type when the
 *    value already fits the target range exactly: the runtime cast is
 *    the identity and the folded constant renders directly in the
 *    target type (this collapses widening-then-narrowing literal
 *    chains such as an `I64` literal cast to `U8`). Truncating or
 *    wrapping casts keep the runtime lowering.
 *
 * Both folds replace the rvalue with `Use(Const(Int))`, so downstream
 * passes (dead-writer, dead-local elimination) and the C constant
 * renderer treat the result exactly like any other compile-time
 * integer.
 */

import type { BasicBlock, Constant, MirBody, MirInstr, Operand, Rvalue } from "../mir/MirNodes";
import type { TypeId, TypeInterner, TypeRepr } from "../common/Types";
import { ok, notFound, type LookupResult, type NotFound } from "../common/Result";

/** The `Constant` variant carrying an integer value. */
type IntConstant = Extract<Constant, { readonly kind: "Int" }>;

/** A classified integer primitive: its name, bit width, and signedness. */
interface IntPrimInfo {
  readonly prim: string;
  readonly bits: number;
  readonly signed: boolean;
}

/**
 * Bit width per integer primitive type name. `Isize`/`Usize` are
 * 64-bit, matching the host target's `size_t`/`ptrdiff_t` model used
 * by the C runtime helpers.
 */
const INT_WIDTH_BITS: ReadonlyMap<string, number> = new Map<string, number>([
  ["I8", 8],
  ["U8", 8],
  ["I16", 16],
  ["U16", 16],
  ["I32", 32],
  ["U32", 32],
  ["I64", 64],
  ["U64", 64],
  ["I128", 128],
  ["U128", 128],
  ["Isize", 64],
  ["Usize", 64],
]);

/** Whether a primitive type name denotes a signed integer. */
function isSignedPrim(prim: string): boolean {
  return (
    prim === "I8" ||
    prim === "I16" ||
    prim === "I32" ||
    prim === "I64" ||
    prim === "I128" ||
    prim === "Isize"
  );
}

/**
 * Whether `value` is inside the range of a `bits`-wide signed/unsigned
 * integer.
 */
function fitsInRange(value: bigint, bits: number, signed: boolean): boolean {
  if (signed) {
    const lo: bigint = -(1n << BigInt(bits - 1));
    const hi: bigint = (1n << BigInt(bits - 1)) - 1n;
    return value >= lo && value <= hi;
  }
  const hi: bigint = (1n << BigInt(bits)) - 1n;
  return value >= 0n && value <= hi;
}

/**
 * Classify a type as an integer primitive. NotFound for
 * non-primitives and non-integer primitives (Bool / Char / floats).
 */
function intPrimOf(type: TypeId, interner: TypeInterner): LookupResult<IntPrimInfo> {
  const repr: TypeRepr = interner.resolve(type);
  if (repr.kind !== "Primitive") {
    return notFound<IntPrimInfo>();
  }
  const bits: number | undefined = INT_WIDTH_BITS.get(repr.prim);
  if (bits === undefined) {
    return notFound<IntPrimInfo>();
  }
  return ok<IntPrimInfo, NotFound>({ prim: repr.prim, bits, signed: isSignedPrim(repr.prim) });
}

/** Extract a `Const` `Int` operand's constant record. */
function intConstOf(op: Operand): LookupResult<IntConstant> {
  if (op.kind === "Const" && op.value.kind === "Int") {
    return ok<IntConstant, NotFound>(op.value);
  }
  return notFound<IntConstant>();
}

/**
 * Fold `a op b` for the supported checked operators; NotFound when the
 * operator is out of fold scope or the result could overflow.
 */
function foldCheckedBinOp(
  op: string,
  a: bigint,
  b: bigint,
  bits: number,
  signed: boolean,
): LookupResult<bigint> {
  let result: bigint;
  if (op === "Add") {
    result = a + b;
  } else if (op === "Sub") {
    result = a - b;
  } else if (op === "Mul") {
    result = a * b;
  } else {
    return notFound<bigint>();
  }
  if (!fitsInRange(result, bits, signed)) {
    return notFound<bigint>();
  }
  return ok<bigint, NotFound>(result);
}

/**
 * Fold one rvalue; returns the input unchanged when nothing applies.
 */
function foldRvalue(rv: Rvalue, interner: TypeInterner): Rvalue {
  if (rv.kind === "BinOp") {
    const lhsRes: LookupResult<IntConstant> = intConstOf(rv.lhs);
    if (!lhsRes.ok) {
      return rv;
    }
    const rhsRes: LookupResult<IntConstant> = intConstOf(rv.rhs);
    if (!rhsRes.ok) {
      return rv;
    }
    // Both operand constants must carry the operator's own result type:
    // the checked helper operates on that type, and a differing operand
    // type would make the fold a silent widening/narrowing.
    if (lhsRes.value.type !== rv.type || rhsRes.value.type !== rv.type) {
      return rv;
    }
    const targetRes: LookupResult<IntPrimInfo> = intPrimOf(rv.type, interner);
    if (!targetRes.ok) {
      return rv;
    }
    const foldedRes: LookupResult<bigint> = foldCheckedBinOp(
      rv.op,
      lhsRes.value.value,
      rhsRes.value.value,
      targetRes.value.bits,
      targetRes.value.signed,
    );
    if (!foldedRes.ok) {
      return rv;
    }
    const foldedConst: IntConstant = { kind: "Int", value: foldedRes.value, type: rv.type };
    return { kind: "Use", operand: { kind: "Const", value: foldedConst } };
  }
  if (rv.kind === "Cast") {
    const operandRes: LookupResult<IntConstant> = intConstOf(rv.operand);
    if (!operandRes.ok) {
      return rv;
    }
    const targetRes: LookupResult<IntPrimInfo> = intPrimOf(rv.type, interner);
    if (!targetRes.ok) {
      return rv;
    }
    // Fold only when the value fits the target exactly — a wrapping or
    // truncating cast keeps its runtime lowering.
    if (!fitsInRange(operandRes.value.value, targetRes.value.bits, targetRes.value.signed)) {
      return rv;
    }
    const foldedConst: IntConstant = { kind: "Int", value: operandRes.value.value, type: rv.type };
    return { kind: "Use", operand: { kind: "Const", value: foldedConst } };
  }
  return rv;
}

/**
 * Rebuild an `Assign` instruction with a replaced rvalue (MirInstr
 * fields are readonly; the instruction object is rebuilt instead).
 */
function rebuiltAssign(instr: MirInstr & { readonly kind: "Assign" }, rvalue: Rvalue): MirInstr {
  return {
    kind: "Assign",
    place: instr.place,
    rvalue,
    ...(instr.span !== undefined ? { span: instr.span } : {}),
  };
}

/**
 * Run one constant-folding sweep over every `Assign` rvalue in the
 * body (mutating the caller's clone in place). Returns whether any
 * instruction was rewritten.
 *
 * A single sweep suffices for the direct-operand shapes above: each
 * fold is local to one instruction, and cross-instruction constant
 * chains are the copy-propagation pass's domain.
 *
 * @param body     - Cloned body (mutated in place).
 * @param interner - Type interner for result-type queries.
 * @returns `true` when at least one rvalue was folded.
 */
export function constFoldRvalues(body: MirBody, interner: TypeInterner): boolean {
  let changed: boolean = false;
  for (let bi: number = 0; bi < body.blocks.length; bi += 1) {
    const block: BasicBlock = body.blocks[bi]!;
    let blockChanged: boolean = false;
    const next: MirInstr[] = block.instructions.map((instr: MirInstr): MirInstr => {
      if (instr.kind !== "Assign") {
        return instr;
      }
      const folded: Rvalue = foldRvalue(instr.rvalue, interner);
      if (folded === instr.rvalue) {
        return instr;
      }
      blockChanged = true;
      return rebuiltAssign(instr, folded);
    });
    if (blockChanged) {
      changed = true;
      (body.blocks as BasicBlock[])[bi] = { id: block.id, instructions: next };
    }
  }
  return changed;
}
