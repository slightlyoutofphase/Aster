/**
 * @file CtfeFold.ts
 * @module asterc.phase10_codegen_c.ctfe_fold
 *
 * CTFE folding of `const fun` calls with compile-time-known arguments at
 * runtime call sites (codegen improvement review Finding 2).
 *
 * Spec §6.4.1 ("Dual Execution") guarantees that a `const fun` whose
 * inputs are all compile-time known *can* be evaluated during
 * compilation. The existing pipeline only exercised that capability for
 * const/static initializers, meta expansion, and `where` predicates —
 * every ordinary runtime call site of a `const fun` lowered to a full
 * runtime call even when every argument was a MIR `Const`. This module
 * closes that gap for the scalar-result case.
 *
 * Architecture (the orchestrator owns the async CTFE demands; Phase 10
 * codegen is synchronous):
 *
 * 1. {@link collectConstFunCallCandidates} (called by CCodegen) walks the
 *    bodies about to be emitted and reports every `Call` whose callee is
 *    a `const fun` and whose arguments are all foldable `Const` values.
 * 2. The QueryOrchestrator awaits `ctfe_eval` for each unique
 *    (callee, args) key ({@link constFunFoldKey}) and converts each
 *    successful scalar result into a MIR `Constant` via
 *    {@link metaValueToFoldedConst}. Any CTFE failure, unsupported
 *    result kind, or out-of-range integer keeps the key absent — the
 *    runtime call is the correct fallback output in every such case.
 * 3. {@link applyConstFunFolds} (called by CCodegen on a **clone** of
 *    each body right before `cleanupMirBody`) rewrites every matching
 *    `Call` into `Assign(dest, folded Const)`. Downstream use sites of
 *    the destination local are untouched, and the subsequent copy-prop /
 *    dead-local cleanup eliminates the now-unused destination when
 *    possible.
 *
 * Semantics-preservation argument (review Finding 2, conformance
 * assessment):
 *
 * - **Purity by construction**: `const fun`s are statically forbidden
 *   from calling non-const callees, reading/writing mutable statics,
 *   performing I/O, clock access, and FFI (E0426 enforcement in Phase
 *   7). A CTFE result is therefore side-effect free, and dropping the
 * runtime call cannot change program state.
 * - **Fold-on-success only**: if CTFE fails for any reason (step limit,
 *   unsupported operation, error value), the key is simply absent from
 *   the results map and the runtime call is emitted unchanged. The
 *   runtime execution remains the defined behavior (Spec §6.4.1 keeps
 *   runtime execution available for every `const fun`).
 * - **Leak boundary (E0502)**: `evalMirFunction` already rejects
 *   results carrying CTFE heap pointers; folded results are plain
 *   integers/booleans only.
 * - **Range guard**: CTFE arithmetic is unbounded bigint, while runtime
 *   checked arithmetic would panic on overflow. A folded integer is
 *   accepted only when it fits the callee's declared return type range
 *   ({@link intFitsPrimitiveRange}), so the emitted constant is always a
 *   value the runtime computation could legitimately produce.
 */

import type { BasicBlock, Constant, MirBody, MirInstr, Operand } from "../mir/MirNodes";
import type { DefId } from "../common/Symbol";
import type { TypeId, TypeInterner, TypeRepr } from "../common/Types";
import type { MetaValue } from "../phase6_meta_ctfe/MetaVm";
import { metaBool, metaInt, metaText } from "../phase6_meta_ctfe/MetaVm";
import { ok, err, type Result } from "../common/Result";

/**
 * One foldable `const fun` call site discovered in the bodies about to
 * be emitted.
 */
export interface ConstFunFoldCandidate {
  /** The `const fun` callee DefId (session DefId, GlobalRef operand). */
  readonly calleeDefId: DefId;
  /** The call's arguments (all foldable compile-time constants). */
  readonly args: readonly Constant[];
}

/**
 * Canonical fold key for a (callee, args) pair.
 *
 * Deterministic within one compilation session: TypeIds are interned
 * session-wide, and every argument kind is fingerprinted by value (never
 * by object identity), so two call sites with the same callee and
 * equal-valued arguments share one CTFE evaluation and one folded
 * result.
 *
 * @param calleeDefId - The `const fun` DefId.
 * @param args        - The call's constant arguments.
 * @returns The canonical key string.
 */
export function constFunFoldKey(calleeDefId: DefId, args: readonly Constant[]): string {
  const parts: string[] = args.map((a: Constant): string => constantFingerprint(a));
  return `ctfefold:${calleeDefId as number}|${parts.join(",")}`;
}

/**
 * Value fingerprint of one MIR constant for {@link constFunFoldKey}.
 *
 * @param c - The constant.
 * @returns A canonical string, or `"?"` for kinds that never fold.
 */
function constantFingerprint(c: Constant): string {
  switch (c.kind) {
    case "Int":
      return `i:${c.value.toString()}`;
    case "Bool":
      return `b:${c.value ? "1" : "0"}`;
    case "Char":
      return `c:${c.value}`;
    case "Str":
      return `s:${JSON.stringify(c.value)}`;
    case "Bytes":
      return `y:${Array.from(c.value, (b: number): string => b.toString(16).padStart(2, "0")).join("")}`;
    case "Float":
      return `f:${c.value}`;
    case "Null":
      return "n";
    case "GlobalRef":
      return `g:${c.defId as number}`;
    default: {
      const _exhaustive: never = c;
      void _exhaustive;
      return "?";
    }
  }
}

/**
 * Whether a MIR constant can be passed into the CTFE interpreter as a
 * {@link MetaValue} argument.
 *
 * `Int` / `Bool` / `Str` / `Bytes` map directly onto MetaValue kinds.
 * `Char`, `Float`, `Null`, and `GlobalRef` have no faithful MetaValue
 * representation in this pass and are excluded (their call sites simply
 * keep the runtime call).
 *
 * @param c - The constant argument.
 * @returns `true` when the argument can be folded through CTFE.
 */
export function isFoldableConstArg(c: Constant): boolean {
  return c.kind === "Int" || c.kind === "Bool" || c.kind === "Str" || c.kind === "Bytes";
}

/**
 * Convert a MIR constant argument into the {@link MetaValue} handed to
 * the CTFE interpreter.
 *
 * Integer arguments pass their full bigint value: CTFE arithmetic is
 * spec-level checked arithmetic over unbounded integers, and the
 * destination range guard ({@link intFitsPrimitiveRange}) is applied to
 * the *result*, not to inputs.
 *
 * @param c - The constant argument (must satisfy
 *            {@link isFoldableConstArg}).
 * @returns `ok` with the MetaValue, or `err` naming the unsupported kind
 *          (the call site keeps its runtime call).
 */
export function constArgToMetaValue(c: Constant): Result<MetaValue, string> {
  switch (c.kind) {
    case "Int":
      return ok<MetaValue, string>(metaInt(c.value));
    case "Bool":
      return ok<MetaValue, string>(metaBool(c.value));
    case "Str":
      return ok<MetaValue, string>(metaText(c.value));
    case "Bytes":
      return ok<MetaValue, string>({ kind: "Bytes", data: c.value });
    case "Float":
      return err<string, MetaValue>("Float arguments are not CTFE-foldable here");
    case "Char":
      return err<string, MetaValue>("Char arguments are not CTFE-foldable here");
    case "Null":
      return err<string, MetaValue>("Null arguments are not CTFE-foldable here");
    case "GlobalRef":
      return err<string, MetaValue>("GlobalRef arguments are not CTFE-foldable here");
    default: {
      const _exhaustive: never = c;
      void _exhaustive;
      return err<string, MetaValue>("Unsupported constant argument kind");
    }
  }
}

/**
 * Whether a bigint value fits a primitive integer type's range.
 *
 * This is the fold's overflow guard: CTFE arithmetic is unbounded, so a
 * value that does not fit the callee's declared return type could only
 * have been produced where the runtime's checked arithmetic would have
 * panicked. Rejecting such folds preserves the defined runtime panic
 * instead of emitting an out-of-range constant.
 *
 * @param value - The CTFE integer result.
 * @param repr  - The resolved return TypeRepr (primitive integer
 *                expected; other kinds return `false`).
 * @returns `true` when the value fits the type's representable range.
 */
export function intFitsPrimitiveRange(value: bigint, repr: TypeRepr): boolean {
  if (repr.kind !== "Primitive") {
    return false;
  }
  const uMax: bigint = (1n << 64n) - 1n;
  switch (repr.prim) {
    case "U8":
      return value >= 0n && value <= 255n;
    case "U16":
      return value >= 0n && value <= 65535n;
    case "U32":
      return value >= 0n && value <= 4294967295n;
    case "U64":
    case "Usize":
      return value >= 0n && value <= uMax;
    case "U128":
      return value >= 0n && value <= (1n << 128n) - 1n;
    case "I8":
      return value >= -128n && value <= 127n;
    case "I16":
      return value >= -32768n && value <= 32767n;
    case "I32":
      return value >= -2147483648n && value <= 2147483647n;
    case "I64":
    case "Isize":
      return value >= -(1n << 63n) && value <= (1n << 63n) - 1n;
    case "I128":
      return value >= -(1n << 127n) && value <= (1n << 127n) - 1n;
    case "Bool":
    case "Char":
    case "F32":
    case "F64":
      // Bool / Char / F32 / F64 results are not folded as integers.
      return false;
    default: {
      // Non-primitive TypeRepr kinds never fit an integer range.
      return false;
    }
  }
}

/**
 * Convert a successful CTFE {@link MetaValue} result into the MIR
 * `Constant` that replaces the runtime call.
 *
 * Only scalar results fold in this pass: `Int` (range-guarded against
 * the callee's declared return type) and `Bool`. Aggregate, Text, Bytes,
 * and compile-time-handle results yield `err` so the call site keeps
 * its (correct) runtime call — extending the fold to aggregates requires
 * synthesized static rodata materialization and is deliberately staged
 * behind the scalar fold.
 *
 * @param mv          - The CTFE result (post-E0502 leak check).
 * @param returnTypeId - The interned TypeId of the callee's declared
 *                      return type (used for the `Int` constant's type
 *                      so the C literal carries the correct suffix/cast).
 * @param interner    - The type interner (to resolve the return type).
 * @returns `ok` with the folded constant, or `err` when the result kind
 *          is not foldable or the integer is out of the return range.
 */
export function metaValueToFoldedConst(
  mv: MetaValue,
  returnTypeId: TypeId,
  interner: TypeInterner,
): Result<Constant, string> {
  if (mv.kind === "Bool") {
    return ok<Constant, string>({ kind: "Bool", value: mv.b });
  }
  if (mv.kind === "Int") {
    const repr: TypeRepr = interner.resolve(returnTypeId);
    if (!intFitsPrimitiveRange(mv.n, repr)) {
      return err<string, Constant>(
        `CTFE result ${mv.n} does not fit the declared return type range`,
      );
    }
    return ok<Constant, string>({ kind: "Int", value: mv.n, type: returnTypeId });
  }
  return err<string, Constant>(`CTFE result kind '${mv.kind}' is not foldable as a scalar`);
}

/**
 * Rewrite foldable `const fun` calls into their CTFE-computed constants.
 *
 * For every `Call` instruction whose callee is a `const fun` (per
 * `isFoldableCallee`), whose arguments are all foldable constants, whose
 * (callee, args) key has a precomputed folded result, and which carries
 * **no unwind edge** (a folded call provably cannot panic, so the
 * conservative rule simply keeps raising-context calls as runtime
 * calls), the Call is replaced in place by the pair
 *
 * ```text
 * Assign(dest, folded Const)
 * Goto(call.next)          // the Call's continuation edge, preserved
 * ```
 *
 * preserving the original span on the Assign. Because `Call` is a
 * terminator, the `Goto` keeps the continuation block reachable for
 * `computeReachableBlocks` and every CFG walker. Every downstream use
 * of the destination local keeps reading the same local — no use-site
 * rewriting is required.
 *
 * The rewrite is applied to a **clone** of the body (the caller is
 * responsible for cloning; MirCleanup's `cleanupMirBody` receives the
 * already-folded clone). Cached `mir_of` / AMU / CTFE MIR is never
 * mutated.
 *
 * @param body             - The cloned body to rewrite (mutated in place).
 * @param results          - Fold results keyed by
 *                           {@link constFunFoldKey}.
 * @param isFoldableCallee - Classifier for callee DefIds (the `const
 *                           fun` predicate, plus the non-generic guard).
 * @returns `true` when at least one call was folded.
 */
export function applyConstFunFolds(
  body: MirBody,
  results: ReadonlyMap<string, Constant>,
  isFoldableCallee: (defId: DefId) => boolean,
): boolean {
  if (results.size === 0) {
    return false;
  }
  let changed: boolean = false;
  const destTypeByLocal: Map<number, TypeId> = new Map<number, TypeId>();
  for (const local of body.locals) {
    destTypeByLocal.set(local.id, local.type);
  }
  for (let bi: number = 0; bi < body.blocks.length; bi += 1) {
    const block = body.blocks[bi]!;
    let mutated: boolean = false;
    const nextInstrs: MirInstr[] = [];
    for (const instr of block.instructions) {
      const outcome: ReturnType<typeof foldCallInstr> = foldCallInstr(
        instr,
        results,
        isFoldableCallee,
        destTypeByLocal,
      );
      if (outcome.kind === "Kept") {
        nextInstrs.push(instr);
      } else {
        nextInstrs.push(...outcome.instrs);
        mutated = true;
        changed = true;
      }
    }
    if (mutated) {
      (body.blocks as BasicBlock[])[bi] = {
        id: block.id,
        instructions: nextInstrs,
      };
    }
  }
  return changed;
}

/**
 * Fold one `Call` instruction when it matches a precomputed CTFE result.
 *
 * @param instr            - The instruction to try.
 * @param results          - Fold key → folded constant.
 * @param isFoldableCallee - The `const fun` callee classifier.
 * @param destTypeByLocal  - Local id → declared TypeId.
 * @returns `{ kind: "Replaced", instrs }` when the call folds to the
 *          `Assign` + `Goto` pair, or `{ kind: "Kept" }` when the call
 *          stays (a legitimate outcome, not an error).
 */
function foldCallInstr(
  instr: MirInstr,
  results: ReadonlyMap<string, Constant>,
  isFoldableCallee: (defId: DefId) => boolean,
  destTypeByLocal: Map<number, TypeId>,
): { readonly kind: "Replaced"; readonly instrs: readonly MirInstr[] } | { readonly kind: "Kept" } {
  if (instr.kind !== "Call") {
    return { kind: "Kept" };
  }
  // A folded call cannot panic, so a call that could unwind to a
  // `handle` error path is conservatively left as a runtime call.
  if (instr.unwind !== null) {
    return { kind: "Kept" };
  }
  const func: Operand = instr.func;
  if (func.kind !== "Const" || func.value.kind !== "GlobalRef") {
    return { kind: "Kept" };
  }
  const calleeDefId: DefId = func.value.defId;
  if (!isFoldableCallee(calleeDefId)) {
    return { kind: "Kept" };
  }
  const args: Constant[] = [];
  for (const a of instr.args) {
    if (a.kind !== "Const" || !isFoldableConstArg(a.value)) {
      return { kind: "Kept" };
    }
    args.push(a.value);
  }
  // The destination must be a bare local whose declared type is
  // known (the folded constant is typed by the callee's return
  // type, and the assign lowering inserts the usual cast chain).
  if (instr.dest.projections.length !== 0) {
    return { kind: "Kept" };
  }
  const destType: TypeId | undefined = destTypeByLocal.get(instr.dest.local);
  if (destType === undefined) {
    return { kind: "Kept" };
  }
  const key: string = constFunFoldKey(calleeDefId, args);
  const folded: Constant | undefined = results.get(key);
  if (folded === undefined) {
    return { kind: "Kept" };
  }
  const assignBase = {
    kind: "Assign" as const,
    place: instr.dest,
    rvalue: { kind: "Use" as const, operand: { kind: "Const" as const, value: folded } },
  };
  const assign: MirInstr =
    instr.span === undefined ? assignBase : { ...assignBase, span: instr.span };
  const goto: MirInstr = { kind: "Goto", target: instr.next };
  return { kind: "Replaced", instrs: [assign, goto] };
}
