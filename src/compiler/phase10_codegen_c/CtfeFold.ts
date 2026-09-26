/**
 * @file CtfeFold.ts
 * @module asterc.phase10_codegen_c.ctfe_fold
 *
 * CTFE folding of `const fun` calls with compile-time-known arguments at
 * runtime call sites.
 *
 * Spec §6.4.1 ("Dual Execution") guarantees that a `const fun` whose
 * inputs are all compile-time known *can* be evaluated during
 * compilation, and Master Plan §12.4 promises exactly that for "const
 * fun bodies called with compile-time-known arguments" — without a
 * scalar-only qualifier. The existing pipeline only exercised that
 * capability for const/static initializers, meta expansion, and `where`
 * predicates — every ordinary runtime call site of a `const fun` lowered
 * to a full runtime call even when every argument was a MIR `Const`.
 * This module closes that gap at the full fidelity boundary of the
 * Phase 6 interpreter.
 *
 * Architecture (the orchestrator owns the async CTFE demands; Phase 10
 * codegen is synchronous):
 *
 * 1. {@link collectConstFunCallCandidates} (CCodegen) walks the bodies
 *    about to be emitted — including closure / async-block sub-bodies —
 *    and reports every `Call` whose callee is a `const fun` and whose
 *    arguments are all foldable compile-time constants. A per-block
 *    constant environment lets an argument be a local whose last
 *    same-block definition is a constant or an already-folded call, so
 *    chains like `var a = g(1); var b = f(a);` fold once `g` folds.
 * 2. The QueryOrchestrator loops to fixpoint: it awaits `ctfe_eval` for
 *    each unique (callee, args) key ({@link constFunFoldKey}), converts
 *    each successful result into a folded MIR rvalue via
 *    {@link metaValueToFoldedConst}, installs the results, and
 *    re-collects — the newly installed folds expose further all-const
 *    call shapes until no new key appears.
 * 3. {@link applyConstFunFolds} (CCodegen, on a **clone** of each body
 *    right before `cleanupMirBody`) rewrites every matching `Call` into
 *    `Assign(dest, folded rvalue)` + `Goto(call.next)`, applying the
 *    same per-block constant environment so chain call sites see the
 *    folded constants. Downstream use sites of the destination local are
 *    untouched, and the subsequent copy-prop / dead-local cleanup
 *    eliminates the now-unused destination when possible.
 *
 * The foldable boundary — exactly the values the Phase 6 interpreter
 * represents faithfully (its `evalConstant` / `evalRvalue` model), no
 * wider and no narrower:
 *
 * - **Scalar arguments**: `Int`, `Bool`, `Char` (Unicode code point —
 *   the interpreter's own Char representation), `Float` (rounded to
 *   single precision when the constant's interned type is F32 — the
 *   same `Math.fround` discipline the interpreter applies to body
 *   constants), `Str`, `Bytes`.
 * - **`GlobalRef` arguments** referencing an immutable top-level
 *   `const` item: the runtime call passes the const's materialized
 *   value, which is by definition the compile-time value; the
 *   orchestrator resolves it through the same `ctfe_eval` path the
 *   interpreter's `preResolveGlobalRefs` uses. `static` items are
 *   excluded (`var static` storage is mutable at runtime — folding its
 *   initializer value could diverge from the current storage contents),
 *   as are function items and type references (no interpreter value
 *   model for fn pointers).
 * - **Scalar results**: `Int` (range-guarded against the callee's
 *   declared return type), `Bool`, `Text`, `Bytes`, `Float` (the
 *   interpreter rounds F32 arithmetic per operation, so the folded
 *   value is the exact `float` the runtime computes), and `Char` (the
 *   integer result is accepted only when it is a valid Unicode scalar
 *   value — the interpreter's own UB-sanitizer discipline for `as
 *   Char`; an out-of-range result keeps the defined runtime call).
 * - **Array results**: when the declared return type is a fixed array
 *   whose element values all fold to scalar constants, the call folds
 *   to an `Aggregate` rvalue (the same rvalue shape array literals
 *   lower to).
 * - **Excluded (runtime call kept — defined behavior per §6.4.1)**:
 *   `Null` arguments (the interpreter's value model has no Optional
 *   representation, so Optional-specific operations on a folded null
 *   could silently diverge from the runtime's tagged layout),
 *   enum/struct/Maybe/union results (the interpreter models composites
 *   as untagged `Array` values with the variant tag in a side table the
 *   fold result protocol cannot carry — folding them needs the CTFE
 *   result protocol extended with variant identity), and results of
 *   kinds the destination layout cannot represent as a constant.
 *
 * Semantics-preservation argument:
 *
 * - **Purity by construction**: `const fun`s are statically forbidden
 *   from calling non-const callees, reading/writing mutable statics,
 *   performing I/O, clock access, and FFI (E0426 enforcement in Phase
 *   7). A CTFE result is therefore side-effect free, and dropping the
 *   runtime call cannot change program state.
 * - **Fold-on-success only**: if CTFE fails for any reason (step limit,
 *   unsupported operation, error value), the key is simply absent from
 *   the results map and the runtime call is emitted unchanged. CTFE
 *   failure never implies runtime failure (the UB-sanitizer is strictly
 *   stricter than runtime semantics), so the runtime call is the only
 *   sound outcome. The runtime execution remains the defined behavior
 *   (Spec §6.4.1 keeps runtime execution available for every `const
 *   fun`).
 * - **Leak boundary (E0502)**: `evalMirFunction` already rejects
 *   results carrying CTFE heap pointers.
 * - **Range guard**: CTFE arithmetic is unbounded bigint, while runtime
 *   checked arithmetic would panic on overflow. A folded integer is
 *   accepted only when it fits the callee's declared return type range
 *   ({@link intFitsPrimitiveRange}), so the emitted constant is always a
 *   value the runtime computation could legitimately produce.
 */

import type {
  BasicBlock,
  Constant,
  MirBody,
  MirInstr,
  Operand,
  Place,
  Projection,
  Rvalue,
} from "../mir/MirNodes";
import type { DefId } from "../common/Symbol";
import type { TypeId, TypeInterner, TypeRepr } from "../common/Types";
import type { MetaValue } from "../phase6_meta_ctfe/MetaVm";
import { metaBool, metaInt, metaText, metaFloat } from "../phase6_meta_ctfe/MetaVm";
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
 * A successfully folded call value: the MIR rvalue that replaces the
 * call. Scalar results wrap the constant in `Use`; fixed-array results
 * are an `Aggregate` of element constants.
 */
export interface FoldedCallValue {
  /** The rvalue assigned to the call's destination. */
  readonly rvalue: Rvalue;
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
 * @returns A canonical string.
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
 * {@link MetaValue} argument directly.
 *
 * `Int` / `Bool` / `Char` / `Float` / `Str` / `Bytes` map directly onto
 * MetaValue kinds the interpreter represents faithfully. `GlobalRef` is
 * foldable only when it references an immutable top-level `const` item
 * — the caller decides via {@link isFoldableGlobalRefConst} and resolves
 * the value through `ctfe_eval`. `Null` is excluded: the interpreter's
 * value model has no Optional representation, so Optional-specific
 * operations on a folded null could silently diverge from the runtime's
 * tagged layout.
 *
 * @param c - The constant argument.
 * @returns `true` when the argument can be folded through CTFE.
 */
export function isFoldableConstArg(c: Constant): boolean {
  return (
    c.kind === "Int" ||
    c.kind === "Bool" ||
    c.kind === "Char" ||
    c.kind === "Float" ||
    c.kind === "Str" ||
    c.kind === "Bytes"
  );
}

/**
 * Whether a `GlobalRef` constant argument is foldable: only when the
 * referenced DefId denotes an immutable top-level `const` item (its
 * compile-time value equals its runtime value by definition). `static`
 * items (mutable `var static` storage), function items, and type
 * references are excluded.
 *
 * @param defId     - The referenced DefId.
 * @param entryKind - The DefTable symbol kind of the referenced DefId.
 * @returns `true` when the GlobalRef argument may be folded.
 */
export function isFoldableGlobalRefConst(defId: DefId, entryKind: string): boolean {
  void defId;
  return entryKind === "constant";
}

/**
 * Convert a MIR constant argument into the {@link MetaValue} handed to
 * the CTFE interpreter.
 *
 * Integer arguments pass their full bigint value: CTFE arithmetic is
 * spec-level checked arithmetic over unbounded integers, and the
 * destination range guard ({@link intFitsPrimitiveRange}) is applied to
 * the *result*, not to inputs. Float arguments are rounded to single
 * precision when the constant's interned type is F32 — the identical
 * `Math.fround` discipline the interpreter applies to body-internal
 * constants ({@link MetaVm.evalConstant}), so the CTFE computation
 * starts from the exact `float` value the runtime call would pass.
 * `Char` arguments pass their code point as the interpreter's Int
 * representation.
 *
 * @param c              - The constant argument (must satisfy
 *                         {@link isFoldableConstArg}).
 * @param floatTypeIsF32 - Resolver from the constant's interned type to
 *                         "is F32" (the interpreter's own rule: an
 *                         unavailable resolver defaults to F64).
 * @returns `ok` with the MetaValue, or `err` naming the unsupported kind
 *          (the call site keeps its runtime call).
 */
export function constArgToMetaValue(
  c: Constant,
  floatTypeIsF32: (typeId: TypeId) => boolean,
): Result<MetaValue, string> {
  switch (c.kind) {
    case "Int":
      return ok<MetaValue, string>(metaInt(c.value));
    case "Bool":
      return ok<MetaValue, string>(metaBool(c.value));
    case "Char":
      return ok<MetaValue, string>(metaInt(BigInt(c.value)));
    case "Float":
      return ok<MetaValue, string>(
        metaFloat(floatTypeIsF32(c.type) ? Math.fround(c.value) : c.value),
      );
    case "Str":
      return ok<MetaValue, string>(metaText(c.value));
    case "Bytes":
      return ok<MetaValue, string>({ kind: "Bytes", data: c.value });
    case "Null":
      return err<string, MetaValue>(
        "Null arguments are not CTFE-foldable (no interpreter Optional value model)",
      );
    case "GlobalRef":
      return err<string, MetaValue>(
        "GlobalRef arguments are resolved by the orchestrator, not here",
      );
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
      return value === 0n || value === 1n;
    case "Char":
    case "F32":
    case "F64": {
      // Non-integer primitives are folded through their own result
      // paths, never the integer range guard.
      return false;
    }
    default: {
      // Non-primitive TypeRepr kinds never fit an integer range.
      return false;
    }
  }
}

/**
 * Whether a code point is a valid Unicode scalar value (Spec §8.5 Char
 * invariant): within U+0000..U+10FFFF and outside the surrogate range
 * U+D800..U+DFFF. The interpreter's `as Char` UB-sanitizer applies the
 * same rule, and the lexer rejects non-scalar Char literals.
 *
 * @param codePoint - The candidate code point.
 * @returns `true` when the value may be folded into a Char.
 */
export function isValidCharScalarValue(codePoint: number): boolean {
  return (
    Number.isInteger(codePoint) &&
    codePoint >= 0 &&
    codePoint <= 0x10ffff &&
    !(codePoint >= 0xd800 && codePoint <= 0xdfff)
  );
}

/**
 * Convert a scalar {@link MetaValue} into the MIR `Constant` typed by
 * `typedAs`.
 *
 * @param mv      - The CTFE result value.
 * @param typedAs - The TypeId the constant is stamped with (the callee's
 *                  declared return type, or the array element type).
 * @param interner - The type interner (to resolve `typedAs`).
 * @returns `ok` with the constant, or `err` naming why the shape is not
 *          foldable as a scalar constant (the call keeps its runtime
 *          call).
 */
function scalarMetaValueToConstant(
  mv: MetaValue,
  typedAs: TypeId,
  interner: TypeInterner,
): Result<Constant, string> {
  switch (mv.kind) {
    case "Bool":
      return ok<Constant, string>({ kind: "Bool", value: mv.b });
    case "Int": {
      const repr: TypeRepr = interner.resolve(typedAs);
      if (repr.kind === "Primitive" && repr.prim === "Char") {
        const codePoint: number = Number(mv.n);
        if (!isValidCharScalarValue(codePoint)) {
          return err<string, Constant>(
            `CTFE Char result U+${codePoint.toString(16)} is not a Unicode scalar value`,
          );
        }
        return ok<Constant, string>({ kind: "Char", value: codePoint });
      }
      if (!intFitsPrimitiveRange(mv.n, repr)) {
        return err<string, Constant>(
          `CTFE result ${mv.n} does not fit the declared return type range`,
        );
      }
      return ok<Constant, string>({ kind: "Int", value: mv.n, type: typedAs });
    }
    case "Text":
      return ok<Constant, string>({ kind: "Str", value: mv.s });
    case "Bytes":
      return ok<Constant, string>({ kind: "Bytes", value: mv.data });
    case "Float": {
      const repr: TypeRepr = interner.resolve(typedAs);
      if (repr.kind !== "Primitive" || (repr.prim !== "F32" && repr.prim !== "F64")) {
        return err<string, Constant>(`CTFE Float result requires an F32/F64 declared return type`);
      }
      return ok<Constant, string>({ kind: "Float", value: mv.value, type: typedAs });
    }
    case "DeclHandle":
    case "ExprHandle":
    case "TypeHandle":
    case "PatHandle":
    case "Array":
    case "TypeInfo":
    case "Field":
    case "AstList":
    case "Unit":
      return err<string, Constant>(`CTFE result kind '${mv.kind}' is not a scalar value`);
  }
}

/**
 * Convert a successful CTFE {@link MetaValue} result into the folded MIR
 * rvalue that replaces the runtime call.
 *
 * The accepted boundary is exactly the interpreter's faithful value
 * model: scalar results (`Int` range-guarded against the callee's
 * declared return type, `Bool`, `Text`, `Bytes`, `Float` — already
 * rounded per-operation by the interpreter for F32, and `Char` via the
 * interpreter's Int representation validated as a Unicode scalar value)
 * fold to `Use(Const)` rvalues; fixed-array results whose elements are
 * all scalar-foldable fold to an `Aggregate` rvalue of element
 * constants, the same rvalue shape array literals lower to. Aggregate
 * results of other composite kinds (struct / enum / Maybe / union /
 * nested arrays) keep the runtime call: the interpreter models
 * composites as untagged `Array` values with variant identity in a side
 * table the fold-result protocol cannot carry.
 *
 * @param mv           - The CTFE result (post-E0502 leak check).
 * @param returnTypeId - The interned TypeId of the callee's declared
 *                       return type (used for the constant's type so the
 *                       C literal carries the correct suffix/cast).
 * @param interner     - The type interner (to resolve the return type).
 * @returns `ok` with the folded rvalue, or `err` when the result kind
 *          is not foldable or a value is out of its type's domain.
 */
export function metaValueToFoldedConst(
  mv: MetaValue,
  returnTypeId: TypeId,
  interner: TypeInterner,
): Result<FoldedCallValue, string> {
  const scalarRes: Result<Constant, string> = scalarMetaValueToConstant(mv, returnTypeId, interner);
  if (scalarRes.ok) {
    return ok<FoldedCallValue, string>({
      rvalue: { kind: "Use", operand: { kind: "Const", value: scalarRes.value } },
    });
  }
  if (mv.kind === "Array") {
    const repr: TypeRepr = interner.resolve(returnTypeId);
    if (repr.kind !== "Array") {
      return err<string, FoldedCallValue>(
        `CTFE array result cannot fold into non-array return type`,
      );
    }
    if (mv.items.length !== Number(repr.length)) {
      return err<string, FoldedCallValue>(
        `CTFE array result length ${mv.items.length} does not match declared array length ${repr.length}`,
      );
    }
    const fields: Operand[] = [];
    for (const item of mv.items) {
      const elemRes: Result<Constant, string> = scalarMetaValueToConstant(
        item,
        repr.elem,
        interner,
      );
      if (!elemRes.ok) {
        return err<string, FoldedCallValue>(
          `CTFE array element is not foldable as a scalar constant: ${elemRes.error}`,
        );
      }
      fields.push({ kind: "Const", value: elemRes.value });
    }
    return ok<FoldedCallValue, string>({
      rvalue: { kind: "Aggregate", ty: returnTypeId, fields },
    });
  }
  return err<string, FoldedCallValue>(scalarRes.error);
}

/**
 * The per-block compile-time constant environment used by both the
 * candidate collector (over the original bodies) and the fold rewrite
 * (over the emitted prefix of each block). Within one MIR block the
 * instructions execute in order, so the environment is exact: an entry
 * is killed by any other definition of the local, and entries are only
 * ever set by definitions whose value is a known constant.
 */
export class BlockConstEnv {
  /** local id → known constant value. */
  private readonly values: Map<number, Constant> = new Map<number, Constant>();

  /**
   * Observe one instruction and update the environment.
   *
   * Soundness rules (the environment feeds fold argument values, so a
   * stale entry would be silently wrong output):
   *
   * - A bare `Assign` of a `Const` operand establishes the entry; any
   *   other bare definition kills it.
   * - A projected write never establishes a whole-local constant. A
   *   write through a `Deref` may mutate ANY address-taken local, so it
   *   clears the whole environment; Field/Downcast/Index writes kill
   *   the base local's entry.
   * - A call that FOLDS is a pure `const fun` invocation: it defines
   *   its destination and mutates nothing, so the entry is set. Any
   *   other call may mutate borrowed locals through reference arguments
   *   and clears the whole environment.
   * - `Borrow` defines the reference temp and mutates nothing; `Drop`
   *   runs a destructor on the dropped local's own storage.
   *
   * @param instr            - The instruction.
   * @param isFoldableCallee - The `const fun` callee classifier.
   * @param isFoldableGRef   - The immutable-const GlobalRef classifier.
   * @param foldedConstants  - Installed fold key → folded scalar
   *                           constant (chains).
   */
  public observe(
    instr: MirInstr,
    isFoldableCallee: (defId: DefId) => boolean,
    isFoldableGRef: (defId: DefId) => boolean,
    foldedConstants: ReadonlyMap<string, Constant>,
  ): void {
    if (instr.kind === "Assign") {
      if (instr.place.projections.length === 0) {
        if (instr.rvalue.kind === "Use" && instr.rvalue.operand.kind === "Const") {
          this.values.set(instr.place.local, instr.rvalue.operand.value);
        } else {
          this.values.delete(instr.place.local);
        }
        return;
      }
      if (placeHasDeref(instr.place)) {
        this.clearAll();
      } else {
        this.values.delete(instr.place.local);
      }
      return;
    }
    if (instr.kind === "Call") {
      if (instr.dest.projections.length === 0) {
        const keyRes: Result<string, string> = callFoldKey(
          instr,
          isFoldableCallee,
          isFoldableGRef,
          this,
        );
        if (keyRes.ok) {
          const folded: Constant | undefined = foldedConstants.get(keyRes.value);
          if (folded !== undefined) {
            // A folded call is a pure `const fun` invocation: it
            // defines its destination and mutates nothing.
            this.values.set(instr.dest.local, folded);
            return;
          }
        }
      }
      // Unknown call: reference arguments may alias any borrowed
      // local, and the destination may be projected. Clear everything.
      this.clearAll();
      return;
    }
    if (instr.kind === "Move" || instr.kind === "Copy") {
      if (instr.dest.projections.length === 0) {
        this.values.delete(instr.dest.local);
        if (instr.src.projections.length === 0) {
          const known: Constant | undefined = this.values.get(instr.src.local);
          if (known !== undefined) {
            this.values.set(instr.dest.local, known);
          }
        }
        return;
      }
      if (placeHasDeref(instr.dest)) {
        this.clearAll();
      } else {
        this.values.delete(instr.dest.local);
      }
      return;
    }
    if (instr.kind === "Borrow") {
      // Borrowing defines the reference temp and does not mutate the
      // borrowee. A reference temp never legitimately holds a
      // compile-time constant; kill its entry for hygiene.
      if (instr.dest.projections.length === 0) {
        this.values.delete(instr.dest.local);
      }
      return;
    }
    if (instr.kind === "Drop") {
      // Dropping runs the local's destructor on its own storage; other
      // locals' values are untouched.
      if (instr.place.projections.length === 0) {
        this.values.delete(instr.place.local);
      }
      return;
    }
    // Suspend / Goto / Branch / Return: no value effects.
  }

  /**
   * Clear every environment entry (aliasing-conservative reset).
   */
  private clearAll(): void {
    this.values.clear();
  }

  /**
   * A copy of this environment, for CFG dataflow snapshots.
   *
   * @returns An independent copy with the same entries.
   */
  public copy(): BlockConstEnv {
    const copy: BlockConstEnv = new BlockConstEnv();
    for (const [local, constant] of this.values) {
      copy.values.set(local, constant);
    }
    return copy;
  }

  /**
   * The current entries, for the dataflow meet.
   *
   * @returns The local → constant pairs.
   */
  public entries(): readonly (readonly [number, Constant])[] {
    return Array.from(this.values.entries());
  }

  /**
   * Structural equality of two environments under the constant value
   * fingerprints (Int/Float/Bool/Char/Str/Bytes by value, GlobalRef by
   * DefId — never object identity).
   *
   * @param other - The environment to compare against.
   * @returns `true` when both hold the same entries with equal values.
   */
  public equalsEnv(other: BlockConstEnv): boolean {
    if (this.values.size !== other.values.size) {
      return false;
    }
    for (const [local, constant] of this.values) {
      const otherConstant: Constant | undefined = other.values.get(local);
      if (otherConstant === undefined) {
        return false;
      }
      if (constantFingerprint(constant) !== constantFingerprint(otherConstant)) {
        return false;
      }
    }
    return true;
  }

  /**
   * The dataflow meet (greatest lower bound) of the environments along
   * a join's incoming edges: a local survives only when EVERY edge's
   * environment holds it with an equal constant value. The meet of any
   * environment with an empty one is empty, so a join with an edge that
   * never saw the constant conservatively drops it.
   *
   * @param envs - The incoming-edge environments (may be empty).
   * @returns The joined environment.
   */
  public static meet(envs: readonly BlockConstEnv[]): BlockConstEnv {
    if (envs.length === 0) {
      return new BlockConstEnv();
    }
    const joined: BlockConstEnv = envs[0]!.copy();
    for (let i: number = 1; i < envs.length; i += 1) {
      const edge: BlockConstEnv = envs[i]!;
      for (const [local, constant] of joined.entries()) {
        const other: Constant | undefined = (() => {
          const found = edge.entries().find(([l]) => l === local);
          return found !== undefined ? found[1] : undefined;
        })();
        if (other === undefined || constantFingerprint(constant) !== constantFingerprint(other)) {
          joined.remove(local);
        }
      }
    }
    return joined;
  }

  /**
   * Drop one local's entry.
   *
   * @param local - The local whose entry to remove.
   */
  private remove(local: number): void {
    this.values.delete(local);
  }

  /**
   * The known constant value of an argument operand, if any.
   *
   * @param op - The call argument operand.
   * @returns `ok` with the constant, or `err` when the operand's value
   *          is not a compile-time constant in this block.
   */
  public constantOfOperand(op: Operand): Result<Constant, string> {
    if (op.kind === "Const") {
      return ok<Constant, string>(op.value);
    }
    if (op.kind === "Use" && op.place.projections.length === 0) {
      const known: Constant | undefined = this.values.get(op.place.local);
      if (known !== undefined) {
        return ok<Constant, string>(known);
      }
    }
    return err<string, Constant>("operand value is not a compile-time constant in this block");
  }
}

/**
 * Whether a place's projection chain contains a `Deref` — a write to
 * such a place goes through a reference and may mutate any local whose
 * address was taken, so constant-environment entries cannot survive it.
 *
 * @param place - The place to inspect.
 * @returns `true` when the chain dereferences a reference.
 */
function placeHasDeref(place: Place): boolean {
  return place.projections.some((proj: Projection): boolean => proj.kind === "Deref");
}

/**
 * The successor block ids of a block under every terminator edge
 * (Goto, Branch both arms, Call continuation + unwind, Suspend resume).
 *
 * @param block - The block whose successors to collect.
 * @returns The successor ids.
 */
function blockSuccessors(block: BasicBlock): number[] {
  const successors: number[] = [];
  for (const instr of block.instructions) {
    if (instr.kind === "Goto") {
      successors.push(instr.target);
    } else if (instr.kind === "Branch") {
      successors.push(instr.then);
      successors.push(instr.else);
    } else if (instr.kind === "Call") {
      successors.push(instr.next);
      if (instr.unwind !== null) {
        successors.push(instr.unwind);
      }
    } else if (instr.kind === "Suspend") {
      successors.push(instr.resumeBlock);
    }
  }
  return successors;
}

/**
 * Forward constant dataflow over the body's CFG: for every block, the
 * environment holding at its ENTRY. The transfer function is
 * {@link BlockConstEnv.observe} (whose kill rules are conservative);
 * the join is {@link BlockConstEnv.meet} — a local survives a join only
 * when every incoming edge agrees on its constant value. The worklist
 * iterates to a fixed point; the meet only sheds entries, so iteration
 * terminates.
 *
 * @param body             - The body to analyze (never mutated).
 * @param isFoldableCallee - The `const fun` callee classifier.
 * @param isFoldableGRef   - The immutable-const GlobalRef classifier.
 * @param foldedConstants  - Installed fold key → folded scalar constant
 *                           (chain propagation sources).
 * @returns Block index → entry environment.
 */
export function computeBlockInEnvs(
  body: MirBody,
  isFoldableCallee: (defId: DefId) => boolean,
  isFoldableGRef: (defId: DefId) => boolean,
  foldedConstants: ReadonlyMap<string, Constant>,
): Map<number, BlockConstEnv> {
  const preds: Map<number, number[]> = new Map<number, number[]>();
  for (let bi: number = 0; bi < body.blocks.length; bi += 1) {
    for (const succ of blockSuccessors(body.blocks[bi]!)) {
      const list: number[] | undefined = preds.get(succ);
      if (list === undefined) {
        preds.set(succ, [bi]);
      } else if (!list.includes(bi)) {
        list.push(bi);
      }
    }
  }
  const outEnvs: Map<number, BlockConstEnv> = new Map<number, BlockConstEnv>();
  const inEnvs: Map<number, BlockConstEnv> = new Map<number, BlockConstEnv>();
  const worklist: number[] = body.blocks.length > 0 ? [0] : [];
  while (worklist.length > 0) {
    const bi: number = worklist.shift()!;
    const predList: number[] | undefined = preds.get(bi);
    const inEnv: BlockConstEnv =
      predList === undefined
        ? new BlockConstEnv()
        : BlockConstEnv.meet(
            predList
              .filter((p: number): boolean => outEnvs.has(p))
              .map((p: number): BlockConstEnv => outEnvs.get(p)!),
          );
    const cached: BlockConstEnv | undefined = inEnvs.get(bi);
    if (cached !== undefined && cached.equalsEnv(inEnv)) {
      continue;
    }
    inEnvs.set(bi, inEnv);
    const outEnv: BlockConstEnv = inEnv.copy();
    for (const instr of body.blocks[bi]!.instructions) {
      outEnv.observe(instr, isFoldableCallee, isFoldableGRef, foldedConstants);
    }
    outEnvs.set(bi, outEnv);
    for (const succ of blockSuccessors(body.blocks[bi]!)) {
      worklist.push(succ);
    }
  }
  return inEnvs;
}

/**
 * The fold key of a Call instruction under a block constant environment
 * (exposed for the candidate collector, which evaluates the same keys
 * the rewriter consumes).
 *
 * @param instr            - The Call instruction.
 * @param env              - The block's constant environment.
 * @param isFoldableCallee - The `const fun` callee classifier.
 * @param isFoldableGRef   - The immutable-const GlobalRef classifier.
 * @returns `ok` with the fold key, or `err` naming why the call is not
 *          foldable.
 */
export function constFunCallFoldKey(
  instr: MirInstr,
  env: BlockConstEnv,
  isFoldableCallee: (defId: DefId) => boolean,
  isFoldableGRef: (defId: DefId) => boolean,
): Result<string, string> {
  return callFoldKey(instr, isFoldableCallee, isFoldableGRef, env);
}

/**
 * Compute the fold key of a Call instruction given a constant
 * environment.
 *
 * @param instr            - The Call instruction.
 * @param isFoldableCallee - The `const fun` callee classifier.
 * @param isFoldableGRef   - The immutable-const GlobalRef classifier.
 * @param env              - The block's constant environment.
 * @returns `ok` with the fold key, or `err` naming why the call is not
 *          foldable (a legitimate outcome — the runtime call stays).
 */
function callFoldKey(
  instr: MirInstr,
  isFoldableCallee: (defId: DefId) => boolean,
  isFoldableGRef: (defId: DefId) => boolean,
  env: BlockConstEnv,
): Result<string, string> {
  if (instr.kind !== "Call") {
    return err<string, string>("not a Call instruction");
  }
  if (instr.unwind !== null) {
    // A folded call cannot panic, so a call that could unwind to a
    // `handle` error path is conservatively left as a runtime call.
    return err<string, string>("call carries an unwind edge");
  }
  const func: Operand = instr.func;
  if (func.kind !== "Const" || func.value.kind !== "GlobalRef") {
    return err<string, string>("callee is not a direct GlobalRef");
  }
  const calleeDefId: DefId = func.value.defId;
  if (!isFoldableCallee(calleeDefId)) {
    return err<string, string>("callee is not a non-generic const fun");
  }
  const args: Constant[] = [];
  for (const a of instr.args) {
    const knownRes: Result<Constant, string> = env.constantOfOperand(a);
    if (!knownRes.ok) {
      return err<string, string>(knownRes.error);
    }
    const known: Constant = knownRes.value;
    if (isFoldableConstArg(known)) {
      args.push(known);
      continue;
    }
    if (known.kind === "GlobalRef" && isFoldableGRef(known.defId)) {
      args.push(known);
      continue;
    }
    return err<string, string>(`argument kind '${known.kind}' is not CTFE-foldable`);
  }
  return ok<string, string>(constFunFoldKey(calleeDefId, args));
}

/**
 * Rewrite foldable `const fun` calls into their CTFE-computed values.
 *
 * For every `Call` instruction whose (callee, args) key — computed under
 * the block's constant environment, so an argument may be a local whose
 * last same-block definition is a constant or an earlier folded call —
 * has a precomputed folded result, and which carries **no unwind edge**,
 * the Call is replaced in place by the pair
 *
 * ```text
 * Assign(dest, folded rvalue)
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
 * Chain arguments are resolved by {@link computeBlockInEnvs} forward
 * dataflow over the clone's CFG; because a fold turns a `Call` into a
 * constant `Assign` (exposing new constants downstream), the
 * dataflow + rewrite passes iterate to a fixed point: each pass folds
 * what the current constants make foldable, and the next pass sees the
 * constants the previous pass installed. The pass count is bounded by
 * the body's chain depth.
 *
 * @param body             - The cloned body to rewrite (mutated in place).
 * @param results          - Fold results keyed by
 *                           {@link constFunFoldKey}.
 * @param foldedConstants  - Fold key → folded scalar constant, used to
 *                           propagate chain arguments (`f(g(1))` shapes).
 * @param isFoldableCallee - Classifier for callee DefIds (the `const
 *                           fun` predicate, plus the non-generic guard).
 * @param isFoldableGRef   - Classifier for GlobalRef argument DefIds
 *                           (immutable `const` items only).
 * @returns `true` when at least one call was folded.
 */
export function applyConstFunFolds(
  body: MirBody,
  results: ReadonlyMap<string, FoldedCallValue>,
  foldedConstants: ReadonlyMap<string, Constant>,
  isFoldableCallee: (defId: DefId) => boolean,
  isFoldableGRef: (defId: DefId) => boolean,
): boolean {
  if (results.size === 0) {
    return false;
  }
  let anyChanged: boolean = false;
  const MAX_PASSES: number = 16;
  for (let pass: number = 0; pass < MAX_PASSES; pass += 1) {
    const inEnvs: Map<number, BlockConstEnv> = computeBlockInEnvs(
      body,
      isFoldableCallee,
      isFoldableGRef,
      foldedConstants,
    );
    let passChanged: boolean = false;
    for (let bi: number = 0; bi < body.blocks.length; bi += 1) {
      const block = body.blocks[bi]!;
      let mutated: boolean = false;
      const nextInstrs: MirInstr[] = [];
      const env: BlockConstEnv = (inEnvs.get(bi) ?? new BlockConstEnv()).copy();
      for (const instr of block.instructions) {
        const outcome: ReturnType<typeof foldCallInstr> = foldCallInstr(
          instr,
          results,
          isFoldableCallee,
          isFoldableGRef,
          env,
        );
        if (outcome.kind === "Kept") {
          env.observe(instr, isFoldableCallee, isFoldableGRef, foldedConstants);
          nextInstrs.push(instr);
        } else {
          for (const replaced of outcome.instrs) {
            env.observe(replaced, isFoldableCallee, isFoldableGRef, foldedConstants);
            nextInstrs.push(replaced);
          }
          mutated = true;
          passChanged = true;
        }
      }
      if (mutated) {
        (body.blocks as BasicBlock[])[bi] = {
          id: block.id,
          instructions: nextInstrs,
        };
      }
    }
    if (!passChanged) {
      break;
    }
    anyChanged = true;
  }
  return anyChanged;
}

/**
 * Fold one `Call` instruction when it matches a precomputed CTFE result.
 *
 * @param instr            - The instruction to try.
 * @param results          - Fold key → folded rvalue.
 * @param isFoldableCallee - The `const fun` callee classifier.
 * @param isFoldableGRef   - The immutable-const GlobalRef classifier.
 * @param env              - The block's constant environment (updated by
 *                           the caller as instructions are emitted; its
 *                           chain entries come from the caller's
 *                           `foldedConstants` via `observe`).
 * @returns `{ kind: "Replaced", instrs }` when the call folds to the
 *          `Assign` + `Goto` pair, or `{ kind: "Kept" }` when the call
 *          stays (a legitimate outcome, not an error).
 */
function foldCallInstr(
  instr: MirInstr,
  results: ReadonlyMap<string, FoldedCallValue>,
  isFoldableCallee: (defId: DefId) => boolean,
  isFoldableGRef: (defId: DefId) => boolean,
  env: BlockConstEnv,
): { readonly kind: "Replaced"; readonly instrs: readonly MirInstr[] } | { readonly kind: "Kept" } {
  if (instr.kind !== "Call") {
    return { kind: "Kept" };
  }
  const keyRes: Result<string, string> = callFoldKey(instr, isFoldableCallee, isFoldableGRef, env);
  if (!keyRes.ok) {
    return { kind: "Kept" };
  }
  const key: string = keyRes.value;
  const folded: FoldedCallValue | undefined = results.get(key);
  if (folded === undefined) {
    return { kind: "Kept" };
  }
  // The destination must be a bare local whose declared type is
  // known (the folded rvalue is typed by the callee's return type,
  // and the assign lowering inserts the usual cast chain).
  if (instr.dest.projections.length !== 0) {
    return { kind: "Kept" };
  }
  const assignBase = {
    kind: "Assign" as const,
    place: instr.dest,
    rvalue: folded.rvalue,
  };
  const assign: MirInstr =
    instr.span === undefined ? assignBase : { ...assignBase, span: instr.span };
  const goto: MirInstr = { kind: "Goto", target: instr.next };
  return { kind: "Replaced", instrs: [assign, goto] };
}
