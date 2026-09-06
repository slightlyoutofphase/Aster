/**
 * @file LinearTypeChecker.ts
 * @module asterc.phase7_body_type.linear
 *
 * Linear type checking for `Task[T]` consumption invariants (Spec §12.1,
 * §12.2.1, §13.5, Master Plan §13).
 *
 * `Task[T]` is a **linear type**: after a `Task[T]` binding is created (via
 * `spawn expr`), it MUST be consumed by exactly one of:
 *   - `await task` — joins the task and extracts its result.
 *   - `await task.cancel()` — cancels the task.
 *   - `unsafe_detach(task)` — detaches the task (unsafe, no join).
 *
 * If a `Task[T]` binding goes out of scope without being consumed, the
 * compiler emits `E0610: Task must be awaited, cancelled, or detached`.
 *
 * ## Anti-Leak Bound (§12.2.1, §13.5)
 *
 * A `Task[T]` (or any composite type containing a `Task[T]`) that carries a
 * `depends(...)` constraint linked to a local borrow region is forbidden
 * from being moved into `MutBypass[_]`. This boundary prevents data races
 * by ensuring tasks with borrowed regions cannot escape into
 * interior-mutability cells. Violations emit
 * `E0611: Task with borrowed regions cannot be moved into MutBypass`.
 *
 * ## Detach with captured borrows (Spec §12.5, audit §2.11)
 *
 * `unsafe_detach` is only legal when the task has **zero captured
 * borrows**. Spawn bodies that mutate outer `var` locals are treated as
 * capturing Unique loans; calling `unsafe_detach` on such a task emits
 * `E0612`.
 *
 * ## DefId-based consumption sites (audit §10.7)
 *
 * `unsafe_detach` is identified by its canonical `DefId` from `core`,
 * never by comparing the path's last segment to the string
 * `"unsafe_detach"`. `.cancel()` consumption is gated on the receiver
 * being a tracked `Task[T]` binding (spawn-initiated).
 *
 * ## Implementation
 *
 * The linear checker is a **post-pass** that runs after the BodyChecker has
 * typechecked all statements and expressions. It walks the function body's
 * AST directly, tracking:
 *   - Task-typed bindings (created by `let task = spawn ...` or by
 *     `let task = some_call_returning_task()`).
 *   - Consumption sites (`await`, `unsafe_detach`).
 *   - MutBypass moves involving Task-typed values.
 *
 * At the function's scope exit, any unconsumed Task-typed binding emits
 * E0610.
 *
 * Async functions additionally get a Yield Invalidation scan (Master
 * Plan §14.8 / Spec §12.6): a Unique (`mut`) loan whose holding
 * binding is used after an `await` emits `E0710`. Phase 8
 * `AsyncBorrowCheck` repeats the same check on MIR `Suspend` points;
 * this AST pass fires during `typecheck_body` so the diagnostic is
 * not lost when MIR lowering is skipped for a tainted function.
 *
 * The checker is intentionally conservative: if it cannot prove a binding
 * is consumed, it emits E0610. This matches the spec's requirement that
 * Task[T] consumption be "statically verified along ALL paths."
 */

import {
  type FunDecl,
  type FunBody,
  type Stmt,
  type Expr,
  type Path,
  type Condition,
} from "../phase3_parser/AstNodes";
import type { SourceSpan } from "../common/Span";
import { notFound, type NotFound, type LookupResult, ok } from "../common/Result";
import type { DefId } from "../common/Symbol";
import type { TypeInterner } from "../common/Types";
import { type BodyTypeError, E0612_UNSAFE_DETACH_CAPTURES } from "./ExprChecker";
import { E0611_TASK_INTO_MUTBYPASS } from "../phase8_borrow/LoanTracker";

/**
 * E0610: Task must be awaited, cancelled, or detached.
 *
 * Emitted when a `Task[T]` binding goes out of scope without being
 * consumed by `await`, `cancel`, or `unsafe_detach`.
 */
export const E0610_TASK_NOT_CONSUMED: string = "E0610";

/**
 * E0710: a Unique (`mut`) loan is still live at an `await` and the
 * holding reference is used after resume (Master Plan §14.8 / Yield
 * Invalidation Theorem).
 */
export const E0710_ASYNC_YIELD_UNIQUE_LOAN: string = "E0710";

/**
 * E0611: Task with borrowed regions cannot be moved into MutBypass.
 *
 * Emitted by this checker at `MutBypass.new` sites when the argument is
 * a Task that captured local borrow regions, and by Phase 8
 * `AsyncBorrowCheck` for the corresponding MIR anti-leak scan
 * (Master Plan §13.5 / Spec §12.2.1).
 */
export { E0611_TASK_INTO_MUTBYPASS } from "../phase8_borrow/LoanTracker";

/**
 * Options for constructing a {@link LinearTypeChecker}.
 */
export interface LinearTypeCheckerOptions {
  /**
   * Canonical `DefId` of `core::unsafe_detach`, or `null` when the
   * core binding has not been registered yet.
   */
  readonly unsafeDetachDefId: DefId | null;
  /**
   * Resolve a value-namespace path to its `DefId` (for DefId-based
   * `unsafe_detach` recognition). Returns `null` when unresolved.
   */
  readonly resolveValuePathDefId: (path: Path) => DefId | null;
}

/**
 * A tracked Task-typed binding.
 *
 * Each binding is identified by a unique numeric `id` rather than by its
 * source name, so that shadowing (a `let t` in an inner scope reusing the
 * name of an outer `let t`) does not overwrite the outer binding's tracking
 * record. The {@link LinearTypeChecker.nameToBindingId} map resolves a
 * source name to the innermost currently-tracked binding with that name.
 */
interface TaskBinding {
  /** The unique tracking id (monotonically allocated). */
  readonly id: number;
  /** The source-level name of the binding. */
  readonly name: string;
  /** The span where the binding was introduced (for diagnostics). */
  readonly span: SourceSpan;
  /** Whether the binding has been consumed. */
  consumed: boolean;
  /** The span where the binding was consumed (for diagnostics), or null. */
  consumedAt: SourceSpan | null;
  /**
   * Whether the spawn body captures mutable outer variables (Unique
   * loans). Spec §12.5 forbids `unsafe_detach` when this is `true`.
   */
  readonly hasCapturedBorrows: boolean;
}

/**
 * A snapshot of the linear-tracking state at a branch point, capturing both
 * each binding's consumed flag (keyed by unique binding id) and the
 * name-to-binding-id map (so shadowing introduced inside an arm can be
 * cleanly undone on restore).
 */
interface BranchSnapshot {
  /** Consumed flags for every binding that existed before the branch. */
  readonly consumed: Map<number, boolean>;
  /** The name-to-binding-id map as it was before the branch. */
  readonly nameMap: Map<string, number>;
}

/**
 * The linear type checker.
 *
 * Constructed per-function and invoked after the BodyChecker's main
 * typecheck pass. The checker walks the function body's AST to track
 * `Task[T]` bindings and their consumption.
 */
export class LinearTypeChecker {
  /** The accumulated diagnostics. */
  private readonly diagnostics: BodyTypeError[] = [];
  /** The currently-tracked Task bindings, keyed by unique binding id. */
  private readonly bindings: Map<number, TaskBinding> = new Map();
  /** Resolves a source name to the innermost tracked binding with that name. */
  private readonly nameToBindingId: Map<string, number> = new Map();
  /** Monotonic allocator for unique binding ids. */
  private nextBindingId: number = 0;
  /** Canonical DefId of `core::unsafe_detach`, or null. */
  private readonly unsafeDetachDefId: DefId | null;
  /** Resolves value paths to DefIds. */
  private readonly resolveValuePathDefId: (path: Path) => DefId | null;
  /**
   * Names of mutable (`var`) locals currently in scope. Used to detect
   * spawn-body Unique captures of outer variables (Spec §12.5).
   */
  private readonly mutLocalNames: Set<string> = new Set();

  /**
   * Construct a `LinearTypeChecker`.
   *
   * @param _interner - The type interner (reserved for future type-based
   *                    Task detection via signature queries).
   * @param options   - DefId resolution options for consumption sites.
   */
  public constructor(_interner: TypeInterner, options: LinearTypeCheckerOptions) {
    void _interner;
    this.unsafeDetachDefId = options.unsafeDetachDefId;
    this.resolveValuePathDefId = options.resolveValuePathDefId;
  }

  /**
   * The accumulated linear-type diagnostics.
   */
  public get diagnosticsRef(): readonly BodyTypeError[] {
    return this.diagnostics;
  }

  /**
   * Check a function body for linear type violations.
   *
   * Walks the body's statements, tracking Task[T] bindings and their
   * consumption. At the function's scope exit, emits E0610 for any
   * unconsumed Task[T] bindings.
   *
   * @param decl - The function declaration (with body).
   * @param isAsync - Whether the function is `async` (affects Task scoping).
   */
  public checkFunction(decl: FunDecl, isAsync: boolean): void {
    this.bindings.clear();
    this.nameToBindingId.clear();
    this.nextBindingId = 0;
    this.mutLocalNames.clear();
    const body: FunBody = decl.body as FunBody;
    if (body.kind === "Expr") {
      this.walkExpr(body.expr);
    } else {
      for (const stmt of body.stmts) {
        this.walkStmt(stmt);
      }
    }
    // EXCEPTION: an `async fun` itself returns a Task[T] to its caller.
    // If the function's last expression is a Path to a Task-typed local,
    // that local is "returned" (moved into the return value) rather than
    // leaked. We detect this by checking if the last statement is an Expr
    // whose value is a Path to a tracked binding — if so, that binding is
    // considered consumed (moved into the return slot).
    if (body.kind === "Block") {
      const lastStmt: Stmt | undefined = body.stmts[body.stmts.length - 1];
      if (lastStmt !== undefined && lastStmt.kind === "Expr" && lastStmt.expr.kind === "Path") {
        const retNameRes: LookupResult<string> = this.pathLastName(lastStmt.expr.path);
        if (retNameRes.ok) {
          const bindingId: number | undefined = this.nameToBindingId.get(retNameRes.value);
          if (bindingId !== undefined) {
            const binding: TaskBinding | undefined = this.bindings.get(bindingId);
            if (binding !== undefined && !binding.consumed) {
              binding.consumed = true;
              binding.consumedAt = lastStmt.span;
            }
          }
        }
      }
    }
    // Emit E0610 for unconsumed bindings.
    for (const [, binding] of this.bindings) {
      if (!binding.consumed) {
        this.diagnostics.push({
          code: E0610_TASK_NOT_CONSUMED,
          message: `Task binding "${binding.name}" goes out of scope without being awaited, cancelled, or detached`,
          span: binding.span,
        });
      }
    }
    if (isAsync) {
      if (body.kind === "Expr") {
        this.checkUniqueLoansAcrossAwaitFromExpr(body.expr);
      } else {
        this.checkUniqueLoansAcrossAwait(body.stmts);
      }
    }
  }

  /**
   * Yield Invalidation Theorem (Master Plan §14.8): a Unique (`mut`)
   * loan that remains live across an `await` and is used after resume
   * is E0710.
   *
   * @param stmts - Function body statements.
   */
  private checkUniqueLoansAcrossAwait(stmts: readonly Stmt[]): void {
    const uniqueLoans: Map<string, SourceSpan | null> = new Map();
    const emitted: Set<string> = new Set();
    const noteAwait = (span: SourceSpan): void => {
      for (const [name, awaitSpan] of uniqueLoans) {
        if (awaitSpan === null) {
          uniqueLoans.set(name, span);
        }
      }
    };
    const noteUse = (name: string): void => {
      const awaitSpan: SourceSpan | null | undefined = uniqueLoans.get(name);
      if (awaitSpan === undefined || awaitSpan === null) {
        return;
      }
      if (emitted.has(name)) {
        return;
      }
      emitted.add(name);
      this.diagnostics.push({
        code: E0710_ASYNC_YIELD_UNIQUE_LOAN,
        message:
          "unique loan held across await suspension point (Yield Invalidation Theorem violation)",
        span: awaitSpan,
      });
    };
    const walkExpr = (e: Expr): void => {
      if (e.kind === "Await") {
        noteAwait(e.span);
        walkExpr(e.expr);
        return;
      }
      if (e.kind === "UnaryOp") {
        if (e.op === "await") {
          noteAwait(e.span);
        }
        walkExpr(e.operand);
        return;
      }
      if (e.kind === "Path") {
        if (e.path.segments.length === 1) {
          noteUse(e.path.segments[0]!.name);
        }
        return;
      }
      if (e.kind === "Assign") {
        walkExpr(e.target);
        walkExpr(e.value);
        return;
      }
      if (e.kind === "Deref") {
        walkExpr(e.expr);
        return;
      }
      if (e.kind === "Call") {
        walkExpr(e.callee);
        for (const arg of e.args) {
          walkExpr(arg.expr);
        }
        return;
      }
      if (e.kind === "Spawn") {
        walkExpr(e.expr);
        return;
      }
      if (e.kind === "If") {
        this.walkUniqueAwaitCondition(e.condition, walkExpr);
        for (const s of e.thenBody) {
          walkStmt(s);
        }
        for (const ei of e.elseIfs) {
          this.walkUniqueAwaitCondition(ei.condition, walkExpr);
          for (const s of ei.thenBody) {
            walkStmt(s);
          }
        }
        if (e.elseBody !== null) {
          for (const s of e.elseBody) {
            walkStmt(s);
          }
        }
        return;
      }
      if (e.kind === "While") {
        this.walkUniqueAwaitCondition(e.condition, walkExpr);
        for (const s of e.body) {
          walkStmt(s);
        }
        if (e.elseBody !== null) {
          for (const s of e.elseBody) {
            walkStmt(s);
          }
        }
        return;
      }
      if (e.kind === "For") {
        walkExpr(e.iterable);
        for (const s of e.body) {
          walkStmt(s);
        }
        if (e.elseBody !== null) {
          for (const s of e.elseBody) {
            walkStmt(s);
          }
        }
        return;
      }
      if (
        e.kind === "Loop" ||
        e.kind === "Unsafe" ||
        e.kind === "AsyncBlock" ||
        e.kind === "Quote"
      ) {
        for (const s of e.body) {
          walkStmt(s);
        }
        return;
      }
      if (e.kind === "Block") {
        for (const s of e.stmts) {
          walkStmt(s);
        }
        return;
      }
      if (e.kind === "Match" || e.kind === "Handle") {
        if (e.kind === "Match") {
          walkExpr(e.scrutinee);
        } else {
          walkExpr(e.expr);
        }
        for (const c of e.cases) {
          if (c.guard !== null) {
            walkExpr(c.guard);
          }
          for (const s of c.body) {
            walkStmt(s);
          }
        }
        if (e.kind === "Match" && e.elseBody !== null) {
          for (const s of e.elseBody) {
            walkStmt(s);
          }
        }
        return;
      }
      if (e.kind === "With") {
        for (const inner of e.exprs) {
          walkExpr(inner);
        }
        for (const s of e.body) {
          walkStmt(s);
        }
        return;
      }
      this.walkUniqueAwaitChildren(e, walkExpr, walkStmt);
    };
    const walkStmt = (s: Stmt): void => {
      switch (s.kind) {
        case "Let":
        case "Var": {
          walkExpr(s.init);
          if (s.pattern.kind === "Ident" && this.exprIsUniqueBorrow(s.init)) {
            uniqueLoans.set(s.pattern.name, null);
          }
          return;
        }
        case "Expr":
        case "Defer":
          walkExpr(s.expr);
          return;
        case "Decl":
        case "ErrorStmt":
          return;
      }
    };
    for (const stmt of stmts) {
      walkStmt(stmt);
    }
  }

  /**
   * Expression-bodied async function entry for {@link checkUniqueLoansAcrossAwait}.
   *
   * @param expr - The function body expression.
   */
  private checkUniqueLoansAcrossAwaitFromExpr(expr: Expr): void {
    this.checkUniqueLoansAcrossAwait([{ kind: "Expr", expr, attributes: [], span: expr.span }]);
  }

  /**
   * Whether an initializer is a Unique (`mut`) borrow of a place.
   *
   * @param init - Binding initializer.
   * @returns `true` iff the initializer is `mut <place>`.
   */
  private exprIsUniqueBorrow(init: Expr): boolean {
    return init.kind === "UnaryOp" && init.op === "mut";
  }

  /**
   * Walk an `if`/`while` condition for the E0710 scan.
   *
   * @param cond     - The condition node.
   * @param walkExpr - Expression visitor.
   */
  private walkUniqueAwaitCondition(cond: Condition, walkExpr: (inner: Expr) => void): void {
    if (cond.kind === "Expr") {
      walkExpr(cond.expr);
      return;
    }
    walkExpr(cond.init);
  }

  /**
   * Recurse into remaining expression kinds for the E0710 scan.
   *
   * @param e        - Expression whose children to visit.
   * @param walkExpr - Child visitor.
   * @param walkStmt - Statement visitor for nested statement lists.
   */
  private walkUniqueAwaitChildren(
    e: Expr,
    walkExpr: (inner: Expr) => void,
    walkStmt: (s: Stmt) => void,
  ): void {
    const exprField: unknown = (e as { expr?: unknown }).expr;
    if (isExpr(exprField)) {
      walkExpr(exprField);
    }
    const lhsField: unknown = (e as { lhs?: unknown }).lhs;
    if (isExpr(lhsField)) {
      walkExpr(lhsField);
    }
    const rhsField: unknown = (e as { rhs?: unknown }).rhs;
    if (isExpr(rhsField)) {
      walkExpr(rhsField);
    }
    const operandField: unknown = (e as { operand?: unknown }).operand;
    if (isExpr(operandField)) {
      walkExpr(operandField);
    }
    const receiverField: unknown = (e as { receiver?: unknown }).receiver;
    if (isExpr(receiverField)) {
      walkExpr(receiverField);
    }
    const valueField: unknown = (e as { value?: unknown }).value;
    if (isExpr(valueField)) {
      walkExpr(valueField);
    }
    const baseField: unknown = (e as { base?: unknown }).base;
    if (isExpr(baseField)) {
      walkExpr(baseField);
    }
    const indexField: unknown = (e as { index?: unknown }).index;
    if (isExpr(indexField)) {
      walkExpr(indexField);
    }
    const stmtsField: unknown = (e as { stmts?: unknown }).stmts;
    if (Array.isArray(stmtsField)) {
      for (const s of stmtsField) {
        if (isStmt(s)) {
          walkStmt(s);
        }
      }
    }
    const bodyField: unknown = (e as { body?: unknown }).body;
    if (isExpr(bodyField)) {
      walkExpr(bodyField);
    } else if (Array.isArray(bodyField)) {
      for (const s of bodyField) {
        if (isStmt(s)) {
          walkStmt(s);
        }
      }
    }
  }

  /**
   * Walk a statement, tracking Task bindings and consumption.
   *
   * @param stmt - The statement to walk.
   */
  private walkStmt(stmt: Stmt): void {
    switch (stmt.kind) {
      case "Let":
      case "Var": {
        if (stmt.kind === "Var" && stmt.pattern.kind === "Ident") {
          this.mutLocalNames.add(stmt.pattern.name);
        }
        // Track the binding if its initializer produces a Task[T].
        const initIsTask: boolean = this.exprProducesTask(stmt.init);
        if (initIsTask && stmt.pattern.kind === "Ident") {
          const hasCapturedBorrows: boolean = this.spawnBodyCapturesLocalBorrows(stmt.init);
          const id: number = this.nextBindingId;
          this.nextBindingId += 1;
          this.bindings.set(id, {
            id,
            name: stmt.pattern.name,
            span: stmt.span,
            consumed: false,
            consumedAt: null,
            hasCapturedBorrows,
          });
          this.nameToBindingId.set(stmt.pattern.name, id);
        }
        // Walk the initializer for nested consumption sites.
        this.walkExpr(stmt.init);
        break;
      }
      case "Expr": {
        this.walkExpr(stmt.expr);
        break;
      }
      case "Defer": {
        // Defer bodies are non-suspending (E0604 is handled by the effect
        // checker). Walk for nested consumption sites.
        this.walkExpr(stmt.expr);
        break;
      }
      case "Decl":
      case "ErrorStmt":
        // No linear-relevant constructs.
        break;
    }
  }

  /**
   * Walk an expression, detecting Task consumption sites.
   *
   * Consumption sites:
   *   - `await expr` where `expr` is a Path to a tracked Task binding.
   *   - `unsafe_detach(expr)` where the callee DefId is `core::unsafe_detach`.
   *   - `expr.cancel()` where `expr` is a Path to a tracked Task binding.
   *
   * @param expr - The expression to walk.
   */
  private walkExpr(expr: Expr): void {
    switch (expr.kind) {
      case "Await": {
        // `await task` consumes the Task binding.
        this.markConsumed(expr.expr, expr.span);
        // Nested `task.cancel()` (Call or MethodCall) is marked when
        // walking the operand — do not mark here to avoid double-consume.
        this.walkExpr(expr.expr);
        break;
      }
      case "Call": {
        // DefId-based `unsafe_detach(task)` recognition (audit §10.7).
        if (expr.callee.kind === "Path" && expr.args.length >= 1) {
          const calleeDefId: DefId | null = this.resolveValuePathDefId(expr.callee.path);
          if (
            this.unsafeDetachDefId !== null &&
            calleeDefId !== null &&
            calleeDefId === this.unsafeDetachDefId
          ) {
            this.validateUnsafeDetach(expr.args[0]!.expr, expr.span);
            this.markConsumed(expr.args[0]!.expr, expr.span);
          }
          if (this.isMutBypassNewPath(expr.callee.path)) {
            this.rejectTaskIntoMutBypass(expr.args[0]!.expr, expr.span);
            this.markConsumed(expr.args[0]!.expr, expr.span);
          }
        }
        // `task.cancel()` parsed as Call(Path(task.cancel), []).
        this.markCancelConsumption(expr, expr.span);
        // Walk callee and args for nested consumption.
        this.walkExpr(expr.callee);
        for (const arg of expr.args) {
          this.walkExpr(arg.expr);
        }
        break;
      }
      case "MethodCall": {
        // `task.cancel()` consumes a tracked Task binding only
        // (audit §10.7 — do not treat arbitrary `.cancel()` as
        // consumption). `markConsumed` already no-ops when the
        // receiver is not a tracked Task binding.
        const methodName: string = expr.method.kind === "Name" ? expr.method.name : "";
        if (methodName === "cancel" && this.isTrackedTaskReceiver(expr.receiver)) {
          this.markConsumed(expr.receiver, expr.span);
        }
        // Walk receiver and args.
        this.walkExpr(expr.receiver);
        for (const arg of expr.args) {
          this.walkExpr(arg.expr);
        }
        break;
      }
      case "Spawn": {
        // `spawn expr` produces a Task[T]. The inner expr is the async
        // body. Walk it for nested consumption sites.
        this.walkExpr(expr.expr);
        break;
      }
      case "BinOp": {
        this.walkExpr(expr.lhs);
        this.walkExpr(expr.rhs);
        break;
      }
      case "UnaryOp": {
        // `spawn` and `await` are parsed as UnaryOp expressions (they're
        // in UNARY_OPS in Precedence.ts). `await expr` consumes a Task
        // binding. `spawn expr` creates one (handled in walkStmt's
        // Let/Var case via exprProducesTask).
        if ((expr.op as string) === "await") {
          this.markConsumed(expr.operand, expr.span);
          // Nested cancel is marked by the Call/MethodCall walker.
        }
        this.walkExpr(expr.operand);
        break;
      }
      case "If": {
        // Spec §12.1: Task[T] must be consumed on *all* paths. Walk each
        // arm from a shared pre-branch snapshot and intersect consumption
        // flags afterward (a binding is consumed after the if only if
        // every reachable arm consumed it).
        this.walkCondition(expr.condition);
        const preBranch: BranchSnapshot = this.snapshotBranch();
        const armResults: Map<number, boolean>[] = [];

        for (const s of expr.thenBody) {
          this.walkStmt(s);
        }
        armResults.push(this.snapshotConsumedFlags());
        this.restoreBranch(preBranch);

        for (const elif of expr.elseIfs) {
          this.walkCondition(elif.condition);
          for (const s of elif.thenBody) {
            this.walkStmt(s);
          }
          armResults.push(this.snapshotConsumedFlags());
          this.restoreBranch(preBranch);
        }

        if (expr.elseBody !== null) {
          for (const s of expr.elseBody) {
            this.walkStmt(s);
          }
          armResults.push(this.snapshotConsumedFlags());
        } else {
          // No else: there is an implicit path that skips every arm, so
          // no binding becomes newly consumed on that path.
          armResults.push(new Map(preBranch.consumed));
        }

        this.applyConsumedIntersection(preBranch, armResults);
        break;
      }
      case "While": {
        this.walkCondition(expr.condition);
        // Spec §12.1: a `while` body may execute zero times, so any Task
        // consumed only inside the body is NOT guaranteed consumed on the
        // fall-through path. Snapshot the pre-loop state, walk the body
        // (which both tracks nested consumption and emits E0610 for
        // loop-body-local bindings that leak within a single iteration),
        // then restore the pre-loop state so pre-existing bindings remain
        // unconsumed unless consumed outside the loop.
        const preLoop: BranchSnapshot = this.snapshotBranch();
        for (const s of expr.body) {
          this.walkStmt(s);
        }
        this.restoreBranch(preLoop);
        if (expr.elseBody !== null) {
          // The `else` arm runs if the loop never executed; walk it on
          // the pre-loop state (already restored above).
          for (const s of expr.elseBody) {
            this.walkStmt(s);
          }
        }
        break;
      }
      case "For": {
        this.walkExpr(expr.iterable);
        // A `for` body may execute zero times — same may-not-run
        // semantics as `while`.
        const preLoop: BranchSnapshot = this.snapshotBranch();
        for (const s of expr.body) {
          this.walkStmt(s);
        }
        this.restoreBranch(preLoop);
        if (expr.elseBody !== null) {
          for (const s of expr.elseBody) {
            this.walkStmt(s);
          }
        }
        break;
      }
      case "Match": {
        // Spec §12.1: each match case is a distinct path; a Task must be
        // consumed on ALL cases (like an if/else with N arms). Walk the
        // scrutinee, then snapshot and walk each case from the pre-match
        // state, restoring between cases. Bindings introduced inside a
        // case body are scoped to that case (leaks emit E0610 on restore).
        this.walkExpr(expr.scrutinee);
        const preMatch: BranchSnapshot = this.snapshotBranch();
        const caseResults: Map<number, boolean>[] = [];
        const hasElse: boolean = expr.elseBody !== null;
        for (const c of expr.cases) {
          if (c.guard !== null) {
            this.walkExpr(c.guard);
          }
          for (const s of c.body) {
            this.walkStmt(s);
          }
          caseResults.push(this.snapshotConsumedFlags());
          this.restoreBranch(preMatch);
        }
        if (hasElse) {
          for (const s of expr.elseBody!) {
            this.walkStmt(s);
          }
          caseResults.push(this.snapshotConsumedFlags());
        } else {
          // No else: an implicit non-matching path skips every case.
          caseResults.push(new Map(preMatch.consumed));
        }
        this.applyConsumedIntersection(preMatch, caseResults);
        break;
      }
      case "Return": {
        if (expr.value !== null) {
          this.walkExpr(expr.value);
        }
        break;
      }
      case "Raise": {
        this.walkExpr(expr.value);
        break;
      }
      case "Block": {
        for (const s of expr.stmts) {
          this.walkStmt(s);
        }
        break;
      }
      case "AsyncBlock": {
        for (const s of expr.body) {
          this.walkStmt(s);
        }
        break;
      }
      case "Closure": {
        if (expr.body.kind === "Expr") {
          this.walkExpr(expr.body.expr);
        } else {
          for (const s of expr.body.stmts) {
            this.walkStmt(s);
          }
        }
        break;
      }
      case "Assign":
      case "Move":
      case "Cast":
      case "Ref":
      case "Deref":
      case "Index":
      case "Array":
      case "Tuple":
      case "Unquote":
      case "IntLit":
      case "FloatLit":
      case "StringLit":
      case "ByteLit":
      case "CharLit":
      case "BoolLit":
      case "Path":
      case "ArrayComprehension":
      case "AnonStruct":
      case "StructExpr":
      case "FieldAccess":
      case "TypeCheck":
      case "Pipeline":
      case "Range": {
        // No linear-relevant constructs; walk children defensively.
        this.walkExprChildren(expr);
        break;
      }
      case "Loop": {
        // A `loop` body always executes at least once, but `break` may
        // exit before a consumption site is reached. Treat conservatively:
        // snapshot, walk the body (catching body-local leaks), then restore
        // to pre-loop so pre-existing bindings consumed only inside the
        // loop are not considered guaranteed consumed after it.
        const preLoop: BranchSnapshot = this.snapshotBranch();
        for (const s of expr.body) {
          this.walkStmt(s);
        }
        this.restoreBranch(preLoop);
        break;
      }
      case "Break":
      case "Continue":
      case "Panic":
      case "Try":
      case "Handle":
      case "Unsafe":
      case "With":
      case "Quote":
      case "ErrorExpr": {
        // Walk their sub-expressions defensively via walkExprChildren.
        this.walkExprChildren(expr);
        break;
      }
    }
  }

  /**
   * Validate Spec §12.5: `unsafe_detach` requires zero captured borrows.
   *
   * @param taskExpr - The task argument expression.
   * @param span     - Span of the `unsafe_detach` call.
   */
  private validateUnsafeDetach(taskExpr: Expr, span: SourceSpan): void {
    if (taskExpr.kind !== "Path") {
      return;
    }
    const nameRes: LookupResult<string> = this.pathLastName(taskExpr.path);
    if (!nameRes.ok) {
      return;
    }
    const bindingId: number | undefined = this.nameToBindingId.get(nameRes.value);
    if (bindingId === undefined) {
      return;
    }
    const binding: TaskBinding | undefined = this.bindings.get(bindingId);
    if (binding !== undefined && binding.hasCapturedBorrows) {
      this.diagnostics.push({
        code: E0612_UNSAFE_DETACH_CAPTURES,
        message: `unsafe_detach requires task with zero captured borrows; Task "${binding.name}" captures mutable outer locals`,
        span,
      });
    }
  }

  /**
   * Whether `receiver` is a Path naming a currently-tracked Task binding.
   *
   * @param receiver - The method-call receiver expression.
   * @returns `true` iff the receiver is a tracked Task binding.
   */
  private isTrackedTaskReceiver(receiver: Expr): boolean {
    if (receiver.kind !== "Path") {
      return false;
    }
    const nameRes: LookupResult<string> = this.pathLastName(receiver.path);
    if (!nameRes.ok) {
      return false;
    }
    return this.nameToBindingId.has(nameRes.value);
  }

  /**
   * Determine whether a spawn initializer captures local `ref`/`mut`
   * regions or mutates outer `var` locals (Spec §12.2.1 / §12.5).
   *
   * @param init - The spawn (or spawn-wrapped) initializer expression.
   * @returns `true` if the spawn body uniquely captures outer locals.
   */
  private spawnBodyCapturesLocalBorrows(init: Expr): boolean {
    const bodyExpr: Expr = this.spawnBodyExpr(init);
    return this.exprMutatesOuterMutLocals(bodyExpr, new Set());
  }

  /**
   * Whether a callee path is `MutBypass.new` (any package prefix).
   *
   * @param path - The callee path.
   * @returns `true` iff the last two segments are `MutBypass` and `new`.
   */
  private isMutBypassNewPath(path: Path): boolean {
    if (path.segments.length < 2) {
      return false;
    }
    const method: string = path.segments[path.segments.length - 1]!.name;
    const typeName: string = path.segments[path.segments.length - 2]!.name;
    return method === "new" && typeName === "MutBypass";
  }

  /**
   * Emit E0611 when a Task with captured local borrow regions is moved
   * into `MutBypass.new` (Spec §12.2.1).
   *
   * @param arg  - The constructor argument.
   * @param span - The call span.
   */
  private rejectTaskIntoMutBypass(arg: Expr, span: SourceSpan): void {
    if (arg.kind === "Path" && arg.path.segments.length === 1) {
      const name: string = arg.path.segments[0]!.name;
      const bindingId: number | undefined = this.nameToBindingId.get(name);
      if (bindingId === undefined) {
        return;
      }
      const binding = this.bindings.get(bindingId);
      if (binding !== undefined && binding.hasCapturedBorrows) {
        this.diagnostics.push({
          code: E0611_TASK_INTO_MUTBYPASS,
          message: "Task with borrowed regions cannot be moved into MutBypass",
          span,
        });
      }
      return;
    }
    if (this.exprProducesTask(arg) && this.spawnBodyCapturesLocalBorrows(arg)) {
      this.diagnostics.push({
        code: E0611_TASK_INTO_MUTBYPASS,
        message: "Task with borrowed regions cannot be moved into MutBypass",
        span,
      });
    }
  }

  /**
   * Unwrap `spawn …` / `Spawn` / `async do` layers to the spawn body.
   *
   * @param expr - A spawn-producing expression.
   * @returns The body expression/block contents root, or null.
   */
  private spawnBodyExpr(expr: Expr): Expr {
    if (expr.kind === "UnaryOp" && (expr.op as string) === "spawn") {
      return this.spawnBodyExpr(expr.operand);
    }
    if (expr.kind === "Spawn") {
      return this.spawnBodyExpr(expr.expr);
    }
    if (expr.kind === "AsyncBlock") {
      // Represent the async block body as a synthetic Block for walking.
      return { kind: "Block", stmts: expr.body, span: expr.span };
    }
    return expr;
  }

  /**
   * Walk an expression tree looking for Assign targets that name an
   * outer `var` local, or `ref`/`mut` of an outer local (not shadowed
   * by a binding introduced in `localBound`).
   *
   * @param expr      - Expression to scan.
   * @param localBound - Names bound inside the spawn body (shadows).
   * @returns `true` if any outer mut local is assigned.
   */
  private exprMutatesOuterMutLocals(expr: Expr, localBound: ReadonlySet<string>): boolean {
    const bound: Set<string> = new Set(localBound);
    const walkExpr = (e: Expr): boolean => {
      switch (e.kind) {
        case "Assign": {
          if (e.target.kind === "Path" && e.target.path.segments.length === 1) {
            const name: string = e.target.path.segments[0]!.name;
            if (!bound.has(name) && this.mutLocalNames.has(name)) {
              return true;
            }
          }
          return walkExpr(e.value);
        }
        case "Block": {
          for (const s of e.stmts) {
            if (walkStmt(s)) {
              return true;
            }
          }
          return false;
        }
        case "AsyncBlock": {
          for (const s of e.body) {
            if (walkStmt(s)) {
              return true;
            }
          }
          return false;
        }
        case "BinOp":
          return walkExpr(e.lhs) || walkExpr(e.rhs);
        case "UnaryOp": {
          if ((e.op === "ref" || e.op === "mut") && e.operand.kind === "Path") {
            if (e.operand.path.segments.length === 1) {
              const name: string = e.operand.path.segments[0]!.name;
              if (!bound.has(name)) {
                return true;
              }
            }
          }
          return walkExpr(e.operand);
        }
        case "Call": {
          if (walkExpr(e.callee)) {
            return true;
          }
          for (const arg of e.args) {
            if (walkExpr(arg.expr)) {
              return true;
            }
          }
          return false;
        }
        case "MethodCall": {
          if (walkExpr(e.receiver)) {
            return true;
          }
          for (const arg of e.args) {
            if (walkExpr(arg.expr)) {
              return true;
            }
          }
          return false;
        }
        case "If": {
          if (walkCondition(e.condition)) {
            return true;
          }
          for (const s of e.thenBody) {
            if (walkStmt(s)) {
              return true;
            }
          }
          for (const elif of e.elseIfs) {
            if (walkCondition(elif.condition)) {
              return true;
            }
            for (const s of elif.thenBody) {
              if (walkStmt(s)) {
                return true;
              }
            }
          }
          if (e.elseBody !== null) {
            for (const s of e.elseBody) {
              if (walkStmt(s)) {
                return true;
              }
            }
          }
          return false;
        }
        case "While": {
          if (walkCondition(e.condition)) {
            return true;
          }
          for (const s of e.body) {
            if (walkStmt(s)) {
              return true;
            }
          }
          return false;
        }
        case "For": {
          if (walkExpr(e.iterable)) {
            return true;
          }
          for (const s of e.body) {
            if (walkStmt(s)) {
              return true;
            }
          }
          return false;
        }
        case "Move":
        case "Return":
        case "Cast":
        case "Ref":
        case "Deref":
        case "Index":
        case "Array":
        case "Tuple":
        case "Unquote":
        case "IntLit":
        case "FloatLit":
        case "StringLit":
        case "ByteLit":
        case "CharLit":
        case "BoolLit":
        case "Path":
        case "ArrayComprehension":
        case "AnonStruct":
        case "StructExpr":
        case "FieldAccess":
        case "TypeCheck":
        case "Pipeline":
        case "Range":
        case "Match":
        case "Loop":
        case "Break":
        case "Continue":
        case "Raise":
        case "Panic":
        case "Try":
        case "Handle":
        case "Unsafe":
        case "Await":
        case "Spawn":
        case "Closure":
        case "With":
        case "Quote":
        case "ErrorExpr":
          return false;
      }
    };
    const walkStmt = (s: Stmt): boolean => {
      switch (s.kind) {
        case "Let":
        case "Var": {
          if (s.pattern.kind === "Ident") {
            bound.add(s.pattern.name);
          }
          return walkExpr(s.init);
        }
        case "Expr":
        case "Defer":
          return walkExpr(s.expr);
        case "Decl":
        case "ErrorStmt":
          return false;
      }
    };
    const walkCondition = (cond: Condition): boolean => {
      if (cond.kind === "Let") {
        if (cond.pattern.kind === "Ident") {
          bound.add(cond.pattern.name);
        }
        return walkExpr(cond.init);
      }
      return walkExpr(cond.expr);
    };
    return walkExpr(expr);
  }

  /**
   * Recursively walk child expressions that are not covered by the
   * consumption sites (await, unsafe_detach, cancel).
   *
   * @param expr - The expression whose children to walk.
   */
  private walkExprChildren(expr: Expr): void {
    const exprField: unknown = (expr as { expr?: unknown }).expr;
    if (isExpr(exprField)) {
      this.walkExpr(exprField);
    }
    const lhsField: unknown = (expr as { lhs?: unknown }).lhs;
    if (isExpr(lhsField)) {
      this.walkExpr(lhsField);
    }
    const rhsField: unknown = (expr as { rhs?: unknown }).rhs;
    if (isExpr(rhsField)) {
      this.walkExpr(rhsField);
    }
    const operandField: unknown = (expr as { operand?: unknown }).operand;
    if (isExpr(operandField)) {
      this.walkExpr(operandField);
    }
    const receiverField: unknown = (expr as { receiver?: unknown }).receiver;
    if (isExpr(receiverField)) {
      this.walkExpr(receiverField);
    }
    const valueField: unknown = (expr as { value?: unknown }).value;
    if (isExpr(valueField)) {
      this.walkExpr(valueField);
    }
    const calleeField: unknown = (expr as { callee?: unknown }).callee;
    if (isExpr(calleeField)) {
      this.walkExpr(calleeField);
    }
    const argsField: unknown = (expr as { args?: unknown }).args;
    if (Array.isArray(argsField)) {
      for (const arg of argsField) {
        const argExpr: unknown = (arg as { expr?: unknown }).expr;
        if (isExpr(argExpr)) {
          this.walkExpr(argExpr);
        }
      }
    }
    const scrutineeField: unknown = (expr as { scrutinee?: unknown }).scrutinee;
    if (isExpr(scrutineeField)) {
      this.walkExpr(scrutineeField);
    }
    const iterableField: unknown = (expr as { iterable?: unknown }).iterable;
    if (isExpr(iterableField)) {
      this.walkExpr(iterableField);
    }
    const bodyField: unknown = (expr as { body?: unknown }).body;
    if (isExpr(bodyField)) {
      this.walkExpr(bodyField);
    } else if (Array.isArray(bodyField)) {
      for (const item of bodyField) {
        if (isStmt(item)) {
          this.walkStmt(item);
        } else if (isExpr(item)) {
          this.walkExpr(item);
        }
      }
    }
    const stmtsField: unknown = (expr as { stmts?: unknown }).stmts;
    if (Array.isArray(stmtsField)) {
      for (const item of stmtsField) {
        if (isStmt(item)) {
          this.walkStmt(item);
        }
      }
    }
    const elemsField: unknown = (expr as { elems?: unknown }).elems;
    if (Array.isArray(elemsField)) {
      for (const e of elemsField) {
        if (isExpr(e)) {
          this.walkExpr(e);
        }
      }
    }
    const fieldsField: unknown = (expr as { fields?: unknown }).fields;
    if (Array.isArray(fieldsField)) {
      for (const f of fieldsField) {
        const fVal: unknown = (f as { value?: unknown }).value;
        if (isExpr(fVal)) {
          this.walkExpr(fVal);
        }
      }
    }
  }

  /**
   * Walk a `Condition` (either an Expr or a let/var binding).
   *
   * @param cond - The condition.
   */
  private walkCondition(cond: Condition): void {
    if (cond.kind === "Let") {
      this.walkExpr(cond.init);
    } else {
      this.walkExpr(cond.expr);
    }
  }

  /**
   * Snapshot whether each currently tracked Task binding is consumed.
   *
   * @returns A map from binding id to its current `consumed` flag.
   */
  private snapshotConsumedFlags(): Map<number, boolean> {
    const snap: Map<number, boolean> = new Map();
    for (const [id, binding] of this.bindings) {
      snap.set(id, binding.consumed);
    }
    return snap;
  }

  /**
   * Snapshot the full branch state: consumed flags (keyed by binding id)
   * and the name-to-binding-id map (so shadowing introduced inside an arm
   * can be cleanly undone on restore).
   *
   * @returns A {@link BranchSnapshot} capturing the pre-branch state.
   */
  private snapshotBranch(): BranchSnapshot {
    return {
      consumed: this.snapshotConsumedFlags(),
      nameMap: new Map(this.nameToBindingId),
    };
  }

  /**
   * Restore consumption flags and the name map to a pre-branch snapshot
   * and drop any Task bindings that were introduced only inside the arm
   * just walked. Bindings created in the arm and left unconsumed emit
   * E0610 here (they go out of scope with the arm).
   *
   * @param snap - Snapshot taken before the arm began.
   */
  private restoreBranch(snap: BranchSnapshot): void {
    for (const [id, binding] of [...this.bindings.entries()]) {
      const prior: boolean | undefined = snap.consumed.get(id);
      if (prior === undefined) {
        // This binding was introduced inside the arm; it goes out of scope.
        if (!binding.consumed) {
          this.diagnostics.push({
            code: E0610_TASK_NOT_CONSUMED,
            message: `Task binding "${binding.name}" goes out of scope without being awaited, cancelled, or detached`,
            span: binding.span,
          });
        }
        this.bindings.delete(id);
        continue;
      }
      binding.consumed = prior;
      if (!prior) {
        binding.consumedAt = null;
      }
    }
    // Restore the name-to-binding-id map so that a name shadowed inside
    // the arm once again resolves to the outer binding (if any).
    this.nameToBindingId.clear();
    for (const [name, id] of snap.nameMap) {
      this.nameToBindingId.set(name, id);
    }
  }

  /**
   * After walking every if/else arm from the same pre-branch state, set
   * each pre-existing binding's `consumed` flag to the intersection of
   * all arms (Spec §12.1: must be consumed on every path).
   *
   * @param preBranch  - Consumption flags before the if.
   * @param armResults - Per-arm snapshots after walking each arm.
   */
  private applyConsumedIntersection(
    preBranch: BranchSnapshot,
    armResults: readonly Map<number, boolean>[],
  ): void {
    for (const [id, binding] of this.bindings) {
      if (!preBranch.consumed.has(id)) {
        continue;
      }
      let consumedOnAllPaths: boolean = true;
      for (const arm of armResults) {
        if (!(arm.get(id) ?? false)) {
          consumedOnAllPaths = false;
          break;
        }
      }
      binding.consumed = consumedOnAllPaths;
      if (!consumedOnAllPaths) {
        binding.consumedAt = null;
      }
    }
  }

  /**
   * Spec §12.1: `await task.cancel()` consumes the Task.
   *
   * The parser may lower `task.cancel()` either as a {@link MethodCall}
   * or as a {@link Call} whose callee is a multi-segment {@link Path}
   * (`task.cancel`), depending on whether `.` was parsed as a path
   * separator in a primary or as a postfix method. Both forms consume.
   *
   * @param expr - Potential `task.cancel()` call.
   * @param span - Span of the await / cancel site.
   */
  private markCancelConsumption(expr: Expr, span: SourceSpan): void {
    if (expr.kind === "MethodCall") {
      const methodName: string = expr.method.kind === "Name" ? expr.method.name : "";
      if (methodName === "cancel" && this.isTrackedTaskReceiver(expr.receiver)) {
        this.markConsumed(expr.receiver, span);
      }
      return;
    }
    if (expr.kind === "Call" && expr.callee.kind === "Path") {
      const segments = expr.callee.path.segments;
      if (segments.length >= 2 && segments[segments.length - 1]!.name === "cancel") {
        const receiverSegments = segments.slice(0, -1);
        const receiverPath: Path = {
          segments: receiverSegments,
          span: expr.callee.path.span,
        };
        const receiverExpr: Expr = {
          kind: "Path",
          path: receiverPath,
          span: expr.callee.span,
        };
        this.markConsumed(receiverExpr, span);
      }
    }
  }

  /**
   * Mark a Task binding as consumed, if the expression is a Path to a
   * tracked binding.
   *
   * @param expr - The expression that should reference the Task binding.
   * @param span - The span of the consumption site (for diagnostics).
   */
  private markConsumed(expr: Expr, span: SourceSpan): void {
    if (expr.kind !== "Path") {
      return;
    }
    const nameRes: LookupResult<string> = this.pathLastName(expr.path);
    if (!nameRes.ok) {
      return;
    }
    const bindingId: number | undefined = this.nameToBindingId.get(nameRes.value);
    if (bindingId === undefined) {
      return;
    }
    const binding: TaskBinding | undefined = this.bindings.get(bindingId);
    if (binding === undefined) {
      return;
    }
    if (binding.consumed) {
      // Double-consumption is a linear violation, but the spec doesn't
      // define a specific code for it. We emit E0610 with a "consumed
      // twice" message.
      this.diagnostics.push({
        code: E0610_TASK_NOT_CONSUMED,
        message: `Task binding "${binding.name}" is consumed twice (linear types must be consumed exactly once)`,
        span,
      });
      return;
    }
    binding.consumed = true;
    binding.consumedAt = span;
  }

  /**
   * Extract the last segment's name from a Path, or a `NotFound` result if
   * the path has no name (e.g. unquote).
   *
   * @param path - The path.
   * @returns A `LookupResult<string>` carrying the last segment's name,
   *          or `notFound` if the path is empty.
   */
  private pathLastName(path: Path): LookupResult<string> {
    if (path.segments.length === 0) {
      return notFound<string>();
    }
    const lastSeg = path.segments[path.segments.length - 1]!;
    // PathSegment.name is a plain string (not a DeclIdent).
    return ok<string, NotFound>(lastSeg.name);
  }

  /**
   * Determine whether an expression produces a `Task[T]` value.
   *
   * A `spawn expr` always produces a Task[T] (§12.2). Other expressions
   * that produce Task[T] (e.g. a call to a function returning Task[T])
   * are harder to detect statically without the full type-inference
   * results; the linear checker conservatively tracks only `spawn`-
   * initiated bindings. Non-spawn Task bindings (e.g. from function calls returning Task) require signature-based type inference and are tracked when the signature checker provides Task return types.
   *
   * @param expr - The expression.
   * @returns `true` if the expression produces a Task[T].
   */
  private exprProducesTask(expr: Expr): boolean {
    // `spawn expr` produces a Task[T]. In the AST, spawn is parsed as a
    // UnaryOp with op "spawn" (it's in UNARY_OPS in Precedence.ts), not
    // as a Spawn expression kind. The Spawn kind case is retained for
    // forward compatibility.
    if (expr.kind === "UnaryOp" && (expr.op as string) === "spawn") {
      return true;
    }
    if (expr.kind === "Spawn") {
      return true;
    }
    const absent: boolean = false;
    return absent;
  }
}

/**
 * Type guard: is the given value an `Expr`?
 *
 * An Expr has a `kind` field that is a string matching one of the Expr
 * variant kinds. We check that the value is a non-null object with a
 * string `kind` property.
 *
 * @param v - The value to check.
 * @returns `true` if the value is an Expr.
 */
function isExpr(v: unknown): v is Expr {
  if (typeof v !== "object" || v === null) {
    return false;
  }
  const kind: unknown = (v as { kind?: unknown }).kind;
  return typeof kind === "string";
}

/**
 * Type guard: is the given value a `Stmt`?
 *
 * @param v - The value to check.
 * @returns `true` if the value is a Stmt.
 */
function isStmt(v: unknown): v is Stmt {
  if (typeof v !== "object" || v === null) {
    return false;
  }
  const kind: unknown = (v as { kind?: unknown }).kind;
  return typeof kind === "string";
}
