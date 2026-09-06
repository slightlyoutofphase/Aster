/**
 * @file AsyncBorrowCheck.ts
 * @module asterc.phase8_borrow.async_borrow_check
 *
 * Async-task borrow consistency checking (Master Plan §14.8; Spec §12.6).
 *
 * ## Yield Invalidation Theorem (§12.6)
 *
 * If a task holds a `Unique` loan `L(P, Unique)` over a place `P`, the
 * parent task cannot access `P` until the child task is destructed.
 * Concretely, at every `await` suspension point in an async function's
 * CFG, the borrow checker must verify that:
 *
 *  1. No `Unique` loan active at the suspension point is accessible
 *     from the parent's CFG (i.e. the loaned place does not alias a
 *     parent-local).
 *  2. No `Task[T]` value carrying a borrowed region is moved into a
 *     `MutBypass[_]` (§12.2.1 transitivity).
 *
 * ## Implementation Strategy
 *
 * The {@link AsyncBorrowCheck} walks the MIR CFG of an async function
 * and identifies every `Suspend` instruction (the MIR lowering of an
 * `await` expression). For each suspension point, it queries the
 * {@link LoanTracker} for the set of live `Unique` loans and verifies
 * that none of them are accessible from the parent task.
 *
 * "Accessible after resume" means the Unique loan is still live at the
 * `Suspend` (the holding `mut` is used on the far side of the `await`).
 * That is a Yield Invalidation Theorem violation for this async frame.
 *
 * ## Spawned-Task Borrow Capture (§12.6, §14.8)
 *
 * When `spawn expr` captures borrows from the parent, the spawned
 * `Task[T]` carries `depends` constraints linking it to the parent's
 * borrow regions. The {@link AsyncBorrowCheck} records these
 * constraints via {@link recordSpawnCapture} and verifies at the
 * spawn site that the captured regions are not already invalidated.
 */

import type { SourceSpan } from "../common/Span";
import { SYNTHETIC_SPAN } from "../common/Span";
import type { MirBody, MirInstr, Place, Operand } from "../mir/MirNodes";
import type { LoanTracker, LoanDiagnostic, LoanId } from "./LoanTracker";
import type { RegionGraph } from "./RegionGraph";
import type { TypeInterner, TypeRepr } from "../common/Types";
import type { DefId } from "../common/Symbol";
import { E0611_TASK_INTO_MUTBYPASS, E0701_BORROW_CONFLICT } from "./LoanTracker";

/**
 * The diagnostic code emitted when an async task holds a unique loan
 * across an `await` suspension point and that loan is accessible from
 * the parent task (§12.6 Yield Invalidation Theorem).
 */
export const E0710_ASYNC_YIELD_UNIQUE_LOAN: string = "E0710";

/**
 * Re-export of the Phase-8 E0611 code string from {@link LoanTracker}
 * (canonical definition). Emission sites live in this module.
 */
export { E0611_TASK_INTO_MUTBYPASS };

/**
 * The diagnostic code emitted when a `spawn` captures borrows but
 * the captured region is already invalidated (§12.6).
 */
export const E0711_SPAWN_INVALIDATED_CAPTURE: string = "E0711";

/**
 * Per-async-function context: the set of parent-local places captured
 * by the async block's environment struct.
 *
 * When an async block is lowered to MIR, its captured variables are
 * bundled into an anonymous environment struct. The borrow checker
 * needs to know which places those variables correspond to in the
 * parent's local space, so it can detect Yield Invalidation Theorem
 * violations.
 */
export interface AsyncContext {
  /** The set of parent-local IDs captured by this async function. */
  readonly capturedParentLocals: ReadonlySet<number>;
  /** Whether this function is itself an async function. */
  readonly isAsync: boolean;
  /** The source span of the async block / async fun declaration. */
  readonly span: SourceSpan;
}

/**
 * An empty `AsyncContext` for non-async functions. Used as a default
 * when the borrow checker is processing a non-async function.
 */
export function emptyAsyncContext(): AsyncContext {
  return {
    capturedParentLocals: new Set<number>(),
    isAsync: false,
    span: SYNTHETIC_SPAN,
  };
}

/**
 * Construct an `AsyncContext` for an async function with the given
 * captured parent locals.
 *
 * @param capturedParentLocals - The set of parent-local IDs captured
 *        by this async function.
 * @param span - The source span of the async declaration.
 * @returns The constructed `AsyncContext`.
 */
export function makeAsyncContext(
  capturedParentLocals: ReadonlySet<number>,
  span: SourceSpan,
): AsyncContext {
  return {
    capturedParentLocals,
    isAsync: true,
    span,
  };
}

/**
 * The async-borrow checker. Walks an async function's MIR CFG and
 * verifies that no `Unique` loan active at an `await` suspension
 * point is accessible from the parent task.
 *
 * Constructed once per async function. The {@link check} method
 * performs the analysis and accumulates diagnostics in the
 * {@link LoanTracker}'s diagnostic list.
 */
export class AsyncBorrowCheck {
  /** The MIR body being analyzed. */
  private readonly body: MirBody;
  /** The loan tracker (shared with the borrow checker). */
  private readonly loanTracker: LoanTracker;
  /** The region graph (for per-instruction liveness queries). */
  private readonly regionGraph: RegionGraph;
  /** The type interner (for resolving dest-local types in the MutBypass scan). */
  private readonly interner: TypeInterner;
  /** Resolves a callee DefId to its source name (for spawn-intrinsic recognition). */
  private readonly resolveDefIdName: (defId: DefId) => string | undefined;
  /** The async context. */
  private readonly asyncContext: AsyncContext;
  /** Per-block live-Unique-loan sets at each Suspend instruction. */
  private readonly suspendLiveUnique: Map<number, LoanId[]>[] = [];
  /** The accumulated diagnostics. */
  private readonly diagnostics: LoanDiagnostic[] = [];

  /**
   * Construct an `AsyncBorrowCheck`.
   *
   * @param body            - The MIR body of the async function.
   * @param loanTracker     - The loan tracker.
   * @param regionGraph     - The solved region graph (provides per-instruction liveness).
   * @param interner        - The type interner (for MutBypass dest-type gating).
   * @param resolveDefIdName - Resolves a callee DefId to its source name.
   * @param asyncContext    - The async context (captured parent locals).
   */
  public constructor(
    body: MirBody,
    loanTracker: LoanTracker,
    regionGraph: RegionGraph,
    interner: TypeInterner,
    resolveDefIdName: (defId: DefId) => string | undefined,
    asyncContext: AsyncContext,
  ) {
    this.body = body;
    this.loanTracker = loanTracker;
    this.regionGraph = regionGraph;
    this.interner = interner;
    this.resolveDefIdName = resolveDefIdName;
    this.asyncContext = asyncContext;
  }

  /**
   * All diagnostics emitted by this async-borrow checker.
   */
  public get diagnosticsRef(): readonly LoanDiagnostic[] {
    return this.diagnostics;
  }

  /**
   * Run the async-borrow analysis and the linear anti-leak MutBypass scan.
   *
   * The MutBypass / Task anti-leak check (E0611) runs for every function.
   * Yield-invalidation Suspend checks run only for async functions.
   */
  public check(): void {
    this.scanTaskIntoMutBypassCalls();
    this.scanSpawnCaptures();
    if (!this.asyncContext.isAsync) {
      return;
    }
    for (let blockIdx: number = 0; blockIdx < this.body.blocks.length; blockIdx++) {
      const block = this.body.blocks[blockIdx]!;
      const blockId: number = block.id;
      const suspendMap: Map<number, LoanId[]> = new Map();
      for (let i: number = 0; i < block.instructions.length; i++) {
        const instr: MirInstr = block.instructions[i]!;
        if (instr.kind === "Suspend") {
          // Recompute the live-Unique-loan set at THIS suspension point
          // via the RegionGraph's per-instruction liveness, rather than
          // reading the stale post-walk `loanTracker.liveLoanIds` (which
          // holds whatever was live at the last instruction of the last
          // block and would be identical for every Suspend).
          const liveUnique: LoanId[] = this.collectLiveUniqueLoansAt(blockId, i);
          suspendMap.set(i, liveUnique);
          // Check each live Unique loan against the captured parent locals.
          for (const loanId of liveUnique) {
            this.checkSuspendLoan(loanId, blockId, i, instr);
          }
        }
      }
      this.suspendLiveUnique[blockIdx] = suspendMap;
    }
  }

  /**
   * Scan MIR `Call` sites for moves of Task-typed places that still carry
   * live borrowed regions into MutBypass construction (§12.2.1 / E0611).
   *
   * Gated on the destination local's type being `MutBypass[T]` so that
   * ordinary calls passing borrowed values are not falsely flagged. When
   * the first argument is a `Use` of a place that still has live loans
   * rooted at that place, {@link verifyLinearAntiLeak} emits E0611.
   */
  private scanTaskIntoMutBypassCalls(): void {
    for (const block of this.body.blocks) {
      for (const instr of block.instructions) {
        if (instr.kind !== "Call" || instr.args.length === 0) {
          continue;
        }
        // Gate on the destination local's type being MutBypass[T].
        if (!this.isMutBypassDest(instr.dest)) {
          continue;
        }
        const arg0 = instr.args[0]!;
        if (arg0.kind !== "Use") {
          continue;
        }
        const taskPlace: Place = arg0.place;
        let hasLiveLoanOnTask: boolean = false;
        for (const loanId of this.loanTracker.liveLoanIds) {
          const loan = this.loanTracker.lookup(loanId);
          if (loan !== undefined && loan.place.local === taskPlace.local) {
            hasLiveLoanOnTask = true;
            break;
          }
        }
        if (!hasLiveLoanOnTask) {
          continue;
        }
        this.verifyLinearAntiLeak(taskPlace, instr.dest, instr.span ?? this.asyncContext.span);
      }
    }
  }

  /**
   * Determine whether a destination place's type is `MutBypass[T]`.
   *
   * @param dest - The destination place of a Call instruction.
   * @returns `true` iff the dest local's resolved type is `MutBypass`.
   */
  private isMutBypassDest(dest: Place): boolean {
    if (dest.projections.length > 0) {
      return false;
    }
    const localIdx: number = dest.local;
    if (localIdx < 0 || localIdx >= this.body.locals.length) {
      return false;
    }
    const decl = this.body.locals[localIdx]!;
    const repr: TypeRepr = this.interner.resolve(decl.type);
    return repr.kind === "MutBypass";
  }

  /**
   * Scan `spawn` Call sites and record their captured places for the
   * spawn-capture invalidation check (E0711). A `spawn expr` is lowered
   * to a Call whose callee resolves to the `spawn` intrinsic; the
   * spawned task's argument (if a `Use` place) is the captured value
   * whose liveness region must not already be invalidated.
   */
  private scanSpawnCaptures(): void {
    for (const block of this.body.blocks) {
      for (const instr of block.instructions) {
        if (instr.kind !== "Call" || instr.args.length === 0) {
          continue;
        }
        if (!this.isSpawnCallee(instr.func)) {
          continue;
        }
        const arg0: Operand = instr.args[0]!;
        if (arg0.kind !== "Use") {
          continue;
        }
        this.recordSpawnCapture(arg0.place, instr.span ?? this.asyncContext.span);
      }
    }
  }

  /**
   * Determine whether a Call's `func` operand resolves to the `spawn`
   * intrinsic (by name, since the spawn intrinsic is registered as
   * `"spawn"` in {@link Builtins}).
   *
   * @param func - The Call's function operand.
   * @returns `true` iff the callee is the `spawn` intrinsic.
   */
  private isSpawnCallee(func: Operand): boolean {
    if (func.kind !== "Const" || func.value.kind !== "GlobalRef") {
      return false;
    }
    // The spawn intrinsic's name is "spawn" (see Builtins.INTRINSIC_FUNCTIONS).
    // Resolve the callee DefId to its source name via the constructor-supplied
    // callback; if unresolved, conservatively return false (skip the
    // spawn-capture check rather than risk a false positive).
    const name: string | undefined = this.resolveDefIdName(func.value.defId);
    return name === "spawn";
  }

  /**
   * Collect the set of live `Unique` loans at a specific suspension point,
   * using the RegionGraph's per-instruction liveness recomputation.
   *
   * This replaces the old `collectLiveUniqueLoans()` which read the stale
   * post-walk `loanTracker.liveLoanIds` (identical for every Suspend). The
   * per-instruction liveness is recomputed on demand from the solved
   * `live_out` facts, yielding the precise live-loan set at each yield.
   *
   * @param blockId  - The block containing the Suspend.
   * @param instrIdx - The Suspend's index in the block.
   * @returns The list of live Unique loan IDs at that suspension point.
   */
  private collectLiveUniqueLoansAt(blockId: number, instrIdx: number): LoanId[] {
    const result: LoanId[] = [];
    const liveAtSuspend: ReadonlySet<LoanId> = this.regionGraph.liveLoansBeforeInstr(
      blockId,
      instrIdx,
    );
    for (const loanId of liveAtSuspend) {
      const loan = this.loanTracker.lookup(loanId);
      if (loan === undefined) {
        continue;
      }
      if (loan.mode === "Unique") {
        result.push(loanId);
      }
    }
    return result;
  }

  /**
   * Check a single live `Unique` loan at a suspension point against
   * the captured parent locals. If the loaned place's base local is
   * in the captured set, emit `E0710` (Yield Invalidation Theorem
   * violation).
   *
   * @param loanId   - The live Unique loan's ID.
   * @param blockId  - The block containing the Suspend.
   * @param instrIdx - The Suspend's index in the block.
   * @param suspend  - The Suspend instruction.
   */
  private checkSuspendLoan(
    loanId: LoanId,
    blockId: number,
    instrIdx: number,
    suspend: MirInstr,
  ): void {
    void instrIdx;
    const loan = this.loanTracker.lookup(loanId);
    if (loan === undefined) {
      return;
    }
    const baseLocal: number = loan.place.local;
    // Master Plan §14.8: any Unique loan live at an `await` suspension
    // is held across the yield. The loaned place remains accessible in
    // this function's CFG after resume, which is a Yield Invalidation
    // Theorem violation regardless of whether the place originated as a
    // captured parent local or as a local of this async frame.
    const suspendSpan: SourceSpan =
      suspend.kind === "Suspend" && suspend.span !== undefined
        ? suspend.span
        : this.asyncContext.span;
    const trace: string = [
      `  yield invalidation trace:`,
      `    suspend point: block ${blockId} (resumes at block ${suspend.kind === "Suspend" ? (suspend.resumeBlock as number) : -1})`,
      `    live unique loan: id=L${loanId as number} origin=O${loan.origin as number}`,
      `    loaned place: ${this.formatPlace(loan.place)} (base local _${baseLocal})`,
    ].join("\n");
    this.diagnostics.push({
      code: E0710_ASYNC_YIELD_UNIQUE_LOAN,
      message: `unique loan held across await suspension point (Yield Invalidation Theorem violation)`,
      span: suspendSpan,
      trace,
    });
  }

  /**
   * Record a `spawn`-capture: a spawned `Task[T]` carries a borrow
   * from the parent. Verifies that the captured region is not already
   * invalidated.
   *
   * @param capturedPlace - The parent place captured by the spawn.
   * @param span          - The source span of the spawn expression.
   */
  public recordSpawnCapture(capturedPlace: Place, span: SourceSpan): void {
    // Invalidated loans are removed from the live set; scan every issued
    // loan so an already-invalidated capture still reports E0711.
    for (const loan of this.loanTracker.allLoans) {
      if (loan.place.local !== capturedPlace.local) {
        continue;
      }
      if (loan.invalidated) {
        const loanId: LoanId = loan.id;
        const trace: string = [
          `  spawn capture trace:`,
          `    captured place: ${this.formatPlace(capturedPlace)}`,
          `    invalidated loan: id=L${loanId} origin=O${loan.origin as number}`,
        ].join("\n");
        this.diagnostics.push({
          code: E0711_SPAWN_INVALIDATED_CAPTURE,
          message: `spawn captures an already-invalidated borrow region`,
          span,
          trace,
        });
        return;
      }
    }
  }

  /**
   * Format a {@link Place} for diagnostic messages.
   *
   * @param p - The place.
   * @returns A human-readable representation.
   */
  private formatPlace(p: Place): string {
    let s: string = `_${p.local as number}`;
    for (const proj of p.projections) {
      switch (proj.kind) {
        case "Field":
          s += `.field${proj.index}`;
          break;
        case "Deref":
          s += "*";
          break;
        case "Index":
          s += "[?]";
          break;
        case "Subslice":
          s += "[?..?]";
          break;
        case "Downcast":
          s += `#${proj.variantIndex}`;
          break;
      }
    }
    return s;
  }

  /**
   * Verify the linear anti-leak boundary (§12.2.1): a `Task[T]`
   * carrying a borrowed region cannot be moved into `MutBypass[_]`.
   *
   * This is checked at the type-checker level (Phase 7) as well, but
   * the borrow checker re-verifies it at the MIR level to catch cases
   * where the type system was bypassed (e.g. via `unsafe`).
   *
   * @param taskPlace      - The place holding the `Task[T]` value.
   * @param mutBypassPlace - The place holding the `MutBypass[_]`.
   * @param span           - The source span of the move.
   */
  public verifyLinearAntiLeak(taskPlace: Place, mutBypassPlace: Place, span: SourceSpan): void {
    // Walk the live-loan set; if any live loan's place is rooted at
    // the task's place, emit E0611.
    for (const loanId of this.loanTracker.liveLoanIds) {
      const loan = this.loanTracker.lookup(loanId);
      if (loan === undefined) {
        continue;
      }
      if (loan.place.local !== taskPlace.local) {
        continue;
      }
      const trace: string = [
        `  linear anti-leak boundary trace:`,
        `    task place: ${this.formatPlace(taskPlace)}`,
        `    mut-bypass target: ${this.formatPlace(mutBypassPlace)}`,
        `    live loan: id=L${loanId} origin=O${loan.origin as number}`,
        `    loaned place: ${this.formatPlace(loan.place)}`,
      ].join("\n");
      this.diagnostics.push({
        code: E0611_TASK_INTO_MUTBYPASS,
        message: `Task with borrowed regions cannot be moved into MutBypass`,
        span,
        trace,
      });
      return;
    }
  }
}

/**
 * Re-export `E0701_BORROW_CONFLICT` so callers of this module have a
 * single import point for all borrow-check diagnostic codes.
 */
export { E0701_BORROW_CONFLICT };
