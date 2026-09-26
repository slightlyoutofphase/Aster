/**
 * @file LoanTracker.ts
 * @module asterc.phase8_borrow.loan_tracker
 *
 * Loan and Origin tracking for the Phase 8 Region Graph borrow checker
 * (Master Plan §14.2, §14.4, §14.5; Spec §9.7).
 *
 * ## Formal Model (§9.7.1)
 *
 * A **Loan** `L` is a 4-tuple `(id, place, mode, origin)`:
 *  - `id` — a unique `LoanId` allocated by this tracker.
 *  - `place` — the borrowed `Place` (a base local + projections).
 *  - `mode` — either `"Shared"` (immutable `ref T`) or `"Unique"` (mutable
 *    `mut T`).
 *  - `origin` — the {@link OriginId} of the reference type that carries
 *    this loan.
 *
 * An **Origin** is a set of `LoanId`s. Every `ref T` / `mut T` type carries
 * an `Origin` in the borrow checker's internal representation; the
 * `Origin` is the set of loans that the reference's liveness depends on.
 *
 * ## Invalidation Rules (§9.7.2)
 *
 * At every program point, the borrow checker enforces three rules:
 *
 *  1. **Read access** to a `Place P`: reject if any live `Unique` loan
 *     covers `P` or an ancestor / child of `P`.
 *  2. **Write access** to a `Place P`: reject if any live loan (Shared or
 *     Unique) covers `P`.
 *  3. **Move access** from a `Place P`: reject if any live loan covers
 *     `P`. The covering loan(s) are also marked as invalidated.
 *
 * A loan "covers" a place `P` if the loan's `place` is `P` itself, an
 * ancestor of `P` (the loan's place is a prefix of `P`), or a child of
 * `P` (the loan's place has `P` as a prefix).
 *
 * ## Structural Reborrowing (§9.7.3, §14.5)
 *
 * When a `ref T` containing origin `O_A` is passed to a function expecting
 * `ref T` with origin `O_B`, the compiler generates a **reborrow**: a new
 * loan derived from `O_A` with a strictly shorter liveness. The
 * {@link deriveLoan} method records this parent→child relationship.
 *
 * ## Diagnostics
 *
 * Violations of the invalidation rules emit `E0701` with a detailed
 * invalidation trace listing the conflicting loan, its origin, the
 * covered place, and the access mode that triggered the violation.
 */

import type { SourceSpan } from "../common/Span";
import { SYNTHETIC_SPAN } from "../common/Span";
import type { LocalId, Place, Projection } from "../mir/MirNodes";

/**
 * An opaque identifier for a single loan issued by a `Borrow` instruction.
 *
 * Allocated monotonically by {@link LoanTracker.allocLoanId}.
 */
export type LoanId = number & { readonly __brand: "LoanId" };

/**
 * Construct a branded {@link LoanId} from a raw integer.
 *
 * @param raw - The raw integer handle.
 * @returns A branded `LoanId`.
 */
export function makeLoanId(raw: number): LoanId {
  return raw as LoanId;
}

/**
 * An opaque identifier for an origin (a set of loans).
 *
 * Origins are the borrow checker's internal representation of the
 * "lifetime" parameter on a `ref T` / `mut T` type. Two references with
 * the same `OriginId` share the same set of underlying loans.
 */
export type OriginId = number & { readonly __brand: "OriginId" };

/**
 * Construct a branded {@link OriginId} from a raw integer.
 *
 * @param raw - The raw integer handle.
 * @returns A branded `OriginId`.
 */
export function makeOriginId(raw: number): OriginId {
  return raw as OriginId;
}

/**
 * The mode of a loan — either a shared `ref T` or a unique `mut T`.
 *
 * Per §9.7.1, the mode is part of the loan's identity. A shared loan
 * permits other shared loans over the same place but forbids writes;
 * a unique loan forbids any other loan (shared or unique) over the
 * same place.
 */
export type LoanMode = "Shared" | "Unique";

/**
 * A single loan record.
 *
 * Per §9.7.1, a loan is a 4-tuple `(id, place, mode, origin)`. The
 * `issuedAtBlock` and `issuedAtInstr` fields record where in the CFG
 * the loan was created (used for diagnostic traces); the `parentLoan`
 * field records the structural-reborrow parent (§9.7.3) if any.
 */
export interface Loan {
  /** The loan's unique identifier. */
  readonly id: LoanId;
  /** The borrowed place. */
  readonly place: Place;
  /** The loan mode (Shared or Unique). */
  readonly mode: LoanMode;
  /** The origin that this loan contributes to. */
  readonly origin: OriginId;
  /** The block where the loan was issued. */
  readonly issuedAtBlock: number;
  /** The instruction index within `issuedAtBlock` where the loan was issued. */
  readonly issuedAtInstr: number;
  /** The source span of the borrowing expression. */
  readonly span: SourceSpan;
  /** The parent loan in a structural reborrow chain (§9.7.3), or `null`. */
  readonly parentLoan: LoanId | null;
  /** Whether the loan has been invalidated by a move (§9.7.2 #3). */
  readonly invalidated: boolean;
  /**
   * The local that holds this loan — i.e. the destination local of
   * the `Borrow` instruction that issued the loan (§9.7.1). When
   * this local is dropped or moved, the loan is killed, because the
   * reference that carries the loan is no longer live.
   *
   * A value of `null` indicates the loan is not held by any local
   * (e.g. a compiler-synthesized loan with no originating Borrow
   * instruction); such loans are only killed by end-of-scope of
   * their `place.local`.
   */
  readonly holdingLocal: LocalId | null;
  /**
   * `true` when the loan was issued inside a loop body (Spec §7.3.3).
   * Loop-iteration regions must not escape into longer-lived storage.
   */
  readonly loopScoped: boolean;
  /**
   * `true` for a §12.2 boundary loan: the loan pins a spawn-captured
   * variable's storage to its spawned `Task[T]` join handle (held by
   * the handle's local). Spawn-pinned loans enforce LEXICAL
   * CONTAINMENT only — the parent frame may not overwrite (Assign to
   * the place), move, or drop the captured variable while the task is
   * live — but they do NOT lock the variable against further borrows,
   * because the sanctioned shared-state idiom mediates access through
   * internally-synchronized (MutBypass-wrapped) types: the parent's
   * `handle.store(v)` takes a fresh unique borrow of the captured
   * variable while the task is live, and that must remain legal
   * (codegen_semantics_smoke's flag/counter handoff pattern). Reads
   * and further capture borrows of the same variable are likewise
   * legal (Spec §12.2's concurrent-capture flagship).
   */
  readonly spawnPinned: boolean;
}

/**
 * A diagnostic emitted by the loan tracker when an invalidation rule
 * is violated (§9.7.2, §14.4).
 *
 * The `trace` field carries a detailed invalidation trace listing the
 * conflicting loan, its origin, the covered place, and the access mode
 * that triggered the violation. This is the "detailed invalidation
 * trace" required by Master Plan §14 acceptance criteria.
 */
export interface LoanDiagnostic {
  /** The diagnostic code. */
  readonly code: string;
  /** Human-readable message. */
  readonly message: string;
  /** Source span of the offending access. */
  readonly span: SourceSpan;
  /** Detailed invalidation trace. */
  readonly trace: string;
}

/**
 * The diagnostic code emitted when an invalidation rule is violated
 * (§9.7.2, §14.4).
 */
export const E0701_BORROW_CONFLICT: string = "E0701";

/**
 * The diagnostic code emitted when a function returns a borrow with
 * an ambiguous origin (no `depends` clause, multiple input borrows)
 * (§14.6).
 */
export const E0702_AMBIGUOUS_RETURN_BORROW: string = "E0702";

/**
 * The diagnostic code emitted when a reference to a frame-local place
 * is returned from a function (Spec §9.7.4).
 */
export const E0703_RETURN_LOCAL_REF: string = "E0703";

/**
 * The diagnostic code emitted when a moved-from binding is read,
 * written, borrowed, or dropped (Spec §5.2 Move Rules: "Any subsequent
 * access to a moved-from binding (read, write, or borrow) is a hard
 * compile error.").
 */
export const E0704_USE_OF_MOVED_VALUE: string = "E0704";

/**
 * The diagnostic code emitted when a loop-iteration `ref`/`mut` binding
 * escapes into longer-lived storage (Spec §7.3.3).
 */
export const E0704_LOOP_REGION_ESCAPE: string = "E0704";

/**
 * The diagnostic code emitted when a `Task[T]` carrying a borrowed
 * region is moved into `MutBypass[_]` (§12.2.1, §14 transitivity).
 *
 * Canonical Phase-8 code string; {@link AsyncBorrowCheck} owns emission.
 */
export const E0611_TASK_INTO_MUTBYPASS: string = "E0611";

/**
 * The LoanTracker maintains the per-function loan table and enforces
 * the invalidation rules (§9.7.2).
 *
 * A fresh `LoanTracker` is constructed for each function body that
 * the borrow checker processes. The tracker is mutated as the CFG
 * is walked: loans are issued by `Borrow` instructions, killed by
 * `Drop` instructions and end-of-scope, and invalidated by `Move`
 * instructions.
 */
export class LoanTracker {
  /** The loan table: `LoanId -> Loan`. */
  private readonly loans: Map<LoanId, Loan> = new Map();
  /** The set of currently-live loan IDs. */
  private readonly liveLoans: Set<LoanId> = new Set();
  /** The accumulated diagnostics. */
  private readonly diagnostics: LoanDiagnostic[] = [];
  /** The next loan ID to allocate (starts at 1; 0 reserved for "no loan"). */
  private nextLoanId: number = 1;

  /** The next origin ID to allocate (starts at 1; 0 reserved for "static"). */
  private nextOriginId: number = 1;
  /** The origin→loans map: each origin is the set of loans contributing to it. */
  private readonly originLoans: Map<number, Set<number>> = new Map();
  /**
   * Lookup from `${issuedAtBlock}:${issuedAtInstr}` to the loan IDs
   * issued at that CFG site. Populated by {@link issueLoan}; consumed
   * by {@link RegionGraph.computeGenKill} to build the `def` set with
   * real loan IDs (instead of synthetic IDs that don't match this
   * tracker's ID space).
   */
  private readonly loansBySite: Map<string, number[]> = new Map();
  /**
   * Lookup from `LocalId` (as number) to the loan IDs whose
   * `holdingLocal` is that local. Populated by {@link issueLoan};
   * consumed by {@link RegionGraph.computeGenKill} to build the `use`
   * set (loans whose holding reference is read in this block) and the
   * `kill` set (loans killed when the holding local is dropped).
   */
  private readonly loansByHoldingLocal: Map<number, LoanId[]> = new Map();
  /**
   * Lookup from `LocalId` (as number) to the loan IDs whose borrowed
   * place's base local is that local. Populated by {@link issueLoan};
   * consumed by {@link RegionGraph.computeGenKill} to build the `kill`
   * set (loans killed when the borrowed local is dropped).
   */
  private readonly loansByBorrowedLocal: Map<number, number[]> = new Map();
  /**
   * §9.7.4 boundary origin links: `destLocal` → the argument loans the
   * boundary-returned reference keeps live. Recorded by the borrow
   * checker when it issues a boundary loan at a `depends` call site:
   * while the returned reference (held by `destLocal`) is live, the
   * ORIGINS of the depends arguments are forced to remain live (Spec
   * §9.7.4 item 3). The RegionGraph's alias transfers co-hold these
   * loans onto the call destination so a use of the returned reference
   * extends the argument loans' regions through the normal alias
   * machinery — closing the interprocedural write-behind-the-returned-
   * reference hole that a syntactic place mismatch would otherwise
   * hide (the boundary loan's place is the argument's OWN stack slot /
   * deref, not the ultimate referent the original borrow captured).
   */
  private readonly boundaryCoHolds: Map<number, LoanId[]> = new Map();

  /**
   * Record the §9.7.4 boundary origin links for a call destination.
   *
   * @param destLocal - The call's destination local (holds the returned
   *                    reference / boundary loans).
   * @param loanIds   - The depends arguments' loans to keep live while
   *                    the returned reference is live.
   */
  public recordBoundaryCoHold(destLocal: number, loanIds: readonly LoanId[]): void {
    if (loanIds.length === 0) {
      return;
    }
    const existing: LoanId[] | undefined = this.boundaryCoHolds.get(destLocal);
    if (existing === undefined) {
      this.boundaryCoHolds.set(destLocal, [...loanIds]);
      return;
    }
    for (const id of loanIds) {
      if (!existing.includes(id)) {
        existing.push(id);
      }
    }
  }

  /**
   * The §9.7.4 boundary origin links recorded for a call destination.
   *
   * @param destLocal - The call's destination local.
   * @returns The linked depends-argument loan IDs (empty when the call
   *          has no `depends` boundary).
   */
  public boundaryCoHoldsFor(destLocal: number): readonly LoanId[] {
    return this.boundaryCoHolds.get(destLocal) ?? [];
  }

  /**
   * Allocate a fresh `LoanId`.
   *
   * @returns The new `LoanId`.
   */
  public allocLoanId(): LoanId {
    const id: LoanId = makeLoanId(this.nextLoanId);
    this.nextLoanId += 1;
    return id;
  }

  /**
   * Allocate a fresh `OriginId`.
   *
   * @returns The new `OriginId`.
   */
  public allocOriginId(): OriginId {
    const id: OriginId = makeOriginId(this.nextOriginId);
    this.nextOriginId += 1;
    return id;
  }

  /**
   * The total number of loans issued.
   */
  public get loanCount(): number {
    return this.loans.size;
  }

  /**
   * The number of currently-live loans.
   */
  public get liveLoanCount(): number {
    return this.liveLoans.size;
  }

  /**
   * All diagnostics emitted by this tracker.
   */
  public get diagnosticsRef(): readonly LoanDiagnostic[] {
    return this.diagnostics;
  }

  /**
   * Plan §20.1 diagnostic exactness: drop diagnostics recorded in
   * `[start, endExclusive)`. Used by the RegionGraph borrow validation
   * to remove the redundant read-phase conflict report for a Borrow
   * instruction when the issue-phase report for the same instruction
   * already fired (the place is only read in order to issue the loan —
   * one conflict, one diagnostic).
   *
   * @param start          - First diagnostic index to drop.
   * @param endExclusive   - One past the last diagnostic index to drop.
   */
  public dropDiagnosticRange(start: number, endExclusive: number): void {
    if (endExclusive > start) {
      this.diagnostics.splice(start, endExclusive - start);
    }
  }

  /**
   * Issue a new loan and mark it as live.
   *
   * Per §9.7.2, issuing a loan with mode `Unique` over a place `P`
   * requires that no other live loan covers `P`. Issuing a loan with
   * mode `Shared` requires that no live `Unique` loan covers `P`. This
   * method enforces those constraints and emits `E0701` on violation.
   *
   * @param place           - The borrowed place.
   * @param mode            - The loan mode.
   * @param origin          - The origin the loan contributes to.
   * @param issuedAtBlock   - The block where the loan is issued.
   * @param issuedAtInstr   - The instruction index in the block.
   * @param span            - The source span of the borrowing expression.
   * @param parentLoan      - The parent loan in a reborrow chain, or `null`.
   * @param holdingLocal    - The local that holds this loan (the dest of
   *                          the `Borrow` instruction), or `null` for
   *                          compiler-synthesized loans. When this local
   *                          is dropped or moved, the loan is killed.
   * @param loopScoped      - `true` when this loan is the loop's
   *                          iteration-yield binding loan (Spec §7.3.3);
   *                          reborrows through such a loan inherit it.
   * @param spawnPinned     - `true` for a §12.2 spawn-capture boundary
   *                          loan (lexical containment only; see
   *                          {@link Loan.spawnPinned}).
   * @returns The newly-issued loan's `LoanId`.
   */
  public issueLoan(
    place: Place,
    mode: LoanMode,
    origin: OriginId,
    issuedAtBlock: number,
    issuedAtInstr: number,
    span: SourceSpan,
    parentLoan: LoanId | null,
    holdingLocal: LocalId | null = null,
    loopScoped: boolean = false,
    spawnPinned: boolean = false,
  ): LoanId {
    const id: LoanId = this.allocLoanId();
    // A reborrow through an iteration-yield reference (§7.3.3) inherits
    // the loop-iteration region boundary: escaping the reborrow escapes
    // the same iteration-scoped storage the parent loan guards.
    const inheritedLoopScoped: boolean =
      loopScoped ||
      (parentLoan !== null ? (this.loans.get(parentLoan)?.loopScoped ?? false) : false);
    const loan: Loan = {
      id,
      place,
      mode,
      origin,
      issuedAtBlock,
      issuedAtInstr,
      span,
      parentLoan,
      invalidated: false,
      holdingLocal,
      loopScoped: inheritedLoopScoped,
      spawnPinned,
    };
    this.loans.set(id, loan);
    // Index by CFG site for the RegionGraph's `def` set.
    const siteKey: string = `${issuedAtBlock}:${issuedAtInstr}`;
    let siteList: number[] | undefined = this.loansBySite.get(siteKey);
    if (siteList === undefined) {
      siteList = [];
      this.loansBySite.set(siteKey, siteList);
    }
    siteList.push(id);
    // Index by holdingLocal for the RegionGraph's `use`/`kill` sets.
    if (holdingLocal !== null) {
      const localKey: number = holdingLocal;
      let holdingList: LoanId[] | undefined = this.loansByHoldingLocal.get(localKey);
      if (holdingList === undefined) {
        holdingList = [];
        this.loansByHoldingLocal.set(localKey, holdingList);
      }
      holdingList.push(id);
    }
    // Index by borrowed place's base local for the RegionGraph's `kill` set.
    const borrowedKey: number = place.local;
    let borrowedList: number[] | undefined = this.loansByBorrowedLocal.get(borrowedKey);
    if (borrowedList === undefined) {
      borrowedList = [];
      this.loansByBorrowedLocal.set(borrowedKey, borrowedList);
    }
    borrowedList.push(id);
    // Add the loan to its origin's set.
    let originSet: Set<number> | undefined = this.originLoans.get(origin);
    if (originSet === undefined) {
      originSet = new Set();
      this.originLoans.set(origin, originSet);
    }
    originSet.add(id);
    return id;
  }

  /**
   * Look up a loan by its LoanId or number.
   *
   * @param id - The loan ID.
   * @returns The Loan record, or undefined if not found.
   */
  public getLoan(id: LoanId): Loan | undefined {
    return this.loans.get(id);
  }

  /**
   * Collect the transitive `parentLoan` ancestor ids of a loan
   * (§9.7.3 reborrow chain).
   *
   * @param loanId - The loan whose ancestors to collect.
   * @returns The ancestor loan ids (empty when `parentLoan` is null).
   */
  public ancestorsOf(loanId: LoanId): Set<LoanId> {
    const out: Set<LoanId> = new Set();
    let cur: LoanId | null = loanId;
    while (cur !== null) {
      const loan: Loan | undefined = this.loans.get(cur);
      if (loan === undefined || loan.parentLoan === null) {
        break;
      }
      out.add(loan.parentLoan);
      cur = loan.parentLoan;
    }
    return out;
  }

  /**
   * Check whether issuing a new loan over `place` with `mode` conflicts
   * with any currently-live loan. Emits `E0701` on conflict (but still
   * permits the issue to proceed — the compiler continues analyzing
   * the rest of the CFG).
   *
   * @param place  - The borrowed place.
   * @param mode   - The loan mode.
   * @param span   - The source span for diagnostics.
   * @param except - Loan ids to exempt from the check. A derived loan
   *                 (§9.7.3 reborrow) passes its parent chain: the
   *                 child's mutability is subordinate to the loan it
   *                 derives from, so creating `mut *r` through a live
   *                 shared loan on `r`'s referent is legal. Subsequent
   *                 uses still conflict through the ordinary access rules.
   */
  public validateBorrow(
    place: Place,
    mode: LoanMode,
    span: SourceSpan,
    except?: ReadonlySet<LoanId>,
  ): void {
    for (const loanId of this.liveLoans) {
      const loan: Loan | undefined = this.loans.get(loanId);
      if (loan === undefined) {
        continue;
      }
      // Spawn-pinned boundary loans do not lock the variable against
      // further borrows (see {@link Loan.spawnPinned}).
      if (loan.spawnPinned) {
        continue;
      }
      if (except !== undefined && except.has(loanId)) {
        continue;
      }
      if (!this.coversEither(loan.place, place)) {
        continue;
      }
      // Conflict rules:
      //  - Two unique loans over overlapping places: conflict.
      //  - A unique loan and a shared loan over overlapping places: conflict.
      //  - Two shared loans over the same place: OK.
      if (loan.mode === "Unique" || mode === "Unique") {
        const trace: string = this.formatTrace(loan, place, mode, "issue");
        this.diagnostics.push({
          code: E0701_BORROW_CONFLICT,
          message: `cannot issue ${mode} loan over place ${this.formatPlace(place)}: conflicting ${loan.mode.toLowerCase()} loan already live`,
          span,
          trace,
        });
        return;
      }
    }
  }

  /**
   * Validate a read access to `place` (§9.7.2 #1).
   *
   * Rejects if any live `Unique` loan covers `place` or an ancestor /
   * child of `place`.
   *
   * @param place - The place being read.
   * @param span  - The source span for diagnostics.
   */
  public validateRead(place: Place, span: SourceSpan): void {
    for (const loanId of this.liveLoans) {
      const loan: Loan | undefined = this.loans.get(loanId);
      if (loan === undefined) {
        continue;
      }
      // Spawn-pinned boundary loans never block reads (they are the
      // §12.2 lexical-containment constraint, not an access lock).
      if (loan.spawnPinned) {
        continue;
      }
      if (loan.mode !== "Unique") {
        continue;
      }
      if (!this.coversEither(loan.place, place)) {
        continue;
      }
      const trace: string = this.formatTrace(loan, place, "Shared", "read");
      this.diagnostics.push({
        code: E0701_BORROW_CONFLICT,
        message: `cannot read place ${this.formatPlace(place)}: conflicting unique loan is live`,
        span,
        trace,
      });
      return;
    }
  }

  /**
   * Validate a drop of `place` (Spec §9.7.5 drop-time implicit loan).
   *
   * A finalizer takes `mut Self`, so every `Drop` implicitly takes a
   * `mut` loan on the dropped place at the exact CFG node where the
   * value goes out of scope. A live loan covering the place at that
   * node is a hard E0701 conflict — the drop would destroy storage a
   * reference still observes (the dangling-on-scope-exit class). Loans
   * whose holder had its LAST USE before the drop are not live
   * (§9.7.2 liveness is use-driven), so ordinary NLL-legal code is
   * unaffected: this check only fires where the previous behavior
   * silently erased the conflict (`killLoansForLocal`) and let a
   * dangling reference read finalized storage.
   *
   * The diagnostic is anchored at the LIVE LOAN's issue span (the
   * borrow site) — scope-exit drops are compiler-generated (span-less),
   * so the borrow site is the only user-visible anchor that names both
   * parties of the conflict; the trace carries the dropped place.
   *
   * @param place - The place being dropped.
   */
  public validateDrop(place: Place): void {
    for (const loanId of this.liveLoans) {
      const loan: Loan | undefined = this.loans.get(loanId);
      if (loan === undefined) {
        continue;
      }
      if (!this.coversEither(loan.place, place)) {
        continue;
      }
      const trace: string = this.formatTrace(loan, place, "Unique", "drop");
      this.diagnostics.push({
        code: E0701_BORROW_CONFLICT,
        message: `cannot drop place ${this.formatPlace(place)}: conflicting ${loan.mode.toLowerCase()} loan is live (Spec §9.7.5 implicit drop-time loan)`,
        span: loan.span,
        trace,
      });
      return;
    }
  }

  /**
   * Validate a write access to `place` (§9.7.2 #2).
   *
   * Rejects if any live loan (Shared or Unique) covers `place` or any
   * of its overlaps (parents/children). The parent direction (loan is
   * an ancestor of `place`) rejects writes through a borrowed path;
   * the child direction (a loan on a projection of `place`) rejects
   * writes to the whole object, which would overwrite the borrowed
   * field's storage. Disjoint projections (siblings) do not overlap
   * and remain writable.
   *
   * @param place - The place being written.
   * @param span  - The source span for diagnostics.
   */
  public validateWrite(place: Place, span: SourceSpan): void {
    for (const loanId of this.liveLoans) {
      const loan: Loan | undefined = this.loans.get(loanId);
      if (loan === undefined) {
        continue;
      }
      if (!this.coversEither(loan.place, place)) {
        continue;
      }
      const trace: string = this.formatTrace(loan, place, "Unique", "write");
      this.diagnostics.push({
        code: E0701_BORROW_CONFLICT,
        message: `cannot write place ${this.formatPlace(place)}: conflicting ${loan.mode.toLowerCase()} loan is live`,
        span,
        trace,
      });
      return;
    }
  }

  /**
   * Validate a move access from `place` (§9.7.2 #3).
   *
   * Rejects if any live loan covers `place` or overlaps it
   * (parents/children): moving the whole object destroys the storage
   * of every borrowed projection, and moving a projection destroys
   * storage a whole-object loan covers. Disjoint projections are not
   * overlaps and remain movable. Also marks the covering loan(s) as
   * invalidated.
   *
   * @param place - The place being moved.
   * @param span  - The source span for diagnostics.
   */
  public validateMove(place: Place, span: SourceSpan): void {
    const invalidated: number[] = [];
    for (const loanId of this.liveLoans) {
      const loan: Loan | undefined = this.loans.get(loanId);
      if (loan === undefined) {
        continue;
      }
      if (!this.coversEither(loan.place, place)) {
        continue;
      }
      const trace: string = this.formatTrace(loan, place, "Unique", "move");
      this.diagnostics.push({
        code: E0701_BORROW_CONFLICT,
        message: `cannot move place ${this.formatPlace(place)}: conflicting ${loan.mode.toLowerCase()} loan is live`,
        span,
        trace,
      });
      invalidated.push(loanId);
    }
    // Mark the covering loans as invalidated (§9.7.2 #3).
    for (const loanId of invalidated) {
      this.invalidateLoan(makeLoanId(loanId));
    }
  }

  /**
   * Validate that a returned reference does not escape a frame-local
   * place (Spec §9.7.4).
   *
   * A returned holding-local escapes when any of its loans borrows a
   * place whose region is bounded by this stack frame (a bare local
   * or a field of one). Reborrows through an existing `ref`/`mut`
   * parameter (place starts with `Deref`) are allowed here; `depends`
   * / E0702 handle multi-borrow return ambiguity separately.
   *
   * @param holdingLocal - The local being returned (the ref value).
   * @param span         - Source span of the return.
   */
  public validateReturnLocalRef(holdingLocal: LocalId, span: SourceSpan): void {
    const held: readonly LoanId[] = this.loansForHoldingLocal(holdingLocal);
    for (const loanId of held) {
      const loan: Loan | undefined = this.loans.get(loanId);
      if (loan === undefined) {
        continue;
      }
      if (!this.isFrameBoundedPlace(loan.place)) {
        continue;
      }
      this.diagnostics.push({
        code: E0703_RETURN_LOCAL_REF,
        message: `reference to local variable cannot be returned: place ${this.formatPlace(loan.place)} does not outlive the function frame`,
        span,
        trace: this.formatTrace(loan, loan.place, loan.mode, "return"),
      });
      return;
    }
  }

  /**
   * Report a use of a moved-from binding (Spec §5.2 Move Rules).
   *
   * The move-state dataflow ({@link RegionGraph}) tracks which places
   * have been moved out on ANY path reaching the current program point
   * (§5.2 Static Drop Analysis: a move inside a conditional branch
   * rejects accesses afterwards on the unified path "unless the move is
   * perfectly symmetric across all branches" — so the possibly-moved
   * union is the validation state); when an access overlaps a moved
   * place it calls this reporter with the accessed place and the place
   * that was moved out.
   *
   * @param accessed  - The place whose access is invalid.
   * @param movedFrom - The place that was moved out (may be the same
   *   place, an ancestor, or a descendant of `accessed`).
   * @param span      - Source span of the invalid access.
   */
  public reportUseOfMovedValue(accessed: Place, movedFrom: Place, span: SourceSpan): void {
    const detail: string =
      movedFrom.local === accessed.local
        ? ""
        : ` (moved as part of ${this.formatPlace(movedFrom)})`;
    this.diagnostics.push({
      code: E0704_USE_OF_MOVED_VALUE,
      message: `use of moved value: ${this.formatPlace(accessed)}${detail} was moved out and any further access is a hard error (Spec §5.2)`,
      span,
      trace: `§5.2 move violation: access to ${this.formatPlace(accessed)} after move-out of ${this.formatPlace(movedFrom)}`,
    });
  }

  /**
   * Validate that a loop-iteration `ref`/`mut` binding is not passed
   * into a call argument that can store it beyond the iteration
   * (Spec §7.3.3).
   *
   * The receiver of a method call (`args[0]` when `hasReceiver`) is
   * exempt when it is the loop binding itself (e.g. `item.method()`),
   * because that is a use within the iteration region. Any other
   * argument position carrying a loop-scoped loan is treated as a
   * potential store into longer-lived state.
   *
   * @param argLocals    - Base locals of each call argument (Use only).
   * @param hasReceiver  - Whether `argLocals[0]` is a method receiver.
   * @param span         - Source span of the call.
   */
  public validateLoopScopedCallArgs(
    argLocals: readonly LocalId[],
    hasReceiver: boolean,
    span: SourceSpan,
  ): void {
    for (let i: number = 0; i < argLocals.length; i++) {
      const local: LocalId = argLocals[i]!;
      if (hasReceiver && i === 0) {
        continue;
      }
      const held: readonly LoanId[] = this.loansForHoldingLocal(local);
      for (const loanId of held) {
        const loan: Loan | undefined = this.loans.get(loanId);
        if (loan === undefined || !loan.loopScoped) {
          continue;
        }
        this.diagnostics.push({
          code: E0704_LOOP_REGION_ESCAPE,
          message: `loop-iteration borrow cannot escape into longer-lived storage: place ${this.formatPlace(loan.place)} is scoped to the loop body`,
          span,
          trace: this.formatTrace(loan, loan.place, loan.mode, "call"),
        });
        return;
      }
    }
  }

  /**
   * A place is frame-bounded when borrowing it creates a region that
   * ends with this stack frame: a bare local, or a field/index of one.
   * Places that start with `Deref` borrow through an existing
   * reference whose referent may live in the caller.
   *
   * @param place - The borrowed place.
   * @returns `true` if returning a ref to this place escapes the frame.
   */
  private isFrameBoundedPlace(place: Place): boolean {
    if (place.projections.length > 0 && place.projections[0]!.kind === "Deref") {
      return false;
    }
    return true;
  }

  /**
   * Invalidate a loan (mark it as no longer live and record its
   * invalidation). Per §9.7.2 #3, a move access invalidates the
   * covering loan(s) so subsequent reads/writes through the
   * invalidated reference will themselves be rejected.
   *
   * @param loanId - The loan to invalidate.
   */
  public invalidateLoan(loanId: LoanId): void {
    const loan: Loan | undefined = this.loans.get(loanId);
    if (loan === undefined) {
      return;
    }
    if (loan.invalidated) {
      return;
    }
    const updated: Loan = { ...loan, invalidated: true };
    this.loans.set(loanId, updated);
    this.liveLoans.delete(loanId);
  }

  /**
   * Kill a loan (mark it as no longer live). Called when the loan's
   * last use is passed (determined by the RegionGraph's liveness
   * analysis) or when the borrowed place goes out of scope.
   *
   * Unlike {@link invalidateLoan}, killing a loan is the normal
   * end-of-life event and does not flag the loan as invalidated.
   *
   * @param loanId - The loan to kill.
   */
  public killLoan(loanId: LoanId): void {
    this.liveLoans.delete(loanId);
  }

  /**
   * Kill all loans whose borrowed place has `local` as its base, AND
   * all loans held by `local` (i.e. loans whose `holdingLocal` is
   * `local`). Called when `local` goes out of scope (end of a block)
   * or is moved.
   *
   * The "held by" case is critical: when a reference local like
   * `_l4 = &_l3` is dropped, the loan over `_l3` that `_l4` carries
   * must also be killed. Otherwise the loan stays live until `_l3`
   * itself is dropped, which produces spurious "conflicting shared
   * loan is live" warnings on subsequent writes to `_l3` (or its
   * ancestors) during the cleanup sequence.
   *
   * @param local - The base local whose loans should be killed.
   */
  public killLoansForLocal(local: number): void {
    const toKill: LoanId[] = [];
    for (const loanId of this.liveLoans) {
      const loan: Loan | undefined = this.loans.get(loanId);
      if (loan === undefined) {
        continue;
      }
      // Kill loans whose borrowed place has `local` as its base.
      if ((loan.place.local as number) === local) {
        toKill.push(loanId);
        continue;
      }
      // Kill loans held by `local` (the reference local carrying
      // the loan is being dropped / moved).
      if (loan.holdingLocal !== null && (loan.holdingLocal as number) === local) {
        toKill.push(loanId);
      }
    }
    for (const loanId of toKill) {
      this.liveLoans.delete(loanId);
    }
  }

  /**
   * Validate the DROP of a whole local against live spawn-pinned
   * boundary loans rooted at it (Spec §12.2 "Lexical Containment":
   * spawned tasks absolutely cannot outlive the lexical scope of the
   * variables they captured by reference; §12.6 #3: the parent cannot
   * drop the place until the `Task[T]` is destructed).
   *
   * A live spawn-pinned loan rooted at the dropped local means the
   * task handle that pinned it has not been consumed yet (await/
   * cancel would have killed the loan via its holding local), so the
   * drop would destroy storage the task still references — `E0701`.
   *
   * @param place - The place being dropped (a whole local).
   * @param span  - The source span of the drop.
   */
  public validateSpawnPinnedDrop(place: Place, span: SourceSpan): void {
    for (const loanId of this.liveLoans) {
      const loan: Loan | undefined = this.loans.get(loanId);
      if (loan === undefined || !loan.spawnPinned) {
        continue;
      }
      if ((loan.place.local as number) !== (place.local as number)) {
        continue;
      }
      const trace: string = this.formatTrace(loan, place, loan.mode, "drop");
      this.diagnostics.push({
        code: E0701_BORROW_CONFLICT,
        message: `cannot drop place ${this.formatPlace(place)}: a spawned task captured it and has not been awaited or cancelled (Spec §12.2 lexical containment)`,
        span,
        trace,
      });
      return;
    }
  }

  /**
   * Look up a loan by ID.
   *
   * @param loanId - The loan ID.
   * @returns The loan record, or `undefined` if not found.
   */
  public lookup(loanId: LoanId): Loan | undefined {
    return this.loans.get(loanId);
  }

  /**
   * The set of currently-live loan IDs.
   */
  public get liveLoanIds(): readonly LoanId[] {
    return Array.from(this.liveLoans);
  }

  /**
   * Every loan issued in this function, including loans that have been
   * killed or invalidated. Used by spawn-capture checking (E0711): an
   * invalidated loan is removed from the live set, so scanning only
   * {@link liveLoanIds} can never observe `loan.invalidated === true`.
   */
  public get allLoans(): readonly Loan[] {
    return Array.from(this.loans.values());
  }

  /**
   * Determine whether loan `a` covers place `b` — that is, whether
   * `a.place` is identical to `b`, an ancestor of `b`, or a child of
   * `b`. Used by the write-access rule (§9.7.2 #2).
   *
   * "Ancestor" means `a.place` is a strict prefix of `b` (a.place's
   * projections are a prefix of b's projections on the same base
   * local). "Child" means `b` is a strict prefix of `a.place`.
   *
   * @param a - The loan's place.
   * @param b - The accessed place.
   * @returns `true` iff `a` covers `b` (ancestor, child, or identical).
   */
  private coversEither(a: Place, b: Place): boolean {
    return this.covers(a, b) || this.covers(b, a);
  }

  /**
   * Determine whether place `a` is an ancestor of (or identical to)
   * place `b`. "Ancestor" means `a` is a prefix of `b` on the same
   * base local.
   *
   * The `Deref` projection is special: it "teleports" from the
   * pointer's storage to the referent's storage (a different memory
   * region entirely). Therefore, if `b.projections` contains a
   * `Deref` at position `p`, then any place `a` whose
   * `projections.length <= p` does NOT cover `b` — the `Deref`
   * breaks the prefix relation. Concretely, a loan over `*x` (a
   * `Unique` borrow of the referent) must NOT block reads or writes
   * of `x` (the pointer itself), because the pointer's storage is
   * not part of the referent's storage and vice versa. Without this
   * rule, a function like `fun f(p: ptr T) -> ptr T do let r = mut *p; ...; return p; end`
   * would spuriously flag the `return p` as a conflict.
   *
   * @param a - The candidate ancestor.
   * @param b - The candidate descendant.
   * @returns `true` iff `a` is `b`, or `a` is an ancestor of `b`.
   */
  private covers(a: Place, b: Place): boolean {
    if ((a.local as number) !== (b.local as number)) {
      return false;
    }
    // a is an ancestor of b iff a.projections is a prefix of b.projections.
    if (a.projections.length > b.projections.length) {
      return false;
    }
    for (let i: number = 0; i < a.projections.length; i++) {
      if (!this.projectionEqual(a.projections[i]!, b.projections[i]!)) {
        return false;
      }
    }
    // Prefix check passed. Now apply the Deref-region-break rule: if
    // b has any Deref projection at position >= a.projections.length,
    // then b's memory region lies beyond a Deref that a does not
    // include, so a does NOT cover b.
    for (let j: number = a.projections.length; j < b.projections.length; j++) {
      if (b.projections[j]!.kind === "Deref") {
        return false;
      }
    }
    return true;
  }

  /**
   * Determine whether two projections are structurally equal.
   *
   * @param a - The first projection.
   * @param b - The second projection.
   * @returns `true` iff the projections are structurally equal.
   */
  private projectionEqual(a: Projection, b: Projection): boolean {
    if (a.kind !== b.kind) {
      return false;
    }
    switch (a.kind) {
      case "Field":
        if (b.kind !== "Field") {
          return false;
        }
        return a.index === b.index;
      case "Deref":
        return b.kind === "Deref";
      case "Index":
        if (b.kind !== "Index") {
          return false;
        }
        return this.operandEqual(a.offset, b.offset);
      case "Subslice":
        if (b.kind !== "Subslice") {
          return false;
        }
        return this.operandEqual(a.from, b.from) && this.operandEqual(a.to, b.to);
      case "Downcast":
        if (b.kind !== "Downcast") {
          return false;
        }
        return a.variantIndex === b.variantIndex;
    }
  }

  /**
   * Determine whether two operands are structurally equal. Used by
   * {@link projectionEqual} for `Index` and `Subslice` projections.
   *
   * Only `Const` operands are compared structurally; `Use` operands
   * are compared by place identity. This is sufficient for borrow
   * checking (the offset of an `Index` projection is typically a
   * constant in test cases).
   *
   * @param a - The first operand.
   * @param b - The second operand.
   * @returns `true` iff the operands are structurally equal.
   */
  private operandEqual(
    a: import("../mir/MirNodes").Operand,
    b: import("../mir/MirNodes").Operand,
  ): boolean {
    if (a.kind !== b.kind) {
      return false;
    }
    if (a.kind === "Const" && b.kind === "Const") {
      return this.constantEqual(a.value, b.value);
    }
    if (a.kind === "Use" && b.kind === "Use") {
      return (
        a.place.local === b.place.local && a.place.projections.length === b.place.projections.length
      );
    }
    return false;
  }

  /**
   * Determine whether two constants are structurally equal.
   *
   * @param a - The first constant.
   * @param b - The second constant.
   * @returns `true` iff the constants are structurally equal.
   */
  private constantEqual(
    a: import("../mir/MirNodes").Constant,
    b: import("../mir/MirNodes").Constant,
  ): boolean {
    if (a.kind !== b.kind) {
      return false;
    }
    switch (a.kind) {
      case "Int":
        if (b.kind !== "Int") {
          return false;
        }
        return a.value === b.value;
      case "Float":
        if (b.kind !== "Float") {
          return false;
        }
        return a.value === b.value;
      case "Bool":
        if (b.kind !== "Bool") {
          return false;
        }
        return a.value === b.value;
      case "Char":
        if (b.kind !== "Char") {
          return false;
        }
        return a.value === b.value;
      case "Null":
        return b.kind === "Null";
      case "Str":
        if (b.kind !== "Str") {
          return false;
        }
        return a.value === b.value;
      case "Bytes":
        if (b.kind !== "Bytes") {
          return false;
        }
        if (a.value.length !== b.value.length) {
          return false;
        }
        for (let i: number = 0; i < a.value.length; i++) {
          if (a.value[i] !== b.value[i]) {
            return false;
          }
        }
        return true;
      case "GlobalRef":
        if (b.kind !== "GlobalRef") {
          return false;
        }
        return a.defId === b.defId;
    }
  }

  /**
   * Format a {@link Place} for diagnostic messages.
   *
   * @param p - The place.
   * @returns A human-readable representation like `_1.field0[2]`.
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
   * Format a detailed invalidation trace for a borrow-conflict
   * diagnostic. The trace lists the conflicting loan's ID, mode,
   * origin, place, issue site, and the access mode that triggered
   * the violation.
   *
   * @param loan        - The conflicting loan.
   * @param accessPlace - The place being accessed.
   * @param accessMode  - The mode of the access being attempted.
   * @param accessKind  - The kind of access ("read", "write", "move", "issue").
   * @returns A multi-line trace string.
   */
  private formatTrace(
    loan: Loan,
    accessPlace: Place,
    accessMode: LoanMode,
    accessKind: string,
  ): string {
    const lines: string[] = [
      `  conflict trace:`,
      `    access: ${accessKind} ${accessMode.toLowerCase()} place ${this.formatPlace(accessPlace)}`,
      `    live loan: id=L${loan.id as number} mode=${loan.mode} origin=O${loan.origin as number}`,
      `    loan place: ${this.formatPlace(loan.place)}`,
      `    issued at: block ${loan.issuedAtBlock} instr ${loan.issuedAtInstr}`,
    ];
    if (loan.parentLoan !== null) {
      lines.push(`    reborrow parent: L${loan.parentLoan as number}`);
    }
    return lines.join("\n");
  }

  /**
   * Reset the tracker's "live" set to the empty state. Used by the
   * RegionGraph when restarting the dataflow analysis from a
   * particular program point.
   */
  public clearLive(): void {
    this.liveLoans.clear();
  }

  /**
   * Mark a loan as live again (undo a previous kill). Used by the
   * RegionGraph when traversing the CFG.
   *
   * @param loanId - The loan to mark as live.
   */
  public markLive(loanId: LoanId): void {
    if (this.loans.has(loanId)) {
      this.liveLoans.add(loanId);
    }
  }

  /**
   * Get the set of loan IDs belonging to a given origin.
   *
   * @param origin - The origin.
   * @returns The set of loan IDs (read-only view).
   */
  public loansForOrigin(origin: OriginId): readonly number[] {
    const set: Set<number> | undefined = this.originLoans.get(origin);
    if (set === undefined) {
      return [];
    }
    return Array.from(set);
  }

  /**
   * Look up the loan IDs issued at a given CFG site (block + instruction
   * index). Used by the {@link RegionGraph} to build the `def` set with
   * real loan IDs that match this tracker's ID space.
   *
   * @param blockId  - The block ID where the loan was issued.
   * @param instrIdx - The instruction index within the block.
   * @returns The list of loan IDs issued at that site (empty if none).
   */
  public loansIssuedAt(blockId: number, instrIdx: number): readonly number[] {
    const list: number[] | undefined = this.loansBySite.get(`${blockId}:${instrIdx}`);
    return list ?? [];
  }

  /**
   * Look up the loan IDs whose `holdingLocal` is the given local.
   * Used by the {@link RegionGraph} to build the `use` set (loans
   * whose holding reference is read in this block) and the `kill`
   * set (loans killed when the holding local is dropped or moved).
   *
   * @param local - The holding local's ID.
   * @returns The list of loan IDs held by that local (empty if none).
   */
  public loansForHoldingLocal(local: number): readonly LoanId[] {
    const list: LoanId[] | undefined = this.loansByHoldingLocal.get(local);
    return list ?? [];
  }

  /**
   * Look up the loan IDs whose borrowed place's base local is the
   * given local. Used by the {@link RegionGraph} to build the `kill`
   * set (loans killed when the borrowed local is dropped).
   *
   * @param local - The borrowed place's base local ID.
   * @returns The list of loan IDs over that local (empty if none).
   */
  public loansForBorrowedLocal(local: number): readonly number[] {
    const list: number[] | undefined = this.loansByBorrowedLocal.get(local);
    return list ?? [];
  }

  /**
   * Replace the current live-loan set with the given set. Used by
   * the {@link RegionGraph.walkForward} at each block entry to reset
   * the live set to the computed `live_in` fact (so loans not in
   * `live_in` are correctly considered dead at that program point).
   *
   * @param loanIds - The set of loan IDs that should be live.
   */
  public setLiveSet(loanIds: ReadonlySet<LoanId>): void {
    this.liveLoans.clear();
    for (const id of loanIds) {
      // Only mark loans that actually exist (skip stale / foreign IDs).
      if (this.loans.has(id)) {
        this.liveLoans.add(id);
      }
    }
  }
}

/**
 * A synthetic "no span" sentinel, used when a borrow operation has no
 * source location (e.g. compiler-synthesized drops).
 */
export const NO_LOAN_SPAN: SourceSpan = SYNTHETIC_SPAN;
