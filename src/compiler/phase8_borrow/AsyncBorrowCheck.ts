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
import type { TypeInterner, TypeRepr, TypeId } from "../common/Types";
import type { DefId } from "../common/Symbol";
import type { SpawnCaptureSiteMetadata } from "./CfgBuilder";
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
 * The diagnostic code emitted when a value moved across the spawn
 * task/thread boundary violates the Send thread safety ruleset
 * (Master Plan §13.5.1.1 item 1 / §14.8 item 4).
 *
 * Canonical definition lives here (the module Plan §14.8 assigns the
 * thread-safety rulesets to); Phase 7's ExprChecker imports and
 * re-exports it — the same canonical-in-phase-8 pattern as
 * {@link E0611_TASK_INTO_MUTBYPASS} (canonical in LoanTracker).
 */
export const E0616_SPAWN_CAPTURE_NOT_SEND: string = "E0616";

/**
 * The diagnostic code emitted when a reference shared across the spawn
 * task/thread boundary points at a type with exposed interior
 * mutability — a violation of the Share thread safety ruleset
 * (Master Plan §13.5.1.1 item 2 / §14.8 item 4). Canonical definition
 * lives here; Phase 7's ExprChecker imports and re-exports it.
 */
export const E0617_SPAWN_SHARED_NOT_THREAD_SAFE: string = "E0617";

/**
 One resolved field of a nominal type, as consumed by the structural
 * thread-safety walk (Master Plan §14.8 item 4 / §13.5.1 Structural
 * Exclusivity).
 *
 * `isPublic` is the seal flag: module-private fields seal the walk —
 * the declaring module mediates all access to them — while public
 * fields (and matchable payloads, which are recorded public) continue
 * it. `ty` is the field's type with the type's generic arguments
 * already substituted.
 */
export interface NominalFieldInfo {
  /** Whether the field is visible outside the declaring module. */
  readonly isPublic: boolean;
  /** The field's type with the nominal's type arguments substituted. */
  readonly ty: TypeId;
}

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
  /** Spawn sites with their §12.2 capture records (thread-safety gates). */
  private readonly spawnCaptureSites: readonly SpawnCaptureSiteMetadata[];
  /**
   * Resolves a nominal type's PUBLIC-visible fields with generic type
   * arguments substituted (for the structural thread-safety walk). Each
   * field carries its `isPublic` seal flag and substituted field type.
   */
  private readonly resolveNominalFields: (
    defId: DefId,
    args: readonly TypeId[],
  ) => readonly NominalFieldInfo[];
  /**
   * Plan §20.1 diagnostic exactness: spawn thread-safety violations
   * already reported by Phase 7 (`${code}:${spanKey}:${typeId}`). The
   * authoritative MIR-layer scan suppresses re-reports of the SAME fact
   * (one violation, one diagnostic) while still reporting any capture
   * Phase 7 did not see.
   */
  private readonly phase7SpawnViolationKeys: ReadonlySet<string>;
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
   * @param spawnCaptureSites - The lowering's spawn sites with their
   *        §12.2 capture records and owned-transfer types (Master Plan
   *        §14.8 item 4 thread-safety gates).
   * @param resolveNominalFields - Resolves a nominal type's fields
   *        (public-seal flag + substituted type) for the structural
   *        thread-safety walk.
   */
  public constructor(
    body: MirBody,
    loanTracker: LoanTracker,
    regionGraph: RegionGraph,
    interner: TypeInterner,
    resolveDefIdName: (defId: DefId) => string | undefined,
    asyncContext: AsyncContext,
    spawnCaptureSites: readonly SpawnCaptureSiteMetadata[] = [],
    resolveNominalFields: (
      defId: DefId,
      args: readonly TypeId[],
    ) => readonly NominalFieldInfo[] = () => [],
    phase7SpawnViolationKeys: ReadonlySet<string> = new Set<string>(),
  ) {
    this.body = body;
    this.loanTracker = loanTracker;
    this.regionGraph = regionGraph;
    this.interner = interner;
    this.resolveDefIdName = resolveDefIdName;
    this.asyncContext = asyncContext;
    this.spawnCaptureSites = spawnCaptureSites;
    this.resolveNominalFields = resolveNominalFields;
    // Plan §20.1 diagnostic exactness: violations Phase 7 already
    // reported (same code, span, and captured TypeId) are suppressed
    // here — one violation, one diagnostic.
    this.phase7SpawnViolationKeys = phase7SpawnViolationKeys;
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
    // Master Plan §14.8 item 4: the compiler-enforced thread-safety
    // verification for values transferred (`move`) or references shared
    // (`ref`) across async task and thread boundaries. Spawn boundaries
    // exist in sync functions too, so this scan runs for every body.
    this.scanSpawnThreadSafety();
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
   * Scan Call sites and aggregate constructions for moves of Task-typed
   * places that still carry live borrowed regions into MutBypass
   * construction (§12.2.1 / E0611).
   *
   * Two consumption shapes are covered:
   *  - a `Call` whose destination local's type is `MutBypass[T]` with a
   *    `Use` first argument (the constructor-call shape);
   *  - an `Assign` whose destination local's type is `MutBypass[T]` with
   *    an `Aggregate` rvalue (the direct struct-construction shape — a
   *    MutBypass IS its wrapped value's record).
   *
   * Liveness at the consumption point comes from the RegionGraph's
   * per-instruction loan facts (`liveLoansBeforeInstr`), never the stale
   * post-walk `loanTracker.liveLoanIds` (the old read saw the
   * same leftover set at every site and the check could not fire). A
   * Task-typed place whose base local carries a live loan at the
   * consumption instruction routes to {@link verifyLinearAntiLeak}.
   */
  private scanTaskIntoMutBypassCalls(): void {
    for (const block of this.body.blocks) {
      for (let i: number = 0; i < block.instructions.length; i++) {
        const instr: MirInstr = block.instructions[i]!;
        if (instr.kind === "Call" && instr.args.length > 0) {
          // Gate on the destination local's type being MutBypass[T].
          if (!this.isMutBypassDest(instr.dest)) {
            continue;
          }
          const arg0 = instr.args[0]!;
          if (arg0.kind !== "Use") {
            continue;
          }
          if (this.taskPlaceCarriesLiveLoan(arg0.place, block.id, i)) {
            this.verifyLinearAntiLeakAt(
              arg0.place,
              instr.dest,
              block.id,
              i,
              instr.span ?? this.asyncContext.span,
            );
          }
          continue;
        }
        if (instr.kind === "Assign" && instr.rvalue.kind === "Aggregate") {
          if (!this.isMutBypassDest(instr.place)) {
            continue;
          }
          for (const field of instr.rvalue.fields) {
            if (field.kind !== "Use") {
              continue;
            }
            if (this.taskPlaceCarriesLiveLoan(field.place, block.id, i)) {
              this.verifyLinearAntiLeakAt(
                field.place,
                instr.place,
                block.id,
                i,
                instr.span ?? this.asyncContext.span,
              );
              break;
            }
          }
        }
      }
    }
  }

  /**
   * Whether the place's base local is Task-typed AND carries a live
   * borrowed region at the given instruction (per-instruction
   * RegionGraph liveness).
   *
   * Two loan shapes count (Spec §12.2 "Intrinsic Borrow Capture" /
   * §12.2.1):
   *  - loans ROOTED at the task local (a Task-typed borrow of the
   *    handle itself), and
   *  - loans HELD BY the task local — the §12.2 spawn-pinned boundary
   *    loans, whose `holdingLocal` IS the `Task[T]` join-handle local
   *    the CfgBuilder recorded. The previous test matched
   *    only the rooted shape, so a task whose spawn captured a
   *    receiver by reference (`spawn db.method()` — the boundary loan
   *    roots at `db`, is held by the task local) carried NO visible
   *    depends at the E0611 scan and silently entered `MutBypass`.
   *
   * @param place    - The consumed place.
   * @param blockId  - The consuming instruction's block.
   * @param instrIdx - The consuming instruction's index.
   * @returns `true` when a live borrowed region is rooted at or held
   *          by the task local.
   */
  private taskPlaceCarriesLiveLoan(place: Place, blockId: number, instrIdx: number): boolean {
    const decl = this.body.locals[place.local];
    if (decl === undefined) {
      return false;
    }
    const repr: TypeRepr = this.interner.resolve(decl.type);
    if (repr.kind !== "Task") {
      return false;
    }
    const liveAtInstr: ReadonlySet<LoanId> = this.regionGraph.liveLoansBeforeInstr(
      blockId,
      instrIdx,
    );
    for (const loanId of liveAtInstr) {
      const loan = this.loanTracker.lookup(loanId);
      if (loan === undefined) {
        continue;
      }
      if (loan.place.local === place.local || loan.holdingLocal === place.local) {
        return true;
      }
    }
    return false;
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
   *
   * The authoritative capture surface is the lowering's
   * {@link spawnCaptureSites} metadata (Spec §12.2): each site's
   * `captures` records the PARENT places the spawn's borrow emissions
   * captured. The scan must match invalidated loans against those
   * parent places — the Call's machine-temp operand local never carries
   * loans, so an operand-only scan is unreachable from real source (a
   * move-under-loan fires E0701 first and the loan's place is the
   * captured parent local, not the fresh task temp). Sites recorded
   * without a linked Call instruction (defensive) are still scanned:
   * the invalidation fact is about the captured region, not the call
   * shape.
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
    // §12.2 authority: the lowering's capture records. Every capture
    // place of every spawn site is checked against the loan tracker's
    // FULL loan list (invalidated loans are removed from the live set,
    // so liveness queries cannot observe them — recordSpawnCapture
    // scans allLoans instead).
    for (const site of this.spawnCaptureSites) {
      for (const cap of site.captures) {
        this.recordSpawnCapture(cap.place, site.span);
      }
    }
  }

  // -------------------------------------------------------------------
  // Master Plan §14.8 item 4 — Compiler-Enforced Thread Safety
  // Verification.
  //
  // "Evaluates structural type invariants for values transferred (`move`)
  // or references shared (`ref`) across async task and thread boundaries.
  // Asserts that references shared across task boundaries contain no
  // unshared interior mutability (`MutBypass`), enforcing the compiler's
  // internal `Share` thread safety ruleset deterministically without
  // relying on any literal library interfaces."
  //
  // Phase 7 (the primary mandated spawn-enforcement point, §13.5.1.2)
  // applies the same structural rulesets at the AST level; this MIR-level
  // re-verification runs over the lowering's concrete crossing records —
  // the same defense-in-depth rationale as the E0611 anti-leak scan
  // ("the type system was bypassed" cases).
  //
  // Every spawn operand is Task-shaped (Plan §13.3's form gate, E0643,
  // fail-closed in Phase 7 and re-gated E0400 in CfgBuilder), so the
  // boundary-crossing surface the lowering materializes is exactly:
  //
  //  1. by-reference captures — Borrow emissions recorded by the §12.2
  //     collector, mode-tagged: a `Shared` borrow's pointee crosses as a
  //     reference shared with the task (Share gate, E0617); a `Unique`
  //     borrow is serialized by exclusivity + the task's `depends`
  //     constraint (§13.5.1.2, exempt — Phase 7 parity);
  //  2. owned captures of move-spawned async blocks / closures — the
  //     linked site's `byReference: false` captures, which cross by
  //     value (Send gate, E0616).
  // -------------------------------------------------------------------

  /**
   * Apply the §14.8 item 4 thread-safety rulesets to every spawn site's
   * boundary-crossing records (see the block comment above).
   */
  private scanSpawnThreadSafety(): void {
    for (const site of this.spawnCaptureSites) {
      // Gate 1 — Share ruleset for references shared across the boundary:
      // each `Shared`-mode capture borrow's pointee must contain no
      // exposed interior mutability.
      for (const cap of site.captures) {
        if (cap.mode !== "Shared") {
          continue;
        }
        const pointee: TypeId | null = this.pointeeOfReferenceType(cap.refTypeId);
        if (pointee === null) {
          continue;
        }
        if (!this.typeIsShare(pointee, new Set<string>())) {
          const pointeeRepr: TypeRepr = this.interner.resolve(pointee);
          const trace: string = [
            `  spawn thread-safety trace (Share ruleset, Master Plan §14.8 item 4):`,
            `    shared capture: ${this.formatPlace(cap.place)}`,
            `    reference type: ${this.formatTypeRepr(this.interner.resolve(cap.refTypeId))}`,
            `    pointee type: ${this.formatTypeRepr(pointeeRepr)}`,
            `    the spawned task shares this reference with the parent frame while`,
            `    the parent may concurrently access it (Spec §12.2)`,
          ].join("\n");
          this.diagnostics.push({
            code: E0617_SPAWN_SHARED_NOT_THREAD_SAFE,
            message: `Shared reference to thread-unsafe type ${this.formatTypeRepr(pointeeRepr)} violates Share thread safety ruleset`,
            span: site.span,
            trace,
          });
        }
      }
      // Gate 2 — Send ruleset for values transferred across the boundary:
      // owned (by-value) captures of move-spawned async blocks/closures.
      for (const movedTy of site.transferredOwnedTypeIds) {
        if (!this.typeIsSend(movedTy, new Set<string>())) {
          const phase7Key: string = `${E0616_SPAWN_CAPTURE_NOT_SEND}:${site.span.file}:${site.span.line}:${site.span.column}:${site.span.length}:${movedTy}`;
          if (this.phase7SpawnViolationKeys.has(phase7Key)) {
            continue;
          }
          const movedRepr: TypeRepr = this.interner.resolve(movedTy);
          const trace: string = [
            `  spawn thread-safety trace (Send ruleset, Master Plan §14.8 item 4):`,
            `    moved capture type: ${this.formatTypeRepr(movedRepr)}`,
            `    the spawned task's frame receives this value by move (Spec §12.2)`,
          ].join("\n");
          this.diagnostics.push({
            code: E0616_SPAWN_CAPTURE_NOT_SEND,
            message: `Captured type ${this.formatTypeRepr(movedRepr)} inside spawn block violates Send thread safety ruleset`,
            span: site.span,
            trace,
          });
        }
      }
    }
  }

  /**
   * Unwrap a borrow temp's type to the shared pointee.
   *
   * @param refTypeId - The borrow destination local's type.
   * @returns The pointee TypeId for `Ref`/`Ptr` borrows, or `null` when
   *          the type is not a reference (defensive; capture records
   *          originate in Borrow emissions whose destinations are
   *          reference-typed).
   */
  private pointeeOfReferenceType(refTypeId: TypeId): TypeId | null {
    const repr: TypeRepr = this.interner.resolve(refTypeId);
    if (repr.kind === "Ref" || repr.kind === "Ptr") {
      return repr.inner;
    }
    const none: TypeId | null = null;
    return none;
  }

  /**
   * Structural Share ruleset (Master Plan §13.5.1.1 item 2 / §14.8
   * item 4): a reference shared across concurrent execution contexts is
   * safe only when the pointee contains no exposed interior mutability
   * — a structural compiler-internal ruleset with no library-level
   * interface, no name list, and no literal wrapper exemption.
   *
   * @param tid      - Pointee type under inspection.
   * @param visiting - Nominal DefIds under inspection (cycle guard).
   * @returns True when Share-safe.
   */
  private typeIsShare(tid: TypeId, visiting: Set<string>): boolean {
    return !this.containsExposedMutBypass(tid, visiting);
  }

  /**
   * Structural Send ruleset (Master Plan §13.5.1.1 item 1 / §14.8
   * item 4): a value moved across workers must carry no exposed
   * interior mutability; a reference moved across workers must
   * additionally satisfy Share.
   *
   * @param tid      - Moved capture type.
   * @param visiting - Nominal DefIds under inspection (cycle guard).
   * @returns True when Send-safe.
   */
  private typeIsSend(tid: TypeId, visiting: Set<string>): boolean {
    const repr: TypeRepr = this.interner.resolve(tid);
    if (repr.kind === "Ref" || repr.kind === "Ptr") {
      const inner: TypeRepr = this.interner.resolve(repr.inner);
      // A unique borrow or raw pointer does not move the erased
      // witness. An immutable `ref any Interface` is still shared
      // access to that witness and stays on the Share path.
      if (inner.kind === "Any" && (repr.kind === "Ptr" || repr.mutable)) {
        return true;
      }
      return this.typeIsShare(repr.inner, visiting);
    }
    return !this.containsExposedMutBypass(tid, visiting);
  }

  /**
   * True when `tid` is, or transitively exposes, thread-unsafe interior
   * mutability (`MutBypass`) — the language's only interior-mutability
   * construct (Master Plan §13.5.1.1, Spec §9.6 / §14.9).
   *
   * Exposure is STRUCTURAL ENCAPSULATION (Master Plan §13.5.1
   * "Structural Exclusivity"), decided without any name list or library
   * interface — the exact ruleset Phase 7 applies at the AST level:
   *
   * - A bare `MutBypass[T]` value is exposed (its contents are the safe
   *   surface).
   * - A nominal type whose MutBypass state is reachable only through
   *   module-private fields is an encapsulated abstraction over
   *   synchronized state: private fields SEAL the walk.
   * - A `pub` field whose type reaches a MutBypass leaks thread-unsafe
   *   interior mutability through the type's safe surface: the walk
   *   continues through public fields and matchable payloads.
   *
   * A closure's `Fn` shell does not carry its captures; the spawn
   * site expands those captures before this walk (Master Plan
   * §13.5.1.1). An `Any` existential whose witness was erased is not
   * Send. The cycle guard is the definition plus substituted
   * arguments, so a second instantiation is a new node.
   *
   * @param tid      - Type under inspection.
   * @param visiting - Instantiation keys already under inspection.
   * @returns True when exposed MutBypass is reachable.
   */
  private containsExposedMutBypass(tid: TypeId, visiting: Set<string>): boolean {
    const repr: TypeRepr = this.interner.resolve(tid);
    switch (repr.kind) {
      case "MutBypass":
        return true;
      case "Ref":
      case "Ptr": {
        // An owned `any Interface` is not Send: the erased witness may
        // hold MutBypass. A reference or raw pointer does not move that
        // witness, so the borrow itself is not an exposed MutBypass.
        const pointee: TypeRepr = this.interner.resolve(repr.inner);
        if (pointee.kind === "Any") {
          return false;
        }
        return this.containsExposedMutBypass(repr.inner, visiting);
      }
      case "Struct":
      case "Enum":
      case "Union":
      case "Opaque": {
        const key: string = this.sendInstantiationKey(repr.defId, repr.args);
        if (visiting.has(key)) {
          return false;
        }
        visiting.add(key);
        return this.nominalFieldsContainExposedMutBypass(repr.defId, repr.args, visiting);
      }
      case "Tuple":
        for (const elem of repr.elems) {
          if (this.containsExposedMutBypass(elem, visiting)) {
            return true;
          }
        }
        return false;
      case "Array":
      case "Span":
        return this.containsExposedMutBypass(repr.elem, visiting);
      case "Maybe":
        return this.containsExposedMutBypass(repr.inner, visiting);
      case "Task":
        return this.containsExposedMutBypass(repr.result, visiting);
      case "StructRecord":
        for (const fieldTy of repr.fields.values()) {
          if (this.containsExposedMutBypass(fieldTy, visiting)) {
            return true;
          }
        }
        return false;
      case "Sum":
        for (const arm of repr.arms) {
          if (this.containsExposedMutBypass(arm, visiting)) {
            return true;
          }
        }
        return false;
      case "EnumVariant": {
        const key: string = this.sendInstantiationKey(repr.enumDefId, repr.args);
        if (visiting.has(key)) {
          return false;
        }
        visiting.add(key);
        return this.nominalFieldsContainExposedMutBypass(repr.enumDefId, repr.args, visiting);
      }
      case "Any":
        // Erased existential: the witness cannot be recovered, so the
        // value is not Send (Master Plan §13.5.1.1).
        return true;
      case "Primitive":
      case "Fn":
      case "Never":
      case "Void":
      case "TypeVar":
      case "Error":
        return false;
    }
  }

  /**
   * Cycle-guard key for one nominal instantiation.
   *
   * @param defId - Nominal definition.
   * @param args  - Instantiation arguments.
   * @returns A key unique to that instantiation.
   */
  private sendInstantiationKey(defId: DefId, args: readonly TypeId[]): string {
    let key: string = String(defId);
    for (const arg of args) {
      key += `,${String(arg)}`;
    }
    return key;
  }

  /**
   * Walk a nominal type's substituted fields for exposed MutBypass:
   * PUBLIC fields (and matchable variant payloads, which are recorded
   * public) continue the walk; module-private fields are sealed — the
   * declaring module mediates all access to them (Master Plan §13.5.1
   * Structural Exclusivity).
   *
   * @param defId    - Struct, enum, union, or opaque DefId.
   * @param args     - Instantiation type arguments.
   * @param visiting - Cycle guard.
   * @returns True when any exposed field/payload reaches MutBypass.
   */
  private nominalFieldsContainExposedMutBypass(
    defId: DefId,
    args: readonly TypeId[],
    visiting: Set<string>,
  ): boolean {
    const fields: readonly NominalFieldInfo[] = this.resolveNominalFields(defId, args);
    for (const field of fields) {
      if (!field.isPublic) {
        // Module-private field: the interior is sealed behind the type's
        // interface (Master Plan §13.5.1 Structural Exclusivity).
        continue;
      }
      if (this.containsExposedMutBypass(field.ty, visiting)) {
        return true;
      }
    }
    return false;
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
   * the captured parent locals. If the loaned place's base local is in
   * the captured set, emit `E0710` (Yield Invalidation Theorem
   * violation).
   *
   * Scope (Spec §12.6 / Master Plan §14.8 item 1): only
   * loans over places the parent context can concurrently access are
   * violations — the by-reference `Shared`-mode captures' env-mapped
   * locals. A unique loan over a frame-internal place (including the
   * task's own locals and parameters) is captured in the continuation
   * environment K and is safe across the suspension (§12.6 rule 1,
   * "Internal Origin Persistence": the task maintains singular linear
   * execution, so no parallel alias can invalidate the loan while
   * suspended); `Unique`-captured places are exclusively locked away
   * from the parent for the task's lifetime, and move captures are
   * owned copies.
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
    if (!this.asyncContext.capturedParentLocals.has(baseLocal)) {
      return;
    }
    const suspendSpan: SourceSpan =
      suspend.kind === "Suspend" && suspend.span !== undefined
        ? suspend.span
        : this.asyncContext.span;
    const trace: string = [
      `  yield invalidation trace:`,
      `    suspend point: block ${blockId} (resumes at block ${suspend.kind === "Suspend" ? (suspend.resumeBlock as number) : -1})`,
      `    live unique loan: id=L${loanId as number} origin=O${loan.origin as number}`,
      `    loaned place: ${this.formatPlace(loan.place)} (base local _${baseLocal})`,
      `    parent-shared capture: local _${baseLocal} is a by-reference capture of the spawner's frame (Spec §12.6)`,
    ].join("\n");
    this.diagnostics.push({
      code: E0710_ASYNC_YIELD_UNIQUE_LOAN,
      message: `unique loan over a parent-shared captured place held across await suspension point (Yield Invalidation Theorem violation, Spec §12.6)`,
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
   * Format a {@link TypeRepr} for diagnostic messages (compact
   * structural form; nominal types render as their kind + DefId since
   * the checker's only name-resolution surface is the DefId-name
   * callback used for intrinsic recognition).
   *
   * @param repr - The type representation.
   * @returns A human-readable representation.
   */
  private formatTypeRepr(repr: TypeRepr): string {
    switch (repr.kind) {
      case "MutBypass":
        return `MutBypass[${this.formatTypeRepr(this.interner.resolve(repr.inner))}]`;
      case "Ref":
        return `${repr.mutable ? "mut " : ""}${this.formatTypeRepr(this.interner.resolve(repr.inner))}`;
      case "Ptr":
        return `*${this.formatTypeRepr(this.interner.resolve(repr.inner))}`;
      case "Primitive":
        return repr.prim;
      case "Struct":
      case "Enum":
      case "Union":
      case "Opaque":
        return `${repr.kind}<D${repr.defId as number}${repr.args.length > 0 ? `, ${repr.args.length} args` : ""}>`;
      case "Tuple":
        return `(${repr.elems
          .map((e: TypeId): string => this.formatTypeRepr(this.interner.resolve(e)))
          .join(", ")})`;
      case "Array":
        return `[${this.formatTypeRepr(this.interner.resolve(repr.elem))}]`;
      case "Span":
        return `Span[${this.formatTypeRepr(this.interner.resolve(repr.elem))}]`;
      case "Maybe":
        return `Maybe[${this.formatTypeRepr(this.interner.resolve(repr.inner))}]`;
      case "Task":
        return `Task[${this.formatTypeRepr(this.interner.resolve(repr.result))}]`;
      case "StructRecord":
        return `record{${repr.fields.size} fields}`;
      case "Sum":
        return `Sum(${repr.arms.length} arms)`;
      case "EnumVariant":
        return `EnumVariant<D${repr.enumDefId as number}>.${repr.variantName}`;
      case "Fn":
        return `Fn`;
      case "Any":
      case "Never":
      case "Void":
      case "TypeVar":
      case "Error":
        return repr.kind;
    }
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
    this.reportLinearAntiLeak(
      taskPlace,
      mutBypassPlace,
      span,
      new Set<LoanId>(this.loanTracker.liveLoanIds),
    );
  }

  /**
   * The per-instruction form of the linear anti-leak check:
   * liveness comes from the RegionGraph's solved facts at the exact
   * consuming instruction, not the stale post-walk set.
   *
   * @param taskPlace      - The Task-typed place being consumed.
   * @param mutBypassPlace - The MutBypass destination place.
   * @param blockId        - The consuming instruction's block.
   * @param instrIdx       - The consuming instruction's index.
   * @param span           - Source span for the diagnostic.
   */
  private verifyLinearAntiLeakAt(
    taskPlace: Place,
    mutBypassPlace: Place,
    blockId: number,
    instrIdx: number,
    span: SourceSpan,
  ): void {
    this.reportLinearAntiLeak(
      taskPlace,
      mutBypassPlace,
      span,
      this.regionGraph.liveLoansBeforeInstr(blockId, instrIdx),
    );
  }

  /**
   * The shared E0611 reporter: emit when any loan in `liveLoans` is
   * rooted at OR held by the task place's base local (the held shape
   * covers the §12.2 spawn-pinned boundary loans).
   *
   * @param taskPlace      - The Task-typed place being consumed.
   * @param mutBypassPlace - The MutBypass destination place.
   * @param span           - Source span for the diagnostic.
   * @param liveLoans      - The live-loan set at the consumption point.
   */
  private reportLinearAntiLeak(
    taskPlace: Place,
    mutBypassPlace: Place,
    span: SourceSpan,
    liveLoans: ReadonlySet<LoanId>,
  ): void {
    for (const loanId of liveLoans) {
      const loan = this.loanTracker.lookup(loanId);
      if (loan === undefined) {
        continue;
      }
      if (loan.place.local !== taskPlace.local && loan.holdingLocal !== taskPlace.local) {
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
