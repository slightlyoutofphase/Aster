/**
 * @file RegionGraph.ts
 * @module asterc.phase8_borrow.region_graph
 *
 * Region-graph liveness analysis for the Phase 8 borrow checker
 * (Master Plan §14.3; Spec §9.7).
 *
 * ## Liveness Analysis (§14.3)
 *
 * A loan `L` is **live** at a CFG node `N` if there is a forward path
 * from `N` to a use of an origin containing `L`, and `L` is not
 * killed along that path (by a `Drop`, end-of-scope, or a move that
 * invalidates `L`).
 *
 * The RegionGraph computes the set of live loans at the entry of
 * each control-flow block by running a backward dataflow analysis:
 *
 *  - `live_in[B]  = (live_out[B] \ killed[B]) ∪ gen[B]`
 *  - `live_out[B] = ⋃ { live_in[S] : S ∈ successors(B) }`
 *
 * The analysis iterates until a fixed point is reached. Because the
 * CFG is finite and the loan universe is finite (each loan is issued
 * at most once), the analysis is guaranteed to terminate.
 *
 * ## Origin-Use Detection (§14.3)
 *
 * A "use of an origin" is any instruction that reads a reference or
 * pointer place — `Assign` with `Rvalue::Use` of a `ref T`/`mut T`
 * operand, `Call` with a reference argument, `Borrow` of a borrowed
 * place (reborrow), etc. The RegionGraph scans each block's
 * instructions and records the set of loans "used" by each block.
 *
 * ## Diagnostic Hook
 *
 * The RegionGraph itself does not emit diagnostics; it produces a
 * per-block `LivenessFact` that the {@link BorrowChecker} consults
 * when validating each access. The actual invalidation diagnostics
 * are emitted by the {@link LoanTracker} when the borrow checker
 * walks the CFG forward and calls `validateRead` / `validateWrite` /
 * `validateMove` at each instruction.
 */

import type { MirBody, BasicBlock, MirInstr, Operand, Place, LocalId } from "../mir/MirNodes";
import type { LoanTracker, LoanId } from "./LoanTracker";
import { SYNTHETIC_SPAN, type SourceSpan } from "../common/Span";

/**
 * A liveness fact: the set of loan IDs live at a program point.
 *
 * Per §14.3, the liveness fact is a set of `LoanId`s. The fact is
 * attached to each control-flow block as `liveIn` (loans live at block entry)
 * and `liveOut` (loans live at block exit, before any successor's
 * entry).
 */
export interface LivenessFact {
  /** The set of live loan IDs. */
  readonly liveLoans: ReadonlySet<number>;
}

/**
 * An empty liveness fact (no loans live). Used as the initial
 * `live_out` for blocks with no successors (return blocks).
 */
export function emptyFact(): LivenessFact {
  return { liveLoans: new Set<number>() };
}

/**
 * The RegionGraph: a backward dataflow analysis that computes
 * per-block liveness facts for a single function's MIR body.
 *
 * Constructed once per function. The {@link analyze} method runs the
 * dataflow to a fixed point; the {@link liveInOf} and {@link liveOutOf}
 * accessors return the computed facts.
 */
export class RegionGraph {
  /** The MIR body being analyzed. */
  private readonly body: MirBody;
  /** The loan tracker (shared with the borrow checker). */
  private readonly loanTracker: LoanTracker;
  /**
   * Transient loan-alias map used during {@link computePerInstrLiveness}'s
   * backward walk. Maps a local's ID to the set of loan IDs that the local
   * inherits via `Assign(dest, Use(src))` — when a reference value is
   * copied from `src` to `dest`, `dest` "holds" the same loans as `src`.
   *
   * Populated by the `Assign` case in the backward walk; consumed by
   * {@link addUseFromPlace}. Without this, uses of the dest local
   * wouldn't keep the loan live, causing move-while-borrowed violations
   * to be missed (the loan's `holdingLocal` is the temporary refLocal
   * allocated by `lowerRefExpr`, not the binding's local that
   * `lowerLetStmt` allocates).
   *
   * Reset to `null` outside of `computePerInstrLiveness`.
   */
  private loanAliases: Map<number, Set<number>> | null = null;
  /** Per-block `live_in` facts (indexed by block id). */
  private readonly liveIn: Map<number, Set<number>> = new Map();
  /** Per-block `live_out` facts (indexed by block id). */
  private readonly liveOut: Map<number, Set<number>> = new Map();
  /** Per-block `def` sets: loans issued (defined) in this block. */
  private readonly defSets: Map<number, Set<number>> = new Map();
  /** Per-block `use` sets: loans whose holding reference is read in this block. */
  private readonly useSets: Map<number, Set<number>> = new Map();
  /** Per-block `kill` sets: loans killed by Drop/Move in this block. */
  private readonly killSets: Map<number, Set<number>> = new Map();
  /** Per-block successor lists (computed from terminators). */
  private readonly successors: Map<number, readonly number[]> = new Map();
  /** Per-block predecessor lists (reverse of `successors`). */
  private readonly predecessors: Map<number, readonly number[]> = new Map();

  /**
   * Construct a `RegionGraph` for the given body.
   *
   * @param body        - The MIR body to analyze.
   * @param loanTracker - The loan tracker (must already have all loans
   *                      issued by the body's `Borrow` instructions
   *                      registered).
   */
  public constructor(body: MirBody, loanTracker: LoanTracker) {
    this.body = body;
    this.loanTracker = loanTracker;
  }

  /**
   * Run the backward liveness analysis to a fixed point.
   *
   * Initializes `live_in` and `live_out` to empty sets, computes the
   * `def`/`use`/`kill` sets for each block, computes the successor /
   * predecessor graph from terminators, then iterates the dataflow
   * until no fact changes.
   */
  public analyze(): void {
    // Step 1: compute def/use/kill and successor lists for each block.
    for (const block of this.body.blocks) {
      const blockId: number = block.id;
      this.successors.set(blockId, this.computeSuccessors(block));
      const sets: {
        readonly def: Set<number>;
        readonly use: Set<number>;
        readonly kill: Set<number>;
      } = this.computeDefUseKill(block);
      this.defSets.set(blockId, sets.def);
      this.useSets.set(blockId, sets.use);
      this.killSets.set(blockId, sets.kill);
      this.liveIn.set(blockId, new Set());
      this.liveOut.set(blockId, new Set());
    }
    // Step 2: compute predecessor lists from successors.
    for (const block of this.body.blocks) {
      const blockId: number = block.id;
      const preds: number[] = [];
      for (const [succId, succPreds] of this.successors) {
        if (succPreds.includes(blockId)) {
          preds.push(succId);
        }
      }
      this.predecessors.set(blockId, preds);
    }
    // Step 3: iterate the dataflow to a fixed point.
    let changed: boolean = true;
    let iterations: number = 0;
    const maxIterations: number = this.body.blocks.length * 4 + 16;
    while (changed && iterations < maxIterations) {
      changed = false;
      iterations += 1;
      // Process blocks in reverse order (backward analysis).
      for (let i: number = this.body.blocks.length - 1; i >= 0; i--) {
        const block: BasicBlock = this.body.blocks[i]!;
        const blockId: number = block.id;
        // live_out = union of live_in of successors.
        const newLiveOut: Set<number> = new Set();
        const succs: readonly number[] = this.successors.get(blockId) ?? [];
        for (const succId of succs) {
          const succLiveIn: Set<number> | undefined = this.liveIn.get(succId);
          if (succLiveIn !== undefined) {
            for (const loanId of succLiveIn) {
              newLiveOut.add(loanId);
            }
          }
        }
        // live_in = (live_out \ kill \ def) ∪ use.
        //
        // For backward liveness of loans (a loan is "live" at point P
        // if there's a use of its holding reference AFTER P on some
        // path through the CFG, and the loan is not killed before
        // that use):
        //  - def[B]: loans issued (defined) in B. They don't exist at
        //    B's entry, so remove from live_out.
        //  - kill[B]: loans whose holding reference is dropped/moved
        //    in B. They can't be used after B, so remove from live_out.
        //  - use[B]: loans whose holding reference is read in B. They
        //    must be live at B's entry (the read needs the loan to be
        //    valid). Add to live_in.
        //
        // Note: if a loan is both killed in B and used in B (the use
        // happens before the kill in program order), the use set adds
        // it back to live_in, which is correct.
        const def: Set<number> = this.defSets.get(blockId) ?? new Set();
        const use: Set<number> = this.useSets.get(blockId) ?? new Set();
        const kill: Set<number> = this.killSets.get(blockId) ?? new Set();
        const newLiveIn: Set<number> = new Set();
        for (const loanId of newLiveOut) {
          if (kill.has(loanId)) {
            continue;
          }
          if (def.has(loanId)) {
            continue;
          }
          newLiveIn.add(loanId);
        }
        for (const loanId of use) {
          newLiveIn.add(loanId);
        }
        // Check for changes.
        const oldLiveIn: Set<number> = this.liveIn.get(blockId) ?? new Set();
        const oldLiveOut: Set<number> = this.liveOut.get(blockId) ?? new Set();
        if (!this.setsEqual(oldLiveIn, newLiveIn) || !this.setsEqual(oldLiveOut, newLiveOut)) {
          this.liveIn.set(blockId, newLiveIn);
          this.liveOut.set(blockId, newLiveOut);
          changed = true;
        }
      }
    }
  }

  /**
   * Determine whether two `Set<number>` values contain the same elements.
   *
   * @param a - The first set.
   * @param b - The second set.
   * @returns `true` iff `a` and `b` contain the same elements.
   */
  private setsEqual(a: Set<number>, b: Set<number>): boolean {
    if (a.size !== b.size) {
      return false;
    }
    for (const x of a) {
      if (!b.has(x)) {
        return false;
      }
    }
    return true;
  }

  /**
   * Compute the successor block IDs for a block based on its terminator.
   *
   * @param block - The block.
   * @returns The list of successor block IDs.
   */
  private computeSuccessors(block: BasicBlock): number[] {
    if (block.instructions.length === 0) {
      return [];
    }
    const terminator: MirInstr = block.instructions[block.instructions.length - 1]!;
    switch (terminator.kind) {
      case "Goto":
        return [terminator.target];
      case "Branch":
        return [terminator.then, terminator.else];
      case "Return":
        return [];
      case "Suspend":
        return [terminator.resumeBlock];
      case "Call":
        return terminator.unwind === null
          ? [terminator.next]
          : [terminator.next, terminator.unwind];
      case "Assign":
      case "Borrow":
      case "Move":
      case "Copy":
      case "Drop":
        // These are not terminators; the block is malformed. Treat as
        // having no successors to avoid infinite loops.
        return [];
    }
  }

  /**
   * Compute the `def`, `use`, and `kill` sets for a block, using the
   * real loan IDs allocated by the {@link LoanTracker}.
   *
   *  - `def`: loans issued by `Borrow` instructions in this block.
   *  - `use`: loans whose `holdingLocal` is read in this block (i.e.
   *    loans whose holding reference is used here).
   *  - `kill`: loans killed by `Drop` or `Move` instructions in this
   *    block — i.e. loans whose holding local is dropped/moved, plus
   *    loans whose borrowed place's base local is dropped.
   *
   * @param block - The block.
   * @returns The `{def, use, kill}` triple.
   */
  private computeDefUseKill(block: BasicBlock): {
    readonly def: Set<number>;
    readonly use: Set<number>;
    readonly kill: Set<number>;
  } {
    const def: Set<number> = new Set();
    const use: Set<number> = new Set();
    const kill: Set<number> = new Set();
    // Track loans defined (issued) SO FAR in the forward walk. A loan
    // read in this block contributes to `use[B]` ONLY IF it is not
    // already in `definedSoFar` — i.e. the read is satisfied by an
    // in-flowing value, not by a Borrow issued earlier in the same
    // block. This is the standard "use-before-def" formulation of
    // liveness analysis: if a value is both defined and used in the
    // same block, the use only counts when it precedes the def.
    //
    // Without this check, a block like:
    //   [0] Borrow _4 = &_1   (issues L1; _4 holds L1)
    //   [1] Call _5 = f(_4)   (reads _4, hence "uses" L1)
    // would add L1 to both `def[B]` and `use[B]`, and the dataflow
    // equation `live_in[B] = use[B] ∪ (live_out[B] \ def[B])` would
    // propagate L1 backward to the block's entry — even though L1
    // does not exist at the block's entry. The fix is to exclude
    // already-defined loans from `use[B]`.
    const definedSoFar: Set<number> = new Set();
    for (let i: number = 0; i < block.instructions.length; i++) {
      const instr: MirInstr = block.instructions[i]!;
      switch (instr.kind) {
        case "Borrow": {
          // A Borrow instruction issues a new loan. The loan ID is
          // allocated by the LoanTracker (in the upfront issue pass
          // before analyze() runs); look it up by (blockId, instrIdx).
          const loansHere: readonly number[] = this.loanTracker.loansIssuedAt(block.id, i);
          for (const loanId of loansHere) {
            def.add(loanId);
            definedSoFar.add(loanId);
          }
          // The borrowed place is read (we're taking a reference to it),
          // but that's a read of the BORROWED local, not the holding
          // local. So it doesn't add to this block's `use` set.
          break;
        }
        case "Drop": {
          // A Drop instruction kills loans whose borrowed place's base
          // local is the dropped local, AND loans whose holdingLocal is
          // the dropped local (the reference carrying the loan is gone).
          const droppedLocal: number = instr.place.local;
          for (const loanId of this.loanTracker.loansForBorrowedLocal(droppedLocal)) {
            kill.add(loanId);
          }
          for (const loanId of this.loanTracker.loansForHoldingLocal(droppedLocal)) {
            kill.add(loanId);
          }
          break;
        }
        case "Move": {
          // The source local is moved: loans held by it are killed
          // (the reference is no longer at this local).
          const movedLocal: number = instr.src.local;
          for (const loanId of this.loanTracker.loansForHoldingLocal(movedLocal)) {
            kill.add(loanId);
          }
          break;
        }
        case "Assign": {
          // The rvalue's operands are read. If any operand reads a
          // place whose base local is a holdingLocal, the corresponding
          // loans are used in this block — BUT only if they were not
          // issued earlier in this same block (use-before-def).
          this.addUseFromRvalue(instr.rvalue, use, definedSoFar);
          // Projected destinations (`*ref`, `ref.field`) also use the
          // holding local (audit §2.17 / Spec §9.7 NLL).
          if (instr.place.projections.length > 0) {
            this.addUseFromPlace(instr.place, use, definedSoFar);
          }
          break;
        }
        case "Copy": {
          this.addUseFromPlace(instr.src, use, definedSoFar);
          break;
        }
        case "Call": {
          this.addUseFromOperand(instr.func, use, definedSoFar);
          for (const arg of instr.args) {
            this.addUseFromOperand(arg, use, definedSoFar);
          }
          break;
        }
        case "Branch": {
          this.addUseFromOperand(instr.cond, use, definedSoFar);
          break;
        }
        case "Return": {
          this.addUseFromOperand(instr.value, use, definedSoFar);
          break;
        }
        case "Goto":
        case "Suspend":
          // No operand reads.
          break;
      }
    }
    return { def, use, kill };
  }

  /**
   * Get the `live_in` fact for a block.
   *
   * @param blockId - The block ID.
   * @returns The liveness fact (empty set if the block is unknown or
   *          analysis has not been run).
   */
  public liveInOf(blockId: number): LivenessFact {
    const set: Set<number> | undefined = this.liveIn.get(blockId);
    if (set === undefined) {
      return emptyFact();
    }
    return { liveLoans: set };
  }

  /**
   * Get the `live_out` fact for a block.
   *
   * @param blockId - The block ID.
   * @returns The liveness fact.
   */
  public liveOutOf(blockId: number): LivenessFact {
    const set: Set<number> | undefined = this.liveOut.get(blockId);
    if (set === undefined) {
      return emptyFact();
    }
    return { liveLoans: set };
  }

  /**
   * Get the set of loans live immediately BEFORE a specific instruction
   * within a block.
   *
   * This recomputes the per-instruction liveness for the requested block
   * on demand (the dataflow solution in `liveIn`/`liveOut` is already
   * final after {@link analyze}). The result is the live-loan set at the
   * point just before instruction `instrIdx` of block `blockId`.
   *
   * Used by {@link AsyncBorrowCheck} to obtain the precise live-loan set
   * at each `Suspend` instruction, rather than relying on the stale
   * post-walk `loanTracker.liveLoanIds` (which holds whatever was live at
   * the last instruction of the last block).
   *
   * @param blockId  - The block ID.
   * @param instrIdx - The instruction index within the block.
   * @returns The set of live loan IDs before that instruction.
   */
  public liveLoansBeforeInstr(blockId: number, instrIdx: number): ReadonlySet<LoanId> {
    const block: BasicBlock | undefined = this.body.blocks.find(
      (b: BasicBlock) => b.id === blockId,
    );
    if (block === undefined) {
      return new Set<LoanId>();
    }
    const perInstr: Set<LoanId>[] = this.computePerInstrLiveness(
      block,
      this.liveOutOf(blockId).liveLoans as ReadonlySet<LoanId>,
    );
    if (instrIdx < 0 || instrIdx >= perInstr.length) {
      return new Set<LoanId>();
    }
    return perInstr[instrIdx]!;
  }

  /**
   * Get the successors of a block.
   *
   * @param blockId - The block ID.
   * @returns The list of successor block IDs.
   */
  public successorsOf(blockId: number): readonly number[] {
    return this.successors.get(blockId) ?? [];
  }

  /**
   * Get the predecessors of a block.
   *
   * @param blockId - The block ID.
   * @returns The list of predecessor block IDs.
   */
  public predecessorsOf(blockId: number): readonly number[] {
    return this.predecessors.get(blockId) ?? [];
  }

  /**
   * Walk the CFG forward, calling the {@link LoanTracker}'s validation
   * methods at each instruction. This is the second pass of the borrow
   * checker: the RegionGraph has computed liveness, and now we walk
   * forward to enforce the invalidation rules.
   *
   * Per §14.4, at every CFG node:
   *  1. Read access to P: reject if any live Unique loan covers P or
   *     ancestor/child of P.
   *  2. Write access to P: reject if any live loan (Shared or Unique)
   *     covers P.
   *  3. Move access from P: reject if any live loan covers P. Also
   *     mark the loan(s) covering P as invalidated.
   *
   * The forward walk maintains the live-loan set per-instruction:
   *  - At block entry: the live set is `live_out[B]` minus loans killed
   *    by subsequent instructions in the block, plus loans used
   *    subsequently in the block. This is computed by a backward walk
   *    within the block.
   *  - On `Borrow`: the issued loan becomes live AFTER this instruction
   *    (it didn't exist before).
   *  - On `Drop`: kill loans for the dropped local.
   *  - On `Move`: validate the move, kill loans held by the source
   *    local, and invalidate covering loans.
   *  - On `Assign`: validate the read of the rvalue's operands and
   *    the write of the destination place.
   *  - On `Call`: validate reads of the arguments and write of the
   *    destination place.
   */
  public walkForward(): void {
    for (const block of this.body.blocks) {
      // Compute per-instruction liveness within this block by walking
      // backward from live_out[B]. The result is `liveAtInstr[i]` —
      // the set of loans live JUST BEFORE instruction i (i.e. the live
      // set against which instruction i's accesses should be validated).
      const liveOut: ReadonlySet<LoanId> = this.liveOutOf(block.id)
        .liveLoans as ReadonlySet<LoanId>;
      // Reset the loan-alias map for this block's backward walk.
      this.loanAliases = null;
      // Pre-scan the block forward to build the loan-alias map. When
      // `Assign(dest, Use(src))` copies a reference value, `dest`
      // inherits `src`'s loan holdings. The backward walk needs to know
      // these aliases BEFORE processing uses of `dest` (which appear at
      // subsequent indices in program order, i.e. earlier in the
      // backward walk). Without this pre-scan, uses of `dest` at
      // indices > the Assign would be processed before the alias is
      // recorded, missing the loan.
      this.buildLoanAliases(block);
      const liveAtInstr: ReadonlySet<LoanId>[] = this.computePerInstrLiveness(block, liveOut);
      // Clear the alias map after the backward walk (it's per-block).
      this.loanAliases = null;
      // Walk instructions in forward order, validating each against
      // its per-instruction live set.
      for (let i: number = 0; i < block.instructions.length; i++) {
        const instr: MirInstr = block.instructions[i]!;
        // Set the live set to the per-instruction fact.
        this.loanTracker.setLiveSet(liveAtInstr[i]!);
        this.validateInstr(instr, block.id, i);
      }
    }
  }

  /**
   * Compute per-instruction liveness within a block by walking backward
   * from `liveOut`. The result is an array `liveAtInstr[i]` where each
   * entry is the set of loans live JUST BEFORE instruction i.
   *
   * The backward walk:
   *  - Start with `liveOut` (the live set at block exit).
   *  - For each instruction in reverse:
   *    - If it's a `Borrow`: the issued loan is NOT live before this
   *      instruction (it didn't exist yet). Remove it from the live set.
   *    - If it's a `Drop`: the killed loans (loans whose holdingLocal
   *      or borrowed place's base local is the dropped local) are live
   *      BEFORE this instruction (they're killed AT this instruction).
   *      Add them back to the live set.
   *    - If it's a `Move`: same as Drop for the source local.
   *    - If it uses a loan (reads the holding local): the loan is live
   *      BEFORE this instruction. Add it to the live set.
   *  - Record the live set as `liveAtInstr[i]`.
   *
   * @param block    - The block to analyze.
   * @param liveOut  - The live set at block exit.
   * @returns Array of live sets, one per instruction (live JUST BEFORE
   *          that instruction).
   */
  /**
   * Pre-scan a block forward to build the loan-alias map.
   *
   * When `Assign(dest, Use(src))` copies a reference value, `dest`
   * inherits `src`'s loan holdings. This forward scan records these
   * aliases so the backward {@link computePerInstrLiveness} walk can
   * correctly keep loans live at uses of `dest` (which appear after
   * the Assign in program order, i.e. before it in the backward walk).
   *
   * Aliases chain: if `src` itself has aliases (from an earlier
   * Assign), those propagate to `dest` as well.
   *
   * @param block - The block to scan.
   */
  private buildLoanAliases(block: BasicBlock): void {
    for (const instr of block.instructions) {
      // `Ref` is a Copy type, so `let r = ref x` lowers to `Copy`
      // rather than `Assign`. Both forms copy a reference value and
      // must propagate loan holdings to `dest` (otherwise
      // move-whilst-borrowed / E0701 is missed: the Borrow's
      // `holdingLocal` is the temporary, not the `let` binding).
      if (instr.kind !== "Assign" && instr.kind !== "Copy") {
        continue;
      }
      const destLocal: number = instr.kind === "Copy" ? instr.dest.local : instr.place.local;
      // Collect source locals whose held loans should alias onto dest.
      // Plain `Use(src)` / `Copy(src)` (let bindings of refs) and
      // Aggregate fields (closure Unique-capture environments,
      // audit §2.19) both propagate loan holdings to the destination.
      const srcLocals: number[] = [];
      if (instr.kind === "Copy") {
        srcLocals.push(instr.src.local);
      } else if (instr.rvalue.kind === "Use" && instr.rvalue.operand.kind === "Use") {
        srcLocals.push(instr.rvalue.operand.place.local);
      } else if (instr.rvalue.kind === "Aggregate") {
        for (const field of instr.rvalue.fields) {
          if (field.kind === "Use") {
            srcLocals.push(field.place.local);
          }
        }
      }
      if (srcLocals.length === 0) {
        continue;
      }
      const srcLoans: Set<number> = new Set();
      for (const srcLocal of srcLocals) {
        if (srcLocal === destLocal) {
          continue;
        }
        for (const id of this.loanTracker.loansForHoldingLocal(srcLocal)) {
          srcLoans.add(id);
        }
        const srcAliases: ReadonlySet<number> | undefined = this.loanAliases?.get(srcLocal);
        if (srcAliases !== undefined) {
          for (const id of srcAliases) {
            srcLoans.add(id);
          }
        }
      }
      if (srcLoans.size === 0) {
        continue;
      }
      if (this.loanAliases === null) {
        this.loanAliases = new Map();
      }
      let destAliases: Set<number> | undefined = this.loanAliases.get(destLocal);
      if (destAliases === undefined) {
        destAliases = new Set();
        this.loanAliases.set(destLocal, destAliases);
      }
      for (const id of srcLoans) {
        destAliases.add(id);
      }
    }
  }

  private computePerInstrLiveness(block: BasicBlock, liveOut: ReadonlySet<LoanId>): Set<LoanId>[] {
    const n: number = block.instructions.length;
    const result: Set<LoanId>[] = [];
    // Start with liveOut as the live set after the last instruction.
    const live: Set<LoanId> = new Set(liveOut);
    // Walk backward.
    for (let i: number = n - 1; i >= 0; i--) {
      const instr: MirInstr = block.instructions[i]!;
      // Apply the instruction's effect on the live set (in reverse).
      switch (instr.kind) {
        case "Borrow": {
          // The issued loan is NOT live before this instruction.
          const loansHere: readonly LoanId[] = this.loanTracker.loansIssuedAt(
            block.id,
            i,
          ) as readonly LoanId[];
          for (const loanId of loansHere) {
            live.delete(loanId);
          }
          // The borrowed place is read here — but that's a read of
          // the borrowed local, not the holding local. So it doesn't
          // add to the live set (the loan being issued is for the
          // holding local, not the borrowed local).
          break;
        }
        case "Drop": {
          // Loans killed by this Drop are live BEFORE the Drop.
          const droppedLocal: number = instr.place.local;
          for (const loanId of this.loanTracker.loansForBorrowedLocal(
            droppedLocal,
          ) as readonly LoanId[]) {
            live.add(loanId);
          }
          for (const loanId of this.loanTracker.loansForHoldingLocal(droppedLocal)) {
            live.add(loanId);
          }
          break;
        }
        case "Move": {
          // Loans killed by this Move (held by src.local) are live
          // BEFORE the Move.
          const movedLocal: number = instr.src.local;
          for (const loanId of this.loanTracker.loansForHoldingLocal(movedLocal)) {
            live.add(loanId);
          }
          // The src is read here — add loans held by src.local.
          // (Already done above.) The dest is written — no effect on
          // liveness of held loans (the dest local might hold a loan,
          // but writing to it doesn't kill the loan in this model).
          break;
        }
        case "Assign": {
          // The rvalue's operands are read. Loans held by the read
          // locals (including aliases from `buildLoanAliases`) are live
          // BEFORE this instruction.
          this.addUseFromRvalue(instr.rvalue, live);
          // Writing through a reference (`*a = ...`, `a.field = ...`)
          // uses the holding local `a` and must keep its loan live
          // (Spec §9.7 — NLL extends to the last use of the ref).
          if (instr.place.projections.length > 0) {
            this.addUseFromPlace(instr.place, live);
          }
          break;
        }
        case "Copy": {
          this.addUseFromPlace(instr.src, live);
          break;
        }
        case "Call": {
          this.addUseFromOperand(instr.func, live);
          for (const arg of instr.args) {
            this.addUseFromOperand(arg, live);
          }
          break;
        }
        case "Branch": {
          this.addUseFromOperand(instr.cond, live);
          break;
        }
        case "Return": {
          this.addUseFromOperand(instr.value, live);
          break;
        }
        case "Goto":
        case "Suspend":
          // No effect on liveness.
          break;
      }
      // Record the live set BEFORE this instruction.
      result[i] = new Set(live);
    }
    return result;
  }

  /**
   * Add to the `live` set any loans whose holdingLocal is the base
   * local of a place read by the given rvalue. Helper for
   * {@link computePerInstrLiveness}.
   *
   * @param rvalue        - The rvalue to scan for place reads.
   * @param live          - The live set to update.
   * @param definedSoFar  - When provided, loans already in this set
   *                        are excluded (use-before-def filtering for
   *                        {@link computeDefUseKill}). When absent,
   *                        every loan held by the read places is
   *                        added unconditionally (the behavior
   *                        {@link computePerInstrLiveness} requires,
   *                        since the backward walk already removes
   *                        redefined loans at their issuing Borrow).
   */
  private addUseFromRvalue(
    rvalue: import("../mir/MirNodes").Rvalue,
    live: Set<number>,
    definedSoFar?: Set<number>,
  ): void {
    switch (rvalue.kind) {
      case "Use":
        this.addUseFromOperand(rvalue.operand, live, definedSoFar);
        break;
      case "BinOp":
        this.addUseFromOperand(rvalue.lhs, live, definedSoFar);
        this.addUseFromOperand(rvalue.rhs, live, definedSoFar);
        break;
      case "UnaryOp":
        this.addUseFromOperand(rvalue.operand, live, definedSoFar);
        break;
      case "Cast":
        this.addUseFromOperand(rvalue.operand, live, definedSoFar);
        break;
      case "Ref":
        this.addUseFromPlace(rvalue.place, live, definedSoFar);
        break;
      case "Ptr":
        this.addUseFromPlace(rvalue.place, live, definedSoFar);
        break;
      case "Len":
        this.addUseFromOperand(rvalue.operand, live, definedSoFar);
        break;
      case "Discriminant":
        this.addUseFromOperand(rvalue.operand, live, definedSoFar);
        break;
      case "Aggregate":
        for (const field of rvalue.fields) {
          this.addUseFromOperand(field, live, definedSoFar);
        }
        break;
      case "Repeat":
        this.addUseFromOperand(rvalue.operand, live, definedSoFar);
        break;
      case "Null":
        // No operand to scan.
        break;
    }
  }

  /**
   * Add to the `live` set any loans whose holdingLocal is the base
   * local of the place read by the given operand.
   *
   * @param operand       - The operand to scan.
   * @param live          - The live set to update.
   * @param definedSoFar  - Optional use-before-def filter; see
   *                        {@link addUseFromRvalue}.
   */
  private addUseFromOperand(operand: Operand, live: Set<number>, definedSoFar?: Set<number>): void {
    if (operand.kind === "Use") {
      this.addUseFromPlace(operand.place, live, definedSoFar);
    }
  }

  /**
   * Add to the `live` set any loans whose holdingLocal is the base
   * local of the given place.
   *
   * @param p             - The place being read.
   * @param live          - The live set to update.
   * @param definedSoFar  - Optional use-before-def filter; see
   *                        {@link addUseFromRvalue}.
   */
  private addUseFromPlace(p: Place, live: Set<number>, definedSoFar?: Set<number>): void {
    const loansHere: readonly number[] = this.loanTracker.loansForHoldingLocal(p.local);
    for (const loanId of loansHere) {
      if (definedSoFar !== undefined && definedSoFar.has(loanId)) {
        // This loan was issued earlier in the same block; the read is
        // satisfied by the in-block def, not by an in-flowing value.
        // Skip it for `use[B]` computation (use-before-def).
        continue;
      }
      live.add(loanId);
    }
    // Also check the loan-alias map (populated during
    // `computePerInstrLiveness`'s backward walk). When an
    // `Assign(dest, Use(src))` copies a reference value, the dest
    // local inherits the src's loan holdings. Without this, uses of
    // the dest local wouldn't keep the loan live, causing
    // move-while-borrowed violations to be missed (e.g. `let r = ref x`
    // creates a temporary refLocal that holds the loan; the Assign
    // copies it to `r`'s local; subsequent uses of `r` must keep the
    // loan live).
    const aliasLoans: ReadonlySet<number> | undefined = this.loanAliases?.get(p.local);
    if (aliasLoans !== undefined) {
      for (const loanId of aliasLoans) {
        if (definedSoFar !== undefined && definedSoFar.has(loanId)) {
          continue;
        }
        live.add(loanId);
      }
    }
  }

  /**
   * Validate a single instruction by calling the appropriate
   * {@link LoanTracker} methods.
   *
   * @param instr    - The instruction.
   * @param blockId  - The containing block's ID.
   * @param instrIdx - The instruction's index in the block.
   */
  private validateInstr(instr: MirInstr, blockId: number, instrIdx: number): void {
    const span = instr.span ?? NO_VALIDATE_SPAN;
    switch (instr.kind) {
      case "Assign": {
        // The rvalue's operands are read; the destination place is written.
        this.validateRvalueReads(instr.rvalue, blockId, instrIdx, span);
        this.loanTracker.validateWrite(instr.place, span);
        break;
      }
      case "Borrow": {
        // The borrowed place is read (we are taking a reference to it).
        // Then a new loan is issued over the borrowed place.
        this.loanTracker.validateRead(instr.place, span);
        const loansHere: readonly LoanId[] = this.loanTracker.loansIssuedAt(
          blockId,
          instrIdx,
        ) as readonly LoanId[];
        for (const loanId of loansHere) {
          const loan = this.loanTracker.getLoan(loanId);
          if (loan !== undefined) {
            this.loanTracker.validateBorrow(loan.place, loan.mode, loan.span);
          }
        }
        break;
      }
      case "Move": {
        // The source place is moved; the destination is written.
        this.loanTracker.validateMove(instr.src, span);
        this.loanTracker.validateWrite(instr.dest, span);
        // Moving from `src.local` vacates that local — any loan held
        // by `src.local` (i.e. a reference local being moved) is no
        // longer reachable through this local, so kill it. This
        // prevents spurious "conflicting loan is live" warnings on
        // subsequent accesses to the place that the moved reference
        // used to borrow.
        this.loanTracker.killLoansForLocal(instr.src.local);
        break;
      }
      case "Copy": {
        // The source place is read (a copy, not a move); the destination
        // is written.
        this.loanTracker.validateRead(instr.src, span);
        this.loanTracker.validateWrite(instr.dest, span);
        break;
      }
      case "Drop": {
        // Kill all loans whose borrowed place has the dropped local as
        // its base.
        this.loanTracker.killLoansForLocal(instr.place.local);
        break;
      }
      case "Call": {
        // The function and argument operands are read; the destination
        // is written.
        this.validateOperandRead(instr.func, span);
        for (const arg of instr.args) {
          this.validateOperandRead(arg, span);
        }
        this.loanTracker.validateWrite(instr.dest, span);
        // Spec §7.3.3 / audit §2.7: loop-iteration borrows must not
        // escape into call arguments that can store them.
        const argLocals: LocalId[] = [];
        for (const arg of instr.args) {
          if (arg.kind === "Use" && arg.place.projections.length === 0) {
            argLocals.push(arg.place.local);
          }
        }
        // Method calls lower with the receiver as args[0].
        this.loanTracker.validateLoopScopedCallArgs(argLocals, argLocals.length > 0, span);
        break;
      }
      case "Goto":
      case "Branch":
      case "Return":
      case "Suspend":
        // Terminators: no place access validation required (the
        // condition operand of Branch is a read, validated below).
        if (instr.kind === "Branch") {
          this.validateOperandRead(instr.cond, span);
        }
        if (instr.kind === "Return") {
          this.validateOperandRead(instr.value, span);
          // Spec §9.7.4 / audit §2.12: reject returning a ref to a
          // frame-local place.
          if (instr.value.kind === "Use" && instr.value.place.projections.length === 0) {
            this.loanTracker.validateReturnLocalRef(instr.value.place.local, span);
          }
        }
        break;
    }
  }

  /**
   * Validate the read accesses in an `Rvalue`.
   *
   * @param rvalue   - The rvalue.
   * @param blockId  - The containing block's ID.
   * @param instrIdx - The instruction's index in the block.
   */
  private validateRvalueReads(
    rvalue: import("../mir/MirNodes").Rvalue,
    blockId: number,
    instrIdx: number,
    span: SourceSpan,
  ): void {
    void blockId;
    void instrIdx;
    switch (rvalue.kind) {
      case "Use":
        this.validateOperandRead(rvalue.operand, span);
        break;
      case "BinOp":
        this.validateOperandRead(rvalue.lhs, span);
        this.validateOperandRead(rvalue.rhs, span);
        break;
      case "UnaryOp":
        this.validateOperandRead(rvalue.operand, span);
        break;
      case "Cast":
        this.validateOperandRead(rvalue.operand, span);
        break;
      case "Ref":
        // A `Ref` rvalue reads the referenced place and issues a new
        // loan (handled by the Borrow instruction's case).
        this.loanTracker.validateRead(rvalue.place, span);
        break;
      case "Ptr":
        this.loanTracker.validateRead(rvalue.place, span);
        break;
      case "Len":
        this.validateOperandRead(rvalue.operand, span);
        break;
      case "Discriminant":
        this.validateOperandRead(rvalue.operand, span);
        break;
      case "Aggregate":
        for (const field of rvalue.fields) {
          this.validateOperandRead(field, span);
        }
        break;
      case "Repeat":
        this.validateOperandRead(rvalue.operand, span);
        break;
      case "Null":
        // No operand to validate.
        break;
    }
  }

  /**
   * Validate the read access in an `Operand`.
   *
   * @param operand - The operand.
   */
  private validateOperandRead(operand: Operand, span: SourceSpan): void {
    if (operand.kind === "Use") {
      this.loanTracker.validateRead(operand.place, span);
    }
  }
}

/**
 * A synthetic "no-span" sentinel for borrow-check validations that
 * originate from MIR instructions (which do not carry source spans).
 *
 * The actual source spans are attached to the originating AST nodes
 * by the {@link BorrowChecker} when it walks the CFG.
 */
const NO_VALIDATE_SPAN: SourceSpan = SYNTHETIC_SPAN;
