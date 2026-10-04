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

import type {
  MirBody,
  BasicBlock,
  MirInstr,
  Operand,
  Place,
  LocalId,
  BlockId,
} from "../mir/MirNodes";
import type { TypeId } from "../common/Types";
import type { LoanTracker, LoanId } from "./LoanTracker";
import { SYNTHETIC_SPAN, isSyntheticSpan, type SourceSpan } from "../common/Span";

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
 * Canonical string key for a place's projection path (§5.2 move-state
 * facts). The local id plus a projection-kind/index encoding; the key
 * is built so that a strict string prefix of the projection segments
 * corresponds exactly to "is an ancestor place of" (§5.2 Partial
 * Moves: moving `x.f` invalidates whole-object uses of `x`, while
 * `x.g` stays valid).
 *
 * @param place - The place.
 * @returns The canonical key.
 */
export function placeKey(place: Place): string {
  const segments: string[] = [`${place.local}`];
  for (const p of place.projections) {
    switch (p.kind) {
      case "Field":
        segments.push(`F${p.index}`);
        break;
      case "Deref":
        segments.push("D");
        break;
      case "Index":
        segments.push("I");
        break;
      case "Subslice":
        segments.push("S");
        break;
      case "Downcast":
        segments.push(`V${p.variantIndex}`);
        break;
    }
  }
  return segments.join("/");
}

/**
 * Whether two place keys overlap in the §5.2 sense: they root at the
 * same local AND one projection path is a prefix of the other (one
 * place is the other or an ancestor of it). An access to either place
 * invalidates or observes the other.
 *
 * @param a - The first key.
 * @param b - The second key.
 * @returns `true` when the places overlap.
 */
export function placeKeysOverlap(a: string, b: string): boolean {
  if (a === b) {
    return true;
  }
  return a.startsWith(`${b}/`) || b.startsWith(`${a}/`);
}

/**
 * The type providers the §5.2 move/drop analysis walks consume (wired
 * by the {@link BorrowChecker} from the {@link CfgBuilder}, which owns
 * the operand/place-type and Copy-conformance facts).
 */
export interface MoveAnalysisTypeProviders {
  /** The §5.2 operand-type query. */
  readonly typeOfOperand: (operand: Operand) => TypeId | undefined;
  /**
   * The §5.2 place-type query (the place's own type — locals plus
   * field/index/deref projections); `undefined` when unresolvable.
   */
  readonly typeOfPlace?: (place: Place) => TypeId | undefined;
  /** The §5.2 Copy-conformance query. */
  readonly isCopyType: (typeId: TypeId) => boolean;
  /** The unmanaged-place query (raw-pointer pointees, dynamic storage). */
  readonly placeIsUnmanaged: (place: Place) => boolean;
  /**
   * The drop-glue query (§9.7.5): whether the type — or any
   * field, recursively — owns a finalizer. Gates the drop-time
   * implicit-loan check: a glue-free drop destroys no observed
   * storage, so a live loan at such a drop is not a conflict (Spec
   * §9.7.5 scopes the implicit drop-time loan to finalizer types).
   * Unwired providers keep the conflict check armed for every drop
   * (fail-closed); the CfgBuilder wires it for main bodies and the
   * closure/async site metadata wires it for nested bodies, so every
   * validating walk in the pipeline answers it.
   */
  readonly hasDropGlue?: (typeId: TypeId) => boolean;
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
  /**
   * Cross-block reference-alias facts (§9.7.4 origin linking).
   *
   * `aliasIn[B][local]` = loans whose holding local was COPIED into
   * `local` on some path to B (`Copy`/`Assign(Use)` of a reference
   * value). A returned reference produced by a §9.7.4 boundary loan is
   * held by the call's destination temp and flows into the caller's
   * binding through such copies — usually across blocks — so the
   * loan-liveness use sets must consult these facts to keep the loan
   * live for as long as the returned reference is used.
   */
  private readonly aliasIn: Map<number, Map<number, Set<number>>> = new Map();
  private readonly aliasOut: Map<number, Map<number, Set<number>>> = new Map();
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
   * Type providers for the §5.2 move-state analysis (wired by the
   * {@link BorrowChecker} from the {@link CfgBuilder}, which owns the
   * operand-type and Copy-conformance facts).
   */
  private moveTypeProviders: MoveAnalysisTypeProviders | null = null;
  /**
   * Per-block `moved_in` facts for the §5.2 move-state analysis: place
   * keys (see {@link placeKey}) possibly moved-out on ANY path entering
   * the block, mapped to the place that was moved out (for diagnostics).
   * Union join — §5.2 Static Drop Analysis rejects accesses on the
   * unified path of a conditional move "unless the move is perfectly
   * symmetric across all branches".
   */
  private readonly movedIn: Map<number, Map<string, Place>> = new Map();
  private readonly movedOut: Map<number, Map<string, Place>> = new Map();
  /**
   * Per-block facts for places moved on EVERY path entering the block
   * (intersection join). Spec §5.2: a binding's scope-exit finalizer is
   * a static fact. A place that is moved on every incoming path needs
   * no drop. A place moved on only some paths is an asymmetric move.
   */
  private readonly mustMovedIn: Map<number, Map<string, Place>> = new Map();
  private readonly mustMovedOut: Map<number, Map<string, Place>> = new Map();
  /**
   * Source span of the move that established each maybe-moved fact, so
   * an asymmetric scope-exit drop is reported at the move rather than
   * at the compiler-generated drop.
   */
  private readonly moveSpanIn: Map<number, Map<string, SourceSpan>> = new Map();
  private readonly moveSpanOut: Map<number, Map<string, SourceSpan>> = new Map();
  /**
   * Span map being updated by the current transfer or validation walk.
   * `null` outside those walks.
   */
  private activeMoveSpans: Map<string, SourceSpan> | null = null;
  /**
   * Definitely-moved facts being advanced in lockstep with the maybe
   * facts during the validation walk. `null` during the fixpoint
   * transfers, which pass the map under analysis as `state` directly.
   */
  private validationMustState: Map<string, Place> | null = null;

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
   * Wire the type providers used by the §5.2 move-state analysis.
   *
   * Without providers the analysis still validates explicit `Move`
   * instructions but cannot classify `Call` arguments / `Return`
   * values as moves (it does not know their types).
   *
   * @param providers - Operand-type and Copy-conformance queries.
   */
  public setMoveTypeProviders(providers: MoveAnalysisTypeProviders): void {
    this.moveTypeProviders = providers;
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
    // Step 1a: successor lists (needed by both the alias dataflow and
    // the predecessor computation).
    for (const block of this.body.blocks) {
      this.successors.set(block.id, this.computeSuccessors(block));
      this.liveIn.set(block.id, new Set());
      this.liveOut.set(block.id, new Set());
    }
    // Step 1b: forward alias dataflow (§9.7.4 origin linking). The
    // def/use/kill sets below depend on these facts (a cross-block read
    // of a reference copy keeps the copied loan live), so they are
    // solved before Step 1c. Requires the successor lists from Step
    // 1a.
    this.analyzeAliases();
    // Step 1c: compute def/use/kill for each block (alias-aware).
    for (const block of this.body.blocks) {
      const sets: {
        readonly def: Set<number>;
        readonly use: Set<number>;
        readonly kill: Set<number>;
      } = this.computeDefUseKill(block);
      this.defSets.set(block.id, sets.def);
      this.useSets.set(block.id, sets.use);
      this.killSets.set(block.id, sets.kill);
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
  /**
   * Forward dataflow for cross-block reference aliases.
   *
   * `Copy`/`Assign(Use)` of a reference value makes the destination
   * local a co-holder of every loan the source local holds (§9.7 NLL:
   * the loan is live while ANY alias of the reference is used). The
   * facts flow forward through the CFG to a fixed point; the per-block
   * use/kill sets and the per-instruction liveness walk consult them so
   * a §9.7.4 boundary loan (held by the call's destination temp) stays
   * live across the copies that carry the returned reference into the
   * caller's binding.
   */
  private analyzeAliases(): void {
    this.aliasIn.clear();
    this.aliasOut.clear();
    for (const block of this.body.blocks) {
      this.aliasIn.set(block.id, new Map());
      this.aliasOut.set(block.id, new Map());
    }
    let changed: boolean = true;
    let iterations: number = 0;
    const maxIterations: number = this.body.blocks.length * 4 + 16;
    while (changed && iterations < maxIterations) {
      changed = false;
      iterations += 1;
      for (const block of this.body.blocks) {
        // in[B] = union of out[pred] (per-local union).
        const inMap: Map<number, Set<number>> = new Map();
        const preds: number[] = [];
        for (const [succId, succPreds] of this.successors) {
          if (succPreds.includes(block.id)) {
            preds.push(succId);
          }
        }
        for (const pred of preds) {
          const out: Map<number, Set<number>> | undefined = this.aliasOut.get(pred);
          if (out === undefined) {
            continue;
          }
          for (const [local, loans] of out) {
            let cur: Set<number> | undefined = inMap.get(local);
            if (cur === undefined) {
              cur = new Set();
              inMap.set(local, cur);
            }
            for (const loanId of loans) {
              cur.add(loanId);
            }
          }
        }
        // Transfer: scan the block forward from the in-facts.
        const cur: Map<number, Set<number>> = new Map();
        for (const [local, loans] of inMap) {
          cur.set(local, new Set(loans));
        }
        this.applyAliasTransfers(block, cur);
        const oldOut: Map<number, Set<number>> | undefined = this.aliasOut.get(block.id);
        if (!this.aliasMapsEqual(oldOut ?? new Map<number, Set<number>>(), cur)) {
          this.aliasOut.set(block.id, cur);
          changed = true;
        }
        this.aliasIn.set(block.id, inMap);
      }
    }
  }

  /**
   * Apply one block's alias transfers to `cur` (mutated in place).
   *
   * @param block - The block to scan.
   * @param cur   - The alias facts (local → held loan ids) at block
   *                entry, updated in place through the block.
   */
  private applyAliasTransfers(block: BasicBlock, cur: Map<number, Set<number>>): void {
    const holdingsOf = (local: number): Set<number> => {
      const result: Set<number> = new Set();
      for (const loanId of this.loanTracker.loansForHoldingLocal(local)) {
        result.add(loanId);
      }
      const aliasLoans: Set<number> | undefined = cur.get(local);
      if (aliasLoans !== undefined) {
        for (const loanId of aliasLoans) {
          result.add(loanId);
        }
      }
      return result;
    };
    for (const instr of block.instructions) {
      if (instr.kind === "Call") {
        // §9.7.4 boundary origin links: the destination co-holds the
        // depends arguments' loans on EVERY path through the call, so
        // the facts flow out of the block with the destination.
        const coHeld: readonly LoanId[] = this.loanTracker.boundaryCoHoldsFor(instr.dest.local);
        if (coHeld.length > 0) {
          let destAliases: Set<number> | undefined = cur.get(instr.dest.local);
          if (destAliases === undefined) {
            destAliases = new Set();
            cur.set(instr.dest.local, destAliases);
          }
          for (const id of coHeld) {
            destAliases.add(id);
          }
        }
        continue;
      }
      if (instr.kind === "Copy") {
        if (instr.src.projections.length === 0) {
          const holdings: Set<number> = holdingsOf(instr.src.local);
          if (holdings.size > 0) {
            cur.set(instr.dest.local, new Set(holdings));
          } else {
            cur.delete(instr.dest.local);
          }
        }
      } else if (instr.kind === "Assign" && instr.place.projections.length === 0) {
        if (instr.rvalue.kind === "Use" && instr.rvalue.operand.kind === "Use") {
          const srcLocal: number = instr.rvalue.operand.place.local;
          const holdings: Set<number> = holdingsOf(srcLocal);
          if (holdings.size > 0) {
            cur.set(instr.place.local, new Set(holdings));
          } else {
            cur.delete(instr.place.local);
          }
        } else {
          // Any other rvalue constructs a fresh value: the destination's
          // previous alias holdings die with the redefinition.
          cur.delete(instr.place.local);
        }
      }
      // Call destinations hold their own loans directly (holdingLocal =
      // dest), so no alias entry is needed; Borrow destinations
      // likewise hold only their own issued loans.
    }
  }

  /**
   * Whether two alias maps contain identical facts.
   *
   * @param a - First map.
   * @param b - Second map.
   * @returns `true` when equal.
   */
  private aliasMapsEqual(a: Map<number, Set<number>>, b: Map<number, Set<number>>): boolean {
    if (a.size !== b.size) {
      return false;
    }
    for (const [local, loans] of a) {
      const other: Set<number> | undefined = b.get(local);
      if (other === undefined || other.size !== loans.size) {
        return false;
      }
      for (const loanId of loans) {
        if (!other.has(loanId)) {
          return false;
        }
      }
    }
    return true;
  }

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
    // Seed the alias map from the block's in-facts (§9.7.4): reads of
    // locals that hold COPIES of a reference keep the copied loan live
    // at the block level too. The map is extended in-block by
    // Copy/Assign(Use) transfers as the scan proceeds.
    const seededAliases: Map<number, Set<number>> = new Map();
    const aliasInFacts: Map<number, Set<number>> | undefined = this.aliasIn.get(block.id);
    if (aliasInFacts !== undefined) {
      for (const [local, loans] of aliasInFacts) {
        seededAliases.set(local, new Set(loans));
      }
    }
    this.loanAliases = seededAliases;
    const holdingsOf = (local: number): Set<number> => {
      const result: Set<number> = new Set();
      for (const loanId of this.loanTracker.loansForHoldingLocal(local)) {
        result.add(loanId);
      }
      const aliasLoans: ReadonlySet<number> | undefined = seededAliases.get(local);
      if (aliasLoans !== undefined) {
        for (const loanId of aliasLoans) {
          result.add(loanId);
        }
      }
      return result;
    };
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
          // Borrowing a place READS it: loans held by the borrowed
          // local (the local is a reference whose loan must extend —
          // e.g. formatting machinery borrowing the local that holds a
          // §9.7.4 boundary-returned reference) belong in this block's
          // `use` set. For plain-data borrows the place holds no loans
          // and this is a no-op.
          this.addUseFromPlace(instr.place, use, definedSoFar);
          break;
        }
        case "Drop": {
          // Spec §9.7.5: a Drop does NOT kill the loans rooted at the
          // dropped local — loan regions are use-driven (§9.7.2), so a
          // loan whose holder had its last use before the drop is
          // already dead here, and a loan still live at the drop is a
          // §9.7.5 conflict that the forward walk reports (the previous
          // block-level kill silently erased that conflict, accepting
          // dangling-after-finalize programs and destabilizing the
          // §12.6 suspend-scan loan sets whenever drop placement is
          // refined). Loans HELD by the dropped reference
          // local are likewise not killed: co-held §9.7.4 aliases may
          // outlive this drop, and a sole-held loan never reaches
          // `liveOut` anyway.
          break;
        }
        case "Move": {
          // The source local's value MOVES to the destination: the loan
          // holdings transfer with it (and any §9.7.4 alias co-holders
          // keep the loan alive regardless), so a block-level kill of
          // the held loans would be unsound for the same reason as the
          // Drop case above. The per-instruction liveness walk keeps
          // the loans live up to the move (the move reads the value).
          break;
        }
        case "Assign": {
          // The rvalue's operands are read. If any operand reads a
          // place whose base local is a holdingLocal, the corresponding
          // loans are used in this block — BUT only if they were not
          // issued earlier in this same block (use-before-def).
          this.addUseFromRvalue(instr.rvalue, use, definedSoFar);
          // Projected destinations (`*ref`, `ref.field`) also use the
          // holding local (Spec §9.7 NLL).
          if (instr.place.projections.length > 0) {
            this.addUseFromPlace(instr.place, use, definedSoFar);
          }
          // Alias transfer for whole-local reference copies.
          if (
            instr.place.projections.length === 0 &&
            instr.rvalue.kind === "Use" &&
            instr.rvalue.operand.kind === "Use"
          ) {
            const srcLocal: number = instr.rvalue.operand.place.local;
            const holdings: Set<number> = holdingsOf(srcLocal);
            if (holdings.size > 0) {
              seededAliases.set(instr.place.local, new Set(holdings));
            } else {
              seededAliases.delete(instr.place.local);
            }
          } else if (instr.place.projections.length === 0) {
            // Other rvalues construct fresh values: the destination's
            // previous alias holdings die with the redefinition.
            seededAliases.delete(instr.place.local);
          }
          break;
        }
        case "Copy": {
          this.addUseFromPlace(instr.src, use, definedSoFar);
          // Alias transfer: the destination co-holds the source's loans
          // (§9.7.4 origin linking).
          if (instr.src.projections.length === 0) {
            const holdings: Set<number> = holdingsOf(instr.src.local);
            if (holdings.size > 0) {
              seededAliases.set(instr.dest.local, new Set(holdings));
            } else {
              seededAliases.delete(instr.dest.local);
            }
          }
          break;
        }
        case "Call": {
          this.addUseFromOperand(instr.func, use, definedSoFar);
          for (const arg of instr.args) {
            this.addUseFromOperand(arg, use, definedSoFar);
          }
          // §9.7.4 boundary loans are ISSUED at the call (held by the
          // call's destination local). They do not exist at the block's
          // entry and must be recorded in `def[B]` — exactly like the
          // Borrow-issued loans above — otherwise they flow backward
          // through `live_in[B]` into predecessor blocks (e.g. a loop
          // header) and produce false conflicts on the depends
          // arguments at points before the call ever executed.
          const boundaryLoans: readonly number[] = this.loanTracker.loansIssuedAt(block.id, i);
          for (const loanId of boundaryLoans) {
            def.add(loanId);
            definedSoFar.add(loanId);
          }
          // Boundary origin links: the destination co-holds the depends
          // arguments' loans (§9.7.4 item 3) — subsequent reads of the
          // destination in this block keep those loans live at the
          // block level too.
          const coHeld: readonly LoanId[] = this.loanTracker.boundaryCoHoldsFor(instr.dest.local);
          if (coHeld.length > 0) {
            seededAliases.set(instr.dest.local, new Set(coHeld));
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
    this.loanAliases = null;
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
      // Seed the alias map from the block's cross-block in-facts
      // (§9.7.4): locals that hold COPIES of a reference entering this
      // block keep the copied loan live for uses within it.
      const aliasInFacts: Map<number, Set<number>> | undefined = this.aliasIn.get(block.id);
      if (aliasInFacts !== undefined && aliasInFacts.size > 0) {
        const seeded: Map<number, Set<number>> = new Map();
        for (const [local, loans] of aliasInFacts) {
          seeded.set(local, new Set(loans));
        }
        this.loanAliases = seeded;
      }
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
   * §5.2 Move Rules enforcement: forward move-state dataflow plus the
   * per-instruction validation walk over the possibly-moved facts.
   *
   * Phase 1 computes `movedIn[B]` / `movedOut[B]` to a fixed point.
   * The join is UNION ("possibly moved"): per §5.2 Static Drop
   * Analysis, "the compiler natively rejects moves inside conditional
   * branches if the object is dropped or accessed afterwards on a unified
   * control-flow path, unless the move is perfectly symmetric across
   * all branches". Facts are place-keyed (whole locals AND projected
   * places, per §5.2 Partial Moves: moving a field invalidates the
   * whole parent for full-object usage while independent fields remain
   * usable). Re-initialization of an overlapping place clears the
   * moved facts it covers.
   *
   * Phase 2 re-walks each block from its `movedIn` fact, validating
   * every read / write / borrow / drop of a place that overlaps a
   * moved fact (E0704, via {@link LoanTracker.reportUseOfMovedValue})
   * and registering the moves the instruction performs:
   *  - `Move{src}`: the §5.2 move (explicit `move x` syntax or the
   *    implicit non-Copy transfer emitted by `emitCopyOrAssign`).
   *  - `Call` / `Return`: a `Use` operand of non-Copy type is a
   *    by-value ownership transfer (requires the type providers).
   *
   * Diagnostics are emitted only during Phase 2 (the fixpoint pass is
   * pure) so no duplicate reports are produced.
   */
  public walkMoveState(): void {
    if (this.successors.size === 0) {
      // analyze() has not run; without CFG edges the dataflow is
      // meaningless. The borrow checker always calls analyze() first.
      return;
    }
    // ---- Phase 1: forward fixed point (pure transfer). ----
    this.movedIn.clear();
    this.movedOut.clear();
    for (const block of this.body.blocks) {
      this.movedIn.set(block.id, new Map());
      this.movedOut.set(block.id, new Map());
    }
    let changed: boolean = true;
    let iterations: number = 0;
    const maxIterations: number = this.body.blocks.length * 4 + 16;
    while (changed && iterations < maxIterations) {
      changed = false;
      iterations += 1;
      for (const block of this.body.blocks) {
        // in[B] = union of out[pred] over all predecessors.
        const inFacts: Map<string, Place> = new Map();
        const spanIn: Map<string, SourceSpan> = new Map();
        const preds: readonly number[] | undefined = this.predecessors.get(block.id);
        if (preds !== undefined) {
          for (const pred of preds) {
            const out: Map<string, Place> | undefined = this.movedOut.get(pred);
            if (out === undefined) {
              continue;
            }
            for (const [key, place] of out) {
              inFacts.set(key, place);
            }
            const predSpans: Map<string, SourceSpan> | undefined = this.moveSpanOut.get(pred);
            if (predSpans !== undefined) {
              for (const [key, moveSpan] of predSpans) {
                const prev: SourceSpan | undefined = spanIn.get(key);
                if (prev === undefined || isSyntheticSpan(prev)) {
                  spanIn.set(key, moveSpan);
                }
              }
            }
          }
        }
        const inPrev: Map<string, Place> | undefined = this.movedIn.get(block.id);
        if (inPrev !== undefined && this.movedMapsEqual(inPrev, inFacts)) {
          this.movedIn.set(block.id, inFacts);
          this.moveSpanIn.set(block.id, spanIn);
          const outFacts: Map<string, Place> = this.transferBlockMoves(block, inFacts, spanIn);
          const outPrev: Map<string, Place> | undefined = this.movedOut.get(block.id);
          if (outPrev === undefined || !this.movedMapsEqual(outPrev, outFacts)) {
            this.movedOut.set(block.id, outFacts);
            changed = true;
          }
          continue;
        }
        this.movedIn.set(block.id, inFacts);
        this.moveSpanIn.set(block.id, spanIn);
        const outFacts: Map<string, Place> = this.transferBlockMoves(block, inFacts, spanIn);
        this.movedOut.set(block.id, outFacts);
        changed = true;
      }
    }
    this.computeMustMoved();
    // ---- Phase 2: validation walk with the solved in-facts. ----
    for (const block of this.body.blocks) {
      const inFacts: Map<string, Place> | undefined = this.movedIn.get(block.id);
      const state: Map<string, Place> =
        inFacts !== undefined ? new Map(inFacts) : new Map<string, Place>();
      const mustIn: Map<string, Place> | undefined = this.mustMovedIn.get(block.id);
      this.validationMustState = mustIn !== undefined ? new Map(mustIn) : new Map<string, Place>();
      const spanIn: Map<string, SourceSpan> | undefined = this.moveSpanIn.get(block.id);
      this.activeMoveSpans = spanIn !== undefined ? new Map(spanIn) : new Map();
      for (const instr of block.instructions) {
        this.applyMoveStateInstr(instr, state);
      }
      this.validationMustState = null;
      this.activeMoveSpans = null;
    }
  }

  /**
   * Definitely-moved facts (intersection of predecessors).
   *
   * A place is definitely moved at a block entry only when every
   * predecessor's out-set contains it. The entry block, which has no
   * predecessors, starts empty. The transfer function is the same
   * gen/kill as the maybe-moved analysis.
   */
  private computeMustMoved(): void {
    this.mustMovedIn.clear();
    this.mustMovedOut.clear();
    this.validationMustState = null;
    this.activeMoveSpans = null;
    const computedOut: Set<number> = new Set();
    let changed: boolean = true;
    let iterations: number = 0;
    const maxIterations: number = this.body.blocks.length * 4 + 16;
    while (changed && iterations < maxIterations) {
      changed = false;
      iterations += 1;
      for (const block of this.body.blocks) {
        const preds: readonly number[] = this.predecessors.get(block.id) ?? [];
        const readyPreds: number[] = preds.filter((pred: number): boolean => computedOut.has(pred));
        if (preds.length > 0 && readyPreds.length === 0) {
          continue;
        }
        let inFacts: Map<string, Place>;
        if (readyPreds.length === 0) {
          inFacts = new Map<string, Place>();
        } else {
          inFacts = new Map<string, Place>(
            this.mustMovedOut.get(readyPreds[0]!) ?? new Map<string, Place>(),
          );
          for (let i: number = 1; i < readyPreds.length; i++) {
            const predOut: Map<string, Place> =
              this.mustMovedOut.get(readyPreds[i]!) ?? new Map<string, Place>();
            for (const key of [...inFacts.keys()]) {
              if (!predOut.has(key)) {
                inFacts.delete(key);
              }
            }
          }
        }
        const inPrev: Map<string, Place> | undefined = this.mustMovedIn.get(block.id);
        const outFacts: Map<string, Place> = this.transferBlockMoves(block, inFacts, new Map());
        const outPrev: Map<string, Place> | undefined = this.mustMovedOut.get(block.id);
        const sameIn: boolean =
          inPrev !== undefined &&
          this.movedMapsEqual(inPrev, inFacts) &&
          readyPreds.length === preds.length;
        const sameOut: boolean = outPrev !== undefined && this.movedMapsEqual(outPrev, outFacts);
        this.mustMovedIn.set(block.id, inFacts);
        this.mustMovedOut.set(block.id, outFacts);
        computedOut.add(block.id);
        if (!sameIn || !sameOut || readyPreds.length !== preds.length) {
          changed = true;
        }
      }
    }
  }

  /**
   * Pure block transfer for the move-state fixpoint: apply each
   * instruction's move gen/kill to a copy of the in-facts and return
   * the out-facts. No validation, no diagnostics.
   *
   * @param block  - The block whose instructions to apply.
   * @param inFacts - The moved facts entering the block.
   * @returns The moved facts leaving the block.
   */
  private transferBlockMoves(
    block: BasicBlock,
    inFacts: Map<string, Place>,
    spanIn: Map<string, SourceSpan>,
  ): Map<string, Place> {
    const state: Map<string, Place> = new Map(inFacts);
    const spans: Map<string, SourceSpan> = new Map(spanIn);
    const savedSpans: Map<string, SourceSpan> | null = this.activeMoveSpans;
    const savedMust: Map<string, Place> | null = this.validationMustState;
    this.activeMoveSpans = spans;
    this.validationMustState = null;
    for (const instr of block.instructions) {
      this.applyMoveStateInstr(instr, state, false);
    }
    this.moveSpanOut.set(block.id, spans);
    this.activeMoveSpans = savedSpans;
    this.validationMustState = savedMust;
    return state;
  }

  /**
   * Apply one instruction's §5.2 move semantics to the running state.
   *
   * @param instr    - The instruction.
   * @param state    - The running moved-facts map (mutated).
   * @param validate - When `true` (Phase 2), overlapping accesses are
   *   reported via {@link LoanTracker.reportUseOfMovedValue}. The
   *   fixpoint pass (Phase 1) runs with `false`.
   */
  /**
   * The solved moved-in facts for a block (§5.2 union join — "possibly
   * moved on some path reaching the block's entry").
   *
   * @param block - The block id.
   * @returns The fact map (possibly empty; never `undefined` after
   *          {@link walkMoveState}).
   */
  public movedInOf(block: BlockId): Map<string, Place> {
    return this.movedIn.get(block) ?? new Map<string, Place>();
  }

  /**
   * Places moved on every path entering `block` (Spec §5.2).
   *
   * Empty when {@link walkMoveState} has not run, or when no place is
   * moved on all incoming paths.
   *
   * @param block - The block id.
   * @returns The definitely-moved fact map.
   */
  public mustMovedInOf(block: BlockId): Map<string, Place> {
    return this.mustMovedIn.get(block) ?? new Map<string, Place>();
  }

  /**
   * Advance a move-state map across one instruction WITHOUT validating
   * (no E0704 diagnostics) — the §5.2 fact-transform semantics exactly
   * as {@link walkMoveState}'s walks apply them.
   *
   * Exposed for the drop elaborator: the pass replays the
   * per-instruction transforms over its own fixpoint facts so drop
   * placement and the borrow check share ONE move-state model instead
   * of two diverging implementations.
   *
   * @param instr - The instruction.
   * @param state - The mutable move-state map (place keys → moved places).
   */
  public advanceMoveState(instr: MirInstr, state: Map<string, Place>): void {
    this.applyMoveStateInstr(instr, state, false);
  }

  private applyMoveStateInstr(
    instr: MirInstr,
    state: Map<string, Place>,
    validate: boolean = true,
  ): void {
    const span: SourceSpan = instr.span ?? SYNTHETIC_SPAN;
    switch (instr.kind) {
      case "Move": {
        // §5.2: the move is itself a use of the source place.
        // A place reached through a RAW-POINTER deref is unmanaged
        // storage (Spec §5.2 governs BINDINGS; a `ptr T` pointee is
        // re-created outside this body — e.g. the executor's result
        // slot re-polled through `*val_ptr` — and the async state
        // machine's resume edges would otherwise cycle the moved fact
        // into the move's own site).
        if (!this.placeIsUntracked(instr.src)) {
          const moved: Place | undefined = this.findMovedCovering(state, instr.src);
          if (validate && moved !== undefined) {
            this.loanTracker.reportUseOfMovedValue(instr.src, moved, span);
          }
          this.noteMoved(state, placeKey(instr.src), instr.src, span);
        }
        // The destination binding is re-initialized by the move.
        this.killMovedOverlapping(state, instr.dest);
        break;
      }
      case "Copy": {
        // The source is READ (a copy leaves it live); the destination
        // is re-initialized.
        const movedSrc: Place | undefined = this.findMovedCovering(state, instr.src);
        if (validate && movedSrc !== undefined) {
          this.loanTracker.reportUseOfMovedValue(instr.src, movedSrc, span);
        }
        this.killMovedOverlapping(state, instr.dest);
        break;
      }
      case "Assign": {
        this.applyMoveStateRvalueRead(instr.rvalue, state, validate, span);
        // The destination is re-initialized (Assign rvalues are
        // initializations: aggregates, call results, non-place
        // operands — the §5.2 non-Copy transfers are `Move`
        // instructions emitted by CfgBuilder.emitCopyOrAssign).
        this.killMovedOverlapping(state, instr.place);
        break;
      }
      case "Borrow": {
        // Taking a reference reads the place.
        const moved: Place | undefined = this.findMovedCovering(state, instr.place);
        if (validate && moved !== undefined) {
          this.loanTracker.reportUseOfMovedValue(instr.place, moved, span);
        }
        break;
      }
      case "Drop": {
        // Spec §5.2: a drop of a moved binding is a use of moved
        // storage. A scope-exit drop is compiler-generated (synthetic
        // span) but it is still that use when the move was not
        // symmetric. A place moved on EVERY path needs no finalizer —
        // the elaborator deletes that drop — and is not reported.
        // A place moved on only some paths cannot be finalized
        // statically, so the move is rejected at the move's span.
        // There is no runtime drop flag.
        if (!this.placeIsUntracked(instr.place)) {
          const moved: Place | undefined = this.findMovedCovering(state, instr.place);
          if (validate && moved !== undefined && this.dropOwnsGlue(instr.place)) {
            const dropKey: string = placeKey(instr.place);
            const movedKey: string = placeKey(moved);
            const wholeMoved: boolean = movedKey === dropKey || dropKey.startsWith(`${movedKey}/`);
            const mustMoved: Place | undefined =
              this.validationMustState !== null
                ? this.findMovedCovering(this.validationMustState, instr.place)
                : undefined;
            const mustWhole: boolean =
              mustMoved !== undefined &&
              (placeKey(mustMoved) === dropKey || dropKey.startsWith(`${placeKey(mustMoved)}/`));
            if (wholeMoved && !mustWhole) {
              const origin: SourceSpan | undefined = this.activeMoveSpans?.get(movedKey);
              const reportSpan: SourceSpan =
                origin !== undefined && !isSyntheticSpan(origin) ? origin : span;
              this.loanTracker.reportUseOfMovedValue(instr.place, moved, reportSpan);
            } else if (!wholeMoved && !(instr.span === undefined || isSyntheticSpan(instr.span))) {
              this.loanTracker.reportUseOfMovedValue(instr.place, moved, span);
            }
          }
        }
        break;
      }
      case "Call": {
        if (instr.func.kind === "Use") {
          const movedFunc: Place | undefined = this.findMovedCovering(state, instr.func.place);
          if (validate && movedFunc !== undefined) {
            this.loanTracker.reportUseOfMovedValue(instr.func.place, movedFunc, span);
          }
        }
        for (const arg of instr.args) {
          // The argument is READ here. The §5.2 move of a by-value
          // non-Copy argument is recorded by the `Move` instruction the
          // CfgBuilder emits when it materializes the argument
          // (`materializeByValueArgMoves`) — the analysis never guesses
          // moves from argument types, because borrow-like callees
          // (`addr`) and `ref`/`mut` receivers take non-Copy operands
          // WITHOUT consuming them.
          if (arg.kind === "Use" && !this.placeIsUntracked(arg.place)) {
            const moved: Place | undefined = this.findMovedCovering(state, arg.place);
            if (validate && moved !== undefined) {
              this.loanTracker.reportUseOfMovedValue(arg.place, moved, span);
            }
          }
        }
        // The call's destination is re-initialized.
        this.killMovedOverlapping(state, instr.dest);
        break;
      }
      case "Return": {
        if (instr.value.kind === "Use" && !this.placeIsUntracked(instr.value.place)) {
          const moved: Place | undefined = this.findMovedCovering(state, instr.value.place);
          if (validate && moved !== undefined) {
            this.loanTracker.reportUseOfMovedValue(instr.value.place, moved, span);
          }
          // No move GEN here: nothing executes after a Return in the
          // block, and the CfgBuilder's return-path drop elision already
          // expresses the ownership transfer.
        }
        break;
      }
      case "Branch": {
        if (instr.cond.kind === "Use") {
          const moved: Place | undefined = this.findMovedCovering(state, instr.cond.place);
          if (validate && moved !== undefined) {
            this.loanTracker.reportUseOfMovedValue(instr.cond.place, moved, span);
          }
        }
        break;
      }
      case "Goto":
      case "Suspend":
        break;
    }
  }

  /**
   * Apply the §5.2 read checks for an rvalue's operands: every `Use`
   * operand is a read of its place, and `Ref`/`Ptr` rvalues read the
   * referenced place. Operator/cast operands of non-Copy places cannot
   * occur in accepted programs (operators require primitives), but the
   * read validation is type-agnostic and stays sound for every shape.
   */
  private applyMoveStateRvalueRead(
    rvalue: import("../mir/MirNodes").Rvalue,
    state: Map<string, Place>,
    validate: boolean,
    span: SourceSpan,
  ): void {
    const checkOperand: (operand: Operand) => void = (operand: Operand): void => {
      if (operand.kind !== "Use") {
        return;
      }
      const moved: Place | undefined = this.findMovedCovering(state, operand.place);
      if (validate && moved !== undefined) {
        this.loanTracker.reportUseOfMovedValue(operand.place, moved, span);
      }
    };
    switch (rvalue.kind) {
      case "Use":
        checkOperand(rvalue.operand);
        break;
      case "BinOp":
        checkOperand(rvalue.lhs);
        checkOperand(rvalue.rhs);
        break;
      case "UnaryOp":
        checkOperand(rvalue.operand);
        break;
      case "Cast":
        checkOperand(rvalue.operand);
        break;
      case "Len":
        checkOperand(rvalue.operand);
        break;
      case "Discriminant":
        checkOperand(rvalue.operand);
        break;
      case "Aggregate":
        for (const field of rvalue.fields) {
          checkOperand(field);
        }
        break;
      case "Repeat":
        checkOperand(rvalue.operand);
        break;
      case "Ref": {
        const moved: Place | undefined = this.findMovedCovering(state, rvalue.place);
        if (validate && moved !== undefined) {
          this.loanTracker.reportUseOfMovedValue(rvalue.place, moved, span);
        }
        break;
      }
      case "Ptr": {
        const moved: Place | undefined = this.findMovedCovering(state, rvalue.place);
        if (validate && moved !== undefined) {
          this.loanTracker.reportUseOfMovedValue(rvalue.place, moved, span);
        }
        break;
      }
      case "Null":
        break;
    }
  }

  /**
   * Whether a place is UNTRACKED for §5.2 move-state purposes.
   * Classification is delegated to the
   * {@link CfgBuilder.placeIsUnmanaged} provider, which owns the type
   * projection machinery: unmanaged places are raw-pointer pointees
   * and dynamic-index element storage rather than §5.2 bindings.
   */
  private placeIsUntracked(place: Place): boolean {
    if (this.moveTypeProviders === null) {
      return false;
    }
    return this.moveTypeProviders.placeIsUnmanaged(place);
  }

  /**
   * Find a moved fact that overlaps the place (same local; one place's
   * projection path is a prefix of the other's).
   *
   * @returns The moved place, or `undefined`.
   */
  private findMovedCovering(state: Map<string, Place>, place: Place): Place | undefined {
    const key: string = placeKey(place);
    let found: Place | undefined;
    for (const [movedKey, movedPlace] of state) {
      if (placeKeysOverlap(key, movedKey)) {
        found = movedPlace;
        break;
      }
    }
    return found;
  }

  /**
   * Re-initialization: remove every moved fact that overlaps the
   * written place — writing a place revives it and every projection
   * beneath it, and writing an ancestor revives the whole subtree.
   */
  private killMovedOverlapping(state: Map<string, Place>, place: Place): void {
    const key: string = placeKey(place);
    for (const movedKey of [...state.keys()]) {
      if (placeKeysOverlap(key, movedKey)) {
        state.delete(movedKey);
        this.validationMustState?.delete(movedKey);
        this.activeMoveSpans?.delete(movedKey);
      }
    }
  }

  /**
   * Record a moved-out fact on the maybe-set and, during the
   * validation walk, on the definitely-moved set and the move-span map.
   *
   * @param state - The maybe-moved map being transferred.
   * @param key   - Place key of the moved place.
   * @param place - The moved place.
   * @param span  - Span of the move instruction.
   */
  private noteMoved(state: Map<string, Place>, key: string, place: Place, span: SourceSpan): void {
    state.set(key, place);
    if (this.validationMustState !== null) {
      this.validationMustState.set(key, place);
    }
    if (this.activeMoveSpans !== null && !isSyntheticSpan(span)) {
      this.activeMoveSpans.set(key, span);
    }
  }

  /**
   * Whether two moved-fact maps contain the same entries.
   */
  private movedMapsEqual(a: Map<string, Place>, b: Map<string, Place>): boolean {
    if (a.size !== b.size) {
      return false;
    }
    for (const [k, v] of a) {
      const other: Place | undefined = b.get(k);
      if (other === undefined || other.local !== v.local) {
        return false;
      }
    }
    return true;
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
   *    - If it's a `Move`: loans held by the moved source local are live
   *      BEFORE the move (the move reads the reference value).
   *    - If it uses a loan (reads the holding local): the loan is live
   *      BEFORE this instruction. Add it to the live set.
   *    - `Drop` and the terminators generate nothing: a loan's region
   *      is USE-driven (§9.7 NLL) — it ends at the holder's last use,
   *      not at any lexical drop.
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
      // §9.7.4 boundary origin links: at a `depends` call, the returned
      // reference (the call's destination) co-holds the depends
      // arguments' loans — uses of the destination keep those loans
      // live (Spec §9.7.4 item 3).
      if (instr.kind === "Call") {
        const coHeld: readonly LoanId[] = this.loanTracker.boundaryCoHoldsFor(instr.dest.local);
        if (coHeld.length > 0) {
          if (this.loanAliases === null) {
            this.loanAliases = new Map();
          }
          let destAliases: Set<number> | undefined = this.loanAliases.get(instr.dest.local);
          if (destAliases === undefined) {
            destAliases = new Set();
            this.loanAliases.set(instr.dest.local, destAliases);
          }
          for (const id of coHeld) {
            destAliases.add(id);
          }
        }
        continue;
      }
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
      // ONLY WHOLE-LOCAL copies of a reference value propagate loan
      // holdings (`Copy _5 = _4`, `let a = r`). A PROJECTED copy —
      // `Copy _3 = _5.field0`, i.e. reading a field through a ref
      // temp — produces the REFERENT's value (plain data), which holds
      // no loans: aliasing the destination onto the source's loans
      // would make every subsequent read of the destination keep the
      // loan live, extending the loan's region past its holder's last
      // use and rejecting legal writes (NLL false positives). The
      // block level alias transfers (computeDefUseKill /
      // applyAliasTransfers) carry the same projections guard.
      const srcLocals: number[] = [];
      if (instr.kind === "Copy") {
        if (instr.src.projections.length === 0) {
          srcLocals.push(instr.src.local);
        }
      } else if (instr.rvalue.kind === "Use" && instr.rvalue.operand.kind === "Use") {
        if (instr.rvalue.operand.place.projections.length === 0) {
          srcLocals.push(instr.rvalue.operand.place.local);
        }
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
          // Borrowing a place READS it: loans held by the borrowed
          // local (the local itself is a reference whose loan must
          // extend — e.g. `ref_to_ref(r)` keeps r's loan live) stay
          // live before this instruction. For non-reference borrows
          // (`ref x` on plain data) the place holds no loans and this
          // is a no-op.
          this.addUseFromPlace(instr.place, live);
          break;
        }
        case "Call": {
          // §9.7.4 boundary loans are issued AT a call (held by the
          // call's destination local — the returned reference). They are
          // NOT live before this instruction: the returned reference
          // does not exist yet, so the depends arguments are not locked
          // by this call site before it executes. (Loan holdings flow
          // onward from the destination through the alias map.)
          const loansHere: readonly LoanId[] = this.loanTracker.loansIssuedAt(
            block.id,
            i,
          ) as readonly LoanId[];
          for (const loanId of loansHere) {
            live.delete(loanId);
          }
          // The callee reference and the argument operands are read by
          // the call: loans they hold stay live before it (e.g. the
          // ordinary borrow feeding a `mut x` argument temp, and the
          // origin a re-exported reference argument already holds).
          this.addUseFromOperand(instr.func, live);
          for (const arg of instr.args) {
            this.addUseFromOperand(arg, live);
          }
          break;
        }
        case "Drop": {
          // NLL (§9.7): a loan's live region is USE-driven — it spans
          // from its issuance to the last USE of the reference holding
          // it. Dropping a local is not a use:
          //  - dropping the reference VALUE (the loan's holder) cannot
          //    observe the referent, so held loans are not gen'd here —
          //    gen-ing them would extend every borrow's region to its
          //    holder's LEXICAL scope exit, rejecting legal writes made
          //    after the reference's last use;
          //  - dropping the BORROWED storage is a §9.7.5 drop-liveness
          //    event: conflicts between the drop and outstanding loans
          //    belong to the implicit drop-loan mechanism (the drop
          //    validates against the live loans at that program point
          //    and then kills them), not to the borrow's region.
          break;
        }
        case "Move": {
          // The move READS the reference value (and transfers it to the
          // destination): loans held by the source local are live
          // before the move.
          const movedLocal: number = instr.src.local;
          for (const loanId of this.loanTracker.loansForHoldingLocal(movedLocal)) {
            live.add(loanId);
          }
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
  /**
   * Whether the instruction immediately AFTER index `instrIdx` in block
   * `blockId` writes a place overlapping `place` (Move/Copy/Assign/
   * Call destination). Used by the Drop validation to recognize the
   * drop-elaborator's drop-of-old insert: the following
   * overwrite's own §9.7.2 write check reports any loan conflict with
   * the user-visible span, so the drop must not double-report.
   *
   * @param blockId  - The containing block's id.
   * @param instrIdx - The drop's index within the block.
   * @param place    - The dropped place.
   * @returns `true` when the next instruction overwrites the place.
   */
  private nextInstrOverwritesPlace(blockId: number, instrIdx: number, place: Place): boolean {
    const block: BasicBlock | undefined = this.body.blocks.find(
      (b: BasicBlock) => b.id === blockId,
    );
    if (block === undefined) {
      return false;
    }
    const next: MirInstr | undefined = block.instructions[instrIdx + 1];
    if (next === undefined) {
      return false;
    }
    switch (next.kind) {
      case "Move":
      case "Copy":
        return placeKeysOverlap(placeKey(next.dest), placeKey(place));
      case "Assign":
        return placeKeysOverlap(placeKey(next.place), placeKey(place));
      case "Call":
        return placeKeysOverlap(placeKey(next.dest), placeKey(place));
      case "Borrow":
      case "Goto":
      case "Branch":
      case "Return":
      case "Drop":
      case "Suspend":
        // Not a whole-place write.
        return false;
    }
  }

  /**
   * Whether the dropped place's type owns drop glue (§9.7.5: the
   * implicit drop-time loan exists only for finalizer types — a glue-
   * free drop destroys no observed storage). Conservative fail-closed
   * when the type is unknown or the provider is unwired: a missing
   * type answer keeps the conflict check armed (a false positive is a
   * loud diagnostic; a false negative is a silently dangling
   * reference).
   *
   * @param place - The dropped place.
   * @returns `true` when the place's type owns a finalizer.
   */
  private dropOwnsGlue(place: Place): boolean {
    const providers = this.moveTypeProviders;
    if (providers === null || providers.hasDropGlue === undefined) {
      return true;
    }
    const typeId: TypeId | undefined =
      providers.typeOfPlace !== undefined ? providers.typeOfPlace(place) : undefined;
    if (typeId === undefined) {
      return true;
    }
    return providers.hasDropGlue(typeId);
  }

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
        // Plan §20.1 diagnostic exactness: one conflicted borrow yields
        // ONE diagnostic. `validateRead` and `validateBorrow` both walk
        // the same live-loan set against the same place; when the ISSUE
        // check fires, the read-check report for this same instruction
        // is the same conflict (the place is only read in order to issue
        // the loan) and is dropped. The issue report is kept: it names
        // the loan mode being issued, which is the operative fact.
        const diagMark: number = this.loanTracker.diagnosticsRef.length;
        this.loanTracker.validateRead(instr.place, span);
        const readEnd: number = this.loanTracker.diagnosticsRef.length;
        const loansHere: readonly LoanId[] = this.loanTracker.loansIssuedAt(
          blockId,
          instrIdx,
        ) as readonly LoanId[];
        let issueReported: boolean = false;
        for (const loanId of loansHere) {
          const loan = this.loanTracker.getLoan(loanId);
          if (loan !== undefined) {
            // §9.7.3: a derived (reborrow) loan is exempt from the
            // issue-conflict against its own parent chain — creating
            // `mut *r` through the shared loan r holds is legal;
            // subsequent uses still conflict through the ordinary rules.
            const except: ReadonlySet<LoanId> = this.loanTracker.ancestorsOf(loanId);
            const beforeIssue: number = this.loanTracker.diagnosticsRef.length;
            this.loanTracker.validateBorrow(loan.place, loan.mode, loan.span, except);
            if (this.loanTracker.diagnosticsRef.length > beforeIssue) {
              issueReported = true;
            }
          }
        }
        if (issueReported && readEnd > diagMark) {
          this.loanTracker.dropDiagnosticRange(diagMark, readEnd);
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
        // Spec §12.2 lexical containment / §12.6 #3: dropping a whole
        // local that a spawned task captured (a live spawn-pinned
        // boundary loan rooted at it) would destroy storage the task
        // still references — the task handle has not been consumed by
        // await/cancel yet. Validated BEFORE the checks below.
        this.loanTracker.validateSpawnPinnedDrop(instr.place, span);
        // Spec §9.7.5 drop-time implicit loan: a drop while a loan
        // covering the place is still live destroys observed storage —
        // a hard E0701 conflict (the previous behavior silently erased
        // live loans here via killLoansForLocal, accepting
        // dangling-after-finalize programs). Scoped per spec to
        // GLUE-OWNING types: a glue-free drop destroys nothing, so a
        // live loan at such a drop is not a conflict. Skipped when the
        // very next instruction in this block overwrites the same
        // place — the drop-elaborator's drop-of-old insert
        // — because the overwrite's own §9.7.2 write check reports
        // that conflict with the user-visible assignment span.
        if (
          !this.nextInstrOverwritesPlace(blockId, instrIdx, instr.place) &&
          this.dropOwnsGlue(instr.place)
        ) {
          this.loanTracker.validateDrop(instr.place);
        }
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
        // Spec §7.3.3: loop-iteration borrows must not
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
          // Spec §9.7.4: reject returning a ref to a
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
