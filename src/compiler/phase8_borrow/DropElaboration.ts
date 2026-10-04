/**
 * @file DropElaboration.ts
 * @module asterc.phase8_borrow.drop_elaboration
 *
 * Drop elaboration (Spec §5.2 Static Drop Analysis).
 *
 * Phase 8's scope-exit `Drop` instructions are emitted LEXICALLY from each
 * scope's `declaredLocals` list, and the transfer-point elision
 * (`removeLocalFromCurrentScopeDrops`) only splices the CURRENT scope and
 * only for bare-Use transfers. The defect class: a local moved out inside
 * a nested scope (or on one branch of a conditional) keeps its outer
 * scope's lexical `Drop`; the drop then finalizes moved-from storage — a
 * latent double-finalize for `Finalizer` types (the moved value's new
 * owner finalizes the same bytes again) and, on the unwind path, exactly
 * the stale-cleanup hazard the synthetic-span exemption in the §5.2
 * validation walk documents.
 *
 * The elaborator runs after a function body is fully lowered and refines
 * the drop placement with the SAME §5.2 move-state facts the borrow check
 * uses (via RegionGraph). Spec §5.2: whether a binding needs finalizing
 * at scope exit is a static fact. There is no hidden stack drop flag.
 *
 * - Never moved: the lexical `Drop` stays, and the finalizer runs
 *   unconditionally.
 * - Moved on every path (a symmetric move): the `Drop` is deleted. The
 *   value's new owner finalizes it; this scope must not.
 * - Moved on only some paths (an asymmetric move): the `Drop` stays so
 *   the borrow check can reject it with E0704 at the move. The program
 *   is ill-formed; no runtime flag chooses the finalizer.
 *
 * Spec §9.7.5 partial-drop hard error: a `Drop` whose place has a
 * STRICT-DESCENDANT moved fact (a field/sub-place moved, the whole
 * still nominally initialized) and whose type owns drop glue is a hard
 * E0704 at the dropped local's declaration span — destructors take
 * `mut Self` and require fully initialized memory. Glue-free partial
 * drops finalize nothing and stay legal (§5.2).
 *
 * `guardInitialized` on a drop-of-old at reassignment is unchanged. It
 * records whether the destination already held a value being replaced,
 * which is outside the asymmetric-move rule.
 */

import { type TypeId } from "../common/Types";
import { type LookupResult, ok, notFound, type NotFound } from "../common/Result";
import {
  type MirBody,
  type MirInstr,
  type Operand,
  type Place,
} from "../mir/MirNodes";
import { LoanTracker } from "./LoanTracker";
import { placeKey, placeKeysOverlap, RegionGraph } from "./RegionGraph";

/**
 * The providers the elaborator needs from the CfgBuilder that owns the
 * body: the same §5.2 type predicates the borrow check wires into
 * RegionGraph, plus the Bool type id for flag constants and the
 * flag-local allocator.
 */
export interface DropElaboratorProviders {
  /** The §5.2 operand-type query (mirrors RegionGraph's provider). */
  readonly typeOfOperand: (operand: Operand) => TypeId | undefined;
  /**
   * The §5.2 place-type query (the dropped place's own type — locals
   * plus field/index/deref projections).
   */
  readonly typeOfPlace: (place: Place) => TypeId | undefined;
  /** The §5.2 Copy-conformance query. */
  readonly isCopyType: (typeId: TypeId) => boolean;
  /** The unmanaged-place query (raw-pointer pointees, dynamic storage). */
  readonly placeIsUnmanaged: (place: Place) => boolean;
  /**
   * The drop-glue query: whether the type — or any field,
   * recursively — owns a finalizer. Guards attach only to glue-owning
   * drops; §9.7.5 partial-drop errors fire only for them.
   */
  readonly hasDropGlue: (typeId: TypeId) => boolean;
  /**
   * Report the Spec §9.7.5 partial-drop hard error (fatal E0704) at
   * the dropped local's declaration span.
   *
   * @param dropped - The place being dropped.
   * @param moved   - The moved sub-place fact covering it.
   */
  readonly reportDropOfPartial: (dropped: Place, moved: Place) => void;
}

/**
 * The drop elaborator for one finalized MIR body (see the module doc).
 * Run once per function via DropElaborator.run, after lowering completes
 * and before the borrow check consumes the body.
 */
export class DropElaborator {
  private readonly body: MirBody;
  private readonly providers: DropElaboratorProviders;
  private readonly graph: RegionGraph;
  /**
   * Drops of a place that is moved on every path, keyed by
   * `blockId:instrIndex`. Those drops are deleted: the binding does
   * not need a finalizer (Spec §5.2).
   */
  private readonly dropsToDelete: Set<string> = new Set();

  private constructor(body: MirBody, providers: DropElaboratorProviders) {
    this.body = body;
    this.providers = providers;
    // The throwaway LoanTracker absorbs the validation pass's
    // diagnostics: only the solved per-block in-facts are consumed here.
    const tracker = new LoanTracker();
    this.graph = new RegionGraph(body, tracker);
    this.graph.setMoveTypeProviders({
      typeOfOperand: providers.typeOfOperand,
      typeOfPlace: providers.typeOfPlace,
      isCopyType: providers.isCopyType,
      placeIsUnmanaged: providers.placeIsUnmanaged,
      hasDropGlue: providers.hasDropGlue,
    });
  }

  /**
   * Elaborate `body` in place (blocks' instruction arrays are rebuilt).
   *
   * @param body      - The finalized MIR body (mutated).
   * @param providers - The owner's type predicates and flag allocator.
   * @returns Per-block index map (block id → array mapping each ORIGINAL
   *          instruction index to its NEW index in the rebuilt array).
   *          The owner MUST remap every recorded instruction index
   *          (borrow sites, spawn-capture call sites) through this map —
   *          deleted scope-exit drops shift positions.
   */
  public static run(
    body: MirBody,
    providers: DropElaboratorProviders,
  ): Map<number, readonly number[]> {
    return new DropElaborator(body, providers).run();
  }

  private run(): Map<number, readonly number[]> {
    const indexMaps: Map<number, readonly number[]> = new Map();
    if (this.body.blocks.length === 0) {
      return indexMaps;
    }
    // ---- Phase A: §5.2 move-state fixpoint over the original body. ----
    this.graph.analyze();
    this.graph.walkMoveState();

    // Decision walk: which whole-place drops are definitely moved
    // (delete them) and which are partial moves of a glue-owning
    // place (E0704). Asymmetric whole-place drops are left in place
    // for the borrow check's E0704. The walk starts each block from
    // the solved in-facts and advances with the same instruction
    // transform the fixpoint used.
    for (const block of this.body.blocks) {
      const state: Map<string, Place> = new Map(this.graph.movedInOf(block.id));
      const mustState: Map<string, Place> = new Map(this.graph.mustMovedInOf(block.id));
      for (let i: number = 0; i < block.instructions.length; i++) {
        this.decide(block.instructions[i]!, state, mustState, `${block.id as number}:${i}`);
      }
    }
    if (this.dropsToDelete.size === 0) {
      for (const block of this.body.blocks) {
        indexMaps.set(
          block.id,
          block.instructions.map((_, i: number): number => i),
        );
      }
      return indexMaps;
    }

    for (const block of this.body.blocks) {
      const rebuilt: MirInstr[] = [];
      const indexMap: number[] = [];
      for (let i: number = 0; i < block.instructions.length; i++) {
        indexMap.push(rebuilt.length);
        const key: string = `${block.id as number}:${i}`;
        if (!this.dropsToDelete.has(key)) {
          rebuilt.push(block.instructions[i]!);
        }
      }
      indexMaps.set(block.id, indexMap);
      (block as unknown as { instructions: MirInstr[] }).instructions = rebuilt;
    }
    return indexMaps;
  }

  /**
   * Decide whether one drop is a definitely-moved whole-place drop
   * (delete it) or a partial move of a glue-owning place (E0704).
   *
   * @param instr     - The instruction.
   * @param state     - Maybe-moved facts (mutated by the advance below).
   * @param mustState - Definitely-moved facts (mutated in lockstep).
   * @param dropKey   - `blockId:instrIndex` identity of this instruction.
   */
  private decide(
    instr: MirInstr,
    state: Map<string, Place>,
    mustState: Map<string, Place>,
    dropKey: string,
  ): void {
    if (instr.kind === "Drop" && !this.providers.placeIsUnmanaged(instr.place)) {
      const typeId: TypeId | undefined = this.providers.typeOfPlace(instr.place);
      if (typeId !== undefined && this.providers.hasDropGlue(typeId)) {
        const moved: LookupResult<Place> = this.findMovedCovering(state, instr.place);
        if (moved.ok) {
          const placeKeyText: string = placeKey(instr.place);
          const movedKey: string = placeKey(moved.value);
          if (movedKey === placeKeyText || placeKeyText.startsWith(`${movedKey}/`)) {
            const mustMoved: LookupResult<Place> = this.findMovedCovering(mustState, instr.place);
            const mustWhole: boolean =
              mustMoved.ok &&
              (placeKey(mustMoved.value) === placeKeyText ||
                placeKeyText.startsWith(`${placeKey(mustMoved.value)}/`));
            if (mustWhole) {
              // Moved on every path: the scope does not finalize.
              this.dropsToDelete.add(dropKey);
            }
          } else {
            // A STRICT DESCENDANT of the dropped place was moved
            // (`x.f` moved, dropping `x`): Spec §9.7.5.
            this.providers.reportDropOfPartial(instr.place, moved.value);
          }
        }
      }
    }
    this.graph.advanceMoveState(instr, state);
    this.graph.advanceMoveState(instr, mustState);
  }

  /**
   * Find a moved fact overlapping the place (RegionGraph's coarse
   * prefix-overlap predicate).
   *
   * @param state - The moved-fact map.
   * @param place - The place to test.
   * @returns The covering moved place, or failure when none overlaps.
   */
  private findMovedCovering(state: Map<string, Place>, place: Place): LookupResult<Place> {
    const key: string = placeKey(place);
    for (const [movedKey, movedPlace] of state) {
      if (placeKeysOverlap(key, movedKey)) {
        return ok<Place, NotFound>(movedPlace);
      }
    }
    return notFound<Place>();
  }
}
