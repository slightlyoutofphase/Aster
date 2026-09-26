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
 * uses (via RegionGraph): every existing `Drop` whose place is
 * (coarsely, prefix-overlap) possibly-moved-from on some path gains a
 * **moved guard** — a Bool flag local that is set at every covering
 * `Move` and reset at every re-initialization of the place. The C
 * lowering skips the finalizer when the flag holds, so a moved-from
 * binding is never finalized. Unconditional drops (the common shape —
 * the place is never moved in the body) are untouched: zero churn.
 *
 * Guards ride the MIR `Drop` instruction (`guard`, round-tripped through
 * AMU Section 5 slot `a`) so the C lowering — not the MIR shape — owns
 * the conditional; the borrow check and every downstream consumer see
 * plain instructions.
 *
 * Drop-of-old completion (this file + CfgBuilder): the instruction
 * at reassignment coordinates is emitted by the CfgBuilder
 * (`emitDropOfOldAtReassignment`, span-less) and guarded here with the
 * destination's own moved-flag — a path that arrived at the write after
 * moving OUT of the destination skips the old-value finalizer (the flag
 * is raised), every initialized path runs it. The flag lifecycle is
 * closed: raised at every covering `Move`, reset at every
 * re-initialization write (`Move`/`Assign`/`Copy`/`Call` destination
 * covering the flag's place) — including loop-carried re-declarations,
 * whose re-executed declaring init is a plain MIR write.
 *
 * Spec §9.7.5 partial-drop hard error: a `Drop` whose place has a
 * STRICT-DESCENDANT moved fact (a field/sub-place moved, the whole
 * still nominally initialized) and whose type owns drop glue is a hard
 * E0704 at the dropped local's declaration span — destructors take
 * `mut Self` and require fully initialized memory. The previous coarse
 * guard silently skipped the whole drop and leaked the unmoved
 * siblings. Glue-free partial drops finalize nothing and stay legal
 * (§5.2), as do drops under a WHOLE-place moved fact (guarded skip).
 *
 * Guards attach ONLY to drops of glue-owning types (`hasDropGlue`): a
 * trivial drop emits no C, so guarding it would only mint dead flag
 * declarations.
 */

import { type TypeId } from "../common/Types";
import { type LookupResult, ok, notFound, type NotFound } from "../common/Result";
import {
  type LocalId,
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
  /** The interned `Bool` type (flag constants and flag declarations). */
  readonly boolTypeId: TypeId;
  /**
   * Allocate a fresh synthetic Bool flag local (appended to the body's
   * locals; NOT enrolled in any lexical scope's drop list).
   */
  readonly allocateFlagLocal: () => LocalId;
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
  /** Moved-from guard flag per place key. */
  private readonly movedFlags: Map<string, LocalId> = new Map();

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
   *          inserted flag instructions shift positions.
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

    // ---- Phase B: decision walk — which drops need guards. The walk
    // starts each block from the solved in-facts and advances with the
    // SAME instruction transform the fixpoint used, so guard decisions
    // and the borrow check share one move-state model. ----
    const guardedDrops: Map<string, Place> = new Map();
    for (const block of this.body.blocks) {
      const state: Map<string, Place> = new Map(this.graph.movedInOf(block.id));
      for (const instr of block.instructions) {
        this.decide(instr, state, guardedDrops);
      }
    }
    if (guardedDrops.size === 0) {
      // Nothing to elaborate — the common shape, zero churn. Identity
      // maps so the owner's site-index remap is a no-op.
      for (const block of this.body.blocks) {
        indexMaps.set(
          block.id,
          block.instructions.map((_, i: number): number => i),
        );
      }
      return indexMaps;
    }

    // ---- Phase C: flag allocation. ----
    for (const [key] of guardedDrops) {
      this.movedFlags.set(key, this.providers.allocateFlagLocal());
    }

    // ---- Phase D: transform — rebuild each block's instruction array. ----
    for (const block of this.body.blocks) {
      const state: Map<string, Place> = new Map(this.graph.movedInOf(block.id));
      const rebuilt: MirInstr[] = [];
      const indexMap: number[] = [];
      if ((block.id as number) === 0) {
        // Entry block: initialize every moved flag to false. The
        // per-iteration reset for loop-scoped bindings happens at every
        // re-initialization of the guarded place — the flag raises only
        // where a `Move` actually executed on the path.
        for (const [, flag] of this.movedFlags) {
          rebuilt.push(this.flagAssign(flag, false));
        }
      }
      for (let i: number = 0; i < block.instructions.length; i++) {
        indexMap.push(rebuilt.length);
        this.transformInstr(block.instructions[i]!, state, rebuilt);
      }
      indexMaps.set(block.id, indexMap);
      (block as unknown as { instructions: MirInstr[] }).instructions = rebuilt;
    }
    return indexMaps;
  }

  /**
   * Phase-B decision for one instruction: record guarded drops and
   * Move-site keys; advance the state.
   *
   * @param instr        - The instruction.
   * @param state        - The running moved-fact map (mutated).
   * @param guardedDrops - Drop places needing guards (keyed by place key).
   */
  private decide(
    instr: MirInstr,
    state: Map<string, Place>,
    guardedDrops: Map<string, Place>,
  ): void {
    switch (instr.kind) {
      case "Drop": {
        // An existing scope-exit / cleanup / drop-of-old drop of a
        // possibly-moved-from place needs a moved guard. Raw-pointer-
        // rooted places are unmanaged (no finalizer semantics —
        // RegionGraph's Move case documents that model), and glue-free
        // drops emit no C (guarding them only mints dead flags).
        if (!this.providers.placeIsUnmanaged(instr.place)) {
          const typeId: TypeId | undefined = this.providers.typeOfPlace(instr.place);
          if (typeId !== undefined && this.providers.hasDropGlue(typeId)) {
            const moved: LookupResult<Place> = this.findMovedCovering(state, instr.place);
            if (moved.ok) {
              const dropKey: string = placeKey(instr.place);
              const movedKey: string = placeKey(moved.value);
              if (movedKey === dropKey || dropKey.startsWith(`${movedKey}/`)) {
                // The whole place (or its ancestor storage) was moved
                // out: guard the drop — the flag skips the finalizer on
                // the moved path.
                guardedDrops.set(dropKey, instr.place);
              } else {
                // A STRICT DESCENDANT of the dropped place was moved
                // (`x.f` moved, dropping `x`): per Spec §9.7.5 the
                // finalizer requires fully initialized memory — a hard
                // error at the drop, not a silent skip-and-leak. Only
                // for glue-owning types (already established above).
                this.providers.reportDropOfPartial(instr.place, moved.value);
              }
            }
          }
        }
        break;
      }
      case "Move":
      case "Assign":
      case "Copy":
      case "Call":
      case "Borrow":
      case "Goto":
      case "Branch":
      case "Return":
      case "Suspend":
        // No Drop decision here: moves/initializations advance the
        // move-state below (the phase walk consumes the SAME facts the
        // fixpoint used), control flow carries it.
        break;
      default: {
        const _exhaustive: never = instr;
        void _exhaustive;
        break;
      }
    }
    this.graph.advanceMoveState(instr, state);
  }

  /**
   * Phase-D transform for one instruction: push the (possibly guarded)
   * instruction and its flag updates onto `out`, advancing the state.
   *
   * @param instr - The original instruction.
   * @param state - The running moved-fact map (mutated).
   * @param out   - The rebuilt instruction array.
   */
  private transformInstr(instr: MirInstr, state: Map<string, Place>, out: MirInstr[]): void {
    switch (instr.kind) {
      case "Move": {
        out.push(instr);
        // Raise every overlapping moved-flag: the source place (or any
        // place it covers) is now moved-from.
        const srcKey: string = placeKey(instr.src);
        for (const [flagKey, flag] of this.movedFlags) {
          if (placeKeysOverlap(flagKey, srcKey)) {
            out.push(this.flagAssign(flag, true));
          }
        }
        // The destination is re-initialized: reset every flag whose
        // place the destination COVERS (the write revives the whole
        // subtree). A partial write (`x.f = …`) must NOT reset the
        // whole-object flag `x` — the unmoved siblings stay moved — so
        // the predicate is directional, not the symmetric overlap.
        this.resetFlagsCoveredBy(placeKey(instr.dest), out);
        break;
      }
      case "Drop": {
        const key: string = placeKey(instr.place);
        const flag: LocalId | undefined = this.movedFlags.get(key);
        if (flag !== undefined && !this.providers.placeIsUnmanaged(instr.place)) {
          out.push({ ...instr, guard: flag });
        } else {
          out.push(instr);
        }
        break;
      }
      case "Assign": {
        out.push(instr);
        this.resetFlagsCoveredBy(placeKey(instr.place), out);
        break;
      }
      case "Copy": {
        out.push(instr);
        this.resetFlagsCoveredBy(placeKey(instr.dest), out);
        break;
      }
      case "Call": {
        out.push(instr);
        this.resetFlagsCoveredBy(placeKey(instr.dest), out);
        break;
      }
      case "Borrow":
      case "Goto":
      case "Branch":
      case "Return":
      case "Suspend":
        out.push(instr);
        break;
      default: {
        const _exhaustive: never = instr;
        void _exhaustive;
        break;
      }
    }
    this.graph.advanceMoveState(instr, state);
  }

  /**
   * Reset (store `false` to) every moved-flag whose place the just-
   * written destination covers: `dest === flag` or `dest` is a strict
   * ancestor of the flag's place. Directional on purpose — a write to
   * `x` revives every sub-place of `x`, but a write to `x.f` revives
   * only `x.f` (and its own sub-places), never the whole-object flag
   * whose unmoved siblings must stay skipped at the scope-exit drop.
   *
   * @param destKey - The place key of the write's destination.
   * @param out     - The rebuilt instruction array (flag stores appended).
   */
  private resetFlagsCoveredBy(destKey: string, out: MirInstr[]): void {
    for (const [flagKey, flag] of this.movedFlags) {
      if (flagKey === destKey || flagKey.startsWith(`${destKey}/`)) {
        out.push(this.flagAssign(flag, false));
      }
    }
  }

  /**
   * A Bool flag assignment instruction (synthetic — no span).
   *
   * @param flag  - The flag local.
   * @param value - The value to store.
   * @returns The `Assign` instruction.
   */
  private flagAssign(flag: LocalId, value: boolean): MirInstr {
    return {
      kind: "Assign",
      place: { local: flag, projections: [] },
      rvalue: {
        kind: "Use",
        operand: {
          kind: "Const",
          value: { kind: "Bool", value },
        },
      },
    };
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
