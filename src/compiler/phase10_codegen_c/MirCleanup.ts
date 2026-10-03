/**
 * @file MirCleanup.ts
 * @module asterc.phase10_codegen_c.mir_cleanup
 *
 * Pre-codegen MIR cleanup (copy propagation, dead local elimination,
 * ZST elision) applied to a **deep clone** of the MirBody about to be
 * lowered to C.
 *
 * This pass must never mutate the MirBody cached by `mir_of` / AMU
 * Section 5 / MetaVM. Callers clone (via {@link cleanupMirBody}) and
 * only feed the cleaned body to {@link CStmtLowering}.
 *
 * v1 coalescing is restricted to Copy-safe types (primitives, refs,
 * pointers, Void/Never/ZST, and `@derive(Copy)` nominals). Non-Copy
 * `Move` instructions are never coalesced.
 */

import type {
  BasicBlock,
  BlockId,
  LocalDecl,
  LocalId,
  MirBody,
  MirInstr,
  Operand,
  Place,
  Projection,
  Rvalue,
} from "../mir/MirNodes";
import { makeLocalId } from "../mir/MirNodes";
import type { TypeId, TypeInterner, TypeRepr } from "../common/Types";
import type { DefId } from "../common/Symbol";
import type { SignatureChecker } from "../phase5_signature_type/SignatureCheck";
import type { CTypeLayout } from "./CTypeLayout";
import { ok, err, type Result } from "../common/Result";
import { constFoldRvalues } from "./MirConstFold";

/**
 * A program point identifying one instruction inside a {@link MirBody}.
 */
interface InstrLoc {
  /** Block index into `body.blocks`. */
  readonly blockIdx: number;
  /** Instruction index into that block's `instructions` array. */
  readonly instrIdx: number;
}

/**
 * Deep-clone a {@link MirBody} and run codegen-only cleanup passes.
 *
 * The input body is never mutated. The returned body is safe to hand to
 * C statement lowering; the original remains suitable for AMU / CTFE.
 *
 * @param body                     - Source MIR body (typically from `mir_of` / mono).
 * @param interner                 - Type interner for inspecting local types.
 * @param layout                   - C layout computer (ZST / size queries).
 * @param checker                  - Signature checker (`@derive(Copy)` lookup).
 * @param closureCaptureLocalIds   - Local IDs that are closure capture
 *                                    temps (Master Plan §17.7). These
 *                                    are read by the C codegen's env
 *                                    population, not by any MIR instruction,
 *                                    so MirCleanup must preserve them
 *                                    (and their Borrow sources) or the
 *                                    closure literal will reference
 *                                    undeclared variables.
 * @param isConstItemDef           - Predicate reporting whether a DefId
 *                                    denotes a top-level `constant`
 *                                    entry. Gates the const-item
 *                                    materialization retargeting pass;
 *                                    the pass runs only when this
 *                                    predicate is supplied.
 *                                    `Constant(GlobalRef)` operands also
 *                                    encode statically resolved direct
 *                                    callees (Phase 7 item 1), so the
 *                                    DefTable check cannot be skipped.
 * @returns A cleaned clone of `body`.
 */
export function cleanupMirBody(
  body: MirBody,
  interner: TypeInterner,
  layout: CTypeLayout,
  checker: SignatureChecker,
  closureCaptureLocalIds: ReadonlySet<number> = new Set<number>(),
  isConstItemDef?: (defId: DefId) => boolean,
): MirBody {
  let cleaned: MirBody = cloneMirBody(body);
  cleaned = dedupeConsecutiveDrops(cleaned);
  cleaned = propagateCopies(cleaned, interner, layout, checker, closureCaptureLocalIds);
  cleaned = sinkSingleUseRvalues(cleaned, interner, layout, checker, closureCaptureLocalIds);
  if (isConstItemDef !== undefined) {
    retargetConstItemMaterializations(
      cleaned,
      interner,
      layout,
      isConstItemDef,
      closureCaptureLocalIds,
    );
  }
  constFoldRvalues(cleaned, interner);
  cleaned = eliminateDeadAndZstLocals(cleaned, interner, layout, checker, closureCaptureLocalIds);
  return cleaned;
}

/**
 * Pass 3.5 — Const-item materialization borrow retargeting.
 *
 * A primitive-typed local whose single write is `L = Const(GlobalRef D)`
 * (with `D` a top-level `const` item) and whose only other MIR
 * appearances are bare `Shared` borrows (plus trivial bare drops) is a
 * *const item materialization*. The C statement lowering emits that
 * copy and then redirects every shared borrow of `L` to the const
 * item's file-scope C definition ({@link tryEmitConstItemAddress} via
 * the statement lowering's `constItemMaterials` analysis), which leaves
 * the copy dead in the emitted C — but only after cleanup has run, so
 * the dead-local pass never observed the post-rewrite state.
 *
 * This pass performs the retarget at the MIR level instead: every
 * qualifying bare Shared borrow is rewritten to borrow a freshly
 * synthesized global-alias local (`LocalDecl.globalDefId = D`, reusing
 * the Spec §17.18 machinery). The materialization copy becomes
 * genuinely dead in MIR, and the subsequent dead-writer / dead-local
 * passes delete it (and its drop comments) before C lowering. The
 * statement lowering's `constItemMaterials` analysis registers
 * global-alias locals of `constant` entries, so the retargeted borrows
 * lower to the identical `dest = ((T*)(void*)&(symbol));` emission —
 * the C output is byte-identical minus the deleted dead copy.
 *
 * Soundness:
 * - Only bare Shared borrows are retargeted. Unique borrows, projected
 *   places, operand reads, call arguments, branch/return operands, and
 *   non-bare drops all disqualify the local (the copy is then a real
 *   value transfer with observable semantics).
 * - Only `constant` entries qualify via the caller-supplied predicate:
 *   `Constant(GlobalRef)` also encodes statically resolved direct
 *   callees, which must never be treated as item references.
 * - Candidacy is restricted to `Primitive` reprs — a strict subset of
 *   the statement lowering's candidate set — so the retarget can only
 *   remove a dead copy, never change the shape of surviving C.
 * - The const item's C definition is still emitted: non-pub consts are
 *   materialized when referenced by a MIR `GlobalRef` operand, and that
 *   reference scan runs over the ORIGINAL (pre-cleanup) bodies via
 *   `collectEmittedConstStaticDefIds`, which the deleted operand cannot
 *   affect.
 * - Candidates in `closureCaptureLocalIds` are skipped: their borrows
 *   feed the closure env population rather than MIR reads (§17.7).
 * - Operates on the caller's clone only — `mir_of` / AMU Section 5 /
 *   MetaVM bodies are never mutated (pass contract).
 *
 * @param body                    - Cloned body (mutated in place).
 * @param interner                - Type interner for local type queries.
 * @param layout                  - C layout computer (ZST queries).
 * @param isConstItemDef          - `constant`-entry predicate.
 * @param closureCaptureLocalIds  - Closure capture temps to preserve.
 */
function retargetConstItemMaterializations(
  body: MirBody,
  interner: TypeInterner,
  layout: CTypeLayout,
  isConstItemDef: (defId: DefId) => boolean,
  closureCaptureLocalIds: ReadonlySet<number>,
): void {
  // Single-writer const-item materialization candidates.
  const writer: Map<number, DefId> = new Map();
  // Locals with any disqualifying appearance (second writer, operand
  // read, Unique/projected borrow source, Move/Copy source, projected
  // drop, write-through base, Call dest/func/arg, Branch/Return operand).
  const disqualified: Set<number> = new Set();
  // Bare Shared-borrow source appearances per local.
  const sharedBorrowUses: Map<number, { bi: number; ii: number }[]> = new Map();

  const disqualify: (id: number) => void = (id: number): void => {
    disqualified.add(id);
  };
  const disqualifyPlace: (p: Place) => void = (p: Place): void => {
    disqualify(p.local);
    for (const proj of p.projections) {
      walkProjectionOperands(proj, (op: Operand) => walkOperandLocals(op, disqualify));
    }
  };
  const disqualifyOperand: (op: Operand) => void = (op: Operand): void => {
    walkOperandLocals(op, disqualify);
  };
  const addBorrowUse: (id: number, bi: number, ii: number) => void = (
    id: number,
    bi: number,
    ii: number,
  ): void => {
    const list: { bi: number; ii: number }[] | undefined = sharedBorrowUses.get(id);
    if (list === undefined) {
      sharedBorrowUses.set(id, [{ bi, ii }]);
    } else {
      list.push({ bi, ii });
    }
  };

  for (let bi: number = 0; bi < body.blocks.length; bi += 1) {
    const block: BasicBlock = body.blocks[bi]!;
    for (let ii: number = 0; ii < block.instructions.length; ii += 1) {
      const instr: MirInstr = block.instructions[ii]!;
      switch (instr.kind) {
        case "Assign": {
          if (instr.place.projections.length === 0) {
            const rv: Rvalue = instr.rvalue;
            if (
              rv.kind === "Use" &&
              rv.operand.kind === "Const" &&
              rv.operand.value.kind === "GlobalRef"
            ) {
              const dest: number = instr.place.local;
              if (writer.has(dest) || disqualified.has(dest)) {
                // Two writers (even two const materializations) or a
                // prior or subsequent non-writer appearance disqualify.
                disqualified.add(dest);
              } else {
                writer.set(dest, rv.operand.value.defId);
              }
            } else {
              disqualified.add(instr.place.local);
              walkRvalueLocals(rv, disqualify);
            }
          } else {
            // A projected store writes THROUGH the base local.
            disqualifyPlace(instr.place);
            walkRvalueLocals(instr.rvalue, disqualify);
          }
          break;
        }
        case "Borrow": {
          // The borrow destination (the pointer local) is written.
          disqualifyPlace(instr.dest);
          if (instr.mode === "Shared" && isBareLocal(instr.place)) {
            addBorrowUse(instr.place.local, bi, ii);
          } else {
            disqualifyPlace(instr.place);
          }
          break;
        }
        case "Move":
        case "Copy": {
          disqualifyPlace(instr.dest);
          disqualifyPlace(instr.src);
          break;
        }
        case "Call": {
          disqualifyPlace(instr.dest);
          disqualifyOperand(instr.func);
          for (const a of instr.args) {
            disqualifyOperand(a);
          }
          break;
        }
        case "Branch": {
          disqualifyOperand(instr.cond);
          break;
        }
        case "Return": {
          disqualifyOperand(instr.value);
          break;
        }
        case "Drop": {
          // A bare drop of a candidate is trivial (candidates are
          // Primitive, hence Copy-safe) and does not disqualify; a
          // projected drop writes through its base.
          if (!isBareLocal(instr.place)) {
            disqualifyPlace(instr.place);
          }
          break;
        }
        case "Goto":
        case "Suspend":
          break;
        default: {
          const _exhaustive: never = instr;
          void _exhaustive;
          break;
        }
      }
    }
  }

  const maxLocalId: number = body.locals.reduce(
    (acc: number, l: LocalDecl) => Math.max(acc, l.id as number),
    0,
  );
  let nextAliasId: number = maxLocalId + 1;

  for (const [candidate, defId] of writer) {
    if (disqualified.has(candidate)) {
      continue;
    }
    const uses: { bi: number; ii: number }[] | undefined = sharedBorrowUses.get(candidate);
    if (uses === undefined || uses.length === 0) {
      // Write-only (or drop-only) local — the dead-writer pass already
      // removes it; no borrow to retarget.
      continue;
    }
    if (closureCaptureLocalIds.has(candidate)) {
      continue;
    }
    if (candidate <= body.argCount) {
      continue;
    }
    const decl: LocalDecl | undefined = body.locals.find(
      (l: LocalDecl) => (l.id as number) === candidate,
    );
    if (decl === undefined || decl.globalDefId !== undefined || decl.envMapping !== undefined) {
      continue;
    }
    const repr: TypeRepr = interner.resolve(decl.type);
    if (repr.kind !== "Primitive") {
      continue;
    }
    try {
      if (layout.layoutOf(decl.type).isZst) {
        continue;
      }
    } catch {
      continue;
    }
    if (!isConstItemDef(defId)) {
      continue;
    }

    // Synthesize the global-alias local and retarget every qualifying
    // bare Shared borrow to it.
    const aliasId: LocalId = makeLocalId(nextAliasId);
    nextAliasId += 1;
    const alias: LocalDecl = {
      id: aliasId,
      type: decl.type,
      mutable: false,
      globalDefId: defId,
    };
    (body.locals as LocalDecl[]).push(alias);
    for (const use of uses) {
      const targetBlock: BasicBlock | undefined = body.blocks[use.bi];
      const targetInstr: MirInstr | undefined = targetBlock?.instructions[use.ii];
      if (targetBlock === undefined || targetInstr === undefined || targetInstr.kind !== "Borrow") {
        continue;
      }
      // MirInstr fields are readonly — rebuild the instruction (and its
      // block) with the retargeted borrow source, mirroring the
      // remapLocalInBody rebuild pattern.
      const retargeted: MirInstr = {
        kind: "Borrow",
        dest: targetInstr.dest,
        place: { local: aliasId, projections: [] },
        mode: targetInstr.mode,
        ...(targetInstr.span !== undefined ? { span: targetInstr.span } : {}),
      };
      const nextInstrs: MirInstr[] = targetBlock.instructions.slice();
      nextInstrs[use.ii] = retargeted;
      (body.blocks as BasicBlock[])[use.bi] = {
        id: targetBlock.id,
        instructions: nextInstrs,
      };
    }
  }
}

/**
 * Pass 0 — Consecutive duplicate-Drop elimination.
 *
 * Scope-exit emission can register the same local in nested scopes, so
 * the CfgBuilder emits the same bare-local `Drop` twice in a row on the
 * shared cleanup path. For trivially-dropped types this is just a
 * duplicated `// drop` comment; for a `Finalizer`-conforming type it
 * would be a **double finalization** — a correctness hazard that
 * demands verification.
 *
 * Deduplication is restricted to *adjacent* duplicate drops of the same
 * bare local. With no intervening instruction there can be no
 * intervening reassignment, so the second `Drop` targets a value already
 * logically destroyed: removing it cannot change observable behavior and
 * eliminates the double-finalize risk outright. Drops separated by any
 * other instruction are preserved untouched (a re-drop after a
 * reassignment path is left to the borrow checker's domain).
 *
 * @param body - Cloned body (mutated in place as a working copy).
 * @returns Body with adjacent duplicate bare-local drops removed.
 */
function dedupeConsecutiveDrops(body: MirBody): MirBody {
  for (let bi: number = 0; bi < body.blocks.length; bi += 1) {
    const block: BasicBlock = body.blocks[bi]!;
    const instrs: readonly MirInstr[] = block.instructions;
    let removed: boolean = false;
    const kept: MirInstr[] = [];
    for (let ii: number = 0; ii < instrs.length; ii += 1) {
      const instr: MirInstr = instrs[ii]!;
      const prev: MirInstr | undefined = kept[kept.length - 1];
      if (
        instr.kind === "Drop" &&
        isBareLocal(instr.place) &&
        prev !== undefined &&
        prev.kind === "Drop" &&
        isBareLocal(prev.place) &&
        (prev.place.local as number) === (instr.place.local as number)
      ) {
        removed = true;
        continue;
      }
      kept.push(instr);
    }
    if (removed) {
      (body.blocks as BasicBlock[])[bi] = { id: block.id, instructions: kept };
    }
  }
  return body;
}

/**
 * Pass 1.5 — Single-use rvalue sink.
 *
 * Rewrites the ubiquitous loop-increment / temp-forwarding shapes
 *
 * ```text
 * _l5 = Add(_l2, 1)      // writer: temp produced by a pure rvalue
 * _l2 = _l5              // consumer: bare-local Assign(Use) transfer
 * ```
 *
 * into the direct form `_l2 = Add(_l2, 1)` by moving the writer's
 * rvalue into the consumer and deleting the writer. The existing copy
 * propagation cannot handle this shape: renaming `dest → src` would
 * rewrite the writer into a self-referential `_l5 = Add(_l5, 1)` while
 * the writer also *reads* the copied local, which `isPropagatable`
 * (correctly) rejects.
 *
 * Safety discipline (all conditions must hold for a sink):
 *
 * 1. The temp `_lN` is written exactly once (this writer) and mentioned
 *    exactly once apart from trivial drops (the consumer operand). Its
 *    type is Copy-safe, so any `Drop` instructions that mention it are
 *    C-level no-ops (`// drop` comments) and never observe values.
 * 2. The consumer is the **immediately following instruction in the
 *    same block**, so moving the rvalue's evaluation point cannot
 *    reorder it across any side effect and cannot cross a `Suspend`
 *    (async resumption always re-enters at a block boundary, which
 *    would re-execute the writer anyway).
 * 3. The rvalue is side-effect-pure with respect to its operands
 *    (`Use`/`BinOp`/`UnaryOp`/`Cast`/`Len`/`Discriminant`/`Aggregate`/
 *    `Repeat` — never `Ref`/`Ptr`, which carry borrow semantics).
 *    Bounds checks inside `Index` projections may still panic, but at
 *    the identical instruction position, so observable behavior —
 *    including panic ordering — is unchanged.
 * 4. The temp is not the return slot, a parameter, a global-alias
 *    local (§17.18 file-scope storage), an env-mapped closure capture
 *    (§17.7), or a closure capture temp.
 * 5. The consumer is a bare-place `Assign` whose destination type
 *    equals the temp's type, so the C cast chain emitted for the store
 *    is identical before and after the rewrite.
 *
 * The pass never touches AMU / CTFE-cached bodies: it operates on the
 * deep clone produced by {@link cloneMirBody}.
 *
 * @param body                     - Cloned body (mutated in place).
 * @param interner                 - Type interner.
 * @param layout                   - Layout computer.
 * @param checker                  - Signature checker (`@derive(Copy)` lookup).
 * @param closureCaptureLocalIds   - Closure capture temp local ids (§17.7).
 * @returns Body after sinking (same object, rewritten).
 */
function sinkSingleUseRvalues(
  body: MirBody,
  interner: TypeInterner,
  layout: CTypeLayout,
  checker: SignatureChecker,
  closureCaptureLocalIds: ReadonlySet<number>,
): MirBody {
  const typeOf: (id: number) => TypeId | undefined = (id: number): TypeId | undefined => {
    const decl: LocalDecl | undefined = body.locals.find((l: LocalDecl) => (l.id as number) === id);
    return decl?.type;
  };

  let changed: boolean = true;
  let guard: number = 0;
  while (changed && guard < 32) {
    guard += 1;
    changed = false;
    const defs: Map<number, InstrLoc[]> = collectDefs(body);
    for (let bi: number = 0; bi < body.blocks.length; bi += 1) {
      const block: BasicBlock = body.blocks[bi]!;
      const instrs: readonly MirInstr[] = block.instructions;
      for (let ii: number = 0; ii + 1 < instrs.length; ii += 1) {
        const writer: MirInstr = instrs[ii]!;
        const consumer: MirInstr = instrs[ii + 1]!;
        if (
          !sinkTargetOf(
            body,
            writer,
            consumer,
            defs,
            typeOf,
            interner,
            layout,
            checker,
            closureCaptureLocalIds,
          )
        ) {
          continue;
        }
        // Move the writer's rvalue into the consumer's top-level Use
        // slot and delete the writer. The consumer keeps its own place
        // (dest), so the store target is unchanged; the writer and the
        // consumer are adjacent, so the rvalue's evaluation point moves
        // by zero instructions.
        if (writer.kind !== "Assign") {
          continue;
        }
        const writerRvalue: Rvalue = writer.rvalue;
        const kept: MirInstr[] = instrs.filter((_instr: MirInstr, idx: number) => idx !== ii);
        const target: MirInstr | undefined = kept[ii];
        if (target === undefined || target.kind !== "Assign") {
          continue;
        }
        const base = { kind: "Assign" as const, place: target.place, rvalue: writerRvalue };
        const updatedConsumer: MirInstr =
          target.span === undefined ? base : { ...base, span: target.span };
        kept[ii] = updatedConsumer;
        (body.blocks as BasicBlock[])[bi] = { id: block.id, instructions: kept };
        changed = true;
        break; // rebuild defs after each rewrite
      }
      if (changed) {
        break;
      }
    }
  }
  return body;
}

/**
 * Whether the (writer, immediately-following consumer) pair forms a
 * sound single-use rvalue sink (all five conditions of the pass
 * contract documented on {@link sinkSingleUseRvalues}).
 *
 * @param body                     - Cloned body.
 * @param writer                   - Candidate writer instruction.
 * @param consumer                 - The next instruction in the block.
 * @param defs                     - Def sites per local (freshly built).
 * @param typeOf                   - Local type lookup.
 * @param interner                 - Type interner.
 * @param layout                   - Layout computer.
 * @param checker                  - Signature checker.
 * @param closureCaptureLocalIds   - Closure capture temp ids (§17.7).
 * @returns `true` when the pair may be sunk.
 */
function sinkTargetOf(
  body: MirBody,
  writer: MirInstr,
  consumer: MirInstr,
  defs: Map<number, InstrLoc[]>,
  typeOf: (id: number) => TypeId | undefined,
  interner: TypeInterner,
  layout: CTypeLayout,
  checker: SignatureChecker,
  closureCaptureLocalIds: ReadonlySet<number>,
): boolean {
  if (writer.kind !== "Assign" || !isBareLocal(writer.place)) {
    return false;
  }
  const destId: number = writer.place.local;
  // Return slot, parameters, global aliases (§17.18), env-mapped and
  // closure-capture temps (§17.7) are never sunk.
  if (destId === 0 || (destId >= 1 && destId <= body.argCount)) {
    return false;
  }
  const decl: LocalDecl | undefined = body.locals.find(
    (l: LocalDecl) => (l.id as number) === destId,
  );
  if (decl === undefined || decl.globalDefId !== undefined || decl.envMapping !== undefined) {
    return false;
  }
  if (closureCaptureLocalIds.has(destId)) {
    return false;
  }
  const destTy: TypeId | undefined = typeOf(destId);
  if (destTy === undefined || !isCopySafeType(destTy, interner, layout, checker)) {
    return false;
  }
  // Rvalue purity discipline (condition 3 of the pass contract).
  const rv: Rvalue = writer.rvalue;
  if (!isSinkableRvalue(rv)) {
    return false;
  }
  // Unique def: the writer must be the temp's only def site.
  const destDefs: InstrLoc[] = defs.get(destId) ?? [];
  if (destDefs.length !== 1) {
    return false;
  }
  // Consumer shape: the very next instruction is a bare-place Assign
  // whose rvalue is a bare-local Use of the temp.
  if (consumer.kind !== "Assign" || !isBareLocal(consumer.place)) {
    return false;
  }
  if (
    consumer.rvalue.kind !== "Use" ||
    consumer.rvalue.operand.kind !== "Use" ||
    !isBareLocal(consumer.rvalue.operand.place) ||
    (consumer.rvalue.operand.place.local as number) !== destId
  ) {
    return false;
  }
  const consumerId: number = consumer.place.local;
  if ((consumer.place.local as number) === destId) {
    return false;
  }
  // Consumer destination type must match the temp's type so the C cast
  // chain for the store is unchanged.
  const consumerTy: TypeId | undefined = typeOf(consumerId);
  if (consumerTy === undefined || consumerTy !== destTy) {
    return false;
  }
  // The temp must be mentioned exactly once outside the writer and
  // outside trivial (Copy-safe) drops: by the consumer operand.
  let mentions: number = 0;
  const bumpPlaceMention: (p: Place) => void = (p: Place): void => {
    if ((p.local as number) === destId) {
      mentions += 1;
    }
    for (const proj of p.projections) {
      walkProjectionOperands(proj, (op: Operand): void => {
        if (op.kind === "Use" && (op.place.local as number) === destId) {
          mentions += 1;
        }
      });
    }
  };
  const bumpOperandMention: (op: Operand) => void = (op: Operand): void => {
    if (op.kind === "Use") {
      bumpPlaceMention(op.place);
    }
  };
  const bumpRvalueMention: (rv2: Rvalue) => void = (rv2: Rvalue): void => {
    switch (rv2.kind) {
      case "Use":
        bumpOperandMention(rv2.operand);
        break;
      case "BinOp":
        bumpOperandMention(rv2.lhs);
        bumpOperandMention(rv2.rhs);
        break;
      case "UnaryOp":
      case "Cast":
      case "Len":
      case "Discriminant":
        bumpOperandMention(rv2.operand);
        break;
      case "Ref":
      case "Ptr":
        bumpPlaceMention(rv2.place);
        break;
      case "Aggregate":
        for (const f of rv2.fields) {
          bumpOperandMention(f);
        }
        break;
      case "Repeat":
        bumpOperandMention(rv2.operand);
        break;
      case "Null":
        break;
      default: {
        const _exhaustive: never = rv2;
        void _exhaustive;
        break;
      }
    }
  };
  for (let bi: number = 0; bi < body.blocks.length; bi += 1) {
    const block: BasicBlock = body.blocks[bi]!;
    for (let ii: number = 0; ii < block.instructions.length; ii += 1) {
      const instr: MirInstr = block.instructions[ii]!;
      if (instr === writer) {
        continue;
      }
      if (instr.kind === "Drop") {
        // Copy-safe drops are C-level no-ops and never observe values.
        continue;
      }
      switch (instr.kind) {
        case "Assign":
          bumpRvalueMention(instr.rvalue);
          if (instr.place.projections.length > 0) {
            bumpPlaceMention(instr.place);
          }
          break;
        case "Borrow":
          bumpPlaceMention(instr.place);
          break;
        case "Move":
        case "Copy":
          bumpPlaceMention(instr.src);
          if (instr.dest.projections.length > 0) {
            bumpPlaceMention(instr.dest);
          }
          break;
        case "Call":
          bumpOperandMention(instr.func);
          for (const a of instr.args) {
            bumpOperandMention(a);
          }
          break;
        case "Branch":
          bumpOperandMention(instr.cond);
          break;
        case "Return":
          bumpOperandMention(instr.value);
          break;
        case "Goto":
        case "Suspend":
          break;
        default: {
          const _exhaustive: never = instr;
          void _exhaustive;
          break;
        }
      }
      if (mentions > 1) {
        return false;
      }
    }
  }
  if (mentions !== 1) {
    return false;
  }
  return true;
}

/**
 * Whether an rvalue is side-effect-pure with respect to its operands
 * (safe to re-evaluate at the immediately following instruction).
 * `Ref`/`Ptr` are excluded: borrow expressions carry loan semantics
 * that this pass does not attempt to reinterpret.
 *
 * @param rv - The rvalue to classify.
 * @returns `true` when the rvalue may be sunk.
 */
function isSinkableRvalue(rv: Rvalue): boolean {
  switch (rv.kind) {
    case "Use":
    case "BinOp":
    case "UnaryOp":
    case "Cast":
    case "Len":
    case "Discriminant":
    case "Aggregate":
    case "Repeat":
      return true;
    case "Ref":
    case "Ptr":
    case "Null":
      return false;
    default: {
      const _exhaustive: never = rv;
      void _exhaustive;
      return false;
    }
  }
}

/**
 * Deep-clone a {@link MirBody} (locals, blocks, instructions, places).
 *
 * @param body - Source body.
 * @returns An independent deep copy.
 */
export function cloneMirBody(body: MirBody): MirBody {
  const base: MirBody = {
    argCount: body.argCount,
    locals: body.locals.map((l: LocalDecl): LocalDecl => {
      // Preserve all optional fields (span, globalDefId). The
      // globalDefId field is critical: without it, MirCleanup would
      // treat global-alias locals as dead writers and delete their
      // stores (e.g. `RNG_SEEDED = true`), and the C codegen would
      // emit a local `_l{N}` instead of the mangled global symbol.
      const base: { id: LocalId; type: TypeId; mutable: boolean } = {
        id: l.id,
        type: l.type,
        mutable: l.mutable,
      };
      // Preserve envMapping (closure capture env-mapped locals, §17.7).
      const envMapping = l.envMapping;
      const spanAndGlobal =
        l.span !== undefined && l.globalDefId !== undefined
          ? { span: l.span, globalDefId: l.globalDefId }
          : l.span !== undefined
            ? { span: l.span }
            : l.globalDefId !== undefined
              ? { globalDefId: l.globalDefId }
              : {};
      if (envMapping !== undefined) {
        return { ...base, ...spanAndGlobal, envMapping };
      }
      return { ...base, ...spanAndGlobal };
    }),
    blocks: body.blocks.map((b: BasicBlock): BasicBlock => ({
      id: b.id,
      instructions: b.instructions.map((instr: MirInstr) => cloneInstr(instr)),
    })),
  };
  // Preserve `defer` side blocks (Master Plan §17.14). The deferred
  // statements must survive cleanup so the C statement lowering can
  // register them with the panic-unwind machinery.
  if (body.deferSites !== undefined) {
    return { ...base, deferSites: body.deferSites };
  }
  return base;
}

/**
 * Pass 1 — Copy / Use propagation for Copy-safe bare-local transfers.
 *
 * @param body     - Cloned body (mutated in place as a working copy).
 * @param interner - Type interner.
 * @param layout   - Layout computer.
 * @param checker  - Signature checker.
 * @returns Body after propagation (same object, rewritten).
 */
function propagateCopies(
  body: MirBody,
  interner: TypeInterner,
  layout: CTypeLayout,
  checker: SignatureChecker,
  closureCaptureLocalIds: ReadonlySet<number> = new Set<number>(),
): MirBody {
  const typeOf: (id: number) => TypeId | undefined = (id: number): TypeId | undefined => {
    const decl: LocalDecl | undefined = body.locals.find((l: LocalDecl) => (l.id as number) === id);
    return decl?.type;
  };

  // Iterate to a fixed point: remapping may expose further copy chains.
  let changed: boolean = true;
  let guard: number = 0;
  while (changed && guard < 64) {
    guard += 1;
    changed = false;
    const defs: Map<number, InstrLoc[]> = collectDefs(body);
    const uses: Map<number, InstrLoc[]> = collectUses(body);

    // A global-alias local's storage IS the file-scope global
    // (Spec §17.18) — a Copy/Use transfer INTO an alias is a store with
    // runtime side effects, never a coalescable value transfer. The
    // dead-writer pass already protects alias dests; propagation must
    // too, or `S.field = value` / `COUNTER = COUNTER + 1` stores into
    // the global are silently deleted here (the alias has no MIR reads
    // to remap — its "use" is the store itself).
    const aliasDestLocals: Set<number> = new Set<number>();
    for (const local of body.locals) {
      if (local.globalDefId !== undefined) {
        aliasDestLocals.add(local.id);
      }
    }

    const candidates: Array<{ loc: InstrLoc; dest: number; src: number }> = [];
    for (let bi: number = 0; bi < body.blocks.length; bi += 1) {
      const block: BasicBlock = body.blocks[bi]!;
      for (let ii: number = 0; ii < block.instructions.length; ii += 1) {
        const instr: MirInstr = block.instructions[ii]!;
        const pair: Result<{ dest: number; src: number }, "NotTransfer"> = copyTransferOf(instr);
        if (!pair.ok) {
          continue;
        }
        if (aliasDestLocals.has(pair.value.dest)) {
          continue;
        }
        candidates.push({
          loc: { blockIdx: bi, instrIdx: ii },
          dest: pair.value.dest,
          src: pair.value.src,
        });
      }
    }

    for (const cand of candidates) {
      // Closure / async-block capture temps are referenced by codegen
      // site METADATA (the env-population and async-constructor argument
      // emission render `cap.captureLocalId` directly — no MIR
      // instruction names it). Remapping a capture temp's uses onto its
      // source would silently desynchronize that metadata and emit C
      // that reads an undeclared variable (Spec §12.1 `move async do`
      // move-captures hit exactly this). The capture temp's own
      // copy-assign must survive verbatim.
      if (closureCaptureLocalIds.has(cand.dest)) {
        continue;
      }
      if (
        !isPropagatable(
          body,
          cand.loc,
          cand.dest,
          cand.src,
          defs,
          uses,
          typeOf,
          interner,
          layout,
          checker,
        )
      ) {
        continue;
      }
      // Remap every place mentioning `dest` → `src`, then delete the copy.
      remapLocalInBody(body, cand.dest, cand.src);
      const block: BasicBlock = body.blocks[cand.loc.blockIdx]!;
      const nextInstrs: MirInstr[] = block.instructions.filter(
        (_instr: MirInstr, idx: number) => idx !== cand.loc.instrIdx,
      );
      // After remapping, Drop(src) may appear twice; dedupe within each block.
      (body.blocks as BasicBlock[])[cand.loc.blockIdx] = {
        id: block.id,
        instructions: dedupeDrops(nextInstrs),
      };
      changed = true;
      break; // rebuild defs/uses after each successful rewrite
    }
  }

  return body;
}

/**
 * Passes 2–3 — Remove locals that are never read (and strip pure ZST
 * noise), keeping params, the return slot, and Call destinations.
 *
 * @param body     - Body after copy propagation.
 * @param interner - Type interner.
 * @param layout   - Layout computer.
 * @param checker  - Signature checker (unused; reserved for finalizer checks).
 * @returns Body with dead / elidable ZST locals removed.
 */
function eliminateDeadAndZstLocals(
  body: MirBody,
  interner: TypeInterner,
  layout: CTypeLayout,
  checker: SignatureChecker,
  closureCaptureLocalIds: ReadonlySet<number>,
): MirBody {
  // First strip no-op ZST Assign/Copy/Move/Drop so those locals become unread.
  for (let bi: number = 0; bi < body.blocks.length; bi += 1) {
    const block: BasicBlock = body.blocks[bi]!;
    const kept: MirInstr[] = [];
    for (const instr of block.instructions) {
      if (isElidableZstNoise(instr, body, interner, layout)) {
        continue;
      }
      kept.push(instr);
    }
    (body.blocks as BasicBlock[])[bi] = { id: block.id, instructions: kept };
  }

  const readLocals: Set<number> = collectReadLocals(body, interner, layout, checker);
  const callDests: Set<number> = collectCallDests(body);
  // Global-alias locals (synthetic aliases for top-level `var static`
  // globals, Spec §17.18) must NEVER be treated as dead writers:
  // their writes are stores to file-scope globals, which have runtime
  // side effects even though the alias local itself is never read
  // (reads go through the global symbol, not the alias). Without this
  // protection, MirCleanup would delete `RNG_SEEDED = true` because
  // the alias local is write-only.
  const globalAliasLocals: Set<number> = new Set<number>();
  for (const local of body.locals) {
    if (local.globalDefId !== undefined) {
      globalAliasLocals.add(local.id);
    }
  }
  // Synchronous-defer completion-flag locals (Master Plan §17.9) are
  // write-only in the MIR — their only READ lives in the CStmtLowering
  // cleanup-block guard, which is emitted from the DeferSite registry,
  // not from any MIR instruction. Dead-local elimination must never
  // prune them (or their Assign instructions): the §17.9 cleanup block
  // would then reference an undeclared C variable.
  const deferFlagLocals: Set<number> = new Set<number>();
  for (const site of body.deferSites ?? []) {
    if (site.flagLocal !== undefined) {
      deferFlagLocals.add(site.flagLocal);
    }
  }
  // Drop-elaboration guard flags: the guarded `Drop`'s C
  // lowering reads them (`if (!_moved) finalize(...)`) but no MIR-level
  // read-tracking sees that reference — their raise/reset stores are
  // load-bearing and must survive the dead-writer pass exactly like the
  // §17.9 defer completion flags (probe p66c: the per-iteration guard
  // stayed permanently false after DSE ate the Move-site raise).
  const dropGuardFlagLocals: Set<number> = new Set<number>();
  for (const block of body.blocks) {
    for (const instr of block.instructions) {
      if (instr.kind === "Drop") {
        if (instr.guard !== undefined) {
          dropGuardFlagLocals.add(instr.guard);
        }
        if (instr.guardInitialized !== undefined) {
          dropGuardFlagLocals.add(instr.guardInitialized);
        }
      }
    }
  }
  const keep: Set<number> = new Set<number>();
  // Return slot + params always survive.
  keep.add(0);
  for (let p: number = 1; p <= body.argCount; p += 1) {
    keep.add(p);
  }
  for (const id of readLocals) {
    keep.add(id);
  }
  for (const id of callDests) {
    keep.add(id);
  }
  for (const id of globalAliasLocals) {
    keep.add(id);
  }
  for (const id of deferFlagLocals) {
    keep.add(id);
  }
  for (const id of dropGuardFlagLocals) {
    keep.add(id);
  }
  // Closure capture temps (Master Plan §17.7) are read by the C
  // codegen's env-population statements, NOT by any MIR instruction.
  // Without this, MirCleanup would delete the Borrow (`_l2 = &_l1`)
  // and the captured local (`_l1`), and the closure literal would
  // reference undeclared variables. Also keep their Borrow sources
  // (the captured variables themselves) by marking the capture temp's
  // Borrow place as kept.
  for (const id of closureCaptureLocalIds) {
    keep.add(id);
  }

  // Iterate: deleting a dead Borrow may make its place local unread.
  let changed: boolean = true;
  let guard: number = 0;
  while (changed && guard < 32) {
    guard += 1;
    changed = false;
    const liveReads: Set<number> = collectReadLocals(body, interner, layout, checker);
    const liveCalls: Set<number> = collectCallDests(body);
    for (let bi: number = 0; bi < body.blocks.length; bi += 1) {
      const block: BasicBlock = body.blocks[bi]!;
      const kept: MirInstr[] = [];
      for (const instr of block.instructions) {
        if (
          isDeadWriter(
            instr,
            liveReads,
            liveCalls,
            body.argCount,
            globalAliasLocals,
            closureCaptureLocalIds,
            deferFlagLocals,
            dropGuardFlagLocals,
          )
        ) {
          changed = true;
          continue;
        }
        kept.push(instr);
      }
      (body.blocks as BasicBlock[])[bi] = { id: block.id, instructions: kept };
    }
  }

  // Recompute keep from the final instruction stream.
  const finalReads: Set<number> = collectReadLocals(body, interner, layout, checker);
  const finalCalls: Set<number> = collectCallDests(body);
  // Drop-elaboration guard flags: the guarded `Drop`'s C
  // lowering reads them (`if (_init && !_moved) finalize(...)`) but no
  // MIR-level read-tracking sees that reference — keep them exactly like
  // the §17.9 defer completion flags.
  const dropGuardLocals: Set<number> = new Set<number>();
  for (const block of body.blocks) {
    for (const instr of block.instructions) {
      if (instr.kind === "Drop") {
        if (instr.guard !== undefined) {
          dropGuardLocals.add(instr.guard);
        }
        if (instr.guardInitialized !== undefined) {
          dropGuardLocals.add(instr.guardInitialized);
        }
      }
    }
  }
  const finalKeep: Set<number> = new Set<number>([0]);
  for (let p: number = 1; p <= body.argCount; p += 1) {
    finalKeep.add(p);
  }
  for (const id of finalReads) {
    finalKeep.add(id);
  }
  for (const id of finalCalls) {
    finalKeep.add(id);
  }
  for (const id of collectBorrowDests(body)) {
    finalKeep.add(id);
  }
  for (const id of globalAliasLocals) {
    finalKeep.add(id);
  }
  for (const id of deferFlagLocals) {
    finalKeep.add(id);
  }
  for (const id of dropGuardLocals) {
    finalKeep.add(id);
  }
  // Closure / async-block capture temps are read by the C codegen's
  // env-population and async-site emission (the async-block constructor
  // call's arguments are rendered from the site's `captures` metadata —
  // `cap.captureLocalId` — which no MIR instruction references), so
  // their DECLARATIONS must survive the locals-array filter exactly as
  // the dead-writer loop above preserves their definitions. Borrow-form
  // captures were already covered via `collectBorrowDests`; move-form
  // captures (`Assign(Use)` copies, Spec §12.1 `move async do`) were
  // not, and their frames then referenced undeclared C variables.
  for (const id of closureCaptureLocalIds) {
    finalKeep.add(id);
  }

  const newLocals: LocalDecl[] = body.locals.filter((l: LocalDecl) =>
    finalKeep.has(l.id as number),
  );
  // Preserve `defer` side blocks (Master Plan §17.14) through the
  // dead-local elimination rebuild.
  if (body.deferSites !== undefined) {
    return {
      locals: newLocals,
      argCount: body.argCount,
      blocks: body.blocks,
      deferSites: body.deferSites,
    };
  }
  return { locals: newLocals, argCount: body.argCount, blocks: body.blocks };
}

/**
 * Whether an instruction is a bare-local Copy or Assign(Use) transfer.
 *
 * @param instr - Instruction to inspect.
 * @returns Ok with `{ dest, src }` local ids, or Err `"NotTransfer"`.
 */
function copyTransferOf(instr: MirInstr): Result<{ dest: number; src: number }, "NotTransfer"> {
  if (instr.kind === "Copy") {
    if (!isBareLocal(instr.dest) || !isBareLocal(instr.src)) {
      return err("NotTransfer");
    }
    return ok({ dest: instr.dest.local, src: instr.src.local });
  }
  if (
    instr.kind === "Assign" &&
    instr.rvalue.kind === "Use" &&
    instr.rvalue.operand.kind === "Use"
  ) {
    if (!isBareLocal(instr.place) || !isBareLocal(instr.rvalue.operand.place)) {
      return err("NotTransfer");
    }
    return ok({
      dest: instr.place.local,
      src: instr.rvalue.operand.place.local,
    });
  }
  // v1: never coalesce Move (non-Copy double-finalize risk).
  return err("NotTransfer");
}

/**
 * Conservative safety check for remapping `dest` → `src` at `loc`.
 */
function isPropagatable(
  body: MirBody,
  loc: InstrLoc,
  dest: number,
  src: number,
  defs: Map<number, InstrLoc[]>,
  uses: Map<number, InstrLoc[]>,
  typeOf: (id: number) => TypeId | undefined,
  interner: TypeInterner,
  layout: CTypeLayout,
  checker: SignatureChecker,
): boolean {
  if (dest === src) {
    return false;
  }
  // Never coalesce into / out of the return slot or a parameter as dest.
  if (dest === 0 || (dest >= 1 && dest <= body.argCount)) {
    return false;
  }
  const destTy: TypeId | undefined = typeOf(dest);
  const srcTy: TypeId | undefined = typeOf(src);
  if (destTy === undefined || srcTy === undefined) {
    return false;
  }
  // Never coalesce across distinct TypeIds — that remaps Branch conditions
  // / returns onto the wrong C type (e.g. Bool temp ← Sum value).
  if (destTy !== srcTy) {
    return false;
  }
  const destRepr: TypeRepr = interner.resolve(destTy);
  const srcRepr: TypeRepr = interner.resolve(srcTy);
  // Error-poisoned locals all share one TypeId but lower to unrelated C
  // types; coalescing them produces `if (sum_struct)` / wrong returns.
  if (destRepr.kind === "Error" || srcRepr.kind === "Error") {
    return false;
  }
  // Belt-and-braces: C layouts must agree even when TypeIds match.
  try {
    if (layout.layoutOf(destTy).cTypeName !== layout.layoutOf(srcTy).cTypeName) {
      return false;
    }
  } catch {
    return false;
  }
  // `Copy` instructions require a Copy-safe type. Bare `Assign(Use)` is
  // how CfgBuilder lowers both Copy and move-into-binding; coalescing is
  // safe for either when unique-def / reachability hold and Drops are
  // deduped after remap (non-Copy `Move` instrs are never candidates).
  const instr: MirInstr = body.blocks[loc.blockIdx]!.instructions[loc.instrIdx]!;
  if (instr.kind === "Copy" && !isCopySafeType(destTy, interner, layout, checker)) {
    return false;
  }
  const destDefs: InstrLoc[] = defs.get(dest) ?? [];
  if (destDefs.length !== 1) {
    return false;
  }
  if (destDefs[0]!.blockIdx !== loc.blockIdx || destDefs[0]!.instrIdx !== loc.instrIdx) {
    return false;
  }

  const srcIsParam: boolean = src >= 1 && src <= body.argCount;
  const srcDefs: InstrLoc[] = defs.get(src) ?? [];
  const successors: Map<number, number[]> = buildSuccessors(body);

  if (srcIsParam) {
    // Param must not be reassigned anywhere.
    if (srcDefs.length > 0) {
      return false;
    }
  } else if (src === 0) {
    if (srcDefs.length !== 1) {
      return false;
    }
    if (!defReachesLoc(srcDefs[0]!, loc, successors)) {
      return false;
    }
  } else {
    if (srcDefs.length !== 1) {
      return false;
    }
    if (!defReachesLoc(srcDefs[0]!, loc, successors)) {
      return false;
    }
  }

  // Reject uses of dest that appear *before* the copy in the same block
  // (would read dest before it is defined).
  const destUses: InstrLoc[] = uses.get(dest) ?? [];
  for (const u of destUses) {
    if (u.blockIdx === loc.blockIdx && u.instrIdx < loc.instrIdx) {
      return false;
    }
  }

  return true;
}

/**
 * Build block → successor block indices from terminators.
 */
function buildSuccessors(body: MirBody): Map<number, number[]> {
  const blockIdToIdx: Map<number, number> = new Map();
  for (let i: number = 0; i < body.blocks.length; i += 1) {
    blockIdToIdx.set(body.blocks[i]!.id, i);
  }
  const succ: Map<number, number[]> = new Map();
  for (let bi: number = 0; bi < body.blocks.length; bi += 1) {
    const block: BasicBlock = body.blocks[bi]!;
    const outs: number[] = [];
    const term: MirInstr | undefined = block.instructions[block.instructions.length - 1];
    if (term !== undefined) {
      switch (term.kind) {
        case "Goto": {
          const t: number | undefined = blockIdToIdx.get(term.target);
          if (t !== undefined) {
            outs.push(t);
          }
          break;
        }
        case "Branch": {
          const t1: number | undefined = blockIdToIdx.get(term.then);
          const t2: number | undefined = blockIdToIdx.get(term.else);
          if (t1 !== undefined) {
            outs.push(t1);
          }
          if (t2 !== undefined) {
            outs.push(t2);
          }
          break;
        }
        case "Call": {
          const t: number | undefined = blockIdToIdx.get(term.next);
          if (t !== undefined) {
            outs.push(t);
          }
          if (term.unwind !== null) {
            const u: number | undefined = blockIdToIdx.get(term.unwind);
            if (u !== undefined) {
              outs.push(u);
            }
          }
          break;
        }
        case "Suspend": {
          const t: number | undefined = blockIdToIdx.get(term.resumeBlock);
          if (t !== undefined) {
            outs.push(t);
          }
          break;
        }
        case "Assign":
        case "Borrow":
        case "Move":
        case "Copy":
        case "Return":
        case "Drop":
          break;
        default: {
          const _exhaustive: never = term;
          void _exhaustive;
          break;
        }
      }
    }
    succ.set(bi, outs);
  }
  return succ;
}

/**
 * Whether definition at `def` reaches `use` (same-block index order, or
 * def's block can reach use's block without `use` reaching `def` first
 * in a way that places the def after the use).
 *
 * Conservative rule:
 * - Same block: def.instrIdx < use.instrIdx
 * - Else: def's block reaches use's block, and use's block does **not**
 *   reach def's block (acyclic dominance proxy). If both reach each
 *   other (loop), require same block only — refuse cross-block in loops.
 */
function defReachesLoc(def: InstrLoc, use: InstrLoc, successors: Map<number, number[]>): boolean {
  if (def.blockIdx === use.blockIdx) {
    return def.instrIdx < use.instrIdx;
  }
  const forward: boolean = blockReaches(def.blockIdx, use.blockIdx, successors);
  if (!forward) {
    return false;
  }
  const backward: boolean = blockReaches(use.blockIdx, def.blockIdx, successors);
  // Loop involving both blocks: refuse (would need a full domtree).
  if (backward) {
    return false;
  }
  return true;
}

/**
 * BFS reachability over block indices.
 */
function blockReaches(from: number, to: number, successors: Map<number, number[]>): boolean {
  if (from === to) {
    return true;
  }
  const seen: Set<number> = new Set([from]);
  const queue: number[] = [from];
  while (queue.length > 0) {
    const cur: number = queue.pop()!;
    for (const n of successors.get(cur) ?? []) {
      if (n === to) {
        return true;
      }
      if (!seen.has(n)) {
        seen.add(n);
        queue.push(n);
      }
    }
  }
  return false;
}

/**
 * Whether a type may be bit-copied without Drop / ownership concerns.
 */
function isCopySafeType(
  typeId: TypeId,
  interner: TypeInterner,
  layout: CTypeLayout,
  checker: SignatureChecker,
): boolean {
  const repr: TypeRepr = interner.resolve(typeId);
  if (
    repr.kind === "Primitive" ||
    repr.kind === "Void" ||
    repr.kind === "Never" ||
    repr.kind === "Ref" ||
    repr.kind === "Ptr"
  ) {
    return true;
  }
  if (repr.kind === "Error" || repr.kind === "TypeVar") {
    return false;
  }
  try {
    if (layout.layoutOf(typeId).isZst) {
      return true;
    }
  } catch {
    // Layout may throw for incomplete types; treat as non-Copy-safe.
    return false;
  }
  if (
    repr.kind === "Struct" ||
    repr.kind === "Enum" ||
    repr.kind === "Union" ||
    repr.kind === "Opaque"
  ) {
    const sig = checker.signatureOf(repr.defId);
    for (const attr of sig.attributes) {
      if (attr.name !== "derive") {
        continue;
      }
      for (const arg of attr.args) {
        if (arg.kind === "Path" && arg.path.segments[0]?.name === "Copy") {
          return true;
        }
      }
    }
    return false;
  }
  if (repr.kind === "EnumVariant") {
    const sig = checker.signatureOf(repr.enumDefId);
    for (const attr of sig.attributes) {
      if (attr.name !== "derive") {
        continue;
      }
      for (const arg of attr.args) {
        if (arg.kind === "Path" && arg.path.segments[0]?.name === "Copy") {
          return true;
        }
      }
    }
    return false;
  }
  if (repr.kind === "Tuple") {
    return repr.elems.every((e: TypeId) => isCopySafeType(e, interner, layout, checker));
  }
  if (repr.kind === "Array") {
    return isCopySafeType(repr.elem, interner, layout, checker);
  }
  if (repr.kind === "Span") {
    // Span is a {ptr,len} pair — bit-copyable like a fat pointer.
    return true;
  }
  if (repr.kind === "Maybe") {
    return isCopySafeType(repr.inner, interner, layout, checker);
  }
  // Fn / Sum / StructRecord / Any / Task / MutBypass — not Copy-safe in v1.
  return false;
}

/**
 * Collect write locations for each local (Assign/Move/Copy/Call/Borrow dest).
 */
function collectDefs(body: MirBody): Map<number, InstrLoc[]> {
  const map: Map<number, InstrLoc[]> = new Map();
  const add: (id: number, loc: InstrLoc) => void = (id: number, loc: InstrLoc): void => {
    const list: InstrLoc[] = map.get(id) ?? [];
    list.push(loc);
    map.set(id, list);
  };
  for (let bi: number = 0; bi < body.blocks.length; bi += 1) {
    const block: BasicBlock = body.blocks[bi]!;
    for (let ii: number = 0; ii < block.instructions.length; ii += 1) {
      const instr: MirInstr = block.instructions[ii]!;
      const loc: InstrLoc = { blockIdx: bi, instrIdx: ii };
      switch (instr.kind) {
        case "Assign":
          add(instr.place.local, loc);
          break;
        case "Move":
        case "Copy":
        case "Borrow":
          add(instr.dest.local, loc);
          break;
        case "Call":
          add(instr.dest.local, loc);
          break;
        case "Goto":
        case "Branch":
        case "Return":
        case "Drop":
        case "Suspend":
          break;
        default: {
          const _exhaustive: never = instr;
          void _exhaustive;
          break;
        }
      }
    }
  }
  return map;
}

/**
 * Collect read / address-taken locations for each local.
 */
function collectUses(body: MirBody): Map<number, InstrLoc[]> {
  const map: Map<number, InstrLoc[]> = new Map();
  const add: (id: number, loc: InstrLoc) => void = (id: number, loc: InstrLoc): void => {
    const list: InstrLoc[] = map.get(id) ?? [];
    list.push(loc);
    map.set(id, list);
  };
  const addPlace: (p: Place, loc: InstrLoc) => void = (p: Place, loc: InstrLoc): void => {
    add(p.local, loc);
    for (const proj of p.projections) {
      walkProjectionOperands(proj, (op: Operand) =>
        walkOperandLocals(op, (id: number) => add(id, loc)),
      );
    }
  };
  const addOperand: (op: Operand, loc: InstrLoc) => void = (op: Operand, loc: InstrLoc): void => {
    walkOperandLocals(op, (id: number) => add(id, loc));
  };

  for (let bi: number = 0; bi < body.blocks.length; bi += 1) {
    const block: BasicBlock = body.blocks[bi]!;
    for (let ii: number = 0; ii < block.instructions.length; ii += 1) {
      const instr: MirInstr = block.instructions[ii]!;
      const loc: InstrLoc = { blockIdx: bi, instrIdx: ii };
      switch (instr.kind) {
        case "Assign":
          walkRvalueLocals(instr.rvalue, (id: number) => add(id, loc));
          // Projected stores still "use" the base for address.
          if (instr.place.projections.length > 0) {
            addPlace(instr.place, loc);
          }
          break;
        case "Borrow":
          addPlace(instr.place, loc);
          break;
        case "Move":
        case "Copy":
          addPlace(instr.src, loc);
          if (instr.dest.projections.length > 0) {
            addPlace(instr.dest, loc);
          }
          break;
        case "Call":
          addOperand(instr.func, loc);
          for (const a of instr.args) {
            addOperand(a, loc);
          }
          break;
        case "Branch":
          addOperand(instr.cond, loc);
          break;
        case "Return":
          addOperand(instr.value, loc);
          break;
        case "Drop":
          addPlace(instr.place, loc);
          break;
        case "Goto":
        case "Suspend":
          break;
        default: {
          const _exhaustive: never = instr;
          void _exhaustive;
          break;
        }
      }
    }
  }
  return map;
}

/**
 * Locals that are read (or address-taken) by surviving instructions.
 *
 * Pure `Drop` of Copy-safe / ZST locals does not count as a read — those
 * drops lower to comments / no-ops and must not keep the local alive.
 */
function collectReadLocals(
  body: MirBody,
  interner: TypeInterner,
  layout: CTypeLayout,
  checker: SignatureChecker,
): Set<number> {
  const reads: Set<number> = new Set();
  const typeOf: (id: number) => TypeId | undefined = (id: number): TypeId | undefined =>
    body.locals.find((l: LocalDecl) => (l.id as number) === id)?.type;

  for (let bi: number = 0; bi < body.blocks.length; bi += 1) {
    const block: BasicBlock = body.blocks[bi]!;
    for (let ii: number = 0; ii < block.instructions.length; ii += 1) {
      const instr: MirInstr = block.instructions[ii]!;
      const loc: InstrLoc = { blockIdx: bi, instrIdx: ii };
      void loc;
      if (instr.kind === "Drop" && isBareLocal(instr.place)) {
        const id: number = instr.place.local;
        const ty: TypeId | undefined = typeOf(id);
        if (ty !== undefined && isCopySafeType(ty, interner, layout, checker)) {
          continue;
        }
        reads.add(id);
        continue;
      }
      // Reuse collectUses for this single instruction by scanning via a
      // temporary one-instruction body view — cheaper to walk directly:
      const before: number = reads.size;
      void before;
      const bump: (id: number) => void = (id: number): void => {
        reads.add(id);
      };
      const bumpPlace: (p: Place) => void = (p: Place): void => {
        bump(p.local);
        for (const proj of p.projections) {
          walkProjectionOperands(proj, (op: Operand) => walkOperandLocals(op, bump));
        }
      };
      switch (instr.kind) {
        case "Assign":
          walkRvalueLocals(instr.rvalue, bump);
          // Projected stores use the base and any Index/Subslice operands.
          if (instr.place.projections.length > 0) {
            bumpPlace(instr.place);
          }
          break;
        case "Borrow":
          bumpPlace(instr.place);
          break;
        case "Move":
        case "Copy":
          bumpPlace(instr.src);
          if (instr.dest.projections.length > 0) {
            bumpPlace(instr.dest);
          }
          break;
        case "Call":
          walkOperandLocals(instr.func, bump);
          for (const a of instr.args) {
            walkOperandLocals(a, bump);
          }
          break;
        case "Branch":
          walkOperandLocals(instr.cond, bump);
          break;
        case "Return":
          walkOperandLocals(instr.value, bump);
          break;
        case "Drop":
          bumpPlace(instr.place);
          break;
        case "Goto":
        case "Suspend":
          break;
        default: {
          const _exhaustive: never = instr;
          void _exhaustive;
          break;
        }
      }
    }
  }
  return reads;
}

/**
 * Locals that appear as Call destinations (must survive even if unread).
 */
function collectCallDests(body: MirBody): Set<number> {
  const dests: Set<number> = new Set();
  for (const block of body.blocks) {
    for (const instr of block.instructions) {
      if (instr.kind === "Call") {
        dests.add(instr.dest.local);
      }
    }
  }
  return dests;
}

/**
 * Locals that appear as Borrow destinations (must survive while the
 * Borrow instruction remains).
 */
function collectBorrowDests(body: MirBody): Set<number> {
  const dests: Set<number> = new Set();
  for (const block of body.blocks) {
    for (const instr of block.instructions) {
      if (instr.kind === "Borrow") {
        dests.add(instr.dest.local);
      }
    }
  }
  return dests;
}

/**
 * Remap every mention of `from` → `to` inside the body (in place).
 */
function remapLocalInBody(body: MirBody, from: number, to: number): void {
  const fromId: LocalId = makeLocalId(from);
  const toId: LocalId = makeLocalId(to);
  for (let bi: number = 0; bi < body.blocks.length; bi += 1) {
    const block: BasicBlock = body.blocks[bi]!;
    const remapped: MirInstr[] = block.instructions.map((instr: MirInstr) =>
      remapInstrLocal(instr, fromId, toId),
    );
    (body.blocks as BasicBlock[])[bi] = { id: block.id, instructions: remapped };
  }
  // Stamp survivor type from dest when src was Error-poisoned.
  const fromDecl: LocalDecl | undefined = body.locals.find(
    (l: LocalDecl) => (l.id as number) === from,
  );
  const toDecl: LocalDecl | undefined = body.locals.find((l: LocalDecl) => (l.id as number) === to);
  if (fromDecl !== undefined && toDecl !== undefined) {
    // Prefer keeping `to`'s type; nothing to stamp unless we want dest's
    // more precise type — leave as-is (refineErrorTypedLocals still runs).
    void fromDecl;
  }
}

/**
 * Remove duplicate `Drop` of the same bare local within one instruction list.
 */
function dedupeDrops(instrs: readonly MirInstr[]): MirInstr[] {
  const seenBareDrops: Set<number> = new Set();
  const out: MirInstr[] = [];
  for (const instr of instrs) {
    if (instr.kind === "Drop" && isBareLocal(instr.place)) {
      const id: number = instr.place.local;
      if (seenBareDrops.has(id)) {
        continue;
      }
      seenBareDrops.add(id);
    }
    out.push(instr);
  }
  return out;
}

/**
 * Whether an instruction is pure ZST Assign/Copy/Move/Drop noise.
 */
function isElidableZstNoise(
  instr: MirInstr,
  body: MirBody,
  interner: TypeInterner,
  layout: CTypeLayout,
): boolean {
  const localType: (id: number) => TypeId | undefined = (id: number): TypeId | undefined =>
    body.locals.find((l: LocalDecl) => (l.id as number) === id)?.type;

  // Global-alias locals (synthetic aliases for top-level `var static`
  // globals, Spec §17.18) represent file-scope global storage. Their
  // writes are runtime-visible stores that must NEVER be elided as
  // ZST noise, even if the alias local's type happens to be a ZST
  // (the global's storage is real regardless of the local's view).
  const isGlobalAlias: (id: number) => boolean = (id: number): boolean => {
    const decl: LocalDecl | undefined = body.locals.find((l: LocalDecl) => (l.id as number) === id);
    return decl !== undefined && decl.globalDefId !== undefined;
  };

  const isZstLocal: (id: number) => boolean = (id: number): boolean => {
    const ty: TypeId | undefined = localType(id);
    if (ty === undefined) {
      return false;
    }
    const repr: TypeRepr = interner.resolve(ty);
    if (repr.kind === "Void" || repr.kind === "Never") {
      return true;
    }
    try {
      return layout.layoutOf(ty).isZst;
    } catch {
      return false;
    }
  };

  // If the instruction's destination is a global-alias local, never
  // treat it as elidable ZST noise (the store must reach the C codegen).
  if (
    (instr.kind === "Assign" && isBareLocal(instr.place) && isGlobalAlias(instr.place.local)) ||
    ((instr.kind === "Copy" || instr.kind === "Move" || instr.kind === "Borrow") &&
      isBareLocal(instr.dest) &&
      isGlobalAlias(instr.dest.local))
  ) {
    return false;
  }

  switch (instr.kind) {
    case "Drop":
      return isBareLocal(instr.place) && isZstLocal(instr.place.local);
    case "Copy":
    case "Move":
      return (
        isBareLocal(instr.dest) &&
        isBareLocal(instr.src) &&
        isZstLocal(instr.dest.local) &&
        isZstLocal(instr.src.local)
      );
    case "Assign":
      if (!isBareLocal(instr.place) || !isZstLocal(instr.place.local)) {
        return false;
      }
      // ZST dest: elide Use/Null/Aggregate-empty style assigns.
      if (instr.rvalue.kind === "Use" || instr.rvalue.kind === "Null") {
        return true;
      }
      if (instr.rvalue.kind === "Aggregate" && instr.rvalue.fields.length === 0) {
        return true;
      }
      return true;
    case "Borrow":
    case "Call":
    case "Goto":
    case "Branch":
    case "Return":
    case "Suspend":
      return false;
    default: {
      const _exhaustive: never = instr;
      void _exhaustive;
      return false;
    }
  }
}

/**
 * Whether an instruction only writes / drops a dead (never-read, non-Call,
 * non-Borrow-dest) local that is not the return slot or a parameter.
 */
function isDeadWriter(
  instr: MirInstr,
  readLocals: Set<number>,
  callDests: Set<number>,
  argCount: number,
  globalAliasLocals: Set<number>,
  closureCaptureLocalIds: ReadonlySet<number>,
  deferFlagLocals: ReadonlySet<number>,
  dropGuardFlagLocals: ReadonlySet<number>,
): boolean {
  const isUnreadNonEssential: (id: number) => boolean = (id: number): boolean => {
    if (id === 0 || (id >= 1 && id <= argCount)) {
      return false;
    }
    // Call destinations must survive (side-effecting call still needs a
    // C destination, or at least the Call instr must remain). Borrow
    // destinations are NOT protected here — unread Borrow instrs are
    // deleted wholesale below.
    if (readLocals.has(id) || callDests.has(id)) {
      return false;
    }
    // Global-alias locals (synthetic aliases for top-level `var static`
    // globals, Spec §17.18) represent file-scope global storage. Their
    // writes are runtime-visible stores that must never be elided as
    // dead, even though the alias local itself is never read (reads go
    // through the global symbol). Without this, `RNG_SEEDED = true`
    // would be deleted because the alias is write-only.
    if (globalAliasLocals.has(id)) {
      return false;
    }
    // Closure capture temps (Master Plan §17.7) are read by the C
    // codegen's env-population statements. MirCleanup must not delete
    // their Borrow instructions or the captured variables they borrow.
    if (closureCaptureLocalIds.has(id)) {
      return false;
    }
    // §17.9 defer completion-flag locals are read by the CStmtLowering
    // cleanup-block guard (emitted from the DeferSite registry, not from
    // MIR). Their arm/set writes are load-bearing and must survive.
    if (deferFlagLocals.has(id)) {
      return false;
    }
    // Drop-elaboration guard flags are read by the guarded
    // `Drop`'s C conditional — same codegen-visible registry shape as
    // the defer flags; their raise/reset stores must survive.
    if (dropGuardFlagLocals.has(id)) {
      return false;
    }
    return true;
  };

  switch (instr.kind) {
    case "Assign":
      return isBareLocal(instr.place) && isUnreadNonEssential(instr.place.local);
    case "Copy":
    case "Move":
      return isBareLocal(instr.dest) && isUnreadNonEssential(instr.dest.local);
    case "Borrow":
      return isBareLocal(instr.dest) && isUnreadNonEssential(instr.dest.local);
    case "Drop":
      return isBareLocal(instr.place) && isUnreadNonEssential(instr.place.local);
    case "Call":
    case "Goto":
    case "Branch":
    case "Return":
    case "Suspend":
      return false;
    default: {
      const _exhaustive: never = instr;
      void _exhaustive;
      return false;
    }
  }
}

function isBareLocal(p: Place): boolean {
  return p.projections.length === 0;
}

function walkOperandLocals(op: Operand, visit: (id: number) => void): void {
  if (op.kind === "Use") {
    visit(op.place.local);
    for (const proj of op.place.projections) {
      walkProjectionOperands(proj, (inner: Operand) => walkOperandLocals(inner, visit));
    }
  }
}

function walkProjectionOperands(proj: Projection, visit: (op: Operand) => void): void {
  switch (proj.kind) {
    case "Index":
      visit(proj.offset);
      break;
    case "Subslice":
      visit(proj.from);
      visit(proj.to);
      break;
    case "Field":
    case "Deref":
    case "Downcast":
      break;
    default: {
      const _exhaustive: never = proj;
      void _exhaustive;
      break;
    }
  }
}

function walkRvalueLocals(rv: Rvalue, visit: (id: number) => void): void {
  switch (rv.kind) {
    case "Use":
      walkOperandLocals(rv.operand, visit);
      break;
    case "BinOp":
      walkOperandLocals(rv.lhs, visit);
      walkOperandLocals(rv.rhs, visit);
      break;
    case "UnaryOp":
    case "Cast":
    case "Len":
    case "Discriminant":
      walkOperandLocals(rv.operand, visit);
      break;
    case "Ref":
    case "Ptr":
      visit(rv.place.local);
      for (const proj of rv.place.projections) {
        walkProjectionOperands(proj, (op: Operand) => walkOperandLocals(op, visit));
      }
      break;
    case "Aggregate":
      for (const f of rv.fields) {
        walkOperandLocals(f, visit);
      }
      break;
    case "Repeat":
      walkOperandLocals(rv.operand, visit);
      break;
    case "Null":
      break;
    default: {
      const _exhaustive: never = rv;
      void _exhaustive;
      break;
    }
  }
}

function cloneInstr(instr: MirInstr): MirInstr {
  // Structured clone via remap-to-same-ids (allocates new place objects).
  return remapInstrLocal(instr, makeLocalId(-1), makeLocalId(-1));
}

/**
 * Remap `from` → `to` inside one instruction. When `from` is `-1`, this
 * acts as a deep clone (no id matches).
 */
function remapInstrLocal(instr: MirInstr, from: LocalId, to: LocalId): MirInstr {
  const rp: (p: Place) => Place = (p: Place): Place => remapPlace(p, from, to);
  const ro: (o: Operand) => Operand = (o: Operand): Operand => remapOperand(o, from, to);
  const rr: (r: Rvalue) => Rvalue = (r: Rvalue): Rvalue => remapRvalue(r, from, to);

  switch (instr.kind) {
    case "Assign": {
      const base = { kind: "Assign" as const, place: rp(instr.place), rvalue: rr(instr.rvalue) };
      return instr.span === undefined ? base : { ...base, span: instr.span };
    }
    case "Borrow": {
      const base = {
        kind: "Borrow" as const,
        dest: rp(instr.dest),
        place: rp(instr.place),
        mode: instr.mode,
      };
      return instr.span === undefined ? base : { ...base, span: instr.span };
    }
    case "Move": {
      const base = { kind: "Move" as const, dest: rp(instr.dest), src: rp(instr.src) };
      return instr.span === undefined ? base : { ...base, span: instr.span };
    }
    case "Copy": {
      const base = { kind: "Copy" as const, dest: rp(instr.dest), src: rp(instr.src) };
      return instr.span === undefined ? base : { ...base, span: instr.span };
    }
    case "Call": {
      const base = {
        kind: "Call" as const,
        dest: rp(instr.dest),
        func: ro(instr.func),
        args: instr.args.map(ro),
        next: instr.next,
        unwind: instr.unwind,
      };
      return instr.span === undefined ? base : { ...base, span: instr.span };
    }
    case "Goto": {
      const base = { kind: "Goto" as const, target: instr.target };
      return instr.span === undefined ? base : { ...base, span: instr.span };
    }
    case "Branch": {
      const base = {
        kind: "Branch" as const,
        cond: ro(instr.cond),
        then: instr.then,
        else: instr.else,
      };
      return instr.span === undefined ? base : { ...base, span: instr.span };
    }
    case "Return": {
      const base = { kind: "Return" as const, value: ro(instr.value) };
      return instr.span === undefined ? base : { ...base, span: instr.span };
    }
    case "Drop": {
      // Preserve the drop-elaboration guards: the C
      // lowering skips the finalizer when the moved guard holds; a
      // rebuild that dropped them would finalize moved-from storage.
      const base = {
        kind: "Drop" as const,
        place: rp(instr.place),
        ...(instr.guard !== undefined ? { guard: instr.guard } : {}),
        ...(instr.guardInitialized !== undefined
          ? { guardInitialized: instr.guardInitialized }
          : {}),
      };
      return instr.span === undefined ? base : { ...base, span: instr.span };
    }
    case "Suspend": {
      // Preserve the cancellation-shielding flag (Spec §12.3). The C
      // async lowering reads `shielded` AFTER this cleanup clone, so
      // dropping it here would emit cancellation checks inside shielded
      // regions of every cleaned async body.
      const base: {
        readonly kind: "Suspend";
        readonly resumeBlock: BlockId;
        readonly shielded?: boolean;
      } = { kind: "Suspend", resumeBlock: instr.resumeBlock };
      const withShielded: {
        readonly kind: "Suspend";
        readonly resumeBlock: BlockId;
        readonly shielded?: boolean;
      } = instr.shielded === true ? { ...base, shielded: true } : base;
      return instr.span === undefined ? withShielded : { ...withShielded, span: instr.span };
    }
    default: {
      const _exhaustive: never = instr;
      return _exhaustive;
    }
  }
}

function remapPlace(p: Place, from: LocalId, to: LocalId): Place {
  const local: LocalId = (p.local as number) === (from as number) ? to : p.local;
  return {
    local,
    projections: p.projections.map((proj: Projection) => remapProjection(proj, from, to)),
  };
}

function remapProjection(proj: Projection, from: LocalId, to: LocalId): Projection {
  switch (proj.kind) {
    case "Field":
    case "Deref":
    case "Downcast":
      return proj;
    case "Index":
      return { kind: "Index", offset: remapOperand(proj.offset, from, to) };
    case "Subslice":
      return {
        kind: "Subslice",
        from: remapOperand(proj.from, from, to),
        to: remapOperand(proj.to, from, to),
      };
    default: {
      const _exhaustive: never = proj;
      return _exhaustive;
    }
  }
}

function remapOperand(op: Operand, from: LocalId, to: LocalId): Operand {
  if (op.kind === "Const") {
    return op;
  }
  return { kind: "Use", place: remapPlace(op.place, from, to) };
}

function remapRvalue(rv: Rvalue, from: LocalId, to: LocalId): Rvalue {
  switch (rv.kind) {
    case "Use":
      return { kind: "Use", operand: remapOperand(rv.operand, from, to) };
    case "BinOp":
      return {
        kind: "BinOp",
        op: rv.op,
        lhs: remapOperand(rv.lhs, from, to),
        rhs: remapOperand(rv.rhs, from, to),
        type: rv.type,
      };
    case "UnaryOp":
      return {
        kind: "UnaryOp",
        op: rv.op,
        operand: remapOperand(rv.operand, from, to),
        type: rv.type,
      };
    case "Cast":
      return { kind: "Cast", operand: remapOperand(rv.operand, from, to), type: rv.type };
    case "Ref":
      return { kind: "Ref", place: remapPlace(rv.place, from, to), mutable: rv.mutable };
    case "Ptr":
      return { kind: "Ptr", place: remapPlace(rv.place, from, to) };
    case "Len":
      return { kind: "Len", operand: remapOperand(rv.operand, from, to) };
    case "Discriminant":
      return { kind: "Discriminant", operand: remapOperand(rv.operand, from, to) };
    case "Aggregate":
      return {
        kind: "Aggregate",
        ty: rv.ty,
        fields: rv.fields.map((f: Operand) => remapOperand(f, from, to)),
      };
    case "Repeat":
      return {
        kind: "Repeat",
        operand: remapOperand(rv.operand, from, to),
        count: rv.count,
        type: rv.type,
      };
    case "Null":
      return rv;
    default: {
      const _exhaustive: never = rv;
      return _exhaustive;
    }
  }
}
