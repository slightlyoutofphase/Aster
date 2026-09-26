/**
 * @file CInline.ts
 * @module asterc.phase10_codegen_c.c_inline
 *
 * Conservative `@inline` MIR-to-MIR expansion.
 *
 * `@inline` is parsed and validated (Phase 7), serialized into AMU Section 5
 * (Spec §14.3.1), and — before this module existed — emitted as an ordinary
 * standalone C definition whose call sites remained ordinary calls. This
 * module closes that gap with a "conservative, explicit-hint-only"
 * design:
 *
 * - **Only explicit `@inline` callees are ever expanded.** There is no
 *   spontaneous inlining; the attribute is the sole trigger.
 * - **Single-level expansion.** The instructions copied out of a callee are
 *   never re-scanned for further expansion. Recursive `@inline` functions
 *   and `@inline`-calling-`@inline` chains therefore terminate by
 *   construction (each call site is examined exactly once) and code growth
 *   is bounded by one body copy per call site.
 * - **Fallible expansion keeps the call.** Every disqualifying property of
 *   a callee or a call site simply leaves the runtime call in place, which
 *   is the correct output. The pass never fails compilation.
 *
 * Callee eligibility (enforced by the driver-supplied resolver in
 * `CCodegen`, see {@link applyInlineExpansion}):
 *
 * 1. carries the `@inline` attribute and is a real (non-extern) function;
 * 2. is not `const` / `meta` (those paths have their own compile-time
 *    machinery: CTFE folding and meta expansion respectively);
 * 3. is neither generic nor an unspecialized generic-template method —
 *    monomorphized call sites keep their runtime calls;
 * 4. does not raise, is not `async`, and does not move `Task[T]` values
 *    through its signature (review sequencing: async/raising/Task-linear
 *    callees are rejected outright);
 * 5. has no closure sites, async-block sites, or reflection (TypeInfo
 *    accessor) registrations — those artifacts are registered per-function
 *    by the enclosing emission and cannot be transplanted into a caller;
 * 6. body contains no `defer` sites, no `Suspend`, and no call carrying an
 *    unwind edge — the copied region can never diverge into a caller
 *    `handle` path;
 * 7. is not the caller itself (no self-expansion).
 *
 * Call-site eligibility (enforced here): the call is a direct `GlobalRef`
 * callee with a bare-local destination and an argument count matching the
 * callee's parameter count. A call site that carries an unwind edge is
 * still expandable: every eligible callee is non-raising by construction,
 * and the C emission realizes unwind edges **only** for raising callees
 * (a `Result`-record error check); for a non-raising callee the edge is
 * dead bookkeeping that produces no C error path, so removing the call
 * cannot remove observable behavior. Runtime panics inside the expanded
 * region propagate through the setjmp/longjmp cleanup chain exactly as
 * they did through the standalone callee frame, and the callee's own
 * `panic` terminators are preserved verbatim (see below).
 *
 * Expansion shape — for a call in block `B` (a terminator, so it is the
 * block's last instruction):
 *
 * ```text
 * B:  [prefix;] p1 = arg1; …; pN = argN; goto callee_entry'
 * …   (callee blocks appended, locals/blocks offset-remapped)
 * R:  …; dest = ret; goto B.next          // callee `Return` rewritten
 * P:  …; return <Never>                   // callee `panic` kept verbatim
 * ```
 *
 * Parameter locals are materialized with ordinary `Assign` instructions so
 * the existing assignment lowering (casts, composite `memcpy`, spans)
 * applies unchanged, and value/move semantics are identical to the C ABI
 * by-value call the instruction replaces. Each callee `Return(operand)`
 * becomes `Assign(dest, operand)` + `Goto(call.next)`, preserving the
 * continuation edge the `Call` terminator used to carry. A `Return` of the
 * `Never` terminator (CfgBuilder's lowering of `panic`) is kept verbatim:
 * the statement lowering emits the same non-returning `aster_panic` call it
 * emits for any other body, so panics inside expanded regions still abort.
 *
 * The pass mutates a **clone** of the caller body (the same discipline as
 * the CTFE fold in `CtfeFold.ts`); cached `mir_of` / AMU MIR of the caller
 * and of every callee is never touched. Downstream, `cleanupMirBody` runs
 * on the expanded clone, so dead parameter copies, single-use temporaries,
 * and unreferenced continuation blocks are cleaned up by the existing
 * passes.
 */

import type {
  BasicBlock,
  LocalDecl,
  MirBody,
  MirInstr,
  Operand,
  Place,
  Projection,
  Rvalue,
} from "../mir/MirNodes";
import { makeBlockId, makeLocalId, place } from "../mir/MirNodes";
import type { DefId } from "../common/Symbol";
import type { TypeId } from "../common/Types";
import { type Result } from "../common/Result";

/**
 * Callee resolver supplied by `CCodegen`.
 *
 * @param calleeDefId - The `GlobalRef` DefId of a direct call's callee.
 * @returns `ok` with the callee's MIR body when the callee satisfies
 *          every eligibility rule, or `err` with the
 *          disqualifying reason (the runtime call is kept — ineligibility
 *          is a legitimate outcome, not a failure of the pass).
 */
export type InlineCalleeResolver = (calleeDefId: DefId) => Result<MirBody, string>;

/**
 * Whether the given MIR type id denotes the `Never` type.
 *
 * Supplied by the owner (`CCodegen`) so this module stays free of interner
 * plumbing; `Never` is the type CfgBuilder stamps on the `panic` return
 * terminator.
 */
export type NeverTypePredicate = (typeId: TypeId) => boolean;

/**
 * Whether a `Call` instruction is a structurally expandable inline site.
 *
 * Structural only: the semantic eligibility of the callee is delegated to
 * the resolver. A call whose destination has projections, or whose
 * argument count disagrees with the callee body, is left untouched. A
 * call-site unwind edge does NOT disqualify the site: eligible callees
 * are non-raising, and the C emission only realizes unwind edges for
 * raising callees (see the module documentation for the full
 * deadness argument).
 *
 * @param instr      - The candidate instruction (must be a `Call`).
 * @param calleeBody - The resolved eligible callee body.
 * @returns `true` when the call site shape permits expansion.
 */
function callSiteIsExpandable(instr: MirInstr, calleeBody: MirBody): boolean {
  if (instr.kind !== "Call") {
    return false;
  }
  if (instr.dest.projections.length !== 0) {
    return false;
  }
  if (instr.args.length !== calleeBody.argCount) {
    return false;
  }
  // The callee body must carry the conventional local layout (local 0 is
  // the return slot, locals 1..argCount are the parameters) for the
  // parameter materialization below to address the right locals.
  if (calleeBody.locals.length < calleeBody.argCount + 1) {
    return false;
  }
  return true;
}

/**
 * Remap one {@link Place} from callee-local space into the expanded caller
 * space.
 *
 * @param p            - Callee-space place.
 * @param localOffset  - Added to every local id.
 * @param remapOperand - Applied to operands nested in projections.
 * @returns The caller-space place.
 */
function remapPlace(p: Place, localOffset: number, remapOperand: (op: Operand) => Operand): Place {
  const projections: Projection[] = p.projections.map((proj: Projection): Projection => {
    switch (proj.kind) {
      case "Field":
      case "Deref":
      case "Downcast":
        return proj;
      case "Index":
        return { kind: "Index", offset: remapOperand(proj.offset) };
      case "Subslice":
        return {
          kind: "Subslice",
          from: remapOperand(proj.from),
          to: remapOperand(proj.to),
        };
      default: {
        const _exhaustive: never = proj;
        void _exhaustive;
        return proj;
      }
    }
  });
  return place(makeLocalId((p.local as number) + localOffset), projections);
}

/**
 * Whether a `Return` operand is the `Never` terminator produced by `panic`.
 *
 * Mirrors `CStmtLowering.operandIsNever`: `Const(Null, Never)` for the
 * constant form, and the base local's declared type for the use form. A
 * `Never` return must survive expansion verbatim so the emitted C keeps
 * aborting instead of falling into the call's continuation block.
 *
 * @param value          - The return operand (callee space).
 * @param calleeBody     - The callee body (for local type lookup).
 * @param isNeverType    - The `Never` type predicate.
 * @param localOffset    - Offset applied to callee locals (the caller-space
 *                         copy of the callee's locals is already appended).
 * @returns `true` when the operand is the `panic` terminator.
 */
function returnOperandIsNever(
  value: Operand,
  calleeBody: MirBody,
  isNeverType: NeverTypePredicate,
  localOffset: number,
): boolean {
  if (value.kind === "Const") {
    if (value.value.kind === "Int" || value.value.kind === "Float" || value.value.kind === "Null") {
      return isNeverType(value.value.type);
    }
    return false;
  }
  const localId: number = value.place.local;
  const decl: LocalDecl | undefined =
    localId < calleeBody.locals.length ? calleeBody.locals[localId] : undefined;
  if (decl === undefined) {
    return false;
  }
  void localOffset;
  return isNeverType(decl.type);
}

/**
 * Expand every eligible `@inline` call site in a cloned caller body.
 *
 * Only the body's ORIGINAL block range is scanned: blocks appended by an
 * expansion (copied callee bodies) are deliberately not re-scanned, which
 * bounds the pass to single-level expansion and makes recursive `@inline`
 * harmless. Each expanded site appends the callee's offset-remapped blocks
 * and rewrites the call block's terminator into the parameter
 * materializations plus a `Goto` to the callee entry.
 *
 * @param body         - The cloned caller body (mutated in place).
 * @param resolve      - The callee eligibility resolver.
 * @param isNeverType  - The `Never` type predicate (panic detection).
 * @returns `true` when at least one call site was expanded.
 */
export function applyInlineExpansion(
  body: MirBody,
  resolve: InlineCalleeResolver,
  isNeverType: NeverTypePredicate,
): boolean {
  const originalBlockCount: number = body.blocks.length;
  let changed: boolean = false;
  for (let bi: number = 0; bi < originalBlockCount; bi += 1) {
    const block: BasicBlock = body.blocks[bi]!;
    const instrs: readonly MirInstr[] = block.instructions;
    if (instrs.length === 0) {
      continue;
    }
    const last: MirInstr = instrs[instrs.length - 1]!;
    if (last.kind !== "Call") {
      continue;
    }
    const func: Operand = last.func;
    if (func.kind !== "Const" || func.value.kind !== "GlobalRef") {
      continue;
    }
    const calleeBodyRes: Result<MirBody, string> = resolve(func.value.defId);
    if (!calleeBodyRes.ok) {
      continue;
    }
    const calleeBody: MirBody = calleeBodyRes.value;
    if (!callSiteIsExpandable(last, calleeBody)) {
      continue;
    }
    const localOffset: number = body.locals.length;
    const blockOffset: number = body.blocks.length;
    // 1. Append offset-remapped copies of the callee's local declarations.
    //    All optional fields (span, globalDefId static aliases, envMapping)
    //    are preserved; static-alias locals keep pointing at their global.
    const newLocals: LocalDecl[] = calleeBody.locals.map((l: LocalDecl): LocalDecl => ({
      ...l,
      id: makeLocalId((l.id as number) + localOffset),
    }));
    (body.locals as LocalDecl[]).push(...newLocals);
    // 2. Build the remapper for callee-space instructions. `destPlace` and
    //    `continuationBlock` are caller-space by definition and are used
    //    verbatim when a callee `Return` is rewritten.
    const destPlace: Place = last.dest;
    const continuationBlock = last.next;
    const remapOperand = (op: Operand): Operand => {
      if (op.kind === "Use") {
        return { kind: "Use", place: remapPlace(op.place, localOffset, remapOperand) };
      }
      return op;
    };
    const remapRvalue = (rv: Rvalue): Rvalue => {
      switch (rv.kind) {
        case "Use":
          return { kind: "Use", operand: remapOperand(rv.operand) };
        case "BinOp":
          return {
            kind: "BinOp",
            op: rv.op,
            lhs: remapOperand(rv.lhs),
            rhs: remapOperand(rv.rhs),
            type: rv.type,
          };
        case "UnaryOp":
          return { kind: "UnaryOp", op: rv.op, operand: remapOperand(rv.operand), type: rv.type };
        case "Cast":
          return { kind: "Cast", operand: remapOperand(rv.operand), type: rv.type };
        case "Ref":
          return {
            kind: "Ref",
            place: remapPlace(rv.place, localOffset, remapOperand),
            mutable: rv.mutable,
          };
        case "Ptr":
          return { kind: "Ptr", place: remapPlace(rv.place, localOffset, remapOperand) };
        case "Len":
          return { kind: "Len", operand: remapOperand(rv.operand) };
        case "Discriminant":
          return { kind: "Discriminant", operand: remapOperand(rv.operand) };
        case "Aggregate":
          return { kind: "Aggregate", ty: rv.ty, fields: rv.fields.map(remapOperand) };
        case "Repeat":
          return {
            kind: "Repeat",
            operand: remapOperand(rv.operand),
            count: rv.count,
            type: rv.type,
          };
        case "Null":
          return rv;
        default: {
          const _exhaustive: never = rv;
          void _exhaustive;
          return rv;
        }
      }
    };
    const remapInstr = (instr: MirInstr): readonly MirInstr[] => {
      switch (instr.kind) {
        case "Assign":
          return [
            {
              kind: "Assign",
              place: remapPlace(instr.place, localOffset, remapOperand),
              rvalue: remapRvalue(instr.rvalue),
              ...(instr.span !== undefined ? { span: instr.span } : {}),
            },
          ];
        case "Borrow":
          return [
            {
              kind: "Borrow",
              dest: remapPlace(instr.dest, localOffset, remapOperand),
              place: remapPlace(instr.place, localOffset, remapOperand),
              mode: instr.mode,
              ...(instr.span !== undefined ? { span: instr.span } : {}),
            },
          ];
        case "Move":
          return [
            {
              kind: "Move",
              dest: remapPlace(instr.dest, localOffset, remapOperand),
              src: remapPlace(instr.src, localOffset, remapOperand),
              ...(instr.span !== undefined ? { span: instr.span } : {}),
            },
          ];
        case "Copy":
          return [
            {
              kind: "Copy",
              dest: remapPlace(instr.dest, localOffset, remapOperand),
              src: remapPlace(instr.src, localOffset, remapOperand),
              ...(instr.span !== undefined ? { span: instr.span } : {}),
            },
          ];
        case "Call":
          // Callee-internal calls never carry unwind edges (eligibility
          // rule 9); the defensive remap keeps the invariant explicit.
          return [
            {
              kind: "Call",
              dest: remapPlace(instr.dest, localOffset, remapOperand),
              func: remapOperand(instr.func),
              args: instr.args.map(remapOperand),
              next: makeBlockId((instr.next as number) + blockOffset),
              unwind:
                instr.unwind === null ? null : makeBlockId((instr.unwind as number) + blockOffset),
              ...(instr.span !== undefined ? { span: instr.span } : {}),
            },
          ];
        case "Goto":
          return [
            {
              kind: "Goto",
              target: makeBlockId((instr.target as number) + blockOffset),
              ...(instr.span !== undefined ? { span: instr.span } : {}),
            },
          ];
        case "Branch":
          return [
            {
              kind: "Branch",
              cond: remapOperand(instr.cond),
              then: makeBlockId((instr.then as number) + blockOffset),
              else: makeBlockId((instr.else as number) + blockOffset),
              ...(instr.span !== undefined ? { span: instr.span } : {}),
            },
          ];
        case "Return": {
          if (returnOperandIsNever(instr.value, calleeBody, isNeverType, localOffset)) {
            // `panic` terminator: keep aborting instead of continuing into
            // the call's continuation block.
            return [instr];
          }
          const assignBase = {
            kind: "Assign" as const,
            place: destPlace,
            rvalue: { kind: "Use" as const, operand: remapOperand(instr.value) },
          };
          return [
            instr.span === undefined ? assignBase : { ...assignBase, span: instr.span },
            { kind: "Goto", target: continuationBlock },
          ];
        }
        case "Drop":
          return [
            {
              kind: "Drop",
              place: remapPlace(instr.place, localOffset, remapOperand),
              // The guard locals are callee-space locals — remap them by
              // the same offset so they land on the appended (declared)
              // copies, not on undeclared caller ids.
              ...(instr.guard !== undefined
                ? { guard: makeLocalId((instr.guard as number) + localOffset) }
                : {}),
              ...(instr.guardInitialized !== undefined
                ? {
                    guardInitialized: makeLocalId((instr.guardInitialized as number) + localOffset),
                  }
                : {}),
              ...(instr.span !== undefined ? { span: instr.span } : {}),
            },
          ];
        case "Suspend":
          // Unreachable for eligible callees (eligibility rule 9); the
          // defensive remap keeps the block graph consistent if the guard
          // ever changes.
          return [
            {
              kind: "Suspend",
              resumeBlock: makeBlockId((instr.resumeBlock as number) + blockOffset),
              ...(instr.shielded === true ? { shielded: true } : {}),
              ...(instr.span !== undefined ? { span: instr.span } : {}),
            },
          ];
        default: {
          const _exhaustive: never = instr;
          void _exhaustive;
          return [instr];
        }
      }
    };
    const newBlocks: BasicBlock[] = calleeBody.blocks.map((b: BasicBlock): BasicBlock => ({
      id: makeBlockId((b.id as number) + blockOffset),
      instructions: b.instructions.flatMap((i: MirInstr): readonly MirInstr[] => remapInstr(i)),
    }));
    // 3. Rewrite the call block: everything before the call, then the
    //    parameter materializations (caller-space argument operands into
    //    the callee's remapped parameter locals), then the entry Goto.
    //    The Call was the block's terminator, so nothing follows it.
    const prefix: readonly MirInstr[] = instrs.slice(0, -1);
    const argAssigns: MirInstr[] = last.args.map((a: Operand, idx: number): MirInstr => ({
      kind: "Assign",
      place: place(makeLocalId(1 + idx + localOffset)),
      rvalue: { kind: "Use", operand: a },
      ...(last.span !== undefined ? { span: last.span } : {}),
    }));
    const entryGoto: MirInstr = {
      kind: "Goto",
      target: makeBlockId(blockOffset + 0),
      ...(last.span !== undefined ? { span: last.span } : {}),
    };
    (body.blocks as BasicBlock[])[bi] = {
      id: block.id,
      instructions: [...prefix, ...argAssigns, entryGoto],
    };
    (body.blocks as BasicBlock[]).push(...newBlocks);
    changed = true;
  }
  return changed;
}

/**
 * Whether a body contains at least one structurally expandable `@inline`
 * call site.
 *
 * Cheap pre-scan used by `CCodegen` to avoid cloning bodies that have no
 * inline candidates (the same fast-path discipline as the CTFE fold).
 *
 * @param body    - The (original) caller body.
 * @param resolve - The callee eligibility resolver.
 * @returns `true` when expansion would rewrite at least one call.
 */
export function bodyHasInlineCallSite(body: MirBody, resolve: InlineCalleeResolver): boolean {
  for (const block of body.blocks) {
    for (const instr of block.instructions) {
      if (instr.kind !== "Call") {
        continue;
      }
      const func: Operand = instr.func;
      if (func.kind !== "Const" || func.value.kind !== "GlobalRef") {
        continue;
      }
      const calleeBodyRes: Result<MirBody, string> = resolve(func.value.defId);
      if (calleeBodyRes.ok && callSiteIsExpandable(instr, calleeBodyRes.value)) {
        return true;
      }
    }
  }
  return false;
}
