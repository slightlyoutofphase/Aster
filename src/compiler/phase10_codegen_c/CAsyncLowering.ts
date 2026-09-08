/**
 * @file CAsyncLowering.ts
 * @module asterc.phase10_codegen_c.casync_lowering
 *
 * Async state-machine lowering (Master Plan §17.13).
 *
 * Each `async fun` or `async do` block is completely restructured in
 * C into a cooperative coroutine struct. The MIR CFG natively links
 * the async steps into control-flow blocks. The C-emitter translates
 * those blocks using a state jump table.
 *
 * Per §17.13, the lowering produces:
 *
 *  1. **States enum**: `INIT`, one entry per MIR `Suspend`, plus
 *     `DONE = 255` and `CANCEL = 254`.
 *  2. **Frame struct**: `_state`, constructor parameters / captures,
 *     every MIR local that is live across a suspend (this lowering
 *     stores every non-env local on the frame so liveness cannot
 *     drop a value that a resume needs), `_result`, `_cancelled`.
 *  3. **Poll function**: `switch (_f->_state)` that jumps to the
 *     resume label; `return ASTER_POLL_PENDING` at each former
 *     `Suspend`; `DONE` returns `ASTER_POLL_READY`.
 *  4. **Task data accessors**: `get_result`, `cancel`, `destroy`.
 *  5. **Internal vtable**: a static `aster_task_vtable_t`.
 *  6. **Constructor**: heap-allocates the frame, sets `INIT`, copies
 *     parameters, returns `Task[T]`.
 */

import type { CEmitter } from "./CEmitter";
import type { MirBody } from "../mir/MirNodes";
import { mangleAsyncFrameName, mangleAsyncPollName, mangleBlockLabel } from "./CMangler";

/**
 * A single async state (yield point) in the state machine.
 *
 * Per §17.13 #1, each `Suspend` instruction in the MIR becomes a
 * distinct state in the state enum. `INIT` / `DONE` / `CANCEL` are
 * sentinels. `bodyLines` for switch cases are typically a single
 * `goto` to the resume block label (or `return ASTER_POLL_READY`
 * for `DONE`).
 */
export interface AsyncState {
  /** The state name (e.g. `INIT`, `AWAIT1`, `DONE`). */
  readonly name: string;
  /** The state's numeric value (used in the enum and the switch). */
  readonly value: number;
  /**
   * The C statements to execute when the state machine enters this
   * state. Emitted verbatim inside the `case` block.
   */
  readonly bodyLines: readonly string[];
  /** Whether cancellation checks are shielded at this state (Spec §12.3). */
  readonly shielded?: boolean;
}

/**
 * One extra field stored in the coroutine frame besides `_state`,
 * `_result`, and `_cancelled` (Master Plan §17.13 #2).
 */
export interface AsyncFrameField {
  /** C type name of the field. */
  readonly cTypeName: string;
  /** Field identifier (e.g. `_l1`, `_cap_local_var`, `_p0`). */
  readonly fieldName: string;
}

/**
 * A single async function or `async do` block awaiting emission.
 */
export interface AsyncSite {
  /** The per-module async function index. */
  readonly asyncIndex: number;
  /** The C type name of the result payload stored in `_result`. */
  readonly resultTypeName: string;
  /** The C type names of the constructor's parameters, in order. */
  readonly paramTypeNames: readonly string[];
  /**
   * Statements that copy constructor arguments into the frame after
   * `malloc` (e.g. `_frame->_l1 = _p0;`).
   */
  readonly paramCopyLines: readonly string[];
  /**
   * Frame fields for parameters, captures, and MIR locals that must
   * survive a `Suspend` (Master Plan §17.13 #2).
   */
  readonly frameFields: readonly AsyncFrameField[];
  /** The async states, in declaration order. */
  readonly states: readonly AsyncState[];
  /**
   * Full lowered MIR of the poll function, emitted after the state
   * `switch` as C labels (`bbN:`). `Suspend` sites inside these
   * lines already store the resume state and `return ASTER_POLL_PENDING`.
   */
  readonly pollBodyLines: readonly string[];
  /**
   * Deferred cleanup statements executed on CANCEL and DONE exits
   * (Master Plan §17.14).
   */
  readonly deferLines?: readonly string[];
  /**
   * C identifier of the constructor. For `async fun` this is the
   * mangled Aster symbol; for `async do` it is `_SM_<N>_t_construct`.
   */
  readonly constructorCName: string;
  /** C type of the returned `Task[T]` handle. */
  readonly taskCTypeName: string;
  /**
   * C type of `Task[T].vtable` (`TaskVTable[T]*`), used to store
   * `&aster_task_vtable_t` in the constructor (Master Plan §17.13).
   */
  readonly vtablePtrCTypeName: string;
}

/**
 * Derive poll states from a MIR body (Master Plan §17.13 #1).
 *
 * @param body       - The async function or `async do` MIR.
 * @param asyncIndex - The site's module-unique index (for enum names).
 * @returns States plus a map from each `Suspend.resumeBlock` to the
 *          C enum constant that poll must restore.
 */
export function collectAsyncSuspendStates(
  body: MirBody,
  asyncIndex: number,
): {
  readonly states: readonly AsyncState[];
  readonly resumeEnumByBlock: ReadonlyMap<number, string>;
} {
  const frameName: string = mangleAsyncFrameName(asyncIndex);
  const resumeEnumByBlock: Map<number, string> = new Map();
  const states: AsyncState[] = [];
  const entryBlock: number = body.blocks.length > 0 ? body.blocks[0]!.id : 0;
  states.push({
    name: "INIT",
    value: 0,
    bodyLines: [`goto ${mangleBlockLabel(entryBlock)};`],
  });
  let awaitIndex: number = 0;
  for (const block of body.blocks) {
    for (const instr of block.instructions) {
      if (instr.kind !== "Suspend") {
        continue;
      }
      awaitIndex += 1;
      const name: string = `AWAIT${awaitIndex}`;
      const resumeNum: number = instr.resumeBlock;
      const enumConst: string = `${frameName}_state_${name}`;
      resumeEnumByBlock.set(resumeNum, enumConst);
      states.push({
        name,
        value: awaitIndex,
        shielded: instr.shielded === true,
        bodyLines: [`goto ${mangleBlockLabel(resumeNum)};`],
      });
    }
  }
  states.push({
    name: "CANCEL",
    value: 254,
    bodyLines: [`goto _cancel_${asyncIndex};`],
  });
  states.push({
    name: "DONE",
    value: 255,
    bodyLines: ["return ASTER_POLL_READY;"],
  });
  return { states, resumeEnumByBlock };
}

/**
 * Whether a MIR body contains any `Suspend` terminator.
 *
 * @param body - Candidate MIR.
 * @returns `true` iff at least one instruction is `Suspend`.
 */
export function mirBodyHasSuspend(body: MirBody): boolean {
  for (const block of body.blocks) {
    for (const instr of block.instructions) {
      if (instr.kind === "Suspend") {
        return true;
      }
    }
  }
  return false;
}

/**
 * The async state-machine lowering.
 *
 * Constructed once per compilation. Sites accumulate while
 * {@link CStmtLowering} / {@link CCodegen} walk each async MIR, then
 * {@link emitAll} writes every artifact before buffered function
 * bodies (so constructors are visible to call sites).
 */
export class CAsyncLowering {
  /** The accumulated async sites. */
  private readonly sites: AsyncSite[] = [];
  /** Next module-unique async index (not reset across modules). */
  private nextIndex: number = 0;

  /**
   * Allocate a compilation-unique async site index.
   *
   * @returns The new index.
   */
  public allocAsyncIndex(): number {
    const index: number = this.nextIndex;
    this.nextIndex += 1;
    return index;
  }

  /**
   * Register a single async site for subsequent emission.
   *
   * @param site - The async site.
   */
  public registerAsync(site: AsyncSite): void {
    this.sites.push(site);
  }

  /**
   * Discard sites registered for the previous translation unit so the
   * next module does not re-emit foreign poll functions.
   *
   * The index counter is intentionally not reset (names stay unique
   * across the compilation).
   */
  public resetForModule(): void {
    this.sites.length = 0;
  }

  /**
   * Emit all accumulated async artifacts into the given emitter.
   *
   * @param emitter - The C emitter to write to.
   */
  public emitAll(emitter: CEmitter): void {
    for (const site of this.sites) {
      this.emitSite(emitter, site);
    }
  }

  /**
   * Emit a single async site (Master Plan §17.13).
   */
  private emitSite(emitter: CEmitter, site: AsyncSite): void {
    const frameName: string = mangleAsyncFrameName(site.asyncIndex);
    const pollName: string = mangleAsyncPollName(site.asyncIndex);
    emitter.appendBlank();
    emitter.appendComment(`Async state machine #${site.asyncIndex}`);
    // 1. States enum.
    emitter.appendLine(`typedef enum {`);
    emitter.pushIndent();
    for (const state of site.states) {
      emitter.appendLine(`${frameName}_state_${state.name} = ${state.value},`);
    }
    emitter.popIndent();
    emitter.appendLine(`} ${frameName}_state_t;`);
    // 2. Frame struct: _state, live locals / params / captures, _result, _cancelled.
    emitter.beginBlock(`typedef struct ${frameName}_s`);
    emitter.appendLine(`${frameName}_state_t _state;`);
    for (const field of site.frameFields) {
      emitter.appendLine(`${field.cTypeName} ${field.fieldName};`);
    }
    emitter.appendLine(`${site.resultTypeName} _result;`);
    emitter.appendLine(`uint8_t _cancelled;`);
    emitter.endBlockWith(` ${frameName};`);
    // 3. Poll function.
    emitter.beginBlock(`static int32_t ${pollName}(void* _coro, aster_waker_t _waker)`);
    emitter.appendLine(`${frameName}* _f = (${frameName}*)_coro;`);
    emitter.appendLine("(void)_waker;");
    emitter.appendLine("switch (_f->_state) {");
    emitter.pushIndent();
    for (const state of site.states) {
      emitter.appendLine(`case ${frameName}_state_${state.name}: {`);
      emitter.pushIndent();
      if (state.name !== "CANCEL" && state.name !== "DONE" && !state.shielded) {
        emitter.appendLine(`if (_f->_cancelled) { goto _cancel_${site.asyncIndex}; }`);
      }
      for (const bodyLine of state.bodyLines) {
        emitter.appendLine(bodyLine);
      }
      emitter.popIndent();
      emitter.appendLine("}");
    }
    emitter.appendLine("default:");
    emitter.pushIndent();
    emitter.appendLine(`aster_panic("Invalid async state jump");`);
    emitter.popIndent();
    emitter.popIndent();
    emitter.appendLine("}");
    for (const bodyLine of site.pollBodyLines) {
      emitter.appendLine(bodyLine);
    }
    emitter.appendLine(`_cancel_${site.asyncIndex}:`);
    if (site.deferLines !== undefined && site.deferLines.length > 0) {
      for (const d of site.deferLines) {
        emitter.appendLine(d);
      }
    }
    emitter.appendLine(`_f->_state = ${frameName}_state_DONE;`);
    emitter.appendLine("return ASTER_POLL_READY;");
    emitter.endBlock();
    // 4. Accessor functions.
    emitter.appendLine(`static void* ${frameName}_get_result(void* _coro) {`);
    emitter.pushIndent();
    emitter.appendLine(`return &((${frameName}*)_coro)->_result;`);
    emitter.popIndent();
    emitter.appendLine("}");
    emitter.appendLine(`static void ${frameName}_cancel(void* _coro) {`);
    emitter.pushIndent();
    emitter.appendLine(`((${frameName}*)_coro)->_cancelled = 1;`);
    emitter.popIndent();
    emitter.appendLine("}");
    emitter.appendLine(`static void ${frameName}_destroy(void* _coro) { free(_coro); }`);
    // 5. Internal vtable.
    emitter.appendLine(`static const aster_task_vtable_t ${frameName}_vtable = {`);
    emitter.pushIndent();
    emitter.appendLine(`${pollName},`);
    emitter.appendLine(`${frameName}_get_result,`);
    emitter.appendLine(`${frameName}_cancel,`);
    emitter.appendLine(`${frameName}_destroy,`);
    emitter.popIndent();
    emitter.appendLine("};");
    // 6. Constructor: mangled Aster name for `async fun`, `_SM_N_t_construct` for `async do`.
    const paramDecls: string[] = site.paramTypeNames.map((ty: string, i: number) => `${ty} _p${i}`);
    const paramList: string = paramDecls.length > 0 ? paramDecls.join(", ") : "void";
    emitter.beginBlock(`${site.taskCTypeName} ${site.constructorCName}(${paramList})`);
    emitter.appendLine(`${frameName}* _frame = (${frameName}*)malloc(sizeof(${frameName}));`);
    emitter.appendLine(`_frame->_state = ${frameName}_state_${site.states[0]?.name ?? "INIT"};`);
    for (const copyLine of site.paramCopyLines) {
      emitter.appendLine(copyLine);
    }
    emitter.appendLine("_frame->_cancelled = 0;");
    emitter.appendLine(`${site.taskCTypeName} _task;`);
    emitter.appendLine(`memset(&_task, 0, sizeof(_task));`);
    emitter.appendLine("_task.coro_ptr = _frame;");
    emitter.appendLine(`_task.vtable = (${site.vtablePtrCTypeName})(void*)&${frameName}_vtable;`);
    emitter.appendLine("_task.is_spawned = 0;");
    emitter.appendLine("return _task;");
    emitter.endBlock();
  }

  /**
   * The total number of async sites registered for the current module.
   */
  public get asyncCount(): number {
    return this.sites.length;
  }
}
