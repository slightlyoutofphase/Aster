/**
 * @file CAsyncLowering.ts
 * @module asterc.phase10_codegen_c.casync_lowering
 *
 * Async state-machine lowering (Master Plan §17.13).
 *
 * Each `async fun` or `async do` block is completely restructured in
 * C into a cooperative coroutine struct. The MIR CFG natively links
 * the async steps into control-flow blocks. The C-emitter translates these control-flow
 * blocks using a state jump table.
 *
 * Per §17.13, the lowering produces:
 *
 *  1. **States enum**: one entry per `Suspend` instruction in the MIR
 *     (plus `INIT`, `DONE`, `CANCEL` sentinels).
 *  2. **Frame struct**: holds local variables across yield points,
 *     plus the state, result, and cancelled flag.
 *  3. **Poll function**: the single entry point the executor calls
 *     to advance the coroutine. Implemented as a `switch` on the
 *     state field.
 *  4. **Task data accessors**: `get_result`, `cancel`, `destroy`.
 *  5. **Internal vtable**: a static `aster_task_vtable_t` collecting
 *     the accessors.
 *  6. **Constructor function**: heap-allocates the frame, initializes
 *     the state, and returns the `Task[T]` fat pointer.
 */

import type { CEmitter } from "./CEmitter";
import { mangleAsyncFrameName, mangleAsyncPollName } from "./CMangler";

/**
 * A single async state (yield point) in the state machine.
 *
 * Per §17.13 #1, each `Suspend` instruction in the MIR becomes a
 * distinct state in the state enum.
 */
export interface AsyncState {
  /** The state name (e.g. `INIT`, `AWAIT1`, `DONE`). */
  readonly name: string;
  /** The state's numeric value (used in the enum and the switch). */
  readonly value: number;
  /**
   * The C statements to execute when the state machine enters this
   * state. The statements are emitted verbatim inside the `case`
   * block.
   */
  readonly bodyLines: readonly string[];
}

/**
 * A single async function awaiting emission.
 */
export interface AsyncSite {
  /** The per-module async function index. */
  readonly asyncIndex: number;
  /** The C type name of the result payload. */
  readonly resultTypeName: string;
  /** The C type names of the constructor's parameters, in order. */
  readonly paramTypeNames: readonly string[];
  /** The C statements to initialize the frame's parameters. */
  readonly paramInitLines: readonly string[];
  /** The async states, in declaration order. */
  readonly states: readonly AsyncState[];
}

/**
 * The async state-machine lowering.
 *
 * Constructed once per module being lowered. The lowering accumulates
 * {@link AsyncSite}s as the CStmtLowering walks each async function's
 * MIR, then emits all state-machine artifacts in a single pass at the
 * end of the module's translation unit.
 */
export class CAsyncLowering {
  /** The accumulated async sites. */
  private readonly sites: AsyncSite[] = [];

  /**
   * Register a single async site for subsequent emission.
   *
   * @param site - The async site.
   */
  public registerAsync(site: AsyncSite): void {
    this.sites.push(site);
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
   * Emit a single async site.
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
    // 2. Frame struct.
    emitter.beginBlock(`typedef struct ${frameName}_s`);
    emitter.appendLine(`${frameName}_state_t _state;`);
    for (const initLine of site.paramInitLines) {
      emitter.appendLine(initLine);
    }
    emitter.appendLine(`${site.resultTypeName} _result;`);
    emitter.appendLine(`uint8_t _cancelled;`);
    emitter.endBlockWith(` ${frameName};`);
    // 3. Poll function.
    emitter.beginBlock(`static int32_t ${pollName}(void* _coro, void* _waker)`);
    emitter.appendLine(`${frameName}* _f = (${frameName}*)_coro;`);
    emitter.appendLine("void* _unused_waker = _waker;");
    emitter.appendLine("(void)_unused_waker;");
    emitter.appendLine("switch (_f->_state) {");
    emitter.pushIndent();
    for (const state of site.states) {
      emitter.appendLine(`case ${frameName}_state_${state.name}: {`);
      emitter.pushIndent();
      for (const bodyLine of state.bodyLines) {
        emitter.appendLine(bodyLine);
      }
      emitter.popIndent();
      emitter.appendLine("}");
    }
    emitter.popIndent();
    emitter.appendLine("}");
    emitter.appendLine(`aster_panic("Invalid async state jump");`);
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
    // 6. Constructor function.
    const paramDecls: string[] = site.paramTypeNames.map((ty: string, i: number) => `${ty} _p${i}`);
    const paramList: string = paramDecls.length > 0 ? paramDecls.join(", ") : "void";
    emitter.beginBlock(`aster_task_t ${frameName}_construct(${paramList})`);
    emitter.appendLine(`${frameName}* _frame = malloc(sizeof(${frameName}));`);
    emitter.appendLine(`_frame->_state = ${frameName}_state_${site.states[0]?.name ?? "DONE"};`);
    for (let i: number = 0; i < site.paramTypeNames.length; i += 1) {
      emitter.appendLine(`_frame->_p${i} = _p${i};`);
    }
    emitter.appendLine("_frame->_cancelled = 0;");
    emitter.appendLine(`return (aster_task_t){ _frame, &${frameName}_vtable, 0, 0 };`);
    emitter.endBlock();
  }

  /**
   * The total number of async sites registered.
   */
  public get asyncCount(): number {
    return this.sites.length;
  }
}
