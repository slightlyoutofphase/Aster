/**
 * @file CPanicUnwind.ts
 * @module asterc.phase10_codegen_c.cpanic_unwind
 *
 * Panic-and-unwind code emission for `defer` blocks and `Finalizer`
 * methods (Master Plan §17.9).
 *
 * Aster guarantees execution of `defer` blocks and `Finalizer` methods
 * during a `panic` unwind (§7.6.1). Because C lacks exceptions, the
 * codegen uses `<setjmp.h>` structured around Thread-Local Storage to
 * implement the unwind chain — under the default `"unwind"` panic
 * strategy. Under `--panic abort` (Spec §7.6.1) unwinding is completely
 * disabled: the `setjmp` frame and the unwinding tail are not emitted and
 * a panic halts the process at the panic site, while normal scope exits
 * still run their pending defers through the cleanup label.
 *
 * The runtime support (the thread-local unwind chain, the
 * `_aster_panic_impl` function, and the `aster_is_unwinding()`
 * intrinsic) is emitted in `aster_prelude.h` by
 * {@link RuntimeHeaders.generatePreludeHeader}.
 *
 * This module emits the per-function cleanup-frame boilerplate: the
 * `setjmp` setup, the cleanup label, the deferred-expression emissions
 * in reverse order, and the unwind-propagation jump.
 */

import type { CEmitter } from "./CEmitter";
import { mangleCleanupLabel } from "./CMangler";
import type { PanicStrategy } from "../common/PanicStrategy";

/**
 * A single deferred-expression record.
 *
 * The codegen records one of these per `defer` block encountered while
 * lowering a function body. The deferred expression is emitted inside
 * the function's cleanup block in reverse-declaration order (LIFO).
 */
export interface DeferredExpression {
  /**
   * The C statement text to execute when this defer fires.
   *
   * The text is emitted verbatim inside the cleanup block, so it must
   * be a complete C statement (including the trailing semicolon).
   */
  readonly statementText: string;
  /**
   * Whether this defer is async-context. Per §17.14, defer operations
   * inside `async` contexts cannot use `setjmp`; they are emitted as
   * flags inside the state-machine frame struct instead.
   */
  readonly async: boolean;
  /**
   * The C name of this defer's completion-flag local, or `null` for
   * async defers (Master Plan §17.9).
   *
   * A synchronous defer executes inline on every normal scope-exit
   * path AND from this cleanup block; the flag makes the two mutually
   * exclusive. When non-null, the cleanup emission is wrapped:
   *
   * ```c
   * if (!<flag>) { <statementText> <flag> = true; }
   * ```
   *
   * The flag is zero-initialized at declaration, (re)armed to `false`
   * where the `defer` statement executes, and set to `true` after each
   * inline execution — so a panic that lands in this cleanup block runs
   * exactly the defers that are still pending, in reverse declaration
   * (LIFO) order.
   */
  readonly flagCName: string | null;
}

/**
 * The panic-unwind emitter for a single function.
 *
 * Constructed once per function being lowered. The emitter
 * accumulates {@link DeferredExpression}s as the CStmtLowering walks
 * the function body, then emits the cleanup block at the end of the
 * function.
 *
 * Per §17.9, every function scope that has `defer` blocks, `Finalizer`
 * local variables, or `try`/`handle` boundaries emits the cleanup-frame
 * boilerplate.
 */
export class CPanicUnwind {
  /** The accumulated deferred expressions, in declaration order. */
  private readonly defers: DeferredExpression[] = [];
  /** Whether the function returns a non-Void value. */
  private readonly returnsValue: boolean;
  /** The C type name of the return value (if `returnsValue` is true). */
  private readonly returnTypeName: string;
  /** The per-function cleanup-block index. */
  private cleanupIndex: number;
  /** The selected panic strategy (Spec §7.6.1). */
  private readonly panicStrategy: PanicStrategy;

  /**
   * Construct a panic-unwind emitter.
   *
   * @param returnsValue   - Whether the function returns a non-Void value.
   * @param returnTypeName - The C type name of the return value (or
   *                         `"void"` if the function is Void).
   * @param cleanupIndex   - The per-function cleanup-block index
   *                         (used to generate unique labels).
   * @param panicStrategy  - The selected panic strategy. Passed explicitly
   *                         by every construction site (the CLI
   *                         `--panic` flag was parsed but never read
   *                         anywhere; a defaulted parameter would recreate
   *                         that failure mode).
   */
  public constructor(
    returnsValue: boolean,
    returnTypeName: string,
    cleanupIndex: number,
    panicStrategy: PanicStrategy,
  ) {
    this.returnsValue = returnsValue;
    this.returnTypeName = returnTypeName;
    this.cleanupIndex = cleanupIndex;
    this.panicStrategy = panicStrategy;
  }

  /**
   * Register a single deferred expression.
   *
   * @param statementText - The C statement text for the defer body.
   * @param async          - Whether this defer is inside an async context.
   * @param flagCName      - The C name of the completion-flag local, or
   *                         `null` when the defer needs no guard (async
   *                         defers; see {@link DeferredExpression.flagCName}).
   */
  public registerDefer(
    statementText: string,
    async: boolean = false,
    flagCName: string | null = null,
  ): void {
    this.defers.push({ statementText, async, flagCName });
  }

  /**
   * Whether the function needs the cleanup-frame boilerplate.
   *
   * Returns `true` iff the function has at least one SYNCHRONOUS
   * deferred expression (an async-only defer set runs on the §17.14
   * poll paths, which cannot host a `setjmp` frame). Sync defers mean
   * pending defers must run when the scope exits — via the `setjmp`
   * unwind frame in `"unwind"` mode, or via the cleanup label alone in
   * `"abort"` mode — including for plain `Return` exits, which route
   * through the cleanup label via {@link translateReturn} to pop the
   * pending defers exactly once.
   */
  public get needsCleanupFrame(): boolean {
    return this.defers.some((d: DeferredExpression): boolean => !d.async);
  }

  /**
   * Whether the function needs the `setjmp` UNWIND frame (Spec §7.6.1).
   *
   * Only the `"unwind"` strategy ever longjmps: a panic lands in the
   * innermost frame's `setjmp` and propagates frame-by-frame. Under
   * `"abort"` a panic halts the process at the panic site — no frame
   * can ever be entered from the unwind path — so the `setjmp`
   * boilerplate, the thread-local chain push/pop, and the unwinding
   * tail are all left out. The cleanup LABEL may still be needed (see
   * {@link needsCleanupFrame}): normal returns still run pending
   * defers through it in both modes.
   */
  public get needsUnwindFrame(): boolean {
    return this.panicStrategy === "unwind" && this.needsCleanupFrame;
  }

  /**
   * Emit the cleanup-frame prologue at the start of the function body.
   *
   * Per §17.9, the prologue is:
   *
   * ```c
   * _aster_unwind_frame_t _uf;
   * _uf._prev = _aster_unwind_top;
   * _aster_unwind_top = &_uf;
   * if (setjmp(_uf._jb)) {
   *     goto _cleanup_N;
   * }
   * ```
   *
   * Under `--panic abort` nothing is emitted: no unwind frame can ever
   * be entered because a panic never longjmps (Spec §7.6.1).
   *
   * @param emitter - The C emitter to write to.
   */
  public emitPrologue(emitter: CEmitter): void {
    if (!this.needsUnwindFrame) {
      return;
    }
    emitter.appendLine("_aster_unwind_frame_t _uf;");
    emitter.appendLine("_uf._prev = _aster_unwind_top;");
    emitter.appendLine("_aster_unwind_top = &_uf;");
    emitter.appendLine("if (setjmp(_uf._jb)) {");
    emitter.pushIndent();
    emitter.appendLine(`goto ${mangleCleanupLabel(this.cleanupIndex)};`);
    emitter.popIndent();
    emitter.appendLine("}");
  }

  /**
   * Emit the cleanup-frame epilogue at the end of the function body.
   *
   * Per §17.9, the epilogue is:
   *
   * ```c
   * _cleanup_N:
   *     _aster_unwind_top = _uf._prev;          // unwind mode only
   *     ... deferred expressions in reverse order ...
   *     if (_aster_is_unwinding) {              // unwind mode only
   *         if (_aster_unwind_top != NULL) {
   *             longjmp(_aster_unwind_top->_jb, 1);
   *         } else {
   *             abort();
   *         }
   *     }
   *     return _final_result; // or bare return for Void
   * ```
   *
   * Under `--panic abort` the thread-local restore and the unwinding
   * tail are not emitted — no unwind chain exists, and a panic can never
   * reach this label (Spec §7.6.1). The pending-defer emission and the
   * return remain: normal scope exits still run their defers.
   *
   * @param emitter - The C emitter to write to.
   */
  public emitEpilogue(emitter: CEmitter): void {
    if (!this.needsCleanupFrame) {
      return;
    }
    const label: string = mangleCleanupLabel(this.cleanupIndex);
    emitter.appendRaw(`${label}:`);
    emitter.pushIndent();
    if (this.needsUnwindFrame) {
      emitter.appendLine("_aster_unwind_top = _uf._prev;");
    }
    // Emit deferred expressions in reverse declaration order (LIFO).
    for (let i: number = this.defers.length - 1; i >= 0; i -= 1) {
      const d: DeferredExpression = this.defers[i]!;
      if (d.async) {
        // Plan §17.14: async defers run on the poll CANCEL/DONE paths
        // (CAsyncLowering.emitSite). They must not use setjmp here.
        continue;
      } else if (d.flagCName !== null) {
        // Plan §17.9 + Spec §7.4: run the defer only if no normal exit
        // path already executed it inline. The flag is zero-initialized
        // at declaration, (re)armed where the `defer` statement runs,
        // and set after each inline execution — so on this (unwind)
        // path exactly the pending defers fire, in LIFO order.
        emitter.appendLine(`if (!${d.flagCName}) {`);
        emitter.pushIndent();
        emitter.appendLine(d.statementText);
        emitter.appendLine(`${d.flagCName} = true;`);
        emitter.popIndent();
        emitter.appendLine("}");
      } else {
        emitter.appendLine(d.statementText);
      }
    }
    if (this.needsUnwindFrame) {
      emitter.appendLine("if (_aster_is_unwinding) {");
      emitter.pushIndent();
      emitter.appendLine("if (_aster_unwind_top != NULL) {");
      emitter.pushIndent();
      emitter.appendLine("longjmp(_aster_unwind_top->_jb, 1);");
      emitter.popIndent();
      emitter.appendLine("} else {");
      emitter.pushIndent();
      // No frames remain: process termination flushes stdio so buffered
      // output written before the panic is not silently lost to abort()
      // (which never flushes). The panic diagnostic path has already run,
      // so this is exit()-style termination semantics.
      emitter.appendLine("fflush(NULL);");
      emitter.appendLine("abort();");
      emitter.popIndent();
      emitter.appendLine("}");
      emitter.popIndent();
      emitter.appendLine("}");
    }
    if (this.returnsValue) {
      emitter.appendLine(`return _final_result;`);
    } else {
      emitter.appendLine("return;");
    }
    emitter.popIndent();
  }

  /**
   * Translate an inner `return expr;` statement into the cleanup-aware
   * form.
   *
   * Per §17.9, if the function returns a value, inner `return expr;`
   * statements are translated to:
   *
   * ```c
   * _final_result = expr;
   * goto _cleanup_N;
   * ```
   *
   * If the function is Void, inner `return;` becomes `goto _cleanup_N;`.
   *
   * @param returnValueExpr - The C expression for the return value, or
   *                          `null` for a Void return.
   * @returns The translated C statement text.
   */
  public translateReturn(returnValueExpr: string | null): string {
    if (!this.needsCleanupFrame) {
      if (returnValueExpr === null) {
        return "return;";
      }
      return `return ${returnValueExpr};`;
    }
    if (returnValueExpr === null) {
      return `goto ${mangleCleanupLabel(this.cleanupIndex)};`;
    }
    return `_final_result = ${returnValueExpr}; goto ${mangleCleanupLabel(this.cleanupIndex)};`;
  }

  /**
   * Emit the declaration of the `_final_result` temporary at the top
   * of the function.
   *
   * Per §17.9, this is only emitted if the function returns a value
   * AND has a cleanup frame.
   *
   * @param emitter - The C emitter to write to.
   */
  public emitFinalResultDecl(emitter: CEmitter): void {
    if (this.needsCleanupFrame && this.returnsValue) {
      emitter.appendLine(`${this.returnTypeName} _final_result;`);
    }
  }

  /**
   * The total number of deferred expressions registered.
   */
  public get deferCount(): number {
    return this.defers.length;
  }

  /**
   * Return the list of deferred statements (in reverse declaration order / LIFO).
   *
   * Per Master Plan §17.14, async state machines execute these cleanup
   * operations on the poll CANCEL branch and DONE exit.
   *
   * @returns Array of deferred C statement strings.
   */
  public getDeferredStatements(): readonly string[] {
    const list: string[] = [];
    for (let i: number = this.defers.length - 1; i >= 0; i -= 1) {
      list.push(this.defers[i]!.statementText);
    }
    return list;
  }
}

/**
 * Emit the `aster_panic()` call for a single panic expression.
 *
 * Per §17.9, the panic macro is defined in `aster_prelude.h` as:
 *
 * ```c
 * #define aster_panic(msg) _aster_panic_impl((msg), __FILE__, __LINE__)
 * ```
 *
 * @param message - The panic message string (already C-quoted).
 * @returns The C statement text for the panic call.
 */
export function emitPanicCall(message: string): string {
  return `aster_panic(${message});`;
}

/**
 * Emit the `aster_is_unwinding()` check.
 *
 * Per §17.9, this intrinsic allows safe code and Linear Types (Tasks)
 * to detect if they are being dropped due to a panic.
 *
 * @returns The C expression text for the unwinding check.
 */
export function emitIsUnwindingCheck(): string {
  return "aster_is_unwinding()";
}
