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
 * implement the unwind chain.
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

  /**
   * Construct a panic-unwind emitter.
   *
   * @param returnsValue   - Whether the function returns a non-Void value.
   * @param returnTypeName - The C type name of the return value (or
   *                         `"void"` if the function is Void).
   * @param cleanupIndex   - The per-function cleanup-block index
   *                         (used to generate unique labels).
   */
  public constructor(returnsValue: boolean, returnTypeName: string, cleanupIndex: number) {
    this.returnsValue = returnsValue;
    this.returnTypeName = returnTypeName;
    this.cleanupIndex = cleanupIndex;
  }

  /**
   * Register a single deferred expression.
   *
   * @param statementText - The C statement text for the defer body.
   * @param async          - Whether this defer is inside an async context.
   */
  public registerDefer(statementText: string, async: boolean = false): void {
    this.defers.push({ statementText, async });
  }

  /**
   * Whether the function needs the cleanup-frame boilerplate.
   *
   * Returns `true` iff the function has at least one deferred expression.
   * Functions with no defers skip the cleanup frame entirely.
   */
  public get needsCleanupFrame(): boolean {
    return this.defers.length > 0;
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
   * @param emitter - The C emitter to write to.
   */
  public emitPrologue(emitter: CEmitter): void {
    if (!this.needsCleanupFrame) {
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
   *     _aster_unwind_top = _uf._prev;
   *     ... deferred expressions in reverse order ...
   *     if (_aster_is_unwinding) {
   *         if (_aster_unwind_top != NULL) {
   *             longjmp(_aster_unwind_top->_jb, 1);
   *         } else {
   *             abort();
   *         }
   *     }
   *     return _final_result; // or bare return for Void
   * ```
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
    emitter.appendLine("_aster_unwind_top = _uf._prev;");
    // Emit deferred expressions in reverse declaration order (LIFO).
    for (let i: number = this.defers.length - 1; i >= 0; i -= 1) {
      const d: DeferredExpression = this.defers[i]!;
      if (d.async) {
        // Plan §17.14: async defers run on the poll CANCEL/DONE paths
        // (CAsyncLowering.emitSite). They must not use setjmp here.
        continue;
      } else {
        emitter.appendLine(d.statementText);
      }
    }
    emitter.appendLine("if (_aster_is_unwinding) {");
    emitter.pushIndent();
    emitter.appendLine("if (_aster_unwind_top != NULL) {");
    emitter.pushIndent();
    emitter.appendLine("longjmp(_aster_unwind_top->_jb, 1);");
    emitter.popIndent();
    emitter.appendLine("} else {");
    emitter.pushIndent();
    emitter.appendLine("abort();");
    emitter.popIndent();
    emitter.appendLine("}");
    emitter.popIndent();
    emitter.appendLine("}");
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
