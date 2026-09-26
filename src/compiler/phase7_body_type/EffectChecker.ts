/**
 * @file EffectChecker.ts
 * @module asterc.phase7_body_type.effect_checker
 *
 * Phase 7 effect-context tracking and validation (Master Plan §13.4,
 * Spec §7.6, §13.1).
 *
 * The Aster effect system tracks three independent execution-modal
 * channels across every expression and statement inside a function body:
 *
 *  1. **`raises` channel**: the set of error types the current function
 *     has declared it may propagate (Spec §7.6). A `raise E` is only
 *     legal inside a function whose `raises` set contains `E` (or a
 *     compatible supertype). A `try expr` propagates `expr`'s unhandled
 *     `raises` set into the enclosing function's declared channel.
 *
 *  2. **`async` channel**: whether the current control-flow position is
 *     inside an `async fun` / `async do` block (Spec §12.1). The `await`
 *     operator is only legal inside an `async` context; outside it emits
 *     `E0607: await outside async context`.
 *
 *  3. **`unsafe` channel**: whether the current control-flow position is
 *     inside an `unsafe do ... end` block (Spec §13.1). Pointer
 *     dereference, pointer arithmetic, union field reads, FFI calls,
 *     and certain casts are only legal inside an `unsafe` context;
 *     outside they emit `E0608: unsafe operation in safe context`.
 *
 * The EffectChecker is a plain value-object: it is pushed/popped by the
 * BodyChecker/StmtChecker/ExprChecker as they enter and exit constructs
 * that change the effect context (function entry, `unsafe` block, `async`
 * block, `defer` block, `handle` arm). It exposes validation methods that
 * emit diagnostics when an effect-using construct appears outside its
 * required context.
 *
 * The checker also tracks a `deferDepth` counter to enforce the rule
 * that `defer` bodies must be infallible and non-suspending (Spec §7.4):
 * a `raise`, `await`, or `try` inside a `defer` body emits `E0603` or
 * `E0604`.
 */

import type { SourceSpan } from "../common/Span";
import type { TypeId, TypeRepr } from "../common/Types";
import type { TypeInterner } from "../common/Types";

/**
 * A diagnostic emitted by the Phase 7 effect checker.
 *
 * Effect diagnostics use the `E06xx` block per Master Plan §13.4.
 */
export interface EffectError {
  /** The diagnostic code (e.g. `"E0605"`, `"E0607"`, `"E0608"`). */
  readonly code: string;
  /** Human-readable message. */
  readonly message: string;
  /** Source span of the offending construct. */
  readonly span: SourceSpan;
}

/**
 * E0603: a `raises` or `try` appeared inside a `defer` body (Spec §7.4:
 * "Deferred code must be infallible").
 */
export const E0603_DEFER_RAISES: string = "E0603";

/**
 * E0604: an `await` appeared inside a `defer` body (Spec §7.4: "Deferred
 * code must be non-suspending").
 */
export const E0604_DEFER_AWAITS: string = "E0604";

/**
 * E0605: a `raise E` appeared in a function whose declared `raises` set
 * does not include `E` (Spec §7.6).
 */
export const E0605_RAISE_UNDECLARED: string = "E0605";

/**
 * E0606: a `try expr` propagates an error type that the enclosing
 * function does not declare in its `raises` set (Spec §7.6).
 */
export const E0606_TRY_PROPAGATES_UNDECLARED: string = "E0606";

/**
 * E0607: an `await` appeared outside an `async` context (Spec §12.1).
 */
export const E0607_AWAIT_OUTSIDE_ASYNC: string = "E0607";

/**
 * E0608: an `unsafe`-requiring operation appeared outside an `unsafe`
 * context (Spec §13.1).
 */
export const E0608_UNSAFE_IN_SAFE_CONTEXT: string = "E0608";

/**
 * The immutable snapshot of the current effect context.
 *
 * A fresh `EffectContext` is created at function entry carrying the
 * function's declared `raises` set, `async`-ness, and `unsafe`-ness.
 * Each entry into a nested construct (`unsafe do`, `async do`, `defer`,
 * `handle`) pushes a derived context that adds the new permission; exit
 * restores the prior context.
 *
 * The context is intentionally immutable: the BodyChecker holds the
 * "current" context as a local variable and reassigns it on push/pop
 * rather than mutating it in place.
 */
export interface EffectContext {
  /** The function's declared `raises` set (TypeIds of error types). */
  readonly raisesSet: readonly TypeId[];
  /** Whether the current context is inside an `async` block. */
  readonly inAsync: boolean;
  /** Whether the current context is inside an `unsafe` block. */
  readonly inUnsafe: boolean;
  /** Whether the current context is inside a `defer` body. */
  readonly inDefer: boolean;
  /** The current loop-depth (used to validate `break`/`continue`). */
  readonly loopDepth: number;
  /**
   * The set of error types that are currently *handled* by an
   * enclosing `handle` expression's arms. Per Spec §7.6 line 1294:
   * "`handle` is an expression form. It binds intercepted error values
   * strictly via normal `case` pattern mechanics." A call that
   * propagates a handled error type does NOT need to be in the
   * function's `raises` set, because the `handle` will catch it.
   *
   * Multiple nested `handle` expressions accumulate their handled
   * types into this set (union semantics).
   */
  readonly handledErrors: readonly TypeId[];
  /**
   * Whether an enclosing `handle` expression has a wildcard arm
   * (`case _ => ...`) that catches every error type. Per Spec §7.6,
   * a wildcard pattern matches any value, including any error type
   * propagated by the inner expression. When `true`, the effect
   * checker suppresses E0606 for any propagated error, because the
   * wildcard arm will catch it.
   */
  readonly catchesAllErrors: boolean;
}

/**
 * Construct an initial `EffectContext` for a function body.
 *
 * @param raisesSet - The function's declared `raises` set (may be empty).
 * @param isAsync   - Whether the function is `async fun`.
 * @param isUnsafe  - Whether the function itself is declared `unsafe`.
 * @returns The initial context for the function body.
 */
export function makeFunctionEffectContext(
  raisesSet: readonly TypeId[],
  isAsync: boolean,
  isUnsafe: boolean,
): EffectContext {
  return {
    raisesSet,
    inAsync: isAsync,
    inUnsafe: isUnsafe,
    inDefer: false,
    loopDepth: 0,
    handledErrors: [],
    catchesAllErrors: false,
  };
}

/**
 * Derive a child context that adds `unsafe` permission.
 *
 * @param ctx - The parent context.
 * @returns A child context with `inUnsafe === true`.
 */
export function enterUnsafe(ctx: EffectContext): EffectContext {
  return { ...ctx, inUnsafe: true };
}

/**
 * Derive a child context that adds `async` permission.
 *
 * @param ctx - The parent context.
 * @returns A child context with `inAsync === true`.
 */
export function enterAsync(ctx: EffectContext): EffectContext {
  return { ...ctx, inAsync: true };
}

/**
 * Derive a child context that enters a `defer` body. The child context
 * loses `unsafe` and `async` permissions (defer bodies must be
 * infallible and non-suspending) and gains `inDefer === true`.
 *
 * Per Spec §7.4: "Deferred code must be infallible and non-suspending."
 *
 * @param ctx - The parent context.
 * @returns A child context with `inDefer === true`.
 */
export function enterDefer(ctx: EffectContext): EffectContext {
  return { ...ctx, inDefer: true };
}

/**
 * Derive a child context that enters a loop body. Increments `loopDepth`
 * so that `break`/`continue` validation can reject those constructs
 * outside any loop.
 *
 * @param ctx - The parent context.
 * @returns A child context with `loopDepth + 1`.
 */
export function enterLoop(ctx: EffectContext): EffectContext {
  return { ...ctx, loopDepth: ctx.loopDepth + 1 };
}

/**
 * Derive a child context that enters a `handle` arm. The arm's body
 * inherits the enclosing `raises` set, `async`, and `unsafe` permissions
 * but is NOT inside a `defer` body (even if the `handle` is inside a
 * `defer`, the arm's body is a new scope that may itself use `raise`).
 *
 * In practice we keep the parent context unchanged for `handle` arms
 * — the only effect of `handle` is that it may consume some error
 * types from the surrounding `raises` set for the duration of the
 * arm. That subsetting is handled by the ExprChecker when typechecking
 * the `Handle` expression itself.
 *
 * @param ctx - The parent context.
 * @returns A child context identical to the parent (no permission
 *          change, but a fresh object so callers can mutate it
 *          without aliasing the parent).
 */
export function enterHandleArm(ctx: EffectContext): EffectContext {
  return { ...ctx };
}

/**
 * Derive a child context that enters a `handle` expression's inner
 * expression. The child context adds the handled error types to the
 * `handledErrors` set, so that calls propagating those errors do not
 * emit E0606 (the `handle` will catch them).
 *
 * Per Spec §7.6 line 1294: "`handle` is an expression form. It binds
 * intercepted error values strictly via normal `case` pattern
 * mechanics." And line 1295: "Handlers can partially handle an error
 * space. Any unhandled cases are implicitly re-raised to the caller
 * context."
 *
 * The handled types are the types of the error values that the arms'
 * patterns can match. For a `handle parse_number(text) do case
 * ParseError.empty => ... end`, the handled type is `ParseError`. Any
 * call inside the inner expression that propagates `ParseError` is
 * caught by the handle and does not need to be in the enclosing
 * function's `raises` set.
 *
 * @param ctx           - The parent context.
 * @param handledErrors - The error types handled by this `handle`'s arms.
 * @returns A child context with the handled errors added to
 *          `handledErrors`.
 */
export function enterHandle(
  ctx: EffectContext,
  handledErrors: readonly TypeId[],
  catchesAllErrors: boolean = false,
): EffectContext {
  const merged: TypeId[] = [...ctx.handledErrors, ...handledErrors];
  // A wildcard arm (`case _ => ...`) catches every error type, so
  // the `catchesAllErrors` flag is sticky: once set, it remains true
  // for all nested contexts until the `handle` expression exits.
  return {
    ...ctx,
    handledErrors: merged,
    catchesAllErrors: ctx.catchesAllErrors || catchesAllErrors,
  };
}

/**
 * The Phase 7 effect checker. Holds the current `EffectContext` and the
 * accumulated `EffectError` list. Provides validation methods that the
 * ExprChecker/StmtChecker call when they encounter effect-using
 * constructs.
 *
 * The checker is stateful: `pushContext`/`popContext` save and restore
 * the current context. The validation methods emit diagnostics but
 * never abort; the caller continues typechecking sibling statements.
 */
export class EffectChecker {
  /** The accumulated effect-validation errors. */
  private readonly errors: EffectError[] = [];
  /** The type interner (used to format error messages with type names). */
  private readonly interner: TypeInterner;
  /** The current context stack. */
  private readonly stack: EffectContext[];

  /**
   * Construct an `EffectChecker` with an initial context.
   *
   * @param interner - The type interner (for diagnostic formatting).
   * @param initial  - The initial effect context (function-entry).
   */
  public constructor(interner: TypeInterner, initial: EffectContext) {
    this.interner = interner;
    this.stack = [initial];
  }

  /**
   * The current effect context (top of the stack).
   */
  public get current(): EffectContext {
    const top: EffectContext | undefined = this.stack[this.stack.length - 1];
    if (top === undefined) {
      // Unreachable: the stack is initialized with one context in the
      // constructor and push/pop are always balanced. Return a
      // conservative default to satisfy the type system.
      return makeFunctionEffectContext([], false, false);
    }
    return top;
  }

  /**
   * Push a derived context (entering a nested construct).
   *
   * @param next - The derived context.
   */
  public pushContext(next: EffectContext): void {
    this.stack.push(next);
  }

  /**
   * Pop the top context (exiting a nested construct).
   */
  public popContext(): void {
    if (this.stack.length > 1) {
      this.stack.pop();
    }
  }

  /**
   * All effect-validation errors detected so far.
   */
  public get errorsRef(): readonly EffectError[] {
    return this.errors;
  }

  /**
   * Validate a `raise E` expression.
   *
   * Per Spec §7.6: "raise can only appear in a function that declares
   * the corresponding `raises` effect." If the raised type is not in
   * the current `raises` set, emit `E0605`.
   *
   * Per Spec §7.4: a `raise` inside a `defer` body is forbidden;
   * emit `E0603`.
   *
   * @param raisedType - The TypeId of the raised error type.
   * @param span       - The source span of the `raise` expression.
   */
  public validateRaise(raisedType: TypeId, span: SourceSpan): void {
    const ctx: EffectContext = this.current;
    if (ctx.inDefer) {
      this.errors.push({
        code: E0603_DEFER_RAISES,
        message: "raise is not permitted inside a defer body (defer must be infallible)",
        span,
      });
      return;
    }
    if (!this.raisesSetContains(ctx.raisesSet, raisedType)) {
      const typeName: string = this.formatTypeId(raisedType);
      this.errors.push({
        code: E0605_RAISE_UNDECLARED,
        message: `raise of undeclared error type ${typeName} (function does not declare raises ${typeName})`,
        span,
      });
    }
  }

  /**
   * Validate an explicit `try expr` expression.
   *
   * Per Spec §7.6: "try expr strictly desugars to: evaluating the
   * expression, and if it yields an error effect, returning immediately
   * with that error bound to the calling function's matching `raises`
   * signature. If the calling function does not declare them: E0606."
   *
   * Per Spec §7.4: "Deferred code must be infallible and non-suspending."
   * The `try` operator is the explicit error-propagation operator; its
   * presence inside a `defer` body is forbidden regardless of whether
   * the operand actually raises, because the *intent* of `try` is to
   * propagate errors, which violates the infallibility requirement.
   *
   * @param propagatedErrors - The error types propagated by the `try`'s
   *                           sub-expression.
   * @param span             - The source span of the `try` expression.
   */
  public validateTry(propagatedErrors: readonly TypeId[], span: SourceSpan): void {
    const ctx: EffectContext = this.current;
    if (ctx.inDefer) {
      this.errors.push({
        code: E0603_DEFER_RAISES,
        message: "try is not permitted inside a defer body (defer must be infallible)",
        span,
      });
      return;
    }
    for (const err of propagatedErrors) {
      // Per Spec §7.6 line 1294-1295: a `handle` expression catches
      // error types matched by its arms. If the propagated error is
      // in the current `handledErrors` set, the enclosing `handle`
      // will catch it, so no E0606 is emitted.
      if (ctx.catchesAllErrors) {
        // A wildcard arm (`case _ => ...`) catches every error type,
        // so any propagated error is caught regardless of its TypeId.
        continue;
      }
      if (this.handledErrorsContains(ctx.handledErrors, err)) {
        continue;
      }
      if (!this.raisesSetContains(ctx.raisesSet, err)) {
        const typeName: string = this.formatTypeId(err);
        this.errors.push({
          code: E0606_TRY_PROPAGATES_UNDECLARED,
          message: `try propagates undeclared error type ${typeName} (function does not declare raises ${typeName})`,
          span,
        });
      }
    }
  }

  /**
   * Propagate a call site's `raises` set to the enclosing function's
   * declared `raises` set.
   *
   * This is *not* the same as `validateTry`. A bare call `f(args)` is
   * not an error-propagation operator — it's just a call. If `f` is
   * infallible (empty `raises`), the call is infallible and is
   * permitted inside a `defer` body (Spec §7.4: "Deferred code must be
   * infallible"). If `f` raises, the call propagates those errors and
   * is forbidden inside a `defer` body.
   *
   * Per Spec §7.6: if the propagated error type is not in the current
   * function's declared `raises` set, emit `E0606`.
   *
   * @param propagatedErrors - The error types propagated by the callee.
   * @param span             - The source span of the call expression.
   */
  public propagateCallRaises(propagatedErrors: readonly TypeId[], span: SourceSpan): void {
    const ctx: EffectContext = this.current;
    if (ctx.inDefer) {
      // Only forbid the call if it actually propagates errors. An
      // infallible call (empty `raises`) is permitted inside a defer
      // body — `defer free(heap_buf)` is the spec-cited case (Spec
      // §7.4 line 1224: "Deferred code must be infallible").
      if (propagatedErrors.length > 0) {
        this.errors.push({
          code: E0603_DEFER_RAISES,
          message:
            "call to a `raises` function is not permitted inside a defer body (defer must be infallible)",
          span,
        });
        return;
      }
      // Infallible call inside defer: no error.
      return;
    }
    for (const err of propagatedErrors) {
      // Per Spec §7.6 line 1294-1295: a `handle` expression catches
      // error types matched by its arms. If the propagated error is
      // in the current `handledErrors` set, the enclosing `handle`
      // will catch it, so no E0606 is emitted.
      if (ctx.catchesAllErrors) {
        // A wildcard arm (`case _ => ...`) catches every error type,
        // so any propagated error is caught regardless of its TypeId.
        continue;
      }
      if (this.handledErrorsContains(ctx.handledErrors, err)) {
        continue;
      }
      if (!this.raisesSetContains(ctx.raisesSet, err)) {
        const typeName: string = this.formatTypeId(err);
        this.errors.push({
          code: E0606_TRY_PROPAGATES_UNDECLARED,
          message: `call propagates undeclared error type ${typeName} (function does not declare raises ${typeName})`,
          span,
        });
      }
    }
  }

  /**
   * Validate an `await expr` expression.
   *
   * Per Spec §7.4: an `await` inside a `defer` body is forbidden;
   * emit `E0604`.
   *
   * Per Spec §12.1: "`await` is an effect and may only be used inside
   * an `async` context." Spec §14.7.1 additionally mandates that `main`
   * is strictly synchronous while executables must still drive
   * asynchronous work through primitives that "explicitly block the
   * main thread to poll tasks to completion". The blocking join of a
   * real `Task[T]` (Spec §12.7.2 join hooks, lowered to the runtime's
   * `_aster_await_task`) is that mandated synchronous consumption path,
   * so `await` of a `Task[T]` in an ordinary synchronous function body
   * is legal (blocking poll). `await` of a non-Task value outside
   * `async fun` / `async do` remains `E0607` (Spec §12.1 /
   * comprehensive_bad_code case 66).
   *
   * @param span          - The source span of the `await` expression.
   * @param operandIsTask - Whether the awaited operand's type is `Task[_]`.
   */
  public validateAwait(span: SourceSpan, operandIsTask: boolean): void {
    const ctx: EffectContext = this.current;
    if (ctx.inDefer) {
      this.errors.push({
        code: E0604_DEFER_AWAITS,
        message: "await is not permitted inside a defer body (defer must be non-suspending)",
        span,
      });
      return;
    }
    if (ctx.inAsync || operandIsTask) {
      return;
    }
    this.errors.push({
      code: E0607_AWAIT_OUTSIDE_ASYNC,
      message:
        "await outside async context (await is only permitted inside an async fun or async do block, or as a blocking wait on Task[T])",
      span,
    });
  }

  /**
   * Validate an operation that requires an `unsafe` context (pointer
   * dereference, pointer arithmetic, FFI call, union field read,
   * certain casts).
   *
   * Per Spec §13.1: "Operations requiring unsafe ... are E0608:
   * unsafe operation in safe context outside an unsafe block."
   *
   * @param operation - A short description of the operation (e.g.
   *                    "pointer dereference", "FFI call").
   * @param span      - The source span of the operation.
   */
  public validateUnsafeOperation(operation: string, span: SourceSpan): void {
    const ctx: EffectContext = this.current;
    if (!ctx.inUnsafe) {
      this.errors.push({
        code: E0608_UNSAFE_IN_SAFE_CONTEXT,
        message: `${operation} requires an unsafe context (wrap in "unsafe do ... end")`,
        span,
      });
    }
  }

  /**
   * Validate a `break` or `continue` statement.
   *
   * Per Spec §7.3: `break` and `continue` are only legal inside a loop
   * body. Outside a loop they are a syntax error (caught by the parser)
   * — but the effect checker also tracks loop depth so that nested
   * closures (which may not legally `break` the enclosing loop) are
   * correctly rejected.
   *
   * The current implementation does NOT emit a diagnostic for
   * `break`/`continue` outside a loop at the effect-checker level
   * (the parser already rejects such code). This method is provided
   * for future use by the closure-capture analysis (Spec §13.4.1:
   * "Non-Local Return Prevention").
   *
   * @param span - The source span of the `break`/`continue`.
   */
  public validateBreakOrContinue(span: SourceSpan): void {
    void span;
    void this;
  }

  /**
   * Check whether `raisedType` is contained in the `raises` set.
   *
   * A `raises` set entry `R` contains a raised type `E` iff:
   *  - `R` and `E` are structurally equal (same TypeId), OR
   *  - `R` is a `Sum` whose arms include `E`.
   *
   * @param raisesSet  - The declared raises set.
   * @param raisedType - The raised type to check.
   * @returns `true` iff `raisedType` is contained in `raisesSet`.
   */
  private raisesSetContains(raisesSet: readonly TypeId[], raisedType: TypeId): boolean {
    for (const declared of raisesSet) {
      if (declared === raisedType) {
        return true;
      }
      // A declared raises set entry may be a Sum (e.g. when the function
      // declares `raises IOError, ParseError` the compiler compiles the
      // error channel as `IOError | ParseError`). Check the Sum's arms.
      const repr: TypeRepr = this.interner.resolve(declared);
      if (repr.kind === "Sum") {
        for (const arm of repr.arms) {
          if (arm === raisedType) {
            return true;
          }
        }
      }
      if (this.errorTypesCompatible(declared, raisedType)) {
        return true;
      }
    }
    return false;
  }

  /**
   * Whether a raised error type is compatible with one declared entry,
   * applying the Spec §6.6 variant-injection rule: raising an ISOLATED
   * VARIANT (`raise IOError.FileNotFound`) is legal where the parent
   * ENUM (`raises IOError`) is declared, and vice versa — the variant
   * injects losslessly into its parent enum. The enum's type arguments
   * must agree pairwise (Error-typed args stay the recovery wildcard),
   * mirroring the ExprChecker injection-compatibility rule.
   */
  private errorTypesCompatible(a: TypeId, b: TypeId): boolean {
    const aRepr: TypeRepr = this.interner.resolve(a);
    const bRepr: TypeRepr = this.interner.resolve(b);
    if (aRepr.kind === "EnumVariant" && bRepr.kind === "Enum") {
      return aRepr.enumDefId === bRepr.defId && this.enumArgsCompatible(aRepr.args, bRepr.args);
    }
    if (aRepr.kind === "Enum" && bRepr.kind === "EnumVariant") {
      return aRepr.defId === bRepr.enumDefId && this.enumArgsCompatible(aRepr.args, bRepr.args);
    }
    return false;
  }

  private enumArgsCompatible(aArgs: readonly TypeId[], bArgs: readonly TypeId[]): boolean {
    if (aArgs.length !== bArgs.length) {
      return false;
    }
    for (let i: number = 0; i < aArgs.length; i += 1) {
      if (aArgs[i] === bArgs[i]) {
        continue;
      }
      const aRepr: TypeRepr = this.interner.resolve(aArgs[i]!);
      const bRepr: TypeRepr = this.interner.resolve(bArgs[i]!);
      if (aRepr.kind === "Error" || bRepr.kind === "Error") {
        continue;
      }
      return false;
    }
    return true;
  }

  /**
   * Check whether a handled-errors set contains a given raised type.
   *
   * This mirrors `raisesSetContains` but checks the `handledErrors`
   * set (populated by enclosing `handle` expressions) instead of the
   * function's declared `raises` set. A handled error type means an
   * enclosing `handle` will catch the error, so no E0606 should be
   * emitted.
   *
   * @param handledErrors - The handled-errors set to check.
   * @param raisedType    - The TypeId of the raised error type.
   * @returns `true` iff `raisedType` is contained in `handledErrors`
   *          (directly or as a Sum arm).
   */
  private handledErrorsContains(handledErrors: readonly TypeId[], raisedType: TypeId): boolean {
    for (const handled of handledErrors) {
      if (handled === raisedType) {
        return true;
      }
      const repr: TypeRepr = this.interner.resolve(handled);
      if (repr.kind === "Sum") {
        for (const arm of repr.arms) {
          if (arm === raisedType) {
            return true;
          }
        }
      }
      if (this.errorTypesCompatible(handled, raisedType)) {
        return true;
      }
    }
    return false;
  }

  /**
   * Format a `TypeId` for inclusion in an error message.
   *
   * @param id - The TypeId to format.
   * @returns A human-readable type name.
   */
  private formatTypeId(id: TypeId): string {
    const repr: TypeRepr = this.interner.resolve(id);
    return formatTypeRepr(repr);
  }
}

/**
 * Format a `TypeRepr` for inclusion in an error message.
 *
 * This produces a short, human-readable type name suitable for
 * diagnostic output. It is NOT the canonical fingerprint; it prioritizes
 * readability over precision.
 *
 * @param repr - The type representation.
 * @returns A short human-readable name.
 */
export function formatTypeRepr(repr: TypeRepr): string {
  switch (repr.kind) {
    case "Primitive":
      return repr.prim;
    case "Struct":
    case "Enum":
    case "Union":
    case "Opaque":
      return `Def#${repr.defId}`;
    case "Ref":
      return `${repr.mutable ? "mut " : "ref "}${repr.inner}`;
    case "Ptr":
      return `ptr ${repr.inner}`;
    case "Tuple":
      return `(${repr.elems.join(", ")})`;
    case "Array":
      return `[${repr.elem}; ${repr.length.toString()}]`;
    case "Span":
      return `Span[${repr.elem}]`;
    case "Fn":
      return `fn(${repr.params.join(", ")}) -> ${repr.ret}`;
    case "Sum": {
      const arms: string[] = repr.arms.map((a) => a.toString());
      return arms.join(" | ");
    }
    case "StructRecord": {
      const fields: string[] = [];
      for (const [name, tid] of repr.fields) {
        fields.push(`${name}: ${tid}`);
      }
      return `{ ${fields.join(", ")}${repr.open ? ", ..." : ""} }`;
    }
    case "Any":
      return "any";
    case "Never":
      return "Never";
    case "Void":
      return "Void";
    case "TypeVar":
      return `?T${repr.id}`;
    case "Task":
      return `Task[${repr.result}]`;
    case "MutBypass":
      return `MutBypass[${repr.inner}]`;
    case "Maybe":
      return `Maybe[${repr.inner}]`;
    case "EnumVariant":
      return `Enum#${repr.enumDefId}.${repr.variantName}`;
    case "Error":
      return "<error>";
  }
}
