/**
 * @file Result.ts
 * @module asterc.common.result
 *
 * Strict monadic `Result[T, E]` type representation.
 *
 * Per the AsterToCTranspilerImplementationMasterPlan §1.3 ("Self-Hosting
 * Readiness") and §3.3 ("Result Type"), ALL fallible compiler functions MUST
 * return a `Result<T, E>` value rather than throwing JavaScript exceptions. The
 * ESLint configuration enforces this by banning `ThrowStatement` outright.
 *
 * This module provides:
 *  - The {@link Result} discriminated union (`{ ok: true; value: T } | { ok: false; error: E }`).
 *  - The {@link ok} and {@link err} constructor helpers.
 *  - A small set of pure combinator helpers (`map`, `mapErr`, `andThen`, `match`)
 *    that keep call-sites free of repetitive `if (r.ok)` boilerplate while
 *    remaining total (no exceptions, no `null`/`undefined` sentinels).
 */

/**
 * The canonical Result discriminated union.
 *
 * A `Result` is either a successful {@link Ok} carrying a value of type `T`,
 * or a failed {@link Err} carrying an error of type `E`. The `ok` boolean
 * literal acts as the discriminating tag so that TypeScript narrows the union
 * correctly in `if (r.ok)` branches.
 *
 * @typeParam T - The success value type.
 * @typeParam E - The error value type.
 */
export type Result<T, E> =
  { readonly ok: true; readonly value: T } | { readonly ok: false; readonly error: E };

/**
 * The successful variant of {@link Result}.
 *
 * @typeParam T - The success value type.
 */
export type Ok<T> = { readonly ok: true; readonly value: T };

/**
 * The failed variant of {@link Result}.
 *
 * @typeParam E - The error value type.
 */
export type Err<E> = { readonly ok: false; readonly error: E };

/**
 * Construct a successful `Result` wrapping `value`.
 *
 * @typeParam T - The success value type.
 * @typeParam E - The error value type (inferred from the call-site context).
 * @param value - The success payload.
 * @returns A {@link Ok} result.
 */
export function ok<T, E = never>(value: T): Result<T, E> {
  return { ok: true, value };
}

/**
 * Construct a failed `Result` wrapping `error`.
 *
 * @typeParam E - The error value type.
 * @typeParam T - The success value type (inferred from the call-site context).
 * @param error - The error payload.
 * @returns An {@link Err} result.
 */
export function err<E, T = never>(error: E): Result<T, E> {
  return { ok: false, error };
}

/**
 * Apply `fn` to the success value of `r`, leaving errors untouched.
 *
 * This is the functor map over `Result`. It is total: it never throws and never
 * returns a sentinel value.
 *
 * @typeParam T - Original success value type.
 * @typeParam U - Mapped success value type.
 * @typeParam E - Error value type.
 * @param r   - The source result.
 * @param fn  - Pure transformation applied when `r` is successful.
 * @returns A new `Result<U, E>`.
 */
export function map<T, U, E>(r: Result<T, E>, fn: (value: T) => U): Result<U, E> {
  return r.ok ? ok<U, E>(fn(r.value)) : err<E, U>(r.error);
}

/**
 * Apply `fn` to the error value of `r`, leaving successes untouched.
 *
 * @typeParam T - Success value type.
 * @typeParam E - Original error value type.
 * @typeParam F - Mapped error value type.
 * @param r   - The source result.
 * @param fn  - Pure transformation applied when `r` is a failure.
 * @returns A new `Result<T, F>`.
 */
export function mapErr<T, E, F>(r: Result<T, E>, fn: (error: E) => F): Result<T, F> {
  return r.ok ? ok<T, F>(r.value) : err<F, T>(fn(r.error));
}

/**
 * Monadic bind: apply `fn` to the success value, producing a new `Result`.
 *
 * Failures short-circuit and are re-wrapped with the new error type parameter.
 *
 * @typeParam T - Original success value type.
 * @typeParam U - Chained success value type.
 * @typeParam E - Original error value type.
 * @typeParam F - Chained error value type.
 * @param r   - The source result.
 * @param fn  - Fallible transformation applied when `r` is successful.
 * @returns A new `Result<U, E | F>`.
 */
export function andThen<T, U, E, F>(
  r: Result<T, E>,
  fn: (value: T) => Result<U, F>,
): Result<U, E | F> {
  return r.ok ? fn(r.value) : err<E | F, U>(r.error);
}

/**
 * Structural destructuring of a `Result` into a value of type `R`.
 *
 * Exactly one branch is invoked depending on the discriminant. This is the
 * idiomatic total-elimination form for `Result`.
 *
 * @typeParam T - Success value type.
 * @typeParam E - Error value type.
 * @typeParam R - Unified output type.
 * @param r        - The source result.
 * @param onOk     - Continuation invoked with the success value.
 * @param onErr    - Continuation invoked with the error value.
 * @returns The value produced by whichever branch was taken.
 */
export function match<T, E, R>(r: Result<T, E>, onOk: (value: T) => R, onErr: (error: E) => R): R {
  return r.ok ? onOk(r.value) : onErr(r.error);
}

/**
 * Flatten a `Result<Result<T, E>, E>` into a `Result<T, E>`.
 *
 * Useful when an inner fallible operation is already wrapped in a `Result`.
 *
 * @typeParam T - Inner success value type.
 * @typeParam E - Error value type (shared by both layers).
 * @param r - The nested result.
 * @returns A flattened `Result<T, E>`.
 */
export function flatten<T, E>(r: Result<Result<T, E>, E>): Result<T, E> {
  return r.ok ? r.value : err<E, T>(r.error);
}

/**
 * Convert a `Result` to an `Array` containing exactly the success value or
 * nothing. Useful for `for...of` iteration over optional fallible values.
 *
 * @typeParam T - Success value type.
 * @typeParam E - Error value type.
 * @param r - The source result.
 * @returns `[value]` when successful, `[]` otherwise.
 */
export function toArray<T, E>(r: Result<T, E>): readonly T[] {
  return r.ok ? [r.value] : [];
}

/**
 * The canonical "not found" error type.
 *
 * Used as the error channel of {@link Result} for any lookup, backtracking,
 * or optional-retrieval function that fails because the target entity is
 * absent. Per the AsterToCTranspilerImplementationMasterPlan §1.3
 * ("Self-Hosting Readiness") and §3.3 ("Result Type"), such functions MUST
 * return `Result<T, NotFound>` rather than `T | null` (which would require
 * an illegal `return null` evasion of the `no-null-return` eslint rule).
 *
 * `NotFound` is a branded unit type: the only inhabitant is the singleton
 * returned by {@link notFound}. This guarantees that error-channel
 * discrimination is exhaustive and total — there is exactly one way for a
 * lookup to fail.
 */
export interface NotFound {
  readonly _notFoundBrand: unique symbol;
}

/**
 * The singleton inhabitant of {@link NotFound}.
 *
 * Constructed once and re-used by every {@link notFound} call so that
 * identity-based comparisons remain stable. The branded interface ensures
 * TypeScript rejects any attempt to fabricate a `NotFound` literal by hand.
 */
const NOT_FOUND_SINGLETON: NotFound = {
  _notFoundBrand: Symbol("NotFound"),
} as NotFound;

/**
 * Construct a failed `Result` whose error channel is {@link NotFound}.
 *
 * This is the canonical "lookup miss" sentinel per the Aster transpiler
 * master plan §1.3. Replaces the prior `const absent: T | null = null;
 * return absent;` evasion pattern with a total, type-safe form.
 *
 * @typeParam T - The success value type (inferred from the call-site context).
 * @returns A `Result<T, NotFound>` in the error state.
 */
export function notFound<T>(): Result<T, NotFound> {
  return err<NotFound, T>(NOT_FOUND_SINGLETON);
}

/**
 * Convenience type alias for the common case of a lookup that may fail with
 * {@link NotFound}. `LookupResult<T>` is shorthand for `Result<T, NotFound>`.
 *
 * @typeParam T - The success value type.
 */
export type LookupResult<T> = Result<T, NotFound>;
