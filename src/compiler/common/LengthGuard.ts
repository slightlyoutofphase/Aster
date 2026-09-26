/**
 * @file LengthGuard.ts
 * @module asterc.common.length_guard
 *
 * Exact-representation guard for array-length / element-count values.
 *
 * The compiler represents array lengths and repeat counts as unbounded
 * `bigint` values (Spec §7.7 integer domain), while layout arithmetic and
 * element-expansion loops run in the JS `number` domain. A JS `number`
 * represents integers exactly only up to `Number.MAX_SAFE_INTEGER`
 * (2^53 - 1); converting a `bigint` above that bound silently rounds to a
 * neighboring value (e.g. 2^53 + 1 becomes 2^53), and converting an
 * astronomically large `bigint` (above ~2^1024) yields `Infinity`. A length
 * that crosses either threshold would silently change the emitted C array
 * size, the element-expansion count, or turn an element loop into an
 * infinite loop.
 *
 * Every site that converts a length-shaped `bigint` into a `number` (array
 * layout, aggregate element expansion, repeat lowering, per-element drop
 * loops) must treat a `true` result from {@link lengthExceedsExactRange} as
 * a fail-closed condition: reject the length with a diagnostic (or a fatal
 * codegen ICE when the length materialized after analysis) instead of
 * continuing with an inexact count.
 */

/**
 * The largest non-negative integer value a JS `number` represents exactly
 * (`Number.MAX_SAFE_INTEGER`, 2^53 - 1).
 */
export const MAX_EXACT_LENGTH: bigint = (1n << 53n) - 1n;

/**
 * Whether a length-shaped `bigint` cannot convert to a JS `number` exactly.
 *
 * The predicate covers both failure shapes of the `bigint` → `number`
 * conversion: precision loss above 2^53 - 1 and the `Infinity` overflow
 * above ~2^1024 (both are values above the exact bound), as well as
 * negative counts, which no array or repeat can materialize and which
 * previously lowered to broken C (empty initializer lists or negative C
 * array bounds).
 *
 * @param length - The length or count to test (array length, repeat count,
 *                 or element count).
 * @returns `true` when the value is negative or above
 *          {@link MAX_EXACT_LENGTH}; the caller must fail closed.
 */
export function lengthExceedsExactRange(length: bigint): boolean {
  return length < 0n || length > MAX_EXACT_LENGTH;
}
