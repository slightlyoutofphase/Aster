/**
 * @file PanicStrategy.ts
 * @module asterc.common.panic_strategy
 *
 * The panic strategy selection shared by the CLI, the driver, and the C
 * codegen (Spec §7.6.1; Master Plan §6.2).
 *
 * The strategy is chosen once on the command line (`--panic abort|unwind`)
 * and consumed in exactly two places:
 *
 *  1. {@link ../phase10_codegen_c/CPanicUnwind} — per-function cleanup-frame
 *     emission (the `setjmp` unwind frame exists only in `"unwind"` mode).
 *  2. {@link ../phase10_codegen_c/RuntimeHeaders} — the `aster_prelude.h`
 *     panic runtime and the `aster_runtime.c` TLS definitions (the unwind
 *     chain globals exist only in `"unwind"` mode).
 *
 * Every construction site must pass the strategy explicitly — the flag was
 * historically parsed but never read; a defaulted
 * parameter here would silently recreate that failure mode.
 */

/**
 * The selected panic strategy (Spec §7.6.1).
 *
 * - `"unwind"` (default): `panic` initiates stack unwinding; all `defer`
 *   blocks and `Finalizer` methods execute deterministically during the
 *   unwind; the process aborts when the unwind chain is exhausted.
 * - `"abort"`: unwinding is completely disabled — destructors (`defer`
 *   blocks and `Finalizer` methods) are bypassed on the panic path and the
 *   process halts instantly at the panic site. Defers still execute on
 *   NORMAL scope exits; only the panic path bypasses them.
 */
export type PanicStrategy = "abort" | "unwind";
