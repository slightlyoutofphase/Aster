/**
 * @file CodegenIce.ts
 * @module asterc.phase10_codegen_c.codegen_ice
 *
 * Internal-compiler-error codes for Phase 10 C lowering (Master Plan §6.3,
 * §17). After analysis has accepted a program, codegen is a total function
 * over that MIR. Any hole is `fatal` `F09xx`: halt immediately, write no
 * `.c` / `.h` / `.amu`, do not invoke the host C compiler, and exit
 * non-zero.
 *
 * These codes are unreachable on a finished compiler. Language errors stay
 * `E0xxx` and are emitted before MIR is handed to codegen.
 */

/**
 * Fatal ICE diagnostic codes used when C codegen cannot represent accepted
 * MIR (Master Plan §17).
 */
export type CodegenIceCode = "F0901" | "F0903" | "F0904" | "F0905" | "F0906" | "F0907" | "F0908";

/**
 * Callback invoked when a Phase 10 lowering hole is hit.
 *
 * The receiver emits a `fatal` diagnostic and marks the compilation aborted.
 * Lowering must not continue writing a translation unit after this fires.
 *
 * @param code    - The `F09xx` ICE code.
 * @param message - Human-readable description of the inexpressible mapping.
 */
export type CodegenIceReporter = (code: CodegenIceCode, message: string) => void;

/** `F0901`: missing callee / body for a source-backed non-extern function. */
export const F0901_MISSING_CALLEE: CodegenIceCode = "F0901";

/** `F0903`: inexpressible MIR→C mapping or dropped value. */
export const F0903_INEXPRESSIBLE_MAPPING: CodegenIceCode = "F0903";

/** `F0904`: `@intrinsic` miss or arity mismatch. */
export const F0904_INTRINSIC_MISS: CodegenIceCode = "F0904";

/** `F0905`: async / `Suspend` would be emitted as ordinary sync C. */
export const F0905_ASYNC_AS_SYNC: CodegenIceCode = "F0905";

/** `F0906`: `Error` or cycle-placeholder `Opaque<defId>` reached codegen. */
export const F0906_POISON_AT_CODEGEN: CodegenIceCode = "F0906";

/** `F0907`: unsubstituted `TypeVar` / associated type reached C layout. */
export const F0907_UNSUBSTITUTED_TYPEVAR: CodegenIceCode = "F0907";

/** `F0908`: an emit-worthy specialization was neither emitted nor covered by a reused artifact. */
export const F0908_UNPLACED_SPECIALIZATION: CodegenIceCode = "F0908";

/**
 * Canonical ICE message prefix required by Master Plan §17 (C mapping holes
 * are internal compiler errors, not user language diagnostics).
 *
 * @param code    - The `F09xx` code.
 * @param detail  - Specific hole description.
 * @returns The diagnostic message text.
 */
export function codegenIceMessage(code: CodegenIceCode, detail: string): string {
  switch (code) {
    case "F0901":
      return `internal compiler error: C codegen has no callee/body to emit (${detail})`;
    case "F0903":
      return `internal compiler error: C codegen cannot represent this MIR type mapping (${detail})`;
    case "F0904":
      return `internal compiler error: @intrinsic intercept missing or invoked with the wrong arity (${detail})`;
    case "F0905":
      return `internal compiler error: async fun / async do / Suspend would be emitted as ordinary sync C (${detail})`;
    case "F0906":
      return `internal compiler error: Error-typed or cycle-placeholder Opaque value reached C codegen (${detail})`;
    case "F0907":
      return `internal compiler error: unsubstituted TypeVar reached C layout (${detail})`;
    case "F0908":
      return `internal compiler error: specialization has no definition in any emitted or reused translation unit (${detail})`;
  }
}
