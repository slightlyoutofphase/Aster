/**
 * @file RuntimeHeaders.ts
 * @module asterc.phase10_codegen_c.runtime_headers
 *
 * The Aster C runtime prelude: the master header `aster_prelude.h`
 * containing the type definitions, ZST macros, panic/unwind runtime,
 * and the runtime header file contents copied verbatim from
 * `src/libaster/c_runtime/`.
 *
 * Per Master Plan §16.1, every generated `.c` file starts with:
 *
 * ```c
 * #include <stdint.h>
 * #include <stddef.h>
 * #include <stdbool.h>
 * #include <setjmp.h>
 * #include <stdlib.h>
 * #include <stdio.h>
 * #include <string.h>
 * #include "aster_executor.h"
 * #include "aster_atomics.h"
 * ```
 *
 * The runtime headers `aster_executor.h` and `aster_atomics.h` are
 * physically copied into the output directory at the start of every
 * build so the C compiler can find them via the local `#include "..."`
 * path. The `aster_prelude.h` is generated fresh by this module on
 * every build and contains the type definitions and panic/unwind
 * runtime that ALL translation units share.
 *
 * Per §17.9, the panic/unwind runtime uses `<setjmp.h>` structured
 * around Thread-Local Storage to implement the unwind chain.
 */

import { readFileSync, existsSync } from "node:fs";
import { resolve } from "node:path";

/**
 * The path to the embedded C runtime header directory.
 *
 * Per Master Plan §2 Repository Layout, the runtime headers live at
 * `src/libaster/c_runtime/`.
 */
export const RUNTIME_HEADERS_DIR: string = resolve("src/libaster/c_runtime");

/**
 * The file name of the master prelude header emitted into the output
 * directory.
 */
export const PRELUDE_HEADER_NAME: string = "aster_prelude.h";

/**
 * The file name of the executor runtime header (copied verbatim from
 * `src/libaster/c_runtime/`).
 */
export const EXECUTOR_HEADER_NAME: string = "aster_executor.h";

/**
 * The file name of the atomics runtime header (copied verbatim from
 * `src/libaster/c_runtime/`).
 */
export const ATOMICS_HEADER_NAME: string = "aster_atomics.h";

/**
 * The file name of the single-translation-unit runtime definitions
 * file emitted per build.
 *
 * Per Master Plan §17.9, the panic/unwind runtime relies on three
 * `_Thread_local` globals (`_aster_unwind_top`, `_aster_is_unwinding`,
 * `_aster_panic_msg`). These are DECLARED `extern` in `aster_prelude.h`
 * (so every TU can see them) but DEFINED exactly once in this file —
 * otherwise every TU that includes the prelude would emit its own
 * definition into `.tbss`, causing multiple-definition link errors
 * when the `.o` files are linked together.
 */
export const RUNTIME_C_NAME: string = "aster_runtime.c";

/**
 * Read the contents of `aster_executor.h` from the embedded runtime
 * headers directory.
 *
 * @returns The full text of `aster_executor.h`.
 */
export function readExecutorHeader(): string {
  const path: string = resolve(RUNTIME_HEADERS_DIR, EXECUTOR_HEADER_NAME);
  if (!existsSync(path)) {
    return "/* aster_executor.h: not found in src/libaster/c_runtime/ */\n";
  }
  return readFileSync(path, { encoding: "utf8" });
}

/**
 * Read the contents of `aster_atomics.h` from the embedded runtime
 * headers directory.
 *
 * @returns The full text of `aster_atomics.h`.
 */
export function readAtomicsHeader(): string {
  const path: string = resolve(RUNTIME_HEADERS_DIR, ATOMICS_HEADER_NAME);
  if (!existsSync(path)) {
    return "/* aster_atomics.h: not found in src/libaster/c_runtime/ */\n";
  }
  return readFileSync(path, { encoding: "utf8" });
}

/**
 * Generate the master `aster_prelude.h` header text.
 *
 * The prelude contains:
 *
 *  1. The ZST macros (Master Plan §16.2.1).
 *  2. The primitive type typedefs (§17.1).
 *  3. The span/text/bytes typedefs (§17.2).
 *  4. The Range/RangeInclusive typedefs (§17.22).
 *  5. The panic/unwind runtime (§17.9): the thread-local unwind chain,
 *     the `aster_panic()` macro, and the `aster_is_unwinding()`
 *     intrinsic.
 *  6. The checked-arithmetic runtime helpers (§17.11).
 *  7. The bounds-checking runtime helpers (§17.12).
 *  8. The common closure/task vtable typedefs (§17.7, §17.13).
 *
 * The prelude is included by EVERY generated `.c` file via the standard
 * preamble. It is emitted exactly once per build.
 *
 * @returns The full text of `aster_prelude.h`.
 */
export function generatePreludeHeader(): string {
  const parts: string[] = [];
  parts.push(PRELUDE_HEADER_BANNER);
  parts.push(PRELUDE_ZST_MACROS);
  parts.push(PRELUDE_PRIMITIVE_TYPES);
  parts.push(PRELUDE_SPAN_TEXT_BYTES);
  parts.push(PRELUDE_RANGE_TYPES);
  parts.push(PRELUDE_TYPEINFO_VTABLE);
  parts.push(PRELUDE_UNWIND_RUNTIME);
  parts.push(PRELUDE_CHECKED_ARITHMETIC);
  parts.push(PRELUDE_BOUNDS_CHECKS);
  parts.push(PRELUDE_CLOSURE_TASK_VTABLES);
  parts.push(PRELUDE_FOOTER);
  return parts.join("\n");
}

/**
 * Generate the `aster_runtime.c` text — the single translation unit
 * that DEFINES the three thread-local panic/unwind globals declared
 * `extern` in `aster_prelude.h`.
 *
 * Per Master Plan §17.9, every TU that includes `aster_prelude.h` sees
 * the `extern` declarations and can read/write the globals. Exactly
 * one TU must provide the definitions; this is that TU. The codegen
 * emits `aster_runtime.c` once per build alongside the per-module
 * `.c` files and the optional `aster_main_wrapper.c`.
 *
 * The definitions are initialized to the same zero/NULL values the
 * prelude previously used as in-header initializers, so the runtime
 * semantics are unchanged.
 *
 * @returns The full text of `aster_runtime.c`.
 */
export function generateRuntimeC(): string {
  return `/*
 * aster_runtime.c — Aster-generated runtime definitions file.
 *
 * This file is generated by the asterc compiler. Do not edit by hand.
 *
 * Per Master Plan §17.9, the three thread-local panic/unwind globals
 * are DECLARED extern in aster_prelude.h (so every TU can see them)
 * and DEFINED here. Defining them in the header would cause
 * multiple-definition link errors because every TU includes it.
 *
 * This file is emitted exactly once per build alongside the per-module
 * .c files. It carries no executable code beyond the three definitions
 * and exists solely to satisfy the linker.
 */
#include "aster_executor.h"
#include "aster_prelude.h"

_Thread_local _aster_unwind_frame_t* _aster_unwind_top   = NULL;
_Thread_local uint8_t                _aster_is_unwinding = 0;
_Thread_local const char*            _aster_panic_msg    = NULL;
`;
}

const PRELUDE_HEADER_BANNER: string = `/*
 * aster_prelude.h — Aster-generated master header.
 *
 * This file is generated by the asterc compiler. Do not edit by hand.
 *
 * It is included by EVERY generated .c file via the standard preamble
 * (Master Plan §16.1). It contains:
 *   1. ZST macros (§16.2.1).
 *   2. Primitive type typedefs (§17.1).
 *   3. Span/Text/Bytes typedefs (§17.2).
 *   4. Range/RangeInclusive typedefs (§17.22).
 *   5. Panic/unwind runtime (§17.9).
 *   6. Checked-arithmetic helpers (§17.11).
 *   7. Bounds-checking helpers (§17.12).
 *   8. Common closure/task vtable typedefs (§17.7, §17.13).
 *
 * It also includes aster_executor.h (declarations only — the
 * implementation is compiled separately via aster_main_wrapper.c's
 * #define ASTER_EXECUTOR_IMPL) so that every TU can call the async
 * runtime functions (aster_spawn_task, aster_poll_spawned, etc.) and
 * reference the aster_task_vtable_t / aster_waker_t types.
 *
 * NOTE: aster_executor.h is included by each .c file's standard
 * preamble (before aster_prelude.h via aster_workspace.h), NOT by the
 * prelude itself. This avoids double-inclusion of the executor's
 * implementation section (which is outside the header's include guard)
 * when ASTER_EXECUTOR_IMPL is defined in aster_main_wrapper.c.
 */
#ifndef ASTER_PRELUDE_H
#define ASTER_PRELUDE_H

#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include <limits.h>
#include <setjmp.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>

/* NOTE: aster_executor.h is NOT included here. It is included by each
 * .c file's standard preamble (before this header is reached via
 * aster_workspace.h). Including it here would cause double-inclusion of
 * the executor's implementation section (which is outside its include
 * guard) when ASTER_EXECUTOR_IMPL is defined in aster_main_wrapper.c.
 * The executor types (aster_task_vtable_t, aster_waker_t,
 * aster_spawn_task, aster_poll_spawned, aster_thread_yield) are
 * available because the standard preamble includes aster_executor.h
 * before aster_workspace.h includes this header. */

#ifdef __cplusplus
extern "C" {
#endif`;

const PRELUDE_ZST_MACROS: string = `
/* ============================================================================
 * Zero-Sized Type (ZST) macros (Master Plan §16.2.1).
 *
 * GCC and Clang natively support zero-length arrays as a GNU extension.
 * MSVC permits zero-length arrays but may evaluate them as 1 byte; the
 * codegen strips ZST fields from composite layouts to avoid this hazard.
 * ========================================================================== */
#ifndef ASTER_ZST_DEFINED
#define ASTER_ZST_DEFINED
#if defined(__GNUC__) || defined(__clang__)
    /* GCC and Clang natively optimize zero-length arrays to 0 bytes. */
    #define ASTER_ZST_MEMBER char _zst[0]
#elif defined(_MSC_VER)
    /* MSVC permits zero-length arrays (Master Plan §16.2.1). Composite
     * layout still strips ZST fields so parent structs cannot grow. */
    #define ASTER_ZST_MEMBER char _zst[0]
#else
    /* Fallback for strictly conforming ISO C engines. */
    #define ASTER_ZST_MEMBER char _zst[0]
#endif
#endif /* ASTER_ZST_DEFINED */

/* The canonical ZST value type (Aster Void in value position). */
typedef struct { ASTER_ZST_MEMBER; } aster_void_t;`;

const PRELUDE_PRIMITIVE_TYPES: string = `
/* ============================================================================
 * Primitive type typedefs (Master Plan §17.1).
 *
 * Aster's primitive types map directly to C99 <stdint.h> types. The
 * Bool/Char/Nat types have non-obvious mappings:
 *   - Bool → uint8_t (0 = false, 1 = true; Master Plan §17.1).
 *   - Char → uint32_t (Unicode scalar value).
 *   - Nat  → size_t (const generic natural numbers).
 * ========================================================================== */
typedef int8_t   aster_I8_t;
typedef int16_t  aster_I16_t;
typedef int32_t  aster_I32_t;
typedef int64_t  aster_I64_t;
#if defined(__SIZEOF_INT128__)
typedef __int128          aster_I128_t;
typedef unsigned __int128 aster_U128_t;
#else
typedef struct { uint64_t lo; uint64_t hi; } aster_I128_t;
typedef struct { uint64_t lo; uint64_t hi; } aster_U128_t;
#endif
typedef uint8_t  aster_U8_t;
typedef uint16_t aster_U16_t;
typedef uint32_t aster_U32_t;
typedef uint64_t aster_U64_t;
typedef intptr_t aster_Isize_t;
typedef size_t   aster_Usize_t;
typedef float    aster_F32_t;
typedef double   aster_F64_t;
typedef uint8_t  aster_Bool_t;
typedef uint32_t aster_Char_t;
typedef size_t   aster_Nat_t;

/* Master Plan §17.1 mandates Bool → uint8_t (0 = false, 1 = true). */
_Static_assert(sizeof(aster_Bool_t) == 1, "Aster Bool requires sizeof(uint8_t) == 1");

/* Byte is structurally identical to U8 (Spec §4.1). */
typedef aster_U8_t aster_Byte_t;

/* Void in return position is C void; in value position it is the ZST
 * struct aster_void_t. Never use aster_Void_t as a struct field —
 * the codegen strips ZST fields from composite layouts.
 */
typedef void aster_Void_ret_t;`;

const PRELUDE_SPAN_TEXT_BYTES: string = `
/* ============================================================================
 * Span, Text, Bytes typedefs (Master Plan §17.2).
 *
 * Spans are dynamically sized fat pointers (data + length). Text and
 * Bytes share the exact same structural memory layout as Span[U8] to
 * enable zero-overhead conversions and standard C library string
 * interop (Spec §4.1).
 *
 * Shared borrows (\`ref Text\` / \`ref Bytes\`) use the \`const\`-qualified
 * data pointer variants so C callers cannot mutate through a shared
 * Aster borrow without a cast (Spec §17.2). Owned / mutable views keep
 * the non-const \`aster_text_t\` / \`aster_bytes_t\` forms.
 * ========================================================================== */
typedef struct aster_span_uint8_t_t_s {
    uint8_t* data_ptr;
    size_t   len;
} aster_span_uint8_t_t;

typedef aster_span_uint8_t_t aster_text_t;
typedef aster_span_uint8_t_t aster_bytes_t;

typedef struct {
    const uint8_t* data_ptr;
    size_t         len;
} aster_text_ref_t;

typedef struct {
    const uint8_t* data_ptr;
    size_t         len;
} aster_bytes_ref_t;`;

const PRELUDE_RANGE_TYPES: string = `
/* ============================================================================
 * Range / RangeInclusive typedefs (Master Plan §17.22).
 *
 * Primitive loops and slices across Ranges are lowered directly into
 * raw integer tracking variables inside the MIR CFG. For variables
 * explicitly bound to the Range or RangeInclusive type, the codegen
 * emits these structs.
 * ========================================================================== */
typedef struct {
    size_t start;
    size_t finish;
} aster_Range_t;

typedef struct {
    size_t start;
    size_t finish_inclusive;
} aster_RangeInclusive_t;`;

const PRELUDE_TYPEINFO_VTABLE: string = `
/* ============================================================================
 * TypeInfo / FieldInfo reflection vtables (Spec §17.3 — "Reflection and
 * Opt-In Runtime Metadata").
 *
 * When a struct / enum / union is annotated \`@derive(RuntimeInfo)\`, the
 * compiler emits a static \`aster_TypeInfo_t\` global per type and a
 * synthesized \`<mangled>__type_info()\` accessor function that returns a
 * copy of the global. The global captures:
 *   - The type's source-level name (as a UTF-8 \`aster_text_t\` span).
 *   - The count of declared fields (\`field_count\`).
 *   - A pointer + length over a static \`aster_FieldInfo_t\` array.
 *
 * Aster surface typechecking models \`Type::info()\` as a synthesized
 * \`StructRecord { fields: Span[U8] }\` so \`.fields().len\` typechecks;
 * codegen projects that \`fields\` member onto \`fields_ptr\`/\`fields_len\`.
 * ========================================================================== */
typedef struct {
    aster_text_t name;
    size_t       offset;
    size_t       size;
} aster_FieldInfo_t;

typedef struct {
    aster_text_t         name;
    size_t               field_count;
    aster_FieldInfo_t*   fields_ptr;
    size_t               fields_len;
} aster_TypeInfo_t;`;

const PRELUDE_UNWIND_RUNTIME: string = `
/* ============================================================================
 * Panic and Unwinding runtime (Master Plan §17.9).
 *
 * Aster guarantees execution of defer blocks and Finalizer methods
 * during a panic unwind (§7.6.1). Because C lacks exceptions, the
 * codegen uses <setjmp.h> structured around Thread-Local Storage to
 * implement the unwind chain.
 *
 * The three thread-local globals below are DECLARED extern here and
 * DEFINED exactly once in \`aster_runtime.c\` (emitted per build).
 * Defining them in the header would cause multiple-definition link
 * errors because every translation unit includes this header.
 * ========================================================================== */
typedef struct _aster_unwind_frame {
    jmp_buf _jb;
    struct _aster_unwind_frame* _prev;
} _aster_unwind_frame_t;

extern _Thread_local _aster_unwind_frame_t* _aster_unwind_top;
extern _Thread_local uint8_t                 _aster_is_unwinding;
extern _Thread_local const char*             _aster_panic_msg;

static inline uint8_t aster_is_unwinding(void) {
    return _aster_is_unwinding;
}

static inline const char* aster_panic_message(void) {
    return _aster_panic_msg;
}

static inline __attribute__((unused)) _Noreturn void _aster_panic_impl(const char* msg, const char* file, int line) {
    if (_aster_is_unwinding) {
        fprintf(stderr, "Double panic detected during unwinding, aborting\\n");
        abort();
    }
    _aster_is_unwinding = 1;
    _aster_panic_msg = msg;
    fprintf(stderr, "panic at %s:%d: %s\\n", file, line, msg);
    if (_aster_unwind_top != NULL) {
        longjmp(_aster_unwind_top->_jb, 1);
    }
    abort();
}
#define aster_panic(msg) _aster_panic_impl((msg), __FILE__, __LINE__)

/* Continue propagating a panic up the unwind chain after a defer block
 * has executed. Called from the cleanup label of a function that
 * observed _aster_is_unwinding.
 */
static inline __attribute__((unused)) _Noreturn void _aster_continue_unwind(void) {
    if (_aster_unwind_top != NULL) {
        longjmp(_aster_unwind_top->_jb, 1);
    }
    abort();
}`;

/**
 * Describe one Aster integer width for prelude helper generation.
 */
interface IntegerHelperSpec {
  /** Suffix used in helper names (e.g. `"i32"`, `"usize"`). */
  readonly suffix: string;
  /** C type name used in the helper signature. */
  readonly cType: string;
  /** Unsigned C type used for wrapping arithmetic cast-through. */
  readonly unsignedCType: string;
  /** Bit width (for shift-amount bounds checks). */
  readonly bits: number;
  /** Whether the Aster type is signed. */
  readonly signed: boolean;
}

/**
 * Specs for every Aster integer type that requires checked / wrapping /
 * shift helpers (Master Plan §17.11; audit §3.1–§3.3).
 *
 * `I128` / `U128` are handled separately because their representation
 * depends on `__SIZEOF_INT128__`.
 */
const INTEGER_HELPER_SPECS: readonly IntegerHelperSpec[] = [
  { suffix: "i8", cType: "int8_t", unsignedCType: "uint8_t", bits: 8, signed: true },
  { suffix: "i16", cType: "int16_t", unsignedCType: "uint16_t", bits: 16, signed: true },
  { suffix: "i32", cType: "int32_t", unsignedCType: "uint32_t", bits: 32, signed: true },
  { suffix: "i64", cType: "int64_t", unsignedCType: "uint64_t", bits: 64, signed: true },
  { suffix: "isize", cType: "intptr_t", unsignedCType: "uintptr_t", bits: 0, signed: true },
  { suffix: "u8", cType: "uint8_t", unsignedCType: "uint8_t", bits: 8, signed: false },
  { suffix: "u16", cType: "uint16_t", unsignedCType: "uint16_t", bits: 16, signed: false },
  { suffix: "u32", cType: "uint32_t", unsignedCType: "uint32_t", bits: 32, signed: false },
  { suffix: "u64", cType: "uint64_t", unsignedCType: "uint64_t", bits: 64, signed: false },
  { suffix: "usize", cType: "size_t", unsignedCType: "size_t", bits: 0, signed: false },
];

/**
 * Emit checked +, -, *, /, rem helpers for one integer width.
 *
 * @param spec - The integer width descriptor.
 * @returns C source for the helpers.
 */
function emitCheckedHelpers(spec: IntegerHelperSpec): string {
  const { suffix, cType } = spec;
  const lines: string[] = [];
  for (const [op, builtin] of [
    ["add", "add"],
    ["sub", "sub"],
    ["mul", "mul"],
  ] as const) {
    lines.push(
      `static inline ${cType} _aster_${op}_${suffix}(${cType} a, ${cType} b) {`,
      `    ${cType} result;`,
      `    if (__builtin_${builtin}_overflow(a, b, &result)) aster_panic("Integer overflow");`,
      `    return result;`,
      `}`,
    );
  }
  lines.push(
    `static inline ${cType} _aster_div_${suffix}(${cType} a, ${cType} b) {`,
    `    if (b == (${cType})0) aster_panic("Division by zero");`,
    `    return a / b;`,
    `}`,
    `static inline ${cType} _aster_rem_${suffix}(${cType} a, ${cType} b) {`,
    `    if (b == (${cType})0) aster_panic("Division by zero");`,
    `    return a % b;`,
    `}`,
  );
  return lines.join("\n");
}

/**
 * Emit wrapping +%, -%, *% helpers for one integer width.
 *
 * @param spec - The integer width descriptor.
 * @returns C source for the helpers.
 */
function emitWrappingHelpers(spec: IntegerHelperSpec): string {
  const { suffix, cType, unsignedCType } = spec;
  return [
    `static inline ${cType} _aster_wrap_add_${suffix}(${cType} a, ${cType} b) {`,
    `    return (${cType})((${unsignedCType})a + (${unsignedCType})b);`,
    `}`,
    `static inline ${cType} _aster_wrap_sub_${suffix}(${cType} a, ${cType} b) {`,
    `    return (${cType})((${unsignedCType})a - (${unsignedCType})b);`,
    `}`,
    `static inline ${cType} _aster_wrap_mul_${suffix}(${cType} a, ${cType} b) {`,
    `    return (${cType})((${unsignedCType})a * (${unsignedCType})b);`,
    `}`,
  ].join("\n");
}

/**
 * Emit shift helpers with out-of-range amount checks for one width.
 *
 * @param spec - The integer width descriptor.
 * @returns C source for the helpers.
 */
function emitShiftHelpers(spec: IntegerHelperSpec): string {
  const { suffix, cType, unsignedCType, bits, signed } = spec;
  const bitsExpr: string = bits === 0 ? `(int)(sizeof(${cType}) * CHAR_BIT)` : String(bits);
  const shlBody: string = signed
    ? `return (${cType})((${unsignedCType})a << (unsigned)shift);`
    : `return (${cType})(a << (unsigned)shift);`;
  const shrBody: string = `return (${cType})(a >> shift);`;
  return [
    `static inline ${cType} _aster_shl_${suffix}(${cType} a, int64_t shift) {`,
    `    if (shift < 0 || shift >= ${bitsExpr}) aster_panic("Shift out of range");`,
    `    ${shlBody}`,
    `}`,
    `static inline ${cType} _aster_shr_${suffix}(${cType} a, int64_t shift) {`,
    `    if (shift < 0 || shift >= ${bitsExpr}) aster_panic("Shift out of range");`,
    `    ${shrBody}`,
    `}`,
  ].join("\n");
}

/**
 * Emit I128/U128 checked, wrapping, and shift helpers.
 *
 * On GCC/Clang (`__SIZEOF_INT128__`) these use `__int128` with the
 * same `__builtin_*_overflow` pattern as narrower widths. On platforms
 * without native 128-bit integers the soft `lo`/`hi` struct path is
 * used (Master Plan §17.11; audit §3.1).
 *
 * @returns C source for the 128-bit helpers.
 */
function emitI128Helpers(): string {
  return `
#if defined(__SIZEOF_INT128__)
static inline aster_I128_t _aster_add_i128(aster_I128_t a, aster_I128_t b) {
    aster_I128_t result;
    if (__builtin_add_overflow(a, b, &result)) aster_panic("Integer overflow");
    return result;
}
static inline aster_I128_t _aster_sub_i128(aster_I128_t a, aster_I128_t b) {
    aster_I128_t result;
    if (__builtin_sub_overflow(a, b, &result)) aster_panic("Integer overflow");
    return result;
}
static inline aster_I128_t _aster_mul_i128(aster_I128_t a, aster_I128_t b) {
    aster_I128_t result;
    if (__builtin_mul_overflow(a, b, &result)) aster_panic("Integer overflow");
    return result;
}
static inline aster_I128_t _aster_div_i128(aster_I128_t a, aster_I128_t b) {
    if (b == 0) aster_panic("Division by zero");
    return a / b;
}
static inline aster_I128_t _aster_rem_i128(aster_I128_t a, aster_I128_t b) {
    if (b == 0) aster_panic("Division by zero");
    return a % b;
}
static inline aster_I128_t _aster_wrap_add_i128(aster_I128_t a, aster_I128_t b) {
    return (aster_I128_t)((aster_U128_t)a + (aster_U128_t)b);
}
static inline aster_I128_t _aster_wrap_sub_i128(aster_I128_t a, aster_I128_t b) {
    return (aster_I128_t)((aster_U128_t)a - (aster_U128_t)b);
}
static inline aster_I128_t _aster_wrap_mul_i128(aster_I128_t a, aster_I128_t b) {
    return (aster_I128_t)((aster_U128_t)a * (aster_U128_t)b);
}
static inline aster_I128_t _aster_shl_i128(aster_I128_t a, int64_t shift) {
    if (shift < 0 || shift >= 128) aster_panic("Shift out of range");
    return (aster_I128_t)((aster_U128_t)a << (unsigned)shift);
}
static inline aster_I128_t _aster_shr_i128(aster_I128_t a, int64_t shift) {
    if (shift < 0 || shift >= 128) aster_panic("Shift out of range");
    return a >> shift;
}
static inline aster_U128_t _aster_add_u128(aster_U128_t a, aster_U128_t b) {
    aster_U128_t result;
    if (__builtin_add_overflow(a, b, &result)) aster_panic("Integer overflow");
    return result;
}
static inline aster_U128_t _aster_sub_u128(aster_U128_t a, aster_U128_t b) {
    aster_U128_t result;
    if (__builtin_sub_overflow(a, b, &result)) aster_panic("Integer overflow");
    return result;
}
static inline aster_U128_t _aster_mul_u128(aster_U128_t a, aster_U128_t b) {
    aster_U128_t result;
    if (__builtin_mul_overflow(a, b, &result)) aster_panic("Integer overflow");
    return result;
}
static inline aster_U128_t _aster_div_u128(aster_U128_t a, aster_U128_t b) {
    if (b == 0) aster_panic("Division by zero");
    return a / b;
}
static inline aster_U128_t _aster_rem_u128(aster_U128_t a, aster_U128_t b) {
    if (b == 0) aster_panic("Division by zero");
    return a % b;
}
static inline aster_U128_t _aster_wrap_add_u128(aster_U128_t a, aster_U128_t b) {
    return a + b;
}
static inline aster_U128_t _aster_wrap_sub_u128(aster_U128_t a, aster_U128_t b) {
    return a - b;
}
static inline aster_U128_t _aster_wrap_mul_u128(aster_U128_t a, aster_U128_t b) {
    return a * b;
}
static inline aster_U128_t _aster_shl_u128(aster_U128_t a, int64_t shift) {
    if (shift < 0 || shift >= 128) aster_panic("Shift out of range");
    return a << (unsigned)shift;
}
static inline aster_U128_t _aster_shr_u128(aster_U128_t a, int64_t shift) {
    if (shift < 0 || shift >= 128) aster_panic("Shift out of range");
    return a >> (unsigned)shift;
}
#else
/* Soft 128-bit path (MSVC / platforms without __int128). Checked
 * arithmetic panics on carry out of the high limb; wrapping variants
 * discard the carry. */
static inline aster_I128_t _aster_add_i128(aster_I128_t a, aster_I128_t b) {
    aster_I128_t r;
    r.lo = a.lo + b.lo;
    r.hi = a.hi + b.hi + (r.lo < a.lo ? 1ull : 0ull);
    /* Signed overflow: same-sign operands producing opposite-sign result. */
    if (((~(a.hi ^ b.hi) & (a.hi ^ r.hi)) & (1ull << 63)) != 0ull) {
        aster_panic("Integer overflow");
    }
    return r;
}
static inline aster_I128_t _aster_sub_i128(aster_I128_t a, aster_I128_t b) {
    aster_I128_t r;
    r.lo = a.lo - b.lo;
    r.hi = a.hi - b.hi - (a.lo < b.lo ? 1ull : 0ull);
    if ((( (a.hi ^ b.hi) & (a.hi ^ r.hi)) & (1ull << 63)) != 0ull) {
        aster_panic("Integer overflow");
    }
    return r;
}
static inline aster_I128_t _aster_mul_i128(aster_I128_t a, aster_I128_t b) {
    /* Soft multiply of low limbs only; non-trivial high limbs overflow. */
    if ((a.hi != 0ull && a.hi != UINT64_MAX) || (b.hi != 0ull && b.hi != UINT64_MAX)) {
        aster_panic("Integer overflow");
    }
    aster_I128_t r;
    r.lo = a.lo * b.lo;
    r.hi = 0;
    if (a.lo != 0ull && r.lo / a.lo != b.lo) aster_panic("Integer overflow");
    return r;
}
static inline aster_I128_t _aster_div_i128(aster_I128_t a, aster_I128_t b) {
    if (b.lo == 0ull && b.hi == 0ull) aster_panic("Division by zero");
    aster_panic("Soft I128 division not available on this target");
    return a;
}
static inline aster_I128_t _aster_rem_i128(aster_I128_t a, aster_I128_t b) {
    if (b.lo == 0ull && b.hi == 0ull) aster_panic("Division by zero");
    aster_panic("Soft I128 remainder not available on this target");
    return a;
}
static inline aster_I128_t _aster_wrap_add_i128(aster_I128_t a, aster_I128_t b) {
    aster_I128_t r;
    r.lo = a.lo + b.lo;
    r.hi = a.hi + b.hi + (r.lo < a.lo ? 1ull : 0ull);
    return r;
}
static inline aster_I128_t _aster_wrap_sub_i128(aster_I128_t a, aster_I128_t b) {
    aster_I128_t r;
    r.lo = a.lo - b.lo;
    r.hi = a.hi - b.hi - (a.lo < b.lo ? 1ull : 0ull);
    return r;
}
static inline aster_I128_t _aster_wrap_mul_i128(aster_I128_t a, aster_I128_t b) {
    aster_I128_t r;
    r.lo = a.lo * b.lo;
    r.hi = a.lo * b.hi + a.hi * b.lo;
    return r;
}
static inline aster_I128_t _aster_shl_i128(aster_I128_t a, int64_t shift) {
    if (shift < 0 || shift >= 128) aster_panic("Shift out of range");
    aster_I128_t r;
    if (shift == 0) return a;
    if (shift >= 64) {
        r.lo = 0;
        r.hi = a.lo << (unsigned)(shift - 64);
    } else {
        r.hi = (a.hi << (unsigned)shift) | (a.lo >> (unsigned)(64 - shift));
        r.lo = a.lo << (unsigned)shift;
    }
    return r;
}
static inline aster_I128_t _aster_shr_i128(aster_I128_t a, int64_t shift) {
    if (shift < 0 || shift >= 128) aster_panic("Shift out of range");
    aster_I128_t r;
    if (shift == 0) return a;
    if (shift >= 64) {
        r.hi = (uint64_t)((int64_t)a.hi >> 63); /* sign extend */
        r.lo = (uint64_t)((int64_t)a.hi >> (unsigned)(shift - 64));
    } else {
        r.lo = (a.lo >> (unsigned)shift) | (a.hi << (unsigned)(64 - shift));
        r.hi = (uint64_t)((int64_t)a.hi >> (unsigned)shift);
    }
    return r;
}
static inline aster_U128_t _aster_add_u128(aster_U128_t a, aster_U128_t b) {
    aster_U128_t r;
    r.lo = a.lo + b.lo;
    const uint64_t carry = r.lo < a.lo ? 1ull : 0ull;
    r.hi = a.hi + b.hi + carry;
    /* Unsigned overflow: high limb wrapped or carry into a full hi. */
    if (r.hi < a.hi || (r.hi == a.hi && carry != 0ull && b.hi == UINT64_MAX)) {
        aster_panic("Integer overflow");
    }
    if (r.hi < a.hi + b.hi) {
        aster_panic("Integer overflow");
    }
    return r;
}
static inline aster_U128_t _aster_sub_u128(aster_U128_t a, aster_U128_t b) {
    if (a.hi < b.hi || (a.hi == b.hi && a.lo < b.lo)) aster_panic("Integer overflow");
    aster_U128_t r;
    r.lo = a.lo - b.lo;
    r.hi = a.hi - b.hi - (a.lo < b.lo ? 1ull : 0ull);
    return r;
}
static inline aster_U128_t _aster_mul_u128(aster_U128_t a, aster_U128_t b) {
    if (a.hi != 0ull || b.hi != 0ull) aster_panic("Integer overflow");
    aster_U128_t r;
    r.lo = a.lo * b.lo;
    r.hi = 0;
    if (a.lo != 0ull && r.lo / a.lo != b.lo) aster_panic("Integer overflow");
    return r;
}
static inline aster_U128_t _aster_div_u128(aster_U128_t a, aster_U128_t b) {
    if (b.lo == 0ull && b.hi == 0ull) aster_panic("Division by zero");
    aster_panic("Soft U128 division not available on this target");
    return a;
}
static inline aster_U128_t _aster_rem_u128(aster_U128_t a, aster_U128_t b) {
    if (b.lo == 0ull && b.hi == 0ull) aster_panic("Division by zero");
    aster_panic("Soft U128 remainder not available on this target");
    return a;
}
static inline aster_U128_t _aster_wrap_add_u128(aster_U128_t a, aster_U128_t b) {
    aster_U128_t r;
    r.lo = a.lo + b.lo;
    r.hi = a.hi + b.hi + (r.lo < a.lo ? 1ull : 0ull);
    return r;
}
static inline aster_U128_t _aster_wrap_sub_u128(aster_U128_t a, aster_U128_t b) {
    aster_U128_t r;
    r.lo = a.lo - b.lo;
    r.hi = a.hi - b.hi - (a.lo < b.lo ? 1ull : 0ull);
    return r;
}
static inline aster_U128_t _aster_wrap_mul_u128(aster_U128_t a, aster_U128_t b) {
    aster_U128_t r;
    r.lo = a.lo * b.lo;
    r.hi = a.lo * b.hi + a.hi * b.lo;
    return r;
}
static inline aster_U128_t _aster_shl_u128(aster_U128_t a, int64_t shift) {
    if (shift < 0 || shift >= 128) aster_panic("Shift out of range");
    aster_U128_t r;
    if (shift == 0) return a;
    if (shift >= 64) {
        r.lo = 0;
        r.hi = a.lo << (unsigned)(shift - 64);
    } else {
        r.hi = (a.hi << (unsigned)shift) | (a.lo >> (unsigned)(64 - shift));
        r.lo = a.lo << (unsigned)shift;
    }
    return r;
}
static inline aster_U128_t _aster_shr_u128(aster_U128_t a, int64_t shift) {
    if (shift < 0 || shift >= 128) aster_panic("Shift out of range");
    aster_U128_t r;
    if (shift == 0) return a;
    if (shift >= 64) {
        r.hi = 0;
        r.lo = a.hi >> (unsigned)(shift - 64);
    } else {
        r.lo = (a.lo >> (unsigned)shift) | (a.hi << (unsigned)(64 - shift));
        r.hi = a.hi >> (unsigned)shift;
    }
    return r;
}
#endif
`.trim();
}

/**
 * Build the complete checked / wrapping / shift arithmetic prelude
 * section covering every Aster integer type (Master Plan §17.11).
 *
 * @returns The C source text for `PRELUDE_CHECKED_ARITHMETIC`.
 */
function buildCheckedArithmeticPrelude(): string {
  const parts: string[] = [
    `/* ============================================================================
 * Checked-arithmetic helpers (Master Plan §17.11).
 *
 * Default integer operations use GCC/Clang builtins to satisfy Aster's
 * mandate that integer overflow traps/panics in safe code. The wrapping
 * variants (+%, -%, *%) intentionally strip the overflow checks by
 * casting to unsigned to ensure defined overflow behavior in C. Shift
 * helpers reject out-of-range shift amounts before applying << / >>.
 * ========================================================================== */`,
  ];
  for (const spec of INTEGER_HELPER_SPECS) {
    parts.push(emitCheckedHelpers(spec));
    parts.push(emitWrappingHelpers(spec));
    parts.push(emitShiftHelpers(spec));
  }
  parts.push(emitI128Helpers());
  return "\n" + parts.join("\n") + "\n";
}

const PRELUDE_CHECKED_ARITHMETIC: string = buildCheckedArithmeticPrelude();

const PRELUDE_BOUNDS_CHECKS: string = `
/* ============================================================================
 * Bounds-checking helpers (Master Plan §17.12).
 *
 * Aster mandates physical bounds checks before every array/span index.
 * ========================================================================== */
static inline size_t _aster_bounds_check(size_t idx, size_t len) {
    if (idx >= len) aster_panic("Index out of bounds");
    return idx;
}
/* Per Master Plan §1.1 Issue 4: failable indexing helper.
 * Returns 1 (true) if idx < len, 0 (false) otherwise.
 * Used by the C codegen for the failable index pattern a[?i]
 * (Spec §7.8) to decide between Maybe.some and Maybe.none
 * without panicking.
 */
static inline int _aster_failable_bounds_check(size_t idx, size_t len) {
    return idx < len ? 1 : 0;
}`;

const PRELUDE_CLOSURE_TASK_VTABLES: string = `
/* ============================================================================
 * Common closure/task vtable typedefs (Master Plan §17.7, §17.13).
 *
 * The exact layout of a closure or task vtable is module-specific, but
 * the common shape (function pointer + environment) is shared. The
 * aster_task_vtable_t typedef is defined by aster_executor.h (which
 * is included before this header); we only emit the closure-vtable
 * helper macros here.
 * ========================================================================== */

/* The Task[T] fat-pointer struct. Per §17.13.6. The aster_task_t
 * typedef is also defined by aster_executor.h.
 */

/* ---------------------------------------------------------------------------
 * Async poll result codes (Master Plan §17.13).
 *
 * The poll function returns int32_t:
 *   0 = READY  (the task has completed; result is available)
 *   1 = PENDING (the task has yielded; call poll again later)
 * ------------------------------------------------------------------------- */
#define ASTER_POLL_READY   0
#define ASTER_POLL_PENDING 1

/* ---------------------------------------------------------------------------
 * Ready-task vtable — a generic vtable for a task that is already
 * completed. Used by the \`spawn\` intrinsic when the spawned expression
 * evaluates to a concrete value (T) rather than a state-machine
 * constructor call. The frame is a heap-allocated T; \`get_result\`
 * returns the frame pointer itself (the frame IS the result).
 *
 * The Aster-level \`TaskVTable[T]\` struct has the same field layout as
 * \`aster_task_vtable_t\` (poll, get_result, cancel, destroy — all
 * function pointers with compatible signatures), so a pointer to this
 * vtable can be cast to \`ptr TaskVTable[T]\` and stored in the
 * Aster-level \`Task[T]\` struct.
 * ------------------------------------------------------------------------- */
static int32_t _aster_ready_task_poll(void* _coro, aster_waker_t _waker) {
    (void)_coro; (void)_waker;
    return ASTER_POLL_READY;
}
static void* _aster_ready_task_get_result(void* _coro) {
    return _coro;
}
static void _aster_ready_task_cancel(void* _coro) {
    (void)_coro;
}
static void _aster_ready_task_destroy(void* _coro) {
    free(_coro);
}
static const aster_task_vtable_t _aster_ready_task_vtable = {
    _aster_ready_task_poll,
    _aster_ready_task_get_result,
    _aster_ready_task_cancel,
    _aster_ready_task_destroy,
};

static inline int32_t _aster_cancellation_poll(void* coro, aster_waker_t waker) {
    return aster_poll_spawned(coro, waker);
}
static inline void* _aster_cancellation_get_result(void* coro) {
    (void)coro;
    return NULL;
}
static inline void _aster_cancellation_cancel(void* coro) {
    (void)coro;
}
static inline void _aster_cancellation_destroy(void* coro) {
    (void)coro;
}
static const aster_task_vtable_t _aster_cancellation_vtable = {
    _aster_cancellation_poll,
    _aster_cancellation_get_result,
    _aster_cancellation_cancel,
    _aster_cancellation_destroy,
};

/* ---------------------------------------------------------------------------
 * _aster_spawn_value — allocates a ready-task frame holding a copy of the
 * given value, registers it with the executor via aster_spawn_task, and
 * returns the coro_ptr (the frame pointer). The caller is responsible for
 * constructing the Aster-level Task[T] struct that wraps this coro_ptr +
 * the ready-task vtable.
 *
 * @param value  Pointer to the value to copy into the frame.
 * @param size   Size of the value in bytes.
 * @returns      The coro_ptr (frame pointer) for the spawned task.
 * ------------------------------------------------------------------------- */
static inline void* _aster_spawn_value(const void* value, size_t size) {
    void* frame = malloc(size);
    memcpy(frame, value, size);
    aster_spawn_task(frame, (void*)&_aster_ready_task_vtable);
    return frame;
}

/* ---------------------------------------------------------------------------
 * _aster_await_task — blocking wait used only from synchronous C (sync
 * await, and implicit drive of an async fun constructor). Master Plan
 * §17.13: this is the only blocking-await site.
 *
 * Spawned tasks complete on a worker thread; this helper joins through
 * aster_poll_spawned and must not call vtable->poll (that would race
 * the worker). Constructor results are not in the join registry; this
 * helper polls vtable->poll on the calling thread until READY.
 *
 * @param coro_ptr    The task's coroutine pointer (from Task.coro_ptr).
 * @param vtable_ptr  The task's vtable pointer (from Task.vtable, cast to
 *                    void* — the vtable layout is compatible with
 *                    aster_task_vtable_t regardless of T).
 * @param is_spawned  Non-zero when Task.is_spawned is set (join registry).
 * @returns           A void* pointing to the result data. The caller casts
 *                    this to T* and dereferences to extract the typed result.
 * ------------------------------------------------------------------------- */
static inline void* _aster_await_task(void* coro_ptr, void* vtable_ptr, int is_spawned) {
    aster_task_vtable_t* vt = (aster_task_vtable_t*)vtable_ptr;
    aster_waker_t aw;
    memset(&aw, 0, sizeof(aw));
    if (is_spawned) {
        while (aster_poll_spawned(coro_ptr, aw) == ASTER_POLL_PENDING) {
            aster_thread_yield();
        }
    } else {
        while (vt->poll(coro_ptr, aw) == ASTER_POLL_PENDING) {
            aster_thread_yield();
        }
    }
    return vt ? vt->get_result(coro_ptr) : NULL;
}`;

const PRELUDE_FOOTER: string = `
#ifdef __cplusplus
} /* extern "C" */
#endif
#endif /* ASTER_PRELUDE_H */
`;

/**
 * The complete text of the `aster_main_wrapper.c` template for executable
 * packages (Master Plan §17.21).
 *
 * The template references the user's mangled `main` function via the
 * mangled-name argument. The wrapper:
 *
 *  1. Initialises the async executor via `aster_executor_init(0)`.
 *  2. Invokes the user's mangled `main` function.
 *  3. Calls `aster_executor_shutdown()` to tear down worker threads.
 *  4. Returns 0 to the OS.
 *
 * @param userMainMangledName - The mangled C symbol name of the user's
 *                              `main` function.
 * @returns The complete text of `aster_main_wrapper.c`.
 */
export function generateMainWrapper(userMainMangledName: string): string {
  return `/*
 * aster_main_wrapper.c — OS entry point wrapper for executable packages.
 *
 * This file is generated by the asterc compiler. Do not edit by hand.
 *
 * Per Master Plan §17.21, the C compiler produces this wrapper as the
 * actual OS entry point. It bootstraps the async executor runtime,
 * invokes the user's mangled main function (which per
 * the Aster language specification takes no parameters and returns
 * Void), then shuts the executor down. The OS argv values are
 * not forwarded because Aster's \`main\` has no
 * parameter list — programs that need argv should declare a separate
 * entry point and read it via the \`std.args\` accessor.
 */
#define ASTER_EXECUTOR_IMPL
#include "aster_executor.h"
#include "aster_prelude.h"

/* Forward declare the mangled user's main function. Per the Aster
 * language specification, \`main\` takes no parameters and returns
 * Void. The wrapper invokes it with no arguments. */
extern void ${userMainMangledName}(void);

int main(int argc, char** argv) {
    /* argv/argc are unused — Aster's main takes no parameters. Mark
     * them with (void) casts to silence -Wunused-parameter warnings. */
    (void)argc;
    (void)argv;

    /* Bootstrap the async executor before any user code runs.
     * thread_count == 0 → auto-scale to the host CPU core count. */
    aster_executor_init(0);

    /* Invoke user's code. */
    ${userMainMangledName}();

    /* Tear down worker threads and pending tasks. */
    aster_executor_shutdown();

    return 0;
}
`;
}
