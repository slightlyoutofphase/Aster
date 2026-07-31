/**
 * @file CStdlibNames.ts
 * @module asterc.phase10_codegen_c.cstdlib_names
 *
 * Catalog of C standard library and Aster runtime function names that
 * are already declared by the system headers (stdlib.h, string.h,
 * stdio.h, setjmp.h, stdint.h, stddef.h, stdbool.h) or by Aster's own
 * runtime headers (aster_prelude.h, aster_executor.h, aster_atomics.h).
 *
 * The codegen must NOT re-emit `extern` prototypes for any of these
 * names. Re-declaring them with our own prototype (e.g. `extern int
 * malloc();`) produces `conflicting types` errors at C compile time
 * because our prototype (with no parameters and `int` return type)
 * conflicts with the system header's correct prototype (e.g. `void*
 * malloc(size_t)`).
 *
 * Per Master Plan §17.19, an Aster `extern "C"` block imports a C
 * function from a foreign object file. When the imported name happens
 * to match a name already declared by a system header, the codegen
 * suppresses the redundant `extern` prototype emission; the system
 * header's declaration is sufficient.
 *
 * The list is intentionally conservative: only names that are
 * positively known to be declared by the C standard library or by
 * Aster's runtime headers are listed here. Any name not in this list
 * is emitted as a normal `extern` prototype.
 */

/**
 * The set of C standard library function names declared by the
 * headers we include in every translation unit (stdlib.h, string.h,
 * stdio.h, setjmp.h, stdint.h, stddef.h, stdbool.h).
 *
 * This list is derived from the C99/C11 standard library function
 * inventory. Names are stored in lowercase without leading
 * underscores.
 */
const C_STDLIB_FUNCTION_NAMES: ReadonlySet<string> = new Set<string>([
  // <stdlib.h>
  "malloc",
  "calloc",
  "realloc",
  "free",
  "aligned_alloc",
  "abort",
  "exit",
  "_Exit",
  "atexit",
  "at_quick_exit",
  "quick_exit",
  "getenv",
  "system",
  "getenv_s",
  "atoi",
  "atol",
  "atoll",
  "strtol",
  "strtoll",
  "strtoul",
  "strtoull",
  "strtof",
  "strtod",
  "strtold",
  "rand",
  "srand",
  "abs",
  "labs",
  "llabs",
  "div",
  "ldiv",
  "lldiv",
  "qsort",
  "bsearch",
  "mblen",
  "mbtowc",
  "wctomb",
  "mbstowcs",
  "wcstombs",
  // <string.h>
  "memcpy",
  "memmove",
  "memset",
  "memcmp",
  "memchr",
  "strcpy",
  "strncpy",
  "strcat",
  "strncat",
  "strcmp",
  "strncmp",
  "strcoll",
  "strxfrm",
  "strchr",
  "strrchr",
  "strcspn",
  "strspn",
  "strpbrk",
  "strstr",
  "strtok",
  "strerror",
  "strlen",
  // <stdio.h>
  "printf",
  "fprintf",
  "sprintf",
  "snprintf",
  "vprintf",
  "vfprintf",
  "vsprintf",
  "vsnprintf",
  "scanf",
  "fscanf",
  "sscanf",
  "vscanf",
  "vfscanf",
  "vsscanf",
  "fopen",
  "freopen",
  "fclose",
  "fflush",
  "fread",
  "fwrite",
  "fgetc",
  "getc",
  "getchar",
  "fgets",
  "gets",
  "fputc",
  "putc",
  "putchar",
  "fputs",
  "puts",
  "ungetc",
  "fseek",
  "ftell",
  "fgetpos",
  "fsetpos",
  "rewind",
  "feof",
  "ferror",
  "clearerr",
  "perror",
  "remove",
  "rename",
  "tmpfile",
  "tmpnam",
  "setbuf",
  "setvbuf",
  // <setjmp.h>
  "setjmp",
  "longjmp",
  "sigsetjmp",
  "siglongjmp",
  // <stdint.h> — typically only typedefs and macros, but some
  // implementations declare intN_t helper functions.
  "imaxabs",
  "imaxdiv",
  "strtoimax",
  "strtoumax",
  "wcstoimax",
  "wcstoumax",
  // <stddef.h> — only typedefs and macros; no functions.
  // <stdbool.h> — only macros; no functions.
]);

/**
 * Determine whether a name starts with one of the Aster runtime
 * prefixes that mark functions declared by `aster_prelude.h`,
 * `aster_executor.h`, or `aster_atomics.h`.
 *
 * Per Master Plan §17.9, §17.13, all Aster runtime support functions
 * use the `aster_` or `_aster_` prefix to avoid colliding with the
 * user's namespace.
 *
 * @param name - The C identifier to test.
 * @returns `true` iff the name starts with `aster_` or `_aster_`.
 */
function hasAsterRuntimePrefix(name: string): boolean {
  return name.startsWith("aster_") || name.startsWith("_aster_");
}

/**
 * Determine whether a name is already declared by the C standard
 * library headers or by Aster's own runtime headers.
 *
 * The codegen calls this function before emitting an `extern`
 * prototype for any `extern "C"` FFI declaration. If the name is
 * already declared, the prototype emission is suppressed (the system
 * or runtime header's declaration is sufficient).
 *
 * @param name - The C identifier to test.
 * @returns `true` iff the name is already declared externally.
 */
export function isExternallyDeclaredName(name: string): boolean {
  if (hasAsterRuntimePrefix(name)) {
    return true;
  }
  return C_STDLIB_FUNCTION_NAMES.has(name);
}
