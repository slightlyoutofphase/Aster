/**
 * @file CEmitter.ts
 * @module asterc.phase10_codegen_c.cemitter
 *
 * The C text-emission buffer and translation-unit writer.
 *
 * The C codegen produces three classes of artifacts:
 *
 *  1. **`aster_prelude.h`** — the master header containing forward
 *     declarations, runtime header includes, ZST macros, primitive type
 *     typedefs, span/text/bytes typedefs, and the panic/unwind runtime.
 *  2. **`<package>_<module>.c`** — one translation unit per module,
 *     containing function implementations, struct/enum/union typedefs,
 *     vtables, and string-literal pools.
 *  3. **`aster_main_wrapper.c`** — the OS `main()` entry point for
 *     executable packages (Master Plan §17.21).
 *
 * The {@link CEmitter} is a structured `string[]` accumulator with
 * indentation tracking. It does NOT perform any codegen logic itself —
 * it is purely a sink. The lowering passes (CStmtLowering,
 * CExprLowering, etc.) write to it via `append`/`appendLine`/`pushIndent`/
 * `popIndent`.
 *
 * Per §16.1, every generated `.c` file begins with a strict sequence of
 * `#include` directives and the `-fno-strict-aliasing` rationale comment.
 */

import { writeFileSync, mkdirSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { ok, err, type Result } from "../common/Result";
import { POSIX_FEATURE_TEST_MACROS } from "./RuntimeHeaders";

/**
 * The standard C system includes that every Aster-generated translation
 * unit MUST start with (Master Plan §16.1).
 */
export const STANDARD_C_INCLUDES: readonly string[] = [
  "<stdint.h>",
  "<stddef.h>",
  "<stdbool.h>",
  "<setjmp.h>",
  "<stdlib.h>",
  "<stdio.h>",
  "<string.h>",
];

/**
 * The Aster runtime headers that every generated `.c` file MUST include
 * after the standard C includes (Master Plan §16.1).
 *
 * Only `aster_executor.h` belongs in this preamble set. It must precede
 * `aster_workspace.h` because `aster_prelude.h` (reached through the
 * workspace header) references the executor's task/waker types while
 * deliberately not including the executor itself (the executor's
 * implementation section lives outside its include guard and is selected
 * by `ASTER_EXECUTOR_IMPL` in `aster_main_wrapper.c`).
 *
 * `aster_atomics.h` is intentionally NOT part of this list: its C11
 * helpers are typed against `aster_Bool_t`, which is typedef'd in
 * `aster_prelude.h`. It is therefore emitted immediately after the
 * `aster_workspace.h` include (see `CCodegen.emitModuleTranslationUnit`)
 * so the prelude typedefs are already visible.
 *
 * The codegen physically copies these runtime headers into the output
 * directory at the start of every build so the C compiler can find them
 * via the local `#include "..."` path.
 */
export const ASTER_RUNTIME_INCLUDES: readonly string[] = ['"aster_executor.h"'];

/**
 * The text-emission buffer for a single C translation unit.
 *
 * The emitter is intentionally minimal: a `string[]` accumulator with
 * an indent stack. It is the single sink that all lowering passes write
 * to. The accumulated lines are joined with `\n` on serialization.
 *
 * The emitter does NOT validate C syntax — that is the responsibility of
 * the C compiler invoked by the driver. The emitter merely ensures
 * consistent indentation and provides structured helpers for common
 * patterns (function declarations, struct bodies, etc.).
 */
export class CEmitter {
  /** The accumulated text lines (without trailing newlines). */
  private readonly lines: string[] = [];
  /** The current indentation level (each level = 4 spaces). */
  private indentLevel: number = 0;
  /** Whether the emitter has been finalized (no more writes allowed). */
  private sealed: boolean = false;

  /**
   * Construct a fresh emitter with empty line buffer and zero indentation.
   *
   * All fields are zero-initialized via their default initializers above.
   * The constructor exists to enforce the `CEmitter` is always instantiated
   * via `new CEmitter()` rather than via object-literal casts.
   */
  public constructor() {
    this.lines.length = 0;
    this.indentLevel = 0;
    this.sealed = false;
  }

  /**
   * Push one level of indentation.
   */
  public pushIndent(): void {
    this.indentLevel += 1;
  }

  /**
   * Pop one level of indentation.
   */
  public popIndent(): void {
    if (this.indentLevel > 0) {
      this.indentLevel -= 1;
    }
  }

  /**
   * The current indentation prefix string.
   */
  private get indentPrefix(): string {
    return "    ".repeat(this.indentLevel);
  }

  /**
   * Append a single line at the current indentation level.
   *
   * @param text - The line text (without trailing newline).
   */
  /**
   * Wrap the lines emitted since a captured {@link lineCount} mark in a C conditional header/brace
   * pair: the header goes at the mark position, the closing brace after
   * the last captured line. Used by the drop lowering so a guarded
   * finalizer call (`if (!_moved) { finalize(...); }`) can only be
   * emitted when the guarded body actually produced code.
   *
   * @param mark   - The line count captured before the body was emitted.
   * @param header - The full `if (...) {` line.
   */
  public spliceWrappedBlock(mark: number, header: string): void {
    if (this.lines.length <= mark) {
      return; // nothing captured — nothing to wrap
    }
    this.lines.splice(mark, 0, `${this.indentPrefix}${header}`);
    this.appendLine("}");
  }

  public appendLine(text: string = ""): void {
    if (this.sealed) {
      return;
    }
    if (text.length === 0) {
      this.lines.push("");
    } else {
      this.lines.push(`${this.indentPrefix}${text}`);
    }
  }

  /**
   * Append a blank line.
   */
  public appendBlank(): void {
    this.appendLine("");
  }

  /**
   * Append a comment line.
   *
   * @param text - The comment text (without the `//` prefix).
   */
  public appendComment(text: string): void {
    this.appendLine(`// ${text}`);
  }

  /**
   * Append a block comment.
   *
   * @param text - The block comment text. Multi-line text is split on
   *               `\n` and each line is prefixed with `// ` for
   *               consistency with single-line comments.
   */
  public appendBlockComment(text: string): void {
    const parts: string[] = text.split("\n");
    this.appendLine("/*");
    for (const line of parts) {
      this.appendLine(` * ${line}`);
    }
    this.appendLine(" */");
  }

  /**
   * Append a preprocessor directive (e.g. `#include`, `#define`).
   *
   * Preprocessor directives are NOT indented (per C convention).
   *
   * @param text - The directive text (without the leading `#`).
   */
  public appendDirective(text: string): void {
    if (this.sealed) {
      return;
    }
    this.lines.push(`#${text}`);
  }

  /**
   * Append a raw line without indentation. Used for preprocessor directives
   * and brace-only lines that should appear at column 0.
   *
   * @param text - The raw line text.
   */
  public appendRaw(text: string): void {
    if (this.sealed) {
      return;
    }
    this.lines.push(text);
  }

  /**
   * Begin a braced block: append `header {` and push indentation.
   *
   * @param header - The text preceding the opening brace (e.g. a function
   *                 signature or struct typedef header).
   */
  public beginBlock(header: string): void {
    this.appendLine(`${header} {`);
    this.pushIndent();
  }

  /**
   * End a braced block: pop indentation and append `}`.
   */
  public endBlock(): void {
    this.popIndent();
    this.appendLine("}");
  }

  /**
   * End a braced block with a trailing qualifier (e.g. `} var_name;` for
   * struct typedefs).
   *
   * @param trailing - The trailing qualifier after the closing brace.
   */
  public endBlockWith(trailing: string): void {
    this.popIndent();
    this.appendLine(`}${trailing}`);
  }

  /**
   * Seal the emitter: no further writes are allowed. Used by the file
   * writer to prevent accidental mutation after serialization.
   */
  public seal(): void {
    this.sealed = true;
  }

  /**
   * Serialize the accumulated lines to a single string with `\n` line
   * terminators and a trailing newline.
   *
   * @returns The full C source text.
   */
  public serialize(): string {
    return `${this.lines.join("\n")}\n`;
  }

  /**
   * The number of accumulated lines.
   */
  public get lineCount(): number {
    return this.lines.length;
  }

  /**
   * Remove the last accumulated line when its trimmed text equals
   * `expected` exactly.
   *
   * This is a targeted structural-edit helper for lowering modes that
   * re-emit a block's statements in a context where the block's own
   * terminator must not appear — currently the async `defer`
   * registration (Master Plan §17.14), which removes each `Call`
   * emission's trailing continuation `goto bb<next>;` after verifying
   * that it names the call's own `next` block. The comparison is on the
   * trimmed line, so the caller supplies the bare statement text and
   * the emitter's current indentation is irrelevant.
   *
   * @param expected - The exact trimmed statement text to remove.
   * @returns `true` when the last line matched and was removed.
   */
  public removeLastLineIfEqual(expected: string): boolean {
    const lastIndex: number = this.lines.length - 1;
    if (lastIndex < 0) {
      return false;
    }
    const lastLine: string = this.lines[lastIndex]!;
    if (lastLine.trim() !== expected) {
      return false;
    }
    this.lines.pop();
    return true;
  }
}

/**
 * The standard preamble emitted at the top of every Aster-generated `.c`
 * file (Master Plan §16.1).
 *
 * The preamble consists of:
 *
 *  1. A header comment identifying the file as compiler-generated.
 *  2. The POSIX feature-test macros (before every system include, so
 *     strict `-std=c11` translations still see the POSIX interfaces).
 *  3. The standard C system includes.
 *  4. The Aster runtime includes (`aster_executor.h` only — see
 *     {@link ASTER_RUNTIME_INCLUDES} for why `aster_atomics.h` is
 *     emitted after the workspace header instead of here).
 *  5. A rationale comment for the `-fno-strict-aliasing` flag.
 *
 * @param moduleName - The module name for the file header comment.
 * @returns The preamble string (including trailing newline).
 */
export function standardPreamble(moduleName: string): string {
  const emitter: CEmitter = new CEmitter();
  emitter.appendBlockComment(
    `Aster-generated C translation unit for module "${moduleName}".\n` +
      `This file is generated by the asterc compiler. Do not edit by hand.`,
  );
  emitter.appendBlank();
  emitter.appendRaw(POSIX_FEATURE_TEST_MACROS.trimEnd());
  emitter.appendBlank();
  for (const inc of STANDARD_C_INCLUDES) {
    emitter.appendDirective(`include ${inc}`);
  }
  emitter.appendBlank();
  for (const inc of ASTER_RUNTIME_INCLUDES) {
    emitter.appendDirective(`include ${inc}`);
  }
  emitter.appendBlank();
  emitter.appendComment("The driver injects -fno-strict-aliasing into gcc/clang by default");
  emitter.appendComment("to support MutBypass[T] (interior mutability, Master Plan §17.17).");
  emitter.appendBlank();
  return emitter.serialize();
}

/**
 * The failure payload of {@link writeCFile}: the target path and the OS
 * error message (errno included when Node provides one).
 */
export interface CFileWriteError {
  /** The absolute path that could not be written. */
  readonly path: string;
  /** The OS-level error message (`e.message`), errno included. */
  readonly osMessage: string;
}

/**
 * Write a single C source file to disk.
 *
 * Creates the parent directory if it does not exist. Overwrites any
 * existing file at the target path.
 *
 * Failure discipline (`CEmitter.writeCFile` half): a disk-write
 * failure is NEVER silent. A build whose emitted translation units were
 * not actually persisted would go on to gcc-invocation failures pointing
 * at a missing file (misleading), or worse, silently link a stale file
 * left by a previous build. Every failure therefore surfaces as the
 * `err` arm of the returned `Result` — per Master Plan §1.3 / §3.3 the
 * compiler never throws — carrying the path and the OS message; the
 * codegen orchestrator converts it into a fatal diagnostic. Only the
 * transient Windows file-unlock conditions (`EBUSY`/`EPERM`) are
 * retried, with a bounded spin.
 *
 * @param filePath - The absolute path to write to.
 * @param content - The C source text.
 * @returns `ok(null)` on success; `err` with the path + OS message on
 *   failure.
 */
export function writeCFile(filePath: string, content: string): Result<null, CFileWriteError> {
  const abs: string = resolve(filePath);
  const dir: string = dirname(abs);
  try {
    mkdirSync(dir, { recursive: true });
  } catch (e: unknown) {
    return err<CFileWriteError, null>({
      path: abs,
      osMessage: `cannot create output directory "${dir}": ${
        e instanceof Error ? e.message : String(e)
      }`,
    });
  }
  for (let attempt: number = 0; attempt < 5; attempt += 1) {
    try {
      writeFileSync(abs, content, { encoding: "utf8" });
      return ok<null, CFileWriteError>(null);
    } catch (e: unknown) {
      const osMessage: string = e instanceof Error ? e.message : String(e);
      const errCode: string | undefined = (e as { code?: string }).code;
      const retriable: boolean = errCode === "EBUSY" || errCode === "EPERM";
      if (!retriable || attempt === 4) {
        return err<CFileWriteError, null>({
          path: abs,
          osMessage: `${errCode !== undefined ? `[${errCode}] ` : ""}${osMessage}`,
        });
      }
      const start: number = Date.now();
      while (Date.now() - start < 15) {
        // brief retry delay for Windows file unlocking
      }
    }
  }
  return err<CFileWriteError, null>({
    path: abs,
    osMessage: "write failed after 5 attempts",
  });
}

/**
 * Write a single C source file using a pre-built {@link CEmitter}.
 *
 * Convenience wrapper around {@link writeCFile} that serializes the
 * emitter and writes the result.
 *
 * @param filePath - The absolute path to write to.
 * @param emitter - The emitter to serialize.
 * @returns `ok(null)` on success; `err` with the path + OS message on
 *   failure.
 */
export function writeEmitter(filePath: string, emitter: CEmitter): Result<null, CFileWriteError> {
  emitter.seal();
  return writeCFile(filePath, emitter.serialize());
}

/**
 * Per-package emission metadata recorded during translation-unit
 * emission (Master Plan §18.5 item 5).
 *
 * The driver persists this into the artifact manifest so a subsequent
 * build can prove a package's previously emitted `.c`/`.o` artifacts are
 * the exact output of compiling the same AMU with the same compiler, and
 * so a reuse build can route specializations whose definitions already
 * live inside a reused `.o` without duplicating them.
 */
export interface CodegenPackageArtifact {
  /** The workspace package name. */
  readonly packageName: string;
  /** The `.c` files emitted for this package's translation units. */
  readonly cFiles: readonly string[];
  /**
   * Mangled monomorphized-instance symbols DEFINED by this package's
   * translation units (§19 names).
   */
  readonly monoSymbols: readonly string[];
  /**
   * Mangled vtable-instance symbols DEFINED by this package's
   * translation units (§17.8).
   */
  readonly vtableSymbols: readonly string[];
}

/**
 * The output of a single C-codegen run: the set of files written to disk
 * plus summary statistics for the diagnostic message.
 */
export interface CCodegenOutput {
  /** The absolute paths of all `.c` files written. */
  readonly cFiles: readonly string[];
  /** The absolute paths of all `.h` files written. */
  readonly hFiles: readonly string[];
  /** The total number of typedefs emitted. */
  readonly typedefCount: number;
  /** The total number of function definitions emitted. */
  readonly functionCount: number;
  /** The total number of string literals in the pool. */
  readonly stringLiteralCount: number;
  /** The total number of vtables emitted. */
  readonly vtableCount: number;
  /** The total number of trampolines emitted. */
  readonly trampolineCount: number;
  /** Per-package emission metadata for the §18.5 item 5 artifact manifest. */
  readonly packageArtifacts: readonly CodegenPackageArtifact[];
}

/**
 * Build the output directory layout for a single compilation.
 *
 * The output directory contains:
 *
 * ```text
 * <output>/
 *   aster_prelude.h           ← master header
 *   aster_executor.h          ← runtime header (copied from src/libaster/c_runtime/)
 *   aster_atomics.h           ← runtime header (copied from src/libaster/c_runtime/)
 *   <package>_<module>.c      ← one per module
 *   aster_main_wrapper.c      ← for executable packages
 * ```
 *
 * @param outputDir - The base output directory.
 * @param fileName  - The file name (without extension).
 * @returns The absolute path to the file inside the output directory.
 */
export function outputFilePath(outputDir: string, fileName: string): string {
  return join(resolve(outputDir), fileName);
}
