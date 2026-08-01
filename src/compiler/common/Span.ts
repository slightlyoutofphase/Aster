/**
 * @file Span.ts
 * @module asterc.common.span
 *
 * Source location tracking structure (file index, line, column, length).
 *
 * Per §6.5 of the AsterToCTranspilerImplementationMasterPlan, the `Span` is the
 * foundational source-location record carried by every AST node, every MIR
 * instruction, and every {@link Diagnostic}. Diagnostics emit `file:line:col`
 * anchors derived directly from spans (§6.2).
 *
 * Design notes:
 *  - A `FileId` is an opaque index into the {@link Workspace}'s file table
 *    rather than a raw path string. This keeps spans compact and keeps the
 *    diagnostic formatter responsible for resolving `FileId -> path`.
 *  - Line and column are 1-based, matching the conventional `file:line:col`
 *    format used by every C compiler and LSP client.
 *  - `length` is the byte length of the covered region (may be `0` for
 *    synthesized zero-width spans used by intrinsics).
 *  - All fields are `readonly` to satisfy the §3.1 "plain discriminated-union
 *    object" / "no mutable state" architectural constraints.
 */

/**
 * Opaque index into the workspace's file table.
 *
 * Branded so that a raw `number` cannot be accidentally passed where a `FileId`
 * is expected.
 */
export type FileId = number & { readonly __brand: "FileId" };

/**
 * Construct a branded {@link FileId} from a raw numeric index.
 *
 * @param index - The raw file-table index.
 * @returns A branded `FileId`.
 */
export function makeFileId(index: number): FileId {
  return index as FileId;
}

/**
 * A compact source span: which file, where it starts, and how long it is.
 *
 * Lines and columns are 1-based. `length` is the number of source bytes the
 * span covers; a `length` of `0` denotes a synthetic zero-width position (used
 * by intrinsics and compiler-synthesized nodes).
 */
export interface SourceSpan {
  /** The file this span refers to, as an index into the workspace file table. */
  readonly file: FileId;
  /** 1-based line number. */
  readonly line: number;
  /** 1-based column number (byte offset from the start of the line). */
  readonly column: number;
  /** Number of source bytes the span covers; `0` for zero-width spans. */
  readonly length: number;
}

/**
 * A synthetic "no location" span.
 *
 * Used for compiler-intrinsic nodes that have no physical source location
 * (e.g. synthesized drop calls, witness-table thunks, and poison placeholders).
 * It uses `FileId` index `0` with line/column `0` and length `0` so it is
 * trivially distinguishable from any real span.
 */
export const SYNTHETIC_SPAN: SourceSpan = {
  file: makeFileId(0),
  line: 0,
  column: 0,
  length: 0,
};

/**
 * Construct a {@link SourceSpan}.
 *
 * @param file   - The file-table index.
 * @param line   - 1-based line number.
 * @param column - 1-based column number.
 * @param length - Byte length of the covered region.
 * @returns A new `SourceSpan`.
 */
export function span(file: FileId, line: number, column: number, length: number): SourceSpan {
  return { file, line, column, length };
}

/**
 * Check whether two spans refer to the exact same region.
 *
 * @param a - First span.
 * @param b - Second span.
 * @returns `true` iff every field is identical.
 */
export function spanEquals(a: SourceSpan, b: SourceSpan): boolean {
  return a.file === b.file && a.line === b.line && a.column === b.column && a.length === b.length;
}

/**
 * Whether a span carries no physical source location.
 *
 * Real source lines/columns are 1-based. Compiler-intrinsic and driver-level
 * diagnostics use {@link SYNTHETIC_SPAN} (line/column `0`) and must not be
 * printed with a `file:0:0:` (or `<unknown>:0:0:`) location prefix.
 *
 * @param s - The span to classify.
 * @returns `true` iff `s` is a no-location synthetic span.
 */
export function isSyntheticSpan(s: SourceSpan): boolean {
  return s.line === 0 && s.column === 0;
}

/**
 * Render a span as a `file:line:col` anchor string.
 *
 * The `fileName` parameter is the resolved path for the span's {@link FileId};
 * the caller is responsible for the `FileId -> path` lookup because the span
 * itself only stores the numeric index.
 *
 * @param s        - The span to render.
 * @param fileName - Resolved path/name of the span's file.
 * @returns A string of the form `"path:line:col"`.
 */
export function formatSpan(s: SourceSpan, fileName: string): string {
  return `${fileName}:${s.line}:${s.column}`;
}
