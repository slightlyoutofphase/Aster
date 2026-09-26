/**
 * @file Lexer.ts
 * @module asterc.phase2_lexer.lexer
 *
 * The Aster lexer (Master Plan §8). Converts raw UTF-8 source bytes into a
 * `Token[]` array.
 *
 * Pipeline:
 *  1. `lexFile()` validates UTF-8 (§8.2), then transcodes to a JS string.
 *  2. The core scanner walks the string code-point by code-point, emitting
 *     tokens with their source spans.
 *  3. Newline significance (§8.4) is enforced: a newline becomes a `Newline`
 *     token unless the previous token suppresses it (operator / `,` / `:` /
 *     `->` / `=>` / etc.) or the lexer is inside unclosed `(`, `[`, or `{`.
 *  4. Comments (§8.6) are `//` line comments and nested `slash-asterisk`
 *     block comments; both are discarded from the token stream.
 *  5. Literals (§8.5) — integers (decimal / hex / binary with optional
 *     `_suffix`), floats (with optional exponent and `_suffix`), strings
 *     (with `backslash` escapes for quote, n, r, t, 0, and `u-brace-hex`),
 *     byte strings (`b"..."`, same escapes), char literals (`'...'`), and
 *     `true` / `false` — are parsed and stored as `LiteralValue`s.
 *  6. Identifiers (§8.3) are validated against UAX #31 XID_Start / XID_Continue
 *     and normalized to NFC.
 *
 * All fallible operations return `Result<Token[], LexError>` (§3.3); the lexer
 * never throws.
 */

import { type FileId, span } from "../common/Span";
import { ok, err, type Result } from "../common/Result";
import { isXidStart, isXidContinue, normalizeNfc } from "./Unicode";
import {
  type Token,
  type TokenKind,
  type LiteralValue,
  type IntLitValue,
  type FloatLitValue,
  type StringLitValue,
  type ByteLitValue,
  type CharLitValue,
  keywordKindFromText,
  NEWLINE_SUPPRESSING_KINDS,
} from "./Token";

/**
 * A lex-stage error (Master Plan §6.3 diagnostic codes E0001, E0002).
 *
 * `LexError` is the input to a `Diagnostic` produced by the diagnostic engine;
 * the lexer returns a `Result<Token[], readonly LexError[]>` so callers can
 * decide how to surface the errors (typically: emit a `Diagnostic` per
 * `LexError` to support multi-error reporting per §8.3).
 */
export interface LexError {
  /** Diagnostic code (e.g. `E0001`, `E0002`). */
  readonly code: string;
  /** Human-readable message. */
  readonly message: string;
  /** 1-based line where the error begins. */
  readonly line: number;
  /** 1-based column where the error begins. */
  readonly column: number;
}

/**
 * Convert a 0-based byte offset to a 1-based `(line, column)` pair given a
 * precomputed table of line-start offsets.
 *
 * @param lineStarts - Byte offsets of each line's first character (line 1
 *                     starts at offset 0).
 * @param offset     - The 0-based byte offset to convert.
 * @returns The 1-based `(line, column)` pair.
 */
function offsetToLineCol(
  lineStarts: readonly number[],
  offset: number,
): { readonly line: number; readonly column: number } {
  // Binary search for the largest line-start offset <= offset.
  let lo: number = 0;
  let hi: number = lineStarts.length - 1;
  while (lo < hi) {
    const mid: number = (lo + hi + 1) >>> 1;
    if (lineStarts[mid]! <= offset) {
      lo = mid;
    } else {
      hi = mid - 1;
    }
  }
  return { line: lo + 1, column: offset - lineStarts[lo]! + 1 };
}

/**
 * The state carried through a single `lexFile` invocation.
 *
 * Encapsulating the state in one object keeps the scanner methods small and
 * avoids threading a dozen parameters through every call.
 */
interface LexState {
  /** The transcoded source as a JS string. */
  readonly src: string;
  /** Byte offsets of each line's first character (line 1 starts at 0). */
  readonly lineStarts: readonly number[];
  /** The file-table index for span construction. */
  readonly fileId: FileId;
  /** The current code-point cursor (0-based into `src`). */
  pos: number;
  /** Output token buffer. */
  readonly tokens: Token[];
  /** Bracket nesting depth: `(` `[` `{` push, matching closers pop. */
  bracketDepth: number;
  /** Whether the previous emitted token was a `Newline` / `Semicolon`. */
  lastKind: TokenKind | null;
  /** The kind of the last non-trivia token (for newline suppression). */
  lastSignificantKind: TokenKind | null;
  /** Accumulated lex errors (the lexer continues after errors to collect more). */
  readonly errors: LexError[];
}

/**
 * Lex a UTF-8 source file into a `Token[]`.
 *
 * Validates UTF-8 (§8.2), then scans tokens with newline / comment / literal
 * handling per §8.3–§8.6. Returns `Result<Token[], LexError>`: on success the
 * `Token[]` includes a trailing `EOF` token; on failure the `LexError`
 * describes the first fatal error encountered.
 *
 * @param fileId   - The file-table index for span construction.
 * @param source   - The raw UTF-8 source bytes.
 * @returns `ok(tokens)` on success, `err(lexErrors)` on failure (with
 *          all collected errors, not just the first, per §8.3).
 */
export function lexFile(fileId: FileId, source: Uint8Array): Result<Token[], readonly LexError[]> {
  // Step 1: UTF-8 validation. The TextDecoder with `fatal: true` rejects
  // invalid byte sequences by throwing; we trap that and convert to a
  // LexError (E0001) per §8.2.
  let src: string;
  try {
    const decoder: TextDecoder = new TextDecoder("utf-8", { fatal: true });
    src = decoder.decode(source);
  } catch {
    return err<readonly LexError[], Token[]>([
      {
        code: "E0001",
        message: "Source file contains invalid UTF-8",
        line: 1,
        column: 1,
      },
    ]);
  }

  // Step 2: Precompute line-start offsets for span computation. We walk the
  // transcoded string and record the offset of each line's first character.
  const lineStarts: number[] = [0];
  for (let i: number = 0; i < src.length; i++) {
    const ch: string = src.charAt(i);
    if (ch === "\n") {
      lineStarts.push(i + 1);
    } else if (ch === "\r") {
      // `\r\n` counts as one terminator; the `\n` will be consumed below.
      if (src.charAt(i + 1) === "\n") {
        i += 1;
      }
      lineStarts.push(i + 1);
    }
  }

  // Step 3: scan tokens.
  const state: LexState = {
    src,
    lineStarts,
    fileId,
    pos: 0,
    tokens: [],
    bracketDepth: 0,
    lastKind: null,
    lastSignificantKind: null,
    errors: [],
  };

  scanTokens(state);

  if (state.errors.length > 0) {
    return err<readonly LexError[], Token[]>(state.errors);
  }
  return ok(state.tokens);
}

/**
 * The main scan loop. Emits tokens until end-of-input, then emits `EOF`.
 *
 * @param s - The lexer state.
 */
function scanTokens(s: LexState): void {
  while (s.pos < s.src.length) {
    const ch: string = s.src.charAt(s.pos);
    const cp: number = ch.codePointAt(0) ?? 0;

    // --- Whitespace (excluding newlines) ---
    if (isHorizontalWhitespace(cp)) {
      // Advance past the code point. `String.charAt` returns a UTF-16 code
      // unit; for code points in the supplementary plane (cp > 0xFFFF) the
      // code point occupies two UTF-16 code units, so we advance twice.
      s.pos += cp > 0xffff ? 2 : 1;
      continue;
    }

    // --- Newline ---
    if (ch === "\n" || ch === "\r") {
      // Consume CRLF / CR / LF.
      if (ch === "\r" && s.src.charAt(s.pos + 1) === "\n") {
        s.pos += 2;
      } else {
        s.pos += 1;
      }
      // Emit a Newline token unless suppressed (§8.4).
      if (s.bracketDepth === 0 && !isNewlineSuppressed(s)) {
        emit(s, "Newline", "\n", s.pos);
      }
      continue;
    }

    // --- Comments (§8.6) ---
    if (ch === "/" && s.src.charAt(s.pos + 1) === "/") {
      scanLineComment(s);
      continue;
    }
    if (ch === "/" && s.src.charAt(s.pos + 1) === "*") {
      scanBlockComment(s);
      continue;
    }

    // --- Byte-string literals (§8.5, Spec §18 `ByteLiteral`) ---
    // `b"` is a distinct token start. It MUST be tested before the identifier
    // branch: `b` is a valid XID_Start character, so deferring to
    // `scanIdentifier` would consume the `b` and leave a bare string literal,
    // making every byte-string literal unreachable (Plan §8.5 mandates
    // `b"..."` as a literal form).
    if (ch === "b" && s.src.charAt(s.pos + 1) === '"') {
      scanByteString(s);
      continue;
    }

    // --- Identifiers / keywords ---
    if (isXidStart(cp)) {
      scanIdentifier(s);
      continue;
    }

    // --- Numeric literals ---
    if (isDigit(cp)) {
      scanNumber(s);
      continue;
    }

    // --- String / char literals ---
    if (ch === '"') {
      scanString(s);
      continue;
    }
    if (ch === "'") {
      scanCharOrLabel(s);
      continue;
    }

    // --- Punctuation / operators ---
    scanPunctuation(s);
  }
  // Emit final EOF at the cursor position.
  emit(s, "EOF", "", s.pos);
}

/**
 * Check whether a code point is horizontal whitespace (space, tab, or any
 * Unicode whitespace except newline characters).
 *
 * @param cp - The code point.
 * @returns `true` if the code point is horizontal whitespace.
 */
function isHorizontalWhitespace(cp: number): boolean {
  return cp === 0x20 || cp === 0x09 || cp === 0xa0 || isUnicodeHorizontalSpace(cp);
}

/**
 * Check whether a code point is a Unicode whitespace character other than the
 * ASCII space / tab (already handled) and other than line terminators
 * (LF / CR / FF / VT / NEL / LS / PS).
 *
 * @param cp - The code point.
 * @returns `true` if the code point is non-ASCII horizontal whitespace.
 */
function isUnicodeHorizontalSpace(cp: number): boolean {
  // The White_Space property includes vertical tabs etc., but we want only
  // the horizontal ones here. Match against the small set that appears in
  // real source files: U+00A0 NO-BREAK SPACE, U+2000–U+200A (en quad through
  // hair space), U+202F narrow no-break space, U+205F medium mathematical
  // space, U+3000 ideographic space.
  return (
    cp === 0xa0 || (cp >= 0x2000 && cp <= 0x200a) || cp === 0x202f || cp === 0x205f || cp === 0x3000
  );
}

/**
 * Check whether a code point is an ASCII digit (0-9).
 *
 * @param cp - The code point.
 * @returns `true` if the code point is `0` through `9`.
 */
function isDigit(cp: number): boolean {
  return cp >= 0x30 && cp <= 0x39;
}

/**
 * Check whether a newline at the current cursor should be suppressed per §8.4.
 *
 * Returns `true` if the previous significant token's kind is in
 * `NEWLINE_SUPPRESSING_KINDS`, OR if the very last token emitted was a
 * `Newline` (so consecutive newlines collapse to one).
 *
 * @param s - The lexer state.
 * @returns `true` if the newline should be suppressed.
 */
function isNewlineSuppressed(s: LexState): boolean {
  if (s.lastSignificantKind === null) {
    // Beginning of file: no preceding token, so suppress the leading newline
    // (a file should not begin with a `Newline` token).
    return true;
  }
  if (s.lastKind === "Newline") {
    // Collapse consecutive newlines into a single `Newline` token.
    return true;
  }
  return NEWLINE_SUPPRESSING_KINDS.has(s.lastSignificantKind);
}

/**
 * Emit a token of the given kind, text, and end-position.
 *
 * Computes the span (line / column / length) from the start position stored
 * on the state and the supplied end position, then pushes the token and
 * updates `lastKind` / `lastSignificantKind`.
 *
 * @param s     - The lexer state.
 * @param kind  - The token kind.
 * @param text  - The exact lexeme.
 * @param endPos - The cursor position after the token.
 */
function emit(s: LexState, kind: TokenKind, text: string, endPos: number): void {
  const start: number = endPos - text.length;
  const startLc: { readonly line: number; readonly column: number } = offsetToLineCol(
    s.lineStarts,
    start,
  );
  const tk: Token = {
    kind,
    text,
    span: span(s.fileId, startLc.line, startLc.column, text.length),
  };
  s.tokens.push(tk);
  s.lastKind = kind;
  if (kind !== "Newline" && kind !== ";") {
    s.lastSignificantKind = kind;
  }
}

/**
 * Emit a literal token with its parsed `LiteralValue`.
 *
 * @param s     - The lexer state.
 * @param kind  - The literal kind (`IntLit` / `FloatLit` / etc.).
 * @param text  - The exact lexeme.
 * @param value - The parsed literal value.
 * @param endPos - The cursor position after the token.
 */
function emitLiteral(
  s: LexState,
  kind: TokenKind,
  text: string,
  value: LiteralValue,
  endPos: number,
): void {
  const start: number = endPos - text.length;
  const startLc: { readonly line: number; readonly column: number } = offsetToLineCol(
    s.lineStarts,
    start,
  );
  const tk: Token = {
    kind,
    text,
    span: span(s.fileId, startLc.line, startLc.column, text.length),
    value,
  };
  s.tokens.push(tk);
  s.lastKind = kind;
  s.lastSignificantKind = kind;
}

/**
 * Record a lex error and continue scanning (so we can collect multiple errors
 * per file).
 *
 * @param s       - The lexer state.
 * @param code    - Diagnostic code (e.g. `E0002`).
 * @param message - Human-readable message.
 * @param pos     - The 0-based offset where the error begins.
 */
function recordError(s: LexState, code: string, message: string, pos: number): void {
  const lc: { readonly line: number; readonly column: number } = offsetToLineCol(s.lineStarts, pos);
  s.errors.push({ code, message, line: lc.line, column: lc.column });
}

/**
 * Skip a `//` line comment.
 *
 * Per §8.6, the comment extends to (but does not consume) the newline.
 *
 * @param s - The lexer state.
 */
function scanLineComment(s: LexState): void {
  // Caller confirmed `s.src.charAt(s.pos) === '/' && s.src.charAt(s.pos + 1) === '/'`.
  s.pos += 2;
  while (s.pos < s.src.length) {
    const ch: string = s.src.charAt(s.pos);
    if (ch === "\n" || ch === "\r") {
      break;
    }
    s.pos += 1;
  }
  // The newline (if any) will be handled by the main loop's next iteration.
}

/**
 * Skip a slash-asterisk block comment with nested-block support (§3.4 / §8.6).
 *
 * Tracks nesting depth: each opening `slash-asterisk` increments, each
 * closing `asterisk-slash` decrements. The comment ends when depth reaches
 * zero. Unterminated comments are an `E0003` lex error.
 *
 * @param s - The lexer state.
 */
function scanBlockComment(s: LexState): void {
  const startPos: number = s.pos;
  // Caller confirmed `/*` prefix.
  s.pos += 2;
  let depth: number = 1;
  while (s.pos < s.src.length && depth > 0) {
    const ch: string = s.src.charAt(s.pos);
    if (ch === "/" && s.src.charAt(s.pos + 1) === "*") {
      depth += 1;
      s.pos += 2;
    } else if (ch === "*" && s.src.charAt(s.pos + 1) === "/") {
      depth -= 1;
      s.pos += 2;
    } else {
      s.pos += 1;
    }
  }
  if (depth > 0) {
    recordError(s, "E0003", "Unterminated block comment", startPos);
  }
}

/**
 * Scan an identifier (or keyword) starting at the cursor.
 *
 * Consumes XID_Start followed by XID_Continue*, normalizes to NFC, and emits
 * an `Ident` token or a keyword token based on whether the normalized text
 * matches a §3.2 reserved word.
 *
 * @param s - The lexer state.
 */
function scanIdentifier(s: LexState): void {
  // The first code point was already confirmed XID_Start.
  let ch: string = s.src.charAt(s.pos);
  let cp: number = ch.codePointAt(0) ?? 0;
  let raw: string = ch;
  s.pos += ch.length;
  if (cp > 0xffff) {
    // The first code point is in a supplementary plane; consume the trailing
    // surrogate of the surrogate pair.
    s.pos += 1;
  }
  while (s.pos < s.src.length) {
    ch = s.src.charAt(s.pos);
    cp = ch.codePointAt(0) ?? 0;
    if (!isXidContinue(cp)) {
      break;
    }
    raw += ch;
    s.pos += ch.length;
    if (cp > 0xffff) {
      s.pos += 1;
    }
  }
  const normalized: string = normalizeNfc(raw);
  // The bare underscore `_` is a syntactic wildcard / inference token (§18
  // EBNF uses it in `Pattern` and `PrimaryType` productions). Emit it as its
  // own kind so the parser can disambiguate without re-checking the lexeme.
  if (normalized === "_") {
    emit(s, "_", normalized, s.pos);
    return;
  }
  const kw: TokenKind | null = keywordKindFromText(normalized);
  if (kw !== null) {
    emit(s, kw, normalized, s.pos);
    return;
  }
  // Identifier token: store the normalized text as the lexeme.
  emit(s, "Ident", normalized, s.pos);
}

/**
 * Scan a numeric literal (integer or float) starting at the cursor.
 *
 * Per §8.5:
 *  - Decimal: `[0-9][0-9_]*` with optional `_suffix`
 *  - Hex: `0x[0-9a-fA-F_]+` with optional `_suffix`
 *  - Binary: `0b[01_]+` with optional `_suffix`
 *  - Float: `[0-9][0-9_]*.[0-9][0-9_]*((e|E)(+|-)?[0-9_]+)?` with optional
 *           `_suffix`, OR `[0-9][0-9_]*(e|E)(+|-)?[0-9_]+` with optional
 *           `_suffix`.
 *
 * Underscores are stripped before parsing.
 *
 * @param s - The lexer state.
 */
function scanNumber(s: LexState): void {
  const startPos: number = s.pos;
  // Detect hex / binary prefix. Per Spec §18 the base prefixes are the
  // lowercase `0x` / `0b` only; `0X` / `0B` is not a literal form and lexes
  // as the integer `0` followed by an identifier (loud parse error).
  if (s.src.charAt(s.pos) === "0") {
    const next: string = s.src.charAt(s.pos + 1);
    if (next === "x") {
      scanHexInt(s, startPos);
      return;
    }
    if (next === "b") {
      scanBinaryInt(s, startPos);
      return;
    }
  }
  // Decimal integer or float.
  scanDecimalOrFloat(s, startPos);
}

/**
 * Scan a hex integer literal `0x[0-9a-fA-F_]+(_suffix)?`.
 *
 * @param s        - The lexer state.
 * @param startPos - The position of the leading `0`.
 */
function scanHexInt(s: LexState, startPos: number): void {
  // Caller confirmed the lowercase `0x` prefix.
  s.pos += 2;
  let digits: string = "";
  while (s.pos < s.src.length) {
    const ch: string = s.src.charAt(s.pos);
    const cp: number = ch.codePointAt(0) ?? 0;
    if (isHexDigit(cp)) {
      digits += ch;
      s.pos += 1;
    } else if (ch === "_") {
      const nextCp: number = s.src.charAt(s.pos + 1).codePointAt(0) ?? 0;
      if (isXidStart(nextCp) && !isDigit(nextCp)) {
        break;
      }
      s.pos += 1;
    } else {
      break;
    }
  }
  if (digits.length === 0) {
    recordError(s, "E0004", "Hex literal has no digits after `0x`", startPos);
  }
  const suffixRaw: string = scanNumericSuffix(s);
  const suffix: string | null = suffixRaw.length === 0 ? null : suffixRaw;
  const text: string = s.src.slice(startPos, s.pos);
  const value: bigint = digits.length === 0 ? 0n : BigInt("0x" + digits);
  const lit: IntLitValue = { kind: "int", value, suffix, base: 16 };
  emitLiteral(s, "IntLit", text, lit, s.pos);
}

/**
 * Scan a binary integer literal `0b[01_]+(_suffix)?`.
 *
 * @param s        - The lexer state.
 * @param startPos - The position of the leading `0`.
 */
function scanBinaryInt(s: LexState, startPos: number): void {
  s.pos += 2;
  let digits: string = "";
  while (s.pos < s.src.length) {
    const ch: string = s.src.charAt(s.pos);
    if (ch === "0" || ch === "1") {
      digits += ch;
      s.pos += 1;
    } else if (ch === "_") {
      const nextCp: number = s.src.charAt(s.pos + 1).codePointAt(0) ?? 0;
      if (isXidStart(nextCp) && !isDigit(nextCp)) {
        break;
      }
      s.pos += 1;
    } else {
      break;
    }
  }
  if (digits.length === 0) {
    recordError(s, "E0004", "Binary literal has no digits after `0b`", startPos);
  }
  const suffixRaw: string = scanNumericSuffix(s);
  const suffix: string | null = suffixRaw.length === 0 ? null : suffixRaw;
  const text: string = s.src.slice(startPos, s.pos);
  const value: bigint = digits.length === 0 ? 0n : BigInt("0b" + digits);
  const lit: IntLitValue = { kind: "int", value, suffix, base: 2 };
  emitLiteral(s, "IntLit", text, lit, s.pos);
}

/**
 * Scan a decimal integer or floating-point literal.
 *
 * @param s        - The lexer state.
 * @param startPos - The position of the first digit.
 */
function scanDecimalOrFloat(s: LexState, startPos: number): void {
  let intPart: string = "";
  while (s.pos < s.src.length) {
    const ch: string = s.src.charAt(s.pos);
    const cp: number = ch.codePointAt(0) ?? 0;
    if (isDigit(cp)) {
      intPart += ch;
      s.pos += 1;
    } else if (ch === "_") {
      // A `_` is a digit separator UNLESS it is followed by a non-digit
      // XID_Start character, in which case it is the suffix prefix (e.g.
      // `1_u32` — the `_` belongs to the `u32` suffix, not the digits).
      const nextCp: number = s.src.charAt(s.pos + 1).codePointAt(0) ?? 0;
      if (isXidStart(nextCp) && !isDigit(nextCp)) {
        break;
      }
      s.pos += 1;
    } else {
      break;
    }
  }
  // Float detection: `.` followed by a digit, OR `e` / `E` exponent.
  const ch: string = s.src.charAt(s.pos);
  const next: string = s.src.charAt(s.pos + 1);
  if (ch === "." && isDigit(next.codePointAt(0) ?? 0)) {
    scanFloat(s, startPos, intPart);
    return;
  }
  if (ch === "e" || ch === "E") {
    scanFloatExponentOnly(s, startPos, intPart);
    return;
  }
  // Plain decimal integer.
  const suffixRaw: string = scanNumericSuffix(s);
  const suffix: string | null = suffixRaw.length === 0 ? null : suffixRaw;
  const text: string = s.src.slice(startPos, s.pos);
  const value: bigint = intPart.length === 0 ? 0n : BigInt(intPart);
  const lit: IntLitValue = { kind: "int", value, suffix, base: 10 };
  emitLiteral(s, "IntLit", text, lit, s.pos);
}

/**
 * Scan a float literal of the form `<int>.<frac>((e|E)(+|-)?<digits>)?`.
 *
 * @param s        - The lexer state.
 * @param startPos - The position of the first digit.
 * @param intPart  - The already-consumed integer-part digits (underscores stripped).
 */
function scanFloat(s: LexState, startPos: number, intPart: string): void {
  // Consume `.` and fractional digits.
  s.pos += 1; // the `.`
  let fracPart: string = "";
  while (s.pos < s.src.length) {
    const ch: string = s.src.charAt(s.pos);
    const cp: number = ch.codePointAt(0) ?? 0;
    if (isDigit(cp)) {
      fracPart += ch;
      s.pos += 1;
    } else if (ch === "_") {
      // A `_` is a digit separator UNLESS it is followed by a non-digit
      // XID_Start character, in which case it is the suffix prefix (e.g.
      // `1_u32` — the `_` belongs to the `u32` suffix, not the digits).
      const nextCp: number = s.src.charAt(s.pos + 1).codePointAt(0) ?? 0;
      if (isXidStart(nextCp) && !isDigit(nextCp)) {
        break;
      }
      s.pos += 1;
    } else {
      break;
    }
  }
  // Optional exponent.
  let expPart: string = "";
  if (s.src.charAt(s.pos) === "e" || s.src.charAt(s.pos) === "E") {
    const expStart: number = s.pos;
    s.pos += 1;
    const signCh: string = s.src.charAt(s.pos);
    if (signCh === "+" || signCh === "-") {
      s.pos += 1;
    }
    let digits: string = "";
    while (s.pos < s.src.length) {
      const ch: string = s.src.charAt(s.pos);
      const cp: number = ch.codePointAt(0) ?? 0;
      if (isDigit(cp)) {
        digits += ch;
        s.pos += 1;
      } else if (ch === "_") {
        const nextCp: number = s.src.charAt(s.pos + 1).codePointAt(0) ?? 0;
        if (isXidStart(nextCp) && !isDigit(nextCp)) {
          break;
        }
        s.pos += 1;
      } else {
        break;
      }
    }
    if (digits.length === 0) {
      recordError(s, "E0005", "Float exponent has no digits", expStart);
    }
    expPart = s.src.slice(expStart, s.pos);
  }
  const suffixRaw: string = scanNumericSuffix(s);
  const suffix: string | null = suffixRaw.length === 0 ? null : suffixRaw;
  const text: string = s.src.slice(startPos, s.pos);
  const value: string = intPart + "." + fracPart + expPart;
  const lit: FloatLitValue = { kind: "float", value, suffix };
  emitLiteral(s, "FloatLit", text, lit, s.pos);
}

/**
 * Scan a float literal that has no `.` but does have an exponent
 * (`<digits>e<digits>`).
 *
 * @param s        - The lexer state.
 * @param startPos - The position of the first digit.
 * @param intPart  - The already-consumed integer-part digits (underscores stripped).
 */
function scanFloatExponentOnly(s: LexState, startPos: number, intPart: string): void {
  const expStart: number = s.pos;
  s.pos += 1; // `e` / `E`
  const signCh: string = s.src.charAt(s.pos);
  if (signCh === "+" || signCh === "-") {
    s.pos += 1;
  }
  let digits: string = "";
  while (s.pos < s.src.length) {
    const ch: string = s.src.charAt(s.pos);
    const cp: number = ch.codePointAt(0) ?? 0;
    if (isDigit(cp)) {
      digits += ch;
      s.pos += 1;
    } else if (ch === "_") {
      // A `_` is a digit separator UNLESS it is followed by a non-digit
      // XID_Start character, in which case it is the suffix prefix (e.g.
      // `1_u32` — the `_` belongs to the `u32` suffix, not the digits).
      const nextCp: number = s.src.charAt(s.pos + 1).codePointAt(0) ?? 0;
      if (isXidStart(nextCp) && !isDigit(nextCp)) {
        break;
      }
      s.pos += 1;
    } else {
      break;
    }
  }
  if (digits.length === 0) {
    recordError(s, "E0005", "Float exponent has no digits", expStart);
  }
  const expPart: string = s.src.slice(expStart, s.pos);
  const suffixRaw: string = scanNumericSuffix(s);
  const suffix: string | null = suffixRaw.length === 0 ? null : suffixRaw;
  const text: string = s.src.slice(startPos, s.pos);
  const value: string = intPart + expPart;
  const lit: FloatLitValue = { kind: "float", value, suffix };
  emitLiteral(s, "FloatLit", text, lit, s.pos);
}

/**
 * Check whether a code point is a hex digit (0-9, a-f, A-F).
 *
 * @param cp - The code point.
 * @returns `true` if the code point is a hex digit.
 */
function isHexDigit(cp: number): boolean {
  return (
    (cp >= 0x30 && cp <= 0x39) || // 0-9
    (cp >= 0x41 && cp <= 0x46) || // A-F
    (cp >= 0x61 && cp <= 0x66) // a-f
  );
}

/**
 * Scan the optional numeric-suffix `_ident` that pins a literal's exact type.
 *
 * Per §8.5: "if the literal is followed immediately (no space) by `_` then an
 * identifier, record the suffix (e.g. `u8`, `i32`, `f64`, `usize`)".
 *
 * Returns the empty string when no suffix is present (callers convert to
 * `null` for the AST representation).
 *
 * @param s - The lexer state.
 * @returns The suffix text (without the leading `_`), or `""` if no suffix
 *          is present.
 */
function scanNumericSuffix(s: LexState): string {
  if (s.src.charAt(s.pos) !== "_") {
    return "";
  }
  // Peek: is the next character an XID_Start? If so, this is a suffix.
  const nextCp: number = s.src.charAt(s.pos + 1).codePointAt(0) ?? 0;
  if (!isXidStart(nextCp)) {
    // Not a suffix — leave the `_` for the next token (it would be an error,
    // but the lexer does not enforce that here).
    return "";
  }
  const suffixStart: number = s.pos;
  s.pos += 1; // consume `_`
  // Consume the identifier portion.
  while (s.pos < s.src.length) {
    const ch: string = s.src.charAt(s.pos);
    const cp: number = ch.codePointAt(0) ?? 0;
    if (!isXidContinue(cp)) {
      break;
    }
    s.pos += ch.length;
    if (cp > 0xffff) {
      s.pos += 1;
    }
  }
  return s.src.slice(suffixStart + 1, s.pos);
}

/**
 * Scan a string literal `"..."` with escape processing.
 *
 * Per §8.5: escapes `\\` `\"` `\n` `\r` `\t` `\0` `\u{XXXXXX}`. The `\u{...}`
 * sequence must be a Unicode scalar value (not a surrogate, not > U+10FFFF);
 * otherwise emit `E0002`. An invalid escape is consumed by
 * {@link decodeEscape}; the scanner then continues so a following `"` still
 * closes the literal (it must not also emit `E0006`).
 *
 * @param s - The lexer state.
 */
function scanString(s: LexState): void {
  const startPos: number = s.pos;
  s.pos += 1; // opening `"`
  let value: string = "";
  while (s.pos < s.src.length) {
    const ch: string = s.src.charAt(s.pos);
    if (ch === '"') {
      s.pos += 1;
      const text: string = s.src.slice(startPos, s.pos);
      const lit: StringLitValue = { kind: "string", value };
      emitLiteral(s, "StringLit", text, lit, s.pos);
      return;
    }
    if (ch === "\\") {
      const decoded: string = decodeEscape(s);
      if (decoded.length !== 0) {
        value += decoded;
      }
      continue;
    }
    if (ch === "\n" || ch === "\r") {
      recordError(
        s,
        "E0006",
        "Unterminated string literal (newline before closing quote)",
        startPos,
      );
      const text: string = s.src.slice(startPos, s.pos);
      const lit: StringLitValue = { kind: "string", value };
      emitLiteral(s, "StringLit", text, lit, s.pos);
      return;
    }
    value += ch;
    s.pos += 1;
  }
  recordError(s, "E0006", "Unterminated string literal (end of file)", startPos);
  const text: string = s.src.slice(startPos, s.pos);
  const lit: StringLitValue = { kind: "string", value };
  emitLiteral(s, "StringLit", text, lit, s.pos);
}

/**
 * Append the UTF-8 encoding of a Unicode scalar value to a byte buffer.
 *
 * Used by `scanByteString` to store raw (non-escape) characters under the
 * strings' "store as raw UTF-8" rule (Plan §8.5). The scalar is assumed
 * valid: the lexer entry rejects non-UTF-8 sources (E0001) and `decodeEscape`
 * rejects surrogate/oversized escapes, so a lone surrogate cannot reach here.
 *
 * @param cp    - The Unicode scalar value.
 * @param bytes - The buffer to append the 1–4 encoded bytes to.
 */
function encodeUtf8CodePoint(cp: number, bytes: number[]): void {
  if (cp < 0x80) {
    bytes.push(cp);
  } else if (cp < 0x800) {
    bytes.push(0xc0 | (cp >> 6), 0x80 | (cp & 0x3f));
  } else if (cp < 0x10000) {
    bytes.push(0xe0 | (cp >> 12), 0x80 | ((cp >> 6) & 0x3f), 0x80 | (cp & 0x3f));
  } else {
    bytes.push(
      0xf0 | (cp >> 18),
      0x80 | ((cp >> 12) & 0x3f),
      0x80 | ((cp >> 6) & 0x3f),
      0x80 | (cp & 0x3f),
    );
  }
}

/**
 * Scan a byte-string literal `b"..."`.
 *
 * Per Plan §8.5: same as strings but restricted — a `\u{...}` escape must
 * resolve to a value ≤ 255 (the escape denotes a single byte); a larger value
 * is a loud `E0002` lex error, never a silent truncation. Raw (non-escape)
 * characters are stored as their UTF-8 bytes — the same storage rule strings
 * use ("store as raw UTF-8"); the ≤ 255 gate is scoped to `\u{...}` escapes
 * only. The result is a `Uint8Array`.
 *
 * @param s - The lexer state.
 */
function scanByteString(s: LexState): void {
  const startPos: number = s.pos;
  s.pos += 2; // `b"`
  const bytes: number[] = [];
  while (s.pos < s.src.length) {
    const ch: string = s.src.charAt(s.pos);
    if (ch === '"') {
      s.pos += 1;
      const text: string = s.src.slice(startPos, s.pos);
      const lit: ByteLitValue = { kind: "bytes", value: new Uint8Array(bytes) };
      emitLiteral(s, "ByteLit", text, lit, s.pos);
      return;
    }
    if (ch === "\\") {
      const escapeStart: number = s.pos;
      const decoded: string = decodeEscape(s);
      if (decoded.length !== 0) {
        for (const c of decoded) {
          const cp: number = c.codePointAt(0) ?? 0;
          // Plan §8.5: byte-string `\u{...}` escapes must resolve to ≤ 255.
          // Fail loudly instead of silently truncating the value mod 256.
          if (cp > 0xff) {
            recordError(
              s,
              "E0002",
              `Unicode escape in byte string resolves to U+${cp.toString(16).toUpperCase()}; byte-string escapes must be ≤ 0xFF`,
              escapeStart,
            );
            continue;
          }
          bytes.push(cp);
        }
      }
      continue;
    }
    if (ch === "\n" || ch === "\r") {
      recordError(
        s,
        "E0006",
        "Unterminated byte string literal (newline before closing quote)",
        startPos,
      );
      const text: string = s.src.slice(startPos, s.pos);
      const lit: ByteLitValue = { kind: "bytes", value: new Uint8Array(bytes) };
      emitLiteral(s, "ByteLit", text, lit, s.pos);
      return;
    }
    // Raw character: derive the full code point from the source (combining
    // surrogate pairs — `charAt(...).codePointAt(0)` would see only the lone
    // high surrogate of an astral char) and store its UTF-8 bytes.
    const cp: number = s.src.codePointAt(s.pos) ?? 0;
    encodeUtf8CodePoint(cp, bytes);
    s.pos += cp > 0xffff ? 2 : 1;
  }
  recordError(s, "E0006", "Unterminated byte string literal (end of file)", startPos);
  const text: string = s.src.slice(startPos, s.pos);
  const lit: ByteLitValue = { kind: "bytes", value: new Uint8Array(bytes) };
  emitLiteral(s, "ByteLit", text, lit, s.pos);
}

/**
 * Scan a char literal `'...'` OR a label prefix `'identifier`.
 *
 * Disambiguation (§18 EBNF): a char literal is `'` + (single char or escape)
 * + `'`. A label is `'` + identifier (used to prefix `while`/`for`/`loop`).
 *
 * The lexer peeks ahead: if `'` is followed by an escape sequence `\`, parse
 * as char literal. If `'` is followed by a single non-identifier char and
 * then `'`, parse as char literal. Otherwise (followed by an identifier of
 * length > 1, OR followed by an identifier and then a non-`'` token), emit
 * `'` as a label-prefix token and let the parser handle the rest.
 *
 * @param s - The lexer state.
 */
function scanCharOrLabel(s: LexState): void {
  // Peek at the character after `'`.
  const nextCh: string = s.src.charAt(s.pos + 1);
  // Escape sequence → definitely a char literal.
  if (nextCh === "\\") {
    scanChar(s);
    return;
  }
  // If the next char is an XID_Start, it could be either:
  //   - A single-char identifier char literal like `'a'` (followed by `'`).
  //   - A label like `'outer` (followed by more identifier chars, no `'`).
  const nextCp: number = nextCh.codePointAt(0) ?? 0;
  if (isXidStart(nextCp)) {
    // Scan ahead to find the end of the identifier run.
    let identEnd: number = s.pos + 1;
    while (identEnd < s.src.length) {
      const c: string = s.src.charAt(identEnd);
      const cp: number = c.codePointAt(0) ?? 0;
      if (!isXidContinue(cp)) {
        break;
      }
      identEnd += c.length;
      if (cp > 0xffff) {
        identEnd += 1;
      }
    }
    // If the identifier is exactly 1 char (in code-point terms) and the
    // char after it is `'`, this is a char literal.
    const identLength: number = identEnd - (s.pos + 1);
    const isSingleChar: boolean = identLength === 1 || (identLength === 2 && nextCp > 0xffff);
    const charAfterIdent: string = s.src.charAt(identEnd);
    if (isSingleChar && charAfterIdent === "'") {
      scanChar(s);
      return;
    }
    // Otherwise, this is a label prefix. Advance past `'` and emit it as a
    // token; the identifier will be lexed as a separate `Ident` token on
    // the next iteration.
    s.pos += 1;
    emit(s, "'", "'", s.pos);
    return;
  }
  // Non-identifier char (e.g. punctuation) → char literal.
  scanChar(s);
}

/**
 * Scan a char literal `'...'`.
 *
 * Per §8.5: a single character or an escape sequence. `\u{...}` must be a
 * Unicode scalar value (not a surrogate).
 *
 * @param s - The lexer state.
 */
function scanChar(s: LexState): void {
  const startPos: number = s.pos;
  s.pos += 1; // opening `'`
  let codePoint: number = 0;
  if (s.src.charAt(s.pos) === "\\") {
    const decoded: string = decodeEscape(s);
    if (decoded.length === 0) {
      recordError(s, "E0007", "Char literal escape decoded to empty", startPos);
    } else {
      codePoint = decoded.codePointAt(0) ?? 0;
    }
  } else {
    const ch: string = s.src.charAt(s.pos);
    if (ch === "'") {
      recordError(s, "E0007", "Empty char literal", startPos);
      s.pos += 1;
      const text: string = s.src.slice(startPos, s.pos);
      const lit: CharLitValue = { kind: "char", codePoint: 0 };
      emitLiteral(s, "CharLit", text, lit, s.pos);
      return;
    }
    if (ch === "\n" || ch === "\r") {
      recordError(s, "E0007", "Unterminated char literal (newline)", startPos);
      const text: string = s.src.slice(startPos, s.pos);
      const lit: CharLitValue = { kind: "char", codePoint: 0 };
      emitLiteral(s, "CharLit", text, lit, s.pos);
      return;
    }
    codePoint = ch.codePointAt(0) ?? 0;
    s.pos += ch.length;
    if (codePoint > 0xffff) {
      s.pos += 1;
    }
  }
  if (s.src.charAt(s.pos) !== "'") {
    recordError(s, "E0007", "Char literal missing closing quote", startPos);
  } else {
    s.pos += 1;
  }
  const text: string = s.src.slice(startPos, s.pos);
  const lit: CharLitValue = { kind: "char", codePoint };
  emitLiteral(s, "CharLit", text, lit, s.pos);
}

/**
 * Decode an escape sequence starting at the cursor (which must be at `\`).
 *
 * Per §8.5: `\\` `\"` `\n` `\r` `\t` `\0` `\u{XXXXXX}`. The `\u{...}` sequence
 * must be a Unicode scalar value (not a surrogate, not > U+10FFFF); otherwise
 * emits `E0002` and returns the empty string.
 *
 * Returns the empty string on error (the caller checks for emptiness as the
 * error signal; the error has already been recorded via `recordError`).
 *
 * @param s - The lexer state.
 * @returns The decoded string (one or more code points), or `""` on error.
 */
function decodeEscape(s: LexState): string {
  const startPos: number = s.pos;
  s.pos += 1; // the `\`
  const ch: string = s.src.charAt(s.pos);
  switch (ch) {
    case "\\":
      s.pos += 1;
      return "\\";
    case '"':
      s.pos += 1;
      return '"';
    case "'":
      s.pos += 1;
      return "'";
    case "n":
      s.pos += 1;
      return "\n";
    case "r":
      s.pos += 1;
      return "\r";
    case "t":
      s.pos += 1;
      return "\t";
    case "0":
      s.pos += 1;
      return "\0";
    case "b":
      s.pos += 1;
      return "\b";
    case "f":
      s.pos += 1;
      return "\f";
    case "u": {
      s.pos += 1;
      if (s.src.charAt(s.pos) !== "{") {
        recordError(s, "E0002", "Invalid Unicode escape: expected `{` after `\\u`", startPos);
        return "";
      }
      s.pos += 1;
      let hex: string = "";
      while (s.pos < s.src.length) {
        const c: string = s.src.charAt(s.pos);
        const cp: number = c.codePointAt(0) ?? 0;
        if (isHexDigit(cp)) {
          hex += c;
          s.pos += 1;
        } else {
          break;
        }
      }
      if (s.src.charAt(s.pos) !== "}") {
        recordError(s, "E0002", "Invalid Unicode escape: expected `}`", startPos);
        return "";
      }
      s.pos += 1;
      if (hex.length === 0) {
        recordError(s, "E0002", "Invalid Unicode escape: no hex digits", startPos);
        return "";
      }
      const cp: number = parseInt(hex, 16);
      if (cp > 0x10ffff || (cp >= 0xd800 && cp <= 0xdfff)) {
        recordError(
          s,
          "E0002",
          `Invalid Unicode scalar value: U+${cp.toString(16).toUpperCase()}`,
          startPos,
        );
        return "";
      }
      return String.fromCodePoint(cp);
    }
    default:
      recordError(s, "E0008", `Unknown escape sequence: \\${ch}`, startPos);
      s.pos += 1;
      return "";
  }
}

/**
 * Scan a single punctuation / operator token at the cursor.
 *
 * Tries the longest match first (e.g. `..=` before `..` before `.`), updates
 * bracket depth, and emits the token.
 *
 * @param s - The lexer state.
 */
function scanPunctuation(s: LexState): void {
  const startPos: number = s.pos;
  const ch: string = s.src.charAt(s.pos);
  // Match the longest punctuation prefix; the table is sorted by length
  // descending so we never miss a longer operator.
  for (const op of PUNCT_OPERATORS) {
    if (s.src.startsWith(op, s.pos)) {
      s.pos += op.length;
      // Update bracket depth.
      if (op === "(" || op === "[" || op === "{") {
        s.bracketDepth += 1;
      } else if (op === ")" || op === "]" || op === "}") {
        if (s.bracketDepth > 0) {
          s.bracketDepth -= 1;
        }
      }
      emit(s, op, op, s.pos);
      return;
    }
  }
  // `true` / `false` are handled in scanIdentifier via keyword lookup, so
  // we only reach here for an unknown character.
  recordError(
    s,
    "E0009",
    `Unexpected character: ${ch} (U+${(ch.codePointAt(0) ?? 0).toString(16).toUpperCase()})`,
    startPos,
  );
  // Skip the offending character so the scanner can make progress. Emit a
  // synthetic `Error` token as a recovery placeholder; the parser's error
  // recovery will skip it (parseAttributes and other `@`-consuming sites
  // don't recognize "Error" so they bail out cleanly, and the parser's
  // `consume()`/`expect()` machinery advances past it).
  s.pos += ch.length;
  emit(s, "Error", ch, s.pos);
}

/**
 * The full set of punctuation / operator strings, sorted by length descending
 * so the longest-match-first scan picks the correct token.
 *
 * The literal strings correspond exactly to the `TokenKind` punctuation
 * variants.
 */
const PUNCT_OPERATORS: readonly TokenKind[] = [
  // 4-char
  "..=",
  // 3-char. Within the group, the `=`-suffixed forms MUST precede the wrap
  // operators they extend: `+%=` starts with the 2-char `+%`, so a table that
  // lists `+%` first would always prefix-match the shorter token and leave
  // `+%=` / `-%=` / `*%=` unreachable (§3.6 / §18 wrap-assignment operators).
  "+%=",
  "-%=",
  "*%=",
  "<<=",
  ">>=",
  "...",
  "::",
  "=>",
  "->",
  "+%",
  "-%",
  "*%",
  // 2-char
  "..",
  "==",
  "!=",
  "<=",
  ">=",
  "<<",
  ">>",
  "+=",
  "-=",
  "*=",
  "/=",
  "%=",
  "&=",
  "|=",
  "^=",
  "#{",
  "|>",
  // 1-char
  "(",
  ")",
  "[",
  "]",
  "{",
  "}",
  ".",
  ":",
  ",",
  ";",
  "?",
  "=",
  "!",
  "~",
  "+",
  "-",
  "*",
  "/",
  "%",
  "&",
  "|",
  "^",
  "<",
  ">",
  "@",
  "'",
];
