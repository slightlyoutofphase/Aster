/**
 * @file Token.ts
 * @module asterc.phase2_lexer.token
 *
 * Token type definitions for the Aster lexer (Master Plan §8.1).
 *
 * Every token carries its `kind`, raw `text`, source `span`, and an optional
 * parsed `value` (only present on literal tokens). The `TokenKind` discriminated
 * union is a string-literal union so that switch exhaustiveness checking is
 * enforced by the TypeScript compiler (and the ESLint `switch-exhaustiveness`
 * rule). Keyword tokens use the keyword itself as the kind (e.g. `"fun"`,
 * `"struct"`), making `TokenKind` self-documenting.
 *
 * The complete keyword set is the §3.2 reserved-word list, every punctuation
 * form from the §3.6 / §18 grammar is represented, and the two statement
 * terminators (`Newline`, `Semicolon`) are kept distinct so the parser can
 * distinguish them when generating diagnostics. `EOF` marks the end of file.
 */

import type { SourceSpan } from "../common/Span";

/**
 * The complete set of token kinds emitted by the Aster lexer.
 *
 * Literals, the identifier kind, every reserved keyword (§3.2), every
 * punctuation form from §3.6 / §18, the two statement terminators, and the
 * end-of-file sentinel.
 */
export type TokenKind =
  // --- Literals ---
  | "IntLit"
  | "FloatLit"
  | "StringLit"
  | "ByteLit"
  | "CharLit"
  // --- Identifiers ---
  | "Ident"
  // --- Keywords (the literal reserved-word text from §3.2 is the kind) ---
  | "module"
  | "use"
  | "pub"
  | "static"
  | "const"
  | "fun"
  | "struct"
  | "enum"
  | "union"
  | "interface"
  | "conform"
  | "using"
  | "extend"
  | "type"
  | "opaque"
  | "extern"
  | "meta"
  | "view"
  | "given"
  | "with"
  | "is"
  | "if"
  | "then"
  | "else"
  | "match"
  | "case"
  | "when"
  | "while"
  | "for"
  | "in"
  | "loop"
  | "break"
  | "continue"
  | "return"
  | "let"
  | "var"
  | "ref"
  | "mut"
  | "move"
  | "defer"
  | "raise"
  | "raises"
  | "handle"
  | "try"
  | "panic"
  | "async"
  | "await"
  | "spawn"
  | "unsafe"
  | "any"
  | "where"
  | "depends"
  | "Self"
  | "do"
  | "end"
  | "as"
  | "to"
  | "delegate"
  | "ptr"
  | "and"
  | "or"
  | "quote"
  | "true"
  | "false"
  // --- Punctuation / operators (§3.6, §18) ---
  | "("
  | ")"
  | "["
  | "]"
  | "{"
  | "}"
  | "."
  | ".."
  | "..="
  | "..."
  | "::"
  | ":"
  | ","
  | ";"
  | "?"
  | "="
  | "=>"
  | "->"
  | "+"
  | "-"
  | "*"
  | "/"
  | "%"
  | "!"
  | "~"
  | "+%"
  | "-%"
  | "*%"
  | "&"
  | "|"
  | "^"
  | "<<"
  | ">>"
  | "+="
  | "-="
  | "*="
  | "/="
  | "%="
  | "+%="
  | "-%="
  | "*%="
  | "&="
  | "|="
  | "^="
  | "<<="
  | ">>="
  | "=="
  | "!="
  | "<"
  | ">"
  | "<="
  | ">="
  | "|>"
  | "#{"
  | "@"
  | "'"
  | "_"
  // --- Statement terminators ---
  | "Newline"
  // --- Lexer error sentinel (synthetic recovery token) ---
  // Per §8.6, the lexer's unknown-character recovery skips the offending
  // byte and emits an `Error` token so the parser can resynchronize.
  | "Error"
  // --- End of input ---
  | "EOF";

/**
 * The parsed value of an integer literal.
 *
 * `value` is a `bigint` because Aster integer literals routinely exceed the
 * 53-bit safe range of `number` (e.g. `200_000_000_000_000_000_000_u128`).
 * `suffix` is the optional `_ident` suffix that pins the literal's exact type
 * (e.g. `"u8"`, `"i32"`, `"usize"`); `null` when no suffix was supplied.
 */
export interface IntLitValue {
  readonly kind: "int";
  readonly value: bigint;
  readonly suffix: string | null;
  /** Numeric base used in the source text (10, 16, or 2). */
  readonly base: 10 | 16 | 2;
}

/**
 * The parsed value of a float literal.
 *
 * Float values are kept as their source-text form (with underscores stripped)
 * until typechecking decides the concrete `F32` / `F64` representation, per
 * §8.5: "store as a string internally until typechecking assigns the concrete
 * float type."
 */
export interface FloatLitValue {
  readonly kind: "float";
  /** Significand + exponent as a decimal string (underscores stripped). */
  readonly value: string;
  readonly suffix: string | null;
}

/**
 * The parsed value of a string literal.
 *
 * The escapes have been resolved and the result is a UTF-8 valid JavaScript
 * string (the lexer guarantees the source was valid UTF-8 and rejects invalid
 * `\u{...}` escapes).
 */
export interface StringLitValue {
  readonly kind: "string";
  readonly value: string;
}

/**
 * The parsed value of a byte-string literal `b"..."`.
 *
 * Escapes resolved; `\u{...}` sequences must have been ≤ 255 (the spec mandates
 * syntactic uniformity, with range-checking delegated to typechecking).
 */
export interface ByteLitValue {
  readonly kind: "bytes";
  readonly value: Uint8Array;
}

/**
 * The parsed value of a char literal `'...'`.
 *
 * `codePoint` is the Unicode scalar value (the lexer rejects surrogate code
 * points via §8.5 validation).
 */
export interface CharLitValue {
  readonly kind: "char";
  readonly codePoint: number;
}

/**
 * The parsed value of a `true` / `false` literal.
 */
export interface BoolLitValue {
  readonly kind: "bool";
  readonly value: boolean;
}

/**
 * The discriminated union of all literal-value payloads.
 *
 * `Token.value` is `undefined` for non-literal tokens.
 */
export type LiteralValue =
  IntLitValue | FloatLitValue | StringLitValue | ByteLitValue | CharLitValue | BoolLitValue;

/**
 * A single lexed token.
 *
 * Every field is `readonly` per the §3.1 no-mutable-state architectural rule.
 */
export interface Token {
  /** The discriminant kind. */
  readonly kind: TokenKind;
  /** The exact source-text lexeme the token covers. */
  readonly text: string;
  /** The source span (file / line / column / length). */
  readonly span: SourceSpan;
  /** The parsed literal value, if `kind` is a literal kind; `undefined` otherwise. */
  readonly value?: LiteralValue;
}

/**
 * Check whether a `TokenKind` is one of the literal kinds.
 *
 * Used by the parser to decide whether `peek()` can begin a `PrimaryExpr`
 * `Literal` production.
 *
 * @param kind - The token kind to test.
 * @returns `true` if the kind is `IntLit` / `FloatLit` / `StringLit` /
 *          `ByteLit` / `CharLit`.
 */
export function isLiteralKind(kind: TokenKind): boolean {
  switch (kind) {
    case "IntLit":
    case "FloatLit":
    case "StringLit":
    case "ByteLit":
    case "CharLit":
      return true;
    case "Ident":
    case "module":
    case "use":
    case "pub":
    case "static":
    case "const":
    case "fun":
    case "struct":
    case "enum":
    case "union":
    case "interface":
    case "conform":
    case "using":
    case "extend":
    case "type":
    case "opaque":
    case "extern":
    case "meta":
    case "view":
    case "given":
    case "with":
    case "is":
    case "if":
    case "then":
    case "else":
    case "match":
    case "case":
    case "when":
    case "while":
    case "for":
    case "in":
    case "loop":
    case "break":
    case "continue":
    case "return":
    case "let":
    case "var":
    case "ref":
    case "mut":
    case "move":
    case "defer":
    case "raise":
    case "raises":
    case "handle":
    case "try":
    case "panic":
    case "async":
    case "await":
    case "spawn":
    case "unsafe":
    case "any":
    case "where":
    case "depends":
    case "Self":
    case "do":
    case "end":
    case "as":
    case "to":
    case "delegate":
    case "ptr":
    case "and":
    case "or":
    case "quote":
    case "true":
    case "false":
    case "(":
    case ")":
    case "[":
    case "]":
    case "{":
    case "}":
    case ".":
    case "..":
    case "..=":
    case "...":
    case "::":
    case ":":
    case ",":
    case ";":
    case "?":
    case "=":
    case "=>":
    case "->":
    case "+":
    case "-":
    case "*":
    case "/":
    case "%":
    case "!":
    case "~":
    case "+%":
    case "-%":
    case "*%":
    case "&":
    case "|":
    case "^":
    case "<<":
    case ">>":
    case "+=":
    case "-=":
    case "*=":
    case "/=":
    case "%=":
    case "+%=":
    case "-%=":
    case "*%=":
    case "&=":
    case "|=":
    case "^=":
    case "<<=":
    case ">>=":
    case "==":
    case "!=":
    case "<":
    case ">":
    case "<=":
    case ">=":
    case "|>":
    case "#{":
    case "@":
    case "'":
    case "_":
    case "Newline":
    case "Error":
    case "EOF":
      return false;
  }
}

/**
 * Check whether a `TokenKind` is a keyword kind.
 *
 * The `true` / `false` literals are also keywords (they appear in the §3.2
 * reserved-word list). Identifiers, punctuation, terminators, and `EOF` are
 * not keywords.
 *
 * @param kind - The token kind to test.
 * @returns `true` if the kind is one of the §3.2 reserved keywords.
 */
export function isKeywordKind(kind: TokenKind): boolean {
  switch (kind) {
    case "true":
    case "false":
    case "module":
    case "use":
    case "pub":
    case "static":
    case "const":
    case "fun":
    case "struct":
    case "enum":
    case "union":
    case "interface":
    case "conform":
    case "using":
    case "extend":
    case "type":
    case "opaque":
    case "extern":
    case "meta":
    case "view":
    case "given":
    case "with":
    case "is":
    case "if":
    case "then":
    case "else":
    case "match":
    case "case":
    case "when":
    case "while":
    case "for":
    case "in":
    case "loop":
    case "break":
    case "continue":
    case "return":
    case "let":
    case "var":
    case "ref":
    case "mut":
    case "move":
    case "defer":
    case "raise":
    case "raises":
    case "handle":
    case "try":
    case "panic":
    case "async":
    case "await":
    case "spawn":
    case "unsafe":
    case "any":
    case "where":
    case "depends":
    case "Self":
    case "do":
    case "end":
    case "as":
    case "to":
    case "delegate":
    case "ptr":
    case "and":
    case "or":
    case "quote":
      return true;
    case "Ident":
    case "IntLit":
    case "FloatLit":
    case "StringLit":
    case "ByteLit":
    case "CharLit":
    case "(":
    case ")":
    case "[":
    case "]":
    case "{":
    case "}":
    case ".":
    case "..":
    case "..=":
    case "...":
    case "::":
    case ":":
    case ",":
    case ";":
    case "?":
    case "=":
    case "=>":
    case "->":
    case "+":
    case "-":
    case "*":
    case "/":
    case "%":
    case "!":
    case "~":
    case "+%":
    case "-%":
    case "*%":
    case "&":
    case "|":
    case "^":
    case "<<":
    case ">>":
    case "+=":
    case "-=":
    case "*=":
    case "/=":
    case "%=":
    case "+%=":
    case "-%=":
    case "*%=":
    case "&=":
    case "|=":
    case "^=":
    case "<<=":
    case ">>=":
    case "==":
    case "!=":
    case "<":
    case ">":
    case "<=":
    case ">=":
    case "|>":
    case "#{":
    case "@":
    case "'":
    case "_":
    case "Newline":
    case "Error":
    case "EOF":
      return false;
  }
}

/**
 * The set of token kinds that suppress an immediately-following `Newline`.
 *
 * Per §8.4, when the previous token is one of these operators / punctuation,
 * the lexer treats the next newline as insignificant whitespace and does not
 * emit a `Newline` token. The same suppression also applies whenever the lexer
 * is inside unclosed `(`, `[`, or `{` (tracked separately by the lexer's
 * bracket-depth counter).
 *
 * The set includes the operator-prefix tokens from the spec list (§8.4):
 * `+ - * / % +% -% *% & | ^ << >> and or == != < > <= >= = |> .. ..= , -> => :`
 * plus the right-associative assignment compound operators that have the same
 * trailing-operator property.
 */
export const NEWLINE_SUPPRESSING_KINDS: ReadonlySet<TokenKind> = new Set<TokenKind>([
  "+",
  "-",
  "*",
  "/",
  "%",
  "+%",
  "-%",
  "*%",
  "&",
  "|",
  "^",
  "<<",
  ">>",
  "==",
  "!=",
  "<",
  ">",
  "<=",
  ">=",
  "=",
  "=>",
  "->",
  "|>",
  "..",
  "..=",
  ",",
  ":",
  "+=",
  "-=",
  "*=",
  "/=",
  "%=",
  "+%=",
  "-%=",
  "*%=",
  "&=",
  "|=",
  "^=",
  "<<=",
  ">>=",
  "and",
  "or",
]);

/**
 * The set of `TokenKind` values that begin a type in expression context.
 *
 * Used by the parser's `CallExpr` postfix loop to disambiguate `[` between
 * array indexing and generic-argument application: when the token after `[`
 * can begin a type, the parser treats the bracket as generic arguments.
 */
export const TYPE_BEGINNER_KINDS: ReadonlySet<TokenKind> = new Set<TokenKind>([
  "Ident",
  "Self",
  "_",
  "ref",
  "mut",
  "ptr",
  "any",
  "(",
  "[",
  "{",
]);

/**
 * The set of token kinds that are mathematical, bitwise, or comparison
 * operator symbols. Per Spec §7.7 (line 1322 of
 * `AsterLanguageSpecificationFinal.md`): "mathematical (`+`, `-`, `*`)
 * and bitwise operators strictly map to generic standard library
 * interfaces (e.g. `core.ops.Add`)" — they cannot be inherent method
 * names. Per Spec §7.7 (line 1324): structural and control flow
 * operators (`and`, `or`, `=`, `..`, `..=`, `.`) are "Locked
 * Operators" that "do not map to interfaces and strictly cannot be
 * overloaded."
 *
 * Used by the parser to emit a spec-faithful `E0011` diagnostic when
 * an operator token appears in a declaration-name position (e.g.
 * `pub fun +(self: ref Vector, ...)` inside an `extend` block).
 */
export const OPERATOR_TOKEN_KINDS: ReadonlySet<TokenKind> = new Set<TokenKind>([
  "+",
  "-",
  "*",
  "/",
  "%",
  "&",
  "|",
  "^",
  "<<",
  ">>",
  "==",
  "!=",
  "<",
  ">",
  "<=",
  ">=",
  "+%",
  "-%",
  "*%",
  "+=",
  "-=",
  "*=",
  "/=",
  "%=",
  "+%=",
  "-%=",
  "*%=",
  "&=",
  "|=",
  "^=",
  "<<=",
  ">>=",
  "=",
]);

/**
 * Map a candidate keyword text to its `TokenKind`, or `null` if the text is
 * not a reserved keyword (in which case it is an ordinary `Ident`).
 *
 * @param text - The exact identifier text from the source.
 * @returns The keyword `TokenKind` if `text` is reserved, else `null`.
 */
export function keywordKindFromText(text: string): TokenKind | null {
  // Use a record lookup so the switch is exhaustive over the keyword set; the
  // `as TokenKind` cast is safe because the keys are exactly the keyword
  // TokenKind variants.
  const table: Readonly<Record<string, TokenKind>> = KEYWORD_TEXT_TO_KIND;
  const kind: TokenKind | undefined = table[text];
  return kind === undefined ? null : kind;
}

/**
 * Internal keyword-text → TokenKind lookup table.
 *
 * Built once at module load; the entries cover every keyword listed in §3.2.
 */
const KEYWORD_TEXT_TO_KIND: Record<string, TokenKind> = {
  module: "module",
  use: "use",
  pub: "pub",
  static: "static",
  const: "const",
  fun: "fun",
  struct: "struct",
  enum: "enum",
  union: "union",
  interface: "interface",
  conform: "conform",
  using: "using",
  extend: "extend",
  type: "type",
  opaque: "opaque",
  extern: "extern",
  meta: "meta",
  view: "view",
  given: "given",
  with: "with",
  is: "is",
  if: "if",
  then: "then",
  else: "else",
  match: "match",
  case: "case",
  when: "when",
  while: "while",
  for: "for",
  in: "in",
  loop: "loop",
  break: "break",
  continue: "continue",
  return: "return",
  let: "let",
  var: "var",
  ref: "ref",
  mut: "mut",
  move: "move",
  defer: "defer",
  raise: "raise",
  raises: "raises",
  handle: "handle",
  try: "try",
  panic: "panic",
  async: "async",
  await: "await",
  spawn: "spawn",
  unsafe: "unsafe",
  any: "any",
  where: "where",
  depends: "depends",
  Self: "Self",
  do: "do",
  end: "end",
  as: "as",
  to: "to",
  delegate: "delegate",
  ptr: "ptr",
  and: "and",
  or: "or",
  quote: "quote",
  true: "true",
  false: "false",
};
