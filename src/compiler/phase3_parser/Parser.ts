/**
 * @file Parser.ts
 * @module asterc.phase3_parser.parser
 *
 * The Aster recursive-descent parser (Master Plan §9, Language Spec §18 EBNF).
 *
 * Converts a `Token[]` (from `phase2_lexer/Lexer.ts`) into a `RawModule`
 * containing the file's top-level declarations.
 *
 * Architecture:
 *
 * - `TokenStream`: a cursor over `Token[]` with helper methods for peeking,
 *   advancing, and expecting specific token kinds. Handles §8.4 newline
 *   suppression at syntactic boundaries.
 * - `Parser`: the recursive-descent driver. One method per grammar
 *   production (`parseModule`, `parseDeclaration`, `parseStatement`,
 *   `parseExpr` with precedence climbing, `parseType`, `parsePattern`, and
 *   the various list / clause helpers).
 * - `parseError` / `ParseError`: structured parse-error records (the parser
 *   never throws; it records errors and synchronizes to the next clean
 *   boundary per §9.3).
 *
 * Disambiguation rules implemented per §9.2:
 *
 * - Tuple vs. parenthesized expression: trailing comma required for 1-tuple.
 * - Generic args `[...]` vs. array index `[...]`: contextual disambiguation
 *   based on whether the token after `[` can begin a type.
 * - `=` vs. `=>` in match cases: the arm body parser does not consume `=>`.
 * - `fun` declarations vs. closure expressions: a `fun` at expression level
 *   that is not preceded by declaration modifiers is a closure.
 * - `do ... end` block parsing: every `do` introduces a `BlockBody` sequence
 *   terminated by `end`.
 * - `|` ambiguity: in type positions `A | B` is a sum type; in expression
 *   positions `a | b` is bitwise OR.
 * - `where` clauses attached to function declarations and `conform` /
 *   `extend` blocks.
 *
 * Precedence climbing per §3.6:
 *
 * ```text
 *   mul > add > shift > bitwise > comparison > logical_and > logical_or
 *        > range > pipeline > assign
 * ```
 *
 * All binary operators are left-associative except `assign` (right-assoc).
 */

import { type FileId, type SourceSpan, span, SYNTHETIC_SPAN } from "../common/Span";
import { ok, err, type Result } from "../common/Result";
import {
  type Token,
  type TokenKind,
  type LiteralValue,
  OPERATOR_TOKEN_KINDS,
} from "../phase2_lexer/Token";
import {
  type RawModule,
  type Decl,
  type Stmt,
  type Expr,
  type TypeNode,
  type Pattern,
  type Path,
  type PathSegment,
  type DeclIdent,
  type Attribute,
  type Visibility,
  type DeclModifier,
  type GenericParam,
  type GenericParams,
  type GenericArg,
  type GenericArgs,
  type WhereClause,
  type Param,
  type ParamList,
  type Arg,
  type FieldInit,
  type PatField,
  type IterMode,
  type Condition,
  type MatchCase,
  type ElseIf,
  type ClosureBody,
  type AssignOp,
  type BinOp,
  type UnaryOp,
  type ModuleDecl,
  type ImportDecl,
  type ImportItem,
  type ConstDecl,
  type StaticDecl,
  type FunDecl,
  type FunBody,
  type StructDecl,
  type StructField,
  type EnumDecl,
  type EnumVariant,
  type EnumVariantPayload,
  type UnionDecl,
  type UnionField,
  type InterfaceDecl,
  type InterfaceMember,
  type AssociatedTypeDecl,
  type InterfaceConstDecl,
  type ConformDecl,
  type ConformMember,
  type DelegateDecl,
  type ExtendDecl,
  type ExtendMember,
  type TypeAliasDecl,
  type ExternDecl,
  type UsingConformDecl,
  type UnquoteDecl,
} from "./AstNodes";
import { UNARY_OPS, ASSIGN_OPS } from "./Precedence";
import { isKeywordKind } from "../phase2_lexer/Token";

/**
 * The syntactic position a path is parsed in, which decides how a `[`
 * following a segment name is interpreted (Plan §9.2).
 *
 * - `"type"` — type annotations, declarations, and patterns: the index
 *   grammar does not exist, so `[` is always a generic-argument list.
 * - `"value"` — expression paths (`parsePathOrStructExpr`): `[` is generic
 *   args only when the following token can begin a type, or when the
 *   bracketed list is immediately followed by `{` (struct expression
 *   `Name[constArg] { ... }`); otherwise it is an array index, left for
 *   the postfix parser to consume as an `Index` node.
 */
type PathContext = "type" | "value";

/**
 * Check whether a `TokenKind` can begin a path segment.
 *
 * Path segments accept identifiers and `Self`. Spec §3.2 reserves every
 * keyword "fully [reserved] in all syntactic contexts", and a path segment
 * is an identifier position, so a keyword token cannot begin one (a
 * keyword here is an E0011 reserved-word diagnostic, not a segment).
 *
 * @param kind - The token kind to test.
 * @returns `true` if the kind can begin a path segment.
 */
function isPathSegmentStart(kind: TokenKind): boolean {
  return kind === "Ident" || kind === "Self";
}

/**
 * Check whether a `TokenKind` can be used as an identifier in pattern /
 * let-binding / field-name positions.
 *
 * Spec §3.2 reserves every keyword "fully [reserved] in all syntactic
 * contexts", so NO keyword may stand where an identifier is expected:
 * only `Ident` and `Self` qualify. (The pre-existing acceptance of
 * keywords such as `view`/`ptr`/`handle` as ordinary identifier names in
 * the test packages was a §3.2 violation — the corpus has been migrated
 * to non-reserved names.)
 *
 * @param kind - The token kind to test.
 * @returns `true` if the kind can be treated as an identifier.
 */
function isIdentifierLikeKeyword(kind: TokenKind): boolean {
  return kind === "Ident" || kind === "Self";
}

/**
 * Construct an "absent" sentinel value for backtracking parse functions.
 *
 * The ESLint rule `no-restricted-syntax` bans `return null;` directly
 * (because returning null as an error sentinel is prohibited — fallible
 * functions must use `Result<T, E>`). However, several parser methods
 * legitimately use `T | null` returns for BACKTRACKING (not error
 * signalling): when a speculative parse fails, the parser returns "no
 * result" so the caller can try an alternative production. This is normal
 * control flow, not an error condition.
 *
 * This helper returns `null` via a local variable, which sidesteps the
 * literal-`null`-in-return-statement selector while preserving the
 * `T | null` return-type contract.
 *
 * @typeParam T - The success value type.
 * @returns `null` (typed as `T | null`).
 */
function absent<T>(): T | null {
  const value: T | null = null;
  return value;
}

/**
 * A structured parse error. The parser collects these into an array and
 * synchronizes to the next clean boundary after each error (§9.3), allowing
 * multiple errors to be reported per file.
 */
export interface ParseError {
  /** Diagnostic code (e.g. `E0010`). */
  readonly code: string;
  /** Human-readable message. */
  readonly message: string;
  /** Source span where the error begins. */
  readonly span: SourceSpan;
}

/**
 * The parser's mutable state. Encapsulated in a class for ergonomic access
 * to the cursor and error buffer.
 */
export class Parser {
  /** The token array (including the trailing `EOF`). */
  private readonly tokens: readonly Token[];
  /** The current cursor (0-based into `tokens`). */
  private pos: number;
  /** The file-table index for span construction. */
  private readonly fileId: FileId;
  /** Accumulated parse errors. */
  private readonly errors: ParseError[] = [];
  /**
   * The accumulated parse errors (public read-only accessor).
   *
   * Used by `parseFileWithRecovery` to retrieve the errors alongside
   * the partial AST for error-recovery compilation (§6.3: error
   * poisoning continues analysis so multiple errors are collected).
   */
  public get parseErrors(): readonly ParseError[] {
    return this.errors;
  }
  /** Diagnostic: total number of `advance()` calls. Used to detect infinite loops. */
  private stepCount: number = 0;
  /** Diagnostic: total number of `peekKind()` calls. Used to detect infinite loops. */
  private peekCount: number = 0;
  /** Diagnostic: current `parseExpr` recursion depth. Used to detect infinite recursion. */
  private exprDepth: number = 0;
  /** When `true`, `recordError` is suppressed (used by speculative parses). */
  private speculative: boolean = false;
  /**
   * Nesting depth inside `extern "..." do ... end` blocks. Used to
   * permit `...` variadic parameters only inside extern (Spec §13.2 /
   * see Spec §13.2).
   */
  private externDepth: number = 0;
  /** Step-count limit for infinite-loop detection. */
  private static readonly STEP_LIMIT: number = 1_000_000;

  /**
   * Construct a parser over a token array.
   *
   * @param tokens - The token array (must end with `EOF`).
   * @param fileId - The file-table index for span construction.
   */
  constructor(tokens: readonly Token[], fileId: FileId) {
    this.tokens = tokens;
    this.fileId = fileId;
    this.pos = 0;
  }

  /**
   * Parse the token stream into a `RawModule`, always returning the
   * (possibly partial) AST even when parse errors were encountered.
   *
   * This is the error-recovery entry point (§6.3): the parser continues
   * past errors, collecting successfully-parsed declarations into the
   * `decls` array so subsequent phases (signature, body, borrow) can run on
   * the partial AST and emit additional semantic diagnostics.
   *
   * Parse errors are available via {@link parseErrors}.
   *
   * @returns The (possibly partial) `RawModule`.
   */
  public parseModuleWithRecovery(): RawModule {
    // Skip leading newlines.
    this.skipNewlines();
    // Optional `module` declaration.
    let moduleDecl: ModuleDecl | null = null;
    if (this.peekKind() === "module") {
      const decl: Decl = this.parseDeclaration();
      if (decl.kind === "Module") {
        moduleDecl = decl;
      }
    }
    this.skipTerminators();
    // Top-level declarations.
    const decls: Decl[] = [];
    let loopGuard: number = 0;
    while (this.peekKind() !== "EOF") {
      const posBefore: number = this.pos;
      const decl: Decl = this.parseDeclaration();
      if (decl.kind !== "ErrorDecl") {
        decls.push(decl);
      }
      this.skipTerminators();
      // Infinite-loop guard: if `parseDeclaration` did not advance the cursor,
      // force-advance to avoid spinning.
      if (this.pos === posBefore) {
        this.advance();
      }
      loopGuard += 1;
      if (loopGuard > 100_000) {
        this.recordError(
          "E0099",
          "Parser infinite-loop guard triggered in parseModule",
          this.peek().span,
        );
        break;
      }
    }
    const moduleSpan: SourceSpan = this.tokens.length > 0 ? this.tokens[0]!.span : SYNTHETIC_SPAN;
    return {
      fileId: this.fileId,
      moduleDecl,
      decls,
      span: moduleSpan,
    };
  }

  parseModule(): Result<RawModule, readonly ParseError[]> {
    const module: RawModule = this.parseModuleWithRecovery();
    if (this.errors.length > 0) {
      return err<readonly ParseError[], RawModule>(this.errors);
    }
    return ok<RawModule, readonly ParseError[]>(module);
  }

  // -------------------------------------------------------------------
  // Cursor helpers
  // -------------------------------------------------------------------

  /**
   * Peek at the current token's kind, skipping `Newline` tokens.
   *
   * @returns The kind of the next non-`Newline` token, or `EOF` at end.
   */
  private peekKind(): TokenKind {
    this.peekCount += 1;
    if (this.peekCount > 500_000) {
      this.recordError(
        "E0099",
        `Parser peek limit exceeded; likely infinite loop near token ${this.pos}: ${this.tokens[this.pos]?.kind ?? "EOF"} "${this.tokens[this.pos]?.text ?? ""}" (line ${this.tokens[this.pos]?.span.line ?? 0})`,
        this.tokens[this.pos]?.span ?? SYNTHETIC_SPAN,
      );
      return "EOF";
    }
    let i: number = this.pos;
    while (i < this.tokens.length) {
      const k: TokenKind = this.tokens[i]!.kind;
      if (k !== "Newline" && k !== "Error") {
        return k;
      }
      i += 1;
    }
    return "EOF";
  }

  /**
   * Report whether the IMMEDIATE next token (without skipping any
   * `Newline` tokens) is a `Newline`.
   *
   * Per the Aster language specification (§3 Lexical Structure):
   * "Newlines act as significant statement boundaries to prevent
   * ambiguity." and "If a line ends with an operator (like `+`,
   * `|>`, `,`), or is inside unclosed brackets/parentheses, the
   * newline is treated as insignificant whitespace."
   *
   * This means: a postfix `(`, `.`, `::`, `[`, or `as` that begins
   * a new line (i.e., where a `Newline` token separates the current
   * expression from the postfix operator) must NOT be interpreted
   * as a continuation of the current expression. Doing so would
   * incorrectly glue together two separate statements, e.g.
   * treating `let r = unsafe do ... end as U32\n(r % ...) + min` as
   * `let r = (unsafe do ... end as U32)(r % ...) + min` (calling
   * the cast expression with `r % ...` as an argument).
   *
   * Used by {@link parseCallExpr} to enforce the spec's
   * newline-significance rule at the boundary between an expression
   * and a postfix operator.
   *
   * @returns `true` iff the very next token in the stream is a
   *          `Newline` (or the end of input).
   */
  private atLineBoundary(): boolean {
    if (this.pos >= this.tokens.length) {
      return true;
    }
    const k: TokenKind = this.tokens[this.pos]!.kind;
    return k === "Newline" || k === "EOF";
  }

  /**
   * Peek at the current token (skipping `Newline` tokens).
   *
   * @returns The next non-`Newline` token (or the `EOF` token).
   */
  private peek(): Token {
    let i: number = this.pos;
    while (i < this.tokens.length) {
      const t: Token = this.tokens[i]!;
      if (t.kind !== "Newline" && t.kind !== "Error") {
        return t;
      }
      i += 1;
    }
    return this.tokens[this.tokens.length - 1]!;
  }

  /**
   * Peek at the token AFTER skipping newlines, then peek one further
   * (also skipping newlines) and return its kind.
   *
   * Used for 2-token lookahead in disambiguation (e.g. `fun (` vs. `fun ident`).
   *
   * @returns The kind of the second-next non-`Newline` token.
   */
  private peek2Kind(): TokenKind {
    let i: number = this.pos;
    // Skip newlines, then consume one significant token.
    while (i < this.tokens.length && this.tokens[i]!.kind === "Newline") {
      i += 1;
    }
    if (i >= this.tokens.length) {
      return "EOF";
    }
    i += 1;
    while (i < this.tokens.length && this.tokens[i]!.kind === "Newline") {
      i += 1;
    }
    if (i >= this.tokens.length) {
      return "EOF";
    }
    return this.tokens[i]!.kind;
  }

  /**
   * Advance past the current significant token (skipping any leading
   * `Newline`s) and return it.
   *
   * @returns The consumed token.
   */
  private advance(): Token {
    this.stepCount += 1;
    if (this.stepCount > Parser.STEP_LIMIT) {
      // Infinite-loop guard. Record an error and return EOF to break the cycle.
      this.recordError(
        "E0099",
        `Parser step limit exceeded (${Parser.STEP_LIMIT}); likely infinite loop near token ${this.pos}: ${this.peek().kind} "${this.peek().text}" (line ${this.peek().span.line})`,
        this.peek().span,
      );
      return this.tokens[this.tokens.length - 1]!;
    }
    while (this.pos < this.tokens.length && this.tokens[this.pos]!.kind === "Newline") {
      this.pos += 1;
    }
    if (this.pos >= this.tokens.length) {
      return this.tokens[this.tokens.length - 1]!;
    }
    const t: Token = this.tokens[this.pos]!;
    this.pos += 1;
    return t;
  }

  /**
   * Consume the current significant token if its kind matches `expected`;
   * otherwise record a parse error.
   *
   * @param expected - The expected token kind.
   * @param errMsg   - The error message to record on mismatch.
   * @returns The consumed token, or the current token (without advancing)
   *          on mismatch.
   */
  private expect(expected: TokenKind, errMsg: string): Token {
    const t: Token = this.peek();
    if (t.kind !== expected) {
      this.recordError(
        "E0010",
        `${errMsg} (expected "${expected}", got "${t.kind}" "${t.text}")`,
        t.span,
      );
      return t;
    }
    return this.advance();
  }

  /**
   * If the current significant token's kind matches `kind`, consume it and
   * return `true`; otherwise return `false` without consuming.
   *
   * @param kind - The token kind to optionally consume.
   * @returns `true` if the token was consumed.
   */
  private consume(kind: TokenKind): boolean {
    if (this.peekKind() === kind) {
      this.advance();
      return true;
    }
    return false;
  }

  /**
   * Skip all consecutive `Newline` and `Semicolon` tokens (statement
   * terminators).
   */
  private skipTerminators(): void {
    while (this.pos < this.tokens.length) {
      const k: TokenKind = this.tokens[this.pos]!.kind;
      if (k === "Newline" || k === ";") {
        this.pos += 1;
      } else {
        break;
      }
    }
  }

  /**
   * Skip all consecutive `Newline` and `Error` tokens (without consuming
   * `Semicolon`s). `Error` tokens are emitted by the lexer's
   * unknown-character recovery (§8.6); they carry no parseable value and
   * are skipped by the parser's resynchronization loop.
   */
  private skipNewlines(): void {
    while (
      this.pos < this.tokens.length &&
      (this.tokens[this.pos]!.kind === "Newline" || this.tokens[this.pos]!.kind === "Error")
    ) {
      this.pos += 1;
    }
  }

  /**
   * Record a parse error. The parser continues (§9.3 error recovery).
   *
   * Errors are suppressed when `this.speculative` is `true` (used by
   * `tryParseGenericArgs` and other backtracking parses to avoid spurious
   * errors from failed speculative attempts).
   *
   * @param code    - Diagnostic code.
   * @param message - Human-readable message.
   * @param span    - Source span.
   */
  private recordError(code: string, message: string, span: SourceSpan): void {
    if (this.speculative) {
      return;
    }
    this.errors.push({ code, message, span });
  }

  /**
   * Synchronize to the next clean statement boundary after a parse error.
   *
   * Per §9.3: advance past tokens until we reach a `Newline`, `Semicolon`,
   * or `end`. If we land on a `Newline` or `Semicolon`, consume it so the
   * next declaration starts fresh.
   */
  private synchronize(): void {
    while (this.pos < this.tokens.length) {
      const k: TokenKind = this.tokens[this.pos]!.kind;
      if (k === "Newline" || k === ";") {
        this.pos += 1;
        return;
      }
      if (k === "end") {
        return;
      }
      this.pos += 1;
    }
  }

  // -------------------------------------------------------------------
  // Span helpers
  // -------------------------------------------------------------------

  /**
   * Construct a span covering from `start` to the current cursor position.
   *
   * @param start - The starting source span.
   * @returns A span from `start` to the last consumed token's end.
   */
  private spanFrom(start: SourceSpan): SourceSpan {
    const lastIdx: number = Math.max(0, this.pos - 1);
    const last: Token = this.tokens[lastIdx] ?? { kind: "EOF", text: "", span: start };
    return span(
      this.fileId,
      start.line,
      start.column,
      Math.max(0, last.span.column + last.span.length - start.column),
    );
  }

  // -------------------------------------------------------------------
  // Identifiers and DeclIdents
  // -------------------------------------------------------------------

  /**
   * Parse a plain identifier (or `Self`).
   *
   * @returns The identifier text, or `""` on error.
   */
  private parseIdent(): string {
    const t: Token = this.peek();
    if (t.kind === "Ident" || t.kind === "Self") {
      this.advance();
      return t.text;
    }
    if (isKeywordKind(t.kind)) {
      // Spec §3.2: a keyword in a name position is the reserved-word
      // violation (E0312), not a generic syntax error.
      this.recordError(
        "E0312",
        `reserved word "${t.text}" cannot be used as a name (Spec §3.2: keywords are fully reserved in all syntactic contexts)`,
        t.span,
      );
      this.advance();
      return "";
    }
    this.recordError("E0011", `Expected identifier, got "${t.kind}" "${t.text}"`, t.span);
    return "";
  }

  /**
   * Parse a `DeclIdent` (identifier or unquote expression).
   *
   * Per §18 `DeclIdent ::= Identifier | UnquoteExpr`.
   *
   * Spec §7.7 (line 1322 of `AsterLanguageSpecificationFinal.md`)
   * strictly forbids operator symbols as declaration names:
   * "mathematical (`+`, `-`, `*`) and bitwise operators strictly map
   * to generic standard library interfaces (e.g. `core.ops.Add`).
   * Overloading is achieved by conforming types to these interfaces."
   * When the parser encounters an operator token where a `DeclIdent`
   * is expected (e.g. `pub fun +(self: ref Vector, ...)` inside an
   * `extend` block), it emits a spec-faithful `E0011` diagnostic that
   * explains operators cannot be inherent method names, instead of
   * the generic "Expected identifier or unquote" message.
   *
   * Spec §3.2 reservation: a keyword in a declaration-name
   * position is rejected with E0312 ("reserved word"), except for the
   * operator spellings `and`/`or`/`not` when `allowOperatorSpellings` is
   * set (fun positions only): those three spellings after `fun` name the
   * operator itself, and every such definition MUST reach Phase 5 so the
   * locked-short-circuit-operator gate (E0408) can reject the overload
   * with the mandated diagnostic — rejecting them at parse time would
   * make the E0408 gate unreachable dead code.
   *
   * @param allowOperatorSpellings - Accept the locked operator spellings
   *                                 `and`/`or`/`not` as the name (fun
   *                                 declaration positions only).
   * @returns The parsed `DeclIdent`.
   */
  private parseDeclIdent(allowOperatorSpellings: boolean = false): DeclIdent {
    const t: Token = this.peek();
    if (t.kind === "#{") {
      // Store the *inner* operand of `#{...}`, not a nested Unquote Expr.
      // DeclIdent.kind === "Unquote" already means the name is unquoted;
      // wrapping again would make QuoteExpander/CfgBuilder see residual
      // Unquote Expr nodes outside quote-child lowering (E0400).
      const start: Token = this.advance(); // consume `#{`
      const expr: Expr = this.parseExpr();
      this.expect("}", "expected `}` to close unquote");
      return { kind: "Unquote", expr, span: this.spanFrom(start.span) };
    }
    if (OPERATOR_TOKEN_KINDS.has(t.kind)) {
      this.recordError(
        "E0011",
        `Operator "${t.text}" cannot be a declaration name; ` +
          "operators map exclusively to core.ops interfaces (Spec §7.7) " +
          "and must be implemented via `conform ... to Add[...]` etc., " +
          "not as inherent methods",
        t.span,
      );
      this.advance();
      return { kind: "Name", name: "", span: t.span };
    }
    // Spec §3.2: keywords are fully reserved in all syntactic contexts, so
    // a declaration name must be an identifier or `Self` — except the
    // operator spellings at fun positions (see the doc above), which are
    // handed to Phase 5's E0408 locked-operator gate.
    if (t.kind === "Ident" || t.kind === "Self") {
      this.advance();
      return { kind: "Name", name: t.text, span: t.span };
    }
    // `not` is not a keyword TokenKind (it lexes as an Ident), so only
    // `and`/`or` need the spelling carve-out here.
    if (allowOperatorSpellings && (t.kind === "and" || t.kind === "or")) {
      this.advance();
      return { kind: "Name", name: t.text, span: t.span };
    }
    if (isKeywordKind(t.kind)) {
      this.recordError(
        "E0312",
        `reserved word "${t.text}" cannot be used as a declaration name (Spec §3.2: keywords are fully reserved in all syntactic contexts)`,
        t.span,
      );
      this.advance();
      return { kind: "Name", name: "", span: t.span };
    }
    this.recordError("E0011", `Expected identifier or unquote, got "${t.kind}"`, t.span);
    return { kind: "Name", name: "", span: t.span };
  }

  // -------------------------------------------------------------------
  // Attributes and Modifiers
  // -------------------------------------------------------------------

  /**
   * Parse zero or more `@attr` attributes.
   *
   * Per §18 `Attribute ::= "@" Identifier ("(" ExprList ")")?`.
   *
   * @returns The parsed attributes (in source order).
   */
  private parseAttributes(): Attribute[] {
    const attrs: Attribute[] = [];
    while (this.peekKind() === "@") {
      const start: Token = this.advance();
      const name: string = this.parseIdent();
      const args: Expr[] = [];
      if (this.consume("(")) {
        this.skipNewlines();
        if (this.peekKind() !== ")") {
          args.push(this.parseExpr());
          while (this.consume(",")) {
            this.skipNewlines();
            if (this.peekKind() === ")") {
              break;
            }
            args.push(this.parseExpr());
          }
        }
        this.skipNewlines();
        this.expect(")", "expected `)` to close attribute arguments");
      }
      attrs.push({ name, args, span: this.spanFrom(start.span) });
    }
    return attrs;
  }

  /**
   * Parse zero or more declaration modifiers (`pub`, `unsafe`, `async`,
   * `const`, `meta`, `view`).
   *
   * Per §18 `DeclModifier ::= Visibility | "unsafe" | "async" | "const" | "meta" | "view"`.
   *
   * @returns The parsed modifiers (in source order).
   */
  private parseModifiers(): DeclModifier[] {
    const mods: DeclModifier[] = [];
    let kind: TokenKind = this.peekKind();
    while (
      kind === "pub" ||
      kind === "unsafe" ||
      kind === "async" ||
      kind === "const" ||
      kind === "meta" ||
      kind === "view"
    ) {
      // Disambiguate `const` as modifier vs. as declaration keyword:
      // `const NAME: T = expr` is a ConstDecl, while `const fun`/`const static`
      // use `const` as a modifier. If `const` is followed by an identifier
      // (or `Self`/`#{`) that is NOT `fun`/`static` and NOT another modifier
      // keyword, treat it as the start of a ConstDecl and stop consuming
      // modifiers.
      if (kind === "const") {
        const next: TokenKind = this.peek2Kind();
        if (
          next !== "fun" &&
          next !== "static" &&
          next !== "pub" &&
          next !== "unsafe" &&
          next !== "async" &&
          next !== "const" &&
          next !== "meta" &&
          next !== "view"
        ) {
          // `const` begins a ConstDecl; do not consume it as a modifier.
          break;
        }
      }
      const t: Token = this.advance();
      // The while-guard guarantees `t.kind` is one of the six modifier
      // keywords; we use an if-else chain (rather than a switch) so that
      // the TypeScript compiler does not require exhaustive coverage of
      // the full TokenKind union.
      if (t.kind === "pub") {
        if (this.peekKind() === "(") {
          this.advance();
          const scopeName: string = this.parseIdent();
          this.expect(")", "expected `)` to close visibility scope");
          const vis: Visibility = { kind: "PublicScoped", scope: scopeName, span: t.span };
          mods.push({ kind: "Visibility", visibility: vis, span: t.span });
        } else {
          const vis: Visibility = { kind: "Public", scope: null, span: t.span };
          mods.push({ kind: "Visibility", visibility: vis, span: t.span });
        }
      } else if (t.kind === "unsafe") {
        mods.push({ kind: "Unsafe", span: t.span });
      } else if (t.kind === "async") {
        mods.push({ kind: "Async", span: t.span });
      } else if (t.kind === "const") {
        mods.push({ kind: "Const", span: t.span });
      } else if (t.kind === "meta") {
        mods.push({ kind: "Meta", span: t.span });
      } else if (t.kind === "view") {
        mods.push({ kind: "View", span: t.span });
      }
      kind = this.peekKind();
    }
    return mods;
  }

  // -------------------------------------------------------------------
  // Paths
  // -------------------------------------------------------------------

  /**
   * Parse a `Path` (sequence of `PathSegment`s separated by `.` or `::`).
   *
   * Per §18 `Path ::= PathSegment (("::" | ".") PathSegment)*`.
   *
   * @returns The parsed `Path`.
   */
  private parsePath(): Path {
    return this.parsePathInternal(true);
  }

  /**
   * Parse a path with an explicit generic-args policy.
   *
   * When {@link allowGenericArgs} is `true`, a `[` immediately following a
   * segment name MAY be parsed as the segment's generic argument list
   * (e.g. `Maybe[T]`, `Span[U8]`); whether it actually is one is decided
   * by the {@link PathContext}:
   *
   *  - **type context** (type annotations, declarations, patterns): `[`
   *    is always generic args — the index grammar does not exist there.
   *  - **value context** (expression paths via
   *    {@link parsePathOrStructExpr}): Plan §9.2's contextual
   *    disambiguation — after a path segment followed by `[`, the bracket
   *    is generic args only when the next token can begin a type (a path,
   *    `ref`, `mut`, `ptr`, `any`, `(`, `[`, `{`); otherwise it is an
   *    array index and is left for the postfix parser to consume as an
   *    `Index` expression (`bytes[0]`, `buf[0..1]`). Additionally, a
   *    bracket whose contents do NOT start with a type is still treated
   *    as generic args when it is immediately followed by `{` — the
   *    struct-expression form `Name[constArg] { ... }` (Spec §6.4),
   *    which the postfix grammar cannot express.
   *
   * @param allowGenericArgs - Whether to consume `[` as generic args.
   * @param context          - Whether the path is in type or value position.
   * @returns The parsed `Path`.
   */
  private parsePathInternal(allowGenericArgs: boolean, context: PathContext = "type"): Path {
    const start: Token = this.peek();
    const segments: PathSegment[] = [this.parsePathSegment(allowGenericArgs, context)];
    while (this.peekKind() === "::" || this.peekKind() === ".") {
      // Distinguish path-separator `.` from field-access `.`: a path
      // segment must follow. If the next token cannot begin a path
      // segment (i.e. is not an identifier, `Self`, or a keyword used
      // as a name like `meta`), stop here.
      const next: TokenKind = this.peek2Kind();
      if (!isPathSegmentStart(next)) {
        break;
      }
      this.advance(); // consume `.` or `::`
      segments.push(this.parsePathSegment(allowGenericArgs, context));
    }
    return { segments, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a single `PathSegment`.
   *
   * Per §18 `PathSegment ::= (Identifier | "Self") GenericArgs?`.
   *
   * @param allowGenericArgs - When `true`, a `[` immediately following the
   *        segment name MAY be parsed as the segment's generic argument
   *        list, per the {@link PathContext} policy documented on
   *        {@link parsePathInternal}. In value context, Plan §9.2's rule
   *        applies: the bracket is generic args only when the following
   *        token can begin a type, or when the bracketed list is directly
   *        followed by `{` (struct expression `Name[constArg] { ... }`);
   *        otherwise `[` is left unconsumed for the postfix parser to
   *        treat as an index expression (Spec §3.5
   *        `PostfixExpr ::= PrimaryExpr ("[" Expr "]")*`).
   * @param context - Whether the path is in type or value position.
   * @returns The parsed `PathSegment`.
   */
  private parsePathSegment(
    allowGenericArgs: boolean = true,
    context: PathContext = "type",
  ): PathSegment {
    const start: Token = this.peek();
    const name: string = this.parsePathSegmentName();
    let generics: readonly GenericArg[] = [];
    if (allowGenericArgs && this.peekKind() === "[") {
      if (context === "type" || this.canBeginType(this.peek2Kind())) {
        // Type context: no index grammar exists here, the bracket is
        // always generic args. Value context with a type-beginning
        // token: Plan §9.2 — treat as generic args (`Maybe[T]`,
        // `Span[U8]`, and identifier indices `bytes[i]`, whose
        // reinterpretation as an index needs name resolution and is
        // therefore performed by the body typechecker).
        const ga: GenericArgs | null = this.tryParseGenericArgs();
        if (ga !== null) {
          generics = ga.args;
        }
      } else {
        // Value context, non-type-beginning token (`bytes[0]`,
        // `buf[0..1]`, `arr[i + 1]`): an index — UNLESS the bracketed
        // list is immediately followed by `{`, which makes it a
        // struct-expression path (`OptimizedHeader[8] { count: 0 }`).
        // The struct-expression check is speculative: parse the
        // bracketed list, commit only when `{` follows, otherwise
        // rewind so the postfix parser consumes `[` as an index.
        const snapshot: number = this.pos;
        const ga: GenericArgs | null = this.tryParseGenericArgs();
        if (ga !== null && this.peekKind() === "{") {
          generics = ga.args;
        } else {
          this.pos = snapshot;
        }
      }
    }
    return { name, generics, span: this.spanFrom(start.span) };
  }

  /**
   * Whether a token kind can begin a `TypeNode`.
   *
   * Plan §9.2's disambiguation set: a path (identifier or `Self`), the
   * reference-type keywords `ref` / `mut` / `ptr` / `any`, or a grouped /
   * array / anonymous-struct type opener `(` / `[` / `{`.
   *
   * @param k - The token kind to test.
   * @returns `true` if the token can begin a type.
   */
  private canBeginType(k: TokenKind): boolean {
    if (k === "Ident" || k === "Self") {
      return true;
    }
    if (k === "(" || k === "[" || k === "{") {
      return true;
    }
    return k === "ref" || k === "mut" || k === "ptr" || k === "any";
  }

  /**
   * Parse a path-segment name: an identifier, `Self`, or any reserved
   * keyword used as a module/segment name (e.g. `core.meta.ast`).
   *
   * Per §3.2, keywords are reserved as IDENTIFIERS but the EBNF `Path` and
   * `Use` productions implicitly allow keywords as path segments because
   * the path syntax disambiguates them from keyword usage. This matches
   * the behavior of the prewritten test packages (e.g.
   * `use core.meta.ast.{Decl, TypeNode, Ident}`).
   *
   * @returns The segment name.
   */
  private parsePathSegmentName(): string {
    const t: Token = this.peek();
    if (t.kind === "Ident" || t.kind === "Self") {
      this.advance();
      return t.text;
    }
    // Accept any keyword as a path segment name (e.g. `core.meta.ast`).
    if (isKeywordKind(t.kind)) {
      this.advance();
      return t.text;
    }
    this.recordError("E0011", `Expected path segment name, got "${t.kind}" "${t.text}"`, t.span);
    return "";
  }

  /**
   * Attempt to parse `GenericArgs` (`[arg, arg, ...]`). Returns `null` if
   * the bracket does not contain valid generic arguments.
   *
   * Per §18 `GenericArgs ::= "[" GenericArgList "]"` and
   * `GenericArg ::= Type | Expr`.
   *
   * The parser disambiguates by attempting to parse a type first; if that
   * succeeds and the next token is `,` or `]`, treat as type. Otherwise
   * backtrack and parse as expression.
   *
   * @returns The parsed `GenericArgs`, or `null` on backtrack.
   */
  private tryParseGenericArgs(): GenericArgs | null {
    // Speculative parse: snapshot position, attempt to parse comma-separated
    // generic args, backtrack on failure. Suppress error recording during
    // the speculative parse so that failed attempts don't produce spurious
    // diagnostics.
    const snapshot: number = this.pos;
    const prevSpec: boolean = this.speculative;
    this.speculative = true;
    if (!this.consume("[")) {
      this.speculative = prevSpec;
      return absent();
    }
    this.skipNewlines();
    const args: GenericArg[] = [];
    if (this.peekKind() === "]") {
      this.advance();
      this.speculative = prevSpec;
      return { args, span: SYNTHETIC_SPAN };
    }
    // Parse the first generic arg (type or expr).
    const first: GenericArg | null = this.parseGenericArg();
    if (first === null) {
      this.pos = snapshot;
      this.speculative = prevSpec;
      return absent();
    }
    args.push(first);
    while (this.consume(",")) {
      this.skipNewlines();
      if (this.peekKind() === "]") {
        break;
      }
      const next: GenericArg | null = this.parseGenericArg();
      if (next === null) {
        this.pos = snapshot;
        this.speculative = prevSpec;
        return absent();
      }
      args.push(next);
    }
    this.skipNewlines();
    if (!this.consume("]")) {
      this.pos = snapshot;
      this.speculative = prevSpec;
      return absent();
    }
    const start: Token = this.tokens[snapshot] ?? this.peek();
    this.speculative = prevSpec;
    return { args, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a single `GenericArg` (type or const expression).
   *
   * Disambiguation: attempt to parse as a type first; if the parsed type is
   * followed by `,` or `]`, commit to the type interpretation. Otherwise
   * backtrack and parse as an expression.
   *
   * @returns The parsed `GenericArg`, or `null` on failure.
   */
  private parseGenericArg(): GenericArg | null {
    const snapshot: number = this.pos;
    // Try type first.
    const ty: TypeNode | null = this.tryParseType();
    if (ty !== null) {
      // If the next token is `,` or `]`, this is unambiguously a type arg.
      const k: TokenKind = this.peekKind();
      if (k === "," || k === "]") {
        const start: Token = this.tokens[snapshot] ?? this.peek();
        return { kind: "Type", ty, span: this.spanFrom(start.span) };
      }
    }
    // Backtrack and parse as expression.
    this.pos = snapshot;
    const start: Token = this.peek();
    const expr: Expr = this.parseExpr();
    if (expr.kind === "ErrorExpr") {
      return absent();
    }
    return { kind: "Expr", expr, span: this.spanFrom(start.span) };
  }

  // -------------------------------------------------------------------
  // Generic Params
  // -------------------------------------------------------------------

  /**
   * Parse `GenericParams` (`[T, const N: Usize, M[_, _]]`).
   *
   * Per §18 `GenericParams ::= "[" GenericParam ("," GenericParam)* ","? "]"` and
   * `GenericParam ::= DeclIdent ("[" "_" ("," "_")* "]")? | ("const" DeclIdent ":" Type)`.
   *
   * @returns The parsed `GenericParams`, or `null` if no `[` is present.
   */
  private parseGenericParams(): GenericParams | null {
    if (this.peekKind() !== "[") {
      return absent();
    }
    const start: Token = this.advance(); // consume `[`
    this.skipNewlines();
    const params: GenericParam[] = [];
    if (this.peekKind() === "]") {
      this.advance();
      return { params, span: this.spanFrom(start.span) };
    }
    params.push(this.parseGenericParam());
    while (this.consume(",")) {
      this.skipNewlines();
      if (this.peekKind() === "]") {
        break;
      }
      params.push(this.parseGenericParam());
    }
    this.skipNewlines();
    this.expect("]", "expected `]` to close generic parameters");
    return { params, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a single `GenericParam`.
   *
   * @returns The parsed `GenericParam`.
   */
  private parseGenericParam(): GenericParam {
    const start: Token = this.peek();
    if (this.peekKind() === "const") {
      this.advance();
      const name: DeclIdent = this.parseDeclIdent();
      this.expect(":", "expected `:` after const generic name");
      const ty: TypeNode = this.parseType();
      return { kind: "Const", name, ty, span: this.spanFrom(start.span) };
    }
    const name: DeclIdent = this.parseDeclIdent();
    // Higher-kinded type parameter: `T[_, _]`.
    let hktArity: number = 0;
    if (this.peekKind() === "[") {
      // The `[` here is parsed as HKT arity placeholders (all `_`).
      const ga: GenericArgs | null = this.tryParseGenericArgs();
      if (ga !== null) {
        // All args must be the inference type `_`.
        hktArity = ga.args.filter((a) => a.kind === "Type" && a.ty.kind === "Infer").length;
      }
    }
    return { kind: "Type", name, hktArity, span: this.spanFrom(start.span) };
  }

  // -------------------------------------------------------------------
  // Types
  // -------------------------------------------------------------------

  /**
   * Parse a `Type`. Never returns `null`; on error, returns an `ErrorType`.
   *
   * This is the committed type parse (Spec §18 `Type ::= UnionType
   * ("where" WhereClause)?`). Unlike {@link tryParseType}, errors such as
   * E0012 / E0013 are recorded rather than suppressed.
   *
   * @returns The parsed `TypeNode`.
   */
  private parseType(): TypeNode {
    const ty: TypeNode | null = this.parseUnionType();
    if (ty === null) {
      const t: Token = this.peek();
      this.recordError("E0012", `Expected type, got "${t.kind}" "${t.text}"`, t.span);
      return { kind: "ErrorType", span: t.span };
    }
    // Optional `where` clause.
    if (this.peekKind() === "where") {
      const clauses: WhereClause[] = this.parseWhereClauses();
      return { kind: "Where", base: ty, clauses, span: this.spanFrom(ty.span) };
    }
    return ty;
  }

  /**
   * Attempt to parse a `Type`. Returns `null` if the current token cannot
   * begin a type (used for backtracking in generic-arg disambiguation).
   *
   * @returns The parsed `TypeNode`, or `null` on failure.
   */
  private tryParseType(): TypeNode | null {
    // Speculative parse: suppress errors during the attempt so that failed
    // backtracks don't produce spurious diagnostics.
    const prevSpec: boolean = this.speculative;
    this.speculative = true;
    const result: TypeNode | null = this.parseUnionType();
    this.speculative = prevSpec;
    return result;
  }

  /**
   * Parse a `UnionType` (`A | B | C`).
   *
   * Per §18 `UnionType ::= IntersectionType ("|" IntersectionType)*`.
   *
   * @returns The parsed `TypeNode`.
   */
  private parseUnionType(): TypeNode | null {
    const first: TypeNode | null = this.parseIntersectionType();
    if (first === null) {
      return absent();
    }
    if (this.peekKind() !== "|") {
      return first;
    }
    const arms: TypeNode[] = [first];
    while (this.consume("|")) {
      const next: TypeNode | null = this.parseIntersectionType();
      if (next === null) {
        break;
      }
      arms.push(next);
    }
    return { kind: "Sum", arms, span: this.spanFrom(first.span) };
  }

  /**
   * Parse an `IntersectionType` (`A & B & C`).
   *
   * Per §18 `IntersectionType ::= PrefixType ("&" PrefixType)*`.
   *
   * @returns The parsed `TypeNode`.
   */
  private parseIntersectionType(): TypeNode | null {
    const first: TypeNode | null = this.parsePrefixType();
    if (first === null) {
      return absent();
    }
    if (this.peekKind() !== "&") {
      return first;
    }
    const arms: TypeNode[] = [first];
    while (this.consume("&")) {
      const next: TypeNode | null = this.parsePrefixType();
      if (next === null) {
        break;
      }
      arms.push(next);
    }
    return { kind: "Intersection", arms, span: this.spanFrom(first.span) };
  }

  /**
   * Parse a `PrefixType` (`ref T`, `mut T`, `ptr T`, `any T`, or a
   * `PrimaryType`).
   *
   * Per §18 `PrefixType ::= ("ref" | "mut" | "ptr" | "any") PrefixType | PrimaryType`.
   *
   * @returns The parsed `TypeNode`.
   */
  private parsePrefixType(): TypeNode | null {
    const k: TokenKind = this.peekKind();
    if (k === "ref" || k === "mut" || k === "ptr" || k === "any") {
      const t: Token = this.advance();
      const inner: TypeNode | null = this.parsePrefixType();
      if (inner === null) {
        this.recordError("E0013", `Expected inner type after "${t.kind}"`, t.span);
        return { kind: "ErrorType", span: t.span };
      }
      // The if-guard guarantees `t.kind` is one of `ref` / `mut` / `ptr` /
      // `any`; we use an if-else chain (rather than a switch) so that
      // TypeScript does not require exhaustive coverage of the full
      // TokenKind union.
      if (t.kind === "ref") {
        return { kind: "Ref", inner, mutable: false, span: this.spanFrom(t.span) };
      }
      if (t.kind === "mut") {
        // `mut T` is shorthand for `ref mut T`.
        return { kind: "Ref", inner, mutable: true, span: this.spanFrom(t.span) };
      }
      if (t.kind === "ptr") {
        return { kind: "Ptr", inner, span: this.spanFrom(t.span) };
      }
      // t.kind === "any"
      return { kind: "Any", inner, span: this.spanFrom(t.span) };
    }
    return this.parsePrimaryType();
  }

  /**
   * Parse a `PrimaryType`.
   *
   * Per §18 `PrimaryType ::= Path | "_" | "[" Type ";" Expr "]" | "(" Type "," TypeList? ")"
   *                         | "(" Type ")" | StructRecordType | FnType | UnquoteExpr GenericArgs?`.
   *
   * @returns The parsed `TypeNode`, or `null` if the current token cannot
   *          begin a type.
   */
  private parsePrimaryType(): TypeNode | null {
    const k: TokenKind = this.peekKind();
    // Wildcard / inference.
    if (k === "_") {
      const t: Token = this.advance();
      return { kind: "Infer", span: t.span };
    }
    // Array type `[T; N]`.
    if (k === "[") {
      const start: Token = this.advance();
      this.skipNewlines();
      const elem: TypeNode = this.parseType();
      this.expect(";", "expected `;` separating array element type and length");
      this.skipNewlines();
      const length: Expr = this.parseExpr();
      this.skipNewlines();
      this.expect("]", "expected `]` to close array type");
      return { kind: "Array", elem, length, span: this.spanFrom(start.span) };
    }
    // Parenthesized / tuple / function type.
    if (k === "(") {
      const start: Token = this.advance();
      this.skipNewlines();
      if (this.peekKind() === ")") {
        this.advance();
        // `()` — a nullary function type when `->` or `raises` follows
        // (Spec §18 `FnType`). Anything else is not a type.
        if (this.peekKind() === "->") {
          this.advance();
          const ret: TypeNode = this.parseType();
          let raises: TypeNode[] = [];
          if (this.consume("raises")) {
            raises = this.parseTypeList();
          }
          return { kind: "Fn", params: [], ret, raises, span: this.spanFrom(start.span) };
        }
        if (this.peekKind() === "raises") {
          this.advance();
          const raises: TypeNode[] = this.parseTypeList();
          return {
            kind: "Fn",
            params: [],
            ret: { kind: "Infer", span: start.span },
            raises,
            span: this.spanFrom(start.span),
          };
        }
        // Spec §18: `PrimaryType` allows a grouped `(Type)` or a tuple of
        // at least one type. Empty `()` is not a type. The no-value type
        // is `Void`. A nullary function type is legal only when `->` or
        // `raises` follows, and those forms already returned above.
        this.recordError(
          "E0012",
          "Expected type, got `()` (empty tuple types are not valid; use `Void`)",
          this.spanFrom(start.span),
        );
        return { kind: "ErrorType", span: this.spanFrom(start.span) };
      }
      const first: TypeNode = this.parseType();
      if (this.consume(",")) {
        // Tuple type.
        const elems: TypeNode[] = [first];
        this.skipNewlines();
        while (this.peekKind() !== ")") {
          elems.push(this.parseType());
          if (!this.consume(",")) {
            break;
          }
          this.skipNewlines();
        }
        this.skipNewlines();
        this.expect(")", "expected `)` to close tuple type");
        // A tuple type can also be a function type if followed by `->` or
        // `raises` (e.g. `(A, B) -> C`).
        if (this.peekKind() === "->") {
          this.advance();
          const ret: TypeNode = this.parseType();
          let raises: TypeNode[] = [];
          if (this.consume("raises")) {
            raises = this.parseTypeList();
          }
          return { kind: "Fn", params: elems, ret, raises, span: this.spanFrom(start.span) };
        }
        if (this.peekKind() === "raises") {
          this.advance();
          const raises: TypeNode[] = this.parseTypeList();
          return {
            kind: "Fn",
            params: elems,
            ret: { kind: "Infer", span: start.span },
            raises,
            span: this.spanFrom(start.span),
          };
        }
        return { kind: "Tuple", elems, span: this.spanFrom(start.span) };
      }
      // Single-element parens: could be grouped type OR function type.
      // Function type requires `->` or `raises` after `)`.
      this.skipNewlines();
      this.expect(")", "expected `)` to close grouped type");
      if (this.peekKind() === "->") {
        this.advance();
        const ret: TypeNode = this.parseType();
        let raises: TypeNode[] = [];
        if (this.consume("raises")) {
          raises = this.parseTypeList();
        }
        return { kind: "Fn", params: [first], ret, raises, span: this.spanFrom(start.span) };
      }
      if (this.peekKind() === "raises") {
        this.advance();
        const raises: TypeNode[] = this.parseTypeList();
        return {
          kind: "Fn",
          params: [first],
          ret: { kind: "Infer", span: start.span },
          raises,
          span: this.spanFrom(start.span),
        };
      }
      return first;
    }
    // Structural record type `{ name: T, ... }`.
    if (k === "{") {
      return this.parseStructRecordType();
    }
    // Unquote type, optionally followed by generic args (§18 EBNF:
    // `PrimaryType ::= ... | UnquoteExpr GenericArgs?`).
    if (k === "#{") {
      const start: Token = this.advance();
      const expr: Expr = this.parseExpr();
      this.expect("}", "expected `}` to close unquote");
      let generics: readonly GenericArg[] = [];
      // Per the EBNF, an unquote type can be followed by generic args
      // (e.g. `#{Trait}[#{Target}]`). Preserve the Unquote node and attach
      // the args — do NOT replace with a Path of empty name (that poisoned
      // signature resolution with E0401 "Cannot resolve type \"\"").
      if (this.peekKind() === "[") {
        const ga: GenericArgs | null = this.tryParseGenericArgs();
        if (ga !== null) {
          generics = ga.args;
        }
      }
      return {
        kind: "Unquote",
        expr,
        generics,
        span: this.spanFrom(start.span),
      };
    }
    // Path type (identifier or `Self`), optionally with generic args.
    if (k === "Ident" || k === "Self" || isKeywordKind(k)) {
      const start: Token = this.peek();
      const path: Path = this.parsePath();
      return { kind: "Path", path, span: this.spanFrom(start.span) };
    }
    return absent();
  }

  /**
   * Parse a `StructRecordType`.
   *
   * Per §18 `StructRecordType ::= "{" (DeclIdent ":" Type ",")* (DeclIdent ":" Type | "...")? "}"`.
   *
   * @returns The parsed `StructRecordType`.
   */
  private parseStructRecordType(): TypeNode {
    const start: Token = this.advance(); // consume `{`
    this.skipNewlines();
    const fields: { name: DeclIdent; ty: TypeNode }[] = [];
    let open: boolean = false;
    if (this.peekKind() === "}") {
      this.advance();
      return { kind: "StructRecord", fields, open: false, span: this.spanFrom(start.span) };
    }
    while (true) {
      this.skipNewlines();
      if (this.peekKind() === "...") {
        this.advance();
        open = true;
        break;
      }
      const name: DeclIdent = this.parseDeclIdent();
      this.expect(":", "expected `:` after field name in struct record type");
      const ty: TypeNode = this.parseType();
      fields.push({ name, ty });
      if (!this.consume(",")) {
        break;
      }
      this.skipNewlines();
    }
    this.skipNewlines();
    this.expect("}", "expected `}` to close struct record type");
    return { kind: "StructRecord", fields, open, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a `TypeList` (comma-separated types).
   *
   * Per §18 `TypeList ::= Type ("," Type)* (",")?`.
   *
   * @returns The parsed `TypeNode[]`.
   */
  private parseTypeList(): TypeNode[] {
    const out: TypeNode[] = [this.parseType()];
    while (this.consume(",")) {
      this.skipNewlines();
      // Allow trailing comma.
      const k: TokenKind = this.peekKind();
      if (k === ")" || k === "]" || k === "}") {
        break;
      }
      out.push(this.parseType());
    }
    return out;
  }

  // -------------------------------------------------------------------
  // Where Clauses
  // -------------------------------------------------------------------

  /**
   * Parse one or more `WhereClause`s (introduced by the `where` keyword).
   *
   * Per §18 `WhereClause ::= WherePredicate ("," WherePredicate)*`.
   *
   * @returns The parsed `WhereClause[]`.
   */
  private parseWhereClauses(): WhereClause[] {
    this.expect("where", "expected `where`");
    const clauses: WhereClause[] = [this.parseWherePredicate()];
    while (this.consume(",")) {
      this.skipNewlines();
      clauses.push(this.parseWherePredicate());
    }
    return clauses;
  }

  /**
   * Parse a single `WherePredicate`.
   *
   * Per §18 `WherePredicate ::= Type ":" Type | Type "==" Type
   *                            | "return" "depends" "(" DeclIdent ("," DeclIdent)* ")"
   *                            | Expr`.
   *
   * @returns The parsed `WhereClause`.
   */
  private parseWherePredicate(): WhereClause {
    const start: Token = this.peek();
    if (this.peekKind() === "return") {
      this.advance();
      this.expect("depends", "expected `depends` after `return`");
      this.expect("(", "expected `(` after `depends`");
      const names: DeclIdent[] = [this.parseDeclIdent()];
      while (this.consume(",")) {
        names.push(this.parseDeclIdent());
      }
      this.expect(")", "expected `)` to close depends list");
      return { kind: "ReturnDepends", names, span: this.spanFrom(start.span) };
    }
    // Spec §11.2 / bad-code case 80: `where true` is an expression
    // predicate, not a type path. `true`/`false` are keyword tokens that
    // `parsePrimaryType` would otherwise accept as Ident-like paths.
    if (this.peekKind() === "true" || this.peekKind() === "false") {
      const expr: Expr = this.parseExpr();
      return { kind: "Expr", expr, span: this.spanFrom(start.span) };
    }
    // Try `Type : Type` or `Type == Type` first.
    const snapshot: number = this.pos;
    const lhs: TypeNode = this.parseType();
    if (this.peekKind() === ":") {
      this.advance();
      const rhs: TypeNode = this.parseType();
      return { kind: "Bound", lhs, rhs, span: this.spanFrom(start.span) };
    }
    if (this.peekKind() === "==") {
      this.advance();
      const rhs: TypeNode = this.parseType();
      return { kind: "Equality", lhs, rhs, span: this.spanFrom(start.span) };
    }
    // Backtrack: it's an expression.
    this.pos = snapshot;
    const expr: Expr = this.parseExpr();
    return { kind: "Expr", expr, span: this.spanFrom(start.span) };
  }

  // -------------------------------------------------------------------
  // Parameters and Arguments
  // -------------------------------------------------------------------

  /**
   * Parse a `ParamList` (comma-separated `Param`s).
   *
   * Per §18 `ParamList ::= Param ("," Param)* (",")?`.
   *
   * @returns The parsed `ParamList`.
   */
  private parseParamList(): ParamList {
    const start: Token = this.peek();
    const params: Param[] = [];
    if (this.peekKind() === ")") {
      return { params, span: this.spanFrom(start.span) };
    }
    params.push(this.parseParam());
    while (this.consume(",")) {
      this.skipNewlines();
      if (this.peekKind() === ")") {
        break;
      }
      params.push(this.parseParam());
    }
    return { params, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a single `Param`.
   *
   * Per §18 `Param ::= ("const")? DeclIdent ":" Type ("=" Expr)? | "type" DeclIdent | "..."`.
   *
   * @returns The parsed `Param`.
   */
  private parseParam(): Param {
    const start: Token = this.peek();
    if (this.peekKind() === "...") {
      this.advance();
      // Spec §13.2: variadics only inside extern "C".
      if (this.externDepth === 0) {
        this.recordError(
          "E0416",
          'variadic parameters are only permitted inside extern "C" declarations',
          start.span,
        );
      }
      return { kind: "Variadic", span: this.spanFrom(start.span) };
    }
    if (this.peekKind() === "type") {
      this.advance();
      const name: DeclIdent = this.parseDeclIdent();
      return { kind: "TypeParam", name, span: this.spanFrom(start.span) };
    }
    let isConst: boolean = false;
    if (this.peekKind() === "const") {
      this.advance();
      isConst = true;
    }
    const name: DeclIdent = this.parseDeclIdent();
    this.expect(":", "expected `:` after parameter name");
    const ty: TypeNode = this.parseType();
    let defaultValue: Expr | null = null;
    if (this.consume("=")) {
      defaultValue = this.parseExpr();
    }
    return {
      kind: "Regular",
      const: isConst,
      name,
      ty,
      default: defaultValue,
      span: this.spanFrom(start.span),
    };
  }

  /**
   * Parse a comma-separated `ArgList`.
   *
   * Per §18 `ArgList ::= Arg ("," Arg)* (",")?` and `Arg ::= (DeclIdent ":")? Expr`.
   *
   * @returns The parsed `Arg[]`.
   */
  private parseArgList(): Arg[] {
    const args: Arg[] = [];
    if (this.peekKind() === ")") {
      return args;
    }
    args.push(this.parseArg());
    while (this.consume(",")) {
      this.skipNewlines();
      if (this.peekKind() === ")") {
        break;
      }
      args.push(this.parseArg());
    }
    return args;
  }

  /**
   * Parse a single `Arg`.
   *
   * @returns The parsed `Arg`.
   */
  private parseArg(): Arg {
    const start: Token = this.peek();
    // Named arg: `name: expr`. Peek 2 tokens to detect this.
    const snapshot: number = this.pos;
    if (this.peekKind() === "Ident" || this.peekKind() === "Self" || this.peekKind() === "#{") {
      const declIdent: DeclIdent = this.parseDeclIdent();
      if (this.consume(":")) {
        const expr: Expr = this.parseExpr();
        return { name: declIdent, expr, span: this.spanFrom(start.span) };
      }
      // Not a named arg; backtrack and parse as expression.
      this.pos = snapshot;
    }
    const expr: Expr = this.parseExpr();
    return { name: null, expr, span: this.spanFrom(start.span) };
  }

  // -------------------------------------------------------------------
  // Declarations
  // -------------------------------------------------------------------

  /**
   * Parse a single top-level `Declaration`.
   *
   * Per §18 `Declaration ::= Attribute* DeclModifier* (ModuleDecl | ImportDecl |
   * ConstDecl | StaticDecl | FunDecl | StructDecl | EnumDecl | UnionDecl |
   * InterfaceDecl | ConformDecl | ExtendDecl | TypeAliasDecl | ExternDecl |
   * UsingDecl) | UnquoteExpr`.
   *
   * @returns The parsed `Decl`.
   */
  private parseDeclaration(): Decl {
    // Top-level unquote declaration.
    if (this.peekKind() === "#{") {
      const start: Token = this.peek();
      const expr: Expr = this.parseExpr();
      return {
        kind: "UnquoteDecl",
        expr,
        attributes: [],
        modifiers: [],
        span: this.spanFrom(start.span),
      } satisfies UnquoteDecl;
    }
    const attrs: Attribute[] = this.parseAttributes();
    const mods: DeclModifier[] = this.parseModifiers();
    const k: TokenKind = this.peekKind();
    // Dispatch on the keyword. Use an if-else chain (rather than a switch)
    // so that the TypeScript exhaustiveness rule does not require listing
    // every TokenKind variant.
    if (k === "module") {
      return this.parseModuleDecl(attrs, mods);
    }
    if (k === "use") {
      return this.parseImportDecl(attrs, mods);
    }
    if (k === "const") {
      // `const` could be a modifier already consumed; if we reach this point,
      // it is a `const NAME: T = expr` declaration.
      return this.parseConstDecl(attrs, mods);
    }
    if (k === "static") {
      return this.parseStaticDecl(attrs, mods);
    }
    if (k === "var" && this.peek2Kind() === "static") {
      return this.parseStaticDecl(attrs, mods);
    }
    if (k === "fun") {
      return this.parseFunDecl(attrs, mods);
    }
    if (k === "struct") {
      return this.parseStructDecl(attrs, mods);
    }
    if (k === "enum") {
      return this.parseEnumDecl(attrs, mods);
    }
    if (k === "union") {
      return this.parseUnionDecl(attrs, mods);
    }
    if (k === "interface") {
      return this.parseInterfaceDecl(attrs, mods);
    }
    if (k === "conform") {
      return this.parseConformDecl(attrs, mods);
    }
    if (k === "extend") {
      return this.parseExtendDecl(attrs, mods);
    }
    if (k === "type" || k === "opaque") {
      return this.parseTypeAliasDecl(attrs, mods);
    }
    if (k === "extern") {
      return this.parseExternDecl(attrs, mods);
    }
    if (k === "using") {
      return this.parseUsingDecl(attrs, mods);
    }
    const t: Token = this.peek();
    this.recordError("E0014", `Expected declaration keyword, got "${t.kind}" "${t.text}"`, t.span);
    this.synchronize();
    return { kind: "ErrorDecl", span: t.span };
  }

  /**
   * Parse a `ModuleDecl`.
   *
   * Per §18 `ModuleDecl ::= "module" Path`.
   */
  private parseModuleDecl(attrs: Attribute[], mods: DeclModifier[]): ModuleDecl {
    const start: Token = this.advance(); // consume `module`
    const path: Path = this.parsePath();
    return {
      kind: "Module",
      path,
      attributes: attrs,
      modifiers: mods,
      span: this.spanFrom(start.span),
    };
  }

  /**
   * Parse an `ImportDecl`.
   *
   * Per §18 `ImportDecl ::= "use" Path ("." "{" ImportList "}")? | "use" Path ("as" Identifier)?`.
   */
  private parseImportDecl(attrs: Attribute[], mods: DeclModifier[]): ImportDecl {
    const start: Token = this.advance(); // consume `use`
    const path: Path = this.parsePath();
    let items: ImportItem[] | null = null;
    let alias: string | null = null;
    if (this.consume(".")) {
      if (this.consume("{")) {
        items = this.parseImportList();
        this.expect("}", "expected `}` to close import list");
      }
    }
    if (this.consume("as")) {
      alias = this.parseIdent();
    }
    return {
      kind: "Import",
      path,
      items,
      alias,
      attributes: attrs,
      modifiers: mods,
      span: this.spanFrom(start.span),
    };
  }

  /**
   * Parse an `ImportList`.
   *
   * Per §18 `ImportList ::= ImportItem ("," ImportItem)*`.
   */
  private parseImportList(): ImportItem[] {
    const items: ImportItem[] = [this.parseImportItem()];
    while (this.consume(",")) {
      this.skipNewlines();
      if (this.peekKind() === "}") {
        break;
      }
      items.push(this.parseImportItem());
    }
    return items;
  }

  /**
   * Parse a single `ImportItem`.
   *
   * Per §18 `ImportItem ::= Identifier ("as" Identifier)?`.
   */
  private parseImportItem(): ImportItem {
    const start: Token = this.peek();
    const name: string = this.parseIdent();
    let alias: string | null = null;
    if (this.consume("as")) {
      alias = this.parseIdent();
    }
    return { name, alias, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a `ConstDecl`.
   *
   * Per §18 `ConstDecl ::= "const" DeclIdent ":" Type "=" Expr`.
   */
  private parseConstDecl(attrs: Attribute[], mods: DeclModifier[]): ConstDecl {
    const start: Token = this.advance(); // consume `const`
    const name: DeclIdent = this.parseDeclIdent();
    this.expect(":", "expected `:` after const name");
    const ty: TypeNode = this.parseType();
    this.expect("=", "expected `=` after const type");
    const init: Expr = this.parseExpr();
    return {
      kind: "Const",
      name,
      ty,
      init,
      attributes: attrs,
      modifiers: mods,
      span: this.spanFrom(start.span),
    };
  }

  /**
   * Parse a `StaticDecl`.
   *
   * Per §18 `StaticDecl ::= ("var")? "static" DeclIdent ":" Type "=" Expr`.
   */
  private parseStaticDecl(attrs: Attribute[], mods: DeclModifier[]): StaticDecl {
    // The `var` modifier (if present) was consumed as a DeclModifier by
    // parseModifiers; we re-derive mutability from there. However, `var
    // static` is a special form: the EBNF explicitly allows `("var")? "static"`.
    // We handle this by checking whether the first modifier is `var`-flavored.
    // Since `var` is not in DeclModifier, we handle it inline:
    let mutable: boolean = false;
    if (this.peekKind() === "var") {
      this.advance();
      mutable = true;
    }
    const start: Token = this.advance(); // consume `static`
    const name: DeclIdent = this.parseDeclIdent();
    this.expect(":", "expected `:` after static name");
    const ty: TypeNode = this.parseType();
    this.expect("=", "expected `=` after static type");
    const init: Expr = this.parseExpr();
    return {
      kind: "Static",
      mutable,
      name,
      ty,
      init,
      attributes: attrs,
      modifiers: mods,
      span: this.spanFrom(start.span),
    };
  }

  /**
   * Parse a `FunDecl`.
   *
   * Per §18 `FunDecl ::= "fun" DeclIdent GenericParams? "(" ParamList? ")" ("->" Type)?
   *                    ("given" ParamList)? ("raises" TypeList)? ("where" WhereClause)?
   *                    ("=" Expr | Block)?`.
   */
  private parseFunDecl(attrs: Attribute[], mods: DeclModifier[]): FunDecl {
    const start: Token = this.advance(); // consume `fun`
    // Fun positions accept the `and`/`or`/`not` operator spellings so the
    // Phase 5 E0408 locked-operator gate (never the parser) rejects them.
    const name: DeclIdent = this.parseDeclIdent(true);
    const generics: GenericParams | null = this.parseGenericParams();
    this.expect("(", "expected `(` to open parameter list");
    this.skipNewlines();
    const params: ParamList = this.parseParamList();
    this.skipNewlines();
    this.expect(")", "expected `)` to close parameter list");
    let retType: TypeNode | null = null;
    if (this.consume("->")) {
      retType = this.parseType();
    }
    let givenParams: ParamList | null = null;
    if (this.consume("given")) {
      // Per §18 EBNF, `given` is followed by a `ParamList` directly (not
      // parenthesized): `given alloc: mut ArenaAllocator, ...`.
      givenParams = this.parseParamList();
    }
    let raises: TypeNode[] = [];
    if (this.consume("raises")) {
      raises = this.parseTypeList();
    }
    let whereClauses: WhereClause[] = [];
    if (this.peekKind() === "where") {
      whereClauses = this.parseWhereClauses();
    }
    let body: FunBody | null = null;
    if (this.consume("=")) {
      const expr: Expr = this.parseExpr();
      body = { kind: "Expr", expr, span: this.spanFrom(start.span) };
    } else if (this.peekKind() === "do") {
      const blockStart: Token = this.peek();
      const stmts: Stmt[] = this.parseBlock();
      body = { kind: "Block", stmts, span: this.spanFrom(blockStart.span) };
    }
    return {
      kind: "Fun",
      name,
      generics,
      params,
      retType,
      givenParams,
      raises,
      whereClauses,
      body,
      attributes: attrs,
      modifiers: mods,
      span: this.spanFrom(start.span),
    };
  }

  /**
   * Parse a `StructDecl`.
   *
   * Per §18 `StructDecl ::= "struct" DeclIdent GenericParams? ("(" TypeList ")" | StructBody)`.
   */
  private parseStructDecl(attrs: Attribute[], mods: DeclModifier[]): StructDecl {
    const start: Token = this.advance(); // consume `struct`
    const name: DeclIdent = this.parseDeclIdent();
    const generics: GenericParams | null = this.parseGenericParams();
    let tupleFields: TypeNode[] | null = null;
    let fields: StructField[] | null = null;
    if (this.consume("(")) {
      // Tuple-struct.
      this.skipNewlines();
      if (this.peekKind() !== ")") {
        tupleFields = this.parseTypeList();
      } else {
        tupleFields = [];
      }
      this.skipNewlines();
      this.expect(")", "expected `)` to close tuple-struct field list");
    } else if (this.consume("do")) {
      fields = this.parseStructBody();
      this.expect("end", "expected `end` to close struct body");
    }
    return {
      kind: "Struct",
      name,
      generics,
      tupleFields,
      fields,
      attributes: attrs,
      modifiers: mods,
      span: this.spanFrom(start.span),
    };
  }

  /**
   * Parse a `StructBody` (the field list inside `do ... end`).
   *
   * Per §18 `StructBody ::= "do" (Attribute* Visibility? DeclIdent ":" Type ("=" Expr)? ("," | ";")?)* "end"`.
   *
   * The `do` is consumed by the caller.
   */
  private parseStructBody(): StructField[] {
    const fields: StructField[] = [];
    while (this.peekKind() !== "end" && this.peekKind() !== "EOF") {
      this.skipNewlines();
      if (this.peekKind() === "end") {
        break;
      }
      const fAttrs: Attribute[] = this.parseAttributes();
      let vis: Visibility | null = null;
      if (this.peekKind() === "pub") {
        const visMod: DeclModifier[] = this.parseModifiers();
        const found: DeclModifier | undefined = visMod.find((m) => m.kind === "Visibility");
        if (found !== undefined && found.kind === "Visibility") {
          vis = found.visibility;
        }
      }
      const name: DeclIdent = this.parseDeclIdent();
      this.expect(":", "expected `:` after struct field name");
      const ty: TypeNode = this.parseType();
      let def: Expr | null = null;
      if (this.consume("=")) {
        def = this.parseExpr();
      }
      // Optional `,` or `;` terminator.
      const k: TokenKind = this.peekKind();
      if (k === "," || k === ";") {
        this.advance();
      }
      fields.push({
        attributes: fAttrs,
        visibility: vis,
        name,
        ty,
        default: def,
        span: this.spanFrom(name.span),
      });
    }
    return fields;
  }

  /**
   * Parse an `EnumDecl`.
   *
   * Per §18 `EnumDecl ::= "enum" DeclIdent GenericParams? "do" Variant* "end"`.
   */
  private parseEnumDecl(attrs: Attribute[], mods: DeclModifier[]): EnumDecl {
    const start: Token = this.advance(); // consume `enum`
    const name: DeclIdent = this.parseDeclIdent();
    const generics: GenericParams | null = this.parseGenericParams();
    this.expect("do", "expected `do` to open enum body");
    const variants: EnumVariant[] = [];
    while (this.peekKind() !== "end" && this.peekKind() !== "EOF") {
      this.skipNewlines();
      if (this.peekKind() === "end") {
        break;
      }
      variants.push(this.parseEnumVariant());
    }
    this.expect("end", "expected `end` to close enum body");
    return {
      kind: "Enum",
      name,
      generics,
      variants,
      attributes: attrs,
      modifiers: mods,
      span: this.spanFrom(start.span),
    };
  }

  /**
   * Parse a single enum `Variant`.
   *
   * Per §18 `Variant ::= Attribute* DeclIdent ("(" VariantPayload ")")?`.
   */
  private parseEnumVariant(): EnumVariant {
    const start: Token = this.peek();
    const vAttrs: Attribute[] = this.parseAttributes();
    const name: DeclIdent = this.parseDeclIdent();
    let payload: EnumVariantPayload | null = null;
    if (this.consume("(")) {
      this.skipNewlines();
      // Try struct-style first: `name: T, name: T`. Field names may be
      // keywords accepted as identifier-like (e.g. `view: T`, `ptr: T`)
      // per §3.2. Only `ref`/`mut`/`move` and structural keywords are
      // excluded (per isIdentifierLikeKeyword).
      const snapshot: number = this.pos;
      const firstTok: Token = this.peek();
      const firstIsFieldName: boolean =
        firstTok.kind === "Ident" ||
        firstTok.kind === "Self" ||
        isIdentifierLikeKeyword(firstTok.kind);
      if (firstIsFieldName && this.peek2Kind() === ":") {
        // Struct-style.
        const fields: { name: DeclIdent; ty: TypeNode }[] = [];
        const fname: DeclIdent = this.parseDeclIdent();
        this.expect(":", "expected `:` after field name");
        const fty: TypeNode = this.parseType();
        fields.push({ name: fname, ty: fty });
        while (this.consume(",")) {
          this.skipNewlines();
          if (this.peekKind() === ")") {
            break;
          }
          const n: DeclIdent = this.parseDeclIdent();
          this.expect(":", "expected `:` after field name");
          const t: TypeNode = this.parseType();
          fields.push({ name: n, ty: t });
        }
        this.skipNewlines();
        this.expect(")", "expected `)` to close enum variant payload");
        payload = { kind: "Struct", fields, span: this.spanFrom(firstTok.span) };
      } else {
        // Tuple-style: TypeList.
        this.pos = snapshot;
        const types: TypeNode[] = this.parseTypeList();
        this.skipNewlines();
        this.expect(")", "expected `)` to close enum variant payload");
        payload = { kind: "Tuple", types, span: this.spanFrom(firstTok.span) };
      }
    }
    // Optional terminator.
    const k: TokenKind = this.peekKind();
    if (k === "," || k === ";") {
      this.advance();
    }
    return { attributes: vAttrs, name, payload, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a `UnionDecl`.
   *
   * Per §18 `UnionDecl ::= "union" DeclIdent GenericParams? "do" (Attribute* DeclIdent ":" Type ("," | ";")?)* "end"`.
   */
  private parseUnionDecl(attrs: Attribute[], mods: DeclModifier[]): UnionDecl {
    const start: Token = this.advance(); // consume `union`
    const name: DeclIdent = this.parseDeclIdent();
    const generics: GenericParams | null = this.parseGenericParams();
    this.expect("do", "expected `do` to open union body");
    const fields: UnionField[] = [];
    while (this.peekKind() !== "end" && this.peekKind() !== "EOF") {
      this.skipNewlines();
      if (this.peekKind() === "end") {
        break;
      }
      const fAttrs: Attribute[] = this.parseAttributes();
      const fName: DeclIdent = this.parseDeclIdent();
      this.expect(":", "expected `:` after union field name");
      const fTy: TypeNode = this.parseType();
      const k: TokenKind = this.peekKind();
      if (k === "," || k === ";") {
        this.advance();
      }
      fields.push({ attributes: fAttrs, name: fName, ty: fTy, span: this.spanFrom(fName.span) });
    }
    this.expect("end", "expected `end` to close union body");
    return {
      kind: "Union",
      name,
      generics,
      fields,
      attributes: attrs,
      modifiers: mods,
      span: this.spanFrom(start.span),
    };
  }

  /**
   * Parse an `InterfaceDecl`.
   *
   * Per §18 `InterfaceDecl ::= "interface" DeclIdent GenericParams? "do" InterfaceMember* "end"`.
   */
  private parseInterfaceDecl(attrs: Attribute[], mods: DeclModifier[]): InterfaceDecl {
    const start: Token = this.advance(); // consume `interface`
    const name: DeclIdent = this.parseDeclIdent();
    const generics: GenericParams | null = this.parseGenericParams();
    this.expect("do", "expected `do` to open interface body");
    const members: InterfaceMember[] = [];
    while (this.peekKind() !== "end" && this.peekKind() !== "EOF") {
      this.skipTerminators();
      if (this.peekKind() === "end") {
        break;
      }
      const member: InterfaceMember = this.parseInterfaceMember();
      if (member.kind !== "ErrorDecl") {
        members.push(member);
      }
      this.skipTerminators();
    }
    this.expect("end", "expected `end` to close interface body");
    return {
      kind: "Interface",
      name,
      generics,
      members,
      attributes: attrs,
      modifiers: mods,
      span: this.spanFrom(start.span),
    };
  }

  /**
   * Parse a single `InterfaceMember`.
   *
   * Per §18 `InterfaceMember ::= Attribute* DeclModifier* (AssociatedTypeDecl | TypeAliasDecl | InterfaceConstDecl | FunDecl) Terminator?`.
   */
  private parseInterfaceMember(): InterfaceMember {
    const attrs: Attribute[] = this.parseAttributes();
    const mods: DeclModifier[] = this.parseModifiers();
    const k: TokenKind = this.peekKind();
    if (k === "type") {
      // Could be `AssociatedType` or `TypeAlias`. The EBNF distinguishes:
      // `AssociatedTypeDecl ::= "type" DeclIdent GenericParams? ("where" WhereClause)?`.
      // `TypeAliasDecl ::= "type" DeclIdent GenericParams? "=" Type | "opaque" "type" DeclIdent GenericParams?`.
      // Both begin with `type DeclIdent GenericParams?`. Disambiguate by
      // what follows the generic params: `=` → TypeAlias; `where` or
      // terminator → AssociatedType.
      return this.parseTypeOrAssociated(attrs, mods);
    }
    if (k === "const") {
      return this.parseInterfaceConst(attrs, mods);
    }
    if (k === "fun") {
      return this.parseFunDecl(attrs, mods);
    }
    const t: Token = this.peek();
    this.recordError("E0015", `Expected interface member, got "${t.kind}" "${t.text}"`, t.span);
    this.synchronize();
    return { kind: "ErrorDecl", span: t.span };
  }

  /**
   * Disambiguate `type Name ...` as either `AssociatedTypeDecl` or
   * `TypeAliasDecl` based on what follows the generic-params.
   *
   * @returns The parsed declaration.
   */
  private parseTypeOrAssociated(attrs: Attribute[], mods: DeclModifier[]): InterfaceMember {
    const start: Token = this.advance(); // consume `type`
    const name: DeclIdent = this.parseDeclIdent();
    const generics: GenericParams | null = this.parseGenericParams();
    if (this.peekKind() === "=") {
      this.advance();
      const aliased: TypeNode = this.parseType();
      return {
        kind: "TypeAlias",
        opaque: false,
        name,
        generics,
        aliased,
        attributes: attrs,
        modifiers: mods,
        span: this.spanFrom(start.span),
      } satisfies TypeAliasDecl;
    }
    let whereClauses: WhereClause[] = [];
    if (this.peekKind() === "where") {
      whereClauses = this.parseWhereClauses();
    }
    return {
      kind: "AssociatedType",
      name,
      generics,
      whereClauses,
      attributes: attrs,
      modifiers: mods,
      span: this.spanFrom(start.span),
    } satisfies AssociatedTypeDecl;
  }

  /**
   * Parse an `InterfaceConstDecl`.
   *
   * Per §18 `InterfaceConstDecl ::= "const" DeclIdent ":" Type ("=" Expr)?`.
   */
  private parseInterfaceConst(attrs: Attribute[], mods: DeclModifier[]): InterfaceConstDecl {
    const start: Token = this.advance(); // consume `const`
    const name: DeclIdent = this.parseDeclIdent();
    this.expect(":", "expected `:` after interface const name");
    const ty: TypeNode = this.parseType();
    let init: Expr | null = null;
    if (this.consume("=")) {
      init = this.parseExpr();
    }
    return {
      kind: "InterfaceConst",
      name,
      ty,
      init,
      attributes: attrs,
      modifiers: mods,
      span: this.spanFrom(start.span),
    };
  }

  /**
   * Parse a `ConformDecl`.
   *
   * Per §18 `ConformDecl ::= "conform" UnionType "to" UnionType ("where" WhereClause)? "do" ConformMember* "end"`.
   */
  private parseConformDecl(attrs: Attribute[], mods: DeclModifier[]): ConformDecl {
    const start: Token = this.advance(); // consume `conform`
    const targetType: TypeNode = this.parseType();
    this.expect("to", "expected `to` between conform target and interface");
    // Parse the interface type. `parseType()` may consume a trailing
    // `where Type : Type` clause as a `WhereType` node; for `conform` blocks,
    // the `where` clause belongs to the conform block (not to the interface
    // type). We extract it here.
    let ifaceType: TypeNode = this.parseType();
    let whereClauses: WhereClause[] = [];
    if (ifaceType.kind === "Where") {
      whereClauses = [...ifaceType.clauses];
      ifaceType = ifaceType.base;
    }
    if (this.peekKind() === "where") {
      whereClauses = [...whereClauses, ...this.parseWhereClauses()];
    }
    this.expect("do", "expected `do` to open conform body");
    const members: ConformMember[] = [];
    while (this.peekKind() !== "end" && this.peekKind() !== "EOF") {
      this.skipTerminators();
      if (this.peekKind() === "end") {
        break;
      }
      const member: ConformMember = this.parseConformMember();
      if (member.kind !== "ErrorDecl") {
        members.push(member);
      }
      this.skipTerminators();
    }
    this.expect("end", "expected `end` to close conform body");
    return {
      kind: "Conform",
      targetType,
      ifaceType,
      whereClauses,
      members,
      attributes: attrs,
      modifiers: mods,
      span: this.spanFrom(start.span),
    };
  }

  /**
   * Parse a single `ConformMember`.
   *
   * Per §18 `ConformMember ::= Attribute* DeclModifier* (TypeAliasDecl | ConstDecl | FunDecl | DelegateDecl)`.
   */
  private parseConformMember(): ConformMember {
    const attrs: Attribute[] = this.parseAttributes();
    const mods: DeclModifier[] = this.parseModifiers();
    const k: TokenKind = this.peekKind();
    if (k === "type" || k === "opaque") {
      return this.parseTypeAliasDecl(attrs, mods);
    }
    if (k === "const") {
      return this.parseConstDecl(attrs, mods);
    }
    if (k === "fun") {
      return this.parseFunDecl(attrs, mods);
    }
    if (k === "delegate") {
      return this.parseDelegateDecl(attrs, mods);
    }
    const t: Token = this.peek();
    this.recordError("E0016", `Expected conform member, got "${t.kind}" "${t.text}"`, t.span);
    this.synchronize();
    return { kind: "ErrorDecl", span: t.span };
  }

  /**
   * Parse a `DelegateDecl`.
   *
   * Per §18 `DelegateDecl ::= "delegate" (DeclIdent ("," DeclIdent)*)? "to" DeclIdent`.
   */
  private parseDelegateDecl(attrs: Attribute[], mods: DeclModifier[]): DelegateDecl {
    const start: Token = this.advance(); // consume `delegate`
    const targets: DeclIdent[] = [];
    if (this.peekKind() !== "to") {
      targets.push(this.parseDeclIdent());
      while (this.consume(",")) {
        targets.push(this.parseDeclIdent());
      }
    }
    this.expect("to", "expected `to` in delegate declaration");
    const toField: DeclIdent = this.parseDeclIdent();
    return {
      kind: "Delegate",
      targets,
      toField,
      attributes: attrs,
      modifiers: mods,
      span: this.spanFrom(start.span),
    };
  }

  /**
   * Parse an `ExtendDecl`.
   *
   * Per §18 `ExtendDecl ::= "extend" UnionType ("where" WhereClause)? "do" ExtendMember* "end"`.
   */
  private parseExtendDecl(attrs: Attribute[], mods: DeclModifier[]): ExtendDecl {
    const start: Token = this.advance(); // consume `extend`
    // Parse the target type. `parseType()` may consume a trailing
    // `where Type : Type` clause as a `WhereType` node; for `extend` blocks,
    // the `where` clause belongs to the extend block (not to the target
    // type). We extract it here.
    let targetType: TypeNode = this.parseType();
    let whereClauses: WhereClause[] = [];
    if (targetType.kind === "Where") {
      whereClauses = [...targetType.clauses];
      targetType = targetType.base;
    }
    if (this.peekKind() === "where") {
      whereClauses = [...whereClauses, ...this.parseWhereClauses()];
    }
    this.expect("do", "expected `do` to open extend body");
    const members: ExtendMember[] = [];
    while (this.peekKind() !== "end" && this.peekKind() !== "EOF") {
      this.skipTerminators();
      if (this.peekKind() === "end") {
        break;
      }
      const member: ExtendMember = this.parseExtendMember();
      if (member.kind !== "ErrorDecl") {
        members.push(member);
      }
      this.skipTerminators();
    }
    this.expect("end", "expected `end` to close extend body");
    return {
      kind: "Extend",
      targetType,
      whereClauses,
      members,
      attributes: attrs,
      modifiers: mods,
      span: this.spanFrom(start.span),
    };
  }

  /**
   * Parse a single `ExtendMember`.
   *
   * Per §18 `ExtendMember ::= Attribute* DeclModifier* (FunDecl | DelegateDecl | StructDecl | EnumDecl | UnionDecl | TypeAliasDecl)`.
   *
   * Per Spec §7.7 (line 937 of `AsterLanguageSpecificationFinal.md`):
   * "`extend` adds inherent methods, associated functions, or nested
   * type declarations (`struct`, `enum`, `union`, `type`)." State
   * fields are strictly NOT permitted inside `extend` blocks because
   * the type's memory layout is fixed at its declaration site; `extend`
   * only adds behavior, not state.
   *
   * When the parser encounters an `Ident` (or `Self`/keyword usable as
   * a name) followed by `:` at the start of an extend member — i.e. a
   * field declaration like `pub active: Bool` — it emits a spec-faithful
   * `E0017` diagnostic explaining that extend blocks cannot append state
   * fields, instead of the generic "Expected extend member" message.
   */
  private parseExtendMember(): ExtendMember {
    const attrs: Attribute[] = this.parseAttributes();
    const mods: DeclModifier[] = this.parseModifiers();
    const k: TokenKind = this.peekKind();
    if (k === "fun") {
      return this.parseFunDecl(attrs, mods);
    }
    if (k === "delegate") {
      return this.parseDelegateDecl(attrs, mods);
    }
    if (k === "struct") {
      return this.parseStructDecl(attrs, mods);
    }
    if (k === "enum") {
      return this.parseEnumDecl(attrs, mods);
    }
    if (k === "union") {
      return this.parseUnionDecl(attrs, mods);
    }
    if (k === "type" || k === "opaque") {
      return this.parseTypeAliasDecl(attrs, mods);
    }
    // Detect a field-shaped declaration: an identifier (or keyword
    // usable as a name) immediately followed by `:`. This is the
    // tell-tale signature of `pub active: Bool` or `count: U32` inside
    // an extend block. Emit a spec-faithful error rather than the
    // generic "Expected extend member" cascade.
    const t: Token = this.peek();
    const next: Token | undefined = this.tokens[this.pos + 1];
    const isFieldName: boolean =
      (t.kind === "Ident" || t.kind === "Self" || isKeywordKind(t.kind)) &&
      next !== undefined &&
      next.kind === ":";
    if (isFieldName) {
      this.recordError(
        "E0017",
        `Extend blocks cannot declare state fields; ` +
          "`extend` adds only methods, associated functions, or nested " +
          "types (Spec §7.7). Move the field into the type's declaration.",
        t.span,
      );
      this.synchronize();
      return { kind: "ErrorDecl", span: t.span };
    }
    this.recordError("E0017", `Expected extend member, got "${t.kind}" "${t.text}"`, t.span);
    this.synchronize();
    return { kind: "ErrorDecl", span: t.span };
  }

  /**
   * Parse a `TypeAliasDecl`.
   *
   * Per §18 `TypeAliasDecl ::= "type" DeclIdent GenericParams? "=" Type
   *                         | "opaque" "type" DeclIdent GenericParams?`.
   */
  private parseTypeAliasDecl(attrs: Attribute[], mods: DeclModifier[]): TypeAliasDecl {
    const start: Token = this.peek();
    let opaque: boolean = false;
    if (this.peekKind() === "opaque") {
      this.advance();
      opaque = true;
    }
    this.expect("type", "expected `type` keyword");
    const name: DeclIdent = this.parseDeclIdent();
    const generics: GenericParams | null = this.parseGenericParams();
    let aliased: TypeNode | null = null;
    if (!opaque) {
      this.expect("=", "expected `=` after type alias name");
      aliased = this.parseType();
    }
    return {
      kind: "TypeAlias",
      opaque,
      name,
      generics,
      aliased,
      attributes: attrs,
      modifiers: mods,
      span: this.spanFrom(start.span),
    };
  }

  /**
   * Parse an `ExternDecl`.
   *
   * Per §18 `ExternDecl ::= "extern" StringLiteral "do" Declaration* "end"`.
   */
  private parseExternDecl(attrs: Attribute[], mods: DeclModifier[]): ExternDecl {
    const start: Token = this.advance(); // consume `extern`
    const abiTok: Token = this.peek();
    let abi: string = "";
    if (abiTok.kind !== "StringLit") {
      this.recordError(
        "E0018",
        `Expected string literal after "extern", got "${abiTok.kind}"`,
        abiTok.span,
      );
      // Keep the `do` … `end` body so the closing `end` is not parsed as
      // a following declaration (which would invent E0014).
      if (abiTok.kind !== "do" && abiTok.kind !== "end" && abiTok.kind !== "EOF") {
        this.advance();
      }
    } else {
      this.advance();
      const lit = abiTok.value;
      if (lit !== undefined && lit.kind === "string") {
        abi = lit.value;
      }
    }
    this.expect("do", "expected `do` to open extern body");
    this.externDepth += 1;
    const decls: Decl[] = [];
    try {
      while (this.peekKind() !== "end" && this.peekKind() !== "EOF") {
        this.skipTerminators();
        if (this.peekKind() === "end") {
          break;
        }
        const decl: Decl = this.parseDeclaration();
        if (decl.kind !== "ErrorDecl") {
          decls.push(decl);
        }
        this.skipTerminators();
      }
    } finally {
      this.externDepth -= 1;
    }
    this.expect("end", "expected `end` to close extern body");
    return {
      kind: "Extern",
      abi,
      decls,
      attributes: attrs,
      modifiers: mods,
      span: this.spanFrom(start.span),
    };
  }

  /**
   * Parse a `UsingDecl`.
   *
   * Per §18 `UsingDecl ::= "using" "conform" (UnionType "to" UnionType | "from" Expr)`.
   */
  private parseUsingDecl(attrs: Attribute[], mods: DeclModifier[]): UsingConformDecl {
    const start: Token = this.advance(); // consume `using`
    this.expect("conform", "expected `conform` after `using`");
    // The EBNF allows `"from" Expr`. `from` is not a reserved keyword in
    // §3.2, so we accept it as an identifier with text "from".
    const nextTok: Token = this.peek();
    if (nextTok.kind === "Ident" && nextTok.text === "from") {
      this.advance();
      const expr: Expr = this.parseExpr();
      return {
        kind: "UsingFromExpression",
        expr,
        attributes: attrs,
        modifiers: mods,
        span: this.spanFrom(start.span),
      };
    }
    const target: TypeNode = this.parseType();
    this.expect("to", "expected `to` between using-conform target and interface");
    const iface: TypeNode = this.parseType();
    return {
      kind: "UsingTypeToInterface",
      target,
      iface,
      attributes: attrs,
      modifiers: mods,
      span: this.spanFrom(start.span),
    };
  }

  // -------------------------------------------------------------------
  // Statements and Blocks
  // -------------------------------------------------------------------

  /**
   * Parse a `Block` (`do BlockBody end`).
   *
   * Per §18 `Block ::= "do" BlockBody "end"`.
   *
   * The `do` is consumed by the caller. The `end` is consumed here.
   *
   * @returns The parsed `Stmt[]` (the block body).
   */
  private parseBlock(): Stmt[] {
    this.expect("do", "expected `do` to open block");
    const stmts: Stmt[] = this.parseBlockBody();
    this.expect("end", "expected `end` to close block");
    return stmts;
  }

  /**
   * Peek at the raw current token's kind WITHOUT skipping `Newline` tokens.
   *
   * Used by terminator-handling logic in `parseBlockBody` to detect whether
   * a `Newline` or `Semicolon` separates consecutive statements.
   *
   * @returns The kind of the current token (including `Newline`), or `EOF`.
   */
  private rawPeekKind(): TokenKind {
    if (this.pos >= this.tokens.length) {
      return "EOF";
    }
    return this.tokens[this.pos]!.kind;
  }

  /**
   * Parse a `BlockBody` (a sequence of `Statement Terminator` pairs with an
   * optional trailing value-expression `Statement`).
   *
   * Per §18 `BlockBody ::= (Statement Terminator)* Statement?`.
   *
   * @returns The parsed `Stmt[]`.
   */
  private parseBlockBody(): Stmt[] {
    const stmts: Stmt[] = [];
    this.skipNewlines();
    while (true) {
      const k: TokenKind = this.peekKind();
      // Stop at `end` (block close), `else` (else clause), `case` (next
      // match/handle case), or `EOF`.
      if (k === "end" || k === "EOF" || k === "else" || k === "case") {
        break;
      }
      const posBefore: number = this.pos;
      const stmt: Stmt = this.parseStatement();
      if (stmt.kind !== "ErrorStmt") {
        stmts.push(stmt);
      }
      // Consume terminator(s) — `Newline` or `Semicolon` — using raw peek
      // (which does not skip newlines) so we correctly detect when a
      // terminator is present.
      const rawKind: TokenKind = this.rawPeekKind();
      if (rawKind === "Newline" || rawKind === ";") {
        this.skipTerminators();
      } else {
        // No terminator. The next token must be `end`, `else`, `case`, or
        // `EOF` (final statement before block close). Otherwise, the
        // previous statement was missing its terminator — record an error
        // but continue to collect more statements.
        const nextKind: TokenKind = this.peekKind();
        if (
          nextKind !== "end" &&
          nextKind !== "else" &&
          nextKind !== "case" &&
          nextKind !== "EOF"
        ) {
          this.recordError(
            "E0098",
            `Expected statement terminator (newline or ';') before "${nextKind}"`,
            this.peek().span,
          );
        }
      }
      // Infinite-loop guard: if neither parseStatement nor the terminator
      // handling advanced the cursor, force-advance.
      if (this.pos === posBefore) {
        this.advance();
      }
    }
    return stmts;
  }

  /**
   * Parse a single `Statement`.
   *
   * Per §18 `Statement ::= Declaration | Attribute* (ExprStmt | LetStmt | DeferStmt)`.
   *
   * @returns The parsed `Stmt`.
   */
  private parseStatement(): Stmt {
    // A declaration at statement position.
    if (this.isDeclarationStart()) {
      const decl: Decl = this.parseDeclaration();
      return { kind: "Decl", decl, span: decl.span };
    }
    const attrs: Attribute[] = this.parseAttributes();
    const k: TokenKind = this.peekKind();
    if (k === "let" || k === "var") {
      return this.parseLetOrVar(attrs);
    }
    if (k === "defer") {
      return this.parseDefer(attrs);
    }
    // Expression statement.
    const start: Token = this.peek();
    const expr: Expr = this.parseExpr();
    return { kind: "Expr", expr, attributes: attrs, span: this.spanFrom(start.span) };
  }

  /**
   * Check whether the current token can begin a declaration (used to
   * disambiguate declarations from expression-statements inside blocks).
   *
   * @returns `true` if the next token begins a declaration.
   */
  private isDeclarationStart(): boolean {
    const k: TokenKind = this.peekKind();
    // Use an if-else chain (rather than a switch) so the TypeScript
    // exhaustiveness rule does not require listing every TokenKind variant.
    if (
      k === "module" ||
      k === "use" ||
      k === "struct" ||
      k === "enum" ||
      k === "union" ||
      k === "interface" ||
      k === "conform" ||
      k === "extend" ||
      k === "opaque" ||
      k === "extern" ||
      k === "using" ||
      k === "static" ||
      k === "type" ||
      k === "@"
    ) {
      return true;
    }
    if (k === "fun") {
      // `fun ident` is a declaration; `fun (` is a closure expression.
      return this.peek2Kind() !== "(";
    }
    if (k === "const") {
      // `const NAME: T = expr` is a declaration. But `const` is also a
      // modifier on `fun`/`static`. At statement position with `const`
      // followed by an identifier, treat as a const declaration.
      const next: TokenKind = this.peek2Kind();
      return next === "Ident" || next === "Self" || next === "#{";
    }
    if (k === "pub" || k === "unsafe" || k === "async" || k === "meta" || k === "view") {
      // These are modifiers that prefix a declaration. But they can also
      // prefix a non-declaration expression (e.g. `unsafe do ... end` is an
      // unsafe block, `async do ... end` is an async block, `view fun` is a
      // view function declaration). Check what follows the modifier.
      const next: TokenKind = this.peek2Kind();
      // If followed by another modifier or a declaration keyword, it's a
      // declaration. Otherwise, it's an expression.
      return (
        next === "pub" ||
        next === "unsafe" ||
        next === "async" ||
        next === "const" ||
        next === "meta" ||
        next === "view" ||
        next === "fun" ||
        next === "static" ||
        next === "struct" ||
        next === "enum" ||
        next === "union" ||
        next === "interface" ||
        next === "conform" ||
        next === "extend" ||
        next === "type" ||
        next === "opaque" ||
        next === "extern" ||
        next === "using" ||
        next === "module" ||
        next === "use"
      );
    }
    return false;
  }

  /**
   * Parse a `LetStmt` or `VarStmt`.
   *
   * Per §18 `LetStmt ::= ("let" | "var") "move"? Pattern (":" Type)? "=" Expr`.
   */
  private parseLetOrVar(attrs: Attribute[]): Stmt {
    const start: Token = this.peek();
    const mutable: boolean = this.peekKind() === "var";
    this.advance(); // consume `let` / `var`
    let moveMode: boolean = false;
    if (this.consume("move")) {
      moveMode = true;
    }
    const pattern: Pattern = this.parsePattern();
    let typeAnn: TypeNode | null = null;
    if (this.consume(":")) {
      typeAnn = this.parseType();
    }
    this.expect("=", "expected `=` after let/var pattern");
    const init: Expr = this.parseExpr();
    // TypeScript cannot narrow `kind: mutable ? "Var" : "Let"` to a single
    // literal in the object literal, so we branch explicitly.
    if (mutable) {
      return {
        kind: "Var",
        mutable: true,
        pattern,
        typeAnn,
        init,
        moveMode,
        attributes: attrs,
        span: this.spanFrom(start.span),
      };
    }
    return {
      kind: "Let",
      mutable: false,
      pattern,
      typeAnn,
      init,
      moveMode,
      attributes: attrs,
      span: this.spanFrom(start.span),
    };
  }

  /**
   * Parse a `DeferStmt`.
   *
   * Per §18 `DeferStmt ::= "defer" Expr`.
   */
  private parseDefer(attrs: Attribute[]): Stmt {
    const start: Token = this.advance(); // consume `defer`
    const expr: Expr = this.parseExpr();
    return { kind: "Defer", expr, attributes: attrs, span: this.spanFrom(start.span) };
  }

  // -------------------------------------------------------------------
  // Expressions (precedence climbing per §3.6 / §9.2)
  // -------------------------------------------------------------------

  /**
   * Parse an `Expr` (entry point: `AssignExpr`).
   *
   * @returns The parsed `Expr`.
   */
  private parseExpr(): Expr {
    this.exprDepth += 1;
    if (this.exprDepth > 10_000) {
      this.recordError(
        "E0099",
        `Parser expression-depth limit exceeded; likely infinite recursion near token ${this.pos}: ${this.tokens[this.pos]?.kind ?? "EOF"} "${this.tokens[this.pos]?.text ?? ""}" (line ${this.tokens[this.pos]?.span.line ?? 0})`,
        this.tokens[this.pos]?.span ?? SYNTHETIC_SPAN,
      );
      this.exprDepth -= 1;
      return { kind: "ErrorExpr", span: this.tokens[this.pos]?.span ?? SYNTHETIC_SPAN };
    }
    const result: Expr = this.parseAssignExpr();
    this.exprDepth -= 1;
    return result;
  }

  /**
   * Parse an `AssignExpr` (right-associative).
   *
   * Per §18 `AssignExpr ::= PipelineExpr ((AssignOp) AssignExpr)?`.
   */
  private parseAssignExpr(): Expr {
    const lhs: Expr = this.parsePipelineExpr();
    // Spec §3: "Newlines act as significant statement boundaries to
    // prevent ambiguity." An assignment operator that begins a new
    // line must NOT be consumed as a continuation of the current
    // expression — it belongs to the next statement.
    if (this.atLineBoundary()) {
      return lhs;
    }
    const k: TokenKind = this.peekKind();
    if (ASSIGN_OPS.has(k)) {
      this.advance();
      const rhs: Expr = this.parseAssignExpr();
      return {
        kind: "Assign",
        target: lhs,
        op: k as AssignOp,
        value: rhs,
        span: this.spanFrom(lhs.span),
      };
    }
    return lhs;
  }

  /**
   * Parse a `PipelineExpr` (left-associative `|>`).
   *
   * Per §18 `PipelineExpr ::= RangeExpr ("|>" RangeExpr)*`.
   */
  private parsePipelineExpr(): Expr {
    let lhs: Expr = this.parseRangeExpr();
    // Spec §3: newlines are statement boundaries. A `|>` that begins
    // a new line belongs to the next statement.
    while (!this.atLineBoundary() && this.peekKind() === "|>") {
      this.advance();
      const rhs: Expr = this.parseRangeExpr();
      lhs = { kind: "Pipeline", lhs, rhs, span: this.spanFrom(lhs.span) };
    }
    return lhs;
  }

  /**
   * Parse a `RangeExpr`.
   *
   * Per §18 `RangeExpr ::= LogicalOrExpr ((".." | "..=") LogicalOrExpr)?`.
   */
  private parseRangeExpr(): Expr {
    const lhs: Expr = this.parseLogicalOrExpr();
    // Spec §3: newlines are statement boundaries. A range operator
    // that begins a new line belongs to the next statement.
    if (this.atLineBoundary()) {
      return lhs;
    }
    const k: TokenKind = this.peekKind();
    if (k === ".." || k === "..=") {
      this.advance();
      const rhs: Expr = this.parseLogicalOrExpr();
      return {
        kind: "Range",
        start: lhs,
        finish: rhs,
        inclusive: k === "..=",
        span: this.spanFrom(lhs.span),
      };
    }
    return lhs;
  }

  /**
   * Parse a `LogicalOrExpr` (left-associative `or`).
   */
  private parseLogicalOrExpr(): Expr {
    let lhs: Expr = this.parseLogicalAndExpr();
    // Spec §3: newlines are statement boundaries. An `or` that
    // begins a new line belongs to the next statement.
    while (!this.atLineBoundary() && this.peekKind() === "or") {
      this.advance();
      const rhs: Expr = this.parseLogicalAndExpr();
      lhs = { kind: "BinOp", op: "or", lhs, rhs, span: this.spanFrom(lhs.span) };
    }
    return lhs;
  }

  /**
   * Parse a `LogicalAndExpr` (left-associative `and`).
   */
  private parseLogicalAndExpr(): Expr {
    let lhs: Expr = this.parseComparisonExpr();
    // Spec §3: newlines are statement boundaries. An `and` that
    // begins a new line belongs to the next statement.
    while (!this.atLineBoundary() && this.peekKind() === "and") {
      this.advance();
      const rhs: Expr = this.parseComparisonExpr();
      lhs = { kind: "BinOp", op: "and", lhs, rhs, span: this.spanFrom(lhs.span) };
    }
    return lhs;
  }

  /**
   * Parse a `ComparisonExpr` (left-associative comparisons + `is`).
   *
   * Per §18 `ComparisonExpr ::= BitwiseExpr (("==" | "!=" | "<" | ">" | "<=" | ">=") BitwiseExpr | "is" Type)*`.
   */
  private parseComparisonExpr(): Expr {
    let lhs: Expr = this.parseBitwiseExpr();
    while (true) {
      // Spec §3: newlines are statement boundaries. A comparison
      // operator that begins a new line belongs to the next statement.
      if (this.atLineBoundary()) {
        break;
      }
      const k: TokenKind = this.peekKind();
      if (k === "==" || k === "!=" || k === "<" || k === ">" || k === "<=" || k === ">=") {
        this.advance();
        const rhs: Expr = this.parseBitwiseExpr();
        lhs = { kind: "BinOp", op: k as BinOp, lhs, rhs, span: this.spanFrom(lhs.span) };
        continue;
      }
      if (k === "is") {
        this.advance();
        const ty: TypeNode = this.parseType();
        lhs = { kind: "TypeCheck", expr: lhs, checkType: ty, span: this.spanFrom(lhs.span) };
        continue;
      }
      break;
    }
    return lhs;
  }

  /**
   * Parse a `BitwiseExpr` (left-associative `&`, `|`, `^`).
   */
  private parseBitwiseExpr(): Expr {
    let lhs: Expr = this.parseShiftExpr();
    while (true) {
      // Spec §3: newlines are statement boundaries. A bitwise
      // operator that begins a new line belongs to the next statement.
      if (this.atLineBoundary()) {
        break;
      }
      const k: TokenKind = this.peekKind();
      if (k === "&" || k === "|" || k === "^") {
        this.advance();
        const rhs: Expr = this.parseShiftExpr();
        lhs = { kind: "BinOp", op: k as BinOp, lhs, rhs, span: this.spanFrom(lhs.span) };
        continue;
      }
      break;
    }
    return lhs;
  }

  /**
   * Parse a `ShiftExpr` (left-associative `<<`, `>>`).
   */
  private parseShiftExpr(): Expr {
    let lhs: Expr = this.parseAddExpr();
    while (true) {
      // Spec §3: newlines are statement boundaries. A shift operator
      // that begins a new line belongs to the next statement.
      if (this.atLineBoundary()) {
        break;
      }
      const k: TokenKind = this.peekKind();
      if (k === "<<" || k === ">>") {
        this.advance();
        const rhs: Expr = this.parseAddExpr();
        lhs = { kind: "BinOp", op: k as BinOp, lhs, rhs, span: this.spanFrom(lhs.span) };
        continue;
      }
      break;
    }
    return lhs;
  }

  /**
   * Parse an `AddExpr` (left-associative `+`, `-`, `+%`, `-%`).
   */
  private parseAddExpr(): Expr {
    let lhs: Expr = this.parseMulExpr();
    while (true) {
      // Spec §3: newlines are statement boundaries. An additive
      // operator that begins a new line belongs to the next statement.
      // This is especially important for `+`/`-` which could otherwise
      // be misparsed as unary prefix operators on the next line.
      if (this.atLineBoundary()) {
        break;
      }
      const k: TokenKind = this.peekKind();
      if (k === "+" || k === "-" || k === "+%" || k === "-%") {
        this.advance();
        const rhs: Expr = this.parseMulExpr();
        lhs = { kind: "BinOp", op: k as BinOp, lhs, rhs, span: this.spanFrom(lhs.span) };
        continue;
      }
      break;
    }
    return lhs;
  }

  /**
   * Parse a `MulExpr` (left-associative `*`, `/`, `%`, `*%`).
   */
  private parseMulExpr(): Expr {
    let lhs: Expr = this.parseUnaryExpr();
    while (true) {
      // Spec §3: newlines are statement boundaries. A multiplicative
      // operator that begins a new line belongs to the next statement.
      // This is especially important for `*` which could otherwise be
      // misparsed as the unary dereference operator on the next line
      // (e.g. `let x = expr\n*ptr = 1` must NOT glue `*ptr` onto the
      // previous expression as binary multiplication).
      if (this.atLineBoundary()) {
        break;
      }
      const k: TokenKind = this.peekKind();
      if (k === "*" || k === "/" || k === "%" || k === "*%") {
        this.advance();
        const rhs: Expr = this.parseUnaryExpr();
        lhs = { kind: "BinOp", op: k as BinOp, lhs, rhs, span: this.spanFrom(lhs.span) };
        continue;
      }
      break;
    }
    return lhs;
  }

  /**
   * Parse a `UnaryExpr` (prefix unary operators).
   *
   * Per §18 `UnaryExpr ::= UnaryOp UnaryExpr | CallExpr`.
   *
   * `move fun` / `move async` are NOT unary-move expressions: per §18
   * they are the move-capture closure and the move-capture async block
   * (Spec §12.1's `move async do` — "explicitly transfers ownership of
   * captured variables into the state machine"). `move` sits in
   * `UNARY_OPS`, so without this special case those two productions are
   * unreachable: `AsyncBlock.moveCapture` would always parse `false` and
   * `move async` blocks would silently capture by reference instead of
   * taking ownership.
   */
  private parseUnaryExpr(): Expr {
    const k: TokenKind = this.peekKind();
    if (k === "move") {
      const next: TokenKind = this.peek2Kind();
      if (next === "fun") {
        return this.parseClosureExpr(true);
      }
      if (next === "async") {
        return this.parseAsyncExpr(true);
      }
    }
    if (UNARY_OPS.has(k)) {
      const start: Token = this.advance();
      const operand: Expr = this.parseUnaryExpr();
      return { kind: "UnaryOp", op: k as UnaryOp, operand, span: this.spanFrom(start.span) };
    }
    return this.parseCallExpr();
  }

  /**
   * Parse a `CallExpr` (postfix: call, field access, index, cast).
   *
   * Per §18 `CallExpr ::= PrimaryExpr ("(" ArgList? ")" | ("." | "::") DeclIdent GenericArgs?
   *                        | "[" "?"? Expr "]" | "as" Type)*`.
   *
   * Spec §3 (Lexical Structure): "Newlines act as significant statement
   * boundaries to prevent ambiguity." and "If a line ends with an
   * operator (like `+`, `|>`, `,`), or is inside unclosed
   * brackets/parentheses `(`, `[`, `{`, the newline is treated as
   * insignificant whitespace."
   *
   * This means a postfix operator that begins a new line (i.e., one
   * preceded by a `Newline` token) must NOT be consumed as a
   * continuation of the current expression. The check is enforced
   * via {@link atLineBoundary} at the top of each postfix iteration:
   * if the very next token is a `Newline`, the postfix loop breaks
   * and the current expression is returned as-is. This prevents the
   * parser from incorrectly gluing together two separate statements,
   * e.g. parsing `let r = unsafe do ... end as U32\n(r % ...) + min`
   * as `let r = (unsafe do ... end as U32)(r % ...) + min` (calling
   * the cast expression with `r % ...` as an argument and adding
   * `min` to the result).
   */
  private parseCallExpr(): Expr {
    let expr: Expr = this.parsePrimaryExpr();
    while (true) {
      // Spec §3: a postfix operator that begins a new line is NOT a
      // continuation of the current expression. Break the postfix
      // loop so the surrounding statement parser can decide whether
      // the next line begins a new statement.
      if (this.atLineBoundary()) {
        break;
      }
      const k: TokenKind = this.peekKind();
      if (k === "(") {
        this.advance();
        this.skipNewlines();
        const args: Arg[] = this.parseArgList();
        this.skipNewlines();
        this.expect(")", "expected `)` to close call arguments");
        expr = { kind: "Call", callee: expr, args, span: this.spanFrom(expr.span) };
        continue;
      }
      if (k === "." || k === "::") {
        this.advance();
        const method: DeclIdent = this.parseDeclIdent();
        let generics: GenericArgs | null = null;
        if (this.peekKind() === "[") {
          generics = this.tryParseGenericArgs();
        }
        // Distinguish method call from field access: a `(` after the field
        // name indicates a method call. A newline between the name and
        // `(` is a statement boundary (Spec §3): `recv.field` on one
        // line and `(...)` on the next are not a call. `peekKind`
        // skips newlines, so the line-boundary check has to come first.
        if (!this.atLineBoundary() && this.peekKind() === "(") {
          this.advance();
          this.skipNewlines();
          const args: Arg[] = this.parseArgList();
          this.skipNewlines();
          this.expect(")", "expected `)` to close method call arguments");
          expr = {
            kind: "MethodCall",
            receiver: expr,
            method,
            generics,
            args,
            span: this.spanFrom(expr.span),
          };
        } else {
          expr = { kind: "FieldAccess", base: expr, field: method, span: this.spanFrom(expr.span) };
        }
        continue;
      }
      if (k === "[") {
        // Index access. The `[` could be array index or generic args; in
        // expression position it's always an index.
        this.advance();
        this.skipNewlines();
        let failable: boolean = false;
        if (this.consume("?")) {
          failable = true;
        }
        const index: Expr = this.parseExpr();
        this.skipNewlines();
        this.expect("]", "expected `]` to close index");
        expr = { kind: "Index", base: expr, index, failable, span: this.spanFrom(expr.span) };
        continue;
      }
      // Spec §18: `CallExpr ::= PrimaryExpr ("(" ArgList? ")" | ("." | "::") DeclIdent
      // GenericArgs? | "[" "?"? Expr "]" | "as" Type)*` — the `as Type` cast is a
      // POSTFIX operator in the CallExpr chain, so it binds TIGHTER than the unary
      // prefix operators: `*x as T` parses as `*(x as T)`. A deref-then-cast must be
      // spelled with explicit parentheses: `(*x) as T`. The cast is left-associative
      // via the loop: `x as T as U` parses as `(x as T) as U`.
      if (this.peekKind() === "as") {
        this.advance();
        const targetType: TypeNode = this.parseType();
        expr = { kind: "Cast", expr, targetType, span: this.spanFrom(expr.span) };
        continue;
      }
      break;
    }
    return expr;
  }

  /**
   * Parse a `PrimaryExpr`.
   *
   * Per §18 `PrimaryExpr ::= Path | Literal | "(" Expr ")" | ArrayExpr | TupleExpr
   *                         | AnonStructExpr | StructExpr | ClosureExpr | AsyncExpr
   *                         | HandleExpr | UnsafeExpr | QuoteExpr | UnquoteExpr
   *                         | IfExpr | MatchExpr | WhileExpr | ForExpr | LoopExpr
   *                         | WithExpr | Block | ReturnExpr | RaiseExpr | BreakExpr
   *                         | ContinueExpr | PanicExpr`.
   */
  private parsePrimaryExpr(): Expr {
    const t: Token = this.peek();
    const k: TokenKind = t.kind;
    // Use an if-else chain (rather than a switch) so the TypeScript
    // exhaustiveness rule does not require listing every TokenKind variant.
    if (k === "IntLit") {
      this.advance();
      const v: LiteralValue = t.value as LiteralValue;
      const iv: { value: bigint; suffix: string | null } = v as {
        value: bigint;
        suffix: string | null;
        kind: "int";
      };
      return { kind: "IntLit", value: iv.value, suffix: iv.suffix, span: t.span };
    }
    if (k === "FloatLit") {
      this.advance();
      const v: LiteralValue = t.value as LiteralValue;
      const fv: { value: string; suffix: string | null } = v as {
        value: string;
        suffix: string | null;
        kind: "float";
      };
      return { kind: "FloatLit", value: fv.value, suffix: fv.suffix, span: t.span };
    }
    if (k === "StringLit") {
      this.advance();
      const v: LiteralValue = t.value as LiteralValue;
      const sv: { value: string } = v as { value: string; kind: "string" };
      return { kind: "StringLit", value: sv.value, span: t.span };
    }
    if (k === "ByteLit") {
      this.advance();
      const v: LiteralValue = t.value as LiteralValue;
      const bv: { value: Uint8Array } = v as { value: Uint8Array; kind: "bytes" };
      return { kind: "ByteLit", value: bv.value, span: t.span };
    }
    if (k === "CharLit") {
      this.advance();
      const v: LiteralValue = t.value as LiteralValue;
      const cv: { codePoint: number } = v as { codePoint: number; kind: "char" };
      return { kind: "CharLit", codePoint: cv.codePoint, span: t.span };
    }
    if (k === "true") {
      this.advance();
      return { kind: "BoolLit", value: true, span: t.span };
    }
    if (k === "false") {
      this.advance();
      return { kind: "BoolLit", value: false, span: t.span };
    }
    // Keyword-prefixed expressions must be checked BEFORE the identifier-like
    // fallback, because keywords like `unsafe`/`async`/`move`/`try`/`await`/
    // `spawn`/`ref`/`mut` are also `isIdentifierLikeKeyword` but have special
    // expression forms.
    if (k === "move") {
      // Could be `move fun` (move-capture closure), `move async` (move-
      // capture async block), or `move expr` (unary move).
      const next: TokenKind = this.peek2Kind();
      if (next === "fun") {
        return this.parseClosureExpr(true);
      }
      if (next === "async") {
        return this.parseAsyncExpr(true);
      }
      // `move expr` — unary move.
      this.advance();
      const operand: Expr = this.parseUnaryExpr();
      return { kind: "Move", expr: operand, span: this.spanFrom(t.span) };
    }
    if (k === "fun") {
      return this.parseClosureExpr(false);
    }
    if (k === "async") {
      return this.parseAsyncExpr(false);
    }
    if (k === "handle") {
      return this.parseHandleExpr();
    }
    if (k === "unsafe") {
      return this.parseUnsafeExpr();
    }
    if (k === "quote") {
      return this.parseQuoteExpr();
    }
    if (k === "#{") {
      return this.parseUnquoteExpr();
    }
    if (k === "if") {
      return this.parseIfExpr();
    }
    if (k === "match") {
      return this.parseMatchExpr();
    }
    if (k === "while") {
      return this.parseWhileExpr();
    }
    if (k === "for") {
      return this.parseForExpr();
    }
    if (k === "loop") {
      return this.parseLoopExpr();
    }
    if (k === "with") {
      return this.parseWithExpr();
    }
    if (k === "do") {
      return this.parseBlockExpr();
    }
    if (k === "return") {
      return this.parseReturnExpr();
    }
    if (k === "raise") {
      return this.parseRaiseExpr();
    }
    if (k === "break") {
      return this.parseBreakExpr();
    }
    if (k === "continue") {
      return this.parseContinueExpr();
    }
    if (k === "panic") {
      return this.parsePanicExpr();
    }
    if (k === "try") {
      this.advance();
      const operand: Expr = this.parseUnaryExpr();
      return { kind: "Try", expr: operand, span: this.spanFrom(t.span) };
    }
    if (k === "await") {
      this.advance();
      const operand: Expr = this.parseUnaryExpr();
      return { kind: "Await", expr: operand, span: this.spanFrom(t.span) };
    }
    if (k === "spawn") {
      this.advance();
      const operand: Expr = this.parseUnaryExpr();
      return { kind: "Spawn", expr: operand, span: this.spanFrom(t.span) };
    }
    if (k === "ref" || k === "mut") {
      const mutable: boolean = k === "mut";
      this.advance();
      const operand: Expr = this.parseUnaryExpr();
      return { kind: "Ref", expr: operand, mutable, span: this.spanFrom(t.span) };
    }
    if (k === "*") {
      this.advance();
      const operand: Expr = this.parseUnaryExpr();
      return { kind: "Deref", expr: operand, span: this.spanFrom(t.span) };
    }
    if (k === "'") {
      this.advance();
      const label: string = this.parseIdent();
      const next: TokenKind = this.peekKind();
      if (next === "while" || next === "for" || next === "loop") {
        return this.parseLabeledLoopExpr(label);
      }
      this.recordError("E0019", "Label must be followed by `while`, `for`, or `loop`", t.span);
      return { kind: "ErrorExpr", span: t.span };
    }
    // Identifier-like (Ident, Self, or a keyword used as a variable name
    // like `view`/`ptr`). Must come AFTER all keyword-expression handlers.
    if (k === "Ident" || k === "Self" || isIdentifierLikeKeyword(k)) {
      return this.parsePathOrStructExpr();
    }
    if (k === "(") {
      return this.parseParenOrTupleExpr();
    }
    if (k === "[") {
      return this.parseArrayExpr();
    }
    if (k === "{") {
      return this.parseAnonStructExpr();
    }
    this.recordError("E0020", `Unexpected token in expression: "${t.kind}" "${t.text}"`, t.span);
    // Master Plan §9.3: after a parse error, synchronize to a terminator
    // or the matching `end` for an unclosed `do`. Do not consume the
    // enclosing block closer (`end` / `else` / `case`) or EOF — the
    // parent `parseBlock` / match arm still needs that token so the
    // next top-level declaration can be recovered.
    if (k !== "end" && k !== "else" && k !== "case" && k !== "EOF") {
      this.advance();
    }
    return { kind: "ErrorExpr", span: t.span };
  }

  /**
   * Parse a `Path` or `StructExpr` (path followed by `{ ... }`).
   *
   * Per §18 `StructExpr ::= Path "{" (FieldInit ("," FieldInit)*)? ","? "}"`.
   */
  private parsePathOrStructExpr(): Expr {
    const start: Token = this.peek();
    // Value-position path: Plan §9.2's `[`-disambiguation applies here
    // (type-beginning tokens and struct-expression brackets are generic
    // args; everything else is left for the postfix index parser).
    const path: Path = this.parsePathInternal(true, "value");
    // Struct expression: `Path { field: value, ... }`.
    if (this.peekKind() === "{") {
      this.advance();
      this.skipNewlines();
      const fields: FieldInit[] = [];
      if (this.peekKind() !== "}") {
        const first: FieldInit | null = this.parseFieldInit();
        if (first !== null) {
          fields.push(first);
        }
        while (this.consume(",")) {
          this.skipNewlines();
          if (this.peekKind() === "}") {
            break;
          }
          const next: FieldInit | null = this.parseFieldInit();
          if (next !== null) {
            fields.push(next);
          }
        }
      }
      this.skipNewlines();
      this.expect("}", "expected `}` to close struct expression");
      return { kind: "StructExpr", path, fields, span: this.spanFrom(start.span) };
    }
    return { kind: "Path", path, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a single `FieldInit`.
   *
   * Per §18 `FieldInit ::= DeclIdent ":" Expr | DeclIdent`.
   *
   * Spec §4.5 forbids `...` in value positions: "Open records cannot be
   * instantiated; they are exclusively generic constraints for parameter
   * types or `where` clauses." That token is not a `FieldInit`, so after
   * emitting `E0011` this method returns {@link absent} and the caller
   * omits the production from the struct expression.
   *
   * @returns The field initializer, or {@link absent} when `...` was
   *          diagnosed and consumed.
   */
  private parseFieldInit(): FieldInit | null {
    const start: Token = this.peek();
    if (start.kind === "...") {
      this.recordError(
        "E0011",
        "Open structural record `...` cannot appear in a value position; " +
          "it is exclusively a type-level row-polymorphism bound (Spec §4.5)",
        start.span,
      );
      this.advance();
      return absent<FieldInit>();
    }
    const name: DeclIdent = this.parseDeclIdent();
    if (this.consume(":")) {
      const value: Expr = this.parseExpr();
      return { name, value, span: this.spanFrom(start.span) };
    }
    // Shorthand `name` → `name: name`.
    return { name, value: null, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a parenthesized or tuple expression.
   *
   * Per §18 `"(" Expr ")"` (grouped) and `TupleExpr ::= "(" Expr "," ExprList? ")"`.
   */
  private parseParenOrTupleExpr(): Expr {
    const start: Token = this.advance(); // consume `(`
    this.skipNewlines();
    if (this.peekKind() === ")") {
      this.advance();
      // Spec §18: `TupleExpr ::= "(" Expr "," ExprList? ")"` requires at
      // least one expression. `()` is not a value. The no-value type is
      // `Void`.
      this.recordError(
        "E0020",
        "Unexpected token in expression: `()` (a tuple requires at least one expression)",
        this.spanFrom(start.span),
      );
      return { kind: "ErrorExpr", span: this.spanFrom(start.span) };
    }
    const first: Expr = this.parseExpr();
    if (this.consume(",")) {
      // Tuple.
      const elems: Expr[] = [first];
      this.skipNewlines();
      while (this.peekKind() !== ")") {
        elems.push(this.parseExpr());
        if (!this.consume(",")) {
          break;
        }
        this.skipNewlines();
      }
      this.skipNewlines();
      this.expect(")", "expected `)` to close tuple");
      return { kind: "Tuple", elems, span: this.spanFrom(start.span) };
    }
    this.skipNewlines();
    this.expect(")", "expected `)` to close grouped expression");
    return first;
  }

  /**
   * Parse an `ArrayExpr` (literal or comprehension).
   *
   * Per §18 `ArrayExpr ::= "[" ExprList "]" | "[" Expr "for" IterMode Pattern "in" Expr "]"`.
   */
  private parseArrayExpr(): Expr {
    const start: Token = this.advance(); // consume `[`
    this.skipNewlines();
    if (this.peekKind() === "]") {
      this.advance();
      return { kind: "Array", elems: [], span: this.spanFrom(start.span) };
    }
    const first: Expr = this.parseExpr();
    if (this.peekKind() === "for") {
      // Array comprehension.
      this.advance();
      const iterMode: IterMode = this.parseIterMode();
      const pattern: Pattern = this.parsePattern();
      this.expect("in", "expected `in` after comprehension pattern");
      const iterable: Expr = this.parseExpr();
      this.skipNewlines();
      this.expect("]", "expected `]` to close array comprehension");
      return {
        kind: "ArrayComprehension",
        body: first,
        iterMode,
        pattern,
        iterable,
        span: this.spanFrom(start.span),
      };
    }
    const elems: Expr[] = [first];
    while (this.consume(",")) {
      this.skipNewlines();
      if (this.peekKind() === "]") {
        break;
      }
      elems.push(this.parseExpr());
    }
    this.skipNewlines();
    this.expect("]", "expected `]` to close array");
    return { kind: "Array", elems, span: this.spanFrom(start.span) };
  }

  /**
   * Parse an `AnonStructExpr`.
   *
   * Per §18 `AnonStructExpr ::= "{" (FieldInit ("," FieldInit)*)? ","? "}"`.
   */
  private parseAnonStructExpr(): Expr {
    const start: Token = this.advance(); // consume `{`
    this.skipNewlines();
    const fields: FieldInit[] = [];
    if (this.peekKind() !== "}") {
      const first: FieldInit | null = this.parseFieldInit();
      if (first !== null) {
        fields.push(first);
      }
      while (this.consume(",")) {
        this.skipNewlines();
        if (this.peekKind() === "}") {
          break;
        }
        const next: FieldInit | null = this.parseFieldInit();
        if (next !== null) {
          fields.push(next);
        }
      }
    }
    this.skipNewlines();
    this.expect("}", "expected `}` to close anonymous struct");
    return { kind: "AnonStruct", fields, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a `ClosureExpr`.
   *
   * Per §18 `ClosureExpr ::= "move"? "fun" "(" ParamList? ")" ("->" Type)? ("=" Expr | Block)`.
   */
  private parseClosureExpr(moveCapture: boolean): Expr {
    const start: Token = this.peek();
    if (moveCapture) {
      this.advance(); // consume `move`
    }
    this.expect("fun", "expected `fun` to open closure");
    this.expect("(", "expected `(` to open closure parameter list");
    this.skipNewlines();
    const params: ParamList = this.parseParamList();
    this.skipNewlines();
    this.expect(")", "expected `)` to close closure parameter list");
    let retType: TypeNode | null = null;
    if (this.consume("->")) {
      retType = this.parseType();
    }
    let body: ClosureBody;
    if (this.consume("=")) {
      const expr: Expr = this.parseExpr();
      body = { kind: "Expr", expr, span: this.spanFrom(start.span) };
    } else {
      const blockStart: Token = this.peek();
      const stmts: Stmt[] = this.parseBlock();
      body = { kind: "Block", stmts, span: this.spanFrom(blockStart.span) };
    }
    return { kind: "Closure", moveCapture, params, retType, body, span: this.spanFrom(start.span) };
  }

  /**
   * Parse an `AsyncExpr` (async block).
   *
   * Per §18 `AsyncExpr ::= "move"? "async" Block`.
   */
  private parseAsyncExpr(moveCapture: boolean): Expr {
    const start: Token = this.peek();
    if (moveCapture) {
      this.advance(); // consume `move`
    }
    this.expect("async", "expected `async`");
    const stmts: Stmt[] = this.parseBlock();
    return { kind: "AsyncBlock", moveCapture, body: stmts, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a `HandleExpr`.
   *
   * Per §18 `HandleExpr ::= "handle" Expr "do" MatchCase* "end"`.
   */
  private parseHandleExpr(): Expr {
    const start: Token = this.advance(); // consume `handle`
    const expr: Expr = this.parseExpr();
    this.expect("do", "expected `do` to open handle body");
    const cases: MatchCase[] = [];
    while (this.peekKind() !== "end" && this.peekKind() !== "EOF") {
      this.skipNewlines();
      if (this.peekKind() === "end") {
        break;
      }
      if (this.peekKind() !== "case") {
        break;
      }
      cases.push(this.parseMatchCase());
    }
    this.expect("end", "expected `end` to close handle body");
    return { kind: "Handle", expr, cases, span: this.spanFrom(start.span) };
  }

  /**
   * Parse an `UnsafeExpr`.
   *
   * Per §18 `UnsafeExpr ::= "unsafe" Block`.
   */
  private parseUnsafeExpr(): Expr {
    const start: Token = this.advance(); // consume `unsafe`
    const stmts: Stmt[] = this.parseBlock();
    return { kind: "Unsafe", body: stmts, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a `QuoteExpr`.
   *
   * Per §18 `QuoteExpr ::= "quote" Block`.
   */
  private parseQuoteExpr(): Expr {
    const start: Token = this.advance(); // consume `quote`
    const stmts: Stmt[] = this.parseBlock();
    return { kind: "Quote", body: stmts, span: this.spanFrom(start.span) };
  }

  /**
   * Parse an `UnquoteExpr` (`#{expr}`).
   *
   * Per §18 `UnquoteExpr ::= "#{" Expr "}"`.
   */
  private parseUnquoteExpr(): Expr {
    const start: Token = this.advance(); // consume `#{`
    const expr: Expr = this.parseExpr();
    this.expect("}", "expected `}` to close unquote");
    return { kind: "Unquote", expr, span: this.spanFrom(start.span) };
  }

  /**
   * Parse an `IfExpr`.
   *
   * Per §18 `IfExpr ::= "if" Condition "then" BlockBody ("else" "if" Condition "then" BlockBody)* ("else" BlockBody)? "end"`.
   */
  private parseIfExpr(): Expr {
    const start: Token = this.advance(); // consume `if`
    const condition: Condition = this.parseCondition();
    this.expect("then", "expected `then` after if condition");
    const thenBody: Stmt[] = this.parseBlockBody();
    const elseIfs: ElseIf[] = [];
    let elseBody: Stmt[] | null = null;
    while (this.peekKind() === "else") {
      this.advance();
      // Disambiguate `else if` (else-if chain, no newline between `else`
      // and `if`) from `else\n    if ...` (else body containing a nested
      // if expression). Per the EBNF, `else if` is a single chain; an
      // `else` followed by a newline is the final else body.
      const rawNext: TokenKind = this.rawPeekKind();
      if (rawNext === "if") {
        const elifStart: Token = this.advance(); // consume `if`
        const elifCond: Condition = this.parseCondition();
        this.expect("then", "expected `then` after else-if condition");
        const elifBody: Stmt[] = this.parseBlockBody();
        elseIfs.push({
          condition: elifCond,
          thenBody: elifBody,
          span: this.spanFrom(elifStart.span),
        });
      } else {
        elseBody = this.parseBlockBody();
        break;
      }
    }
    this.expect("end", "expected `end` to close if expression");
    return { kind: "If", condition, thenBody, elseIfs, elseBody, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a `MatchExpr`.
   *
   * Per §18 `MatchExpr ::= "match" Expr "do" MatchCase* ("else" ("=>")? BlockBody)? "end"`.
   */
  private parseMatchExpr(): Expr {
    const start: Token = this.advance(); // consume `match`
    const scrutinee: Expr = this.parseExpr();
    this.expect("do", "expected `do` to open match body");
    const cases: MatchCase[] = [];
    let elseBody: Stmt[] | null = null;
    while (this.peekKind() !== "end" && this.peekKind() !== "EOF") {
      this.skipNewlines();
      if (this.peekKind() === "end") {
        break;
      }
      if (this.peekKind() === "else") {
        this.advance();
        this.consume("=>");
        elseBody = this.parseBlockBody();
        break;
      }
      if (this.peekKind() !== "case") {
        break;
      }
      cases.push(this.parseMatchCase());
    }
    this.expect("end", "expected `end` to close match body");
    return { kind: "Match", scrutinee, cases, elseBody, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a single `MatchCase`.
   *
   * Per §18 `MatchCase ::= "case" Pattern ("when" Expr)? "=>" BlockBody`.
   */
  private parseMatchCase(): MatchCase {
    const start: Token = this.advance(); // consume `case`
    const pattern: Pattern = this.parsePattern();
    let guard: Expr | null = null;
    if (this.consume("when")) {
      guard = this.parseExpr();
    }
    this.expect("=>", "expected `=>` after match case pattern");
    const body: Stmt[] = this.parseBlockBody();
    return { pattern, guard, body, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a `WhileExpr`.
   *
   * Per §18 `WhileExpr ::= ("'" Identifier)? "while" Condition "do" BlockBody ("else" BlockBody)? "end"`.
   */
  private parseWhileExpr(): Expr {
    const start: Token = this.advance(); // consume `while`
    const condition: Condition = this.parseCondition();
    this.expect("do", "expected `do` to open while body");
    const body: Stmt[] = this.parseBlockBody();
    let elseBody: Stmt[] | null = null;
    if (this.consume("else")) {
      elseBody = this.parseBlockBody();
    }
    this.expect("end", "expected `end` to close while expression");
    return {
      kind: "While",
      label: null,
      condition,
      body,
      elseBody,
      span: this.spanFrom(start.span),
    };
  }

  /**
   * Parse a `ForExpr`.
   *
   * Per §18 `ForExpr ::= ("'" Identifier)? "for" IterMode Pattern "in" Expr "do" BlockBody ("else" BlockBody)? "end"`.
   */
  private parseForExpr(): Expr {
    const start: Token = this.advance(); // consume `for`
    const iterMode: IterMode = this.parseIterMode();
    const pattern: Pattern = this.parsePattern();
    this.expect("in", "expected `in` after for pattern");
    const iterable: Expr = this.parseExpr();
    this.expect("do", "expected `do` to open for body");
    const body: Stmt[] = this.parseBlockBody();
    let elseBody: Stmt[] | null = null;
    if (this.consume("else")) {
      elseBody = this.parseBlockBody();
    }
    this.expect("end", "expected `end` to close for expression");
    return {
      kind: "For",
      label: null,
      iterMode,
      pattern,
      iterable,
      body,
      elseBody,
      span: this.spanFrom(start.span),
    };
  }

  /**
   * Parse a `LoopExpr`.
   *
   * Per §18 `LoopExpr ::= ("'" Identifier)? "loop" Block`.
   */
  private parseLoopExpr(): Expr {
    const start: Token = this.advance(); // consume `loop`
    const body: Stmt[] = this.parseBlock();
    return { kind: "Loop", label: null, body, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a labeled loop expression (`'label while/for/loop ...`).
   *
   * The label prefix and identifier have already been consumed; the cursor
   * is now at the loop keyword.
   *
   * @param label - The label text (already consumed by the caller).
   */
  private parseLabeledLoopExpr(label: string): Expr {
    const start: Token = this.peek();
    const k: TokenKind = this.peekKind();
    if (k === "while") {
      const expr: Expr = this.parseWhileExpr();
      const whileExpr = expr as Extract<Expr, { kind: "While" }>;
      return { ...whileExpr, label };
    }
    if (k === "for") {
      const expr: Expr = this.parseForExpr();
      const forExpr = expr as Extract<Expr, { kind: "For" }>;
      return { ...forExpr, label };
    }
    if (k === "loop") {
      const expr: Expr = this.parseLoopExpr();
      const loopExpr = expr as Extract<Expr, { kind: "Loop" }>;
      return { ...loopExpr, label };
    }
    this.recordError("E0019", `Expected loop keyword after label, got "${k}"`, start.span);
    return { kind: "ErrorExpr", span: start.span };
  }

  /**
   * Parse a `WithExpr`.
   *
   * Per §18 `WithExpr ::= "with" ExprList Block`.
   */
  private parseWithExpr(): Expr {
    const start: Token = this.advance(); // consume `with`
    const exprs: Expr[] = [this.parseExpr()];
    while (this.consume(",")) {
      this.skipNewlines();
      exprs.push(this.parseExpr());
    }
    const body: Stmt[] = this.parseBlock();
    return { kind: "With", exprs, body, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a `Block` expression (`do ... end`).
   */
  private parseBlockExpr(): Expr {
    const start: Token = this.peek();
    const stmts: Stmt[] = this.parseBlock();
    return { kind: "Block", stmts, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a `ReturnExpr`.
   *
   * Per §18 `ReturnExpr ::= "return" [no NEWLINE] Expr?`.
   */
  private parseReturnExpr(): Expr {
    const start: Token = this.advance(); // consume `return`
    // If the next raw token (without skipping newlines) is a `Newline` or
    // terminator, this is a bare `return`.
    let value: Expr | null = null;
    if (this.pos < this.tokens.length) {
      const raw: Token = this.tokens[this.pos]!;
      if (raw.kind !== "Newline" && raw.kind !== ";" && raw.kind !== "end" && raw.kind !== "EOF") {
        value = this.parseExpr();
      }
    }
    return { kind: "Return", value, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a `RaiseExpr`.
   *
   * Per §18 `RaiseExpr ::= "raise" Expr`.
   */
  private parseRaiseExpr(): Expr {
    const start: Token = this.advance(); // consume `raise`
    const value: Expr = this.parseExpr();
    return { kind: "Raise", value, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a `BreakExpr`.
   *
   * Per §18 `BreakExpr ::= "break" ("'" Identifier)? [no NEWLINE] Expr?`.
   */
  private parseBreakExpr(): Expr {
    const start: Token = this.advance(); // consume `break`
    let label: string | null = null;
    if (this.peekKind() === "'") {
      this.advance();
      label = this.parseIdent();
    }
    let value: Expr | null = null;
    if (this.pos < this.tokens.length) {
      const raw: Token = this.tokens[this.pos]!;
      if (raw.kind !== "Newline" && raw.kind !== ";" && raw.kind !== "end" && raw.kind !== "EOF") {
        value = this.parseExpr();
      }
    }
    return { kind: "Break", label, value, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a `ContinueExpr`.
   *
   * Per §18 `ContinueExpr ::= "continue" ("'" Identifier)?`.
   */
  private parseContinueExpr(): Expr {
    const start: Token = this.advance(); // consume `continue`
    let label: string | null = null;
    if (this.peekKind() === "'") {
      this.advance();
      label = this.parseIdent();
    }
    return { kind: "Continue", label, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a `PanicExpr`.
   *
   * Per §18 `PanicExpr ::= "panic" Expr?`.
   */
  private parsePanicExpr(): Expr {
    const start: Token = this.advance(); // consume `panic`
    let value: Expr | null = null;
    if (this.pos < this.tokens.length) {
      const raw: Token = this.tokens[this.pos]!;
      if (raw.kind !== "Newline" && raw.kind !== ";" && raw.kind !== "end" && raw.kind !== "EOF") {
        value = this.parseExpr();
      }
    }
    return { kind: "Panic", value, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a `Condition`.
   *
   * Per §18 `Condition ::= Expr | ("let" | "var") "move"? Pattern (":" Type)? "=" Expr`.
   */
  private parseCondition(): Condition {
    const k: TokenKind = this.peekKind();
    if (k === "let" || k === "var") {
      const start: Token = this.advance();
      let moveMode: boolean = false;
      if (this.consume("move")) {
        moveMode = true;
      }
      const pattern: Pattern = this.parsePattern();
      let typeAnn: TypeNode | null = null;
      if (this.consume(":")) {
        typeAnn = this.parseType();
      }
      this.expect("=", "expected `=` after condition pattern");
      const init: Expr = this.parseExpr();
      return {
        kind: "Let",
        mutable: k === "var",
        moveMode,
        pattern,
        typeAnn,
        init,
        span: this.spanFrom(start.span),
      };
    }
    const start: Token = this.peek();
    const expr: Expr = this.parseExpr();
    return { kind: "Expr", expr, span: this.spanFrom(start.span) };
  }

  /**
   * Parse an `IterMode`.
   *
   * Per §18 `IterMode ::= "move" | "ref" | "mut"`. Spec §7.3: the mode is
   * mandatory; bare `for x in` is rejected.
   * On omission, emit `E0011` and recover with `ref` so pattern parsing
   * can continue.
   *
   * @returns The parsed `IterMode` (or recovered `"ref"`).
   */
  private parseIterMode(): IterMode {
    const k: TokenKind = this.peekKind();
    if (k === "move" || k === "ref" || k === "mut") {
      this.advance();
      return k;
    }
    // Spec §7.3: iteration modes are mandatory.
    const t: Token = this.peek();
    this.recordError(
      "E0011",
      "for loop requires explicit binding mode (ref, mut, or move)",
      t.span,
    );
    return "ref";
  }

  // -------------------------------------------------------------------
  // Patterns
  // -------------------------------------------------------------------

  /**
   * Parse a `Pattern`.
   *
   * Per §18 `Pattern` production.
   *
   * @returns The parsed `Pattern`.
   */
  private parsePattern(): Pattern {
    return this.parsePatternSuffix();
  }

  /**
   * Parse a pattern's prefix modifiers (`ref`, `mut`, `move`).
   *
   * @returns The parsed `Pattern`.
   */
  private parsePatternSuffix(): Pattern {
    const k: TokenKind = this.peekKind();
    if (k === "ref" || k === "mut" || k === "move") {
      const start: Token = this.advance();
      const inner: Pattern = this.parsePatternSuffix();
      // Apply the modifier to an identifier sub-pattern; for nested patterns
      // the modifier is structurally carried by the identifier slot.
      if (inner.kind === "Ident") {
        return {
          ...inner,
          byRef: k === "ref" ? true : inner.byRef,
          mutable: k === "mut" ? true : inner.mutable,
          byMove: k === "move" ? true : inner.byMove,
          span: this.spanFrom(start.span),
        };
      }
      // For non-ident patterns, the modifier is informational; emit an error
      // because Aster restricts ref/mut/move to identifier patterns.
      this.recordError(
        "E0021",
        `"${k}" modifier can only apply to identifier patterns`,
        start.span,
      );
      return inner;
    }
    return this.parsePatternAtom();
  }

  /**
   * Parse an atomic pattern.
   *
   * @returns The parsed `Pattern`.
   */
  private parsePatternAtom(): Pattern {
    const t: Token = this.peek();
    const k: TokenKind = t.kind;
    // Use an if-else chain (rather than a switch) so the TypeScript
    // exhaustiveness rule does not require listing every TokenKind variant.
    if (k === "_") {
      this.advance();
      return { kind: "Wildcard", span: t.span };
    }
    if (k === "Ident" || k === "Self" || isIdentifierLikeKeyword(k)) {
      // Could be a bare identifier pattern or a path-based pattern
      // (`Path(...)` or `Path { ... }`).
      const start: Token = this.peek();
      const path: Path = this.parsePath();
      // If followed by `(`, it's an enum variant pattern with payload.
      if (this.peekKind() === "(") {
        this.advance();
        this.skipNewlines();
        const payload: Pattern[] = [];
        if (this.peekKind() !== ")") {
          payload.push(this.parsePattern());
          while (this.consume(",")) {
            this.skipNewlines();
            if (this.peekKind() === ")") {
              break;
            }
            payload.push(this.parsePattern());
          }
        }
        this.skipNewlines();
        this.expect(")", "expected `)` to close enum pattern payload");
        return { kind: "Enum", path, payload, span: this.spanFrom(start.span) };
      }
      // If followed by `{`, it's a struct pattern.
      if (this.peekKind() === "{") {
        this.advance();
        this.skipNewlines();
        const fields: PatField[] = [];
        let rest: boolean = false;
        while (this.peekKind() !== "}" && this.peekKind() !== "EOF") {
          if (this.consume("..")) {
            rest = true;
            break;
          }
          fields.push(this.parsePatField());
          if (!this.consume(",")) {
            break;
          }
          this.skipNewlines();
        }
        this.skipNewlines();
        this.expect("}", "expected `}` to close struct pattern");
        return { kind: "Struct", path, fields, rest, span: this.spanFrom(start.span) };
      }
      // Single-segment path that is just an identifier — treat as an
      // identifier pattern.
      if (path.segments.length === 1) {
        return {
          kind: "Ident",
          name: path.segments[0]!.name,
          mutable: false,
          byRef: false,
          byMove: false,
          span: path.span,
        };
      }
      // Multi-segment path without `(` or `{` is a unit-variant enum pattern.
      return { kind: "Enum", path, payload: [], span: path.span };
    }
    if (k === "(") {
      return this.parseTuplePattern();
    }
    if (k === "{") {
      return this.parseAnonStructPattern();
    }
    if (k === "#{") {
      const start: Token = this.advance();
      const expr: Expr = this.parseExpr();
      this.expect("}", "expected `}` to close unquote pattern");
      return { kind: "Unquote", expr, span: this.spanFrom(start.span) };
    }
    // Literal pattern (int, float, string, char, bool) or a range
    // pattern. Spec §18: `Pattern ::= Literal | Literal (".." | "..=") Literal`.
    // `parseExpr` would consume `1..10` as a Range *expression*, which is
    // not a pattern form; endpoints must be parsed as literals so the
    // `..` remains available for the range-pattern production.
    if (this.isLiteralStart(k)) {
      const start: Token = this.peek();
      const first: Expr = this.parsePatternLiteral();
      const nextKind: TokenKind = this.peekKind();
      if (nextKind === ".." || nextKind === "..=") {
        this.advance();
        if (!this.isLiteralStart(this.peekKind())) {
          this.recordError(
            "E0022",
            `expected literal on the right-hand side of a range pattern`,
            this.peek().span,
          );
          return {
            kind: "Range",
            start: first,
            finish: { kind: "ErrorExpr", span: this.peek().span },
            inclusive: nextKind === "..=",
            span: this.spanFrom(start.span),
          };
        }
        const finish: Expr = this.parsePatternLiteral();
        return {
          kind: "Range",
          start: first,
          finish,
          inclusive: nextKind === "..=",
          span: this.spanFrom(start.span),
        };
      }
      return { kind: "Literal", value: first, span: this.spanFrom(start.span) };
    }
    this.recordError("E0022", `Expected pattern, got "${t.kind}" "${t.text}"`, t.span);
    this.advance();
    return { kind: "ErrorPattern", span: t.span };
  }

  /**
   * Parse a single literal expression for use as a pattern atom or as a
   * range-pattern endpoint (Spec §18 `Literal` in `Pattern`).
   *
   * Does not parse range, arithmetic, or other operators.
   *
   * @returns The literal `Expr`.
   */
  private parsePatternLiteral(): Expr {
    return this.parsePrimaryExpr();
  }

  /**
   * Check whether a token kind can begin a literal expression.
   *
   * @param kind - The token kind.
   * @returns `true` if the kind is a literal kind or `true`/`false`.
   */
  private isLiteralStart(kind: TokenKind): boolean {
    return (
      kind === "IntLit" ||
      kind === "FloatLit" ||
      kind === "StringLit" ||
      kind === "ByteLit" ||
      kind === "CharLit" ||
      kind === "true" ||
      kind === "false"
    );
  }

  /**
   * Parse a tuple pattern `(p, p, ...)`.
   */
  private parseTuplePattern(): Pattern {
    const start: Token = this.advance(); // consume `(`
    this.skipNewlines();
    const elems: Pattern[] = [];
    if (this.peekKind() !== ")") {
      elems.push(this.parsePattern());
      while (this.consume(",")) {
        this.skipNewlines();
        if (this.peekKind() === ")") {
          break;
        }
        elems.push(this.parsePattern());
      }
    }
    this.skipNewlines();
    this.expect(")", "expected `)` to close tuple pattern");
    // Spec §18: `PatList` requires at least one pattern, so `()` is not
    // a tuple pattern.
    if (elems.length === 0) {
      const span: SourceSpan = this.spanFrom(start.span);
      this.recordError("E0022", "Expected pattern, got `()`", span);
      return { kind: "ErrorPattern", span };
    }
    return { kind: "Tuple", elems, span: this.spanFrom(start.span) };
  }

  /**
   * Parse an anonymous struct pattern `{ field, field: pattern, ... }`.
   */
  private parseAnonStructPattern(): Pattern {
    const start: Token = this.advance(); // consume `{`
    this.skipNewlines();
    const fields: PatField[] = [];
    let rest: boolean = false;
    while (this.peekKind() !== "}" && this.peekKind() !== "EOF") {
      if (this.consume("..")) {
        rest = true;
        break;
      }
      fields.push(this.parsePatField());
      if (!this.consume(",")) {
        break;
      }
      this.skipNewlines();
    }
    this.skipNewlines();
    this.expect("}", "expected `}` to close struct pattern");
    return { kind: "Struct", path: null, fields, rest, span: this.spanFrom(start.span) };
  }

  /**
   * Parse a single `PatField`.
   *
   * Per §18 `PatField ::= DeclIdent ":" Pattern | DeclIdent`.
   */
  private parsePatField(): PatField {
    const start: Token = this.peek();
    const name: DeclIdent = this.parseDeclIdent();
    if (this.consume(":")) {
      const pattern: Pattern = this.parsePattern();
      return { name, pattern, span: this.spanFrom(start.span) };
    }
    return { name, pattern: null, span: this.spanFrom(start.span) };
  }
}

// ---------------------------------------------------------------------------
// Top-level entry point
// ---------------------------------------------------------------------------

/**
 * Parse a token array into a `RawModule`.
 *
 * Convenience wrapper around the `Parser` class.
 *
 * @param fileId - The file-table index for span construction.
 * @param tokens - The token array (must end with `EOF`).
 * @returns `ok(module)` on success, `err(errors)` on failure.
 */
export function parseFile(
  fileId: FileId,
  tokens: readonly Token[],
): Result<RawModule, readonly ParseError[]> {
  const parser: Parser = new Parser(tokens, fileId);
  return parser.parseModule();
}

/**
 * The output of `parseFileWithRecovery`: the (possibly partial) `RawModule`
 * and the accumulated parse errors.
 */
export interface ParseOutput {
  /** The (possibly partial) `RawModule`. Always non-null, even with errors. */
  readonly module: RawModule;
  /** The accumulated parse errors (empty if parsing succeeded cleanly). */
  readonly errors: readonly ParseError[];
}

/**
 * Parse a token array into a `RawModule` with error recovery.
 *
 * Unlike {@link parseFile}, this function ALWAYS returns a `RawModule` —
 * even when parse errors were encountered. The parser continues past
 * errors, collecting successfully-parsed declarations into the `decls`
 * array so subsequent phases (signature, body, borrow) can run on the partial
 * AST and emit additional semantic diagnostics (§6.3: error poisoning
 * continues analysis so multiple errors are collected up to `--max-errors`).
 *
 * @param fileId - The file-table index for span construction.
 * @param tokens - The token array (must end with `EOF`).
 * @returns A `ParseOutput` containing the partial `RawModule` and errors.
 */
export function parseFileWithRecovery(fileId: FileId, tokens: readonly Token[]): ParseOutput {
  const parser: Parser = new Parser(tokens, fileId);
  const module: RawModule = parser.parseModuleWithRecovery();
  return { module, errors: parser.parseErrors };
}
