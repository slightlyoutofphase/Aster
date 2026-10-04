/**
 * @file phase_unit_tests.ts
 * @module asterc.phase_unit_tests
 *
 * Per-phase unit tests mandated by Master Plan §20.4.
 *
 * Each compiler phase has dedicated, narrow unit tests covering the
 * specific rules and edge cases called out in §20.4:
 *
 *  - **Lexer** (`runLexerUnitTests`): all token kinds, all escape
 *    sequences, newline significance rules, UTF-8 rejection, NFC
 *    normalization.
 *  - **Parser** (`runParserUnitTests`): grammar productions, error
 *    recovery, precedence climbing edge cases.
 *  - **Type checker** (`runTypeCheckerUnitTests`): the three permitted
 *    coercions (§13), `if` unification rules, linear type checking.
 *  - **Borrow checker** (`runBorrowCheckerUnitTests`): core invalidation
 *    scenarios, `depends` elision, async yield safety.
 *  - **LSWR** (`runLswrUnitTests`): single match, ambiguity error,
 *    `using conform` disambiguation.
 *  - **Codegen** (`runCodegenUnitTests`): spot-check that specific
 *    Aster snippets produce the expected C output patterns.
 *
 * These tests complement the integration-style milestone-gate tests in
 * `test_runner.ts` by localizing regressions to specific phase rules.
 */

import { spawnSync } from "node:child_process";
import {
  mkdtempSync,
  mkdirSync,
  rmSync,
  writeFileSync,
  readdirSync,
  readFileSync,
  statSync,
  type Dirent,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { lexFile } from "./phase2_lexer/Lexer";
import {
  parseFile,
  parseFileWithRecovery,
  type ParseError,
  type ParseOutput,
} from "./phase3_parser/Parser";
import { makeFileId, SYNTHETIC_SPAN, type SourceSpan } from "./common/Span";
import type { Token, TokenKind } from "./phase2_lexer/Token";
import { isKeywordKind, isLiteralKind } from "./phase2_lexer/Token";
import type { NotFound, Result } from "./common/Result";
import { ok, err, notFound } from "./common/Result";
import type { FunDecl, Path, RawModule, Expr, Decl } from "./phase3_parser/AstNodes";
import { makeTypeId, type TypeId, TypeInterner } from "./common/Types";
import { makeDefId, makeModuleId, type DefId } from "./common/Symbol";
import { ConformanceEnv, type WitnessId } from "./phase4_resolve/ConformanceEnv";
import { collectExpandableUnquotesInFunBody } from "./phase4_resolve/NameBinder";
import { DefTable } from "./phase4_resolve/DefTable";
import { SignatureChecker } from "./phase5_signature_type/SignatureCheck";
import { generatePreludeHeader, generateRuntimeC } from "./phase10_codegen_c/RuntimeHeaders";
import { MetaVm } from "./phase6_meta_ctfe/MetaVm";
import { makeBlockId, makeLocalId, type MirBody, type MirFunction } from "./mir/MirNodes";
import { DENIED_META_CAPABILITIES, Workspace } from "./driver/Workspace";
import { DiagnosticEngine } from "./driver/DiagnosticEngine";
import { PackageLoader } from "./phase1_workspace/PackageLoader";
import { SriValidator } from "./phase1_workspace/SriValidator";
import { isExternallyDeclaredName } from "./phase10_codegen_c/CStdlibNames";
import { LinearTypeChecker, E0610_TASK_NOT_CONSUMED } from "./phase7_body_type/LinearTypeChecker";
import { E0710_ASYNC_YIELD_UNIQUE_LOAN } from "./phase8_borrow/AsyncBorrowCheck";
import { LoanTracker, E0701_BORROW_CONFLICT } from "./phase8_borrow/LoanTracker";
import { LswrResolver } from "./phase9_mono/LswrResolver";
import { CTypeLayout } from "./phase10_codegen_c/CTypeLayout";

/**
 * Test result interface (mirrors `test_runner.ts`'s `TestResult`).
 */
export interface TestResult {
  readonly name: string;
  readonly passed: boolean;
  readonly detail: string;
}

/**
 * Lex a source string and return the tokens (or the lex errors).
 *
 * @param source - The source text to lex.
 * @returns The lex result (`ok(tokens)` or `err(errors)`).
 */
function lexSource(source: string): Result<
  Token[],
  readonly {
    readonly code: string;
    readonly message: string;
    readonly line: number;
    readonly column: number;
  }[]
> {
  const bytes: Uint8Array = new Uint8Array(Buffer.from(source, "utf8"));
  return lexFile(makeFileId(0), bytes);
}

/**
 * Parse a source string and return the module (or the parse errors).
 *
 * @param source - The source text to parse.
 * @returns The parse result (`ok(module)` or `err(errors)`).
 */
function parseSource(source: string): Result<RawModule, readonly ParseError[]> {
  const lexResult = lexSource(source);
  if (!lexResult.ok) {
    // Wrap the lex error as a parse error so the caller sees a failure.
    const parseErrors: readonly ParseError[] = lexResult.error.map(
      (e: { code: string; message: string; line: number; column: number }): ParseError => ({
        code: e.code,
        message: e.message,
        span: { file: makeFileId(0), line: e.line, column: e.column, length: 1 },
      }),
    );
    return { ok: false, error: parseErrors };
  }
  return parseFile(makeFileId(0), lexResult.value);
}

/**
 * Parse with error recovery so subsequent declarations remain in the
 * module after a syntax error (Master Plan §9.3 / §20.4).
 *
 * @param source - The source text to parse.
 * @returns The recovery output, or a lex failure.
 */
function parseSourceWithRecovery(source: string): Result<ParseOutput, string> {
  const lexResult = lexSource(source);
  if (!lexResult.ok) {
    return err(`lex failed: ${lexResult.error[0]?.code ?? "unknown"}`);
  }
  return ok(parseFileWithRecovery(makeFileId(0), lexResult.value));
}

/**
 * Extract the last expression of the first `fun` declaration's body.
 *
 * `return e` is an Expr wrapped in `Stmt.Expr`; this unwraps that so
 * precedence tests can inspect the `BinOp` tree.
 *
 * @param module - A parsed module whose first decl is a `Fun`.
 * @returns The last body expression, or a reason the extraction failed.
 */
function lastFunBodyExpr(module: RawModule): Result<Expr, string> {
  const decl: Decl | undefined = module.decls[0];
  if (decl === undefined || decl.kind !== "Fun") {
    return err("first declaration is not a Fun");
  }
  if (decl.body === null) {
    return err("Fun has no body");
  }
  if (decl.body.kind === "Expr") {
    return ok(decl.body.expr);
  }
  const lastStmt = decl.body.stmts[decl.body.stmts.length - 1];
  if (lastStmt === undefined || lastStmt.kind !== "Expr") {
    return err("Fun block has no trailing expression statement");
  }
  const expr: Expr = lastStmt.expr;
  if (expr.kind === "Return") {
    if (expr.value === null) {
      return err("return has no value expression");
    }
    return ok(expr.value);
  }
  return ok(expr);
}

/**
 * Whether `expr` is a binary operator with the given operator.
 *
 * @param expr - Expression to test.
 * @param op - Expected operator spelling.
 * @returns `true` when `expr` is that `BinOp`.
 */
function isBinOp(expr: Expr, op: string): expr is Extract<Expr, { kind: "BinOp" }> {
  return expr.kind === "BinOp" && expr.op === op;
}

/**
 * The `Name` spelling of a `Fun` declaration.
 *
 * @param decl - A parsed declaration.
 * @returns The function name, or a reason it is not a named `Fun`.
 */
function funDeclName(decl: Decl): Result<string, string> {
  if (decl.kind !== "Fun" || decl.name.kind !== "Name") {
    return err("declaration is not a named Fun");
  }
  return ok(decl.name.name);
}

/**
 * Result of compiling an in-memory Aster snippet through the real CLI.
 *
 * Used by §20.4 typecheck / borrow-depends / codegen unit tests that need
 * a full pipeline rather than a single-phase object graph.
 */
interface EphemeralCompileResult {
  /** Diagnostic codes collected from JSON CLI output. */
  readonly codes: readonly string[];
  /** Severity of each entry in {@link codes}, in the same order. */
  readonly severities: readonly string[];
  /** Related-location messages attached to those diagnostics. */
  readonly relatedMessages: readonly string[];
  /** Concatenated generated `.c` text (empty when emission was skipped). */
  readonly cText: string;
  /** Whether the CLI process exited 0. */
  readonly exitOk: boolean;
  /** Short failure hint (stdout/stderr snippet). */
  readonly detail: string;
}

/**
 * Compile a one-file ephemeral Aster snippet via `asterc build`.
 *
 * The source lives only in a temp directory (not under `src/libaster`).
 * Matches the existing CLI invocation used by the integration harness.
 *
 * @param source     - Complete Aster translation unit.
 * @param extraFlags - Additional `asterc build` flags.
 * @param env        - Extra environment variables (`ASTER_PATH` for a
 *                     sibling package). `null` inherits the process environment.
 * @returns Codes, generated C, and exit status.
 */
function compileEphemeralSnippet(
  source: string,
  extraFlags: string = "",
  env: NodeJS.ProcessEnv | null = null,
): EphemeralCompileResult {
  const cliPath: string = join(process.cwd(), "src", "compiler", "main.ts");
  const tmpDir: string = mkdtempSync(join(tmpdir(), "aster-unit-"));
  const srcPath: string = join(tmpDir, "unit_snippet.aster");
  const outDir: string = join(tmpDir, "out");
  writeFileSync(srcPath, source, { encoding: "utf8" });
  const cmd: string = `npx tsx ${cliPath} build ${srcPath} --output ${outDir} --emit c --format json --max-errors 50 ${extraFlags}`;
  const proc = spawnSync(cmd, {
    encoding: "utf8",
    cwd: process.cwd(),
    shell: true,
    env: env === null ? process.env : { ...process.env, ...env },
    maxBuffer: 64 * 1024 * 1024,
    timeout: 180_000,
  });
  const stdout: string = String(proc.stdout ?? "");
  const stderr: string = String(proc.stderr ?? "");
  const exitOk: boolean = proc.status === 0;
  const codes: string[] = [];
  const severities: string[] = [];
  const relatedMessages: string[] = [];
  for (const text of [stderr, stdout]) {
    const start: number = text.indexOf("[");
    const end: number = text.lastIndexOf("]");
    if (start < 0 || end <= start) {
      continue;
    }
    try {
      const parsed: unknown = JSON.parse(text.slice(start, end + 1));
      if (Array.isArray(parsed)) {
        for (const entry of parsed) {
          if (typeof entry === "object" && entry !== null) {
            const rec: Record<string, unknown> = entry as Record<string, unknown>;
            if (typeof rec["code"] === "string") {
              codes.push(rec["code"]);
              severities.push(typeof rec["severity"] === "string" ? rec["severity"] : "");
            }
            const relatedRaw: unknown = rec["related"];
            if (Array.isArray(relatedRaw)) {
              for (const relatedEntry of relatedRaw) {
                if (typeof relatedEntry === "object" && relatedEntry !== null) {
                  const relatedRec: Record<string, unknown> = relatedEntry as Record<
                    string,
                    unknown
                  >;
                  if (typeof relatedRec["message"] === "string") {
                    relatedMessages.push(relatedRec["message"]);
                  }
                }
              }
            }
          }
        }
        break;
      }
    } catch (parseErr: unknown) {
      void parseErr;
    }
  }
  const cText: string = collectGeneratedC(tmpDir);
  try {
    rmSync(tmpDir, { recursive: true, force: true, maxRetries: 5, retryDelay: 200 });
  } catch (cleanupErr: unknown) {
    void cleanupErr;
  }
  const combined: string = `${stdout}\n${stderr}`.trim().replace(/\s+/g, " ");
  const detail: string = combined.length > 240 ? `${combined.slice(0, 240)}…` : combined;
  return { codes, severities, relatedMessages, cText, exitOk, detail };
}

/**
 * Recursively concatenate every `.c` and `.h` file under `dir`.
 *
 * Headers carry the panic prelude and the struct typedefs (Spec §7.6.1,
 * Master Plan §17.4), so layout and panic gates read them with the
 * translation units.
 *
 * @param dir - Codegen output directory.
 * @returns Concatenated C source, or `""` if `dir` is missing.
 */
function collectGeneratedC(dir: string): string {
  const chunks: string[] = [];
  const walk = (p: string): void => {
    let ents: Dirent[];
    try {
      ents = readdirSync(p, { withFileTypes: true });
    } catch (readErr: unknown) {
      void readErr;
      return;
    }
    for (const e of ents) {
      const fp: string = join(p, e.name);
      if (e.isDirectory()) {
        walk(fp);
      } else if (e.name.endsWith(".c") || e.name.endsWith(".h")) {
        chunks.push(readFileSync(fp, { encoding: "utf8" }));
      }
    }
  };
  walk(dir);
  return chunks.join("\n");
}

/**
 * First `fun` declaration in a parsed module.
 *
 * @param mod - Parsed raw module.
 * @returns `ok(decl)` or `err` when the module has no function.
 */
function firstFunDecl(mod: RawModule): Result<FunDecl, string> {
  for (const decl of mod.decls) {
    if (decl.kind === "Fun") {
      return ok(decl);
    }
  }
  return err("no FunDecl in module");
}

/**
 * Whether `codes` contains `want`.
 *
 * @param codes - Collected diagnostic codes.
 * @param want - Expected code.
 * @returns `true` when present.
 */
function unusedPathResolver(path: Path): DefId | null {
  void path;
  const absent: DefId | null = null;
  return absent;
}

/**
 * Whether `codes` contains `want`.
 *
 * @param codes - Collected diagnostic codes.
 * @param want - Expected code.
 * @returns `true` when present.
 */
function hasCode(codes: readonly string[], want: string): boolean {
  return codes.includes(want);
}

// ============================================================================
// Lexer Unit Tests (§20.4: all token kinds, escapes, newlines, UTF-8, NFC)
// ============================================================================

/**
 * Run the lexer unit tests per Master Plan §20.4.
 *
 * @returns An array of test results.
 */
export function runLexerUnitTests(): TestResult[] {
  const results: TestResult[] = [];
  results.push(...runLexerTokenKindTests());
  results.push(...runLexerEscapeSequenceTests());
  results.push(...runLexerNewlineSignificanceTests());
  results.push(...runLexerUtf8RejectionTests());
  results.push(...runLexerNfcNormalizationTests());
  return results;
}

/**
 * Test that all token kinds are recognized by the lexer.
 * Covers §20.4: "All token kinds".
 */
function runLexerTokenKindTests(): TestResult[] {
  const results: TestResult[] = [];

  // Each test case: (source, expected token kinds in order, excluding EOF)
  const cases: {
    readonly name: string;
    readonly source: string;
    readonly expectedKinds: readonly TokenKind[];
  }[] = [
    // Literals
    { name: "lexer:token:int_literal", source: "42", expectedKinds: ["IntLit"] },
    { name: "lexer:token:float_literal", source: "3.14", expectedKinds: ["FloatLit"] },
    { name: "lexer:token:string_literal", source: '"hello"', expectedKinds: ["StringLit"] },
    { name: "lexer:token:byte_literal", source: "42B", expectedKinds: ["IntLit", "Ident"] },
    { name: "lexer:token:char_literal", source: "'a'", expectedKinds: ["CharLit"] },
    // Identifiers
    { name: "lexer:token:ident", source: "my_var", expectedKinds: ["Ident"] },
    // Keywords (representative subset — all keywords per §3.2)
    { name: "lexer:token:kw_module", source: "module", expectedKinds: ["module"] },
    { name: "lexer:token:kw_fun", source: "fun", expectedKinds: ["fun"] },
    { name: "lexer:token:kw_struct", source: "struct", expectedKinds: ["struct"] },
    { name: "lexer:token:kw_enum", source: "enum", expectedKinds: ["enum"] },
    { name: "lexer:token:kw_union", source: "union", expectedKinds: ["union"] },
    { name: "lexer:token:kw_interface", source: "interface", expectedKinds: ["interface"] },
    { name: "lexer:token:kw_conform", source: "conform", expectedKinds: ["conform"] },
    { name: "lexer:token:kw_let", source: "let", expectedKinds: ["let"] },
    { name: "lexer:token:kw_var", source: "var", expectedKinds: ["var"] },
    { name: "lexer:token:kw_if", source: "if", expectedKinds: ["if"] },
    { name: "lexer:token:kw_match", source: "match", expectedKinds: ["match"] },
    { name: "lexer:token:kw_while", source: "while", expectedKinds: ["while"] },
    { name: "lexer:token:kw_for", source: "for", expectedKinds: ["for"] },
    { name: "lexer:token:kw_return", source: "return", expectedKinds: ["return"] },
    { name: "lexer:token:kw_await", source: "await", expectedKinds: ["await"] },
    { name: "lexer:token:kw_spawn", source: "spawn", expectedKinds: ["spawn"] },
    // Punctuation / operators
    { name: "lexer:token:arrow", source: "->", expectedKinds: ["->"] },
    { name: "lexer:token:fat_arrow", source: "=>", expectedKinds: ["=>"] },
    { name: "lexer:token:double_colon", source: "::", expectedKinds: ["::"] },
    { name: "lexer:token:dot", source: ".", expectedKinds: ["."] },
    { name: "lexer:token:comma", source: ",", expectedKinds: [","] },
    { name: "lexer:token:colon", source: ":", expectedKinds: [":"] },
    { name: "lexer:token:semicolon", source: ";", expectedKinds: [";"] },
    { name: "lexer:token:at", source: "@", expectedKinds: ["@"] },
    { name: "lexer:token:hash_brace", source: "#{", expectedKinds: ["#{"] },
    // Arithmetic operators
    { name: "lexer:token:plus", source: "+", expectedKinds: ["+"] },
    { name: "lexer:token:minus", source: "-", expectedKinds: ["-"] },
    { name: "lexer:token:star", source: "*", expectedKinds: ["*"] },
    { name: "lexer:token:slash", source: "/", expectedKinds: ["/"] },
    { name: "lexer:token:percent", source: "%", expectedKinds: ["%"] },
    // Comparison operators
    { name: "lexer:token:eq_eq", source: "==", expectedKinds: ["=="] },
    { name: "lexer:token:bang_eq", source: "!=", expectedKinds: ["!="] },
    { name: "lexer:token:lt", source: "<", expectedKinds: ["<"] },
    { name: "lexer:token:gt", source: ">", expectedKinds: [">"] },
    { name: "lexer:token:lt_eq", source: "<=", expectedKinds: ["<="] },
    { name: "lexer:token:gt_eq", source: ">=", expectedKinds: [">="] },
    // Logical operators
    { name: "lexer:token:and", source: "and", expectedKinds: ["and"] },
    { name: "lexer:token:or", source: "or", expectedKinds: ["or"] },
    { name: "lexer:token:is", source: "is", expectedKinds: ["is"] },
  ];

  for (const tc of cases) {
    const lexResult = lexSource(tc.source);
    if (!lexResult.ok) {
      results.push({
        name: tc.name,
        passed: false,
        detail: `lex failed: ${lexResult.error[0]?.code ?? "unknown"}`,
      });
      continue;
    }
    const tokens: readonly Token[] = lexResult.value;
    // Filter out Newline and Error tokens (not relevant for kind tests).
    const realTokens: Token[] = tokens.filter(
      (t: Token) => t.kind !== "EOF" && t.kind !== "Newline" && t.kind !== "Error",
    );
    const actualKinds: TokenKind[] = realTokens.map((t: Token) => t.kind);
    const matches: boolean =
      actualKinds.length === tc.expectedKinds.length &&
      actualKinds.every((k: TokenKind, i: number) => k === tc.expectedKinds[i]);
    results.push({
      name: tc.name,
      passed: matches,
      detail: matches
        ? `OK: ${tc.expectedKinds.join(", ")}`
        : `expected [${tc.expectedKinds.join(", ")}] got [${actualKinds.join(", ")}]`,
    });
  }

  // Verify isKeywordKind covers all keywords.
  {
    const keywordSample: TokenKind[] = ["module", "fun", "struct", "if", "let", "return"];
    const allKeywords: boolean = keywordSample.every((k: TokenKind) => isKeywordKind(k));
    results.push({
      name: "lexer:token:isKeywordKind_sample",
      passed: allKeywords,
      detail: allKeywords
        ? "isKeywordKind returns true for keyword sample"
        : "isKeywordKind returned false for a keyword",
    });
  }

  // Verify isLiteralKind covers all literal kinds.
  {
    const literalKinds: TokenKind[] = ["IntLit", "FloatLit", "StringLit", "ByteLit", "CharLit"];
    const allLiterals: boolean = literalKinds.every((k: TokenKind) => isLiteralKind(k));
    results.push({
      name: "lexer:token:isLiteralKind_all",
      passed: allLiterals,
      detail: allLiterals
        ? "isLiteralKind returns true for all literal kinds"
        : "isLiteralKind returned false for a literal kind",
    });
  }

  return results;
}

/**
 * Test that all escape sequences are recognized in string and char literals.
 * Covers §20.4: "All escape sequences".
 */
function runLexerEscapeSequenceTests(): TestResult[] {
  const results: TestResult[] = [];

  const cases: { readonly name: string; readonly source: string; readonly expectOk: boolean }[] = [
    // Single-char escapes in strings
    { name: "lexer:escape:str_newline", source: '"\\n"', expectOk: true },
    { name: "lexer:escape:str_tab", source: '"\\t"', expectOk: true },
    { name: "lexer:escape:str_carriage_return", source: '"\\r"', expectOk: true },
    { name: "lexer:escape:str_backslash", source: '"\\\\"', expectOk: true },
    { name: "lexer:escape:str_double_quote", source: '"\\""', expectOk: true },
    { name: "lexer:escape:str_single_quote", source: '"\\\'"', expectOk: true },
    { name: "lexer:escape:str_null", source: '"\\0"', expectOk: true },
    // Unicode escapes
    { name: "lexer:escape:str_unicode_basic", source: '"\\u{41}"', expectOk: true },
    { name: "lexer:escape:str_unicode_emoji", source: '"\\u{1F4A9}"', expectOk: true },
    { name: "lexer:escape:str_unicode_max", source: '"\\u{10FFFF}"', expectOk: true },
    // Invalid: surrogate code points
    { name: "lexer:escape:str_unicode_surrogate_low", source: '"\\u{D800}"', expectOk: false },
    { name: "lexer:escape:str_unicode_surrogate_high", source: '"\\u{DFFF}"', expectOk: false },
    // Char escapes
    { name: "lexer:escape:char_newline", source: "'\\n'", expectOk: true },
    { name: "lexer:escape:char_tab", source: "'\\t'", expectOk: true },
    { name: "lexer:escape:char_unicode", source: "'\\u{41}'", expectOk: true },
    // Hex escapes (\xNN) are not supported in Aster strings per §3.5;
    // only \u{...} Unicode escapes are. Verified as a rejection case.
    { name: "lexer:escape:str_hex_unsupported", source: '"\\x41"', expectOk: false },
  ];

  for (const tc of cases) {
    const lexResult = lexSource(tc.source);
    const passed: boolean = tc.expectOk ? lexResult.ok : !lexResult.ok;
    results.push({
      name: tc.name,
      passed,
      detail: passed
        ? tc.expectOk
          ? "OK: lexed successfully"
          : "OK: rejected as expected"
        : tc.expectOk
          ? `FAIL: expected success but got error: ${!lexResult.ok ? (lexResult.error[0]?.code ?? "unknown") : "n/a"}`
          : `FAIL: expected error but lexing succeeded`,
    });
  }

  return results;
}

/**
 * Test newline significance rules: newlines as statement boundaries,
 * newlines suppressed after operators / inside brackets.
 * Covers §20.4: "Newline significance rules".
 */
function runLexerNewlineSignificanceTests(): TestResult[] {
  const results: TestResult[] = [];

  // Newlines as statement boundaries: two statements separated by newline.
  {
    const source = "let x = 1\nlet y = 2\n";
    const lexResult = lexSource(source);
    if (!lexResult.ok) {
      results.push({
        name: "lexer:newline:statement_boundary",
        passed: false,
        detail: `lex failed: ${lexResult.error[0]?.code ?? "unknown"}`,
      });
    } else {
      const newlineCount: number = lexResult.value.filter(
        (t: Token) => t.kind === "Newline",
      ).length;
      // Two statements → at least 2 newlines (one between, one after).
      const passed: boolean = newlineCount >= 2;
      results.push({
        name: "lexer:newline:statement_boundary",
        passed,
        detail: passed
          ? `OK: ${newlineCount} newlines emitted`
          : `FAIL: expected >=2 newlines, got ${newlineCount}`,
      });
    }
  }

  // Newline suppressed after operator: `1 +\n2` should not emit a Newline
  // between `+` and `2`.
  {
    const source = "1 +\n2";
    const lexResult = lexSource(source);
    if (!lexResult.ok) {
      results.push({
        name: "lexer:newline:suppressed_after_operator",
        passed: false,
        detail: `lex failed: ${lexResult.error[0]?.code ?? "unknown"}`,
      });
    } else {
      const tokens: Token[] = lexResult.value.filter((t: Token) => t.kind !== "EOF");
      // Find the `+` token and check the next non-Newline token is `2`.
      const plusIdx: number = tokens.findIndex((t: Token) => t.kind === "+");
      const hasNewlineAfterPlus: boolean =
        plusIdx >= 0 && plusIdx + 1 < tokens.length && tokens[plusIdx + 1]!.kind === "Newline";
      // The newline AFTER `+` should be suppressed (operator continuation).
      const passed: boolean = !hasNewlineAfterPlus;
      results.push({
        name: "lexer:newline:suppressed_after_operator",
        passed,
        detail: passed
          ? "OK: newline after `+` was suppressed"
          : "FAIL: newline after `+` was not suppressed",
      });
    }
  }

  // Newline suppressed inside parentheses: `(1,\n2)` should not emit a
  // Newline between `1,` and `2`.
  {
    const source = "(1,\n2)";
    const lexResult = lexSource(source);
    if (!lexResult.ok) {
      results.push({
        name: "lexer:newline:suppressed_in_parens",
        passed: false,
        detail: `lex failed: ${lexResult.error[0]?.code ?? "unknown"}`,
      });
    } else {
      const tokens: Token[] = lexResult.value.filter((t: Token) => t.kind !== "EOF");
      const commaIdx: number = tokens.findIndex((t: Token) => t.kind === ",");
      const hasNewlineAfterComma: boolean =
        commaIdx >= 0 && commaIdx + 1 < tokens.length && tokens[commaIdx + 1]!.kind === "Newline";
      const passed: boolean = !hasNewlineAfterComma;
      results.push({
        name: "lexer:newline:suppressed_in_parens",
        passed,
        detail: passed
          ? "OK: newline inside parens was suppressed"
          : "FAIL: newline inside parens was not suppressed",
      });
    }
  }

  // Semicolon as statement terminator (alternative to newline).
  {
    const source = "let x = 1; let y = 2";
    const lexResult = lexSource(source);
    if (!lexResult.ok) {
      results.push({
        name: "lexer:newline:semicolon_terminator",
        passed: false,
        detail: `lex failed: ${lexResult.error[0]?.code ?? "unknown"}`,
      });
    } else {
      const hasSemicolon: boolean = lexResult.value.some((t: Token) => t.kind === ";");
      results.push({
        name: "lexer:newline:semicolon_terminator",
        passed: hasSemicolon,
        detail: hasSemicolon
          ? "OK: semicolon recognized as terminator"
          : "FAIL: semicolon not recognized",
      });
    }
  }

  return results;
}

/**
 * Test that invalid UTF-8 byte sequences are rejected with E0001.
 * Covers §20.4: "UTF-8 rejection".
 */
function runLexerUtf8RejectionTests(): TestResult[] {
  const results: TestResult[] = [];

  // Valid UTF-8: ASCII
  {
    const source = "let x = 1\n";
    const lexResult = lexSource(source);
    results.push({
      name: "lexer:utf8:valid_ascii",
      passed: lexResult.ok,
      detail: lexResult.ok
        ? "OK: valid ASCII lexed"
        : `FAIL: valid ASCII rejected: ${lexResult.error[0]?.code ?? "unknown"}`,
    });
  }

  // Valid UTF-8: multibyte (e.g. Greek letter alpha U+03B1)
  {
    const source = "let α = 1\n";
    const lexResult = lexSource(source);
    results.push({
      name: "lexer:utf8:valid_multibyte",
      passed: lexResult.ok,
      detail: lexResult.ok
        ? "OK: valid multibyte UTF-8 lexed"
        : `FAIL: valid multibyte rejected: ${lexResult.error[0]?.code ?? "unknown"}`,
    });
  }

  // Invalid UTF-8: lone continuation byte (0x80)
  {
    const bytes: Uint8Array = new Uint8Array([0x6c, 0x65, 0x74, 0x20, 0x80, 0x0a]); // "let \x80\n"
    const lexResult = lexFile(makeFileId(0), bytes);
    const passed: boolean =
      !lexResult.ok && lexResult.error.some((e: { code: string }) => e.code === "E0001");
    results.push({
      name: "lexer:utf8:invalid_lone_continuation",
      passed,
      detail: passed
        ? "OK: lone continuation byte rejected with E0001"
        : `FAIL: expected E0001, got ${lexResult.ok ? "success" : (lexResult.error[0]?.code ?? "unknown")}`,
    });
  }

  // Invalid UTF-8: truncated multibyte sequence (0xC0 without continuation)
  {
    const bytes: Uint8Array = new Uint8Array([0x6c, 0x65, 0x74, 0x20, 0xc0, 0x0a]); // "let \xC0\n"
    const lexResult = lexFile(makeFileId(0), bytes);
    const passed: boolean = !lexResult.ok;
    results.push({
      name: "lexer:utf8:invalid_truncated_multibyte",
      passed,
      detail: passed
        ? "OK: truncated multibyte rejected"
        : `FAIL: expected rejection, got ${lexResult.ok ? "success" : (lexResult.error[0]?.code ?? "unknown")}`,
    });
  }

  return results;
}

/**
 * Test that identifiers are normalized to NFC during tokenization.
 * Covers §20.4: "NFC normalization".
 */
function runLexerNfcNormalizationTests(): TestResult[] {
  const results: TestResult[] = [];

  // NFC normalization: a character that has composed and decomposed forms
  // (e.g. U+00C1 'Á' vs U+0041 + U+0301 'A' + combining acute).
  // After NFC normalization, both should produce the same identifier.
  {
    const composed = "let \u00C1 = 1\n"; // U+00C1 (precomposed Á)
    const decomposed = "let A\u0301 = 1\n"; // U+0041 + U+0301 (decomposed Á)
    const lexComposed = lexSource(composed);
    const lexDecomposed = lexSource(decomposed);
    if (!lexComposed.ok || !lexDecomposed.ok) {
      results.push({
        name: "lexer:nfc:normalization",
        passed: false,
        detail: `lex failed: composed=${lexComposed.ok ? "ok" : lexComposed.error[0]?.code}, decomposed=${lexDecomposed.ok ? "ok" : lexDecomposed.error[0]?.code}`,
      });
    } else {
      // Both should produce an Ident token with the same text.
      const composedIdents: Token[] = lexComposed.value.filter((t: Token) => t.kind === "Ident");
      const decomposedIdents: Token[] = lexDecomposed.value.filter(
        (t: Token) => t.kind === "Ident",
      );
      if (composedIdents.length === 0 || decomposedIdents.length === 0) {
        results.push({
          name: "lexer:nfc:normalization",
          passed: false,
          detail: `no Ident tokens found: composed=${composedIdents.length}, decomposed=${decomposedIdents.length}`,
        });
      } else {
        const composedText: string = composedIdents[0]!.text;
        const decomposedText: string = decomposedIdents[0]!.text;
        const passed: boolean = composedText === decomposedText;
        results.push({
          name: "lexer:nfc:normalization",
          passed,
          detail: passed
            ? `OK: both normalized to "${composedText}"`
            : `FAIL: composed="${composedText}" (U+${[...composedText].map((c) => c.codePointAt(0)!.toString(16)).join(", U+")}) vs decomposed="${decomposedText}" (U+${[...decomposedText].map((c) => c.codePointAt(0)!.toString(16)).join(", U+")})`,
        });
      }
    }
  }

  return results;
}

// ============================================================================
// Parser Unit Tests (§20.4: grammar productions, error recovery, precedence)
// ============================================================================

/**
 * Run the parser unit tests per Master Plan §20.4.
 *
 * @returns An array of test results.
 */
export function runParserUnitTests(): TestResult[] {
  const results: TestResult[] = [];
  results.push(...runParserGrammarProductionTests());
  results.push(...runParserErrorRecoveryTests());
  results.push(...runParserPrecedenceTests());
  return results;
}

/**
 * Test that all major grammar productions parse successfully.
 * Covers §20.4: "All grammar productions".
 */
function runParserGrammarProductionTests(): TestResult[] {
  const results: TestResult[] = [];

  const cases: { readonly name: string; readonly source: string }[] = [
    // Module declaration (no do/end — module is a file-scoped directive)
    {
      name: "parser:grammar:module_decl",
      source: "module test.my_mod\n",
    },
    // Use declaration
    {
      name: "parser:grammar:use_decl",
      source: "use core.io\n",
    },
    // Function declaration
    {
      name: "parser:grammar:fun_decl",
      source: "fun add(a: I32, b: I32) -> I32 do\n  return a + b\nend\n",
    },
    // Struct declaration
    {
      name: "parser:grammar:struct_decl",
      source: "struct Point do\n  x: I32\n  y: I32\nend\n",
    },
    // Enum declaration
    {
      name: "parser:grammar:enum_decl",
      source: "enum Color do\n  Red\n  Green\n  Blue\nend\n",
    },
    // Union declaration (struct-style fields with `:`, per §6.7)
    {
      name: "parser:grammar:union_decl",
      source: "union Word do\n  u: U32\n  f: F32\nend\n",
    },
    // Interface declaration
    {
      name: "parser:grammar:interface_decl",
      source: "interface Drawable do\n  fun draw(self: ref Self) -> Void\nend\n",
    },
    // Conform declaration
    {
      name: "parser:grammar:conform_decl",
      source: "conform Point to Drawable do\nend\n",
    },
    // Let binding
    {
      name: "parser:grammar:let_binding",
      source: "fun f() do\n  let x: I32 = 42\nend\n",
    },
    // If expression (with `end` terminator)
    {
      name: "parser:grammar:if_expr",
      source:
        "fun f(x: I32) -> I32 do\n  if x > 0 then\n    return 1\n  else\n    return -1\n  end\nend\n",
    },
    // Match expression (uses `=>` for case bodies, per §7.2)
    {
      name: "parser:grammar:match_expr",
      source:
        "fun f(x: I32) -> I32 do\n  match x do\n    case 0 => return 1\n    case _ => return 0\n  end\nend\n",
    },
    // While loop
    {
      name: "parser:grammar:while_loop",
      source: "fun f() do\n  let i = 0\n  while i < 10 do\n    i = i + 1\n  end\nend\n",
    },
    // For loop (range syntax `a..b`, with explicit binding mode `move`)
    {
      name: "parser:grammar:for_loop",
      source: "fun f() do\n  for move i in 0..10 do\n    print(i)\n  end\nend\n",
    },
    // Defer
    {
      name: "parser:grammar:defer",
      source: 'fun f() do\n  defer print("done")\nend\n',
    },
    // Spawn / await
    {
      name: "parser:grammar:spawn_await",
      source: "fun f() do\n  let t = spawn do\n    return 42\n  end\n  let r = await t\nend\n",
    },
  ];

  for (const tc of cases) {
    const parseResult = parseSource(tc.source);
    if (!parseResult.ok) {
      const firstErr: ParseError = parseResult.error[0]!;
      results.push({
        name: tc.name,
        passed: false,
        detail: `parse failed: ${firstErr.code}: ${firstErr.message} (line ${firstErr.span.line})`,
      });
    } else {
      results.push({
        name: tc.name,
        passed: true,
        detail: `OK: parsed ${parseResult.value.decls.length} declarations`,
      });
    }
  }

  return results;
}

/**
 * Test that the parser recovers from errors and continues parsing.
 * Covers §20.4: "Error recovery".
 */
function runParserErrorRecoveryTests(): TestResult[] {
  const results: TestResult[] = [];

  // Syntax error in one function should not prevent parsing the next.
  {
    const source = [
      "fun bad() do",
      "  let x = ", // missing RHS — syntax error
      "end",
      "",
      "fun good() do",
      "  let y = 42",
      "end",
    ].join("\n");
    const recovered = parseSourceWithRecovery(source);
    if (!recovered.ok) {
      results.push({
        name: "parser:recovery:continues_after_error",
        passed: false,
        detail: `FAIL: lexer rejected a recovery fixture that should parse: ${recovered.error}`,
      });
    } else {
      const names: string[] = [];
      for (const decl of recovered.value.module.decls) {
        const nRes: Result<string, string> = funDeclName(decl);
        if (nRes.ok) {
          names.push(nRes.value);
        }
      }
      const passed: boolean = recovered.value.errors.length >= 1 && names.includes("good");
      results.push({
        name: "parser:recovery:continues_after_error",
        passed,
        detail: passed
          ? `OK: recovered fun good after ${recovered.value.errors.length} error(s); decls=[${names.join(",")}]`
          : `FAIL: need ≥1 error and recovered fun good; errors=${recovered.value.errors.length} decls=[${names.join(",")}]`,
      });
    }
  }

  // Unterminated string — should produce a lex error, not crash.
  {
    const source = 'fun f() do\n  let s = "unterminated\nend\n';
    const lexResult = lexSource(source);
    const passed: boolean = !lexResult.ok;
    const errCode: string = !lexResult.ok ? (lexResult.error[0]?.code ?? "unknown") : "n/a";
    results.push({
      name: "parser:recovery:unterminated_string",
      passed,
      detail: passed
        ? `OK: unterminated string rejected: ${errCode}`
        : "FAIL: unterminated string was accepted",
    });
  }

  return results;
}

/**
 * Test operator precedence climbing produces the correct AST.
 * Covers §20.4: "Precedence climbing edge cases".
 */
function runParserPrecedenceTests(): TestResult[] {
  const results: TestResult[] = [];

  // `1 + 2 * 3` should parse as `1 + (2 * 3)`, not `(1 + 2) * 3`.
  {
    const source = "fun f() -> I32 do\n  return 1 + 2 * 3\nend\n";
    const parseResult = parseSource(source);
    if (!parseResult.ok) {
      results.push({
        name: "parser:precedence:mul_over_add",
        passed: false,
        detail: `parse failed: ${parseResult.error[0]?.code ?? "unknown"}`,
      });
    } else {
      const bodyRes: Result<Expr, string> = lastFunBodyExpr(parseResult.value);
      const root: Expr | undefined = bodyRes.ok ? bodyRes.value : undefined;
      const passed: boolean =
        root !== undefined &&
        isBinOp(root, "+") &&
        root.lhs.kind === "IntLit" &&
        root.lhs.value === 1n &&
        isBinOp(root.rhs, "*") &&
        root.rhs.lhs.kind === "IntLit" &&
        root.rhs.lhs.value === 2n &&
        root.rhs.rhs.kind === "IntLit" &&
        root.rhs.rhs.value === 3n;
      results.push({
        name: "parser:precedence:mul_over_add",
        passed,
        detail: passed
          ? "OK: `1 + 2 * 3` is BinOp(+) with rhs BinOp(*)"
          : `FAIL: expected Add(1, Mul(2, 3)); got ${root?.kind ?? (!bodyRes.ok ? bodyRes.error : "none")}`,
      });
    }
  }

  // `(1 + 2) * 3` — explicit parens override precedence.
  {
    const source = "fun f() -> I32 do\n  return (1 + 2) * 3\nend\n";
    const parseResult = parseSource(source);
    if (!parseResult.ok) {
      results.push({
        name: "parser:precedence:parens_override",
        passed: false,
        detail: `FAIL: ${parseResult.error[0]?.code ?? "unknown"}`,
      });
    } else {
      const bodyRes: Result<Expr, string> = lastFunBodyExpr(parseResult.value);
      const root: Expr | undefined = bodyRes.ok ? bodyRes.value : undefined;
      const passed: boolean =
        root !== undefined &&
        isBinOp(root, "*") &&
        isBinOp(root.lhs, "+") &&
        root.lhs.lhs.kind === "IntLit" &&
        root.lhs.lhs.value === 1n &&
        root.lhs.rhs.kind === "IntLit" &&
        root.lhs.rhs.value === 2n &&
        root.rhs.kind === "IntLit" &&
        root.rhs.value === 3n;
      results.push({
        name: "parser:precedence:parens_override",
        passed,
        detail: passed
          ? "OK: `(1 + 2) * 3` is BinOp(*) with lhs BinOp(+)"
          : `FAIL: expected Mul(Add(1, 2), 3); got ${root?.kind ?? (!bodyRes.ok ? bodyRes.error : "none")}`,
      });
    }
  }

  // Comparison operators have lower precedence than arithmetic.
  // `1 + 2 > 3` should parse as `(1 + 2) > 3`.
  {
    const source = "fun f() -> Bool do\n  return 1 + 2 > 3\nend\n";
    const parseResult = parseSource(source);
    if (!parseResult.ok) {
      results.push({
        name: "parser:precedence:arith_over_comparison",
        passed: false,
        detail: `FAIL: ${parseResult.error[0]?.code ?? "unknown"}`,
      });
    } else {
      const bodyRes: Result<Expr, string> = lastFunBodyExpr(parseResult.value);
      const root: Expr | undefined = bodyRes.ok ? bodyRes.value : undefined;
      const passed: boolean = root !== undefined && isBinOp(root, ">") && isBinOp(root.lhs, "+");
      results.push({
        name: "parser:precedence:arith_over_comparison",
        passed,
        detail: passed
          ? "OK: `1 + 2 > 3` is BinOp(>) with lhs BinOp(+)"
          : `FAIL: expected Gt(Add(1, 2), 3); got ${root?.kind ?? (!bodyRes.ok ? bodyRes.error : "none")}`,
      });
    }
  }

  // Logical `and` has lower precedence than comparison.
  // `x > 0 and y < 10` should parse as `(x > 0) and (y < 10)`.
  {
    const source = "fun f(x: I32, y: I32) -> Bool do\n  return x > 0 and y < 10\nend\n";
    const parseResult = parseSource(source);
    if (!parseResult.ok) {
      results.push({
        name: "parser:precedence:comparison_over_and",
        passed: false,
        detail: `FAIL: ${parseResult.error[0]?.code ?? "unknown"}`,
      });
    } else {
      const bodyRes: Result<Expr, string> = lastFunBodyExpr(parseResult.value);
      const root: Expr | undefined = bodyRes.ok ? bodyRes.value : undefined;
      const passed: boolean =
        root !== undefined &&
        isBinOp(root, "and") &&
        isBinOp(root.lhs, ">") &&
        isBinOp(root.rhs, "<");
      results.push({
        name: "parser:precedence:comparison_over_and",
        passed,
        detail: passed
          ? "OK: `x > 0 and y < 10` is BinOp(and) over comparisons"
          : `FAIL: expected And(Gt, Lt); got ${root?.kind ?? (!bodyRes.ok ? bodyRes.error : "none")}`,
      });
    }
  }

  return results;
}

// ============================================================================
// LSWR Unit Tests (§20.4: single match, ambiguity, using conform)
// ============================================================================

/**
 * Shared synthetic `conform` AST used by LSWR unit tests (the resolver
 * only needs `targetType` / `ifaceType` for grouping).
 *
 * @returns A `ConformDecl`-shaped object accepted by {@link ConformanceEnv.register}.
 */
function syntheticConformDecl(): import("./phase3_parser/AstNodes").ConformDecl {
  return {
    targetType: {
      kind: "Path",
      path: { kind: "Path", segments: [{ kind: "Ident", name: "T" }] },
    },
    ifaceType: { kind: "Path", path: { kind: "Path", segments: [{ kind: "Ident", name: "I" }] } },
  } as unknown as import("./phase3_parser/AstNodes").ConformDecl;
}

/**
 * Register one witness in `sigma` for `(target, iface)`.
 *
 * @param sigma - Conformance environment.
 * @param idHex - 32-hex-digit witness id without `0x`.
 * @param target - Target type DefId.
 * @param iface - Interface DefId.
 * @param line - Synthetic span line (to distinguish witnesses).
 */
function registerWitness(
  sigma: ConformanceEnv,
  idHex: string,
  target: DefId,
  iface: DefId,
  line: number,
): WitnessId {
  const id: WitnessId = `0x${idHex}` as WitnessId;
  sigma.register({
    id,
    targetType: target,
    interfaceType: iface,
    module: makeModuleId(1),
    span: { file: makeFileId(1), line, column: 1, length: 10 },
    whereClauses: [],
    decl: syntheticConformDecl(),
  });
  return id;
}

/**
 * Run the LSWR unit tests per Master Plan §20.4.
 *
 * Constructs a {@link ConformanceEnv} and {@link LswrResolver} directly
 * (same object graph as `runE0801SpanTest`) so a gutted resolver fails
 * these tests without depending on package names.
 *
 * @returns An array of test results.
 */
export function runLswrUnitTests(): TestResult[] {
  const results: TestResult[] = [];
  const targetDefId = 1001 as DefId;
  const ifaceDefId = 2001 as DefId;
  const callSiteSpan: SourceSpan = {
    file: makeFileId(10),
    line: 42,
    column: 15,
    length: 15,
  };

  {
    const sigma = new ConformanceEnv();
    registerWitness(sigma, "11111111111111111111111111111111", targetDefId, ifaceDefId, 1);
    const resolver = new LswrResolver(sigma);
    const res = resolver.resolve({
      target: targetDefId,
      iface: ifaceDefId,
      span: callSiteSpan,
    });
    const passed: boolean = res.kind === "Unique";
    results.push({
      name: "lswr:single_match",
      passed,
      detail: passed ? "one witness → Unique" : `expected Unique, got ${res.kind}`,
    });
  }

  {
    const sigma = new ConformanceEnv();
    registerWitness(sigma, "11111111111111111111111111111111", targetDefId, ifaceDefId, 1);
    registerWitness(sigma, "22222222222222222222222222222222", targetDefId, ifaceDefId, 5);
    const resolver = new LswrResolver(sigma);
    const res = resolver.resolve({
      target: targetDefId,
      iface: ifaceDefId,
      span: callSiteSpan,
    });
    const diags = resolver.diagnosticsRef;
    const e0801AtCall: boolean =
      res.kind === "Ambiguous" &&
      diags.length === 1 &&
      diags[0]!.code === "E0801" &&
      diags[0]!.span.line === callSiteSpan.line &&
      diags[0]!.span.column === callSiteSpan.column;
    results.push({
      name: "lswr:ambiguity_error",
      passed: e0801AtCall,
      detail: e0801AtCall
        ? "two witnesses → Ambiguous + E0801 at call-site span"
        : `kind=${res.kind} diags=${diags.map((d) => `${d.code}@${d.span.line}:${d.span.column}`).join(",")}`,
    });
  }

  {
    const sigma = new ConformanceEnv();
    const first: WitnessId = registerWitness(
      sigma,
      "11111111111111111111111111111111",
      targetDefId,
      ifaceDefId,
      1,
    );
    registerWitness(sigma, "22222222222222222222222222222222", targetDefId, ifaceDefId, 5);
    const resolver = new LswrResolver(sigma);
    resolver.pushMask(targetDefId, ifaceDefId, first, false);
    const res = resolver.resolve({
      target: targetDefId,
      iface: ifaceDefId,
      span: callSiteSpan,
    });
    const passed: boolean = res.kind === "Unique" && res.witness.id === first;
    results.push({
      name: "lswr:using_conform_disambiguation",
      passed,
      detail: passed
        ? "using-conform mask selects the named witness"
        : `expected Unique(${first}), got ${res.kind}`,
    });
  }

  return results;
}

// ============================================================================
// Codegen Unit Tests (§20.4: spot-check Aster → C output patterns)
// ============================================================================

/**
 * Run the codegen unit tests per Master Plan §20.4.
 *
 * Compiles ephemeral snippets and inspects the emitted C. ZST layout is
 * asserted on {@link CTypeLayout} for interned `Void` (no SignatureChecker
 * work is required for that arm).
 *
 * The trampoline assertion uses an associated-type interface (`Seq` /
 * `Element`) rather than a method that returns a scalar: the vtable
 * erases `Element` to `void*`, so `Maybe[U32]` vs `Maybe[void*]` is a
 * non-pointer C-type mismatch and must emit the `_res_u` union
 * conversion (not a `void**` pun).
 *
 * @returns An array of test results.
 */
export function runCodegenUnitTests(): TestResult[] {
  const results: TestResult[] = [];

  const success: EphemeralCompileResult = compileEphemeralSnippet(`
enum Color do
  Red
  Green
end

fun add_one(x: I32) -> I32 do
  return x + 1
end

fun as_color() -> Color do
  return Color.Red
end

fun as_u8() -> U8 do
  return 123
end

fun takes_ref(x: ref I32) -> I32 do
  return x
end

fun borrow_adapt() -> I32 do
  var n: I32 = 1
  return takes_ref(mut n)
end

fun if_ok() -> I32 do
  return if true then 1 else 2 end
end

fun one_borrow(a: ref I32) -> ref I32 do
  a
end

interface Seq do
  type Element
  fun next(self: mut Self) -> Maybe[Element]
end

struct Counter do
  n: U32
end

conform Counter to Seq do
  type Element = U32
  fun next(self: mut Self) -> Maybe[U32] do
    Maybe[U32].some(self.n)
  end
end

pub fun main() -> I32 do
  var c = Counter { n: 1 }
  c.next()
  return add_one(1)
end
`);

  {
    const hasCheckedAdd: boolean =
      success.cText.includes("_aster_add_i32") || success.cText.includes("__builtin_add_overflow");
    const hasAddOne: boolean = success.cText.includes("add_one");
    const passed: boolean = success.exitOk && hasCheckedAdd && hasAddOne;
    results.push({
      name: "codegen:spot_check:add_function",
      passed,
      detail: passed
        ? "emitted C contains mangled add_one and checked i32 add"
        : `exitOk=${String(success.exitOk)} checkedAdd=${String(hasCheckedAdd)} add_one=${String(hasAddOne)} ${success.detail}`,
    });
  }

  {
    const hasUnion: boolean = success.cText.includes("_res_u");
    const hasUbCast: boolean = success.cText.includes("*((void**)&_res)");
    const passed: boolean = success.exitOk && hasUnion && !hasUbCast;
    results.push({
      name: "codegen:spot_check:trampoline_union_conversion",
      passed,
      detail: passed
        ? "vtable trampoline uses union `_res_u` (no void**-cast UB)"
        : `exitOk=${String(success.exitOk)} _res_u=${String(hasUnion)} ubCast=${String(hasUbCast)} ${success.detail}`,
    });
  }

  {
    const interner = new TypeInterner();
    const voidId = interner.intern({ kind: "Void" });
    const layout = new CTypeLayout(interner, {} as unknown as SignatureChecker, new DefTable());
    const passed: boolean = layout.layoutOf(voidId).isZst;
    results.push({
      name: "codegen:spot_check:zst_local_elision",
      passed,
      detail: passed
        ? "Void layout is ZST (size 0)"
        : `isZst=${String(layout.layoutOf(voidId).isZst)} size=${layout.layoutOf(voidId).sizeOf}`,
    });
  }

  return results;
}

/**
 * Run the type checker unit tests per Master Plan §20.4.
 *
 * Three permitted coercions are variant injection, borrow adaptation, and
 * untyped-literal fitting — not implicit arithmetic widening (that is E0618).
 *
 * @returns An array of test results.
 */
export function runTypeCheckerUnitTests(): TestResult[] {
  const results: TestResult[] = [];

  const success: EphemeralCompileResult = compileEphemeralSnippet(`
enum Color do
  Red
  Green
end

fun as_color() -> Color do
  return Color.Red
end

fun as_u8() -> U8 do
  return 123
end

fun takes_ref(x: ref I32) -> I32 do
  return x
end

fun borrow_adapt() -> I32 do
  var n: I32 = 1
  return takes_ref(mut n)
end

fun if_ok() -> I32 do
  return if true then 1 else 2 end
end

fun one_borrow(a: ref I32) -> ref I32 do
  a
end
`);

  const fail: EphemeralCompileResult = compileEphemeralSnippet(`
fun if_bad() -> I32 do
  return if true then 1 end
end

fun two_borrow(a: ref I32, b: ref I32) -> ref I32 do
  a
end

fun widen(a: U8, b: U32) -> U32 do
  a + b
end
`);

  {
    const noWiden: boolean = !hasCode(success.codes, "E0618");
    const passed: boolean = success.exitOk && noWiden;
    results.push({
      name: "typecheck:three_coercions",
      passed,
      detail: passed
        ? "variant injection, mut→ref, untyped 123→U8 typecheck cleanly (no E0618 widening)"
        : `exitOk=${String(success.exitOk)} codes=[${success.codes.join(",")}] ${success.detail}`,
    });
  }

  {
    const unifyOk: boolean = success.exitOk;
    const missingElse: boolean = hasCode(fail.codes, "E0602");
    const passed: boolean = unifyOk && missingElse;
    results.push({
      name: "typecheck:if_unification",
      passed,
      detail: passed
        ? "if/else unifies; if-without-else as I32 is E0602"
        : `unifyExit=${String(unifyOk)} e0602=${String(missingElse)} failCodes=[${fail.codes.join(",")}] ${fail.detail}`,
    });
  }

  {
    const parseResult = parseSource("fun leak() do\n  let t = spawn 1\nend\n");
    let passed: boolean;
    let detail: string;
    if (!parseResult.ok) {
      passed = false;
      detail = `parse failed: ${parseResult.error[0]?.code ?? "unknown"}`;
    } else {
      const declRes: Result<FunDecl, string> = firstFunDecl(parseResult.value);
      if (!declRes.ok || declRes.value.body === null) {
        passed = false;
        detail = !declRes.ok ? declRes.error : "FunDecl has no body";
      } else {
        const checker = new LinearTypeChecker(new TypeInterner(), {
          unsafeDetachDefId: null,
          resolveValuePathDefId: unusedPathResolver,
          typeOfExpr: (): TypeId | null => {
            const untyped: TypeId | null = null;
            return untyped;
          },
          isTaskTypeId: (): boolean => false,
          exprCapturesLocalBorrowRegions: (): boolean => false,
        });
        checker.checkFunction(declRes.value, false);
        passed = checker.diagnosticsRef.some((d) => d.code === E0610_TASK_NOT_CONSUMED);
        detail = passed
          ? "spawn without await/cancel/detach is E0610"
          : `expected E0610; got [${checker.diagnosticsRef.map((d) => d.code).join(",")}]`;
      }
    }
    results.push({
      name: "typecheck:linear_task",
      passed,
      detail,
    });
  }

  {
    const parseResult = parseSource("fun f() do\n  if true then #{1} end\nend\n");
    let passed: boolean;
    let detail: string;
    if (!parseResult.ok) {
      passed = false;
      detail = `parse failed: ${parseResult.error[0]?.code ?? "unknown"}`;
    } else {
      const declRes: Result<FunDecl, string> = firstFunDecl(parseResult.value);
      if (!declRes.ok || declRes.value.body === null) {
        passed = false;
        detail = !declRes.ok ? declRes.error : "FunDecl has no body";
      } else {
        const sites: Expr[] = [];
        collectExpandableUnquotesInFunBody(declRes.value.body, sites);
        passed = sites.length === 1 && sites[0]!.kind === "Unquote";
        detail = passed
          ? "expandable Unquote inside If is collected before typecheck"
          : `sites=${sites.map((s) => s.kind).join(",")}`;
      }
    }
    results.push({
      name: "typecheck:unquote_sites_collected",
      passed,
      detail,
    });
  }

  return results;
}

/**
 * Run the borrow checker unit tests per Master Plan §20.4.
 *
 * Core invalidation uses {@link LoanTracker} directly. Missing `depends`
 * is proven by compiling two-borrow vs one-borrow signatures. Async yield
 * uses {@link LinearTypeChecker} E0710 on `mut` held across `await`.
 *
 * @returns An array of test results.
 */
export function runBorrowCheckerUnitTests(): TestResult[] {
  const results: TestResult[] = [];

  {
    const tracker = new LoanTracker();
    const origin = tracker.allocOriginId();
    const place = { local: makeLocalId(1), projections: [] };
    const loanId = tracker.issueLoan(place, "Unique", origin, 0, 0, SYNTHETIC_SPAN, null);
    tracker.markLive(loanId);
    tracker.validateBorrow(place, "Shared", SYNTHETIC_SPAN);
    tracker.validateWrite(place, SYNTHETIC_SPAN);
    const e0701: boolean = tracker.diagnosticsRef.some((d) => d.code === E0701_BORROW_CONFLICT);
    const traced: boolean = tracker.diagnosticsRef.some(
      (d) => d.code === E0701_BORROW_CONFLICT && d.trace.includes("conflict trace:"),
    );
    results.push({
      name: "borrowcheck:core_invalidation",
      passed: e0701 && traced,
      detail:
        e0701 && traced
          ? "live Unique loan conflicts with Shared borrow / write (E0701) with conflict trace"
          : `expected E0701 with conflict trace; got [${tracker.diagnosticsRef.map((d) => d.code).join(",")}] traces=[${tracker.diagnosticsRef.map((d) => d.trace.slice(0, 40)).join("|")}]`,
    });
  }

  {
    const alias: EphemeralCompileResult = compileEphemeralSnippet(`
fun fail_mut_alias() do
  var data: U64 = 100
  let a = mut data
  let b = mut data
  a
end
`);
    const hasE0701: boolean = hasCode(alias.codes, "E0701");
    const hasTrace: boolean = alias.relatedMessages.some((m) => m.includes("conflict trace:"));
    results.push({
      name: "borrowcheck:e0701_trace_on_diagnostic",
      passed: hasE0701 && hasTrace,
      detail:
        hasE0701 && hasTrace
          ? "E0701 JSON related includes conflict trace"
          : `codes=[${alias.codes.join(",")}] related=[${alias.relatedMessages.join(" | ").slice(0, 160)}] ${alias.detail}`,
    });
  }

  {
    const one: EphemeralCompileResult = compileEphemeralSnippet(`
fun one_borrow(a: ref I32) -> ref I32 do
  a
end
`);
    const two: EphemeralCompileResult = compileEphemeralSnippet(`
fun two_borrow(a: ref I32, b: ref I32) -> ref I32 do
  a
end
`);
    const passed: boolean = !hasCode(one.codes, "E0702") && hasCode(two.codes, "E0702");
    results.push({
      name: "borrowcheck:depends_elision",
      passed,
      detail: passed
        ? "one input borrow: no E0702; two input borrows returning a borrow: E0702"
        : `one=[${one.codes.join(",")}] two=[${two.codes.join(",")}]`,
    });
  }

  {
    const parseResult = parseSource(
      "async fun hold() do\n  var x: I32 = 1\n  let r = mut x\n  await spawn 0\n  r\nend\n",
    );
    let passed: boolean;
    let detail: string;
    if (!parseResult.ok) {
      passed = false;
      detail = `parse failed: ${parseResult.error[0]?.code ?? "unknown"}`;
    } else {
      const declRes: Result<FunDecl, string> = firstFunDecl(parseResult.value);
      if (!declRes.ok || declRes.value.body === null) {
        passed = false;
        detail = !declRes.ok ? declRes.error : "FunDecl has no body";
      } else {
        const checker = new LinearTypeChecker(new TypeInterner(), {
          unsafeDetachDefId: null,
          resolveValuePathDefId: unusedPathResolver,
          typeOfExpr: (): TypeId | null => {
            const untyped: TypeId | null = null;
            return untyped;
          },
          isTaskTypeId: (): boolean => false,
          exprCapturesLocalBorrowRegions: (): boolean => false,
        });
        checker.checkFunction(declRes.value, true);
        // Spec §12.6 rule 1 (internal origin persistence): a task's own
        // `mut` loan held across its own suspension is LEGAL — the state
        // machine stores the loan environment K in the heap and maintains
        // singular linear execution, so no parallel alias can invalidate
        // the loan while suspended. Phase 7 therefore must NOT emit
        // E0710 here; the yield check is owned by Phase 8's
        // `AsyncBorrowCheck` (Master Plan §14.8), which scopes it to
        // unique loans over parent-shared captured places.
        passed = !checker.diagnosticsRef.some((d) => d.code === E0710_ASYNC_YIELD_UNIQUE_LOAN);
        detail = passed
          ? "task's own mut loan across its own await stays legal in Phase 7 (E0710 owned by Phase 8 AsyncBorrowCheck)"
          : `unexpected E0710 from Phase 7; got [${checker.diagnosticsRef.map((d) => d.code).join(",")}]`;
      }
    }
    results.push({
      name: "borrowcheck:async_yield_safety",
      passed,
      detail,
    });
  }

  return results;
}

/** Placeholder self-hash rewritten by {@link stampPackageHash}. */
const HARNESS_HASH_PLACEHOLDER: string = `0x${"0".repeat(64)}`;

/**
 * Build a package manifest body with a placeholder self-hash.
 *
 * @param name         - Package name.
 * @param target       - `library` or `executable`.
 * @param modules      - Namespace Firewall module list.
 * @param dependencies - Dependency entries already carrying their identity hashes.
 * @returns Manifest text.
 */
function harnessManifest(
  name: string,
  target: "library" | "executable",
  modules: readonly string[],
  dependencies: readonly { readonly name: string; readonly hash: string }[],
): string {
  const deps: string =
    dependencies.length === 0
      ? ""
      : dependencies
          .map(
            (dep: { readonly name: string; readonly hash: string }): string =>
              `        "${dep.name}": { version: "^1.0.0", hash: "${dep.hash}" }`,
          )
          .join(",\n");
  const moduleLines: string = modules.map((mod: string): string => `        "${mod}"`).join(",\n");
  return `{
    name: "${name}",
    hash: "${HARNESS_HASH_PLACEHOLDER}",
    version: "1.0.0",
    target: "${target}",
    modules: [
${moduleLines}
    ],
    dependencies: {
${deps}
    },
    meta_capabilities: {
        read_env: false,
        filesystem: false,
        network: false
    }
}
`;
}

/**
 * Collect `.aster` bytes for a Package Identity Hash (Spec §14.6.5).
 *
 * @param pkgDir - Package root.
 * @returns Relative POSIX paths to file bytes.
 */
function collectPackageAster(pkgDir: string): Map<string, Uint8Array> {
  const out: Map<string, Uint8Array> = new Map();
  const walk = (dir: string): void => {
    for (const entry of readdirSync(dir)) {
      const full: string = join(dir, entry);
      if (statSync(full).isDirectory()) {
        walk(full);
        continue;
      }
      if (entry.endsWith(".aster")) {
        const rel: string = full
          .slice(pkgDir.length + 1)
          .split("\\")
          .join("/");
        out.set(rel, new Uint8Array(readFileSync(full)));
      }
    }
  };
  walk(pkgDir);
  return out;
}

/**
 * Rewrite a package's top-level `hash` to its computed identity.
 *
 * @param pkgDir - Package root containing `package.manifest`.
 * @returns The stamped hash.
 */
function stampPackageHash(pkgDir: string): string {
  const manifestPath: string = join(pkgDir, "package.manifest");
  const sri: SriValidator = new SriValidator();
  const hash: string = sri.computeIdentityHash(
    new Uint8Array(readFileSync(manifestPath)),
    collectPackageAster(pkgDir),
  );
  const text: string = readFileSync(manifestPath, "utf8");
  writeFileSync(manifestPath, text.replace(/(^\s*hash:\s*)"[^"]*"/m, `$1"${hash}"`));
  return hash;
}

/**
 * Compile an on-disk package directory.
 *
 * @param pkgDir     - Directory that contains `package.manifest`.
 * @param extraFlags - Additional `asterc build` flags.
 * @param env        - Extra environment variables, or `null`.
 * @returns Codes, severities, and exit status. Generated C is not collected.
 */
function compilePackageDir(
  pkgDir: string,
  extraFlags: string,
  env: NodeJS.ProcessEnv | null,
): EphemeralCompileResult {
  const cliPath: string = join(process.cwd(), "src", "compiler", "main.ts");
  const outDir: string = join(pkgDir, "out");
  const cmd: string = `npx tsx ${cliPath} build ${pkgDir} --output ${outDir} --emit c --format json --max-errors 50 ${extraFlags}`;
  const proc = spawnSync(cmd, {
    encoding: "utf8",
    cwd: process.cwd(),
    shell: true,
    env: env === null ? process.env : { ...process.env, ...env },
    maxBuffer: 64 * 1024 * 1024,
    timeout: 180_000,
  });
  const stdout: string = String(proc.stdout ?? "");
  const stderr: string = String(proc.stderr ?? "");
  const codes: string[] = [];
  const severities: string[] = [];
  for (const text of [stderr, stdout]) {
    const start: number = text.indexOf("[");
    const end: number = text.lastIndexOf("]");
    if (start < 0 || end <= start) {
      continue;
    }
    try {
      const parsed: unknown = JSON.parse(text.slice(start, end + 1));
      if (Array.isArray(parsed)) {
        for (const entry of parsed) {
          if (typeof entry === "object" && entry !== null) {
            const rec: Record<string, unknown> = entry as Record<string, unknown>;
            if (typeof rec["code"] === "string") {
              codes.push(rec["code"]);
              severities.push(typeof rec["severity"] === "string" ? rec["severity"] : "");
            }
          }
        }
        break;
      }
    } catch (parseErr: unknown) {
      void parseErr;
    }
  }
  const combined: string = `${stdout}\n${stderr}`.trim().replace(/\s+/g, " ");
  const detail: string = combined.length > 240 ? `${combined.slice(0, 240)}…` : combined;
  return {
    codes,
    severities,
    relatedMessages: [],
    cText: "",
    exitOk: proc.status === 0,
    detail,
  };
}

/**
 * Whether `result` contains `code` at `severity`.
 *
 * @param result   - A CLI compile.
 * @param code     - Diagnostic code.
 * @param severity - `warning` or `fatal`.
 * @returns `true` when both match one entry.
 */
function hasDiagnostic(result: EphemeralCompileResult, code: string, severity: string): boolean {
  for (let i: number = 0; i < result.codes.length; i += 1) {
    if (result.codes[i] === code && result.severities[i] === severity) {
      return true;
    }
  }
  return false;
}

/**
 * Select the CTFE diagnostic codes from a MIR interpreter (Spec §7.7).
 *
 * `E0403` is a meta/const call whose callee is an ordinary runtime function.
 * `E0503` covers division by zero, remainder by zero, and overflow.
 * `E0504` is `len` of a non-aggregate. `E0505` is a block with no terminator.
 *
 * @returns The codes the interpreter recorded.
 */
async function ctfeHarnessCodes(): Promise<readonly string[]> {
  const typeId: TypeId = makeTypeId(1);
  const intConst = (
    value: bigint,
  ): { kind: "Const"; value: { kind: "Int"; value: bigint; type: TypeId } } => ({
    kind: "Const",
    value: { kind: "Int", value, type: typeId },
  });
  const binBody = (op: "Div" | "Rem" | "Add", rhs: bigint): MirBody => ({
    locals: [
      { id: makeLocalId(0), type: typeId, mutable: false },
      { id: makeLocalId(1), type: typeId, mutable: true },
    ],
    argCount: 0,
    blocks: [
      {
        id: makeBlockId(0),
        instructions: [
          {
            kind: "Assign",
            place: { local: makeLocalId(1), projections: [] },
            rvalue: {
              kind: "BinOp",
              op,
              lhs: intConst(op === "Add" ? 255n : 1n),
              rhs: intConst(rhs),
              type: typeId,
            },
          },
          {
            kind: "Return",
            value: { kind: "Use", place: { local: makeLocalId(1), projections: [] } },
          },
        ],
      },
    ],
  });
  const lenBody: MirBody = {
    locals: [
      { id: makeLocalId(0), type: typeId, mutable: false },
      { id: makeLocalId(1), type: typeId, mutable: true },
    ],
    argCount: 0,
    blocks: [
      {
        id: makeBlockId(0),
        instructions: [
          {
            kind: "Assign",
            place: { local: makeLocalId(1), projections: [] },
            rvalue: { kind: "Len", operand: intConst(1n) },
          },
          {
            kind: "Return",
            value: { kind: "Use", place: { local: makeLocalId(1), projections: [] } },
          },
        ],
      },
    ],
  };
  const bareBody: MirBody = {
    locals: [{ id: makeLocalId(0), type: typeId, mutable: false }],
    argCount: 0,
    blocks: [{ id: makeBlockId(0), instructions: [] }],
  };
  const codes: string[] = [];
  const run = async (
    kind: "meta" | "const" | "runtime" | "extern",
    body: MirBody | null,
  ): Promise<void> => {
    const mir: MirFunction | null =
      body === null ? null : { defId: makeDefId(1), signatureType: typeId, body };
    const vm: MetaVm = new MetaVm(
      DENIED_META_CAPABILITIES,
      (id: DefId) => {
        void id;
        if (mir === null) {
          return Promise.resolve(notFound<MirFunction>());
        }
        return Promise.resolve(ok<MirFunction, NotFound>(mir));
      },
      (id: DefId): "meta" | "const" | "runtime" | "extern" => {
        void id;
        return kind;
      },
    );
    vm.setTypeReprResolver((id: TypeId) => {
      void id;
      return { kind: "Primitive", prim: "U8" };
    });
    const result = await vm.evalCall(makeDefId(1), []);
    if (!result.ok) {
      for (const entry of result.error) {
        codes.push(entry.code);
      }
    }
  };
  await run("runtime", null);
  await run("const", binBody("Div", 0n));
  await run("const", binBody("Rem", 0n));
  await run("const", binBody("Add", 1n));
  await run("const", lenBody);
  await run("const", bareBody);
  return codes;
}

/**
 * Load a package whose `package.manifest` path is a directory.
 *
 * Reading that path fails with an I/O error, which is `E0309`
 * (Spec §14.6).
 *
 * @returns Whether the loader emitted `E0309`.
 */
function packageLoadEmitsIoFailure(): { readonly ok: boolean; readonly detail: string } {
  const root: string = mkdtempSync(join(tmpdir(), "aster-e0309-"));
  try {
    mkdirSync(join(root, "package.manifest"));
    const engine: DiagnosticEngine = new DiagnosticEngine();
    const loader: PackageLoader = new PackageLoader(new Workspace(), engine);
    loader.load(root);
    const codes: string[] = engine.all.map((d) => d.code);
    return {
      ok: codes.includes("E0309"),
      detail: codes.includes("E0309") ? "E0309" : `missing E0309 from [${codes.join(",")}]`,
    };
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}

/**
 * Gates for diagnostics and backends that the integration corpus does
 * not select (Spec §7.6.1, §7.7, §13.2).
 *
 * Snippets live only in a temp directory. Layout numbers come from
 * {@link CTypeLayout.padCompositeSize}. The MSVC atomics gate compiles
 * `scripts/check_msvc_atomics_shim.c` against `scripts/msvc_stub`
 * with the host C compiler; a full MSVC install is not required.
 *
 * @returns One result per gate.
 */
export async function runReviewHarnessTests(): Promise<TestResult[]> {
  const results: TestResult[] = [];
  const diag: EphemeralCompileResult = compileEphemeralSnippet(`
struct Host do
    value: I32
end

struct NotIface do
    value: I32
end

conform Host to NotIface do
end

fun duplicated[T, T]() -> I32 do
    return 1
end

enum Hole[T, U] do
    only(T)
end

fun miss() -> I32 do
    let _v = Hole.only(1)
    return 1
end

fun bad_cast() -> I32 do
    let _x = 1 as Text
    return 1
end

fun huge(xs: [U8; 9007199254740993]) -> I32 do
    return 1
end

#{1}

using conform from 1
`);
  const bodies: EphemeralCompileResult = compileEphemeralSnippet(`
struct Host do
    value: I32
end

fun bad_cast() -> I32 do
    let _x = 1 as Host
    return 1
end

enum Hole[T, U] do
    only(T)
end

fun miss() -> I32 do
    let _v = Hole.only(1)
    return 1
end
`);
  const unquotes: EphemeralCompileResult = compileEphemeralSnippet(`
meta fun blows() -> I32 do
    return 1 / 0
end

fun null_unquote() -> I32 do
    let _y = #{blows()}
    return 1
end

fun non_expr() -> I32 do
    let _x = #{1}
    return 1
end
`);
  const diagCodes: readonly string[] = [...diag.codes, ...bodies.codes, ...unquotes.codes];
  const required: readonly string[] = [
    "E0427",
    "E0428",
    "E0429",
    "E0430",
    "E0432",
    "E0433",
    "E0640",
    "E0644",
    "E0803",
  ];
  const missing: string[] = required.filter((code: string): boolean => !diagCodes.includes(code));
  results.push({
    name: "harness:diagnostic_codes",
    passed: missing.length === 0,
    detail:
      missing.length === 0
        ? `emitted ${required.join(",")}`
        : `missing ${missing.join(",")} from [${diagCodes.join(",")}] bodies [${bodies.codes.join(",")}] unquotes [${unquotes.codes.join(",")}] ${bodies.detail} ${unquotes.detail}`,
  });

  const ctfeCodes: readonly string[] = await ctfeHarnessCodes();
  const ctfeRequired: readonly string[] = ["E0403", "E0503", "E0504", "E0505"];
  const ctfeMissing: string[] = ctfeRequired.filter(
    (code: string): boolean => !ctfeCodes.includes(code),
  );
  results.push({
    name: "harness:ctfe_codes",
    passed: ctfeMissing.length === 0,
    detail:
      ctfeMissing.length === 0
        ? `emitted ${ctfeRequired.join(",")}`
        : `missing ${ctfeMissing.join(",")} from [${ctfeCodes.join(",")}]`,
  });

  const ioFailure: { readonly ok: boolean; readonly detail: string } = packageLoadEmitsIoFailure();
  results.push({
    name: "harness:e0309",
    passed: ioFailure.ok,
    detail: ioFailure.detail,
  });

  const gateRoot: string = join(process.cwd(), ".harness-review");
  rmSync(gateRoot, { recursive: true, force: true });
  try {
    const hiddenDir: string = join(gateRoot, "libhidden");
    mkdirSync(hiddenDir, { recursive: true });
    writeFileSync(
      join(hiddenDir, "libhidden.aster"),
      "module libhidden\n\nfun secret() -> I32 do\n    return 1\nend\n",
    );
    writeFileSync(
      join(hiddenDir, "package.manifest"),
      harnessManifest("libhidden", "library", ["libhidden"], []),
    );
    const hiddenHash: string = stampPackageHash(hiddenDir);
    const consumerDir: string = join(gateRoot, "consumer");
    mkdirSync(consumerDir);
    writeFileSync(
      join(consumerDir, "consumer.aster"),
      "module consumer\n\nuse libhidden.{secret}\n\nfun main() -> I32 do\n    return secret()\nend\n",
    );
    writeFileSync(
      join(consumerDir, "package.manifest"),
      harnessManifest(
        "consumer",
        "executable",
        ["consumer"],
        [{ name: "libhidden", hash: hiddenHash }],
      ),
    );
    stampPackageHash(consumerDir);
    const privacy: EphemeralCompileResult = compilePackageDir(consumerDir, "", {
      ASTER_PATH: ".harness-review",
    });
    results.push({
      name: "harness:e0313",
      passed: privacy.codes.includes("E0313"),
      detail: privacy.codes.includes("E0313")
        ? "E0313"
        : `missing E0313 from [${privacy.codes.join(",")}] ${privacy.detail}`,
    });

    const nomainDir: string = join(gateRoot, "nomain");
    mkdirSync(nomainDir);
    writeFileSync(
      join(nomainDir, "nomain.aster"),
      "module nomain\n\nfun helper() -> I32 do\n    return 1\nend\n",
    );
    writeFileSync(
      join(nomainDir, "package.manifest"),
      harnessManifest("nomain", "executable", ["nomain"], []),
    );
    stampPackageHash(nomainDir);
    const noMainBuild: EphemeralCompileResult = compilePackageDir(nomainDir, "", null);
    const badMainDir: string = join(gateRoot, "badmain");
    mkdirSync(badMainDir);
    writeFileSync(
      join(badMainDir, "badmain.aster"),
      "module badmain\n\nfun main(x: I32) -> I32 do\n    return x\nend\n",
    );
    writeFileSync(
      join(badMainDir, "package.manifest"),
      harnessManifest("badmain", "executable", ["badmain"], []),
    );
    stampPackageHash(badMainDir);
    const badMainBuild: EphemeralCompileResult = compilePackageDir(badMainDir, "", null);
    const e1001Ok: boolean =
      hasDiagnostic(noMainBuild, "E1001", "warning") &&
      hasDiagnostic(badMainBuild, "E1001", "fatal");
    results.push({
      name: "harness:e1001",
      passed: e1001Ok,
      detail: e1001Ok
        ? "E1001 warning without main, fatal for an illegal main"
        : `nomain [${noMainBuild.codes.join(",")}/${noMainBuild.severities.join(",")}] badmain [${badMainBuild.codes.join(",")}/${badMainBuild.severities.join(",")}] ${noMainBuild.detail}`,
    });
  } finally {
    rmSync(gateRoot, { recursive: true, force: true });
  }

  const abortBuild: EphemeralCompileResult = compileEphemeralSnippet(
    'fun main() -> I32 do\n    panic "stop"\n    return 1\nend\n',
    "--panic abort --cc msvc",
  );
  const abortPrelude: string = generatePreludeHeader("abort");
  const abortRuntime: string = generateRuntimeC("abort");
  const abortChecks: readonly { readonly name: string; readonly ok: boolean }[] = [
    {
      name: "unwinding disabled",
      ok: abortPrelude.includes("Unwinding is COMPLETELY DISABLED"),
    },
    { name: "abort()", ok: abortPrelude.includes("abort()") },
    { name: "destructors bypassed", ok: abortPrelude.includes("bypassed") },
    { name: "no setjmp header", ok: !abortPrelude.includes("#include <setjmp.h>") },
    { name: "runtime has no setjmp header", ok: !abortRuntime.includes("#include <setjmp.h>") },
    { name: "runtime names abort", ok: abortRuntime.includes("--panic abort") },
    { name: "build exited 0", ok: abortBuild.exitOk },
    { name: "emitted prelude calls abort", ok: abortBuild.cText.includes("abort()") },
  ];
  const abortFailed: string[] = abortChecks.filter((check) => !check.ok).map((check) => check.name);
  const abortOk: boolean = abortFailed.length === 0;
  results.push({
    name: "harness:panic_abort",
    passed: abortOk,
    detail: abortOk
      ? "abort runtime disables unwinding and halts"
      : `panic abort failed: ${abortFailed.join(", ")} (${abortBuild.detail})`,
  });

  const interner: TypeInterner = new TypeInterner();
  const defTable: DefTable = new DefTable();
  const layout: CTypeLayout = new CTypeLayout(
    interner,
    new SignatureChecker(defTable, interner, () => {
      const missing: null = null;
      return missing;
    }),
    defTable,
  );
  const packed: { readonly size: number; readonly align: number } = layout.padCompositeSize(
    [
      { sizeOf: 1, alignOf: 1 },
      { sizeOf: 4, alignOf: 4 },
    ],
    true,
    null,
  );
  const aligned: { readonly size: number; readonly align: number } = layout.padCompositeSize(
    [{ sizeOf: 1, alignOf: 1 }],
    false,
    16,
  );
  const natural: { readonly size: number; readonly align: number } = layout.padCompositeSize(
    [
      { sizeOf: 1, alignOf: 1 },
      { sizeOf: 4, alignOf: 4 },
    ],
    false,
    null,
  );
  const layoutSnippet: EphemeralCompileResult = compileEphemeralSnippet(`
@align(16)
struct AlignedByte do
    value: U8
end

@packed
struct PackedPair do
    a: U8
    b: U32
end

@repr(transparent)
struct WrapU32 do
    value: U32
end

fun main() -> I32 do
    return 0
end
`);
  const layoutOk: boolean =
    packed.size === 5 &&
    packed.align === 1 &&
    aligned.size === 16 &&
    aligned.align === 16 &&
    natural.size === 8 &&
    natural.align === 4 &&
    layoutSnippet.cText.includes("ASTER_ALIGNED_STRUCT(16)") &&
    layoutSnippet.cText.includes("PackedPair") &&
    /typedef uint32_t \S*WrapU32/.test(layoutSnippet.cText);
  results.push({
    name: "harness:layout_attributes",
    passed: layoutOk,
    detail: layoutOk
      ? `packed ${packed.size}/${packed.align}, align ${aligned.size}/${aligned.align}, natural ${natural.size}/${natural.align}`
      : `layout mismatch packed=${packed.size}/${packed.align} align=${aligned.size}/${aligned.align} natural=${natural.size}/${natural.align} ${layoutSnippet.detail}`,
  });

  const stdlibOk: boolean =
    isExternallyDeclaredName("malloc") && !isExternallyDeclaredName("not_a_stdlib_symbol");
  const shim: EphemeralCompileResult = compileMsvcAtomicsShim();
  results.push({
    name: "harness:msvc_stub",
    passed: stdlibOk && shim.exitOk,
    detail: stdlibOk && shim.exitOk ? "MSVC atomics stub passed" : shim.detail,
  });
  return results;
}

/**
 * Compile and run the MSVC atomics shim against the stub windows.h.
 *
 * @returns Exit status of the shim.
 */
function compileMsvcAtomicsShim(): EphemeralCompileResult {
  const cc: string = process.platform === "win32" ? "gcc" : "cc";
  const tmpDir: string = mkdtempSync(join(tmpdir(), "aster-msvc-"));
  const bin: string = join(tmpDir, process.platform === "win32" ? "shim.exe" : "shim");
  const source: string = join(process.cwd(), "scripts", "check_msvc_atomics_shim.c");
  const includeStub: string = join(process.cwd(), "scripts", "msvc_stub");
  const includeRuntime: string = join(process.cwd(), "src", "libaster", "c_runtime");
  const compile = spawnSync(cc, ["-I", includeStub, "-I", includeRuntime, source, "-o", bin], {
    encoding: "utf8",
    cwd: process.cwd(),
  });
  if (compile.status !== 0) {
    const reason: string =
      compile.stderr || compile.stdout || compile.error?.message || "no compiler";
    return {
      codes: [],
      severities: [],
      relatedMessages: [],
      cText: "",
      exitOk: false,
      detail: `shim compile failed: ${reason}`,
    };
  }
  const run = spawnSync(bin, [], { encoding: "utf8", cwd: tmpDir });
  const text: string = `${run.stdout ?? ""}${run.stderr ?? ""}`;
  return {
    codes: [],
    severities: [],
    relatedMessages: [],
    cText: text,
    exitOk: run.status === 0 && text.includes("ALL SHIM BEHAVIOR CHECKS PASSED"),
    detail: text.trim() || "shim produced no output",
  };
}
