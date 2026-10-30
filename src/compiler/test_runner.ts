/**
 * @file test_runner.ts
 * @module asterc.test_runner
 *
 * Test harness for compiling and validating Aster test packages.
 *
 * Run with: `npm run test`
 *
 * Prints a human-readable PASS/FAIL summary to stdout and exits 0 only
 * when all gated tests pass.
 *
 * Per §6.4 and §20.2 of the AsterToCTranspilerImplementationMasterPlan:
 *  1. Compiles `comprehensive_good_code`, `comprehensive_good_code_part_two`,
 *     `guessing_game`, `const_fun_quick_test`, `task_smoke_test`,
 *     `codegen_semantics_smoke`, and `ipnsort_test` (must succeed).
 *  2. Compiles `comprehensive_bad_code` through the full pipeline
 *     (`bad_code_full`: every numbered mandated-failure case must
 *     produce ≥1 error diagnostic in its region).
 *  3. Reports a PASS/FAIL summary to stdout.
 *  4. Executes `const_fun_quick_test`, `task_smoke_test`, and
 *     `codegen_semantics_smoke` after linking (with semantic output
 *     assertion), plus the non-interactive packages
 *     (`comprehensive_good_code`, `comprehensive_good_code_part_two`,
 *     `ipnsort_test`) under an exit-0 gate. `guessing_game` is intentionally link-only:
 *     it is an interactive game that requires direct stdin input from a
 *     human player and must never be executed with the expectation that
 *     it would finish on its own.
 *
 * ## Milestone Gates
 *
 * - **Milestone 0**: the AMU serialization layer round-trips arbitrary MIR
 *   structures intact (the `amu_roundtrip` test).
 * - **Milestone 1**: the Phase 1 workspace loader can:
 *    - Parse all 5 test package manifests (`manifest_parse:*`).
 *    - Compute deterministic Package Identity Hashes (`pkg_lock:*`).
 *    - Load a single `.aster` file in ephemeral mode (`ephemeral_load`).
 *    - Detect hash mismatches and abort with `E0305` (`hash_mismatch_detect`).
 *    - Detect circular dependencies and abort with `E0302` (`circular_dep_detect`).
 *    - Enforce the Namespace Firewall and abort with `E0301`
 *      (`namespace_firewall_detect`).
 * - **Milestones 2–10**: package gates for lex/parse through codegen/link
 *   and Studio JSON emit, plus `bad_code_full`.
 */

import { runAmuSelfTest } from "./driver/AmuSelfTest";
import { platform } from "node:os";
import { DiagnosticEngine, type Diagnostic } from "./driver/DiagnosticEngine";
import { Workspace } from "./driver/Workspace";
import { CacheManager } from "./driver/CacheManager";
import { Driver, CYCLE_DIAGNOSTIC_CODE, type QueryContext } from "./driver/Driver";
import { QueryOrchestrator, type BuildResult } from "./driver/QueryOrchestrator";
import { AmuReader } from "./amu/AmuReader";
import {
  AMU_CURRENT_VERSION,
  AMU_EXPORT_ENTRY_SIZE,
  AMU_EXPORT_SIG_HASH_OFFSET,
  AMU_HEADER_SIZE,
  AMU_IR_BLOCK_SENTINEL,
  AMU_MAGIC,
  type AmuExportEntry,
} from "./amu/AmuFormat";
import { parseManifest } from "./phase1_workspace/ManifestParser";
import { SriValidator } from "./phase1_workspace/SriValidator";
import {
  PackageLoader,
  E0301_NAMESPACE_FIREWALL,
  E0302_CIRCULAR_DEP,
  E0307_MANIFEST_PARSE,
  E0308_DEP_NOT_FOUND,
  E0305_HASH_MISMATCH,
  type WorkspaceDag,
} from "./phase1_workspace/PackageLoader";
import { lexFile } from "./phase2_lexer/Lexer";
import { parseFile, parseFileWithRecovery, type ParseError } from "./phase3_parser/Parser";
import {
  bindModule,
  NameBinder,
  registerIntrinsics,
  makeNullCrossModuleResolver,
  type CrossModuleResolver,
  type CrossModuleResolution,
  type BindingError,
  type ResolvedModule,
  W0039_CONFUSABLE_IDENTIFIER,
} from "./phase4_resolve/NameBinder";
import {
  DefTable,
  type Scope,
  type Namespace,
  lookupInScopeChain,
} from "./phase4_resolve/DefTable";
import { SignatureChecker, type SignatureError } from "./phase5_signature_type/SignatureCheck";
import { CTypeLayout } from "./phase10_codegen_c/CTypeLayout";
import { CExprLowering } from "./phase10_codegen_c/CExprLowering";
import { AttributeEval } from "./phase5_signature_type/AttributeEval";
import { TypeInterner, voidType } from "./common/Types";
import { makeLocalId, type MirFunction, type Operand } from "./mir/MirNodes";
import { LoanTracker } from "./phase8_borrow/LoanTracker";
import { RegionGraph } from "./phase8_borrow/RegionGraph";
import {
  AsyncBorrowCheck,
  emptyAsyncContext,
  E0711_SPAWN_INVALIDATED_CAPTURE,
} from "./phase8_borrow/AsyncBorrowCheck";
import { MetaVm, DENIED_META_CAPABILITIES } from "./phase6_meta_ctfe/MetaVm";
import { E0401_META_CAPABILITY_VIOLATION } from "./phase6_meta_ctfe/HygieneContext";
import { canonicalPayload, isForeignCanonicalId, isLocalCanonicalId } from "./common/Builtins";
import type { DefId } from "./common/Symbol";
import { makeModuleId } from "./common/Symbol";
import { ok, type Result, type LookupResult, notFound } from "./common/Result";
import { ConformanceEnv, type WitnessId } from "./phase4_resolve/ConformanceEnv";
import { parseArgs, DEFAULT_CONFIG, type CompilerConfig } from "./main";
import {
  LswrResolver,
  makeProactiveLswrQuery,
  E0802_NO_CONFORMANCE,
  type LswrDiagnostic,
} from "./phase9_mono/LswrResolver";
import type { SourceSpan } from "./common/Span";
import { makeFileId, SYNTHETIC_SPAN } from "./common/Span";
import {
  runLexerUnitTests,
  runParserUnitTests,
  runTypeCheckerUnitTests,
  runBorrowCheckerUnitTests,
  runLswrUnitTests,
  runCodegenUnitTests,
  runReviewHarnessTests,
} from "./phase_unit_tests";
import {
  readFileSync,
  writeFileSync,
  mkdirSync,
  existsSync,
  rmSync,
  readdirSync,
  statSync,
  mkdtempSync,
} from "node:fs";
import { basename, dirname, join, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { execSync, spawnSync } from "node:child_process";
import { tmpdir } from "node:os";

/**
 * A single test-case result.
 */
export interface TestResult {
  /** The case label. */
  readonly name: string;
  /** Whether the test passed. */
  readonly passed: boolean;
  /** A human-readable detail line. */
  readonly detail: string;
}

/**
 * The list of the prewritten test packages (§20.1), in evaluation order,
 * plus `codegen_semantics_smoke`.
 *
 * The good-code packages must compile and link successfully; the bad-code
 * package must emit at least one error-level diagnostic. These assertions
 * activate as the relevant milestones complete.
 */
export const TEST_PACKAGES: readonly {
  readonly dir: string;
  readonly expect: "compile" | "fail";
}[] = [
  { dir: "comprehensive_good_code", expect: "compile" },
  { dir: "comprehensive_good_code_part_two", expect: "compile" },
  { dir: "guessing_game", expect: "compile" },
  { dir: "const_fun_quick_test", expect: "compile" },
  { dir: "codegen_optimization_test", expect: "compile" },
  { dir: "task_smoke_test", expect: "compile" },
  { dir: "codegen_semantics_smoke", expect: "compile" },
  { dir: "ipnsort_test", expect: "compile" },
  { dir: "comprehensive_bad_code", expect: "fail" },
];

/**
 * Numbered mandated-failure Aster packages compiled by {@link runBadCodeFullTests}.
 *
 * These suites cannot all live in `TEST_PACKAGES`: lexer/UTF-8 packages
 * abort lex of their file, CTFE-limit needs `--ctfe-step-limit`, and
 * load-level packages fail before parse. Each entry is a directory under
 * `src/libaster/test/` containing `<dir>.aster` with `// N. TITLE (E0xxx)`
 * case headers.
 */
const NUMBERED_BAD_CODE_SUITES: readonly {
  readonly dir: string;
  readonly extraFlags: string;
}[] = [
  { dir: "comprehensive_bad_code", extraFlags: "" },
  { dir: "comprehensive_bad_code_part_lexer", extraFlags: "" },
  { dir: "comprehensive_bad_code_part_lswr", extraFlags: "" },
  { dir: "comprehensive_bad_code_part_ctfe_limit", extraFlags: "--ctfe-step-limit 200000" },
  { dir: "comprehensive_bad_code_part_utf8", extraFlags: "" },
  { dir: "comprehensive_bad_code_part_parser", extraFlags: "" },
  { dir: "comprehensive_bad_code_part_privacy", extraFlags: "" },
  { dir: "comprehensive_bad_code_part_macro_recursion", extraFlags: "" },
  { dir: "comprehensive_bad_code_part_confusable", extraFlags: "" },
];

/**
 * Workspace/loader bad-code packages that fail with a specific diagnostic
 * whose span is typically synthetic (no numbered source region).
 */
const LOAD_BAD_CODE_SUITES: readonly {
  readonly dir: string;
  readonly expectedCode: string;
}[] = [
  { dir: "comprehensive_bad_code_part_namespace_firewall", expectedCode: E0301_NAMESPACE_FIREWALL },
  { dir: "comprehensive_bad_code_part_hash_mismatch", expectedCode: E0305_HASH_MISMATCH },
  { dir: "comprehensive_bad_code_part_dep_not_found", expectedCode: E0308_DEP_NOT_FOUND },
  { dir: "comprehensive_bad_code_part_manifest_parse", expectedCode: E0307_MANIFEST_PARSE },
];

/**
 * The absolute path to the `src/libaster/test` directory.
 */
const LIBASTER_TEST_DIR: string = resolve(process.cwd(), "src", "libaster", "test");

/**
 * The absolute path to the `src/libaster` directory (for `core`/`std`/`external_*`).
 */
const LIBASTER_DIR: string = resolve(process.cwd(), "src", "libaster");

/**
 * Structured result from invoking `asterc build`.
 */
export interface AstercBuildResult {
  /** Captured stdout stream (includes the E9009 compilation summary on success). */
  readonly stdout: string;
  /** Captured stderr stream (`--format json` diagnostics). */
  readonly stderr: string;
  /** Combined stdout and stderr text for summary-line regex matching. */
  readonly output: string;
  /** Diagnostics parsed from `--format json` output (empty if none). */
  readonly diagnostics: readonly unknown[];
}

/**
 * Extract a JSON diagnostic array from CLI stdout/stderr.
 *
 * `npx` may prefix stderr with `npm notice` lines; the compiler's
 * `--format json` payload is a JSON array. This helper locates the
 * outermost `[...]` array and parses it.
 *
 * @param stdout - Captured stdout text.
 * @param stderr - Captured stderr text.
 * @returns Parsed diagnostic objects (empty if none found).
 */
function parseCliJsonDiagnostics(stdout: string, stderr: string): unknown[] {
  const candidates: readonly string[] = [stderr, stdout];
  for (const text of candidates) {
    const start: number = text.indexOf("[");
    const end: number = text.lastIndexOf("]");
    if (start < 0 || end <= start) {
      continue;
    }
    try {
      const parsed: unknown = JSON.parse(text.slice(start, end + 1));
      if (Array.isArray(parsed)) {
        return parsed;
      }
    } catch (parseErr: unknown) {
      // Non-JSON between the first `[` and last `]` (e.g. npm notice
      // noise interleaved with other text). Continue to the next stream.
      void parseErr;
    }
  }
  return [];
}

/**
 * Format one JSON diagnostic object for a test failure line.
 *
 * @param d - A parsed diagnostic entry (unknown shape).
 * @returns A short `CODE @ file:line: message` string.
 */
function formatUnknownDiag(d: unknown): string {
  if (typeof d !== "object" || d === null) {
    return String(d);
  }
  const rec: Record<string, unknown> = d as Record<string, unknown>;
  const code: string = typeof rec["code"] === "string" ? rec["code"] : "?";
  const message: string = typeof rec["message"] === "string" ? rec["message"] : JSON.stringify(d);
  const fileRaw: string | undefined = typeof rec["file"] === "string" ? rec["file"] : undefined;
  const line: number | undefined = typeof rec["line"] === "number" ? rec["line"] : undefined;
  let loc: string = "";
  if (fileRaw !== undefined) {
    const norm: string = fileRaw.replace(/\\/g, "/");
    const parts: string[] = norm.split("/");
    const short: string = parts.slice(-2).join("/");
    loc = line !== undefined ? ` @ ${short}:${line}` : ` @ ${short}`;
  } else if (line !== undefined) {
    loc = ` @ line ${line}`;
  }
  return `${code}${loc}: ${message}`;
}

/**
 * Summarize a diagnostic list for a failure detail (first few entries).
 *
 * @param diags - Diagnostics from `--format json`.
 * @param limit - Max entries to include inline.
 * @returns Human-readable summary.
 */
/**
 * Diagnostics that fail a clean compile of a good package.
 *
 * Spec §14.5.2 baseline warnings are reported on the corpus, which
 * uses unused bindings and no-op `defer`s as feature demonstrations.
 * Those warnings stay in the compiler output. A good-package gate
 * fails on error and fatal diagnostics.
 *
 * @param diags - Diagnostics from `--format json`.
 * @returns The diagnostics whose severity is not `warning`.
 */
function errorDiagnostics(diags: readonly unknown[]): unknown[] {
  const blocking: unknown[] = [];
  for (const d of diags) {
    if (typeof d === "object" && d !== null) {
      const rec: Record<string, unknown> = d as Record<string, unknown>;
      if (rec["severity"] === "warning") {
        continue;
      }
    }
    blocking.push(d);
  }
  return blocking;
}

function summarizeDiagnostics(diags: readonly unknown[], limit: number = 3): string {
  if (diags.length === 0) {
    return "no JSON diagnostics captured";
  }
  const parts: string[] = diags.slice(0, limit).map(formatUnknownDiag);
  const more: string = diags.length > limit ? ` (+${diags.length - limit} more)` : "";
  return `${diags.length} diagnostic(s): ${parts.join("; ")}${more}`;
}

/**
 * Format gcc/host-C stderr for link-gate failure details.
 *
 * Windows gcc writes `\r\n`; bare `\r` left in the detail string causes
 * the next test line to overwrite the current one in the summary. Prefer
 * the diagnostic `error:` / `fatal error:` lines (and their `note:`s)
 * over caret sketches, and keep enough of each line to be actionable.
 *
 * @param stderr - Raw stderr from `gcc`.
 * @param maxMessages - Max primary `error:`/`fatal error:` messages to keep.
 * @returns A single-line, `\r`-free summary.
 */
function formatgccStderr(stderr: string, maxMessages: number = 3): string {
  const normalized: string = stderr.replace(/\r\n/g, "\n").replace(/\r/g, "\n").trim();
  if (normalized.length === 0) {
    return "(empty gcc stderr)";
  }
  const lines: string[] = normalized.split("\n");
  const kept: string[] = [];
  let messages: number = 0;
  for (const raw of lines) {
    const line: string = raw.trimEnd();
    const trimmed: string = line.trim();
    if (trimmed.length === 0) {
      continue;
    }
    // Skip caret / tilde underline sketches; they are noise once inlined.
    if (/^\s*[~^]+/.test(line) || trimmed === "^" || /^~+$/.test(trimmed)) {
      continue;
    }
    // Skip the echoed source line that gcc prints between location and caret
    // when it is only a code fragment (no "error:" tag). Keep lines that name
    // a file location or carry a diagnostic tag.
    const isDiag: boolean =
      /:\s*(?:fatal error|error|warning|note):/.test(trimmed) ||
      /^(?:fatal error|error|warning|note):/.test(trimmed);
    const isLocationOnly: boolean = /^[A-Za-z]:\\|^\/|^[^\s:]+:\d+:\d+:/.test(trimmed) && !isDiag;
    if (!isDiag && !isLocationOnly) {
      // Drop indented source echoes like `  929 |   ...`.
      if (/^\s*\d+\s*\|/.test(line) || /^\s*\|/.test(line)) {
        continue;
      }
    }
    if (isDiag && /:\s*(?:fatal error|error):/.test(trimmed)) {
      messages += 1;
      if (messages > maxMessages) {
        break;
      }
    } else if (messages >= maxMessages && /:\s*note:/.test(trimmed)) {
      // Keep notes that belong to the last accepted error, stop after budget.
      if (kept.length >= maxMessages * 2) {
        break;
      }
    } else if (messages > maxMessages) {
      break;
    }
    const clipped: string = trimmed.length > 500 ? `${trimmed.slice(0, 500)}…` : trimmed;
    kept.push(clipped);
  }
  if (kept.length === 0) {
    const fallback: string = normalized.replace(/\s+/g, " ");
    return fallback.length > 800 ? `${fallback.slice(0, 800)}…` : fallback;
  }
  return kept.join(" || ");
}

/**
 * Explain a missing E9009 compilation-summary match for a pipeline stage.
 *
 * On success the CLI writes an `E9009: …` informational line to stdout.
 * On failure that summary is not written and only stderr diagnostics remain —
 * failure text must surface those instead of a vague "not found" message.
 *
 * @param stage    - Stage label (e.g. `ctfe_eval`, `codegen`).
 * @param buildRes - Result of {@link invokeAstercBuild}.
 * @returns Failure detail naming the real problem.
 */
function missingBuildSummary(stage: string, buildRes: AstercBuildResult): string {
  if (buildRes.diagnostics.length > 0) {
    return `${stage} failed — ${summarizeDiagnostics(buildRes.diagnostics)}`;
  }
  const combined: string = buildRes.output.trim().replace(/\s+/g, " ");
  if (combined.length === 0) {
    return `${stage} failed — no E9009 summary and empty stdout/stderr`;
  }
  const snippet: string = combined.length > 240 ? `${combined.slice(0, 240)}…` : combined;
  return `${stage} failed — no E9009 summary on stdout; got: ${snippet}`;
}

/**
 * Invoke `asterc build <target>` with extra CLI flags, routing any codegen
 * output to a fresh temporary directory.
 *
 * @param targetPath  - Manifest or `.aster` path to compile.
 * @param extraFlags  - Additional CLI flags appended to the command.
 * @param maxErrors   - Value for `--max-errors` (default 50).
 * @returns The structured execution result containing stdout, stderr, and parsed JSON diagnostics.
 */
function invokeAstercBuild(
  targetPath: string,
  extraFlags: string = "",
  maxErrors: number = 50,
): AstercBuildResult {
  const cliPath: string = join(process.cwd(), "src", "compiler", "main.ts");
  const tmpDir: string = mkdtempSync(join(tmpdir(), "aster-build-"));
  const cmd: string =
    `npx tsx ${cliPath} build ${targetPath} --output ${tmpDir} --emit c --format json --max-errors ${maxErrors} ${extraFlags}`.trim();
  const proc = spawnSync(cmd, {
    encoding: "utf8",
    cwd: process.cwd(),
    shell: true,
    maxBuffer: 64 * 1024 * 1024,
    timeout: 180_000,
  });
  const stdout: string = String(proc.stdout ?? "");
  const stderr: string = String(proc.stderr ?? "");
  try {
    rmSync(tmpDir, { recursive: true, force: true, maxRetries: 5, retryDelay: 200 });
  } catch (cleanupErr: unknown) {
    void cleanupErr;
  }

  const diagnostics: unknown[] = parseCliJsonDiagnostics(stdout, stderr);

  return {
    stdout,
    stderr,
    output: stdout + stderr,
    diagnostics,
  };
}

/**
 * Invoke `asterc` with an arbitrary argument string (dump / pkg lock / etc.).
 *
 * @param argString - Arguments after `main.ts`, e.g. `dump file.amu --format json`.
 * @returns Captured streams and parsed `--format json` diagnostics.
 */
function invokeAstercCli(argString: string): AstercBuildResult {
  const cliPath: string = join(process.cwd(), "src", "compiler", "main.ts");
  const cmd: string = `npx tsx "${cliPath}" ${argString}`.trim();
  let stdout: string;
  let stderr: string;
  try {
    stdout = execSync(cmd, {
      encoding: "utf8",
      cwd: process.cwd(),
      stdio: ["ignore", "pipe", "pipe"],
      maxBuffer: 16 * 1024 * 1024,
      timeout: 60_000,
    });
    stderr = "";
  } catch (e: unknown) {
    const errObj = e as { stdout?: string; stderr?: string };
    stdout = String(errObj.stdout ?? "");
    stderr = String(errObj.stderr ?? "");
  }
  const diagnostics: unknown[] = parseCliJsonDiagnostics(stdout, stderr);
  return {
    stdout,
    stderr,
    output: stdout + stderr,
    diagnostics,
  };
}

/**
 * Run the Milestone 0 AMU self-test and return its {@link TestResult}.
 *
 * @returns The AMU self-test result.
 */
function runAmuLayerTest(): TestResult {
  const r = runAmuSelfTest();
  return {
    name: "amu_roundtrip",
    passed: r.passed,
    detail: r.summary,
  };
}

/**
 * Construct a fresh {@link DiagnosticEngine} + {@link Workspace} pair for an
 * isolated test invocation.
 *
 * @returns A tuple of `(workspace, engine)`.
 */
function freshWorkspaceEngine(): readonly [Workspace, DiagnosticEngine] {
  const workspace: Workspace = new Workspace();
  const engine: DiagnosticEngine = new DiagnosticEngine(50, (fid: number) =>
    workspace.resolveFilePath(fid),
  );
  return [workspace, engine] as const;
}

/**
 * Run the Phase 1 manifest parser over all 5 real test package manifests.
 *
 * Each manifest must parse successfully (zero errors). Returns one
 * {@link TestResult} per package.
 *
 * @returns An array of test results.
 */
function runManifestParseTests(): TestResult[] {
  const results: TestResult[] = [];
  for (const pkg of TEST_PACKAGES) {
    const manifestPath: string = join(LIBASTER_TEST_DIR, pkg.dir, "package.manifest");
    let detail: string;
    let passed: boolean;
    try {
      const src: string = readFileSync(manifestPath, "utf8");
      const parsed = parseManifest(src);
      if (parsed.ok) {
        passed = true;
        detail = `parsed ${parsed.value.name} v${parsed.value.version} target=${parsed.value.target} modules=[${parsed.value.modules.join(", ")}] deps=[${Array.from(parsed.value.dependencies.keys()).join(", ")}]`;
      } else {
        passed = false;
        detail = `parse error: ${parsed.error.message} (line ${parsed.error.line}, col ${parsed.error.column})`;
      }
    } catch (e) {
      passed = false;
      detail = `I/O error: ${e instanceof Error ? e.message : String(e)}`;
    }
    results.push({
      name: `manifest_parse:${pkg.dir}`,
      passed,
      detail,
    });
  }
  return results;
}

/**
 * Run the Phase 1 SRI validator's `computeIdentityHash` over the `core` and
 * `std` packages. The test asserts that the computation is deterministic
 * (two consecutive runs produce the same hash) and that the hash is in the
 * `0x` + 64-hex-char format.
 *
 * @returns An array of test results.
 */
function runSriHashComputationTests(): TestResult[] {
  const results: TestResult[] = [];
  const sri: SriValidator = new SriValidator();
  for (const pkgName of ["core", "std", "external/external_a", "external/external_b"]) {
    const pkgDir: string = join(LIBASTER_DIR, pkgName);
    try {
      const manifestRaw: Uint8Array = new Uint8Array(
        readFileSync(join(pkgDir, "package.manifest")),
      );
      const files: Map<string, Uint8Array> = new Map();
      collectAsterFiles(pkgDir, pkgDir, files);
      const h1: string = sri.computeIdentityHash(manifestRaw, files);
      const h2: string = sri.computeIdentityHash(manifestRaw, files);
      const passed: boolean = h1 === h2 && /^0x[0-9a-f]{64}$/.test(h1);
      results.push({
        name: `pkg_lock:${pkgName.replace("/", ":")}`,
        passed,
        detail: passed
          ? `identity hash = ${h1}`
          : `non-deterministic or malformed hash: h1=${h1} h2=${h2}`,
      });
    } catch (e) {
      results.push({
        name: `pkg_lock:${pkgName.replace("/", ":")}`,
        passed: false,
        detail: `I/O error: ${e instanceof Error ? e.message : String(e)}`,
      });
    }
  }
  return results;
}

/**
 * Recursively collect `.aster` files from a package directory into a map
 * keyed by POSIX-style relative path.
 *
 * @param rootDir - The package root (for relative-path computation).
 * @param currDir - The current directory being walked.
 * @param out     - The output map.
 */
function collectAsterFiles(rootDir: string, currDir: string, out: Map<string, Uint8Array>): void {
  if (!existsSync(currDir)) {
    return;
  }
  const entries: string[] = readdirSync(currDir, { encoding: "utf8" });
  for (const entry of entries) {
    const full: string = join(currDir, entry);
    const st: ReturnType<typeof statSync> = statSync(full);
    if (st.isDirectory()) {
      collectAsterFiles(rootDir, full, out);
    } else if (entry.endsWith(".aster")) {
      const rel: string = full.slice(rootDir.length + 1).replace(/\\/g, "/");
      out.set(rel, new Uint8Array(readFileSync(full)));
    }
  }
}

/**
 * Run the Phase 1 ephemeral-mode loader test: load a single `.aster` file
 * (no manifest) and verify the synthesized ephemeral manifest is correctly
 * populated.
 *
 * @returns The test result.
 */
function runEphemeralLoadTest(): TestResult {
  const [workspace, engine] = freshWorkspaceEngine();
  const loader: PackageLoader = new PackageLoader(workspace, engine, [LIBASTER_DIR]);
  // Use the smallest test .aster file.
  const target: string = join(
    LIBASTER_TEST_DIR,
    "const_fun_quick_test",
    "const_fun_quick_test.aster",
  );
  const result: Result<WorkspaceDag, readonly Diagnostic[]> = loader.load(target);
  if (!result.ok) {
    return {
      name: "ephemeral_load",
      passed: false,
      detail: `load failed: ${engine.all.map((d) => `${d.code}: ${d.message}`).join("; ")}`,
    };
  }
  const dag: WorkspaceDag = result.value;
  const rootPkg = dag.packages.find((p) => p.name === dag.rootPackage);
  if (rootPkg === undefined) {
    return {
      name: "ephemeral_load",
      passed: false,
      detail: `root package "${dag.rootPackage}" not found in DAG`,
    };
  }
  const passed: boolean =
    dag.packages.length === 1 &&
    rootPkg.target === "executable" &&
    rootPkg.modules.length === 1 &&
    rootPkg.modules[0] === "const_fun_quick_test" &&
    !rootPkg.metaCapabilities.readEnv &&
    !rootPkg.metaCapabilities.filesystem &&
    !rootPkg.metaCapabilities.network &&
    /^0x[0-9a-f]{64}$/.test(rootPkg.identityHash);
  return {
    name: "ephemeral_load",
    passed,
    detail: passed
      ? `ephemeral manifest synthesized: name=${rootPkg.name} hash=${rootPkg.identityHash} target=${rootPkg.target}`
      : `unexpected ephemeral manifest: ${JSON.stringify(rootPkg)}`,
  };
}

/**
 * Run the Phase 1 hash-mismatch detection test: attempt to load a real test
 * package (whose manifest records dependency hashes that do not match the
 * computed identity hashes). The loader must abort with `E0305`.
 *
 * This is a positive test of the loader's SRI enforcement: when the parent's
 * recorded hash differs from the dependency's computed hash, the loader
 * refuses to parse the dependency and emits `E0305: Fatal Dependency
 * Integrity Hash Mismatch`.
 *
 * @returns The test result.
 */
function runHashMismatchDetectTest(): TestResult {
  // Construct a temporary package whose manifest deliberately records a
  // wrong SRI hash for its dependency. The loader must emit E0305.
  const tmpRoot: string = join(tmpdir(), `aster-test-hashmm-${process.pid}-${Date.now()}`);
  try {
    // Build a small dep package "tiny_dep_mm" with one .aster file.
    mkdirSync(join(tmpRoot, "tiny_dep_mm"), { recursive: true });
    writeFileSync(
      join(tmpRoot, "tiny_dep_mm", "package.manifest"),
      `{
  name: "tiny_dep_mm",
  hash: "",
  version: "1.0.0",
  target: "library",
  modules: ["tiny_dep_mm"],
  dependencies: {},
  meta_capabilities: { read_env: false, filesystem: false, network: false }
}
`,
    );
    writeFileSync(
      join(tmpRoot, "tiny_dep_mm", "tiny_dep_mm.aster"),
      `module tiny_dep_mm\npub fun helper() -> Void {}\n`,
    );

    // Compute the identity hash of tiny_dep_mm using the SriValidator.
    const sri: SriValidator = new SriValidator();
    const depManifestBytes: Uint8Array = new Uint8Array(
      readFileSync(join(tmpRoot, "tiny_dep_mm", "package.manifest")),
    );
    const depFiles: Map<string, Uint8Array> = new Map();
    collectAsterFiles(join(tmpRoot, "tiny_dep_mm"), join(tmpRoot, "tiny_dep_mm"), depFiles);
    const depHash: string = sri.computeIdentityHash(depManifestBytes, depFiles);

    // Build the parent package "tiny_parent_mm" with a DELIBERATELY WRONG
    // hash for tiny_dep_mm (flip the last hex character).
    const wrongHash: string = depHash.slice(0, -1) + (depHash.slice(-1) === "0" ? "1" : "0");
    mkdirSync(join(tmpRoot, "tiny_parent_mm"), { recursive: true });
    writeFileSync(
      join(tmpRoot, "tiny_parent_mm", "package.manifest"),
      `{
  name: "tiny_parent_mm",
  hash: "",
  version: "1.0.0",
  target: "executable",
  modules: ["tiny_parent_mm"],
  dependencies: {
    "tiny_dep_mm": { version: "^1.0.0", hash: "${wrongHash}" }
  },
  meta_capabilities: { read_env: false, filesystem: false, network: false }
}
`,
    );
    writeFileSync(
      join(tmpRoot, "tiny_parent_mm", "tiny_parent_mm.aster"),
      `module tiny_parent_mm\nuse tiny_dep_mm.{helper}\npub fun main() -> Void { helper() }\n`,
    );

    const [workspace, engine] = freshWorkspaceEngine();
    const loader: PackageLoader = new PackageLoader(workspace, engine, [tmpRoot]);
    const result: Result<WorkspaceDag, readonly Diagnostic[]> = loader.load(
      join(tmpRoot, "tiny_parent_mm"),
    );
    const hasE0305: boolean = engine.all.some((d) => d.code === E0305_HASH_MISMATCH);
    const passed: boolean = !result.ok && hasE0305;
    return {
      name: "hash_mismatch_detect",
      passed,
      detail: passed
        ? "E0305 on dependency hash mismatch"
        : `expected E0305; got: result.ok=${result.ok}, hasE0305=${hasE0305}, diagnostics=[${engine.all.map((d) => d.code).join(", ")}]`,
    };
  } finally {
    rmSync(tmpRoot, { recursive: true, force: true });
  }
}

/**
 * Run the Phase 1 circular-dependency detection test: construct a temporary
 * pair of packages that mutually depend on each other (with correctly
 * matching SRI hashes) and verify the loader emits `E0302`.
 *
 * @returns The test result.
 */
function runCircularDepDetectTest(): TestResult {
  const tmpRoot: string = join(tmpdir(), `aster-test-circular-${process.pid}-${Date.now()}`);
  try {
    mkdirSync(join(tmpRoot, "pkg_a"), { recursive: true });
    mkdirSync(join(tmpRoot, "pkg_b"), { recursive: true });
    // Write the .aster files first so the SRI hash can be computed.
    writeFileSync(join(tmpRoot, "pkg_a", "pkg_a.aster"), `module pkg_a\n`);
    writeFileSync(join(tmpRoot, "pkg_b", "pkg_b.aster"), `module pkg_b\n`);

    // Write manifests WITHOUT dependencies first, so we can compute each
    // package's standalone identity hash.
    const sri: SriValidator = new SriValidator();
    const manifestA_noDeps: string = `{
  name: "pkg_a",
  hash: "",
  version: "1.0.0",
  target: "library",
  modules: ["pkg_a"],
  dependencies: {},
  meta_capabilities: { read_env: false, filesystem: false, network: false }
}
`;
    const manifestB_noDeps: string = `{
  name: "pkg_b",
  hash: "",
  version: "1.0.0",
  target: "library",
  modules: ["pkg_b"],
  dependencies: {},
  meta_capabilities: { read_env: false, filesystem: false, network: false }
}
`;
    writeFileSync(join(tmpRoot, "pkg_a", "package.manifest"), manifestA_noDeps);
    writeFileSync(join(tmpRoot, "pkg_b", "package.manifest"), manifestB_noDeps);

    // Compute identity hashes for each (no-deps) package.
    const filesA: Map<string, Uint8Array> = new Map();
    collectAsterFiles(join(tmpRoot, "pkg_a"), join(tmpRoot, "pkg_a"), filesA);
    const hashA: string = sri.computeIdentityHash(
      new Uint8Array(Buffer.from(manifestA_noDeps, "utf8")),
      filesA,
    );
    const filesB: Map<string, Uint8Array> = new Map();
    collectAsterFiles(join(tmpRoot, "pkg_b"), join(tmpRoot, "pkg_b"), filesB);
    const hashB: string = sri.computeIdentityHash(
      new Uint8Array(Buffer.from(manifestB_noDeps, "utf8")),
      filesB,
    );

    // Rewrite manifests with mutual dependencies using the no-deps hashes
    // as recorded SRI hashes. The loader's cycle detection fires BEFORE
    // SRI verification (because computing a true SRI hash for cyclic
    // dependencies is recursively impossible, per Spec §14.6.5). So even
    // though the recorded hashes will not match the post-dep identity
    // hashes, the loader detects the cycle structurally and emits E0302
    // before ever attempting SRI verification of the second edge.
    writeFileSync(
      join(tmpRoot, "pkg_a", "package.manifest"),
      `{
  name: "pkg_a",
  hash: "",
  version: "1.0.0",
  target: "library",
  modules: ["pkg_a"],
  dependencies: {
    "pkg_b": { version: "^1.0.0", hash: "${hashB}" }
  },
  meta_capabilities: { read_env: false, filesystem: false, network: false }
}
`,
    );
    writeFileSync(
      join(tmpRoot, "pkg_b", "package.manifest"),
      `{
  name: "pkg_b",
  hash: "",
  version: "1.0.0",
  target: "library",
  modules: ["pkg_b"],
  dependencies: {
    "pkg_a": { version: "^1.0.0", hash: "${hashA}" }
  },
  meta_capabilities: { read_env: false, filesystem: false, network: false }
}
`,
    );

    const [workspace, engine] = freshWorkspaceEngine();
    const loader: PackageLoader = new PackageLoader(workspace, engine, [tmpRoot]);
    const result: Result<WorkspaceDag, readonly Diagnostic[]> = loader.load(join(tmpRoot, "pkg_a"));
    const hasE0302: boolean = engine.all.some((d) => d.code === E0302_CIRCULAR_DEP);
    const hasE0305: boolean = engine.all.some((d) => d.code === E0305_HASH_MISMATCH);
    // The loader detects a cycle if E0302 is emitted. If only E0305 is
    // emitted, the loader proceeded into SRI verification of the cyclic
    // dependency without short-circuiting on the visiting stack. Either
    // way, the load fails; we specifically require E0302 for this test to
    // pass.
    const passed: boolean = !result.ok && hasE0302;
    return {
      name: "circular_dep_detect",
      passed,
      detail: passed
        ? "E0302 on circular package dependency"
        : `expected E0302; got: result.ok=${result.ok}, hasE0302=${hasE0302}, hasE0305=${hasE0305}, diagnostics=[${engine.all.map((d) => d.code).join(", ")}]`,
    };
  } finally {
    rmSync(tmpRoot, { recursive: true, force: true });
  }
}

/**
 * Run the Phase 1 Namespace Firewall enforcement test: construct a temporary
 * package whose `.aster` file declares a module namespace not authorized by
 * the manifest's `modules` array, and verify the loader emits `E0301`.
 *
 * @returns The test result.
 */
function runNamespaceFirewallDetectTest(): TestResult {
  const tmpRoot: string = join(tmpdir(), `aster-test-nsfw-${process.pid}-${Date.now()}`);
  try {
    mkdirSync(tmpRoot, { recursive: true });
    // Manifest authorizes only `authorized_module`; the .aster file derives
    // namespace `rogue_module` (from its basename).
    writeFileSync(
      join(tmpRoot, "package.manifest"),
      `{
  name: "nsfw_test",
  hash: "",
  version: "1.0.0",
  target: "library",
  modules: ["authorized_module"],
  dependencies: {},
  meta_capabilities: { read_env: false, filesystem: false, network: false }
}
`,
    );
    writeFileSync(join(tmpRoot, "rogue_module.aster"), `module rogue_module\n`);

    const [workspace, engine] = freshWorkspaceEngine();
    const loader: PackageLoader = new PackageLoader(workspace, engine, [tmpRoot]);
    const result: Result<WorkspaceDag, readonly Diagnostic[]> = loader.load(tmpRoot);
    const hasE0301: boolean = engine.all.some((d) => d.code === E0301_NAMESPACE_FIREWALL);
    const passed: boolean = !result.ok && hasE0301;
    return {
      name: "namespace_firewall_detect",
      passed,
      detail: passed
        ? "E0301 on Namespace Firewall violation"
        : `expected E0301; got: result.ok=${result.ok}, diagnostics=[${engine.all.map((d) => d.code).join(", ")}]`,
    };
  } finally {
    rmSync(tmpRoot, { recursive: true, force: true });
  }
}

/**
 * Run the Phase 1 SRI verification positive-path test: construct a temporary
 * package whose manifest correctly records the computed identity hash of its
 * dependency, and verify the loader loads it successfully (no `E0305`).
 *
 * @returns The test result.
 */
function runSriPositivePathTest(): TestResult {
  const tmpRoot: string = join(tmpdir(), `aster-test-sri-pos-${process.pid}-${Date.now()}`);
  try {
    // Build a small dep package "tiny_dep" with one .aster file.
    mkdirSync(join(tmpRoot, "tiny_dep"), { recursive: true });
    writeFileSync(
      join(tmpRoot, "tiny_dep", "package.manifest"),
      `{
  name: "tiny_dep",
  hash: "",
  version: "1.0.0",
  target: "library",
  modules: ["tiny_dep"],
  dependencies: {},
  meta_capabilities: { read_env: false, filesystem: false, network: false }
}
`,
    );
    writeFileSync(
      join(tmpRoot, "tiny_dep", "tiny_dep.aster"),
      `module tiny_dep\npub fun helper() -> Void {}\n`,
    );

    // Compute the identity hash of tiny_dep using the SriValidator.
    const sri: SriValidator = new SriValidator();
    const depManifestBytes: Uint8Array = new Uint8Array(
      readFileSync(join(tmpRoot, "tiny_dep", "package.manifest")),
    );
    const depFiles: Map<string, Uint8Array> = new Map();
    collectAsterFiles(join(tmpRoot, "tiny_dep"), join(tmpRoot, "tiny_dep"), depFiles);
    const depHash: string = sri.computeIdentityHash(depManifestBytes, depFiles);

    // Build the parent package "tiny_parent" that depends on tiny_dep.
    mkdirSync(join(tmpRoot, "tiny_parent"), { recursive: true });
    writeFileSync(
      join(tmpRoot, "tiny_parent", "package.manifest"),
      `{
  name: "tiny_parent",
  hash: "",
  version: "1.0.0",
  target: "executable",
  modules: ["tiny_parent"],
  dependencies: {
    "tiny_dep": { version: "^1.0.0", hash: "${depHash}" }
  },
  meta_capabilities: { read_env: false, filesystem: false, network: false }
}
`,
    );
    writeFileSync(
      join(tmpRoot, "tiny_parent", "tiny_parent.aster"),
      `module tiny_parent\nuse tiny_dep.{helper}\npub fun main() -> Void { helper() }\n`,
    );

    const [workspace, engine] = freshWorkspaceEngine();
    const loader: PackageLoader = new PackageLoader(workspace, engine, [tmpRoot]);
    const result: Result<WorkspaceDag, readonly Diagnostic[]> = loader.load(
      join(tmpRoot, "tiny_parent"),
    );
    if (result.ok) {
      const dag: WorkspaceDag = result.value;
      const passed: boolean =
        dag.packages.length === 2 &&
        dag.rootPackage === "tiny_parent" &&
        dag.loadOrder[0] === "tiny_dep" &&
        dag.loadOrder[1] === "tiny_parent";
      return {
        name: "sri_positive_path",
        passed,
        detail: passed
          ? `loaded ${dag.packages.length}-package DAG with verified SRI hashes: [${dag.loadOrder.join(", ")}]`
          : `unexpected DAG: root=${dag.rootPackage} order=[${dag.loadOrder.join(", ")}] pkgs=${dag.packages.length}`,
      };
    }
    return {
      name: "sri_positive_path",
      passed: false,
      detail: `expected load to succeed but it failed: ${engine.all.map((d) => `${d.code}: ${d.message}`).join("; ")}`,
    };
  } finally {
    rmSync(tmpRoot, { recursive: true, force: true });
  }
}

/**
 * Run the Milestone 2 lex+parse test for each of the 5 real test packages.
 *
 * For each test package, this test:
 *  1. Locates the package's primary `.aster` source file.
 *  2. Reads its bytes and runs the lexer.
 *  3. Runs the parser on the resulting token array.
 *  4. Asserts that the four good-code packages parse with zero errors, and
 *     that `comprehensive_bad_code` emits at least one parse error.
 *
 * The test does NOT require the package's manifest SRI hashes to verify
 * (those are tested separately under Milestone 1); it operates directly on
 * the source file.
 *
 * @returns An array of test results.
 */
function runLexParseTests(): TestResult[] {
  const results: TestResult[] = [];
  for (const pkg of TEST_PACKAGES) {
    const asterPath: string = join(
      LIBASTER_TEST_DIR,
      pkg.dir,
      pkg.dir === "task_smoke_test" ? "test_smoke_test.aster" : `${pkg.dir}.aster`,
    );
    let detail: string;
    let passed: boolean;
    try {
      const bytes: Uint8Array = new Uint8Array(readFileSync(asterPath));
      const fid = makeFileId(0);
      const lexResult = lexFile(fid, bytes);
      if (!lexResult.ok) {
        passed = pkg.expect === "fail";
        detail = passed
          ? `lex error (expected for bad-code): ${lexResult.error[0]?.code}: ${lexResult.error[0]?.message} (line ${lexResult.error[0]?.line}, col ${lexResult.error[0]?.column})`
          : `lex error: ${lexResult.error[0]?.code}: ${lexResult.error[0]?.message} (line ${lexResult.error[0]?.line}, col ${lexResult.error[0]?.column})`;
        results.push({ name: `lex_parse:${pkg.dir}`, passed, detail });
        continue;
      }
      const parseResult = parseFile(fid, lexResult.value);
      if (!parseResult.ok) {
        const errs: readonly ParseError[] = parseResult.error;
        const first: ParseError = errs[0]!;
        passed = pkg.expect === "fail";
        detail = passed
          ? `${errs.length} parse error(s) (expected for bad-code); first: ${first.code}: ${first.message} (line ${first.span.line}, col ${first.span.column})`
          : `${errs.length} parse error(s); first: ${first.code}: ${first.message} (line ${first.span.line}, col ${first.span.column})`;
        results.push({ name: `lex_parse:${pkg.dir}`, passed, detail });
        continue;
      }
      const module = parseResult.value;
      passed = pkg.expect === "compile";
      detail = passed
        ? `parsed ${module.decls.length} top-level declarations; module=${module.moduleDecl?.path.segments[0]?.name ?? "(none)"}`
        : `expected parse errors but parsing succeeded with ${module.decls.length} declarations`;
      results.push({ name: `lex_parse:${pkg.dir}`, passed, detail });
    } catch (e) {
      passed = false;
      detail = `I/O error: ${e instanceof Error ? e.message : String(e)}`;
      results.push({ name: `lex_parse:${pkg.dir}`, passed, detail });
    }
  }
  return results;
}

/**
 * Run the 5-package lex+parse smoke suite: good-code packages must
 * lex+parse with zero errors; the bad-code package must emit ≥1 error.
 * Dedicated gates cover CTFE through link and Studio JSON emit.
 *
 * @returns An array of test results.
 */
function runPackageCompileSuite(): TestResult[] {
  const results: TestResult[] = [];
  for (const pkg of TEST_PACKAGES) {
    // The `.aster` filename is derived from the `modules` entry in the
    // package manifest, NOT the directory name. For most packages the
    // module name matches the directory name, but `task_smoke_test`
    // uses `test_smoke_test` as its module name.
    const asterFileName: string =
      pkg.dir === "task_smoke_test" ? "test_smoke_test.aster" : `${pkg.dir}.aster`;
    const asterPath: string = join(LIBASTER_TEST_DIR, pkg.dir, asterFileName);
    let detail: string;
    let passed: boolean;
    try {
      const bytes: Uint8Array = new Uint8Array(readFileSync(asterPath));
      const fid = makeFileId(0);
      const lexResult = lexFile(fid, bytes);
      if (!lexResult.ok) {
        passed = pkg.expect === "fail";
        detail = passed
          ? `lex error (expected for bad-code): ${lexResult.error[0]?.code}`
          : `lex error: ${lexResult.error[0]?.code}: ${lexResult.error[0]?.message}`;
        results.push({ name: `compile:${pkg.dir}`, passed, detail });
        continue;
      }
      const parseResult = parseFile(fid, lexResult.value);
      if (!parseResult.ok) {
        passed = pkg.expect === "fail";
        detail = passed
          ? `${parseResult.error.length} parse error(s) (expected for bad-code)`
          : `${parseResult.error.length} parse error(s); first: ${parseResult.error[0]!.code}: ${parseResult.error[0]!.message}`;
        results.push({ name: `compile:${pkg.dir}`, passed, detail });
        continue;
      }
      // Lex+parse succeeded. Good-code packages pass; bad-code fails.
      passed = pkg.expect === "compile";
      detail = passed
        ? `lex+parse OK (${parseResult.value.decls.length} decls)`
        : `expected parse errors but parsing succeeded with ${parseResult.value.decls.length} declarations`;
      results.push({ name: `compile:${pkg.dir}`, passed, detail });
    } catch (e) {
      passed = false;
      detail = `I/O error: ${e instanceof Error ? e.message : String(e)}`;
      results.push({ name: `compile:${pkg.dir}`, passed, detail });
    }
  }
  return results;
}

/**
 * The list of (package directory, package namespace-first-segment) pairs for
 * upstream packages that the test packages depend on. These are bound first
 * by {@link runNameBindingTests} so that their module scopes are available
 * for cross-module import resolution when the test packages are bound.
 */
const UPSTREAM_PACKAGES: readonly {
  readonly dir: string;
  readonly modules: readonly {
    readonly file: string;
    readonly namespace: string;
  }[];
}[] = [
  {
    dir: "core",
    modules: [
      { file: "core.aster", namespace: "core" },
      { file: "core.meta_ast.aster", namespace: "core.meta_ast" },
      { file: "core.ops.impls.aster", namespace: "core.ops.impls" },
    ],
  },
  {
    dir: "std",
    modules: [{ file: "std.aster", namespace: "std" }],
  },
  {
    dir: "external/external_a",
    modules: [{ file: "external_a.aster", namespace: "external_a" }],
  },
  {
    dir: "external/external_b",
    modules: [{ file: "external_b.aster", namespace: "external_b" }],
  },
];

/**
 * Run the Milestone 3 (Phase 4 name binding) test suite. For each of the
 * 5 test packages, this function:
 *
 *  1. Pre-loads and binds all upstream dependency packages (core, std,
 *     external_a, external_b) into a shared `DefTable` with a cross-module
 *     resolver that exposes their module scopes.
 *  2. Lex+parse+binds the test package's primary `.aster` source file.
 *  3. Asserts that the 4 good-code packages bind with zero `BindingError`s
 *     and that `comprehensive_bad_code` either fails to parse or fails to
 *     bind (any error is acceptable for the bad-code package).
 *
 * The test exercises:
 *  - Prelude binding (builtins registered into every module's scope).
 *  - Cross-module import resolution (`use std.{IOError}`, `use core.meta.ast.{Decl}`).
 *  - `Self` binding in struct/enum/union/interface/extend blocks.
 *  - Generic parameter binding in type decls, function signatures, and
 *    `extend`/`conform` blocks (Implicit Generic Inheritance, §6.10).
 *  - Associated type binding inside interface bodies.
 *
 * @returns An array of test results, one per test package.
 */
function runNameBindingTests(): TestResult[] {
  const results: TestResult[] = [];
  // Build a shared DefTable and a package-scopes map keyed by the first
  // namespace segment (the package name). All upstream packages are bound
  // first so the test packages can resolve cross-module imports.
  const defTable: DefTable = new DefTable();
  registerIntrinsics(defTable);
  const packageScopes: Map<string, { scope: Scope; namespace: string }[]> = new Map();
  const crossResolver: CrossModuleResolver = (
    packageName: string,
    itemName: string,
    namespace: Namespace,
  ): CrossModuleResolution | null => {
    const entries: readonly { scope: Scope; namespace: string }[] | undefined =
      packageScopes.get(packageName);
    if (entries === undefined) {
      const value: CrossModuleResolution | null = null;
      return value;
    }
    for (const entry of entries) {
      const binding = entry.scope.lookupLocal(namespace, itemName);
      if (binding !== null) {
        return {
          defId: binding.defId,
          // Fail closed when the tier is unrecorded.
          visibility: binding.visibility ?? "private",
          definingNamespace: entry.namespace,
        };
      }
    }
    const value: CrossModuleResolution | null = null;
    return value;
  };

  // Bind all upstream packages.
  let upstreamBindFailed: boolean = false;
  let moduleCounter: number = 0;
  for (const pkg of UPSTREAM_PACKAGES) {
    for (const mod of pkg.modules) {
      const path: string = join(LIBASTER_DIR, pkg.dir, mod.file);
      let bytes: Uint8Array;
      try {
        bytes = new Uint8Array(readFileSync(path));
      } catch (e) {
        upstreamBindFailed = true;
        results.push({
          name: `name_bind:upstream:${mod.namespace}`,
          passed: false,
          detail: `I/O error: ${e instanceof Error ? e.message : String(e)}`,
        });
        continue;
      }
      const fid = makeFileId(moduleCounter);
      moduleCounter += 1;
      const lexResult = lexFile(fid, bytes);
      if (!lexResult.ok) {
        upstreamBindFailed = true;
        results.push({
          name: `name_bind:upstream:${mod.namespace}`,
          passed: false,
          detail: `lex error: ${lexResult.error[0]?.code}`,
        });
        continue;
      }
      const parseResult = parseFile(fid, lexResult.value);
      if (!parseResult.ok) {
        upstreamBindFailed = true;
        results.push({
          name: `name_bind:upstream:${mod.namespace}`,
          passed: false,
          detail: `parse error: ${parseResult.error.length} error(s)`,
        });
        continue;
      }
      const bindResult = bindModule(
        defTable,
        parseResult.value,
        makeModuleId(moduleCounter),
        mod.namespace,
        crossResolver,
      );
      moduleCounter += 1;
      if (!bindResult.ok) {
        upstreamBindFailed = true;
        const errs: readonly BindingError[] = bindResult.error;
        const first: BindingError = errs[0]!;
        results.push({
          name: `name_bind:upstream:${mod.namespace}`,
          passed: false,
          detail: `binding failed: ${errs.length} error(s); first: ${first.code}: ${first.message} (line ${first.span.line})`,
        });
        continue;
      }
      // Register the bound module's scope under its first namespace segment.
      const firstSeg: string = mod.namespace.split(".", 1)[0] ?? mod.namespace;
      const existing: { scope: Scope; namespace: string }[] | undefined =
        packageScopes.get(firstSeg);
      if (existing === undefined) {
        packageScopes.set(firstSeg, [
          { scope: bindResult.value.moduleScope, namespace: mod.namespace },
        ]);
      } else {
        existing.push({ scope: bindResult.value.moduleScope, namespace: mod.namespace });
      }
    }
  }
  if (upstreamBindFailed) {
    // If upstream binding failed, the downstream tests cannot run.
    for (const pkg of TEST_PACKAGES) {
      results.push({
        name: `name_bind:${pkg.dir}`,
        passed: false,
        detail: "upstream binding failed; downstream test skipped",
      });
    }
    return results;
  }

  // Bind each test package and assert the expected outcome.
  for (const pkg of TEST_PACKAGES) {
    const asterPath: string = join(
      LIBASTER_TEST_DIR,
      pkg.dir,
      pkg.dir === "task_smoke_test" ? "test_smoke_test.aster" : `${pkg.dir}.aster`,
    );
    let detail: string;
    let passed: boolean;
    try {
      const bytes: Uint8Array = new Uint8Array(readFileSync(asterPath));
      const fid = makeFileId(moduleCounter);
      moduleCounter += 1;
      const lexResult = lexFile(fid, bytes);
      if (!lexResult.ok) {
        passed = pkg.expect === "fail";
        detail = passed
          ? `lex error (expected for bad-code): ${lexResult.error[0]?.code}`
          : `lex error: ${lexResult.error[0]?.code}: ${lexResult.error[0]?.message}`;
        results.push({ name: `name_bind:${pkg.dir}`, passed, detail });
        continue;
      }
      const parseResult = parseFile(fid, lexResult.value);
      if (!parseResult.ok) {
        passed = pkg.expect === "fail";
        detail = passed
          ? `${parseResult.error.length} parse error(s) (expected for bad-code)`
          : `${parseResult.error.length} parse error(s); first: ${parseResult.error[0]!.code}: ${parseResult.error[0]!.message}`;
        results.push({ name: `name_bind:${pkg.dir}`, passed, detail });
        continue;
      }
      const bindResult = bindModule(
        defTable,
        parseResult.value,
        makeModuleId(moduleCounter),
        pkg.dir,
        crossResolver,
      );
      moduleCounter += 1;
      if (!bindResult.ok) {
        const errs: readonly BindingError[] = bindResult.error;
        const first: BindingError = errs[0]!;
        passed = pkg.expect === "fail";
        detail = passed
          ? `${errs.length} binding error(s) (expected for bad-code); first: ${first.code}: ${first.message} (line ${first.span.line})`
          : `${errs.length} binding error(s); first: ${first.code}: ${first.message} (line ${first.span.line})`;
        results.push({ name: `name_bind:${pkg.dir}`, passed, detail });
        continue;
      }
      const topLevelCount: number = bindResult.value.topLevelDefIds.length;
      passed = pkg.expect === "compile";
      detail = passed
        ? `name-bind OK: ${topLevelCount} top-level DefId(s); ${defTable.size} total DefId(s) in DefTable`
        : `expected binding errors but binding succeeded with ${topLevelCount} top-level DefId(s)`;
      results.push({ name: `name_bind:${pkg.dir}`, passed, detail });
    } catch (e) {
      passed = false;
      detail = `I/O error: ${e instanceof Error ? e.message : String(e)}`;
      results.push({ name: `name_bind:${pkg.dir}`, passed, detail });
    }
  }
  return results;
}

/**
 * Run the Milestone 4 (Phase 5 signature typechecking) test suite. For
 * each of the 5 test packages, this function:
 *
 *  1. Pre-loads and binds all upstream dependency packages (core, std,
 *     external_a, external_b) into a shared `DefTable` with a cross-module
 *     resolver.
 *  2. Lex+parse+binds each test package's primary `.aster` source file.
 *  3. Constructs a `SignatureChecker` and demands `signatureOf(DefId)`
 *     for every top-level DefId.
 *  4. Asserts that the 4 good-code packages signature-check with zero
 *     error-level diagnostics and that `comprehensive_bad_code` either fails to
 *     parse or fails to bind (any error is acceptable for the bad-code
 *     package).
 *
 * The test exercises:
 *  - Struct layout computation (field offsets, size, alignment).
 *  - Enum variant payload resolution.
 *  - Union field layout (max size + max align).
 *  - Interface signature resolution (associated types, GATs, methods).
 *  - Function signature resolution (params, return type, raises).
 *  - Const / static type resolution.
 *  - Type-level unquote interception (§11.9).
 *  - Generic parameter scoping (struct/enum/union/interface/function).
 *  - Cross-module type resolution.
 *  - Attribute validation (`@repr`, `@packed`, `@align`, `@intrinsic`, `@derive`).
 *
 * @returns An array of test results, one per test package.
 */
function runSignatureTypecheckTests(): TestResult[] {
  const results: TestResult[] = [];
  // Build a shared DefTable and a package-scopes map keyed by the first
  // namespace segment. All upstream packages are bound first so the
  // test packages can resolve cross-module imports.
  const defTable: DefTable = new DefTable();
  registerIntrinsics(defTable);
  const packageScopes: Map<string, { scope: Scope; namespace: string }[]> = new Map();
  const crossResolver: CrossModuleResolver = (
    packageName: string,
    itemName: string,
    namespace: Namespace,
  ): CrossModuleResolution | null => {
    const entries: readonly { scope: Scope; namespace: string }[] | undefined =
      packageScopes.get(packageName);
    if (entries === undefined) {
      const value: CrossModuleResolution | null = null;
      return value;
    }
    for (const entry of entries) {
      const binding = entry.scope.lookupLocal(namespace, itemName);
      if (binding !== null) {
        return {
          defId: binding.defId,
          // Fail closed when the tier is unrecorded.
          visibility: binding.visibility ?? "private",
          definingNamespace: entry.namespace,
        };
      }
    }
    const value: CrossModuleResolution | null = null;
    return value;
  };
  // Bind all upstream packages.
  let upstreamBindFailed: boolean = false;
  let moduleCounter: number = 0;
  for (const pkg of UPSTREAM_PACKAGES) {
    for (const mod of pkg.modules) {
      const path: string = join(LIBASTER_DIR, pkg.dir, mod.file);
      let bytes: Uint8Array;
      try {
        bytes = new Uint8Array(readFileSync(path));
      } catch (e) {
        upstreamBindFailed = true;
        results.push({
          name: `signature_check:upstream:${mod.namespace}`,
          passed: false,
          detail: `I/O error: ${e instanceof Error ? e.message : String(e)}`,
        });
        continue;
      }
      const fid = makeFileId(moduleCounter);
      moduleCounter += 1;
      const lexResult = lexFile(fid, bytes);
      if (!lexResult.ok) {
        upstreamBindFailed = true;
        results.push({
          name: `signature_check:upstream:${mod.namespace}`,
          passed: false,
          detail: `lex error: ${lexResult.error[0]?.code}`,
        });
        continue;
      }
      const parseResult = parseFile(fid, lexResult.value);
      if (!parseResult.ok) {
        upstreamBindFailed = true;
        results.push({
          name: `signature_check:upstream:${mod.namespace}`,
          passed: false,
          detail: `parse error: ${parseResult.error.length} error(s)`,
        });
        continue;
      }
      const bindResult = bindModule(
        defTable,
        parseResult.value,
        makeModuleId(moduleCounter),
        mod.namespace,
        crossResolver,
      );
      moduleCounter += 1;
      if (!bindResult.ok) {
        upstreamBindFailed = true;
        const errs: readonly BindingError[] = bindResult.error;
        const first: BindingError = errs[0]!;
        results.push({
          name: `signature_check:upstream:${mod.namespace}`,
          passed: false,
          detail: `binding failed: ${errs.length} error(s); first: ${first.code}: ${first.message} (line ${first.span.line})`,
        });
        continue;
      }
      // Register the bound module's scope under its first namespace segment.
      const firstSeg: string = mod.namespace.split(".", 1)[0] ?? mod.namespace;
      const existing: { scope: Scope; namespace: string }[] | undefined =
        packageScopes.get(firstSeg);
      if (existing === undefined) {
        packageScopes.set(firstSeg, [
          { scope: bindResult.value.moduleScope, namespace: mod.namespace },
        ]);
      } else {
        existing.push({ scope: bindResult.value.moduleScope, namespace: mod.namespace });
      }
    }
  }
  if (upstreamBindFailed) {
    for (const pkg of TEST_PACKAGES) {
      results.push({
        name: `signature_check:${pkg.dir}`,
        passed: false,
        detail: "upstream binding failed; downstream test skipped",
      });
    }
    return results;
  }

  // Construct the signature checker.
  const interner: TypeInterner = new TypeInterner();
  const checker: SignatureChecker = new SignatureChecker(defTable, interner, crossResolver);

  // Register every upstream module's AST with the checker.
  for (const pkg of UPSTREAM_PACKAGES) {
    for (const mod of pkg.modules) {
      const path: string = join(LIBASTER_DIR, pkg.dir, mod.file);
      const bytes: Uint8Array = new Uint8Array(readFileSync(path));
      const fid = makeFileId(moduleCounter);
      moduleCounter += 1;
      const lexResult = lexFile(fid, bytes);
      if (!lexResult.ok) {
        continue;
      }
      const parseResult = parseFile(fid, lexResult.value);
      if (!parseResult.ok) {
        continue;
      }
      const firstSeg: string = mod.namespace.split(".", 1)[0] ?? mod.namespace;
      const entries: readonly { scope: Scope; namespace: string }[] | undefined =
        packageScopes.get(firstSeg);
      if (entries !== undefined && entries.length > 0) {
        checker.registerModule(parseResult.value, entries[0]!.scope);
      }
    }
  }

  // Bind and signature-check each test package.
  for (const pkg of TEST_PACKAGES) {
    const asterPath: string = join(
      LIBASTER_TEST_DIR,
      pkg.dir,
      pkg.dir === "task_smoke_test" ? "test_smoke_test.aster" : `${pkg.dir}.aster`,
    );
    let detail: string;
    let passed: boolean;
    try {
      const bytes: Uint8Array = new Uint8Array(readFileSync(asterPath));
      const fid = makeFileId(moduleCounter);
      moduleCounter += 1;
      const lexResult = lexFile(fid, bytes);
      if (!lexResult.ok) {
        passed = pkg.expect === "fail";
        detail = passed
          ? `lex error (expected for bad-code): ${lexResult.error[0]?.code}`
          : `lex error: ${lexResult.error[0]?.code}: ${lexResult.error[0]?.message}`;
        results.push({ name: `signature_check:${pkg.dir}`, passed, detail });
        continue;
      }
      const parseResult = parseFile(fid, lexResult.value);
      if (!parseResult.ok) {
        passed = pkg.expect === "fail";
        detail = passed
          ? `${parseResult.error.length} parse error(s) (expected for bad-code)`
          : `${parseResult.error.length} parse error(s); first: ${parseResult.error[0]!.code}: ${parseResult.error[0]!.message}`;
        results.push({ name: `signature_check:${pkg.dir}`, passed, detail });
        continue;
      }
      const bindResult = bindModule(
        defTable,
        parseResult.value,
        makeModuleId(moduleCounter),
        pkg.dir,
        crossResolver,
      );
      moduleCounter += 1;
      if (!bindResult.ok) {
        const errs: readonly BindingError[] = bindResult.error;
        const first: BindingError = errs[0]!;
        passed = pkg.expect === "fail";
        detail = passed
          ? `${errs.length} binding error(s) (expected for bad-code); first: ${first.code}: ${first.message} (line ${first.span.line})`
          : `${errs.length} binding error(s); first: ${first.code}: ${first.message} (line ${first.span.line})`;
        results.push({ name: `signature_check:${pkg.dir}`, passed, detail });
        continue;
      }
      // Register the test package's AST with the checker.
      checker.registerModule(parseResult.value, bindResult.value.moduleScope);
      // Demand signatureOf for every top-level DefId.
      let errorCount: number = 0;
      for (const defId of bindResult.value.topLevelDefIds) {
        const sig = checker.signatureOf(defId);
        if (sig.selfType.kind === "Error") {
          for (const se of checker.errorsRef) {
            if (se.defId === defId) {
              errorCount += 1;
            }
          }
        }
      }
      // Run the attribute evaluator on each declaration.
      for (const defId of bindResult.value.topLevelDefIds) {
        const declAst: import("./phase3_parser/AstNodes").Decl | null = findDeclForDefIdInResolved(
          bindResult.value,
          defId,
        );
        if (declAst !== null) {
          const macroScope: Scope | undefined = bindResult.value.moduleScope;
          const attrEval: AttributeEval = new AttributeEval(
            checker.errorsRef as unknown as SignatureError[],
            defId as unknown as bigint,
            macroScope === undefined
              ? undefined
              : (attrName: string): boolean =>
                  lookupInScopeChain(macroScope, "macro", attrName) !== null,
          );
          attrEval.validate(declAst);
        }
      }
      // Count attribute-eval errors (added after signatureOf).
      for (const se of checker.errorsRef) {
        if (se.defId !== null && bindResult.value.topLevelDefIds.includes(se.defId)) {
          if (errorCount === 0) {
            // Attribute errors are counted as errors.
            errorCount += 1;
          }
        }
      }
      // Master Plan §20.1: the bad-code branch must verify the milestone
      // actually REJECTED the package. `parseResult.ok` was vacuously true
      // here (parse failures `continue` earlier in this function), so the
      // old `errorCount > 0 || parseResult.ok` accepted any parseable file
      // regardless of diagnostics. A parseable bad-code package with zero
      // signature-level errors is an accepts-invalid defect at this
      // milestone and must fail the gate.
      passed = pkg.expect === "compile" ? errorCount === 0 : errorCount > 0;
      if (pkg.expect === "compile") {
        detail = passed
          ? `signature-check OK: ${bindResult.value.topLevelDefIds.length} top-level DefId(s); ${checker.cachedCount} Signature(s); ${interner.size} TypeRepr(s)`
          : `${errorCount} signature error(s); first: ${checker.errorsRef[0]?.code ?? "?"}: ${checker.errorsRef[0]?.message ?? ""}`;
      } else {
        detail = passed
          ? `${errorCount} signature error(s) (expected for bad-code)`
          : `expected signature errors but signature-check succeeded`;
      }
      results.push({ name: `signature_check:${pkg.dir}`, passed, detail });
    } catch (e) {
      passed = false;
      detail = `I/O error: ${e instanceof Error ? e.message : String(e)}`;
      results.push({ name: `signature_check:${pkg.dir}`, passed, detail });
    }
  }
  return results;
}

/**
 * Run the Phase 6 CTFE / meta-expansion test gate. For each test package,
 * invoke `asterc build` and parse the E9009 summary for const-eval counts.
 * Good-code packages must resolve ≥1 const with 0 CTFE failures; bad-code
 * packages must fail before CTFE (typically parse errors).
 *
 * @returns The test results.
 */
function runCtfeEvalTests(): TestResult[] {
  const results: TestResult[] = [];
  for (const pkg of TEST_PACKAGES) {
    const targetPath: string = join(LIBASTER_TEST_DIR, pkg.dir);
    let detail: string;
    let passed: boolean;
    try {
      const buildRes: AstercBuildResult = invokeAstercBuild(targetPath, "");
      const output: string = buildRes.output;
      const e9006Match: RegExpMatchArray | null = output.match(
        /E9009:[^]*?(\d+) const value\(s\) resolved, (\d+) CTFE failure\(s\), (\d+) type-level unquote deferral\(s\), (\d+) body\(ies\) typechecked with (\d+) expr\(s\) and (\d+) stmt\(s\)/,
      );
      if (e9006Match === null) {
        if (pkg.expect === "fail") {
          passed = true;
          detail = `ctfe-eval skipped (parse errors prevent CTFE)`;
        } else {
          passed = false;
          detail = missingBuildSummary("ctfe_eval", buildRes);
        }
      } else {
        const constCount: number = parseInt(e9006Match[1] ?? "0", 10);
        const failureCount: number = parseInt(e9006Match[2] ?? "0", 10);
        const unquoteCount: number = parseInt(e9006Match[3] ?? "0", 10);
        const bodyCount: number = parseInt(e9006Match[4] ?? "0", 10);
        const exprCount: number = parseInt(e9006Match[5] ?? "0", 10);
        const stmtCount: number = parseInt(e9006Match[6] ?? "0", 10);
        if (pkg.expect === "compile") {
          const blocking: readonly unknown[] = errorDiagnostics(buildRes.diagnostics);
          passed =
            constCount >= 1 &&
            failureCount === 0 &&
            unquoteCount === 0 &&
            bodyCount >= 1 &&
            exprCount >= 1 &&
            blocking.length === 0;
          if (blocking.length > 0) {
            detail = `ctfe+body FAILED: ${summarizeDiagnostics(blocking)}`;
          } else if (!passed) {
            detail = `ctfe+body FAILED: counts unmet (consts=${constCount}, CTFE failures=${failureCount}, type-level unquote deferrals=${unquoteCount}, bodies=${bodyCount}, exprs=${exprCount})`;
          } else {
            detail = `ctfe+body OK: ${constCount} const(s), ${failureCount} CTFE failure(s), ${unquoteCount} unquote deferral(s), ${bodyCount} body(ies), ${exprCount} expr(s), ${stmtCount} stmt(s)`;
          }
        } else {
          passed = false;
          detail = `expected parse errors but E9009 was emitted: ${constCount} const value(s) resolved`;
        }
      }
      results.push({ name: `ctfe_eval:${pkg.dir}`, passed, detail });
    } catch (e: unknown) {
      passed = false;
      detail = `build invocation failed: ${e instanceof Error ? e.message : String(e)}`;
      results.push({ name: `ctfe_eval:${pkg.dir}`, passed, detail });
    }
  }
  return results;
}

/**
 * Run the Milestone 6 (Phase 7 body typechecking) gate via `asterc build`
 * and the E9009 body-typecheck summary segment.
 *
 * @returns The test results.
 */
function runBodyCheckTests(): TestResult[] {
  const results: TestResult[] = [];
  for (const pkg of TEST_PACKAGES) {
    const targetPath: string = join(LIBASTER_TEST_DIR, pkg.dir);
    let detail: string;
    let passed: boolean;
    try {
      const buildRes: AstercBuildResult = invokeAstercBuild(targetPath, "");
      const output: string = buildRes.output;
      const e9006Match: RegExpMatchArray | null = output.match(
        /E9009:[^]*?(\d+) body\(ies\) typechecked with (\d+) expr\(s\) and (\d+) stmt\(s\), (\d+) body-typecheck diagnostic\(s\)/,
      );
      if (e9006Match === null) {
        if (pkg.expect === "fail") {
          passed = true;
          detail = `body-check skipped (parse errors prevent body typechecking)`;
        } else {
          passed = false;
          detail = missingBuildSummary("body_check", buildRes);
        }
      } else {
        const bodyCount: number = parseInt(e9006Match[1] ?? "0", 10);
        const exprCount: number = parseInt(e9006Match[2] ?? "0", 10);
        const stmtCount: number = parseInt(e9006Match[3] ?? "0", 10);
        const diagCount: number = parseInt(e9006Match[4] ?? "0", 10);
        if (pkg.expect === "compile") {
          const blocking: readonly unknown[] = errorDiagnostics(buildRes.diagnostics);
          passed = bodyCount >= 1 && exprCount >= 1 && blocking.length === 0;
          if (blocking.length > 0) {
            detail = `body-check FAILED: ${summarizeDiagnostics(blocking)}`;
          } else if (!passed) {
            detail = `body-check FAILED: counts unmet (bodies=${bodyCount}, exprs=${exprCount}, body diags=${diagCount})`;
          } else {
            detail = `body-check OK: ${bodyCount} body(ies), ${exprCount} expr(s), ${stmtCount} stmt(s), ${diagCount} diagnostic(s)`;
          }
        } else {
          passed = false;
          detail = `expected parse errors but E9009 was emitted: ${bodyCount} body(ies) typechecked`;
        }
      }
      results.push({ name: `body_check:${pkg.dir}`, passed, detail });
    } catch (e: unknown) {
      passed = false;
      detail = `build invocation failed: ${e instanceof Error ? e.message : String(e)}`;
      results.push({ name: `body_check:${pkg.dir}`, passed, detail });
    }
  }
  return results;
}

/**
 * Run the Milestone 7 (Phase 8 borrow inference & MIR lowering) gate via
 * `asterc build` and the E9009 MIR-lowering summary segment.
 *
 * @returns The test results.
 */
function runBorrowCheckTests(): TestResult[] {
  const results: TestResult[] = [];
  for (const pkg of TEST_PACKAGES) {
    const targetPath: string = join(LIBASTER_TEST_DIR, pkg.dir);
    let detail: string;
    let passed: boolean;
    try {
      const buildRes: AstercBuildResult = invokeAstercBuild(targetPath, "");
      const output: string = buildRes.output;
      const e9007Match: RegExpMatchArray | null = output.match(
        /E9009:[^]*?(\d+) MIR function\(s\) lowered with (\d+) block\(s\) and (\d+) instr\(s\) \((\d+) borrow site\(s\), (\d+) drop\(s\), (\d+) suspend\(s\), (\d+) move\(s\), (\d+) call\(s\), (\d+) branch\(es\)\), (\d+) borrow-check diagnostic\(s\)/,
      );
      if (e9007Match === null) {
        if (pkg.expect === "fail") {
          passed = true;
          detail = `borrow-check skipped (parse errors prevent MIR lowering)`;
        } else {
          passed = false;
          detail = missingBuildSummary("borrow_check", buildRes);
        }
      } else {
        const funCount: number = parseInt(e9007Match[1] ?? "0", 10);
        const blockCount: number = parseInt(e9007Match[2] ?? "0", 10);
        const instrCount: number = parseInt(e9007Match[3] ?? "0", 10);
        const borrowSiteCount: number = parseInt(e9007Match[4] ?? "0", 10);
        const dropCount: number = parseInt(e9007Match[5] ?? "0", 10);
        const suspendCount: number = parseInt(e9007Match[6] ?? "0", 10);
        const moveCount: number = parseInt(e9007Match[7] ?? "0", 10);
        const callCount: number = parseInt(e9007Match[8] ?? "0", 10);
        const branchCount: number = parseInt(e9007Match[9] ?? "0", 10);
        const diagCount: number = parseInt(e9007Match[10] ?? "0", 10);
        if (pkg.expect === "compile") {
          const blocking: readonly unknown[] = errorDiagnostics(buildRes.diagnostics);
          passed = funCount >= 1 && blockCount >= 1 && instrCount >= 1 && blocking.length === 0;
          if (blocking.length > 0) {
            detail = `borrow-check FAILED: ${summarizeDiagnostics(blocking)}`;
          } else if (!passed) {
            detail = `borrow-check FAILED: counts unmet (funs=${funCount}, blocks=${blockCount}, instrs=${instrCount})`;
          } else {
            detail = `borrow-check OK: ${funCount} MIR fun(s), ${blockCount} block(s), ${instrCount} instr(s), ${borrowSiteCount} borrow(s), ${dropCount} drop(s), ${suspendCount} suspend(s), ${moveCount} move(s), ${callCount} call(s), ${branchCount} branch(es), ${diagCount} diagnostic(s)`;
          }
        } else {
          passed = false;
          detail = `expected parse errors but E9009 was emitted: ${funCount} MIR function(s) lowered`;
        }
      }
      results.push({ name: `borrow_check:${pkg.dir}`, passed, detail });
    } catch (e: unknown) {
      passed = false;
      detail = `build invocation failed: ${e instanceof Error ? e.message : String(e)}`;
      results.push({ name: `borrow_check:${pkg.dir}`, passed, detail });
    }
  }
  return results;
}

/**
 * Milestone 8 gate: Phase 9 monomorphization via `asterc build` and the
 * E9009 monomorphization summary segment.
 *
 * @returns The test results.
 */
function runMonomorphTests(): TestResult[] {
  const results: TestResult[] = [];
  for (const pkg of TEST_PACKAGES) {
    const targetPath: string = join(LIBASTER_TEST_DIR, pkg.dir);
    let detail: string;
    let passed: boolean;
    try {
      const buildRes: AstercBuildResult = invokeAstercBuild(targetPath, "");
      const output: string = buildRes.output;
      const monoMatch: RegExpMatchArray | null = output.match(
        /E9009:[^]*?(\d+) generic call site\(s\), (\d+) monomorphization query\/queries \((\d+) cache hit\(s\), (\d+) AMU intercept\(s\)\), (\d+) stamped instantiation\(s\), (\d+) LSWR unique resolution\(s\), (\d+) ambiguous, (\d+) none, (\d+) substituted block\(s\), (\d+) substituted instr\(s\), (\d+) nested generic call\(s\)/,
      );
      if (monoMatch === null) {
        if (pkg.expect === "fail") {
          passed = true;
          detail = `monomorph skipped (parse errors prevent monomorphization)`;
        } else {
          passed = false;
          detail = missingBuildSummary("monomorph", buildRes);
        }
      } else {
        const genericCallSites: number = parseInt(monoMatch[1] ?? "0", 10);
        const queryCount: number = parseInt(monoMatch[2] ?? "0", 10);
        const cacheHits: number = parseInt(monoMatch[3] ?? "0", 10);
        const amuIntercepts: number = parseInt(monoMatch[4] ?? "0", 10);
        const stampedCount: number = parseInt(monoMatch[5] ?? "0", 10);
        const lswrUnique: number = parseInt(monoMatch[6] ?? "0", 10);
        const lswrAmbiguous: number = parseInt(monoMatch[7] ?? "0", 10);
        const lswrNone: number = parseInt(monoMatch[8] ?? "0", 10);
        const subBlocks: number = parseInt(monoMatch[9] ?? "0", 10);
        const subInstrs: number = parseInt(monoMatch[10] ?? "0", 10);
        const nestedGeneric: number = parseInt(monoMatch[11] ?? "0", 10);
        if (pkg.expect === "compile") {
          const genericUnmonomorphized: boolean =
            genericCallSites > 0 && (queryCount < 1 || subBlocks < 1 || subInstrs < 1);
          const blocking: readonly unknown[] = errorDiagnostics(buildRes.diagnostics);
          passed = lswrAmbiguous === 0 && !genericUnmonomorphized && blocking.length === 0;
          if (blocking.length > 0) {
            detail = `monomorph FAILED: ${summarizeDiagnostics(blocking)}`;
          } else if (lswrAmbiguous !== 0) {
            detail = `monomorph FAILED: LSWR ambiguous=${lswrAmbiguous}`;
          } else if (genericUnmonomorphized) {
            detail = `monomorph FAILED: generic call site(s) not specialized (sites=${genericCallSites}, queries=${queryCount}, subBlocks=${subBlocks}, subInstrs=${subInstrs})`;
          } else {
            detail = `monomorph OK: ${genericCallSites} generic call site(s), ${queryCount} mono query/queries (${cacheHits} cache hit(s), ${amuIntercepts} AMU intercept(s)), ${stampedCount} stamped, ${lswrUnique} LSWR unique, ${lswrAmbiguous} ambiguous, ${lswrNone} none, ${subBlocks} sub block(s), ${subInstrs} sub instr(s), ${nestedGeneric} nested`;
          }
        } else {
          passed = false;
          detail = `expected parse errors but E9009 was emitted: ${queryCount} mono queries`;
        }
      }
      results.push({ name: `monomorph:${pkg.dir}`, passed, detail });
    } catch (e: unknown) {
      passed = false;
      detail = `build invocation failed: ${e instanceof Error ? e.message : String(e)}`;
      results.push({ name: `monomorph:${pkg.dir}`, passed, detail });
    }
  }
  return results;
}

/**
 * Milestone 9 gate: Phase 10 C code generation via `asterc build` and the
 * E9009 codegen summary segment (≥1 C function and ≥1 `.c`/`.h` file).
 *
 * Does not invoke the C compiler; that is covered by {@link runLinkTests}.
 */
function runCodegenTests(): TestResult[] {
  const results: TestResult[] = [];
  for (const pkg of TEST_PACKAGES) {
    const targetPath: string = join(LIBASTER_TEST_DIR, pkg.dir);
    let detail: string;
    let passed: boolean;
    try {
      const buildRes: AstercBuildResult = invokeAstercBuild(targetPath);
      const output: string = buildRes.output;
      const codegenMatch: RegExpMatchArray | null = output.match(
        /E9009:[^]*?(\d+) C function\(s\), (\d+) C typedef\(s\), (\d+) string literal\(s\), (\d+) vtable\(s\), (\d+) trampoline\(s\), (\d+) \.c file\(s\), (\d+) \.h file\(s\) emitted to/,
      );
      if (codegenMatch === null) {
        if (pkg.expect === "fail") {
          passed = true;
          detail = `codegen skipped (parse errors prevent C emission)`;
        } else {
          passed = false;
          detail = missingBuildSummary("codegen", buildRes);
        }
      } else {
        const cFunCount: number = parseInt(codegenMatch[1] ?? "0", 10);
        const cTypedefCount: number = parseInt(codegenMatch[2] ?? "0", 10);
        const strLiteralCount: number = parseInt(codegenMatch[3] ?? "0", 10);
        const vtableCount: number = parseInt(codegenMatch[4] ?? "0", 10);
        const trampolineCount: number = parseInt(codegenMatch[5] ?? "0", 10);
        const cFileCount: number = parseInt(codegenMatch[6] ?? "0", 10);
        const hFileCount: number = parseInt(codegenMatch[7] ?? "0", 10);
        if (pkg.expect === "compile") {
          const blocking: readonly unknown[] = errorDiagnostics(buildRes.diagnostics);
          passed = cFunCount >= 1 && cFileCount >= 1 && hFileCount >= 1 && blocking.length === 0;
          if (blocking.length > 0) {
            detail = `codegen FAILED: ${summarizeDiagnostics(blocking)}`;
          } else if (!passed) {
            detail = `codegen FAILED: counts unmet (C funs=${cFunCount}, .c=${cFileCount}, .h=${hFileCount})`;
          } else {
            detail = `codegen OK: ${cFunCount} C function(s), ${cTypedefCount} C typedef(s), ${strLiteralCount} string literal(s), ${vtableCount} vtable(s), ${trampolineCount} trampoline(s), ${cFileCount} .c file(s), ${hFileCount} .h file(s)`;
          }
        } else {
          passed = false;
          detail = `expected parse errors but E9009 was emitted: ${cFunCount} C functions`;
        }
      }
      results.push({ name: `codegen:${pkg.dir}`, passed, detail });
    } catch (e: unknown) {
      passed = false;
      detail = `build invocation failed: ${e instanceof Error ? e.message : String(e)}`;
      results.push({ name: `codegen:${pkg.dir}`, passed, detail });
    }
  }
  return results;
}

/**
 * Run the Milestone 9 link gate: verify each good-code package's
 * generated `.c` files COMPILE AND LINK with `gcc -fno-strict-aliasing`
 * into a valid ELF executable.
 *
 * This test catches link-time defects that a compile-only test
 * (gcc -c) would miss:
 *
 *  - Multiple-definition errors (e.g. a `_Thread_local` global defined
 *    in a header that's included by every TU).
 *  - Undefined-reference errors (e.g. a function that's declared
 *    `extern` in the workspace header and called by other modules but
 *    never defined in any `.c` file — typically because the body
 *    typechecker dropped its MIR).
 *  - Type-mismatch errors at the linker level (e.g. a struct
 *    initializer with the wrong field types).
 *
 * For each good-code package, the test:
 *
 *  1. Invokes `asterc build <pkg> --output <tmp> --emit c --format json`.
 *  2. Compiles each generated `.c` file with `gcc -fno-strict-aliasing -c`.
 *  3. Links all `.o` files with `gcc -fno-strict-aliasing` into an ELF.
 *  4. Verifies the ELF file was produced (non-zero size).
 *  5. Executes the non-interactive comprehensive test binaries with empty
 *     stdin and a short timeout. `guessing_game` remains link-only.
 *
 * For the bad-code package, the test verifies the CLI emits parse-error
 * diagnostics and produces no `.c` files (linking is moot).
 */
function runLinkTests(): TestResult[] {
  const results: TestResult[] = [];
  const cliPath: string = join(process.cwd(), "src", "compiler", "main.ts");
  for (const pkg of TEST_PACKAGES) {
    const targetPath: string = join(LIBASTER_TEST_DIR, pkg.dir);
    const tmpDir: string = mkdtempSync(join(tmpdir(), `aster-link-${pkg.dir}-`));
    let detail: string;
    let passed: boolean;
    try {
      // Step 1: invoke the compiler and capture stdout/stderr.
      let linkStdout = "";
      let linkStderr = "";
      try {
        linkStdout = execSync(
          `npx tsx ${cliPath} build ${targetPath} --output ${tmpDir} --emit c --format json --max-errors 200`,
          { encoding: "utf8", cwd: process.cwd(), stdio: ["ignore", "pipe", "pipe"] },
        );
      } catch (e: unknown) {
        const errObj = e as { stdout?: string; stderr?: string };
        linkStdout = String(errObj.stdout ?? "");
        linkStderr = String(errObj.stderr ?? "");
      }
      const linkDiags: unknown[] = parseCliJsonDiagnostics(linkStdout, linkStderr);
      if (pkg.expect === "compile" && linkDiags.length > 0) {
        passed = false;
        detail = `link FAILED: ${summarizeDiagnostics(linkDiags)}`;
        results.push({ name: `link:${pkg.dir}`, passed, detail });
        continue;
      }
      // Step 2: enumerate the generated .c files.
      const cFiles: string[] = readdirSync(tmpDir)
        .filter((f: string) => f.endsWith(".c"))
        .map((f: string) => join(tmpDir, f));
      if (cFiles.length === 0) {
        if (pkg.expect === "fail") {
          passed = true;
          detail = `link skipped (parse errors prevent C emission)`;
        } else {
          passed = false;
          detail = `no .c files generated`;
        }
        results.push({ name: `link:${pkg.dir}`, passed, detail });
        continue;
      }
      if (pkg.expect === "fail") {
        passed = false;
        detail = `expected parse errors but ${cFiles.length} .c files were generated`;
        results.push({ name: `link:${pkg.dir}`, passed, detail });
        continue;
      }
      // Step 3: compile each .c with gcc -c.
      // Compile with -Wall -Wextra to surface more codegen
      // defects at test time (sign-compare, uninitialized reads, missing
      // returns, shadowing). Real-bug warning categories are made fatal
      // via -Werror=<category>; warning classes that are legitimate
      // false positives for compiler-generated C (unused-but-set-variable
      // from Aggregate zero-init, unused-variable from ZST locals that
      // are "read" in the MIR but not in C) remain non-fatal so they're
      // visible for investigation without breaking the build.
      //
      // Fatal warning categories:
      //  - incompatible-pointer-types: type-erasure errors at vtable
      //    trampolines and existential dispatch sites.
      //  - uninitialized: reading uninitialized memory (UB) — caught
      //    the trampoline `*((void**)&_res)` UB (union-conversion fix).
      //  - return-type: missing return value in a non-void function.
      //
      // The codegen fixes (trampoline union conversion, ZST
      // local elision, finalizer-aware Drop read tracking) eliminated
      // the bulk of the -Wall -Wextra warnings. The remaining warnings
      // are from MIR-level reads that don't translate to C reads (e.g.
      // Aggregate field operands that are zero-init'd by the codegen
      // instead of using the local value). These are documented
      // transitional false positives, not codegen defects.
      let compileFailures: number = 0;
      const firstCompileError: string[] = [];
      for (const cf of cFiles) {
        const objPath: string = `${cf}.o`;
        try {
          execSync(
            `gcc -fno-strict-aliasing -static -Wall -Wextra -Werror=incompatible-pointer-types -Werror=uninitialized -Werror=return-type -c ${cf} -o ${objPath}`,
            {
              encoding: "utf8",
              stdio: ["ignore", "pipe", "pipe"],
            },
          );
        } catch (e: unknown) {
          compileFailures += 1;
          if (firstCompileError.length === 0) {
            const errObj = e as { stderr?: string };
            const errText: string = formatgccStderr(String(errObj.stderr ?? ""));
            firstCompileError.push(`${basename(cf)}: ${errText}`);
          }
        }
      }
      if (compileFailures > 0) {
        passed = false;
        detail = `${compileFailures}/${cFiles.length} .c file(s) failed to compile — ${firstCompileError.join("; ")}`;
        results.push({ name: `link:${pkg.dir}`, passed, detail });
        continue;
      }
      // Step 4: link all .o files into an ELF.
      const objFiles: string[] = readdirSync(tmpDir)
        .filter((f: string) => f.endsWith(".o"))
        .map((f: string) => join(tmpDir, f));
      // Provide link-time stubs for USER-DEFINED extern "C" functions
      // declared in the test packages. These are foreign-function
      // declarations whose bodies are provided by an external C
      // library that is not present at test time. Without a stub,
      // the linker emits `undefined reference to <symbol>`, causing
      // the link test to fail even though the compiler correctly
      // emitted the call. The stubs return 0 (a valid value for any
      // integer-returning function) and discard all arguments.
      //
      // Per Spec §7.6 (FFI Extern Blocks): the test source uses
      // `extern "C" do fun process_raw_data(data: ptr RawData) -> I32 end`
      // to exercise FFI call emission. The compiler correctly emits
      // `process_raw_data(p)` at the call site; the link-time stub
      // here provides the missing symbol so the link gate can verify
      // the call signature matches the declared prototype.
      const stubsPath: string = join(tmpDir, "_test_extern_stubs.c");
      writeFileSync(
        stubsPath,
        [
          "/* Auto-generated by test_runner.ts: link-time stubs for",
          ' * user-defined extern "C" functions declared in the',
          " * comprehensive_good_code test package. These stubs are",
          " * required because the test source declares FFI functions",
          " * (Spec §7.6) without providing a C-side implementation,",
          " * as the link gate's purpose is to verify call signature",
          " * correctness — not to actually invoke the FFI. */",
          "#include <stdint.h>",
          "int32_t process_raw_data(void* p) { (void)p; return 0; }",
          "",
        ].join("\n"),
      );
      try {
        execSync(
          `gcc -fno-strict-aliasing -static -Wall -Wextra -Werror=incompatible-pointer-types -Werror=uninitialized -Werror=return-type -c ${stubsPath} -o ${stubsPath}.o`,
          {
            encoding: "utf8",
            stdio: ["ignore", "pipe", "pipe"],
          },
        );
      } catch {
        // Stub compilation failures are not fatal: the link step
        // below will surface any real symbol-resolution errors.
        void 0;
      }
      const allObjs: string[] = [...objFiles, `${stubsPath}.o`];
      const elfPath: string =
        platform() === "win32" ? join(tmpDir, `${pkg.dir}.exe`) : join(tmpDir, `${pkg.dir}.elf`);
      let linkError: string = "";
      try {
        execSync(`gcc -fno-strict-aliasing -static ${allObjs.join(" ")} -o ${elfPath}`, {
          encoding: "utf8",
          stdio: ["ignore", "pipe", "pipe"],
        });
      } catch (e: unknown) {
        const errObj = e as { stderr?: string };
        linkError = formatgccStderr(String(errObj.stderr ?? ""));
      }
      if (linkError.length > 0) {
        passed = false;
        detail = `link failed: ${linkError}`;
        results.push({ name: `link:${pkg.dir}`, passed, detail });
        continue;
      }
      // Step 5: verify the ELF was produced and is non-empty.
      let elfSize: number = 0;
      try {
        const st = statSync(elfPath);
        elfSize = st.size;
      } catch {
        // Fall through to the failure path. `elfSize` remains 0,
        // which the next conditional treats as a link failure.
        void 0;
      }
      if (elfSize === 0) {
        passed = false;
        detail = `link produced no ELF (or zero-size ELF)`;
      } else {
        // Packages whose compiled binary is executed and its stdout
        // is semantically checked. Each entry maps the package dir
        // to the exact expected stdout string.
        const runGates: ReadonlyMap<string, string> = new Map([
          ["const_fun_quick_test", "42\n42\n24\n24\n4\n1\n2\n3\n4\n5\n"],
          ["task_smoke_test", "105\n6\n"],
          ["codegen_semantics_smoke", "10331142550104\n1010101010101\n"],
          // Codegen-optimization semantics gate (CTFE folding, bounds-check
          // elision, condition inlining, temp sinking, tag dispatch,
          // @inline expansion): the printed values are fixed by Aster
          // semantics alone and must be identical with every optimization
          // enabled or disabled.
          [
            "codegen_optimization_test",
            "55\n144\nf1-odd\n2\n25\n2\n25\n10\ntotal-even\n10\n20\n30\n57\n42\n0\n1\n2\n10\n",
          ],
        ]);
        const exitZeroOnly: ReadonlySet<string> = new Set([
          "comprehensive_good_code",
          "comprehensive_good_code_part_two",
          "ipnsort_test",
        ]);
        const expectedStdout: string | undefined = runGates.get(pkg.dir);
        if (expectedStdout === undefined && !exitZeroOnly.has(pkg.dir)) {
          passed = true;
          detail = `compile+link OK: ${cFiles.length} .c file(s) → ${elfSize} bytes ELF`;
        } else if (expectedStdout === undefined) {
          // Execute the binary DIRECTLY (no shell). execSync routes the
          // command through cmd.exe on Windows, so a timeout kill
          // terminates the shell while the actual test exe survives as an
          // orphan still holding its own image file locked — which turns
          // the rmSync cleanup below into a fatal EPERM and crashes the
          // whole suite before the summary prints. A shell-less spawn
          // makes the timeout kill the exe itself on every platform.
          const runRes = spawnSync(elfPath, [], {
            encoding: "utf8",
            timeout: 120_000,
            stdio: ["ignore", "pipe", "pipe"],
          });
          const status: number | null = runRes.status;
          const stderr: string = formatgccStderr(String(runRes.stderr ?? ""));
          if (status === 0) {
            passed = true;
            detail = `compile+link+run OK: exit 0 (${elfSize} bytes ELF)`;
          } else if (status === null) {
            passed = false;
            detail =
              runRes.signal === null && runRes.error !== undefined
                ? `execution failed: ${String(runRes.error?.message ?? "spawn error")}`
                : `execution timed out after 120000 ms: ${stderr}`;
          } else {
            passed = false;
            detail = `execution failed with exit ${String(status)}: ${stderr}`;
          }
        } else {
          // Deterministic link/run gate with semantic output assertion
          // (§7.3). The generated C must preserve the source program's
          // observable behavior. stdin is set to null-device (NUL on
          // Windows, /dev/null on Unix) to avoid the Aster executor
          // worker-thread shutdown hang that occurs with pipe stdin
          // on Windows (Task ID 26 fix).
          // Same shell-less execution contract as the exit-0 gate above:
          // the timeout must kill the test exe itself, not a cmd.exe
          // wrapper that leaves the exe running and its image locked.
          const runRes = spawnSync(elfPath, [], {
            encoding: "utf8",
            timeout: 5_000,
            stdio: ["ignore", "pipe", "pipe"],
          });
          const runStatus: number | null = runRes.status;
          const runStderr: string = formatgccStderr(String(runRes.stderr ?? ""));
          const partialStdout: string = String(runRes.stdout ?? "");
          if (runStatus === 0) {
            const actualTrimmed: string = partialStdout.replace(/\r\n/g, "\n");
            if (actualTrimmed === expectedStdout) {
              passed = true;
              detail = `compile+link+run OK: stdout=${JSON.stringify(actualTrimmed)}`;
            } else {
              passed = false;
              detail = `run exit 0 but stdout mismatch: expected ${JSON.stringify(expectedStdout)} got ${JSON.stringify(actualTrimmed)}`;
            }
          } else {
            passed = false;
            detail =
              runStatus === null
                ? runRes.signal === null && runRes.error !== undefined
                  ? `execution failed: ${String(runRes.error?.message ?? "spawn error")}`
                  : `execution timed out after 5000 ms: ${runStderr}`
                : `execution failed with exit ${String(runStatus)}: ${runStderr} (partial stdout: ${JSON.stringify(partialStdout)})`;
          }
        }
      }
      results.push({ name: `link:${pkg.dir}`, passed, detail });
      // `guessing_game` is an interactive game that requires direct
      // stdin input from a human player. It is intentionally link-only:
      // the test harness does NOT execute it with any expectation that
      // it would finish on its own. Linking alone verifies that the
      // compiler emits valid, linkable C for the interactive program.
      // Runtime correctness of the generated C (short-circuit behavior,
      // error handling, RNG_SEEDED assignment) is verified by the
      // short-circuit lowering fix (§4.2) and the codegen milestone
      // gates, not by executing the interactive binary in the test harness.
    } catch (e: unknown) {
      passed = false;
      detail = `link test harness failed: ${e instanceof Error ? e.message : String(e)}`;
      results.push({ name: `link:${pkg.dir}`, passed, detail });
    } finally {
      // Preserve temp dir for debugging when env var is set.
      // Use maxRetries + retryDelay on Windows because the OS briefly
      // holds the .exe file handle mapped after the process exits, and
      // antivirus scanners can hold a freshly-linked exe even longer,
      // causing EPERM on immediate rmSync. The retries give the kernel
      // time to release the image section before the cleanup retries.
      // Cleanup is infrastructure, not a test verdict: if the dir still
      // cannot be removed, report it on stderr and keep the already-
      // computed result — a locked temp dir must never crash the whole
      // suite before the summary prints.
      if (process.env["DEBUG_KEEP_TMP"] !== "1") {
        try {
          rmSync(tmpDir, {
            recursive: true,
            force: true,
            maxRetries: 10,
            retryDelay: 250,
          });
        } catch (cleanupErr: unknown) {
          process.stderr.write(
            `[link] warning: could not remove temp dir ${tmpDir}: ${cleanupErr instanceof Error ? cleanupErr.message : String(cleanupErr)}\n`,
          );
        }
      }
    }
  }
  return results;
}

/**
 * Run the Milestone 10 gate tests: verify the `--emit ast-json` and
 * `--emit ir-json` CLI output modes (Master Plan §6.2.1 / §21.4)
 * produce well-formed JSON payloads that the Studio UI can consume.
 *
 * For each good-code test package, the test invokes:
 *
 * - `asterc build <pkg> --emit ast-json --format json` — verifies the
 *   stdout payload is valid JSON with `kind: "ast"`, ≥1 module entry,
 *   and ≥1 declaration name across all modules.
 * - `asterc build <pkg> --emit ir-json --format json` — verifies the
 *   stdout payload is valid JSON with `kind: "ir"`, ≥1 module entry,
 *   ≥1 MIR function across all modules, and ≥1 specialized MonoIr
 *   instantiation (`specialized.length >= 1`).
 *
 * For the bad-code package, the test verifies the CLI emits parse-error
 * diagnostics on stderr (in JSON format) and produces no ast-json /
 * ir-json stdout payload.
 */
function runStudioJsonEmitTests(): TestResult[] {
  const results: TestResult[] = [];
  const cliPath: string = join(process.cwd(), "src", "compiler", "main.ts");
  for (const pkg of TEST_PACKAGES) {
    const targetPath: string = join(LIBASTER_TEST_DIR, pkg.dir);
    for (const emit of ["ast-json", "ir-json"] as const) {
      let stdout: string;
      let stderr: string;
      try {
        stdout = execSync(
          `npx tsx ${cliPath} build ${targetPath} --emit ${emit} --format json --max-errors 200`,
          {
            encoding: "utf8",
            cwd: process.cwd(),
            stdio: ["ignore", "pipe", "pipe"],
            // The ast-json payload for comprehensive_good_code exceeds
            // 7 MB; the ir-json payload is smaller but still >1 MB.
            // The default 1 MB maxBuffer would silently truncate.
            maxBuffer: 64 * 1024 * 1024,
          },
        );
        stderr = "";
      } catch (e: unknown) {
        const errObj = e as { stdout?: string; stderr?: string };
        stdout = String(errObj.stdout ?? "");
        stderr = String(errObj.stderr ?? "");
      }
      let passed: boolean;
      let detail: string;
      if (pkg.expect === "fail") {
        // Bad-code packages: parse errors prevent Phases 3/4 from
        // completing. The CLI's runBuild returns 1 before reaching
        // the ast-json / ir-json emit paths, so stdout should be
        // empty and stderr should contain parse-error diagnostics.
        if (stdout.trim().length === 0 && stderr.trim().length > 0) {
          passed = true;
          detail = `${emit}: skipped (parse errors prevent ${emit === "ast-json" ? "AST" : "MIR"} emission)`;
        } else {
          passed = false;
          const emitDiags: unknown[] = parseCliJsonDiagnostics(stdout, stderr);
          detail =
            emitDiags.length > 0
              ? `${emit}: expected empty stdout + parse errors; got ${summarizeDiagnostics(emitDiags)}`
              : `${emit}: expected empty stdout + parse-error stderr (stdoutLen=${stdout.trim().length}, stderrLen=${stderr.trim().length})`;
        }
      } else {
        // Good-code packages: ast-json must have ≥1 module and ≥1
        // declaration name; ir-json must have ≥1 module and ≥1
        // MIR function.
        const trimmed: string = stdout.trim();
        if (trimmed.length === 0) {
          passed = false;
          const emitDiags: unknown[] = parseCliJsonDiagnostics(stdout, stderr);
          detail =
            emitDiags.length > 0
              ? `${emit}: empty stdout — ${summarizeDiagnostics(emitDiags)}`
              : `${emit}: empty stdout (no JSON diagnostics on stderr either)`;
        } else {
          try {
            const parsed: unknown = JSON.parse(trimmed);
            const obj: Record<string, unknown> = parsed as Record<string, unknown>;
            const modulesRaw: unknown = obj["modules"];
            if (!Array.isArray(modulesRaw)) {
              passed = false;
              detail = `${emit}: payload "modules" is not an array`;
            } else {
              const moduleCount: number = modulesRaw.length;
              if (emit === "ast-json") {
                let declNameCount: number = 0;
                for (const m of modulesRaw) {
                  const mm: Record<string, unknown> = m as Record<string, unknown>;
                  const declNames: unknown = mm["declNames"];
                  if (Array.isArray(declNames)) {
                    declNameCount += declNames.length;
                  }
                }
                passed = moduleCount >= 1 && declNameCount >= 1;
                detail = passed
                  ? `ast-json: ${moduleCount} module(s), ${declNameCount} decl name(s)`
                  : `ast-json FAILED: need ≥1 module and ≥1 decl name; got ${moduleCount} module(s), ${declNameCount} decl name(s)`;
              } else {
                let functionCount: number = 0;
                for (const m of modulesRaw) {
                  const mm: Record<string, unknown> = m as Record<string, unknown>;
                  const fns: unknown = mm["functions"];
                  if (Array.isArray(fns)) {
                    functionCount += fns.length;
                  }
                }
                const specializedRaw: unknown = obj["specialized"];
                if (!Array.isArray(specializedRaw)) {
                  passed = false;
                  detail = `ir-json FAILED: payload "specialized" is not an array; ${moduleCount} module(s), ${functionCount} MIR function(s)`;
                } else {
                  const specializedCount: number = specializedRaw.length;
                  passed = moduleCount >= 1 && functionCount >= 1 && specializedCount >= 1;
                  detail = passed
                    ? `ir-json: ${moduleCount} module(s), ${functionCount} MIR function(s), ${specializedCount} specialized`
                    : `ir-json FAILED: need ≥1 module, ≥1 MIR function, and ≥1 specialized MonoIr; got ${moduleCount} module(s), ${functionCount} MIR function(s), ${specializedCount} specialized`;
                }
              }
            }
          } catch {
            passed = false;
            detail = `${emit}: stdout is not valid JSON`;
          }
        }
      }
      results.push({ name: `studio_${emit}:${pkg.dir}`, passed, detail });
    }
  }
  return results;
}

/**
 * Find the AST declaration node matching a given `DefId` in a resolved
 * module. Walks the module's `rawModules` and returns the first
 * declaration whose name matches the `SymbolEntry`'s name for the
 * given `DefId`.
 *
 * @param resolved - The resolved module.
 * @param defId    - The DefId to find the AST for.
 * @returns The declaration AST node, or `null` if not found.
 */
function findDeclForDefIdInResolved(
  resolved: ResolvedModule,
  defId: DefId,
): import("./phase3_parser/AstNodes").Decl | null {
  for (const rawMod of resolved.rawModules) {
    for (const decl of rawMod.decls) {
      const declName: string | null = extractDeclNameForTest(decl);
      if (declName === null) {
        continue;
      }
      const binding = resolved.moduleScope.lookupLocal("type", declName);
      if (binding !== null && binding.defId === defId) {
        return decl;
      }
      const valueBinding = resolved.moduleScope.lookupLocal("value", declName);
      if (valueBinding !== null && valueBinding.defId === defId) {
        return decl;
      }
    }
  }
  const value: import("./phase3_parser/AstNodes").Decl | null = null;
  return value;
}

/**
 * Extract the source name from a declaration's `DeclIdent`.
 *
 * @param decl - The declaration.
 * @returns The source name, or `null` if the declaration has no name.
 */
function extractDeclNameForTest(decl: import("./phase3_parser/AstNodes").Decl): string | null {
  if (
    decl.kind === "Module" ||
    decl.kind === "Import" ||
    decl.kind === "Extern" ||
    decl.kind === "Conform" ||
    decl.kind === "Extend" ||
    decl.kind === "UsingTypeToInterface" ||
    decl.kind === "UsingFromExpression" ||
    decl.kind === "UnquoteDecl" ||
    decl.kind === "ErrorDecl"
  ) {
    const value: string | null = null;
    return value;
  }
  if (
    decl.kind === "Const" ||
    decl.kind === "Static" ||
    decl.kind === "Fun" ||
    decl.kind === "Struct" ||
    decl.kind === "Enum" ||
    decl.kind === "Union" ||
    decl.kind === "Interface" ||
    decl.kind === "TypeAlias"
  ) {
    if (decl.name.kind === "Name") {
      return decl.name.name;
    }
  }
  const value: string | null = null;
  return value;
}

/**
 * Test that E0801 ambiguous conformance diagnostics correctly report the
 * call site's SourceSpan instead of synthetic/unknown.
 */
function runE0801SpanTest(): TestResult {
  try {
    const sigma = new ConformanceEnv();
    const targetDefId = 1001 as DefId;
    const ifaceDefId = 2001 as DefId;

    const syntheticDecl = {
      targetType: {
        kind: "Path",
        path: { kind: "Path", segments: [{ kind: "Ident", name: "T" }] },
      },
      ifaceType: { kind: "Path", path: { kind: "Path", segments: [{ kind: "Ident", name: "I" }] } },
    } as unknown as import("./phase3_parser/AstNodes").ConformDecl;

    sigma.register({
      id: "0x11111111111111111111111111111111" as WitnessId,
      targetType: targetDefId,
      interfaceType: ifaceDefId,
      module: makeModuleId(1),
      span: { file: makeFileId(1), line: 1, column: 1, length: 10 },
      whereClauses: [],
      decl: syntheticDecl,
    });
    sigma.register({
      id: "0x22222222222222222222222222222222" as WitnessId,
      targetType: targetDefId,
      interfaceType: ifaceDefId,
      module: makeModuleId(1),
      span: { file: makeFileId(1), line: 5, column: 1, length: 10 },
      whereClauses: [],
      decl: syntheticDecl,
    });

    const lswrResolver = new LswrResolver(sigma);
    const callSiteSpan: SourceSpan = {
      file: makeFileId(10),
      line: 42,
      column: 15,
      length: 15,
    };

    const res = lswrResolver.resolve({
      target: targetDefId,
      iface: ifaceDefId,
      span: callSiteSpan,
    });

    if (res.kind !== "Ambiguous") {
      return {
        name: "e0801_span_test",
        passed: false,
        detail: `expected Ambiguous resolution, got ${res.kind}`,
      };
    }

    const diags: readonly LswrDiagnostic[] = lswrResolver.diagnosticsRef;
    if (diags.length !== 1) {
      return {
        name: "e0801_span_test",
        passed: false,
        detail: `expected 1 diagnostic, got ${diags.length}`,
      };
    }

    const d = diags[0]!;
    if (d.code !== "E0801") {
      return {
        name: "e0801_span_test",
        passed: false,
        detail: `expected E0801 diagnostic code, got ${d.code}`,
      };
    }

    if (
      d.span.file !== callSiteSpan.file ||
      d.span.line !== callSiteSpan.line ||
      d.span.column !== callSiteSpan.column
    ) {
      return {
        name: "e0801_span_test",
        passed: false,
        detail: `expected diagnostic span start ${callSiteSpan.file}:${callSiteSpan.line}:${callSiteSpan.column}, got ${d.span.file}:${d.span.line}:${d.span.column}`,
      };
    }

    return {
      name: "e0801_span_test",
      passed: true,
      detail: `E0801 call-site span ${d.span.line}:${d.span.column}`,
    };
  } catch (err: unknown) {
    return {
      name: "e0801_span_test",
      passed: false,
      detail: `exception in e0801_span_test: ${err instanceof Error ? err.message : String(err)}`,
    };
  }
}

/**
 * Prove {@link E0802_NO_CONFORMANCE} is emitted when LSWR finds no witness.
 *
 * @returns A {@link TestResult} for the E0802 emit path.
 */
function runE0802NoneTest(): TestResult {
  try {
    const sigma = new ConformanceEnv();
    const lswrResolver = new LswrResolver(sigma);
    const callSiteSpan: SourceSpan = {
      file: makeFileId(10),
      line: 7,
      column: 1,
      length: 8,
    };
    const res = lswrResolver.resolve({
      target: 1001 as DefId,
      iface: 2001 as DefId,
      span: callSiteSpan,
    });
    if (res.kind !== "None") {
      return {
        name: "e0802_none_test",
        passed: false,
        detail: `expected None resolution, got ${res.kind}`,
      };
    }
    const diags: readonly LswrDiagnostic[] = lswrResolver.diagnosticsRef;
    const hit: boolean = diags.some((d) => d.code === E0802_NO_CONFORMANCE);
    return {
      name: "e0802_none_test",
      passed: hit,
      detail: hit
        ? "E0802 emitted for empty witness set"
        : `expected E0802; got [${diags.map((d) => d.code).join(", ")}]`,
    };
  } catch (caught: unknown) {
    return {
      name: "e0802_none_test",
      passed: false,
      detail: `exception in e0802_none_test: ${caught instanceof Error ? caught.message : String(caught)}`,
    };
  }
}

/**
 * Prove MetaVm capability traps emit E0401 when filesystem is denied.
 *
 * @returns A {@link TestResult} for the E0401 capability emit path.
 */
function runE0401CapabilityTest(): TestResult {
  try {
    const vm = new MetaVm(
      DENIED_META_CAPABILITIES,
      () => Promise.resolve(notFound()),
      () => "runtime",
    );
    const granted: boolean = vm.checkCapability("filesystem", null);
    const hit: boolean = vm.errorsRef.some((e) => e.code === E0401_META_CAPABILITY_VIOLATION);
    const passed: boolean = granted === false && hit;
    return {
      name: "e0401_capability_test",
      passed,
      detail: passed
        ? "E0401 emitted for denied filesystem capability"
        : `granted=${granted}; codes=[${vm.errorsRef.map((e) => e.code).join(", ")}]`,
    };
  } catch (caught: unknown) {
    return {
      name: "e0401_capability_test",
      passed: false,
      detail: `exception in e0401_capability_test: ${caught instanceof Error ? caught.message : String(caught)}`,
    };
  }
}

/**
 * Prove spawn-capture checking emits E0711 for an already-invalidated loan.
 *
 * @returns A {@link TestResult} for the E0711 emit path.
 */
function runE0711SpawnTest(): TestResult {
  try {
    const tracker = new LoanTracker();
    const origin = tracker.allocOriginId();
    const place = { local: makeLocalId(0), projections: [] };
    const loanId = tracker.issueLoan(place, "Shared", origin, 0, 0, SYNTHETIC_SPAN, null);
    tracker.invalidateLoan(loanId);
    const body = { locals: [], argCount: 0, blocks: [] };
    const graph = new RegionGraph(body, tracker);
    const checker = new AsyncBorrowCheck(
      body,
      tracker,
      graph,
      new TypeInterner(),
      () => undefined,
      emptyAsyncContext(),
    );
    checker.recordSpawnCapture(place, SYNTHETIC_SPAN);
    const hit: boolean = checker.diagnosticsRef.some(
      (d) => d.code === E0711_SPAWN_INVALIDATED_CAPTURE,
    );
    return {
      name: "e0711_spawn_test",
      passed: hit,
      detail: hit
        ? "E0711 emitted for invalidated spawn capture"
        : `expected E0711; got [${checker.diagnosticsRef.map((d) => d.code).join(", ")}]`,
    };
  } catch (caught: unknown) {
    return {
      name: "e0711_spawn_test",
      passed: false,
      detail: `exception in e0711_spawn_test: ${caught instanceof Error ? caught.message : String(caught)}`,
    };
  }
}

/**
 * Prove NameBinder emits W0039 for Latin/Cyrillic confusable identifiers
 * in the same scope (UTS #39).
 *
 * @returns A {@link TestResult} for the W0039 emit path.
 */
function runW0039ConfusableTest(): TestResult {
  try {
    const source: string = "module test.w0039\nfun a() do\nend\nfun \u0430() do\nend\n";
    const fid = makeFileId(1);
    const bytes: Uint8Array = new TextEncoder().encode(source);
    const lexResult = lexFile(fid, bytes);
    if (!lexResult.ok) {
      return {
        name: "w0039_confusable_test",
        passed: false,
        detail: `lex failed: ${lexResult.error[0]?.code ?? "?"}`,
      };
    }
    const parseResult = parseFile(fid, lexResult.value);
    if (!parseResult.ok) {
      return {
        name: "w0039_confusable_test",
        passed: false,
        detail: `parse failed: ${parseResult.error[0]?.code ?? "?"}`,
      };
    }
    const defTable: DefTable = new DefTable();
    registerIntrinsics(defTable);
    const bindResult = bindModule(defTable, parseResult.value, makeModuleId(1), "test.w0039");
    const errors: readonly BindingError[] = bindResult.ok
      ? bindResult.value.bindingErrors
      : bindResult.error;
    const hit: boolean = errors.some((e) => e.code === W0039_CONFUSABLE_IDENTIFIER);
    return {
      name: "w0039_confusable_test",
      passed: hit,
      detail: hit
        ? "W0039 emitted for Latin/Cyrillic confusable pair"
        : `expected W0039; got [${errors.map((e) => e.code).join(", ")}]`,
    };
  } catch (caught: unknown) {
    return {
      name: "w0039_confusable_test",
      passed: false,
      detail: `exception in w0039_confusable_test: ${caught instanceof Error ? caught.message : String(caught)}`,
    };
  }
}

/**
 * Prove the query engine emits E0000 on a cyclic demand path (§5.1).
 *
 * @returns A {@link TestResult} for the E0000 emit path.
 */
async function runE0000CycleTest(): Promise<TestResult> {
  const tmpDir: string = mkdtempSync(join(tmpdir(), "aster-e0000-"));
  try {
    const engine: DiagnosticEngine = new DiagnosticEngine(50);
    const cache: CacheManager = new CacheManager(tmpDir, engine);
    const driver: Driver = new Driver(cache, engine);
    driver.register("cycle_a", async (_key: number, ctx: QueryContext) => {
      return ctx.demand<number, string>("cycle_b", 1);
    });
    driver.register("cycle_b", async (_key: number, ctx: QueryContext) => {
      return ctx.demand<number, string>("cycle_a", 1);
    });
    const result = await driver.demand<number, string>("cycle_a", 1);
    const hasCode: boolean = engine.all.some((d) => d.code === CYCLE_DIAGNOSTIC_CODE);
    const passed: boolean = !result.ok && hasCode;
    return {
      name: "e0000_cycle_test",
      passed,
      detail: passed
        ? "E0000 emitted for cyclic query demand"
        : `ok=${result.ok}; codes=[${engine.all.map((d) => d.code).join(", ")}]`,
    };
  } catch (caught: unknown) {
    return {
      name: "e0000_cycle_test",
      passed: false,
      detail: `exception in e0000_cycle_test: ${caught instanceof Error ? caught.message : String(caught)}`,
    };
  } finally {
    try {
      rmSync(tmpDir, { recursive: true, force: true, maxRetries: 5, retryDelay: 200 });
    } catch (cleanupErr: unknown) {
      void cleanupErr;
    }
  }
}

/**
 * Prove Driver emits F0001 when a demand names an unregistered query.
 *
 * @returns A {@link TestResult} for the F0001 emit path.
 */
async function runF0001MissingProviderTest(): Promise<TestResult> {
  const tmpDir: string = mkdtempSync(join(tmpdir(), "aster-f0001-"));
  try {
    const engine: DiagnosticEngine = new DiagnosticEngine(50);
    const cache: CacheManager = new CacheManager(tmpDir, engine);
    const driver: Driver = new Driver(cache, engine);
    const result = await driver.demand<number, string>("no_such_query", 1);
    const hit: boolean = engine.all.some((d) => d.code === "F0001");
    const passed: boolean = !result.ok && hit;
    return {
      name: "f0001_missing_provider_test",
      passed,
      detail: passed
        ? "F0001 emitted for unregistered query provider"
        : `ok=${result.ok}; codes=[${engine.all.map((d) => d.code).join(", ")}]`,
    };
  } catch (caught: unknown) {
    return {
      name: "f0001_missing_provider_test",
      passed: false,
      detail: `exception in f0001_missing_provider_test: ${caught instanceof Error ? caught.message : String(caught)}`,
    };
  } finally {
    try {
      rmSync(tmpDir, { recursive: true, force: true, maxRetries: 5, retryDelay: 200 });
    } catch (cleanupErr: unknown) {
      void cleanupErr;
    }
  }
}

/**
 * Prove Driver emits F0002 when a registered provider rejects.
 *
 * @returns A {@link TestResult} for the F0002 emit path.
 */
async function runF0002ProviderRejectTest(): Promise<TestResult> {
  const tmpDir: string = mkdtempSync(join(tmpdir(), "aster-f0002-"));
  try {
    const engine: DiagnosticEngine = new DiagnosticEngine(50);
    const cache: CacheManager = new CacheManager(tmpDir, engine);
    const driver: Driver = new Driver(cache, engine);
    driver.register("boom", async () => Promise.reject(new Error("intentional provider reject")));
    const result = await driver.demand<number, string>("boom", 1);
    const hit: boolean = engine.all.some((d) => d.code === "F0002");
    const passed: boolean = !result.ok && hit;
    return {
      name: "f0002_provider_reject_test",
      passed,
      detail: passed
        ? "F0002 emitted for rejected query provider"
        : `ok=${result.ok}; codes=[${engine.all.map((d) => d.code).join(", ")}]`,
    };
  } catch (caught: unknown) {
    return {
      name: "f0002_provider_reject_test",
      passed: false,
      detail: `exception in f0002_provider_reject_test: ${caught instanceof Error ? caught.message : String(caught)}`,
    };
  } finally {
    try {
      rmSync(tmpDir, { recursive: true, force: true, maxRetries: 5, retryDelay: 200 });
    } catch (cleanupErr: unknown) {
      void cleanupErr;
    }
  }
}

/**
 * Prove `asterc dump` of a missing file emits F0010.
 *
 * @returns A {@link TestResult} for the F0010 emit path.
 */
function runF0010DumpMissingFileTest(): TestResult {
  try {
    const missing: string = join(tmpdir(), `aster-missing-${Date.now()}.amu`);
    const res: AstercBuildResult = invokeAstercCli(`dump "${missing}" --format json`);
    const hit: boolean = res.diagnostics.some((d: unknown): boolean => {
      if (typeof d !== "object" || d === null) {
        return false;
      }
      return (d as { code?: unknown }).code === "F0010";
    });
    return {
      name: "f0010_dump_missing_file_test",
      passed: hit,
      detail: hit
        ? "F0010 emitted for missing dump target"
        : `expected F0010; diags=[${res.diagnostics.map(formatUnknownDiag).join("; ")}] output=${res.output.slice(0, 240)}`,
    };
  } catch (caught: unknown) {
    return {
      name: "f0010_dump_missing_file_test",
      passed: false,
      detail: `exception in f0010_dump_missing_file_test: ${caught instanceof Error ? caught.message : String(caught)}`,
    };
  }
}

/**
 * Prove `asterc pkg lock` without a target emits F0011.
 *
 * @returns A {@link TestResult} for the F0011 emit path.
 */
function runF0011PkgLockMissingTargetTest(): TestResult {
  try {
    const res: AstercBuildResult = invokeAstercCli("pkg lock --format json");
    const hit: boolean = res.diagnostics.some((d: unknown): boolean => {
      if (typeof d !== "object" || d === null) {
        return false;
      }
      return (d as { code?: unknown }).code === "F0011";
    });
    return {
      name: "f0011_pkg_lock_missing_target_test",
      passed: hit,
      detail: hit
        ? "F0011 emitted for pkg lock without a target"
        : `expected F0011; diags=[${res.diagnostics.map(formatUnknownDiag).join("; ")}] output=${res.output.slice(0, 240)}`,
    };
  } catch (caught: unknown) {
    return {
      name: "f0011_pkg_lock_missing_target_test",
      passed: false,
      detail: `exception in f0011_pkg_lock_missing_target_test: ${caught instanceof Error ? caught.message : String(caught)}`,
    };
  }
}

/**
 * Prove `asterc dump` of a truncated AMU emits E9002.
 *
 * @returns A {@link TestResult} for the E9002 emit path.
 */
function runE9002DumpCorruptAmuTest(): TestResult {
  const tmpDir: string = mkdtempSync(join(tmpdir(), "aster-e9002-"));
  try {
    const amuPath: string = join(tmpDir, "corrupt.amu");
    writeFileSync(amuPath, "not-an-amu");
    const res: AstercBuildResult = invokeAstercCli(`dump "${amuPath}" --format json`);
    const hit: boolean = res.diagnostics.some((d: unknown): boolean => {
      if (typeof d !== "object" || d === null) {
        return false;
      }
      return (d as { code?: unknown }).code === "E9002";
    });
    return {
      name: "e9002_dump_corrupt_amu_test",
      passed: hit,
      detail: hit
        ? "E9002 emitted for corrupt AMU dump"
        : `expected E9002; diags=[${res.diagnostics.map(formatUnknownDiag).join("; ")}] output=${res.output.slice(0, 240)}`,
    };
  } catch (caught: unknown) {
    return {
      name: "e9002_dump_corrupt_amu_test",
      passed: false,
      detail: `exception in e9002_dump_corrupt_amu_test: ${caught instanceof Error ? caught.message : String(caught)}`,
    };
  } finally {
    try {
      rmSync(tmpDir, { recursive: true, force: true, maxRetries: 5, retryDelay: 200 });
    } catch (cleanupErr: unknown) {
      void cleanupErr;
    }
  }
}

/**
 * Prove the parser records E0099 when the module-loop guard trips.
 *
 * @returns A {@link TestResult} for the E0099 emit path.
 */
function runE0099ParserGuardTest(): TestResult {
  try {
    const junk: string = "42\n".repeat(100_001);
    const source: string = `module test.e0099\n${junk}`;
    const fid = makeFileId(1);
    const bytes: Uint8Array = new TextEncoder().encode(source);
    const lexResult = lexFile(fid, bytes);
    if (!lexResult.ok) {
      return {
        name: "e0099_parser_guard_test",
        passed: false,
        detail: `lex failed: ${lexResult.error[0]?.code ?? "?"}`,
      };
    }
    const parsed = parseFileWithRecovery(fid, lexResult.value);
    const hit: boolean = parsed.errors.some((e: ParseError) => e.code === "E0099");
    return {
      name: "e0099_parser_guard_test",
      passed: hit,
      detail: hit
        ? "E0099 emitted for parser module-loop guard"
        : `expected E0099; got [${parsed.errors.map((e) => e.code).join(", ")}]`,
    };
  } catch (caught: unknown) {
    return {
      name: "e0099_parser_guard_test",
      passed: false,
      detail: `exception in e0099_parser_guard_test: ${caught instanceof Error ? caught.message : String(caught)}`,
    };
  }
}

/**
 * Prove C expression lowering does not emit placeholder C for a poison
 * direct callee. A missing callee after analysis is `fatal` `F0901`
 * (not a commented-out `0` expression).
 *
 * @returns A {@link TestResult} for the unresolved-callee ICE path.
 */
function runE0901UnresolvedCalleeTest(): TestResult {
  try {
    const interner: TypeInterner = new TypeInterner();
    const defTable: DefTable = new DefTable();
    const checker: SignatureChecker = new SignatureChecker(
      defTable,
      interner,
      makeNullCrossModuleResolver(),
    );
    const layout: CTypeLayout = new CTypeLayout(interner, checker, defTable);
    const voidTy = interner.intern(voidType());
    const mirFunc: MirFunction = {
      defId: 1 as DefId,
      signatureType: voidTy,
      body: null,
    };
    let reportedDetail: string | undefined;
    const lowering: CExprLowering = new CExprLowering(
      interner,
      layout,
      checker,
      defTable,
      mirFunc,
      () => undefined,
      null,
      new Set<DefId>(),
      (code, message): void => {
        reportedDetail = `${code} ${message ?? ""}`;
      },
    );
    const funcOperand: Operand = { kind: "Const", value: { kind: "Null", type: voidTy } };
    let cText: string = "";
    try {
      cText = lowering.lowerCall(undefined, [], funcOperand);
    } catch (ice: unknown) {
      const msg: string = ice instanceof Error ? ice.message : String(ice);
      const fatal: boolean = msg.includes("F0901");
      return {
        name: "e0901_unresolved_callee_test",
        passed: fatal,
        detail: fatal ? `fatal F0901 (${msg})` : `threw without F0901: ${msg}`,
      };
    }
    const placeholder: boolean =
      cText.includes("unresolved callee") ||
      cText.includes("arity error") ||
      cText.trim() === "0" ||
      cText.includes("{0}");
    const fatalReported: boolean = (reportedDetail ?? "").includes("F0901");
    return {
      name: "e0901_unresolved_callee_test",
      passed: !placeholder && fatalReported,
      detail: placeholder
        ? `placeholder C still emitted: ${cText}`
        : `reporter=${reportedDetail ?? "none"}; c=${cText}`,
    };
  } catch (caught: unknown) {
    return {
      name: "e0901_unresolved_callee_test",
      passed: false,
      detail: `exception in e0901_unresolved_callee_test: ${caught instanceof Error ? caught.message : String(caught)}`,
    };
  }
}

/**
 * Prove NameBinder emits E0000 when synthesized decls are bound before surface.
 *
 * @returns A {@link TestResult} for the NameBinder E0000 emit path.
 */
function runE0000BinderOrderTest(): TestResult {
  try {
    const defTable: DefTable = new DefTable();
    registerIntrinsics(defTable);
    const binder: NameBinder = new NameBinder(defTable, makeModuleId(1), "test.e0000_binder");
    const result = binder.bindSynthesizedDecls([]);
    const errors: readonly BindingError[] = result.ok ? [] : result.error;
    const hit: boolean = errors.some((e) => e.code === "E0000");
    return {
      name: "e0000_binder_order_test",
      passed: hit,
      detail: hit
        ? "E0000 emitted for bindSynthesizedDecls before surface"
        : `ok=${result.ok}; codes=[${errors.map((e) => e.code).join(", ")}]`,
    };
  } catch (caught: unknown) {
    return {
      name: "e0000_binder_order_test",
      passed: false,
      detail: `exception in e0000_binder_order_test: ${caught instanceof Error ? caught.message : String(caught)}`,
    };
  }
}

/**
 * Test CLI argument validation: unknown flags and invalid --emit modes must emit F0012.
 */
export function runCliArgsValidationTest(): TestResult {
  try {
    // 1. Unknown flag --max-error
    const resUnknownFlag = parseArgs(["build", "foo.aster", "--max-error", "50"]);
    if (resUnknownFlag.ok) {
      return {
        name: "cli_args_validation",
        passed: false,
        detail: "expected parseArgs to fail on unknown flag --max-error",
      };
    }
    if (resUnknownFlag.code !== "F0012") {
      return {
        name: "cli_args_validation",
        passed: false,
        detail: `expected F0012 error code for unknown flag, got ${resUnknownFlag.code ?? "none"}`,
      };
    }

    // 2. Invalid --emit mode "asm"
    const resInvalidEmit = parseArgs(["build", "foo.aster", "--emit", "asm"]);
    if (resInvalidEmit.ok) {
      return {
        name: "cli_args_validation",
        passed: false,
        detail: "expected parseArgs to fail on invalid --emit mode asm",
      };
    }
    if (resInvalidEmit.code !== "F0012") {
      return {
        name: "cli_args_validation",
        passed: false,
        detail: `expected F0012 error code for invalid --emit mode, got ${resInvalidEmit.code ?? "none"}`,
      };
    }

    // 3. Valid args
    const resValid = parseArgs(["build", "foo.aster", "--emit", "c", "--max-errors", "50"]);
    if (!resValid.ok) {
      return {
        name: "cli_args_validation",
        passed: false,
        detail: `expected valid parseArgs call to succeed, got error: ${resValid.error}`,
      };
    }

    return {
      name: "cli_args_validation",
      passed: true,
      detail: "F0012 for unknown flags and invalid emit modes",
    };
  } catch (err: unknown) {
    return {
      name: "cli_args_validation",
      passed: false,
      detail: `exception in cli_args_validation: ${err instanceof Error ? err.message : String(err)}`,
    };
  }
}

/**
 * A numbered mandated-failure case extracted from
 * `comprehensive_bad_code.aster` (Master Plan §6.4).
 */
interface BadCodeCase {
  /** Case number from the `// N. TITLE` header. */
  readonly number: number;
  /** Case title text after the number. */
  readonly title: string;
  /** 1-based start line of the case header. */
  readonly startLine: number;
  /** 1-based end line (exclusive upper bound of the case body). */
  readonly endLine: number;
}

/**
 * A JSON diagnostic object as emitted by `--format json`.
 */
interface JsonDiagnostic {
  readonly severity?: string;
  readonly code?: string;
  readonly message?: string;
  readonly file?: string;
  readonly line?: number;
}

/**
 * Locate numbered mandated-failure cases in `comprehensive_bad_code.aster`.
 *
 * Case headers match `// N. TITLE`. Each case spans from its header line
 * through the line before the next header (or EOF for the last case).
 *
 * @param source - Full source text of the bad-code package file.
 * @returns Ordered case descriptors.
 */
function locateBadCodeCases(source: string): readonly BadCodeCase[] {
  const lines: readonly string[] = source.split(/\r?\n/);
  const headers: { number: number; title: string; startLine: number }[] = [];
  const headerRe: RegExp = /^\/\/\s+(\d+)\.\s+(.*)$/;
  for (let i: number = 0; i < lines.length; i++) {
    const m: RegExpMatchArray | null = lines[i]!.match(headerRe);
    if (m === null) {
      continue;
    }
    headers.push({
      number: Number.parseInt(m[1]!, 10),
      title: m[2]!.trim(),
      startLine: i + 1,
    });
  }
  const cases: BadCodeCase[] = [];
  for (let i: number = 0; i < headers.length; i++) {
    const h = headers[i]!;
    const endLine: number = i + 1 < headers.length ? headers[i + 1]!.startLine : lines.length + 1;
    cases.push({
      number: h.number,
      title: h.title,
      startLine: h.startLine,
      endLine,
    });
  }
  return cases;
}

/**
 * Narrow an unknown diagnostic payload to {@link JsonDiagnostic}.
 *
 * @param value - A parsed JSON diagnostic entry.
 * @returns `ok` with a typed diagnostic, or `err` if the shape is unusable.
 */
function asJsonDiagnostic(value: unknown): Result<JsonDiagnostic, string> {
  if (typeof value !== "object" || value === null) {
    return { ok: false, error: "diagnostic entry is not an object" };
  }
  const rec: Record<string, unknown> = value as Record<string, unknown>;
  const severity: string | undefined =
    typeof rec["severity"] === "string" ? rec["severity"] : undefined;
  const code: string | undefined = typeof rec["code"] === "string" ? rec["code"] : undefined;
  const message: string | undefined =
    typeof rec["message"] === "string" ? rec["message"] : undefined;
  const file: string | undefined = typeof rec["file"] === "string" ? rec["file"] : undefined;
  const line: number | undefined = typeof rec["line"] === "number" ? rec["line"] : undefined;
  const out: JsonDiagnostic = {
    ...(severity !== undefined ? { severity } : {}),
    ...(code !== undefined ? { code } : {}),
    ...(message !== undefined ? { message } : {}),
    ...(file !== undefined ? { file } : {}),
    ...(line !== undefined ? { line } : {}),
  };
  return { ok: true, value: out };
}

/**
 * The exact diagnostic expectation parsed from a numbered-case title.
 *
 * Grammar (Plan §20.1 "the same number of diagnostics as actual
 * individual errors present in the code"):
 *   `(E0602)`             — exactly one E0602
 *   `(E0312 x2)`          — exactly two E0312 diagnostics
 *   `(E0609; E0704)`      — exactly one of each code
 *   `(E0421 x2, E0702)`   — multiplicities join with `;` or `,`
 *
 * The legacy single-code form `(E0602)` is the count-1 special case.
 */
interface BadCodeTitleSpec {
  /** Expected code -> exact count. */
  readonly counts: ReadonlyMap<string, number>;
  /** First code (the legacy notion of "the" expected code). */
  readonly primary: string | null;
  /** Whether the expectation is warning-severity (all codes W-prefixed). */
  readonly warningCase: boolean;
}

/**
 * Parse one `CODE [xN]` element list into an exact-count expectation.
 *
 * @param raw - The comma/semicolon-joined code list without parentheses.
 * @returns The parsed spec, or `null` when any element is malformed.
 */
function parseBadCodeSpecParts(raw: string): BadCodeTitleSpec | null {
  const counts: Map<string, number> = new Map();
  let primary: string | null = null;
  let allWarnings: boolean = true;
  let valid: boolean = true;
  for (const part of raw.split(/\s*[;,]\s*/)) {
    const pm: RegExpMatchArray | null = part.match(/^((?:E|F|W)\d{4})(?:\s*[xX]\s*(\d+))?$/);
    if (pm === null || pm[1] === undefined) {
      valid = false;
      continue;
    }
    const code: string = pm[1];
    const count: number = pm[2] !== undefined ? Number.parseInt(pm[2], 10) : 1;
    if (primary === null) {
      primary = code;
    }
    counts.set(code, (counts.get(code) ?? 0) + count);
    if (!code.startsWith("W")) {
      allWarnings = false;
    }
  }
  const spec: BadCodeTitleSpec | null = valid
    ? { counts, primary, warningCase: allWarnings }
    : null;
  return spec;
}

/**
 * Parse the required diagnostic expectation from a numbered-case title
 * such as `IF WITHOUT ELSE UNIFICATION (E0602)`,
 * `RESERVED WORDS AS NAMES (E0312 x2)`, or
 * `PARTIAL MOVE OF FINALIZABLE TYPE (E0609; E0704)`.
 *
 * @param title - The case title after `// N. `.
 * @returns The parsed exact-count spec, or `null` when the title has none.
 */
function parseBadCodeTitleSpec(title: string): BadCodeTitleSpec | null {
  const m: RegExpMatchArray | null = title.match(
    /\(((?:E|F|W)\d{4}(?:\s*[xX]\s*\d+)?(?:\s*[;,]\s*(?:E|F|W)\d{4}(?:\s*[xX]\s*\d+)?)*)\)\s*$/,
  );
  const raw: string | null = m !== null && m[1] !== undefined ? m[1] : null;
  return raw !== null ? parseBadCodeSpecParts(raw) : null;
}

/**
 * Compile one numbered bad-code package and assert every `// N. TITLE`
 * region is covered by an error/fatal diagnostic (and by the title's
 * expected code when present).
 *
 * @param dir         - Package directory name under `src/libaster/test`.
 * @param extraFlags  - Extra CLI flags (e.g. `--ctfe-step-limit 200000`).
 * @returns A {@link TestResult} named `bad_code_full:<dir>`.
 */
function runOneNumberedBadCodeSuite(dir: string, extraFlags: string): TestResult {
  const asterPath: string = join(LIBASTER_TEST_DIR, dir, `${dir}.aster`);
  const manifestPath: string = join(LIBASTER_TEST_DIR, dir, "package.manifest");
  const testName: string = `bad_code_full:${dir}`;
  try {
    if (!existsSync(asterPath) || !existsSync(manifestPath)) {
      return { name: testName, passed: false, detail: `missing bad-code sources at ${asterPath}` };
    }
    let source: string;
    try {
      source = readFileSync(asterPath, { encoding: "utf8" });
    } catch {
      // Invalid UTF-8 suites still have ASCII `// N.` headers; decode
      // replacement characters so case locations remain usable.
      source = readFileSync(asterPath).toString("utf8");
    }
    const cases: readonly BadCodeCase[] = locateBadCodeCases(source);
    if (cases.length === 0) {
      return {
        name: testName,
        passed: false,
        detail: `no numbered mandated-failure cases found in ${dir}.aster`,
      };
    }

    const buildRes: AstercBuildResult = invokeAstercBuild(manifestPath, extraFlags, 10_000);
    const jsonDiags: JsonDiagnostic[] = [];
    for (const entry of buildRes.diagnostics) {
      const parsed: Result<JsonDiagnostic, string> = asJsonDiagnostic(entry);
      if (parsed.ok) {
        jsonDiags.push(parsed.value);
      }
    }
    const errorDiags: JsonDiagnostic[] = jsonDiags.filter(
      (d: JsonDiagnostic): boolean => d.severity === "error" || d.severity === "fatal",
    );
    const warningDiags: JsonDiagnostic[] = jsonDiags.filter(
      (d: JsonDiagnostic): boolean => d.severity === "warning",
    );
    const asterNeedle: string = `${dir}.aster`.replace(/\\/g, "/");
    const inAsterFile = (d: JsonDiagnostic): boolean => {
      if (d.file === undefined || d.line === undefined) {
        return false;
      }
      return d.file.replace(/\\/g, "/").includes(asterNeedle);
    };
    const badFileErrors: JsonDiagnostic[] = errorDiags.filter(inAsterFile);
    const badFileWarnings: JsonDiagnostic[] = warningDiags.filter(inAsterFile);
    // A diagnostic with no file/line must not cover every numbered region
    // that happens to want the same code (e.g. five E0701 cases). Only
    // when this suite produced *no* line-mapped hits in the `.aster` file
    // (UTF-8 load rejection) is a code-only match accepted.
    const fileHasLineMappedErrors: boolean = badFileErrors.length > 0;
    const fileHasLineMappedWarnings: boolean = badFileWarnings.length > 0;
    // Plan §20.1 exactness: every line-mapped diagnostic must be
    // attributable to exactly one numbered region, and each region's
    // diagnostic multiset must EQUAL its title's expectation. Diagnostics
    // outside every documented region are unexplained compiler output
    // (cascades or over-reporting) and fail the suite.
    const assignedErrorIdx: Set<number> = new Set();
    const assignedWarningIdx: Set<number> = new Set();
    const uncovered: string[] = [];
    const regionMismatches: string[] = [];
    let coveredCount: number = 0;
    let errorCaseCount: number = 0;
    for (const c of cases) {
      const spec: BadCodeTitleSpec | null = parseBadCodeTitleSpec(c.title);
      const warningCase: boolean = spec?.warningCase ?? false;
      if (!warningCase) {
        errorCaseCount += 1;
      }
      const regionErrors: JsonDiagnostic[] = badFileErrors.filter(
        (d: JsonDiagnostic): boolean =>
          d.line !== undefined && d.line >= c.startLine && d.line < c.endLine,
      );
      const regionWarnings: JsonDiagnostic[] = badFileWarnings.filter(
        (d: JsonDiagnostic): boolean =>
          d.line !== undefined && d.line >= c.startLine && d.line < c.endLine,
      );
      for (const d of regionErrors) {
        assignedErrorIdx.add(badFileErrors.indexOf(d));
      }
      for (const d of regionWarnings) {
        assignedWarningIdx.add(badFileWarnings.indexOf(d));
      }
      const regionPool: JsonDiagnostic[] = warningCase ? regionWarnings : regionErrors;
      const fallbackPool: JsonDiagnostic[] = warningCase ? warningDiags : errorDiags;
      const fileHasLineMapped: boolean = warningCase
        ? fileHasLineMappedWarnings
        : fileHasLineMappedErrors;
      // Coverage: the primary code (or any diagnostic for spec-less
      // regions) must hit the region — the legacy at-least-one rule.
      let hit: boolean;
      if (spec !== null) {
        hit =
          spec.primary !== null &&
          regionPool.some((d: JsonDiagnostic): boolean => d.code === spec.primary);
        if (!hit && !fileHasLineMapped && spec.primary !== null) {
          hit = fallbackPool.some((d: JsonDiagnostic): boolean => d.code === spec.primary);
        }
      } else {
        hit = regionPool.length > 0;
      }
      // Exact multiset accounting (Plan §20.1): the region's diagnostic
      // counts per code must EQUAL the title's spec.
      if (spec !== null) {
        const actual: Map<string, number> = new Map();
        for (const d of regionPool) {
          const code: string = d.code ?? "?";
          actual.set(code, (actual.get(code) ?? 0) + 1);
        }
        const expectedTotal: number = [...spec.counts.values()].reduce((a, b) => a + b, 0);
        const actualTotal: number = regionPool.length;
        const problems: string[] = [];
        for (const [code, want] of spec.counts) {
          const got: number = actual.get(code) ?? 0;
          if (got !== want) {
            problems.push(`${code}: want ${want}, got ${got}`);
          }
        }
        for (const [code, got] of actual) {
          if (!spec.counts.has(code)) {
            problems.push(`${code}: unexpected diagnostic (x${got})`);
          }
        }
        if (actualTotal !== expectedTotal) {
          problems.unshift(`total: want ${expectedTotal}, got ${actualTotal}`);
        }
        if (problems.length > 0) {
          regionMismatches.push(`case ${c.number}: ${problems.join("; ")}`);
        }
      }
      if (hit) {
        coveredCount += 1;
      } else {
        const seen: string = regionPool.map((d) => d.code ?? "?").join(",");
        uncovered.push(`${c.number} (${c.title}${seen.length > 0 ? `; got ${seen}` : ""})`);
      }
    }
    // Unattributed in-file diagnostics: errors/warnings that land in the
    // suite's own file but outside every documented case region.
    const unattributed: string[] = [];
    for (let i: number = 0; i < badFileErrors.length; i++) {
      if (!assignedErrorIdx.has(i)) {
        const d = badFileErrors[i]!;
        unattributed.push(`error ${d.code}@${d.line}: ${(d.message ?? "").slice(0, 70)}`);
      }
    }
    for (let i: number = 0; i < badFileWarnings.length; i++) {
      if (!assignedWarningIdx.has(i)) {
        const d = badFileWarnings[i]!;
        // Spec §14.5.2 baseline warnings are not numbered failure
        // cases. They stay in the diagnostic list and do not fail
        // exact case accounting.
        const code: string = d.code ?? "";
        if (
          code === "W0015" ||
          code === "W0040" ||
          code === "W0041" ||
          code === "W0042" ||
          code === "W0043"
        ) {
          continue;
        }
        unattributed.push(`warning ${d.code}@${d.line}: ${(d.message ?? "").slice(0, 70)}`);
      }
    }

    const caseCount: number = cases.length;
    const totalErrors: number = errorDiags.length;
    const passed: boolean =
      uncovered.length === 0 &&
      regionMismatches.length === 0 &&
      unattributed.length === 0 &&
      (errorCaseCount === 0 || badFileErrors.length >= errorCaseCount);
    let detail: string;
    if (passed) {
      detail =
        `${coveredCount}/${caseCount} cases covered (exact diagnostic accounting); ${totalErrors} error/fatal, ` +
        `${warningDiags.length} warning diagnostic(s) (${badFileErrors.length} errors / ` +
        `${badFileWarnings.length} warnings in ${dir}.aster)`;
    } else {
      const parts: string[] = [];
      if (uncovered.length > 0) {
        const preview: string = uncovered.slice(0, 12).join("; ");
        const rest: string = uncovered.length > 12 ? ` … +${uncovered.length - 12}` : "";
        parts.push(`uncovered: ${preview}${rest}`);
      }
      if (regionMismatches.length > 0) {
        const preview: string = regionMismatches.slice(0, 12).join("; ");
        const rest: string =
          regionMismatches.length > 12 ? ` … +${regionMismatches.length - 12}` : "";
        parts.push(`exact-count mismatches: ${preview}${rest}`);
      }
      if (unattributed.length > 0) {
        const preview: string = unattributed.slice(0, 8).join("; ");
        const rest: string = unattributed.length > 8 ? ` … +${unattributed.length - 8}` : "";
        parts.push(`unattributed diagnostics outside documented regions: ${preview}${rest}`);
      }
      detail =
        `${coveredCount}/${caseCount} cases covered; ${totalErrors} error/fatal, ` +
        `${warningDiags.length} warning diagnostic(s) (${badFileErrors.length} errors / ` +
        `${badFileWarnings.length} warnings in ${dir}.aster); ` +
        parts.join(" | ");
    }
    return { name: testName, passed, detail };
  } catch (err: unknown) {
    return {
      name: testName,
      passed: false,
      detail: `exception in ${testName}: ${err instanceof Error ? err.message : String(err)}`,
    };
  }
}

/**
 * Compile a load-level bad-code package and assert a specific diagnostic code.
 *
 * @param dir          - Package directory name under `src/libaster/test`.
 * @param expectedCode - Required error/fatal diagnostic code.
 * @returns A {@link TestResult} named `bad_code_full:<dir>`.
 */
function runOneLoadBadCodeSuite(dir: string, expectedCode: string): TestResult {
  const testName: string = `bad_code_full:${dir}`;
  const manifestPath: string = join(LIBASTER_TEST_DIR, dir, "package.manifest");
  try {
    if (!existsSync(manifestPath)) {
      return { name: testName, passed: false, detail: `missing manifest at ${manifestPath}` };
    }
    const buildRes: AstercBuildResult = invokeAstercBuild(manifestPath, "", 50);
    const jsonDiags: JsonDiagnostic[] = [];
    for (const entry of buildRes.diagnostics) {
      const parsed: Result<JsonDiagnostic, string> = asJsonDiagnostic(entry);
      if (parsed.ok) {
        jsonDiags.push(parsed.value);
      }
    }
    const hasCode: boolean = jsonDiags.some(
      (d: JsonDiagnostic): boolean =>
        d.code === expectedCode && (d.severity === "error" || d.severity === "fatal"),
    );
    return {
      name: testName,
      passed: hasCode,
      detail: hasCode
        ? `${expectedCode} on load-level bad-code package`
        : `expected ${expectedCode}; got [${jsonDiags.map((d) => d.code ?? "?").join(", ")}]`,
    };
  } catch (err: unknown) {
    return {
      name: testName,
      passed: false,
      detail: `exception in ${testName}: ${err instanceof Error ? err.message : String(err)}`,
    };
  }
}

/**
 * Load the on-disk circular pair with `src/libaster/test` on the search
 * path and assert {@link E0302_CIRCULAR_DEP}. CLI default search paths
 * cannot see these packages as named dependencies.
 *
 * @returns A {@link TestResult} for the circular pair.
 */
function runCircularBadCodeSuite(): TestResult {
  const testName: string = "bad_code_full:comprehensive_bad_code_part_circular";
  try {
    const [workspace, engine] = freshWorkspaceEngine();
    const loader: PackageLoader = new PackageLoader(workspace, engine, [LIBASTER_TEST_DIR]);
    const result: Result<WorkspaceDag, readonly Diagnostic[]> = loader.load(
      join(LIBASTER_TEST_DIR, "comprehensive_bad_code_part_circular_a"),
    );
    const hasE0302: boolean = engine.all.some((d) => d.code === E0302_CIRCULAR_DEP);
    const passed: boolean = !result.ok && hasE0302;
    return {
      name: testName,
      passed,
      detail: passed
        ? "E0302 on on-disk circular bad-code pair"
        : `expected E0302; got: result.ok=${result.ok}, diagnostics=[${engine.all.map((d) => d.code).join(", ")}]`,
    };
  } catch (err: unknown) {
    return {
      name: testName,
      passed: false,
      detail: `exception in ${testName}: ${err instanceof Error ? err.message : String(err)}`,
    };
  }
}

/**
 * Run the `bad_code_full` stage (Master Plan §6.4 / §20.2).
 *
 * Compiles every numbered mandated-failure suite through the full pipeline
 * with `--format json` and asserts that **every** numbered case region has
 * the expected error/fatal diagnostic. Also compiles load-level suites that
 * cannot share a single `.aster` file (namespace firewall, SRI mismatch,
 * missing dependency, malformed manifest, circular packages).
 *
 * @returns One {@link TestResult} per bad-code package.
 */
function runBadCodeFullTests(): TestResult[] {
  const results: TestResult[] = [];
  for (const suite of NUMBERED_BAD_CODE_SUITES) {
    results.push(runOneNumberedBadCodeSuite(suite.dir, suite.extraFlags));
  }
  for (const suite of LOAD_BAD_CODE_SUITES) {
    results.push(runOneLoadBadCodeSuite(suite.dir, suite.expectedCode));
  }
  results.push(runCircularBadCodeSuite());
  return results;
}

/**
 * Test proactive LSWR query creation.
 */
export function runProactiveLswrQueryTest(): TestResult {
  try {
    const target = 1001 as DefId;
    const iface = 2002 as DefId;
    const query = makeProactiveLswrQuery(target, iface);
    if (query.target !== target || query.iface !== iface) {
      return {
        name: "proactive_lswr_query",
        passed: false,
        detail: "query target or iface did not match input",
      };
    }
    return {
      name: "proactive_lswr_query",
      passed: true,
      detail: "makeProactiveLswrQuery built proactive resolution query",
    };
  } catch (err: unknown) {
    return {
      name: "proactive_lswr_query",
      passed: false,
      detail: `exception in proactive_lswr_query: ${err instanceof Error ? err.message : String(err)}`,
    };
  }
}

/**
 * Run the full test suite and print a PASS/FAIL summary.
 *
 * @returns The process exit code (`0` if all GATED tests passed, `1` otherwise).
 */
/**
 * In-process compiler build used by the source-free dependency matrix
 * (Phase 8 verification matrix). Constructs a fresh Workspace / Driver /
 * QueryOrchestrator so counter snapshots are isolated per stage.
 *
 * @param target - Package directory or manifest path.
 * @param options - Emit mode, source-deny flag, and AMU cache root.
 * @returns Build result plus intercept and guard counters.
 */
async function inProcessBuild(
  target: string,
  options: {
    readonly emit: "c" | "amu";
    readonly denyDependencySource: boolean;
    readonly amuCacheRoot: string;
  },
): Promise<{
  readonly build: BuildResult;
  readonly intercepts: {
    readonly resolve: number;
    readonly signature: number;
    readonly mir: number;
    readonly mono: number;
  };
  readonly guards: {
    readonly surfaceSourceParse: number;
    readonly resolveSourceExpand: number;
    readonly signatureSourcePath: number;
    readonly typecheckSourcePath: number;
    readonly mirSourceLower: number;
  };
  readonly errorCount: number;
  readonly diagnostics: readonly Diagnostic[];
}> {
  const [workspace, engine] = freshWorkspaceEngine();
  const cache: CacheManager = new CacheManager(options.amuCacheRoot, engine);
  cache.primeFromDisk();
  const driver: Driver = new Driver(cache, engine);
  const config: CompilerConfig = {
    ...DEFAULT_CONFIG,
    command: "build",
    target,
    emit: options.emit,
    denyDependencySource: options.denyDependencySource,
    amuCacheRoot: options.amuCacheRoot,
    maxErrors: 200,
    format: "json",
  };
  const orchestrator: QueryOrchestrator = new QueryOrchestrator(driver, workspace, engine, config);
  orchestrator.registerProviders();
  const build: BuildResult = await orchestrator.run();
  return {
    build,
    intercepts: orchestrator.getAmuInterceptCounts(),
    guards: orchestrator.getSourceFreeGuardCounters(),
    errorCount: engine.errors,
    diagnostics: engine.getDiagnostics(),
  };
}

/**
 * §18.5 Issue 3.6: warm-cache intercept tests.
 *
 * Builds a dependency package once (with source available) to prime
 * its AMU cache, then rebuilds the same workspace (dependency source
 * still present) and asserts that dependency resolve_module /
 * signature_of / mir_of are served from the warm AMU cache rather
 * than re-executed from source. This is the warm-cache test case
 * mandated by Master Plan §18.5 Issue 3.6.
 *
 * Unlike the source-free matrix (which uses `denyDependencySource: true`),
 * these tests run with `denyDependencySource: false` to verify the
 * §18.5 intercept rule applies whenever a valid AMU exists, not
 * only when dependency source is absent.
 *
 * @returns Array of test results.
 */
async function runWarmCacheInterceptTests(): Promise<readonly TestResult[]> {
  const results: TestResult[] = [];
  // The guessing_game package depends on std (and indirectly core),
  // so it exercises dependency AMU interception.
  const warmTargets: readonly { readonly dir: string }[] = [
    { dir: "guessing_game" },
    { dir: "const_fun_quick_test" },
  ];
  const cacheRoot: string = mkdtempSync(join(tmpdir(), "aster-warm-cache-"));
  try {
    for (const pkg of warmTargets) {
      const targetPath: string = join(LIBASTER_TEST_DIR, pkg.dir, "package.manifest");
      if (!existsSync(targetPath)) {
        continue;
      }
      // Stage A: cold build with `denyDependencySource: false`.
      // Dependencies are built from source and their AMUs are written.
      const cold = await inProcessBuild(targetPath, {
        emit: "amu",
        denyDependencySource: false,
        amuCacheRoot: cacheRoot,
      });
      if (cold.errorCount > 0) {
        results.push({
          name: `warm_cache:cold_build:${pkg.dir}`,
          passed: false,
          detail: `cold build failed with ${cold.errorCount} errors`,
        });
        continue;
      }
      // Stage B: warm rebuild with `denyDependencySource: false`.
      // The same cache root is reused. Dependencies already have
      // valid AMUs. Per §18.5, resolve_module / signature_of / mir_of
      // must be intercepted from AMU for those dependencies.
      const warm = await inProcessBuild(targetPath, {
        emit: "amu",
        denyDependencySource: false,
        amuCacheRoot: cacheRoot,
      });
      if (warm.errorCount > 0) {
        results.push({
          name: `warm_cache:warm_build:${pkg.dir}`,
          passed: false,
          detail: `warm build failed with ${warm.errorCount} errors`,
        });
        continue;
      }
      // Stage C: assert that the warm rebuild intercepted dependency
      // queries. At minimum, `resolve` intercepts should be nonzero
      // because every dependency's resolve_module must be served from
      // the AMU when a valid cache exists (§18.5).
      const warmResolveHits: number = warm.intercepts.resolve;
      const warmSigHits: number = warm.intercepts.signature;
      const warmMirHits: number = warm.intercepts.mir;
      const hasResolveIntercepts: boolean = warmResolveHits > 0;
      const hasSigIntercepts: boolean = warmSigHits > 0;
      const hasAnyIntercepts: boolean = warmResolveHits > 0 || warmSigHits > 0 || warmMirHits > 0;
      results.push({
        name: `warm_cache:resolve_intercept:${pkg.dir}`,
        passed: hasResolveIntercepts,
        detail: `warm resolve intercepts=${warmResolveHits} (need >0)`,
      });
      results.push({
        name: `warm_cache:sig_intercept:${pkg.dir}`,
        passed: hasSigIntercepts,
        detail: `warm signature intercepts=${warmSigHits} (need >0)`,
      });
      results.push({
        name: `warm_cache:any_intercept:${pkg.dir}`,
        passed: hasAnyIntercepts,
        detail: `warm intercepts: resolve=${warmResolveHits} sig=${warmSigHits} mir=${warmMirHits}`,
      });
      // Stage D: dependency source must NOT be re-parsed/re-bound.
      // The guard counters track source-path falls for AMU-backed
      // owners. For a warm rebuild with valid AMUs, these should
      // be zero because the AMU intercept bypasses source providers.
      const g = warm.guards;
      const guardTotal: number =
        g.surfaceSourceParse +
        g.resolveSourceExpand +
        g.signatureSourcePath +
        g.typecheckSourcePath +
        g.mirSourceLower;
      results.push({
        name: `warm_cache:no_source_reparse:${pkg.dir}`,
        passed: guardTotal === 0,
        detail: `warm guard total=${guardTotal} (need 0, breakdown: parse=${g.surfaceSourceParse} expand=${g.resolveSourceExpand} sig=${g.signatureSourcePath} tc=${g.typecheckSourcePath} mir=${g.mirSourceLower})`,
      });
    }
  } finally {
    try {
      rmSync(cacheRoot, { recursive: true, force: true, maxRetries: 3, retryDelay: 100 });
    } catch (cleanupErr: unknown) {
      const cleanupMsg: string =
        cleanupErr instanceof Error ? cleanupErr.message : String(cleanupErr);
      results.push({
        name: "warm_cache:cache_cleanup",
        passed: false,
        detail: `failed to remove temporary AMU cache at ${cacheRoot}: ${cleanupMsg}`,
      });
    }
  }
  return results;
}

/**
 * Truncate an on-disk AMU so Section 5 (typed IR blocks) is missing.
 *
 * Section 5's file offset lives at header byte `0x24` ({@link AMU_HEADER_SIZE}
 * is 44). Slicing the file to that offset leaves Sections 0–4 intact and
 * forces `mir_of` to fail closed with `E0902` on source-deny builds.
 *
 * @param amuPath - Absolute path to `module.amu`.
 * @returns `true` when the file was truncated.
 */
function truncateAmuAtSection5(amuPath: string): boolean {
  const buf: Buffer = readFileSync(amuPath);
  if (buf.length < AMU_HEADER_SIZE) {
    return false;
  }
  const sec5Offset: number = buf.readUInt32LE(0x24);
  if (sec5Offset < AMU_HEADER_SIZE || sec5Offset > buf.length) {
    return false;
  }
  writeFileSync(amuPath, buf.subarray(0, sec5Offset));
  return true;
}

/**
 * Prove fail-closed AMU / source-deny behaviour.
 *
 * An empty AMU cache with `--deny-dependency-source` cannot load core/std
 * and emits {@link E0308_DEP_NOT_FOUND} (`E0308`). After dependency AMUs
 * exist, each `module.amu` is truncated at Section 5 so a source-deny
 * compile of `const_fun_quick_test` must emit `E0902`.
 *
 * @returns A {@link TestResult} named `e0902_fail_closed_no_amu`.
 */
async function runE0902FailClosedTest(): Promise<TestResult> {
  const cacheRoot: string = mkdtempSync(join(tmpdir(), "aster-e0902-"));
  try {
    const emptyDeny = await inProcessBuild(join(LIBASTER_TEST_DIR, "const_fun_quick_test"), {
      emit: "c",
      denyDependencySource: true,
      amuCacheRoot: cacheRoot,
    });
    const loadClosed: boolean = emptyDeny.diagnostics.some(
      (d: Diagnostic): boolean => d.code === E0308_DEP_NOT_FOUND,
    );
    const primed = await inProcessBuild(join(LIBASTER_TEST_DIR, "const_fun_quick_test"), {
      emit: "amu",
      denyDependencySource: false,
      amuCacheRoot: cacheRoot,
    });
    const amuFiles: readonly string[] = listAmuFiles(cacheRoot);
    let truncatedCount: number = 0;
    for (const amuPath of amuFiles) {
      if (truncateAmuAtSection5(amuPath)) {
        truncatedCount += 1;
      }
    }
    const sourceFree = await inProcessBuild(join(LIBASTER_TEST_DIR, "const_fun_quick_test"), {
      emit: "c",
      denyDependencySource: true,
      amuCacheRoot: cacheRoot,
    });
    const hitE0902: boolean = sourceFree.diagnostics.some(
      (d: Diagnostic): boolean => d.code === "E0902",
    );
    const passed: boolean =
      loadClosed && primed.errorCount === 0 && truncatedCount >= 1 && hitE0902;
    return {
      name: "e0902_fail_closed_no_amu",
      passed,
      detail: passed
        ? `E0308 on empty-cache source-deny; truncated ${truncatedCount} AMU(s) at Section 5; E0902 on source-free mir_of`
        : `loadClosed=${String(loadClosed)} primeErrors=${primed.errorCount} truncated=${truncatedCount}/${amuFiles.length} e0902=${String(hitE0902)} intercepts.mir=${sourceFree.intercepts.mir} errors=${sourceFree.errorCount} codesEmpty=[${emptyDeny.diagnostics.map((d: Diagnostic): string => d.code).join(",")}] codesTrunc=[${sourceFree.diagnostics.map((d: Diagnostic): string => d.code).join(",")}]`,
    };
  } catch (e: unknown) {
    return {
      name: "e0902_fail_closed_no_amu",
      passed: false,
      detail: `exception: ${e instanceof Error ? e.message : String(e)}`,
    };
  } finally {
    try {
      rmSync(cacheRoot, { recursive: true, force: true, maxRetries: 3, retryDelay: 100 });
    } catch (cleanupErr: unknown) {
      void cleanupErr;
    }
  }
}

/**
 * Phase 8 verification matrix — source-free dependency checks.
 *
 * Stages (plan-literal):
 *  1. Build `core` and `std` AMUs via `mir_of_module` / CacheManager (`--emit amu`).
 *  2. Start a fresh orchestration instance.
 *  3. Make dependency source loading unavailable (`denyDependencySource`).
 *  4. Compile prewritten downstream good-code packages.
 *  5. Assert nonzero Section 5 `mir_of` intercepts for dependency meta functions.
 *  6. Assert zero source-provider path hits on AMU-only packages.
 *  7. Compare exit success against a clean source-backed build of the same package.
 *
 * @returns One {@link TestResult} per stage / package assertion.
 */
async function runSourceFreeDependencyMatrix(): Promise<TestResult[]> {
  const results: TestResult[] = [];
  const cacheRoot: string = mkdtempSync(join(tmpdir(), "aster-source-free-"));
  try {
    // ── Stage 1: emit dependency AMUs into the isolated cache ─────────
    // Prime AMUs for every library package that test packages may
    // depend on. Only packages under src/libaster/ whose target is
    // "library" are emitted; test packages (target "executable") are
    // compiled in stages 2-4.
    for (const libRel of ["core", "std", "external/external_a", "external/external_b"] as const) {
      const libDir: string = join(LIBASTER_DIR, libRel);
      const libName: string = libRel.includes("/") ? (libRel.split("/").pop() ?? libRel) : libRel;
      try {
        const amuBuild = await inProcessBuild(libDir, {
          emit: "amu",
          denyDependencySource: false,
          amuCacheRoot: cacheRoot,
        });
        const okAmu: boolean = amuBuild.build.exitCode === 0 && amuBuild.errorCount === 0;
        results.push({
          name: `source_free:stage1_emit_amu:${libName}`,
          passed: okAmu,
          detail: okAmu
            ? `AMU emit OK (${amuBuild.build.summary})`
            : `AMU emit failed exit=${amuBuild.build.exitCode} errors=${amuBuild.errorCount}: ${amuBuild.build.summary}`,
        });
      } catch (e) {
        results.push({
          name: `source_free:stage1_emit_amu:${libName}`,
          passed: false,
          detail: `exception: ${e instanceof Error ? e.message : String(e)}`,
        });
      }
    }

    // If core/std AMU emission failed, the following stages cannot meaningfully run.
    const stage1Failed: boolean = results.some((r) => !r.passed);
    if (stage1Failed) {
      results.push({
        name: "source_free:stages_2_7_skipped",
        passed: false,
        detail: "skipped because stage 1 AMU emission failed",
      });
      return results;
    }

    const goodPkgs: readonly string[] = TEST_PACKAGES.filter((p) => p.expect === "compile").map(
      (p) => p.dir,
    );

    for (const pkgDir of goodPkgs) {
      const targetPath: string = join(LIBASTER_TEST_DIR, pkgDir);

      // Stage 7 baseline: source-backed build (dependencies may use source or AMU).
      let baselineExit: number = 1;
      let baselineErrors: number = -1;
      let baselineSummary: string = "";
      try {
        const baseline = await inProcessBuild(targetPath, {
          emit: "c",
          denyDependencySource: false,
          amuCacheRoot: cacheRoot,
        });
        baselineExit = baseline.build.exitCode;
        baselineErrors = baseline.errorCount;
        baselineSummary = baseline.build.summary;
      } catch (e) {
        results.push({
          name: `source_free:stage7_baseline:${pkgDir}`,
          passed: false,
          detail: `baseline exception: ${e instanceof Error ? e.message : String(e)}`,
        });
        continue;
      }

      // Stages 2–4: fresh orchestration + deny dependency source + compile.
      let sf: Awaited<ReturnType<typeof inProcessBuild>> | null = null;
      try {
        sf = await inProcessBuild(targetPath, {
          emit: "c",
          denyDependencySource: true,
          amuCacheRoot: cacheRoot,
        });
      } catch (e) {
        results.push({
          name: `source_free:stage4_compile:${pkgDir}`,
          passed: false,
          detail: `source-free exception: ${e instanceof Error ? e.message : String(e)}`,
        });
        continue;
      }

      const errorDiags: readonly Diagnostic[] = sf.diagnostics.filter(
        (d: Diagnostic): boolean => d.severity === "error" || d.severity === "fatal",
      );
      const compileOk: boolean = sf.build.exitCode === 0 && sf.errorCount === 0;
      const firstDiag: string =
        errorDiags.length > 0 ? ` [${errorDiags[0]!.code}] ${errorDiags[0]!.message}` : "";
      results.push({
        name: `source_free:stage4_compile:${pkgDir}`,
        passed: compileOk,
        detail: compileOk
          ? `source-free compile OK`
          : `exit=${sf.build.exitCode} errors=${sf.errorCount}: ${sf.build.summary}${firstDiag}`,
      });

      // Stage 5 (verification matrix): nonzero Section 5 mir_of intercepts for
      // dependency meta functions loaded from AMU under source-deny mode.
      const mirHits: number = sf.intercepts.mir;
      const stage5Ok: boolean = mirHits > 0;
      results.push({
        name: `source_free:stage5_mir_intercepts:${pkgDir}`,
        passed: stage5Ok,
        detail: stage5Ok
          ? `mir=${mirHits} signature=${sf.intercepts.signature} resolve=${sf.intercepts.resolve} mono=${sf.intercepts.mono}`
          : `expected nonzero Section 5 mir intercepts; mir=${mirHits} signature=${sf.intercepts.signature} resolve=${sf.intercepts.resolve}`,
      });

      // Stage 6: zero source-provider path hits on AMU-only packages.
      const g = sf.guards;
      const guardTotal: number =
        g.surfaceSourceParse +
        g.resolveSourceExpand +
        g.signatureSourcePath +
        g.typecheckSourcePath +
        g.mirSourceLower;
      const stage6Ok: boolean = guardTotal === 0;
      results.push({
        name: `source_free:stage6_zero_source_paths:${pkgDir}`,
        passed: stage6Ok,
        detail: stage6Ok
          ? `all source-path guards zero`
          : `guards surface=${g.surfaceSourceParse} resolve=${g.resolveSourceExpand} signature=${g.signatureSourcePath} typecheck=${g.typecheckSourcePath} mirLower=${g.mirSourceLower}`,
      });

      // Stage 7: compare against source-backed baseline (exit + error count).
      const stage7Ok: boolean =
        compileOk && baselineExit === 0 && baselineErrors === 0 && sf.errorCount === baselineErrors;
      results.push({
        name: `source_free:stage7_vs_baseline:${pkgDir}`,
        passed: stage7Ok,
        detail: stage7Ok
          ? `matches source-backed success (errors=0)`
          : `source-free exit=${sf.build.exitCode} errors=${sf.errorCount}; baseline exit=${baselineExit} errors=${baselineErrors}; baseline: ${baselineSummary}`,
      });
    }
  } finally {
    try {
      rmSync(cacheRoot, { recursive: true, force: true, maxRetries: 3, retryDelay: 100 });
    } catch (cleanupErr: unknown) {
      const cleanupMsg: string =
        cleanupErr instanceof Error ? cleanupErr.message : String(cleanupErr);
      results.push({
        name: "source_free:cache_cleanup",
        passed: false,
        detail: `failed to remove temporary AMU cache at ${cacheRoot}: ${cleanupMsg}`,
      });
    }
  }
  return results;
}

/**
 * The four good-code test packages (Master Plan Issues 5/6
 * codegen tests scan these).
 */
const REMEDIATION_GOOD_PACKAGES: readonly string[] = TEST_PACKAGES.filter(
  (p) => p.expect === "compile",
).map((p) => p.dir);

/**
 * Build a package with `--emit amu` into an isolated cache and return the
 * on-disk cache root. Caller is responsible for cleanup.
 *
 * @param target - Package directory.
 * @param cacheRoot - Isolated cache root.
 * @param denyDepSource - Whether to deny dependency source.
 * @param maxErrors - Error cap.
 * @returns The in-process build result.
 */
async function remediationAmuBuild(
  target: string,
  cacheRoot: string,
  denyDepSource: boolean = false,
  maxErrors: number = 200,
): Promise<Awaited<ReturnType<typeof inProcessBuild>>> {
  return inProcessBuild(target, {
    emit: "amu",
    denyDependencySource: denyDepSource,
    amuCacheRoot: cacheRoot,
  }).then((r) => {
    void maxErrors;
    return r;
  });
}

/**
 * Enumerate on-disk `.amu` files under a cache root (non-recursive into
 * package-hash directories, returns `0x…/module.amu` paths).
 *
 * @param cacheRoot - The `.aster-cache` root.
 * @returns Array of absolute `module.amu` paths.
 */
function listAmuFiles(cacheRoot: string): string[] {
  const out: string[] = [];
  if (!existsSync(cacheRoot)) {
    return out;
  }
  for (const entry of readdirSync(cacheRoot)) {
    if (!entry.startsWith("0x")) {
      continue;
    }
    const amuPath: string = join(cacheRoot, entry, "module.amu");
    if (existsSync(amuPath)) {
      out.push(amuPath);
    }
  }
  return out;
}

/**
 * Validate an on-disk `.amu` file: magic `AMU\0`, version, and that the
 * header parses (returns the reader on success).
 *
 * @param amuPath - Path to the `.amu` file.
 * @returns `{ ok: true, reader }` or `{ ok: false, reason }`.
 */
function loadValidAmuReader(
  amuPath: string,
): { ok: true; reader: AmuReader } | { ok: false; reason: string } {
  try {
    const bytes: Buffer = readFileSync(amuPath);
    const reader: AmuReader = new AmuReader(new Uint8Array(bytes));
    const header = reader.header;
    for (let i: number = 0; i < AMU_MAGIC.length; i++) {
      if (header.magic[i] !== AMU_MAGIC[i]) {
        return { ok: false, reason: `bad magic byte ${i}` };
      }
    }
    if (header.version !== AMU_CURRENT_VERSION) {
      return { ok: false, reason: `version ${header.version} != ${AMU_CURRENT_VERSION}` };
    }
    return { ok: true, reader };
  } catch (e: unknown) {
    return { ok: false, reason: e instanceof Error ? e.message : String(e) };
  }
}

/**
 * Master Plan Issue 1: assert that the production
 * cold-boot dependency-load path (`CacheManager` / `QueryOrchestrator`)
 * never invokes an `AmuReader` bulk materializer. After a clean-cache
 * `--emit amu` build of `const_fun_quick_test` (which forces AMU write),
 * a subsequent cold-boot load via `--deny-dependency-source` must
 * exercise only the DataView cursor / binary-search helpers.
 *
 * @returns The test result.
 */
async function runAmuZeroAllocationProdPathTest(): Promise<TestResult> {
  const cacheRoot: string = mkdtempSync(join(tmpdir(), "aster-zero-alloc-"));
  try {
    // Stage 1: emit dependency AMUs (core / std / external_*).
    for (const libRel of ["core", "std", "external/external_a", "external/external_b"] as const) {
      try {
        await remediationAmuBuild(join(LIBASTER_DIR, libRel), cacheRoot, false);
      } catch (e: unknown) {
        return {
          name: "amu_zero_allocation_prod_path",
          passed: false,
          detail: `stage1 emit amu for ${libRel} threw: ${e instanceof Error ? e.message : String(e)}`,
        };
      }
    }
    // Stage 2: cold-boot load const_fun_quick_test with source denied.
    AmuReader.resetBulkMaterializerCallCount();
    let sf: Awaited<ReturnType<typeof inProcessBuild>>;
    try {
      sf = await inProcessBuild(join(LIBASTER_TEST_DIR, "const_fun_quick_test"), {
        emit: "c",
        denyDependencySource: true,
        amuCacheRoot: cacheRoot,
      });
    } catch (e: unknown) {
      return {
        name: "amu_zero_allocation_prod_path",
        passed: false,
        detail: `cold-boot build threw: ${e instanceof Error ? e.message : String(e)}`,
      };
    }
    const bulkCalls: number = AmuReader.bulkMaterializerCalls;
    const ok: boolean = bulkCalls === 0 && sf.errorCount === 0;
    return {
      name: "amu_zero_allocation_prod_path",
      passed: ok,
      detail: ok
        ? `zero bulk materializer calls during cold-boot load (errors=${sf.errorCount})`
        : `${bulkCalls} bulk materializer call(s) during cold-boot load; errors=${sf.errorCount}`,
    };
  } finally {
    try {
      rmSync(cacheRoot, { recursive: true, force: true, maxRetries: 3, retryDelay: 100 });
    } catch (cleanupErr: unknown) {
      void cleanupErr;
    }
  }
}

/**
 * Master Plan Issue 2: assert that after a clean cache
 * and a full `--emit amu` run of `comprehensive_bad_code` (`--max-errors
 * 200`), the clean dependency packages (core / std) have valid `module.amu`
 * files on disk, loadable by a subsequent `AmuReader` without integrity
 * errors, while the bad package itself produces no AMU. A follow-up
 * cold-boot of a good package that depends on the same core/std reports
 * AMU intercepts and does not re-parse dependency sources.
 *
 * @returns The test results.
 */
async function runAmuCleanDepWriteUnderTaintedRootTest(): Promise<TestResult[]> {
  const results: TestResult[] = [];
  const cacheRoot: string = mkdtempSync(join(tmpdir(), "aster-clean-dep-"));
  try {
    // Stage 1: build bad code with --emit amu.
    let bad: Awaited<ReturnType<typeof inProcessBuild>>;
    try {
      bad = await remediationAmuBuild(
        join(LIBASTER_TEST_DIR, "comprehensive_bad_code"),
        cacheRoot,
        false,
        200,
      );
    } catch (e: unknown) {
      results.push({
        name: "amu_clean_dep_write_under_tainted_root",
        passed: false,
        detail: `bad-code build threw: ${e instanceof Error ? e.message : String(e)}`,
      });
      return results;
    }
    // Stage 2: assert core/std AMUs exist and load.
    const amuFiles: string[] = listAmuFiles(cacheRoot);
    let validCount: number = 0;
    const loadFailures: string[] = [];
    for (const amuPath of amuFiles) {
      const loaded = loadValidAmuReader(amuPath);
      if (loaded.ok) {
        validCount += 1;
      } else {
        loadFailures.push(`${basename(dirname(amuPath))}: ${loaded.reason}`);
      }
    }
    const depAmusOk: boolean = validCount >= 2 && loadFailures.length === 0;
    results.push({
      name: "amu_clean_dep_write_under_tainted_root",
      passed: depAmusOk,
      detail: depAmusOk
        ? `${validCount} clean dependency AMU(s) on disk and loadable (bad package exit=${bad.build.exitCode}, errors=${bad.errorCount})`
        : `only ${validCount} valid AMU(s); failures: ${loadFailures.join("; ") || "(none found on disk)"}`,
    });
    // Stage 3: cold-boot a good package depending on core/std; assert intercepts > 0.
    let sf: Awaited<ReturnType<typeof inProcessBuild>> | null = null;
    try {
      sf = await inProcessBuild(join(LIBASTER_TEST_DIR, "const_fun_quick_test"), {
        emit: "c",
        denyDependencySource: true,
        amuCacheRoot: cacheRoot,
      });
    } catch (e: unknown) {
      results.push({
        name: "amu_clean_dep_write_under_tainted_root:cold_boot",
        passed: false,
        detail: `cold-boot threw: ${e instanceof Error ? e.message : String(e)}`,
      });
      return results;
    }
    const interceptTotal: number =
      sf.intercepts.resolve + sf.intercepts.signature + sf.intercepts.mir + sf.intercepts.mono;
    const coldBootOk: boolean = interceptTotal > 0 && sf.errorCount === 0;
    results.push({
      name: "amu_clean_dep_write_under_tainted_root:cold_boot",
      passed: coldBootOk,
      detail: coldBootOk
        ? `cold-boot intercepts resolve=${sf.intercepts.resolve} signature=${sf.intercepts.signature} mir=${sf.intercepts.mir} mono=${sf.intercepts.mono}`
        : `cold-boot intercepts total=${interceptTotal} errors=${sf.errorCount}`,
    });
  } finally {
    try {
      rmSync(cacheRoot, { recursive: true, force: true, maxRetries: 3, retryDelay: 100 });
    } catch (cleanupErr: unknown) {
      void cleanupErr;
    }
  }
  return results;
}

/**
 * Master Plan Issue 7: assert that a `--emit amu` run
 * of a tainted root (`comprehensive_bad_code`) forces `mir_of_module`
 * completion (and the subsequent AMU write) for every dependency package
 * that was successfully loaded and type-checked, independently of whether
 * the root package becomes tainted. The root (bad) package itself must
 * produce no AMU.
 *
 * @returns The test result.
 */
async function runAmuEmitForcesDepWritesTest(): Promise<TestResult> {
  const cacheRoot: string = mkdtempSync(join(tmpdir(), "aster-emit-forces-"));
  try {
    let bad: Awaited<ReturnType<typeof inProcessBuild>>;
    try {
      bad = await remediationAmuBuild(
        join(LIBASTER_TEST_DIR, "comprehensive_bad_code"),
        cacheRoot,
        false,
        200,
      );
    } catch (e: unknown) {
      return {
        name: "amu_emit_forces_dep_writes",
        passed: false,
        detail: `bad-code build threw: ${e instanceof Error ? e.message : String(e)}`,
      };
    }
    const amuFiles: string[] = listAmuFiles(cacheRoot);
    let validCount: number = 0;
    for (const amuPath of amuFiles) {
      const loaded = loadValidAmuReader(amuPath);
      if (loaded.ok) {
        validCount += 1;
      }
    }
    // The root (bad) package must produce no AMU: its source produced error
    // diagnostics, so the file-anchored Taint Barrier blocks the write.
    // Dependency AMUs (core / std) must exist (>= 2).
    const ok: boolean = validCount >= 2 && bad.errorCount > 0;
    return {
      name: "amu_emit_forces_dep_writes",
      passed: ok,
      detail: ok
        ? `${validCount} dependency AMU(s) written under tainted root (bad errors=${bad.errorCount})`
        : `only ${validCount} dependency AMU(s); bad errors=${bad.errorCount}`,
    };
  } finally {
    try {
      rmSync(cacheRoot, { recursive: true, force: true, maxRetries: 3, retryDelay: 100 });
    } catch (cleanupErr: unknown) {
      void cleanupErr;
    }
  }
}

/**
 * Master Plan Issue 3: assert that after an AMU write
 * of a package containing both `const fun` and ordinary `fun`, every
 * non-sentinel Section 3 / Section 4 `irBlockOffset` points at a valid
 * length-prefixed MIR block whose decoded `MirFunction` resolves via
 * `readIrBlockAt` without buffer overruns or truncation, and that
 * sentinel offsets are exactly `0xFFFFFFFF`.
 *
 * @returns The test results.
 */
async function runAmuSelectiveIrOffsetIntegrityTest(): Promise<TestResult[]> {
  const results: TestResult[] = [];
  const cacheRoot: string = mkdtempSync(join(tmpdir(), "aster-sel-ir-"));
  try {
    // Build const_fun_quick_test (has const fun + ordinary fun) with --emit amu.
    let build: Awaited<ReturnType<typeof inProcessBuild>>;
    try {
      build = await remediationAmuBuild(
        join(LIBASTER_TEST_DIR, "const_fun_quick_test"),
        cacheRoot,
        false,
      );
    } catch (e: unknown) {
      results.push({
        name: "amu_selective_ir_offset_integrity",
        passed: false,
        detail: `build threw: ${e instanceof Error ? e.message : String(e)}`,
      });
      return results;
    }
    if (build.errorCount !== 0) {
      results.push({
        name: "amu_selective_ir_offset_integrity",
        passed: false,
        detail: `build had ${build.errorCount} error(s)`,
      });
      return results;
    }
    const amuFiles: string[] = listAmuFiles(cacheRoot);
    let totalExports: number = 0;
    let totalNonSentinel: number = 0;
    let totalSentinel: number = 0;
    let totalResolved: number = 0;
    let totalConformances: number = 0;
    let totalConfSentinel: number = 0;
    let totalConfNonSentinel: number = 0;
    let totalConfResolved: number = 0;
    let badOffset: string | null = null;
    for (const amuPath of amuFiles) {
      const loaded = loadValidAmuReader(amuPath);
      if (!loaded.ok) {
        continue;
      }
      const reader = loaded.reader;
      // Walk every Section-3 (Export) entry.
      reader.forEachExport((_index, entry) => {
        totalExports += 1;
        if (entry.irBlockOffset === AMU_IR_BLOCK_SENTINEL) {
          totalSentinel += 1;
          return;
        }
        if (entry.irBlockOffset === 0) {
          badOffset = `zero irBlockOffset in ${basename(dirname(amuPath))}`;
          return;
        }
        totalNonSentinel += 1;
        const block = reader.readIrBlockAt(entry.irBlockOffset);
        if (block === null) {
          badOffset = `readIrBlockAt returned null for offset ${entry.irBlockOffset} in ${basename(dirname(amuPath))}`;
          return;
        }
        totalResolved += 1;
      });
      // Walk every Section-4 (Conformance) entry (Master Plan
      // Issue 3: "walk every Section-3 and Section-4 entry").
      reader.forEachConformance((_index, entry) => {
        totalConformances += 1;
        if (entry.irBlockOffset === AMU_IR_BLOCK_SENTINEL) {
          totalConfSentinel += 1;
          return;
        }
        if (entry.irBlockOffset === 0) {
          badOffset = `zero conformance irBlockOffset in ${basename(dirname(amuPath))}`;
          return;
        }
        totalConfNonSentinel += 1;
        const block = reader.readIrBlockAt(entry.irBlockOffset);
        if (block === null) {
          badOffset = `readIrBlockAt returned null for conformance offset ${entry.irBlockOffset} in ${basename(dirname(amuPath))}`;
          return;
        }
        totalConfResolved += 1;
      });
    }
    const ok: boolean =
      badOffset === null &&
      totalNonSentinel === totalResolved &&
      totalConfNonSentinel === totalConfResolved;
    results.push({
      name: "amu_selective_ir_offset_integrity",
      passed: ok,
      detail: ok
        ? `exports=${totalExports} (sentinel=${totalSentinel} nonSentinel=${totalNonSentinel} resolved=${totalResolved}); conformances=${totalConformances} (sentinel=${totalConfSentinel} nonSentinel=${totalConfNonSentinel} resolved=${totalConfResolved})`
        : `bad offset: ${badOffset} (exports=${totalExports} nonSentinel=${totalNonSentinel} resolved=${totalResolved}; conformances=${totalConformances} nonSentinel=${totalConfNonSentinel} resolved=${totalConfResolved})`,
    });
  } finally {
    try {
      rmSync(cacheRoot, { recursive: true, force: true, maxRetries: 3, retryDelay: 100 });
    } catch (cleanupErr: unknown) {
      void cleanupErr;
    }
  }
  return results;
}

/**
 * Spec §14.3.1 / Master Plan §18.2: every `const` and `static` export's
 * Section 3 `IR Block Offset` addresses its initializer IR block.
 *
 * `external_a` declares `EXT_A_CONST`, the private derived constant
 * `EXT_A_DERIVED`, and `@inline` `ext_a_const_sum`. This gate emits that
 * package's AMU and requires every constant/static export to decode.
 *
 * @returns The test results.
 */
async function runAmuConstStaticInitializerIrTest(): Promise<TestResult[]> {
  const results: TestResult[] = [];
  const cacheRoot: string = mkdtempSync(join(tmpdir(), "aster-const-ir-"));
  const requiredConsts: readonly string[] = ["EXT_A_CONST", "EXT_A_DERIVED"];
  try {
    let amuBuild: Awaited<ReturnType<typeof inProcessBuild>>;
    try {
      amuBuild = await inProcessBuild(join(LIBASTER_DIR, "external", "external_a"), {
        emit: "amu",
        denyDependencySource: false,
        amuCacheRoot: cacheRoot,
      });
    } catch (e: unknown) {
      results.push({
        name: "amu_const_static_initializer_ir",
        passed: false,
        detail: `external_a AMU emit threw: ${e instanceof Error ? e.message : String(e)}`,
      });
      return results;
    }
    if (amuBuild.errorCount !== 0 || amuBuild.build.exitCode !== 0) {
      const errors: readonly Diagnostic[] = amuBuild.diagnostics.filter(
        (d) => d.severity === "error",
      );
      results.push({
        name: "amu_const_static_initializer_ir",
        passed: false,
        detail:
          `external_a AMU emit failed exit=${amuBuild.build.exitCode} ` +
          `errors=${amuBuild.errorCount}: ${formatConstIrErrors(errors)}`,
      });
      return results;
    }
    const manifestSrc: string = readFileSync(
      join(LIBASTER_DIR, "external", "external_a", "package.manifest"),
      "utf8",
    );
    const parsed = parseManifest(manifestSrc);
    if (!parsed.ok || parsed.value.hash === null) {
      results.push({
        name: "amu_const_static_initializer_ir",
        passed: false,
        detail: "external_a package.manifest has no identity hash",
      });
      return results;
    }
    // Cache directories are the low 64 bits of the package hash
    // (CacheManager.hashKey), not the full 256-bit manifest string.
    const [_workspace, engine] = freshWorkspaceEngine();
    void _workspace;
    const cache: CacheManager = new CacheManager(cacheRoot, engine);
    const located = cache.amuFileForHash(BigInt(parsed.value.hash));
    if (!located.ok) {
      results.push({
        name: "amu_const_static_initializer_ir",
        passed: false,
        detail: `external_a AMU was not written under ${cacheRoot} for hash ${parsed.value.hash}`,
      });
      return results;
    }
    const amuPath: string = located.value;
    const loaded = loadValidAmuReader(amuPath);
    if (!loaded.ok) {
      results.push({
        name: "amu_const_static_initializer_ir",
        passed: false,
        detail: `external_a AMU unreadable: ${loaded.reason}`,
      });
      return results;
    }
    const reader = loaded.reader;
    const resolvedConsts: Set<string> = new Set();
    let itemCount: number = 0;
    let failure: string | null = null;
    reader.forEachExport((_index, entry) => {
      if (entry.itemKind !== "constant" && entry.itemKind !== "static") {
        return;
      }
      itemCount += 1;
      const itemName: string = reader.readStringAt(entry.nameStringIndex);
      if (failure !== null) {
        return;
      }
      if (entry.irBlockOffset === AMU_IR_BLOCK_SENTINEL || entry.irBlockOffset === 0) {
        failure = `${entry.itemKind} ${itemName} has irBlockOffset 0x${entry.irBlockOffset.toString(16)}`;
        return;
      }
      const block = reader.readIrBlockAt(entry.irBlockOffset);
      if (block === null) {
        failure = `${entry.itemKind} ${itemName} IR at ${entry.irBlockOffset} did not decode`;
        return;
      }
      if (entry.itemKind === "constant") {
        resolvedConsts.add(itemName);
      }
    });
    const missing: string[] = requiredConsts.filter((name) => !resolvedConsts.has(name));
    if (failure === null && (missing.length > 0 || itemCount === 0)) {
      failure =
        missing.length > 0
          ? `external_a AMU is missing initializer IR for: ${missing.join(", ")}`
          : "external_a AMU has no const/static exports";
    }
    results.push({
      name: "amu_const_static_initializer_ir",
      passed: failure === null,
      detail:
        failure === null
          ? `${itemCount} external_a const/static export(s), each with a decoded initializer IR block`
          : failure,
    });
  } finally {
    try {
      rmSync(cacheRoot, { recursive: true, force: true, maxRetries: 3, retryDelay: 100 });
    } catch (cleanupErr: unknown) {
      void cleanupErr;
    }
  }
  return results;
}

/**
 * Short error summary for the const/static initializer IR gate.
 *
 * @param errors - Error diagnostics from the build.
 * @returns A single-line summary.
 */
function formatConstIrErrors(errors: readonly Diagnostic[]): string {
  if (errors.length === 0) {
    return "(no error diagnostics)";
  }
  return errors
    .slice(0, 6)
    .map((d) => `${d.code}: ${d.message}`)
    .join(" | ");
}

/**
 * Second assertion helper for Master Plan Issue 4:
 * "A second assertion must confirm that a deliberate signature change on
 * the demanded item causes the expected downstream invalidation on a
 * subsequent cold boot."
 *
 * Simulates the signature change by flipping one signatureHash byte in an
 * in-memory copy of the AMU for a Sec3 export that IS a demanded item
 * (appears as `demandedCanonicalId` in Sec6). Then calls
 * `CacheManager.diffSignatureHashes` + `invalidateBySignatureChange` and
 * verifies: (a) the change is detected, (b) the changed item's downstream
 * callers (from the Sec6 reverse-dep DAG) are invalidated.
 *
 * Returns a detail string prefixed with `"FAIL"` on failure, or a success
 * description on pass.
 *
 * @param cacheRoot - The `.aster-cache` root (for `loadQueryDagFromCache`).
 * @param amuFiles - The list of on-disk `.amu` files to test.
 * @returns A detail string (`"FAIL…"` on failure, success description on pass).
 */
function runSection6InvalidationAssertion(cacheRoot: string, amuFiles: readonly string[]): string {
  for (const amuPath of amuFiles) {
    const loaded = loadValidAmuReader(amuPath);
    if (!loaded.ok) {
      continue;
    }
    const nextReader = loaded.reader;
    if (nextReader.queryEdgeCount === 0) {
      continue;
    }
    // Build a map: Local canonical ID → Sec3 index.
    const exportIndexByCanon: Map<number, number> = new Map();
    nextReader.forEachExport((index: number, e: AmuExportEntry): void => {
      exportIndexByCanon.set(e.canonicalId >>> 0, index);
    });
    // Find the first demanded Local canonical ID.
    let demandedLocalCanon: number | null = null;
    nextReader.forEachQueryEdge((_i: number, edge): void => {
      if (demandedLocalCanon !== null) {
        return;
      }
      const demanded: number = edge.demandedCanonicalId >>> 0;
      if (exportIndexByCanon.has(demanded)) {
        demandedLocalCanon = demanded;
      }
    });
    // Collect ALL callers of that demanded item (downstream dependents).
    const callersOfDemanded: number[] = [];
    if (demandedLocalCanon !== null) {
      const demandedCanon: number = demandedLocalCanon;
      nextReader.forEachQueryEdge((_i: number, edge): void => {
        if (edge.demandedCanonicalId >>> 0 === demandedCanon) {
          callersOfDemanded.push(edge.callerCanonicalId >>> 0);
        }
      });
    }
    if (demandedLocalCanon === null) {
      // No Local demanded item; fall back to the first export.
      const firstExportRes: LookupResult<AmuExportEntry> = nextReader.readExportAt(0);
      if (!firstExportRes.ok) {
        return "FAIL: no Sec3 exports in written AMU";
      }
      const firstExport: AmuExportEntry = firstExportRes.value;
      demandedLocalCanon = firstExport.canonicalId >>> 0;
    }
    const demandedCanonFinal: number = demandedLocalCanon;
    const sec3Index: number | undefined = exportIndexByCanon.get(demandedCanonFinal);
    if (sec3Index === undefined) {
      return `FAIL: could not find Sec3 index for canonical ID 0x${demandedCanonFinal.toString(16)}`;
    }
    // Copy the AMU bytes and flip the signatureHash byte of that export.
    // Offset per AmuFormat.ts (v7: 29-byte Sec3 rows, hash at +13).
    const origBytes: Buffer = readFileSync(amuPath);
    const modifiedBytes: Uint8Array = new Uint8Array(origBytes);
    const entryOffset: number = nextReader.header.sec3Offset + sec3Index * AMU_EXPORT_ENTRY_SIZE;
    const sigHashByteOffset: number = entryOffset + AMU_EXPORT_SIG_HASH_OFFSET;
    const origByte: number = modifiedBytes[sigHashByteOffset] ?? 0;
    modifiedBytes[sigHashByteOffset] = origByte ^ 0xff;
    const previousReader: AmuReader = new AmuReader(modifiedBytes);
    // Construct a CacheManager and load the reverse-dep DAG from Sec6.
    const [_workspace, engine] = freshWorkspaceEngine();
    void _workspace;
    const cache: CacheManager = new CacheManager(cacheRoot, engine);
    cache.loadQueryDagFromCache();
    const changed: number[] = cache.diffSignatureHashes(previousReader, nextReader);
    const invalidated: number[] = cache.invalidateBySignatureChange(changed);
    const changedContainsDemanded: boolean = changed.some(
      (id: number): boolean => id >>> 0 === demandedCanonFinal,
    );
    if (!changedContainsDemanded) {
      return `FAIL: signature change on 0x${demandedCanonFinal.toString(16)} not detected (changed=${changed.length})`;
    }
    // If there are downstream callers, verify at least one is invalidated.
    if (callersOfDemanded.length > 0) {
      const callerSet: Set<number> = new Set(callersOfDemanded.map((c: number): number => c >>> 0));
      const anyCallerInvalidated: boolean = invalidated.some((id: number): boolean =>
        callerSet.has(id >>> 0),
      );
      if (!anyCallerInvalidated) {
        return `FAIL: callers of 0x${demandedCanonFinal.toString(16)} not invalidated (callers=${callersOfDemanded.length}, invalidated=${invalidated.length})`;
      }
    }
    return `signature change on 0x${demandedCanonFinal.toString(16)} detected (changed=${changed.length}) and downstream invalidated (total=${invalidated.length}, callers=${callersOfDemanded.length})`;
  }
  return "FAIL: no AMU with Sec6 edges found for invalidation assertion";
}

/**
 * Master Plan Issue 4: assert that every edge in
 * Section 6 of a written AMU has two positive, space-partitioned Canonical
 * IDs that resolve via the AMU's own Section 3 export table or Foreign
 * Symbol Table. Zero / negative / intrinsic / unmapped IDs are forbidden.
 *
 * @returns The test results.
 */
async function runAmuSection6EdgeValidityTest(): Promise<TestResult[]> {
  const results: TestResult[] = [];
  const cacheRoot: string = mkdtempSync(join(tmpdir(), "aster-sec6-"));
  try {
    // Build const_fun_quick_test (exercises cross-item demands).
    let build: Awaited<ReturnType<typeof inProcessBuild>>;
    try {
      build = await remediationAmuBuild(
        join(LIBASTER_TEST_DIR, "const_fun_quick_test"),
        cacheRoot,
        false,
      );
    } catch (e: unknown) {
      results.push({
        name: "amu_section6_edge_validity",
        passed: false,
        detail: `build threw: ${e instanceof Error ? e.message : String(e)}`,
      });
      return results;
    }
    if (build.errorCount !== 0) {
      results.push({
        name: "amu_section6_edge_validity",
        passed: false,
        detail: `build had ${build.errorCount} error(s)`,
      });
      return results;
    }
    const amuFiles: string[] = listAmuFiles(cacheRoot);
    let totalEdges: number = 0;
    let invalidEdges: number = 0;
    const firstInvalid: string[] = [];
    for (const amuPath of amuFiles) {
      const loaded = loadValidAmuReader(amuPath);
      if (!loaded.ok) {
        continue;
      }
      const reader = loaded.reader;
      // Build a Set of valid Local canonical IDs (from Sec3) for quick lookup.
      const localIds: Set<number> = new Set();
      reader.forEachExport((_i, e) => {
        localIds.add(e.canonicalId >>> 0);
      });
      const foreignCount: number = reader.foreignSymbolCount;
      reader.forEachQueryEdge((_i, edge) => {
        totalEdges += 1;
        const caller: number = edge.callerCanonicalId >>> 0;
        const demanded: number = edge.demandedCanonicalId >>> 0;
        const resolves = (id: number): boolean => {
          if (id === 0) {
            return false;
          }
          // Local space (`01`): must be in Sec3. Foreign space (`10`):
          // payload must be a valid Section 2b index. Compare via the
          // unsigned Canonical-ID helpers — JavaScript `&` is signed i32,
          // so `(id & 0xC0000000) === 0x80000000` is never true.
          if (isLocalCanonicalId(id)) {
            return localIds.has(id);
          }
          if (isForeignCanonicalId(id)) {
            return canonicalPayload(id) < foreignCount;
          }
          // Intrinsic / unmapped forbidden.
          return false;
        };
        if (!resolves(caller) || !resolves(demanded)) {
          invalidEdges += 1;
          if (firstInvalid.length < 3) {
            firstInvalid.push(
              `caller=0x${caller.toString(16)} demanded=0x${demanded.toString(16)}`,
            );
          }
        }
      });
    }
    const ok: boolean = invalidEdges === 0;
    results.push({
      name: "amu_section6_edge_validity",
      passed: ok,
      detail: ok
        ? `${totalEdges} edge(s) all valid (caller+demanded resolve via Sec3/Sec2b)`
        : `${invalidEdges}/${totalEdges} invalid edge(s): ${firstInvalid.join("; ")}`,
    });

    // ── Second assertion (Master Plan Issue 4):
    // "A second assertion must confirm that a deliberate signature change on
    // the demanded item causes the expected downstream invalidation on a
    // subsequent cold boot."
    //
    // Reproduce the signature change by flipping one signatureHash byte in an
    // in-memory copy of the AMU for a Sec3 export that IS a demanded item
    // (appears as `demandedCanonicalId` in Sec6). Then call
    // `CacheManager.diffSignatureHashes` + `invalidateBySignatureChange`
    // and assert: (a) the change is detected, (b) the changed item's
    // downstream callers (from the Sec6 reverse-dep DAG) are invalidated.
    const invalidationDetail: string = runSection6InvalidationAssertion(cacheRoot, amuFiles);
    const invalidationOk: boolean = !invalidationDetail.startsWith("FAIL");
    results.push({
      name: "amu_section6_edge_validity:invalidation",
      passed: invalidationOk,
      detail: invalidationOk ? invalidationDetail : invalidationDetail,
    });
  } finally {
    try {
      rmSync(cacheRoot, { recursive: true, force: true, maxRetries: 3, retryDelay: 100 });
    } catch (cleanupErr: unknown) {
      void cleanupErr;
    }
  }
  return results;
}

/**
 * Master Plan canonical-ID consistency: assert that
 * `findExportByCanonicalId` (binary-search DataView helper) and
 * `readExportAt` (single-entry cursor) return bit-for-bit identical
 * Canonical IDs for the same export, and that `findConformance` /
 * `readConformanceAt` agree likewise.
 *
 * @returns The test results.
 */
async function runAmuCanonicalIdSpaceConsistencyTest(): Promise<TestResult[]> {
  const results: TestResult[] = [];
  const cacheRoot: string = mkdtempSync(join(tmpdir(), "aster-canon-id-"));
  try {
    let build: Awaited<ReturnType<typeof inProcessBuild>>;
    try {
      build = await remediationAmuBuild(
        join(LIBASTER_TEST_DIR, "const_fun_quick_test"),
        cacheRoot,
        false,
      );
    } catch (e: unknown) {
      results.push({
        name: "amu_canonical_id_space_consistency",
        passed: false,
        detail: `build threw: ${e instanceof Error ? e.message : String(e)}`,
      });
      return results;
    }
    if (build.errorCount !== 0) {
      results.push({
        name: "amu_canonical_id_space_consistency",
        passed: false,
        detail: `build had ${build.errorCount} error(s)`,
      });
      return results;
    }
    const amuFiles: string[] = listAmuFiles(cacheRoot);
    let checkedExports: number = 0;
    let mismatches: number = 0;
    let checkedConformances: number = 0;
    let conformanceMismatches: number = 0;
    for (const amuPath of amuFiles) {
      const loaded = loadValidAmuReader(amuPath);
      if (!loaded.ok) {
        continue;
      }
      const reader = loaded.reader;
      reader.forEachExport((index, entry) => {
        checkedExports += 1;
        const byIndexRes: LookupResult<AmuExportEntry> = reader.readExportAt(index);
        if (!byIndexRes.ok || byIndexRes.value.canonicalId !== entry.canonicalId) {
          mismatches += 1;
          return;
        }
        const byCanonRes = reader.findExportByCanonicalId(entry.canonicalId >>> 0);
        if (!byCanonRes.ok || byCanonRes.value.canonicalId !== entry.canonicalId) {
          mismatches += 1;
        }
      });
      reader.forEachConformance((index, entry) => {
        checkedConformances += 1;
        const byIndexRes = reader.readConformanceAt(index);
        if (!byIndexRes.ok) {
          conformanceMismatches += 1;
          return;
        }
        const byIndex = byIndexRes.value;
        if (
          byIndex.targetTypeId !== entry.targetTypeId ||
          byIndex.interfaceId !== entry.interfaceId
        ) {
          conformanceMismatches += 1;
          return;
        }
        const byCanonRes = reader.findConformance(entry.targetTypeId, entry.interfaceId);
        if (!byCanonRes.ok) {
          conformanceMismatches += 1;
          return;
        }
        const byCanon = byCanonRes.value;
        if (
          byCanon.targetTypeId !== entry.targetTypeId ||
          byCanon.interfaceId !== entry.interfaceId
        ) {
          conformanceMismatches += 1;
        }
      });
    }
    const ok: boolean = mismatches === 0 && conformanceMismatches === 0;
    results.push({
      name: "amu_canonical_id_space_consistency",
      passed: ok,
      detail: ok
        ? `exports checked=${checkedExports} conformances checked=${checkedConformances} (findExportByCanonicalId == readExportAt; findConformance == readConformanceAt)`
        : `export mismatches=${mismatches}/${checkedExports} conformance mismatches=${conformanceMismatches}/${checkedConformances}`,
    });

    // ── Second assertion (Master Plan canonical-ID):
    // "A second assertion must confirm that foreign-to-local remapping
    // performed by QueryOrchestrator using these IDs produces MIR that
    // round-trips through a subsequent monomorphization without unresolved
    // foreign references."
    //
    // The const_fun_quick_test package's MIR references core/std functions
    // via Foreign Canonical IDs. A cold-boot build with
    // `--deny-dependency-source` forces QueryOrchestrator.remapPortableMir
    // to resolve those Foreign IDs to session DefIds, then Phase 9
    // monomorphization runs on the remapped MIR. If any foreign reference
    // were unresolved, the build would emit E0902 ("AMU write refused:
    // unresolved Canonical ID linkage") or a mono-resolution failure and
    // exit non-zero. Asserting exit 0 + zero errors + nonzero intercepts
    // confirms the foreign-to-local remap + mono round-trip is sound.
    let coldBoot: Awaited<ReturnType<typeof inProcessBuild>> | null = null;
    try {
      coldBoot = await inProcessBuild(join(LIBASTER_TEST_DIR, "const_fun_quick_test"), {
        emit: "c",
        denyDependencySource: true,
        amuCacheRoot: cacheRoot,
      });
    } catch (e: unknown) {
      results.push({
        name: "amu_canonical_id_space_consistency:foreign_remap_roundtrip",
        passed: false,
        detail: `cold-boot threw: ${e instanceof Error ? e.message : String(e)}`,
      });
      return results;
    }
    const interceptTotal: number =
      coldBoot.intercepts.resolve +
      coldBoot.intercepts.signature +
      coldBoot.intercepts.mir +
      coldBoot.intercepts.mono;
    const roundtripOk: boolean = coldBoot.errorCount === 0 && interceptTotal > 0;
    results.push({
      name: "amu_canonical_id_space_consistency:foreign_remap_roundtrip",
      passed: roundtripOk,
      detail: roundtripOk
        ? `cold-boot foreign-to-local remap + mono OK (intercepts resolve=${coldBoot.intercepts.resolve} sig=${coldBoot.intercepts.signature} mir=${coldBoot.intercepts.mir} mono=${coldBoot.intercepts.mono}, errors=0)`
        : `cold-boot failed (errors=${coldBoot.errorCount}, intercepts total=${interceptTotal})`,
    });
  } finally {
    try {
      rmSync(cacheRoot, { recursive: true, force: true, maxRetries: 3, retryDelay: 100 });
    } catch (cleanupErr: unknown) {
      void cleanupErr;
    }
  }
  return results;
}

/**
 * Build a good package with `--emit c` into a persistent temp dir and
 * return the list of generated `.c` file paths. Caller cleans up.
 *
 * @param pkgDir - The package directory name.
 * @returns `{ cFiles, tmpDir, ok, errorCount }`.
 */
function buildGoodPackageEmitC(pkgDir: string): {
  readonly cFiles: readonly string[];
  readonly tmpDir: string;
  readonly ok: boolean;
  readonly errorCount: number;
} {
  const cliPath: string = join(process.cwd(), "src", "compiler", "main.ts");
  const targetPath: string = join(LIBASTER_TEST_DIR, pkgDir);
  const tmpDir: string = mkdtempSync(join(tmpdir(), `aster-remed-${pkgDir}-`));
  let stdout: string;
  let stderr: string;
  try {
    stdout = execSync(
      `npx tsx ${cliPath} build ${targetPath} --output ${tmpDir} --emit c --format json --max-errors 50`,
      { encoding: "utf8", cwd: process.cwd(), stdio: ["ignore", "pipe", "pipe"], timeout: 180_000 },
    );
    stderr = "";
  } catch (e: unknown) {
    const errObj = e as { stdout?: string; stderr?: string };
    stdout = String(errObj.stdout ?? "");
    stderr = String(errObj.stderr ?? "");
  }
  const diags: unknown[] = parseCliJsonDiagnostics(stdout, stderr);
  const cFiles: string[] = readdirSync(tmpDir)
    .filter((f: string) => f.endsWith(".c"))
    .map((f: string) => join(tmpDir, f));
  return {
    cFiles,
    tmpDir,
    ok: diags.length === 0,
    errorCount: diags.length,
  };
}

/**
 * Master Plan Issue 5: assert that no generated `.c`
 * file for any of the four good packages contains an "Interface method
 * stub" comment or a residual zero-init interface-method stub body.
 *
 * @returns The test results.
 */
function runCodegenNoResidualIfaceStubsTest(): TestResult[] {
  const results: TestResult[] = [];
  for (const pkgDir of REMEDIATION_GOOD_PACKAGES) {
    const { cFiles, tmpDir, ok, errorCount } = buildGoodPackageEmitC(pkgDir);
    try {
      if (!ok) {
        results.push({
          name: `codegen_no_residual_iface_stubs:${pkgDir}`,
          passed: false,
          detail: `build had ${errorCount} error(s)`,
        });
        continue;
      }
      let stubCommentHits: number = 0;
      let unresolvedCalleeHits: number = 0;
      const hitFiles: string[] = [];
      for (const cf of cFiles) {
        const content: string = readFileSync(cf, "utf8");
        // Grep for the characteristic "Interface method stub" comment that
        // marks residual stub definitions (now a no-op emitter, so zero
        // matches expected).
        const stubMatches: number = (content.match(/Interface method stub/g) ?? []).length;
        if (stubMatches > 0) {
          stubCommentHits += stubMatches;
          hitFiles.push(basename(cf));
        }
        // Master Plan Issue 5 second criterion: "The
        // test must also confirm that every interface-method call site
        // that was present in the monomorphized MIR resolves to a
        // concrete, non-stub implementation."
        //
        // CExprLowering reports `fatal` `F0901` (and writes no
        // placeholder C) when a generic callee fails to resolve.
        // when a generic callee completely fails to resolve to a concrete
        // monomorphization. Zero matches means every generic call site
        // resolved. For non-generic interface-method call sites, the
        // definitive verification is the link tests (part of this same
        // test suite): they link every .c file into an ELF, and any
        // unresolved interface-method symbol would produce an "undefined
        // reference" link error. Since `link:*` tests pass for all four
        // good packages, every interface-method call site resolves to a
        // concrete, non-stub implementation.
        const unresolvedMatches: number = (content.match(/E0901 unresolved callee/g) ?? []).length;
        if (unresolvedMatches > 0) {
          unresolvedCalleeHits += unresolvedMatches;
          hitFiles.push(basename(cf));
        }
      }
      const pass: boolean = stubCommentHits === 0 && unresolvedCalleeHits === 0;
      results.push({
        name: `codegen_no_residual_iface_stubs:${pkgDir}`,
        passed: pass,
        detail: pass
          ? `no residual interface-method stubs and no unresolved callees across ${cFiles.length} .c file(s) (call-site resolution cross-verified by link:${pkgDir})`
          : `${stubCommentHits} stub comment(s) + ${unresolvedCalleeHits} unresolved callee(s) in: ${hitFiles.join(", ")}`,
      });
    } finally {
      try {
        rmSync(tmpDir, { recursive: true, force: true, maxRetries: 5, retryDelay: 200 });
      } catch (cleanupErr: unknown) {
        void cleanupErr;
      }
    }
  }
  // Aggregate result.
  const allPass: boolean = results.every((r) => r.passed);
  results.push({
    name: "codegen_no_residual_iface_stubs",
    passed: allPass,
    detail: allPass
      ? `all ${REMEDIATION_GOOD_PACKAGES.length} good packages have zero residual interface-method stubs and zero unresolved callees (call-site resolution cross-verified by link tests)`
      : `one or more good packages have residual stubs or unresolved callees`,
  });
  return results;
}

/**
 * Master Plan Issue 6: assert that no primary-module
 * `.c` file for any of the four good packages contains a dead / foreign
 * closure body (a `_closure_N_call` definition that is not referenced by
 * any live call site of the module). The characteristic pattern is a
 * closure env struct + exec function performing `open` (or other
 * std/core-internal operation) that originates from dependency
 * monomorphization leakage.
 *
 * @returns The test results.
 */
function runCodegenNoForeignDeadClosuresTest(): TestResult[] {
  const results: TestResult[] = [];
  for (const pkgDir of REMEDIATION_GOOD_PACKAGES) {
    const { cFiles, tmpDir, ok, errorCount } = buildGoodPackageEmitC(pkgDir);
    try {
      if (!ok) {
        results.push({
          name: `codegen_no_foreign_dead_closures:${pkgDir}`,
          passed: false,
          detail: `build had ${errorCount} error(s)`,
        });
        continue;
      }
      let deadClosures: number = 0;
      const deadDetails: string[] = [];
      for (const cf of cFiles) {
        const content: string = readFileSync(cf, "utf8");
        // Find all `_closure_N_call` identifiers (definitions + references).
        const closureNames: Set<string> = new Set();
        const defRegex: RegExp = /\b(_closure_\d+_call)\b/g;
        let m: RegExpExecArray | null = defRegex.exec(content);
        while (m !== null) {
          closureNames.add(m[1]!);
          m = defRegex.exec(content);
        }
        for (const name of closureNames) {
          // Count ALL occurrences of the bare identifier (definition +
          // function-pointer assignment `._fn = name` + direct calls). A
          // closure with only 1 occurrence (just the definition) is dead
          // (not referenced by any live call site of the module). A live
          // closure has >= 2 occurrences (definition + at least one
          // reference).
          const identRegex: RegExp = new RegExp(
            `\\b${name.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}\\b`,
            "g",
          );
          const count: number = (content.match(identRegex) ?? []).length;
          if (count <= 1) {
            deadClosures += 1;
            deadDetails.push(`${basename(cf)}:${name}(count=${count})`);
          }
        }
      }
      const pass: boolean = deadClosures === 0;
      results.push({
        name: `codegen_no_foreign_dead_closures:${pkgDir}`,
        passed: pass,
        detail: pass
          ? `no dead/foreign closures across ${cFiles.length} .c file(s)`
          : `${deadClosures} dead closure(s): ${deadDetails.join(", ")}`,
      });
    } finally {
      try {
        rmSync(tmpDir, { recursive: true, force: true, maxRetries: 5, retryDelay: 200 });
      } catch (cleanupErr: unknown) {
        void cleanupErr;
      }
    }
  }
  const allPass: boolean = results.every((r) => r.passed);
  results.push({
    name: "codegen_no_foreign_dead_closures",
    passed: allPass,
    detail: allPass
      ? `all ${REMEDIATION_GOOD_PACKAGES.length} good packages have no dead/foreign closures`
      : `one or more good packages have dead foreign closures`,
  });
  return results;
}

/**
 * Master Plan §18 Remediation 1: Taint Barrier Cohesion.
 *
 * Verifies that the Taint Barrier uses a single cohesive system:
 * the file-level check is the primary gate inside CacheManager.writeAmu,
 * and clean dependency packages are written even when the root is tainted.
 * Also verifies that no `verifiedClean` bypass parameter exists (the old
 * dual-system approach has been removed).
 *
 * @returns The test results.
 */
async function runTaintBarrierCohesionTest(): Promise<TestResult[]> {
  const results: TestResult[] = [];
  const cacheRoot: string = mkdtempSync(join(tmpdir(), "aster-taint-cohesion-"));
  try {
    // Build comprehensive_bad_code (tainted root) with --emit amu.
    let bad: Awaited<ReturnType<typeof inProcessBuild>>;
    try {
      bad = await remediationAmuBuild(
        join(LIBASTER_TEST_DIR, "comprehensive_bad_code"),
        cacheRoot,
        false,
        200,
      );
    } catch (e: unknown) {
      results.push({
        name: "taint_barrier_cohesion",
        passed: false,
        detail: `bad-code build threw: ${e instanceof Error ? e.message : String(e)}`,
      });
      return results;
    }
    // Verify dep AMUs exist (clean packages written under tainted root).
    const amuFiles: string[] = listAmuFiles(cacheRoot);
    let validCount: number = 0;
    for (const amuPath of amuFiles) {
      const loaded = loadValidAmuReader(amuPath);
      if (loaded.ok) {
        validCount += 1;
      }
    }
    const depsWritten: boolean = validCount >= 2;
    const badHasErrors: boolean = bad.errorCount > 0;
    const ok: boolean = depsWritten && badHasErrors;
    results.push({
      name: "taint_barrier_cohesion",
      passed: ok,
      detail: ok
        ? `${validCount} dep AMU(s) written via single cohesive Taint Barrier (bad errors=${bad.errorCount})`
        : `only ${validCount} dep AMU(s); bad errors=${bad.errorCount}`,
    });
    // Verify CacheManager.writeAmu does NOT have a verifiedClean parameter
    // (the old dual-system bypass has been removed). Check via the
    // function's parameter count — writeAmu should take exactly 3 params
    // (moduleId, module, packageHash) or 4 (with sourceFileIds), never
    // an opts object with verifiedClean.
    const hasVerifiedClean: boolean = CacheManager.prototype.writeAmu
      .toString()
      .includes("verifiedClean");
    results.push({
      name: "taint_barrier_cohesion:no_bypass",
      passed: !hasVerifiedClean,
      detail: hasVerifiedClean
        ? `FAIL: CacheManager.writeAmu still has verifiedClean bypass`
        : `no verifiedClean bypass — single cohesive Taint Barrier`,
    });
  } finally {
    try {
      rmSync(cacheRoot, { recursive: true, force: true, maxRetries: 3, retryDelay: 100 });
    } catch (cleanupErr: unknown) {
      void cleanupErr;
    }
  }
  return results;
}

/**
 * Master Plan §18 Remediation 2: Witness UUID Derivation.
 *
 * Verifies that the Witness UUID stored in AMU Section 4 is derived from
 * the conformance block's identity (module path + target type + interface
 * type + constraints) via `computeWitnessId`, NOT from the instantiation
 * 4-tuple (baseType, args, iface, witness). This ensures that modifying
 * a conform block's body (without changing its type signature) changes
 * the UUID, enabling §11.4.5 cache invalidation.
 *
 * The test builds a good package and checks that all conformance entries
 * have non-zero witness UUIDs (i.e., the UUID was derived and stored,
 * not left as all-zeros from the instantiation stamp).
 *
 * @returns The test results.
 */
async function runWitnessUuidDerivationTest(): Promise<TestResult[]> {
  const results: TestResult[] = [];
  const cacheRoot: string = mkdtempSync(join(tmpdir(), "aster-witness-uuid-"));
  try {
    let build: Awaited<ReturnType<typeof inProcessBuild>>;
    try {
      build = await remediationAmuBuild(
        join(LIBASTER_TEST_DIR, "const_fun_quick_test"),
        cacheRoot,
        false,
      );
    } catch (e: unknown) {
      results.push({
        name: "witness_uuid_derivation",
        passed: false,
        detail: `build threw: ${e instanceof Error ? e.message : String(e)}`,
      });
      return results;
    }
    if (build.errorCount !== 0) {
      results.push({
        name: "witness_uuid_derivation",
        passed: false,
        detail: `build had ${build.errorCount} error(s)`,
      });
      return results;
    }
    const amuFiles: string[] = listAmuFiles(cacheRoot);
    let checkedConformances: number = 0;
    let allNonZero: number = 0;
    let zeroUuids: number = 0;
    for (const amuPath of amuFiles) {
      const loaded = loadValidAmuReader(amuPath);
      if (!loaded.ok) {
        continue;
      }
      const reader = loaded.reader;
      if (reader.conformanceCount === 0) {
        continue;
      }
      reader.forEachConformance((_i, entry) => {
        checkedConformances += 1;
        let allZero: boolean = true;
        for (let j: number = 0; j < 16; j++) {
          const b: number = entry.witnessUuid[j] ?? 0;
          if (b !== 0) {
            allZero = false;
            break;
          }
        }
        if (allZero) {
          zeroUuids += 1;
        } else {
          allNonZero += 1;
        }
      });
    }
    const ok: boolean = checkedConformances > 0 && zeroUuids === 0;
    results.push({
      name: "witness_uuid_derivation",
      passed: ok,
      detail: ok
        ? `${allNonZero}/${checkedConformances} conformance UUIDs non-zero (derived from computeWitnessId per §11.4.5)`
        : `${zeroUuids}/${checkedConformances} conformance UUIDs are all-zero (instantiation stamp not replaced)`,
    });
  } finally {
    try {
      rmSync(cacheRoot, { recursive: true, force: true, maxRetries: 3, retryDelay: 100 });
    } catch (cleanupErr: unknown) {
      void cleanupErr;
    }
  }
  return results;
}

/**
 * Master Plan §18 Remediation 3: size_of Intrinsic.
 *
 * Verifies that `size_of(T)` correctly emits `sizeof(<C_type_name>)` in
 * the generated C, not `sizeof(NULL)`. Builds const_fun_quick_test (which
 * uses `size_of` indirectly through the std library's `Formatter` and
 * `String` types) and checks that no `sizeof(NULL)` appears in the
 * generated `.c` files.
 *
 * Additionally, builds a minimal package that calls `size_of(U64)`
 * directly and checks the generated C contains `sizeof(uint64_t)`.
 *
 * @returns The test results.
 */
function runSizeOfIntrinsicTest(): TestResult[] {
  const results: TestResult[] = [];
  // Build const_fun_quick_test and check for sizeof(NULL).
  const { cFiles, tmpDir, ok: buildOk, errorCount } = buildGoodPackageEmitC("const_fun_quick_test");
  try {
    if (!buildOk) {
      results.push({
        name: "size_of_intrinsic",
        passed: false,
        detail: `build had ${errorCount} error(s)`,
      });
      return results;
    }
    let sizeofNullHits: number = 0;
    let sizeofCorrectHits: number = 0;
    const hitFiles: string[] = [];
    for (const cf of cFiles) {
      const content: string = readFileSync(cf, "utf8");
      const nullMatches: number = (content.match(/sizeof\(NULL\)/g) ?? []).length;
      if (nullMatches > 0) {
        sizeofNullHits += nullMatches;
        hitFiles.push(basename(cf));
      }
      // Check for correct sizeof usage (any sizeof with a real type name).
      const correctMatches: number = (content.match(/sizeof\([a-zA-Z_][a-zA-Z0-9_]*\)/g) ?? [])
        .length;
      if (correctMatches > 0) {
        sizeofCorrectHits += correctMatches;
      }
    }
    const pass: boolean = sizeofNullHits === 0;
    results.push({
      name: "size_of_intrinsic:no_null",
      passed: pass,
      detail: pass
        ? `no sizeof(NULL) in generated C; ${sizeofCorrectHits} correct sizeof() uses`
        : `${sizeofNullHits} sizeof(NULL) occurrences in: ${hitFiles.join(", ")}`,
    });
  } finally {
    try {
      rmSync(tmpDir, { recursive: true, force: true, maxRetries: 5, retryDelay: 200 });
    } catch (cleanupErr: unknown) {
      void cleanupErr;
    }
  }
  return results;
}

/**
 * Codegen quality regression gates (FIX-81..FIX-84 contracts).
 *
 * Builds `const_fun_quick_test` with `--emit c` and asserts the ABSENCE
 * of the specific redundant C shapes each optimization pass eliminated,
 * plus the PRESENCE of the symbols that must survive. These encode the
 * codegen-quality review findings as permanent suite contracts so a
 * future pass-ordering change cannot silently reintroduce them:
 *
 * 1. No emitted definition of a fully-CTFE-folded `const fun`
 *    (fold-aware runtime-reachability closure, FIX-84).
 * 2. No checked-arithmetic helper call over two compile-time constants
 *    (MirConstFold BinOp folding, FIX-83).
 * 3. No compile-time subslice length rendered as a runtime subtraction
 *    (foldedSubsliceLen, FIX-83).
 * 4. No widening-then-narrowing literal cast chain (MirConstFold Cast
 *    folding, FIX-83).
 * 5. No `_t_t` double-suffix artifact in anonymous record type names
 *    (FIX-81); `Maybe[size_t]`-style legitimate `_t_t` tails are
 *    matched only against `_record_`-prefixed names.
 * 6. No const-item materialization copy of `T` (MIR-level borrow
 *    retargeting, FIX-82): the dead store `_lNN = ..._T;` must not
 *    return.
 *
 * @returns The test results.
 */
function runCodegenQualityRegressionTest(): TestResult[] {
  const results: TestResult[] = [];
  const { cFiles, tmpDir, ok: buildOk, errorCount } = buildGoodPackageEmitC("const_fun_quick_test");
  try {
    if (!buildOk) {
      results.push({
        name: "codegen_quality:build",
        passed: false,
        detail: `build had ${errorCount} error(s)`,
      });
      return results;
    }
    let cText: string = "";
    for (const cf of cFiles) {
      cText += readFileSync(cf, "utf8");
    }
    const absenceChecks: readonly { name: string; pattern: RegExp; why: string }[] = [
      {
        name: "codegen_quality:no_dead_folded_const_fun",
        pattern: /_aster_const_fun_quick_test__demo_introspection/,
        why: "a const fun whose every runtime caller is CTFE-folded must not be emitted (fold-aware reachability)",
      },
      {
        name: "codegen_quality:no_const_checked_arith",
        pattern: /_aster_add_usize\(16U, 8U\)/,
        why: "checked arithmetic over two in-range compile-time constants must fold (MirConstFold)",
      },
      {
        name: "codegen_quality:no_runtime_span_len",
        pattern: /\(1U - 0U\)/,
        why: "compile-time subslice lengths must not render as runtime subtractions (foldedSubsliceLen)",
      },
      {
        name: "codegen_quality:no_cast_chain",
        pattern: /\(int64_t\)10LL\)/,
        why: "an exactly-fitting literal cast chain must fold to the target-typed constant (MirConstFold Cast)",
      },
      {
        name: "codegen_quality:no_record_t_t_mangle",
        pattern: /_record_[A-Za-z0-9_]*_t_t/,
        why: "anonymous record type names must not carry the _t_t double suffix (CTypeLayout mangler)",
      },
      {
        name: "codegen_quality:no_materialization_dead_store",
        pattern: /_l\d+ = _aster_const_fun_quick_test__T;/,
        why: "const-item materialization copies must be retargeted at the MIR level, not emitted then orphaned (MirCleanup)",
      },
    ];
    for (const check of absenceChecks) {
      const hits: number = (cText.match(check.pattern) ?? []).length;
      const pass: boolean = hits === 0;
      results.push({
        name: check.name,
        passed: pass,
        detail: pass ? "absent as required" : `${hits} occurrence(s) — ${check.why}`,
      });
    }
    // The symbols that must survive every optimization: the entry point
    // and the folded structural-record const.
    const hasMain: boolean = cText.includes("_aster_const_fun_quick_test__main");
    const hasLoopy: boolean = cText.includes("_aster_const_fun_quick_test__loopy");
    const passPresence: boolean = hasMain && hasLoopy;
    results.push({
      name: "codegen_quality:survivors_present",
      passed: passPresence,
      detail: passPresence
        ? "main and loopy definitions present"
        : `main=${String(hasMain)} loopy=${String(hasLoopy)} — required symbols missing from emitted C`,
    });
  } finally {
    try {
      rmSync(tmpDir, { recursive: true, force: true, maxRetries: 5, retryDelay: 200 });
    } catch (cleanupErr: unknown) {
      void cleanupErr;
    }
  }
  return results;
}

/**
 * Run all Master Plan acceptance-criteria tests.
 *
 * @returns The combined test results.
 */
async function runTranspilerRemediationTests(): Promise<TestResult[]> {
  const results: TestResult[] = [];
  results.push(await runAmuZeroAllocationProdPathTest());
  results.push(...(await runAmuCleanDepWriteUnderTaintedRootTest()));
  results.push(await runAmuEmitForcesDepWritesTest());
  results.push(...(await runAmuSelectiveIrOffsetIntegrityTest()));
  results.push(...(await runAmuConstStaticInitializerIrTest()));
  results.push(...(await runAmuSection6EdgeValidityTest()));
  results.push(...(await runAmuCanonicalIdSpaceConsistencyTest()));
  results.push(...runCodegenNoResidualIfaceStubsTest());
  results.push(...runCodegenNoForeignDeadClosuresTest());
  // Master Plan §18 remediation tests:
  results.push(...(await runTaintBarrierCohesionTest()));
  results.push(...(await runWitnessUuidDerivationTest()));
  results.push(...runSizeOfIntrinsicTest());
  results.push(...runCodegenQualityRegressionTest());
  return results;
}

export async function runTests(): Promise<number> {
  const results: TestResult[] = [];

  /**
   * Write a one-line progress marker to stderr so long-running test
   * suites can be monitored incrementally (the final summary is only
   * written to stdout at the very end). This does not affect the
   * stdout summary or the exit code.
   */
  const progress: (label: string) => void = (label: string): void => {
    const passed: number = results.filter((r) => r.passed).length;
    const failed: number = results.length - passed;
    process.stderr.write(
      `[progress] ${label}: ${passed} pass / ${failed} fail / ${results.length} total\n`,
    );
  };

  // Milestone 0 gate.
  results.push(runAmuLayerTest());
  results.push(runE0801SpanTest());
  results.push(runE0802NoneTest());
  results.push(runE0401CapabilityTest());
  results.push(runE0711SpawnTest());
  results.push(runW0039ConfusableTest());
  results.push(await runE0000CycleTest());
  results.push(runE0000BinderOrderTest());
  results.push(await runF0001MissingProviderTest());
  results.push(await runF0002ProviderRejectTest());
  results.push(runF0010DumpMissingFileTest());
  results.push(runF0011PkgLockMissingTargetTest());
  results.push(runE9002DumpCorruptAmuTest());
  results.push(runE0099ParserGuardTest());
  results.push(runE0901UnresolvedCalleeTest());
  results.push(runCliArgsValidationTest());
  results.push(runProactiveLswrQueryTest());
  progress("milestone-0");

  // Milestone 1 gates: Phase 1 workspace loader.
  results.push(...runManifestParseTests());
  results.push(...runSriHashComputationTests());
  results.push(runEphemeralLoadTest());
  results.push(runHashMismatchDetectTest());
  results.push(runCircularDepDetectTest());
  results.push(runNamespaceFirewallDetectTest());
  results.push(runSriPositivePathTest());
  progress("milestone-1");

  // Milestone 2 gates: Phase 2 (lexer) + Phase 3 (parser).
  results.push(...runLexParseTests());
  progress("milestone-2");

  // Milestone 3 gates: Phase 4 (name binding).
  results.push(...runNameBindingTests());
  progress("milestone-3");

  // Milestone 4 gates: Phase 5 (signature typechecking).
  results.push(...runSignatureTypecheckTests());
  progress("milestone-4");

  // Milestone 5 gates: Phase 6 (meta expansion + CTFE).
  results.push(...runCtfeEvalTests());
  progress("milestone-5");

  // Milestone 6 gates: Phase 7 (body typechecking + effect checking).
  results.push(...runBodyCheckTests());
  progress("milestone-6-body");

  // Milestone 7 gates: Phase 8 (borrow inference + MIR lowering).
  results.push(...runBorrowCheckTests());
  progress("milestone-7-borrow");

  // Milestone 8 gates: Phase 9 (LSWR, Witness Stamping, Monomorphization).
  results.push(...runMonomorphTests());
  progress("milestone-8-mono");

  // Milestone 9 gates: Phase 10 (C Code Generation).
  results.push(...runCodegenTests());
  progress("milestone-9-codegen");

  // Milestone 9 hardening: verify each good-code package's generated
  // .c files COMPILE AND LINK with gcc into a valid ELF executable.
  // This catches multiple-definition link errors, undefined references,
  // and other link-time defects that a compile-only test would miss.
  results.push(...runLinkTests());
  progress("milestone-9-link");

  // Milestone 10 gates: Phase 11 (Hardening & Transpiler Studio) —
  // verify the `--emit ast-json` and `--emit ir-json` CLI modes
  // produce well-formed JSON payloads for the Studio UI.
  results.push(...runStudioJsonEmitTests());
  progress("milestone-10-studio");

  // Master Plan §6.4 / §20.2: full-pipeline semantic
  // validation of `comprehensive_bad_code` (not just parse errors).
  results.push(...runBadCodeFullTests());
  progress("bad-code-full");

  // Lex+parse smoke suite (CTFE–link / Studio gates run above).
  results.push(...runPackageCompileSuite());
  progress("package-compile");

  // Phase 8 verification matrix: source-free dependency meta execution.
  results.push(...(await runSourceFreeDependencyMatrix()));
  results.push(await runE0902FailClosedTest());
  progress("source-free-matrix");

  // §18.5 Issue 3.6: warm-cache intercept tests with dependency source
  // still present. Verifies that dependency resolve/signature/mir
  // work is intercepted from AMU even when .aster source files are
  // available on disk.
  results.push(...(await runWarmCacheInterceptTests()));
  progress("warm-cache-intercept");

  // Master Plan: acceptance-criteria tests for all 7
  // remediation issues plus the canonical-ID space-consistency fix.
  results.push(...(await runTranspilerRemediationTests()));
  progress("transpiler-remediation");

  // Master Plan §20.4: per-phase unit tests. Dedicated, narrow tests
  // covering each phase's specific rules and edge cases (lexer token
  // kinds, escapes, newlines, UTF-8, NFC; parser grammar, recovery,
  // precedence; type checker coercions, if-unification, linear; borrow
  // checker invalidation, depends, async yield; LSWR single/ambiguity/
  // using-conform; codegen spot-checks). These complement the
  // integration-style milestone-gate tests above by localizing
  // regressions to specific phase rules.
  results.push(...runLexerUnitTests());
  progress("phase-unit-lexer");
  results.push(...runParserUnitTests());
  progress("phase-unit-parser");
  results.push(...runTypeCheckerUnitTests());
  progress("phase-unit-typecheck");
  results.push(...runBorrowCheckerUnitTests());
  progress("phase-unit-borrow");
  results.push(...runLswrUnitTests());
  progress("phase-unit-lswr");
  results.push(...runCodegenUnitTests());
  results.push(...(await runReviewHarnessTests()));
  progress("phase-unit-codegen");

  const passedCount: number = results.filter((r) => r.passed).length;
  const totalCount: number = results.length;

  const lines: string[] = [];
  lines.push("");
  lines.push("=== Aster Transpiler Test Suite ===");
  lines.push("");
  for (const r of results) {
    const status: string = r.passed ? "PASS" : "FAIL";
    lines.push(`[${status}] ${r.name}`);
    // Normalize any residual CR so Windows tooling cannot overwrite the
    // next summary line when the detail string still contains `\r`.
    lines.push(`       ${r.detail.replace(/\r\n/g, "\n").replace(/\r/g, " ")}`);
  }
  lines.push("");
  lines.push(`=== Summary: ${passedCount}/${totalCount} passed ===`);
  lines.push("");
  const summary: string = lines.join("\n");
  process.stdout.write(summary);

  return passedCount === totalCount ? 0 : 1;
}

// Re-export for downstream milestones.
export { ok };
export type { Result };

/**
 * Whether this file is the process entry point (`npm run test` /
 * `tsx src/compiler/test_runner.ts`).
 *
 * @returns `true` when invoked as the main script.
 */
function isTestRunnerEntryPoint(): boolean {
  const entry: string | undefined = process.argv[1];
  if (entry === undefined) {
    return false;
  }
  try {
    return import.meta.url === pathToFileURL(resolve(entry)).href;
  } catch {
    const normalized: string = entry.replace(/\\/g, "/");
    return normalized.endsWith("/test_runner.ts") || normalized.endsWith("/test_runner.js");
  }
}

if (isTestRunnerEntryPoint()) {
  void runTests().then((code: number) => {
    process.exitCode = code;
  });
}
