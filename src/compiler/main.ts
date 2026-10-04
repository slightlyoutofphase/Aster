/**
 * @file main.ts
 * @module asterc.main
 *
 * CLI entry point and argument parsing orchestrator for the `asterc` compiler.
 *
 * Per §6.2 of the AsterToCTranspilerImplementationMasterPlan, the CLI accepts:
 *
 * ```text
 * asterc build <package.manifest | single.aster>
 *   [--output <dir>] [--emit c|amu|obj|bin|ast-json|ir-json] [--cc <path>]
 *   [--c-opt 0|1|2|3|s|z]
 *   [--panic abort|unwind] [--profile-meta] [--allow-meta-*]
 *   [--ctfe-step-limit <number>] [--max-errors <number>]
 *   [-Werror] [-Wno-<warning-code>] [--format human|json]
 * asterc pkg lock <package.manifest_or_dir>
 * asterc dump <file.amu>
 * asterc selftest
 * asterc help | --help | -h
 * ```
 *
 * The driver:
 *  1. Parses CLI flags into a {@link CompilerConfig} value object.
 *  2. Constructs the {@link DiagnosticEngine}, {@link CacheManager},
 *     {@link Driver}, and {@link Workspace}.
 *  3. Dispatches to the requested subcommand.
 *  4. Emits all diagnostics to stderr (human-readable or JSON per `--format`).
 *
 * The full compilation pipeline (workspace loading through C codegen) is
 * implemented; `asterc build` drives the demand-driven query orchestrator
 * end-to-end. AMU round-trip self-test remains available via `asterc selftest`.
 */

import { DiagnosticEngine, makeDiagnostic } from "./driver/DiagnosticEngine";
import { CacheManager } from "./driver/CacheManager";
import { Driver } from "./driver/Driver";
import { Workspace } from "./driver/Workspace";
import { QueryOrchestrator, type BuildResult } from "./driver/QueryOrchestrator";
import { dumpAmuFile } from "./amu/AmuDumper";
import { runAmuSelfTest } from "./driver/AmuSelfTest";
import { SYNTHETIC_SPAN } from "./common/Span";
import { makeModuleId } from "./common/Symbol";
import { SriValidator } from "./phase1_workspace/SriValidator";
import {
  E0307_MANIFEST_PARSE,
  E0308_DEP_NOT_FOUND,
  E0309_IO_FAILURE,
} from "./phase1_workspace/PackageLoader";
import {
  parseManifest,
  findTopLevelHashValueRange,
  type HashValueRange,
} from "./phase1_workspace/ManifestParser";
import { type Result, ok, err, type LookupResult } from "./common/Result";
import type { PanicStrategy } from "./common/PanicStrategy";
import { readFileSync, writeFileSync, existsSync, readdirSync, statSync } from "node:fs";
import { resolve, dirname, basename, join, relative, sep } from "node:path";
import { pathToFileURL } from "node:url";

/**
 * The selected `--emit` output mode (§6.2.1).
 *
 * `bin` extends `obj` by linking `.o` files into a runnable native binary
 * (required for Spec `target: executable` packages).
 */
export type EmitMode = "c" | "amu" | "obj" | "bin" | "ast-json" | "ir-json";

/**
 * The selected `--format` diagnostic-output mode.
 */
export type OutputFormat = "human" | "json";

/**
 * The selected panic strategy (§6.2) — defined in
 * {@link ./common/PanicStrategy} so the C codegen can consume it without
 * depending on the CLI entry module; re-exported here for the public API.
 */
export type { PanicStrategy } from "./common/PanicStrategy";

/**
 * The host C compiler optimization level (`--c-opt`).
 *
 * These values are passed through verbatim as `-O<level>` to the host C
 * compiler for `--emit obj` / `--emit bin` invocations (Master Plan
 * §6.2.1 / §17.17 define the mandatory flags; the optimization level is a
 * quality-of-implementation knob that changes no emitted C text and no
 * Aster semantics).
 */
export type COptLevel = "0" | "1" | "2" | "3" | "s" | "z";

/**
 * The optimization level applied when `--c-opt` is not given explicitly.
 *
 * `--emit bin` binaries are end products, so they default to `-O2` (which
 * enables the prelude's `static inline` checked-arithmetic helpers to
 * actually inline). Every
 * other emit mode preserves the unoptimized invocation.
 */
export const DEFAULT_BIN_C_OPT_LEVEL: COptLevel = "2";

/**
 * The fully-parsed CLI configuration value object.
 */
export interface CompilerConfig {
  /** The subcommand: `build`, `pkg`, `dump`, `selftest`, or `help`. */
  readonly command: "build" | "pkg" | "dump" | "selftest" | "help";
  /** For `pkg`, the sub-subcommand (`lock`). */
  readonly pkgSubcommand: "lock" | null;
  /**
   * The target path: package manifest / `.aster` for `build` / `pkg lock`,
   * or a `.amu` file for `dump` (Phase 10 item 3).
   */
  readonly target: string | null;
  /** The `--output` directory. */
  readonly output: string | null;
  /** The `--emit` mode. */
  readonly emit: EmitMode;
  /** The `--cc` C-compiler path. */
  readonly cc: string | null;
  /**
   * The `--c-opt` host C compiler optimization level, or `null` when not
   * given (the effective level is then emit-mode dependent: `--emit bin`
   * defaults to `-O2`, everything else to `-O0` — see
   * {@link DEFAULT_BIN_C_OPT_LEVEL} and the QueryOrchestrator host-CC
   * invocation sites).
   */
  readonly cOpt: COptLevel | null;
  /** The `--panic` strategy. */
  readonly panic: PanicStrategy;
  /** The `--profile-meta` flag. */
  readonly profileMeta: boolean;
  /** The `--allow-meta-read-env` flag. */
  readonly allowMetaReadEnv: boolean;
  /** The `--allow-meta-filesystem` flag. */
  readonly allowMetaFilesystem: boolean;
  /** The `--allow-meta-network` flag. */
  readonly allowMetaNetwork: boolean;
  /** The `--ctfe-step-limit` (default 10,000,000). */
  readonly ctfeStepLimit: number;
  /**
   * The `--max-errors` cap (default 50).
   *
   * Per §6.2 of the master plan, the default is 50. The test harness
   * for the comprehensive bad-code suite (75 diagnostics) uses an
   * explicit `--max-errors` override; the CLI default itself matches
   * the plan.
   */
  readonly maxErrors: number;
  /** The `-Werror` flag. */
  readonly werror: boolean;
  /** The `-Wno-<code>` suppressions. */
  readonly wno: readonly string[];
  /** The `--format` output mode. */
  readonly format: OutputFormat;
  /** Whether to recursively lock dependencies bottom-up. */
  readonly recursive: boolean;
  /**
   * When `true`, Phase 1 loads non-root packages from validated AMUs only
   * (no `.aster` collection). Used by the source-free dependency harness
   * (Phase 8 gate / verification matrix). Default `false`.
   */
  readonly denyDependencySource: boolean;
  /**
   * On-disk AMU cache root for source-free dependency loads.
   * Default `".aster-cache"` (resolved under `process.cwd()` by the loader).
   */
  readonly amuCacheRoot: string;
}

/**
 * The default CTFE step limit (§6.2): ten million operations.
 */
export const DEFAULT_CTFE_STEP_LIMIT: number = 10_000_000;

/**
 * The default max-errors cap (§6.2): fifty.
 *
 * Per §6.2 of the AsterToCTranspilerImplementationMasterPlan, the
 * default is 50. The test harness for the comprehensive bad-code
 * suite (75 distinct diagnostics) uses an explicit `--max-errors`
 * override when needed; the CLI default itself must match the plan.
 */
export const DEFAULT_MAX_ERRORS: number = 50;

/**
 * The default {@link CompilerConfig}.
 */
export const DEFAULT_CONFIG: CompilerConfig = {
  command: "build",
  pkgSubcommand: null,
  target: null,
  output: null,
  emit: "c",
  cc: "gcc",
  cOpt: null,
  panic: "unwind",
  profileMeta: false,
  allowMetaReadEnv: false,
  allowMetaFilesystem: false,
  allowMetaNetwork: false,
  ctfeStepLimit: DEFAULT_CTFE_STEP_LIMIT,
  maxErrors: DEFAULT_MAX_ERRORS,
  werror: false,
  wno: [],
  format: "human",
  recursive: false,
  denyDependencySource: false,
  amuCacheRoot: ".aster-cache",
};

/**
 * Parse raw CLI arguments into a {@link CompilerConfig}.
 *
 * Errors are reported via the returned `Result` (the parser never throws).
 *
 * @param argv - The raw argument array (excluding the node binary and script
 *               path, i.e. `process.argv.slice(2)`).
 * @returns A `Result` of the config or a usage-error string.
 */
export function parseArgs(
  argv: readonly string[],
):
  | { readonly ok: true; readonly config: CompilerConfig }
  | { readonly ok: false; readonly error: string; readonly code?: string } {
  if (argv.length === 0) {
    return {
      ok: false,
      error: "no subcommand given; expected `build`, `pkg`, `dump`, `selftest`, or `help`",
      code: "F0012",
    };
  }
  const command: string = argv[0] ?? "";
  if (command === "help" || command === "--help" || command === "-h") {
    return { ok: true, config: { ...DEFAULT_CONFIG, command: "help" } };
  }
  if (command !== "build" && command !== "pkg" && command !== "dump" && command !== "selftest") {
    return {
      ok: false,
      error: `unknown subcommand "${command}"; expected build|pkg|dump|selftest|help`,
      code: "F0012",
    };
  }

  const cfg: { -readonly [K in keyof CompilerConfig]: CompilerConfig[K] } = {
    ...DEFAULT_CONFIG,
    command,
  };

  if (command === "selftest") {
    return { ok: true, config: cfg };
  }

  // Phase 10 item 3: `asterc dump <file.amu>`.
  if (command === "dump") {
    const dumpTarget: string | undefined = argv[1];
    if (dumpTarget === undefined || dumpTarget.startsWith("-")) {
      return {
        ok: false,
        error: "dump requires a path to a .amu file",
        code: "F0012",
      };
    }
    cfg.target = dumpTarget;
    // Optional `--format` is accepted for symmetry; dump body is always text.
    for (let i: number = 2; i < argv.length; i++) {
      const a: string = argv[i] ?? "";
      if (a === "--format") {
        const v: string | undefined = argv[i + 1];
        const res: Result<OutputFormat, string> = parseFormat(v);
        if (!res.ok) {
          return { ok: false, error: res.error, code: "F0012" };
        }
        cfg.format = res.value;
        i += 1;
      } else if (a.startsWith("-")) {
        return { ok: false, error: `unrecognised dump flag "${a}"`, code: "F0012" };
      } else {
        return { ok: false, error: `unexpected positional argument "${a}"`, code: "F0012" };
      }
    }
    return { ok: true, config: cfg };
  }

  if (command === "pkg") {
    const sub: string | undefined = argv[1];
    if (sub !== "lock") {
      return {
        ok: false,
        error: `unknown pkg subcommand "${sub ?? ""}"; expected "lock"`,
        code: "F0012",
      };
    }
    cfg.pkgSubcommand = "lock";
    const rest: readonly string[] = argv.slice(2);
    for (let i: number = 0; i < rest.length; i++) {
      const a: string = rest[i] ?? "";
      if (a === "--format") {
        const v: string | undefined = rest[i + 1];
        const res: Result<OutputFormat, string> = parseFormat(v);
        if (!res.ok) {
          return { ok: false, error: res.error, code: "F0012" };
        }
        cfg.format = res.value;
        i += 1;
      } else if (a === "--max-errors") {
        const v: string | undefined = rest[i + 1];
        if (v === undefined || Number.isNaN(Number(v))) {
          return { ok: false, error: `--max-errors requires a numeric argument`, code: "F0012" };
        }
        const maxRes: Result<number, string> = parseNumber(v);
        if (!maxRes.ok) {
          return { ok: false, error: `--max-errors: ${maxRes.error}`, code: "F0012" };
        }
        cfg.maxErrors = maxRes.value;
        i += 1;
      } else if (a === "--recursive") {
        cfg.recursive = true;
      } else if (!a.startsWith("-") && cfg.target === null) {
        cfg.target = a;
      } else if (a.startsWith("-")) {
        return { ok: false, error: `unrecognised CLI flag "${a}"`, code: "F0012" };
      } else {
        return { ok: false, error: `unexpected positional argument "${a}"`, code: "F0012" };
      }
    }
    return { ok: true, config: cfg };
  }

  // command === "build"
  const rest: readonly string[] = argv.slice(1);
  for (let i: number = 0; i < rest.length; i++) {
    const a: string = rest[i] ?? "";
    const next: string | undefined = rest[i + 1];
    switch (a) {
      case "--help":
      case "-h":
        return { ok: true, config: { ...DEFAULT_CONFIG, command: "help" } };
      case "--output":
        if (next === undefined || next.startsWith("-")) {
          return { ok: false, error: `--output requires a path argument`, code: "F0012" };
        }
        cfg.output = next;
        i += 1;
        break;
      case "--emit": {
        const res: Result<EmitMode, string> = parseEmit(next);
        if (!res.ok) {
          return { ok: false, error: res.error, code: "F0012" };
        }
        cfg.emit = res.value;
        i += 1;
        break;
      }
      case "--cc":
        if (next === undefined || next.startsWith("-")) {
          return { ok: false, error: `--cc requires a path argument`, code: "F0012" };
        }
        cfg.cc = next;
        i += 1;
        break;
      case "--c-opt": {
        const res: Result<COptLevel, string> = parseCOpt(next);
        if (!res.ok) {
          return { ok: false, error: res.error, code: "F0012" };
        }
        cfg.cOpt = res.value;
        i += 1;
        break;
      }
      case "--panic":
        if (next !== "abort" && next !== "unwind") {
          return {
            ok: false,
            error: `unrecognised --panic value "${next ?? ""}"; expected abort|unwind`,
            code: "F0012",
          };
        }
        cfg.panic = next;
        i += 1;
        break;
      case "--profile-meta":
        cfg.profileMeta = true;
        break;
      case "--allow-meta-read-env":
        cfg.allowMetaReadEnv = true;
        break;
      case "--allow-meta-filesystem":
        cfg.allowMetaFilesystem = true;
        break;
      case "--allow-meta-network":
        cfg.allowMetaNetwork = true;
        break;
      case "--deny-dependency-source":
        // Phase 8 verification matrix: non-root packages load from validated
        // AMUs only (source tree treated as unavailable).
        cfg.denyDependencySource = true;
        break;
      case "--amu-cache-root":
        if (next === undefined || next.startsWith("-")) {
          return {
            ok: false,
            error: `--amu-cache-root requires a path argument`,
            code: "F0012",
          };
        }
        cfg.amuCacheRoot = next;
        i += 1;
        break;
      case "--ctfe-step-limit":
        if (next === undefined || Number.isNaN(Number(next))) {
          return {
            ok: false,
            error: `--ctfe-step-limit requires a numeric argument`,
            code: "F0012",
          };
        }
        {
          const stepRes: Result<number, string> = parseNumber(next);
          if (!stepRes.ok) {
            return { ok: false, error: `--ctfe-step-limit: ${stepRes.error}`, code: "F0012" };
          }
          cfg.ctfeStepLimit = stepRes.value;
        }
        i += 1;
        break;
      case "--max-errors":
        if (next === undefined || Number.isNaN(Number(next))) {
          return { ok: false, error: `--max-errors requires a numeric argument`, code: "F0012" };
        }
        {
          const maxRes: Result<number, string> = parseNumber(next);
          if (!maxRes.ok) {
            return { ok: false, error: `--max-errors: ${maxRes.error}`, code: "F0012" };
          }
          cfg.maxErrors = maxRes.value;
        }
        i += 1;
        break;
      case "-Werror":
        cfg.werror = true;
        break;
      case "--format": {
        const res: Result<OutputFormat, string> = parseFormat(next);
        if (!res.ok) {
          return { ok: false, error: res.error, code: "F0012" };
        }
        cfg.format = res.value;
        i += 1;
        break;
      }
      default:
        if (a.startsWith("-Wno-")) {
          cfg.wno = [...cfg.wno, a.slice("-Wno-".length)];
        } else if (!a.startsWith("-") && cfg.target === null) {
          cfg.target = a;
        } else if (a.startsWith("-")) {
          return { ok: false, error: `unrecognised CLI flag "${a}"`, code: "F0012" };
        } else {
          return { ok: false, error: `unexpected positional argument "${a}"`, code: "F0012" };
        }
        break;
    }
  }
  return { ok: true, config: cfg };
}

/**
 * Parse a `--c-opt` value.
 *
 * @param v - The raw string.
 * @returns An `ok` with {@link COptLevel}, or an `err` with error message.
 */
function parseCOpt(v: string | undefined): Result<COptLevel, string> {
  if (v === undefined) {
    return err("missing value for --c-opt");
  }
  switch (v) {
    case "0":
    case "1":
    case "2":
    case "3":
    case "s":
    case "z":
      return ok(v);
    default:
      return err(`unrecognised --c-opt value "${v}"; expected 0|1|2|3|s|z`);
  }
}

/**
 * Parse an `--emit` value.
 *
 * @param v - The raw string.
 * @returns An `ok` with {@link EmitMode}, or an `err` with error message.
 */
function parseEmit(v: string | undefined): Result<EmitMode, string> {
  if (v === undefined) {
    return err("missing value for --emit");
  }
  switch (v) {
    case "c":
    case "amu":
    case "obj":
    case "bin":
    case "ast-json":
    case "ir-json":
      return ok(v);
    default:
      return err(`unrecognised --emit value "${v}"; expected c|amu|obj|bin|ast-json|ir-json`);
  }
}

/**
 * Parse a `--format` value.
 *
 * @param v - The raw string.
 * @returns An `ok` with {@link OutputFormat}, or an `err` with error message.
 */
function parseFormat(v: string | undefined): Result<OutputFormat, string> {
  if (v === "human" || v === "json") {
    return ok(v);
  }
  return err(`unrecognised --format value "${v ?? ""}"; expected human|json`);
}

/**
 * Parse a positive-integer CLI argument. Rejects `0`, negative numbers,
 * and `Infinity`/`NaN` for `--max-errors` / `--ctfe-step-limit` per §3.4
 * (CLI args must be positive finite integers). Invalid values
 * FAIL LOUD with F0012 — the previous behavior silently reverted to the
 * default, hiding the operator's typo (e.g. `--max-errors 5o` ran with
 * the default cap and the operator never knew).
 *
 * @param v - The raw string.
 * @returns The parsed positive integer, or an F0012 error message.
 */
function parseNumber(v: string | undefined): Result<number, string> {
  if (v === undefined) {
    return err(`--max-errors / --ctfe-step-limit require a value`);
  }
  const n: number = Number(v);
  if (!Number.isFinite(n) || !Number.isInteger(n) || n <= 0) {
    return err(`invalid numeric value "${v ?? ""}" (must be a positive finite integer)`);
  }
  return ok(n);
}

/**
 * Run the `selftest` subcommand: exercise the AMU round-trip layer and report.
 *
 * @param config - The parsed config.
 * @param engine - The diagnostic engine.
 * @returns The process exit code.
 */
function runSelftest(_config: CompilerConfig, engine: DiagnosticEngine): number {
  const result = runAmuSelfTest();
  if (result.passed) {
    process.stdout.write(`${result.summary}\n`);
    return 0;
  }
  engine.emit(
    makeDiagnostic(
      "error",
      "E9001",
      `AMU self-test failed: ${result.summary}`,
      SYNTHETIC_SPAN,
      makeModuleId(0),
    ),
  );
  process.stderr.write(`${engine.formatAll()}\n`);
  return 1;
}

/**
 * Run the `dump` subcommand: print a human-readable AMU report via
 * {@link dumpAmuFile} / {@link AmuReader} only (Phase 10 items 3–5).
 * Never parses an AST or reconstructs a source module.
 *
 * @param config - Parsed config (`target` is the `.amu` path).
 * @param engine - Diagnostic engine.
 * @returns Process exit code.
 */
function runDump(config: CompilerConfig, engine: DiagnosticEngine): number {
  if (config.target === null) {
    engine.emit(
      makeDiagnostic("fatal", "F0010", "dump requires a path to a .amu file", SYNTHETIC_SPAN, null),
    );
    flushDiagnostics(config, engine);
    return 1;
  }
  const amuPath: string = resolve(config.target);
  if (!existsSync(amuPath)) {
    engine.emit(
      makeDiagnostic("fatal", "F0010", `AMU file does not exist: ${amuPath}`, SYNTHETIC_SPAN, null),
    );
    flushDiagnostics(config, engine);
    return 1;
  }
  const dumpResult = dumpAmuFile(amuPath, (path: string): Uint8Array => {
    return new Uint8Array(readFileSync(path));
  });
  if (!dumpResult.ok) {
    engine.emit(
      makeDiagnostic(
        "error",
        "E9002",
        dumpResult.error ?? `failed to dump ${amuPath}`,
        SYNTHETIC_SPAN,
        null,
      ),
    );
    flushDiagnostics(config, engine);
    return 1;
  }
  // Phase 10: dump body goes to stdout (machine- and human-readable text).
  process.stdout.write(`${dumpResult.text}\n`);
  return 0;
}
/**
 * Run the `build` subcommand via the demand-driven query orchestrator.
 *
 * Per §5 of the Master Plan, the only top-level action is a root demand
 * through the {@link Driver}. The {@link QueryOrchestrator} registers all
 * query providers (`load_workspace`, `parse_and_bind_module`,
 * `signature_of`, `ctfe_eval`, `typecheck_body`, `mir_of`,
 * `monomorphize_module`, `codegen_c`) and the root demand recursively
 * drives the full pipeline (Phases 1–10). Every analysis phase occurs
 * only via registered async query providers and `ctx.demand`.
 *
 * The compilation summary (formerly the `E9009` error-level diagnostic)
 * is written to stdout as an informational note (§6.3: success is not a
 * diagnostic). The process exit code depends only on real error/fatal
 * diagnostics — a fully successful compilation exits 0.
 *
 * @param config   - The parsed config.
 * @param workspace - The workspace to populate.
 * @param engine   - The diagnostic engine.
 * @returns The process exit code.
 */
async function runBuild(
  config: CompilerConfig,
  workspace: Workspace,
  engine: DiagnosticEngine,
): Promise<number> {
  if (config.target === null) {
    engine.emit(
      makeDiagnostic(
        "fatal",
        "F0010",
        "build requires a target package.manifest or .aster file",
        SYNTHETIC_SPAN,
        null,
      ),
    );
    flushDiagnostics(config, engine);
    return 1;
  }
  const cache: CacheManager = new CacheManager(config.amuCacheRoot, engine);
  // §18.5 cold boot: prime hot AMU readers + Sec6 reverse DAG before any
  // query demand so resolve/signature/mir intercepts can fire on hit.
  cache.primeFromDisk();
  const driver: Driver = new Driver(cache, engine);
  const orchestrator: QueryOrchestrator = new QueryOrchestrator(driver, workspace, engine, config);
  orchestrator.registerProviders();
  // Provider throws are already fatal `F0002` inside `Driver.demand`.
  // A throw that still escapes `orchestrator.run()` is the same class of
  // internal fault (Master Plan §6.3): report it as `F0002`, not as a
  // semantic code. Filesystem failures use `E0309` at the site that
  // caught them.
  let result: BuildResult;
  try {
    result = await orchestrator.run();
  } catch (e: unknown) {
    const msg: string = e instanceof Error ? e.message : String(e);
    engine.emit(
      makeDiagnostic(
        "fatal",
        "F0002",
        `build failed unexpectedly: ${msg}`,
        SYNTHETIC_SPAN,
        null,
      ),
    );
    flushDiagnostics(config, engine);
    return 1;
  }
  // For ast-json / ir-json modes, write ONLY the JSON payload to stdout
  // so the output is valid JSON (the Studio UI parses it directly). The
  // summary is not written to stdout for these modes.
  if (result.stdoutPayload !== null) {
    process.stdout.write(`${result.stdoutPayload}\n`);
  } else if (result.exitCode === 0) {
    // Successful normal compilation: write the E9009 summary to stdout.
    // The summary is an informational note per §6.3 (success is not a
    // diagnostic); it is written to stdout (not stderr, not as an
    // error-level diagnostic) so the exit code depends only on real
    // error/fatal diagnostics and the test runner can parse the counts
    // from the captured output.
    process.stdout.write(`${result.summary}\n`);
  }
  // Phase 10 items 1–2: when `--profile-meta` is set, emit exact measured
  // per-function totals. Human mode appends to stdout; JSON mode emits a
  // separate JSON array on stdout after the summary (or alone on failure).
  if (config.profileMeta) {
    if (config.format === "json") {
      process.stdout.write(`${orchestrator.formatMetaProfileJson()}\n`);
    } else if (result.exitCode !== 0 || result.stdoutPayload !== null) {
      // Summary already embeds profile lines on success; on failure or
      // json-emit modes print the standalone human report.
      process.stdout.write(`${orchestrator.formatMetaProfileHuman()}\n`);
    }
  }
  // For error cases (exitCode 1, no stdoutPayload): only diagnostics go
  // to stderr (via flushDiagnostics). No summary on stdout.
  flushDiagnostics(config, engine);
  return result.exitCode;
}

/**
 * Run the `pkg lock` subcommand: compute and print the Package Identity Hash
 * for a target package (Spec §14.6.5 #1: "Creation").
 *
 * The computed hash is written to stdout in the `0x<hex>` format. The
 * developer stamps this value into the package's `package.manifest` `hash`
 * field before publishing.
 *
 * @param config   - The parsed config.
 * @param workspace - The workspace (used for path resolution).
 * @param engine   - The diagnostic engine.
 * @returns The process exit code.
 */
function runPkgLock(
  config: CompilerConfig,
  workspace: Workspace,
  engine: DiagnosticEngine,
): number {
  if (config.target === null) {
    engine.emit(
      makeDiagnostic(
        "fatal",
        "F0011",
        "pkg lock requires a target package.manifest or directory",
        SYNTHETIC_SPAN,
        null,
      ),
    );
    flushDiagnostics(config, engine);
    return 1;
  }
  const resolved: string = resolve(config.target);
  if (!existsSync(resolved)) {
    engine.emit(
      makeDiagnostic(
        "fatal",
        E0308_DEP_NOT_FOUND,
        `pkg lock target does not exist: ${resolved}`,
        SYNTHETIC_SPAN,
        null,
      ),
    );
    flushDiagnostics(config, engine);
    return 1;
  }
  // Determine the package directory and manifest path.
  let pkgDir: string;
  if (resolved.endsWith(".aster")) {
    // Ephemeral single-file mode: derive the hash directly from the file's
    // UTF-8 bytes (Spec §14.6.5 #3).
    const bytes: Uint8Array = new Uint8Array(readFileSync(resolved));
    const sri: SriValidator = new SriValidator();
    const hash: string = sri.computeEphemeralHash(bytes);
    process.stdout.write(`${hash}\n`);
    void workspace;
    return 0;
  }
  if (basename(resolved) === "package.manifest") {
    pkgDir = dirname(resolved);
  } else {
    pkgDir = resolved;
  }
  const manifestPath: string = `${pkgDir}/package.manifest`;
  if (!existsSync(manifestPath)) {
    engine.emit(
      makeDiagnostic(
        "fatal",
        E0307_MANIFEST_PARSE,
        `no package.manifest found in directory: ${pkgDir}`,
        SYNTHETIC_SPAN,
        null,
      ),
    );
    flushDiagnostics(config, engine);
    return 1;
  }

  if (config.recursive) {
    // Topologically sort and lock dependencies bottom-up
    const visited = new Set<string>();
    const visiting = new Set<string>();
    const topoList: Array<{
      readonly name: string;
      readonly pkgDir: string;
      readonly manifestPath: string;
      readonly dependencies: readonly string[];
    }> = [];

    const loadPackageNode = (
      dir: string,
    ): Result<
      {
        readonly name: string;
        readonly pkgDir: string;
        readonly manifestPath: string;
        readonly dependencies: readonly string[];
      },
      string
    > => {
      const mPath = join(dir, "package.manifest");
      if (!existsSync(mPath)) {
        return err(`Manifest not found at path: ${mPath}`);
      }
      const manifestRaw = readFileSync(mPath);
      const manifestText = Buffer.from(manifestRaw).toString("utf8");
      const parsed = parseManifest(manifestText);
      if (!parsed.ok) {
        engine.emit(
          makeDiagnostic(
            "fatal",
            E0307_MANIFEST_PARSE,
            `failed to parse ${mPath}: ${parsed.error.message}`,
            SYNTHETIC_SPAN,
            null,
          ),
        );
        return err(`Failed to parse manifest at path: ${mPath}`);
      }
      const manifest = parsed.value;
      const dependencies: string[] = [];
      for (const depName of manifest.dependencies.keys()) {
        dependencies.push(depName);
      }
      return ok({
        name: manifest.name,
        pkgDir: dir,
        manifestPath: mPath,
        dependencies,
      });
    };

    const dfs = (dir: string): boolean => {
      const nodeResult = loadPackageNode(dir);
      if (!nodeResult.ok) {
        return false;
      }
      const node = nodeResult.value;
      const name = node.name;
      if (visited.has(name)) {
        return true;
      }
      if (visiting.has(name)) {
        engine.emit(
          makeDiagnostic(
            "fatal",
            "E0302",
            `circular package dependency detected at package: ${name}`,
            SYNTHETIC_SPAN,
            null,
          ),
        );
        return false;
      }
      visiting.add(name);
      for (const depName of node.dependencies) {
        const depDirResult = findDependencyDir(depName, node.pkgDir);
        if (!depDirResult.ok) {
          engine.emit(
            makeDiagnostic(
              "fatal",
              E0308_DEP_NOT_FOUND,
              `dependency "${depName}" not found for package "${name}"`,
              SYNTHETIC_SPAN,
              null,
            ),
          );
          return false;
        }
        const depDir = depDirResult.value;
        if (!dfs(depDir)) {
          return false;
        }
      }
      visiting.delete(name);
      visited.add(name);
      topoList.push(node);
      return true;
    };

    if (!dfs(pkgDir)) {
      flushDiagnostics(config, engine);
      return 1;
    }

    const sri = new SriValidator();
    for (const node of topoList) {
      // 1. Read current manifest bytes from disk (as it may have been updated in previous steps)
      const manifestRaw = new Uint8Array(readFileSync(node.manifestPath));

      // 2. Walk package directory for source files
      const files: Map<string, Uint8Array> = new Map();
      try {
        walkAsterFiles(node.pkgDir, node.pkgDir, files);
      } catch (e) {
        const msg = e instanceof Error ? e.message : String(e);
        engine.emit(
          makeDiagnostic(
            "fatal",
            E0309_IO_FAILURE,
            `failed to walk package directory ${node.pkgDir}: ${msg}`,
            SYNTHETIC_SPAN,
            null,
          ),
        );
        flushDiagnostics(config, engine);
        return 1;
      }

      // 3. Compute identity hash
      const hash = sri.computeIdentityHash(manifestRaw, files);

      // 4. Update the manifest's own hash on disk
      updateManifestHashOnDisk(node.manifestPath, hash);

      // 5. Update parent packages in the remaining topoList that depend on this package
      for (const otherNode of topoList) {
        if (otherNode.dependencies.includes(node.name)) {
          const oldText = readFileSync(otherNode.manifestPath, "utf8");
          const updatedText = updateDependencyHashInManifestText(oldText, node.name, hash);
          writeFileSync(otherNode.manifestPath, updatedText, "utf8");
        }
      }

      // 6. Write to stdout as required
      process.stdout.write(`${node.name} locked: ${hash}\n`);
    }

    void workspace;
    return 0;
  } else {
    // Non-recursive single package lock (but must update manifest on disk too!)
    const manifestRaw: Uint8Array = new Uint8Array(readFileSync(manifestPath));
    const manifestText: string = Buffer.from(manifestRaw).toString("utf8");
    const parsed = parseManifest(manifestText);
    if (!parsed.ok) {
      engine.emit(
        makeDiagnostic(
          "fatal",
          E0307_MANIFEST_PARSE,
          `failed to parse ${manifestPath}: ${parsed.error.message} (line ${parsed.error.line}, column ${parsed.error.column})`,
          SYNTHETIC_SPAN,
          null,
        ),
      );
      flushDiagnostics(config, engine);
      return 1;
    }
    const files: Map<string, Uint8Array> = new Map();
    try {
      walkAsterFiles(pkgDir, pkgDir, files);
    } catch (e) {
      const msg: string = e instanceof Error ? e.message : String(e);
      engine.emit(
        makeDiagnostic(
          "fatal",
          E0309_IO_FAILURE,
          `failed to walk package directory ${pkgDir}: ${msg}`,
          SYNTHETIC_SPAN,
          null,
        ),
      );
      flushDiagnostics(config, engine);
      return 1;
    }
    const sri: SriValidator = new SriValidator();
    const hash: string = sri.computeIdentityHash(manifestRaw, files);

    // Write the computed hash back to the package.manifest file on disk!
    updateManifestHashOnDisk(manifestPath, hash);

    process.stdout.write(`${hash}\n`);
    void workspace;
    return 0;
  }
}

/**
 * Find the package directory of a dependency by name inside search paths.
 *
 * Resolves search paths including:
 * 1. The base package directory (if provided) and its parent directory (to locate sibling packages).
 * 2. Standard search paths (`src/libaster` and `src/libaster/external`).
 * 3. Any paths configured in the `ASTER_PATH` environment variable.
 *
 * @param depName - The dependency package name.
 * @param baseDir - Optional base directory of the dependent package.
 * @returns A successful Result wrapping the resolved directory path, or a failure Result.
 */
function findDependencyDir(depName: string, baseDir?: string): Result<string, string> {
  const searchPaths: string[] = [];
  if (baseDir !== undefined) {
    searchPaths.push(baseDir);
    searchPaths.push(dirname(baseDir));
  }
  const wsRoot = resolve(process.cwd());
  searchPaths.push(join(wsRoot, "src", "libaster"));
  searchPaths.push(join(wsRoot, "src", "libaster", "external"));
  const env = process.env["ASTER_PATH"];
  if (env !== undefined && env.length > 0) {
    for (const p of env.split(":")) {
      if (p.length > 0) {
        searchPaths.push(resolve(p));
      }
    }
  }

  for (const sp of searchPaths) {
    const candidate = join(sp, depName);
    const mPath = join(candidate, "package.manifest");
    if (existsSync(mPath)) {
      return ok(candidate);
    }
  }
  return err(`Dependency directory for "${depName}" was not found inside search paths.`);
}

/**
 * Update the `hash` field of a `package.manifest` file on disk.
 *
 * Preserves all formatting, comments, and structure of the manifest file,
 * only replacing the value of the TOP-LEVEL `hash` field, or adding it if
 * missing.
 *
 * Per §14.6.5, only the package's OWN `hash` field is updated. Nested
 * dependency `hash` fields inside `dependencies: { ... }` are preserved
 * verbatim. The structural scanner ({@link findTopLevelHashValueRange})
 * tracks brace depth to identify the top-level field, avoiding the regex
 * over-matching bug where a dependency's `hash:` field could be corrupted
 * if it textually precedes the top-level `hash:`.
 *
 * @param manifestPath - The absolute path to the package.manifest file.
 * @param newHash      - The new hash string value.
 */
function updateManifestHashOnDisk(manifestPath: string, newHash: string): void {
  const text = readFileSync(manifestPath, "utf8");
  let updatedText: string;
  const range: LookupResult<HashValueRange> = findTopLevelHashValueRange(text);
  if (range.ok) {
    // Replace the value between the quotes with the new hash.
    updatedText =
      text.slice(0, range.value.valueStart) + newHash + text.slice(range.value.valueEnd);
  } else {
    // If no top-level hash field exists, insert it right after the opening brace
    updatedText = text.replace(/\{\s*/, `{\n    hash: "${newHash}",\n    `);
  }
  writeFileSync(manifestPath, updatedText, "utf8");
}

/**
 * Update a specific dependency's hash field in a manifest string.
 *
 * Locates the dependency block by package name and replaces its nested
 * `hash` field value.
 *
 * @param text    - The raw manifest text string.
 * @param depName - The name of the dependency to update.
 * @param newHash - The new dependency hash string.
 * @returns The updated manifest text string.
 */
function updateDependencyHashInManifestText(
  text: string,
  depName: string,
  newHash: string,
): string {
  const depKeyPattern = new RegExp(`(?:"${depName}"|${depName})\\s*:\\s*\\{`);
  const match = text.match(depKeyPattern);
  if (!match || match.index === undefined) {
    return text;
  }

  const startIdx = match.index;
  let braceCount = 0;
  let endIdx = -1;
  for (let i = startIdx + match[0].length - 1; i < text.length; i++) {
    if (text[i] === "{") {
      braceCount++;
    } else if (text[i] === "}") {
      braceCount--;
      if (braceCount === 0) {
        endIdx = i;
        break;
      }
    }
  }

  if (endIdx === -1) {
    return text;
  }

  const depObjectText = text.substring(startIdx, endIdx + 1);
  const hashPattern = /(\bhash\s*:\s*)"[^"]*"/;
  if (hashPattern.test(depObjectText)) {
    const updatedDepObjectText = depObjectText.replace(hashPattern, `$1"${newHash}"`);
    return text.substring(0, startIdx) + updatedDepObjectText + text.substring(endIdx + 1);
  }

  return text;
}

/**
 * Flush the diagnostic engine to stderr in the requested format.
 *
 * @param config - The parsed config.
 * @param engine - The diagnostic engine.
 */
function flushDiagnostics(config: CompilerConfig, engine: DiagnosticEngine): void {
  if (engine.all.length === 0) {
    return;
  }
  const output: string = config.format === "json" ? engine.formatJson() : engine.formatAll();
  process.stderr.write(`${output}\n`);
}

/**
 * Walk a directory tree recursively, collecting all `.aster` files into a
 * map keyed by POSIX-style relative path. Used by `pkg lock` to gather the
 * inputs for the Package Identity Hash computation.
 *
 * @param rootDir - The package root directory (for relative-path computation).
 * @param currDir - The current directory being walked.
 * @param out     - The output map.
 */
function walkAsterFiles(rootDir: string, currDir: string, out: Map<string, Uint8Array>): void {
  const entries: string[] = readdirSync(currDir, { encoding: "utf8" });
  for (const entry of entries) {
    const full: string = join(currDir, entry);
    const st: ReturnType<typeof statSync> = statSync(full);
    if (st.isDirectory()) {
      walkAsterFiles(rootDir, full, out);
    } else if (entry.endsWith(".aster")) {
      const rel: string = relative(rootDir, full).split(sep).join("/");
      out.set(rel, new Uint8Array(readFileSync(full)));
    }
  }
}

/**
 * The CLI entry point. Parses `process.argv`, constructs the engine, dispatches
 * to the requested subcommand, and returns the process exit code.
 *
 * @param argv - The raw argument array (defaulting to `process.argv.slice(2)`).
 * @returns The process exit code.
 */
export async function main(argv: readonly string[] = process.argv.slice(2)): Promise<number> {
  const parsed = parseArgs(argv);
  if (!parsed.ok) {
    process.stderr.write(`error[${parsed.code}]: ${parsed.error}\n`);
    process.stderr.write(`usage: asterc build <target> [options]\n`);
    process.stderr.write(`       asterc pkg lock <target> [options]\n`);
    process.stderr.write(`       asterc dump <file.amu>\n`);
    process.stderr.write(`       asterc selftest\n`);
    process.stderr.write(`       asterc help\n`);
    process.stderr.write(`run \`asterc help\` for full option documentation.\n`);
    return 1;
  }
  const config: CompilerConfig = parsed.config;

  const workspace: Workspace = new Workspace();
  // §6.2: `-Werror` escalates every warning to an error at the single
  // emission choke point; `-Wno-<code>` drops matching warnings. Both are
  // consumed here so the exit code and every producer are covered.
  const engine: DiagnosticEngine = new DiagnosticEngine(
    config.maxErrors,
    (fid: number) => workspace.resolveFilePath(fid),
    config.werror,
    config.wno,
  );

  switch (config.command) {
    case "help":
      printHelp();
      return 0;
    case "selftest":
      return runSelftest(config, engine);
    case "dump":
      return runDump(config, engine);
    case "build":
      return await runBuild(config, workspace, engine);
    case "pkg":
      return runPkgLock(config, workspace, engine);
    default:
      return 1;
  }
}

/**
 * Print full CLI help to stdout (Phase 10: includes `dump` and profile-meta docs).
 */
function printHelp(): void {
  const helpLines: readonly string[] = [
    "asterc — Aster to C transpiler",
    "",
    "Usage:",
    "  asterc build <package.manifest | file.aster> [options]",
    "  asterc pkg lock <package.manifest | dir> [--recursive]",
    "  asterc dump <file.amu>",
    "  asterc selftest",
    "  asterc help | --help | -h",
    "",
    "Build options:",
    "  --emit <mode>     Output mode (default: c)",
    "                      c         emit .c / .h sources",
    "                      amu       update .amu cache; stop before mono/codegen",
    "                      obj       emit sources + compile to .o / .obj",
    "                      bin       emit sources + compile + link a native binary",
    "                      ast-json  dump parsed AST JSON to stdout",
    "                      ir-json   dump MIR / mono IR JSON to stdout",
    "  --output <dir>    Output directory (default: <package>/build)",
    "  --cc <path>       Host C compiler (default: gcc)",
    "  --c-opt <level>   Host C compiler optimization (0|1|2|3|s|z).",
    "                    Default: 2 for --emit bin, 0 otherwise.",
    "  --panic abort|unwind",
    "  --profile-meta    Profile meta / CTFE evaluation (per-function steps,",
    "                    elapsed ms, call counts, step-limit failures;",
    "                    sorted by canonical DefId; human or --format json)",
    "  --allow-meta-read-env | --allow-meta-filesystem | --allow-meta-network",
    "  --deny-dependency-source  Load non-root packages from validated AMUs only",
    "                            (Phase 8 source-free dependency gate)",
    "  --amu-cache-root <dir>  AMU cache root (default: .aster-cache)",
    "  --ctfe-step-limit <n>   CTFE operation cap (default: 10000000)",
    "  --max-errors <n>        Abort after N errors (default: 50)",
    "  -Werror                 Treat warnings as errors",
    "  -Wno-<code>             Suppress a warning code",
    "  --format human|json     Diagnostic format (default: human)",
    "",
    "Dump (Phase 10):",
    "  asterc dump <file.amu>  Print AMU header, dependencies, foreign symbols,",
    "                          exported signatures, execution kinds, conformances,",
    "                          query edges, and unresolved Section 5 MIR via AmuReader",
    "                          (never parses AST or reconstructs source modules).",
    "",
    "Environment:",
    "  ASTER_PATH   Colon-separated package search path for dependencies",
    "",
    "Notes:",
    "  Always-On AMU cache lives under ./.aster-cache/<package-hash>/module.amu.",
    "  Rebuild summaries report amu: resolve/signature/mir/mono disk-AMU intercepts;",
    "  mono 'cache hit(s)' are monomorphize memoization inside one CLI invocation only.",
  ];
  process.stdout.write(`${helpLines.join("\n")}\n`);
}

/**
 * Whether this module is the process entry point (as opposed to being
 * imported for `parseArgs` / types by the test runner or other tools).
 *
 * Without this gate, `import { parseArgs } from "./main"` in
 * `test_runner.ts` would execute the CLI against `npm run test`'s
 * argv (no subcommand) and exit with F0012 before any tests run.
 *
 * @returns `true` when `tsx`/`node` was invoked on this file.
 */
function isCliEntryPoint(): boolean {
  const entry: string | undefined = process.argv[1];
  if (entry === undefined) {
    return false;
  }
  try {
    return import.meta.url === pathToFileURL(resolve(entry)).href;
  } catch {
    return false;
  }
}

// Only auto-dispatch the CLI when this file is the entry script.
// Importers (`test_runner`, studio helpers, etc.) must call `main`
// explicitly if they need the driver.
if (isCliEntryPoint()) {
  // Use `process.exitCode` + a manual stdout drain instead of
  // `process.exit()` so that large `--emit ast-json` / `--emit ir-json`
  // payloads (which can exceed Node's internal stdout buffer high-water
  // mark) are fully flushed before the process terminates. Calling
  // `process.exit()` directly can truncate pending stdout writes when
  // the output exceeds the buffer size.
  void main()
    .then((exitCode: number) => {
      process.exitCode = exitCode;
      if (process.stdout.writableEnded) {
        process.exit(exitCode);
      } else {
        process.stdout.end(() => {
          process.exit(exitCode);
        });
      }
    })
    .catch((reason: unknown): void => {
      // The CLI promise previously had no rejection handler — an
      // escaping exception surfaced as a raw unhandled rejection (or, worse,
      // exit 0 with truncated output when the drain raced the rejection).
      // Fail loud in the CLI's own format with a guaranteed non-zero exit.
      const message: string =
        reason instanceof Error ? (reason.stack ?? reason.message) : String(reason);
      process.stderr.write(`asterc: fatal: unhandled exception: ${message}\n`);
      process.exitCode = 101;
      if (process.stdout.writableEnded) {
        process.exit(101);
      } else {
        process.stdout.end(() => {
          process.exit(101);
        });
      }
    });
}
