/**
 * @file StudioServer.ts
 * @module aster.studio.server
 *
 * The Aster Transpiler Studio Express backend (Master Plan §21.3).
 *
 * ## Architecture
 *
 * The Studio UI integrates with the transpiler exclusively by spawning
 * the `asterc` CLI as an external process. The compiler codebase
 * (`src/compiler/`) remains strictly airgapped from React, Express,
 * Vite, and the DOM (§21.1). This server acts as the bridge:
 *
 * 1. **Submission:** The React frontend (`src/ui/`) collects the user's
 *    source code and sends it via HTTP POST to this server.
 * 2. **Ephemeral Workspace:** The server writes the received source
 *    code to an ephemeral, temporary directory on disk.
 * 3. **CLI Invocation:** The server invokes the transpiler CLI using
 *    Node's `child_process.spawn`:
 *    ```
 *    tsx src/compiler/main.ts build <temp_dir>/main.aster --emit c --format json
 *    ```
 * 4. **Structured Output:** The server captures the CLI's `stdout` and
 *    `stderr`. If the compilation succeeds, it reads the generated C
 *    code from disk. If it fails, it parses the structured diagnostics.
 * 5. **Response:** The server returns a standardized JSON payload back
 *    to the React UI containing the generated C code, the emitted AMU
 *    format, and any localized diagnostics to be rendered in the
 *    browser editor.
 *
 * ## Endpoints
 *
 * - `GET  /api/health` — liveness probe; returns `{ ok: true }`.
 * - `POST /api/compile` — compile a single Aster source file. The
 *   request body is `{ source: string; emit?: "c" | "ast-json" | "ir-json" }`.
 *   The response is the {@link CompileResponse} JSON payload.
 * - `GET  /api/packages` — list the prewritten test packages available
 *   in `src/libaster/test/` so the UI can populate a "Load Package"
 *   dropdown.
 * - `GET  /api/packages/:pkg` — fetch the source code of a named
 *   prewritten test package (e.g. `guessing_game`).
 *
 * ## Process Spawning
 *
 * The CLI is spawned via `tsx src/compiler/main.ts build <target>
 * --emit <mode> --format json`. The `--format json` flag causes the
 * CLI to emit a JSON array of diagnostics on `stderr` (instead of the
 * human-readable multi-line format). The `--emit ast-json` and `--emit
 * ir-json` modes cause the CLI to emit the AST / MIR JSON on `stdout`.
 *
 * The server collects `stdout` and `stderr` independently, parses
 * diagnostics from `stderr`, parses AST/MIR/C-output from `stdout`
 * (depending on `emit`), and returns a unified {@link CompileResponse}.
 *
 * ## Ephemeral Workspace
 *
 * Each compile request gets a unique temp directory under
 * `os.tmpdir()/aster-studio-<requestId>/`. The directory contains:
 *
 * - `main.aster` — the user's submitted source code.
 * - `package.manifest` — a synthesized ephemeral manifest (per §6.2.3).
 * - `build/` — the CLI's `--output` directory (for `--emit c`).
 *
 * The temp directory is removed after the response is sent.
 */

import express, { type Request, type Response } from "express";
import { spawn } from "node:child_process";
import { mkdtemp, writeFile, rm, readdir, readFile, copyFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join, resolve, dirname } from "node:path";
import { fileURLToPath } from "node:url";
import { randomUUID } from "node:crypto";
import { existsSync, statSync, readFileSync, readdirSync } from "node:fs";
import { type Result, ok, err } from "../compiler/common/Result";

/**
 * The supported `--emit` modes for the Studio compile endpoint.
 *
 * The Studio UI exposes three visualization modes:
 * - `c` — show the generated C source code (default).
 * - `ast-json` — show the parsed AST as a tree.
 * - `ir-json` — show the lowered MIR control-flow graph.
 */
export type StudioEmitMode = "c" | "ast-json" | "ir-json";

/**
 * The request body for `POST /api/compile`.
 */
export interface CompileRequest {
  /** The Aster source code to compile. */
  readonly source: string;
  /** The emit mode; defaults to `"c"`. */
  readonly emit?: StudioEmitMode | undefined;
  /** Optional package name if compiling within a known prewritten package boundary. */
  readonly packageName?: string | undefined;
}

/**
 * A single diagnostic emitted by the CLI, parsed from the `--format json`
 * `stderr` output.
 */
export interface StudioDiagnostic {
  /** The severity: `"error"`, `"warning"`, or `"fatal"`. */
  readonly severity: string;
  /** The diagnostic code (e.g. `"E0312"`). */
  readonly code: string;
  /** The diagnostic message. */
  readonly message: string;
  /** The source file path, or `null` for synthetic spans. */
  readonly file: string | null;
  /** 1-based line number. */
  readonly line: number;
  /** 1-based column number. */
  readonly column: number;
  /** The span length in bytes. */
  readonly length: number;
  /** Related spans (for notes and help). */
  readonly related: readonly {
    readonly message: string;
    readonly file: string | null;
    readonly line: number;
    readonly column: number;
  }[];
}

/**
 * A read-only string-indexed record helper (avoids the `Record<K, V>`
 * ergonomics pitfall with `noPropertyAccessFromIndexSignature`).
 */
export type ReadonlyRecord<K extends string, V> = {
  readonly [P in K]: V;
};

/**
 * The response payload for `POST /api/compile`.
 *
 * The payload is intentionally uniform across `emit` modes: the UI
 * dispatches on `emit` to render the appropriate panel
 * (C source / AST tree / MIR CFG).
 */
export interface CompileResponse {
  /** Whether the compilation succeeded (no error-level diagnostics). */
  readonly ok: boolean;
  /** The emit mode that produced this response. */
  readonly emit: StudioEmitMode;
  /** The CLI's exit code. */
  readonly exitCode: number;
  /** The parsed diagnostics (always present, may be empty). */
  readonly diagnostics: readonly StudioDiagnostic[];
  /** For `emit=c`: the generated C source files keyed by file name. */
  readonly cFiles: ReadonlyRecord<string, string>;
  /** For `emit=ast-json`: the parsed AST JSON payload (or `null`). */
  readonly astJson: unknown;
  /** For `emit=ir-json`: the parsed MIR JSON payload (or `null`). */
  readonly irJson: unknown;
  /** Wall-clock duration of the compile in milliseconds. */
  readonly durationMs: number;
  /** The ephemeral workspace directory used for the compile. */
  readonly workspaceDir: string;
}

/**
 * The shape of a prewritten-package entry returned by
 * `GET /api/packages`.
 */
export interface PackageEntry {
  /** The package directory name (e.g. `"guessing_game"`). */
  readonly name: string;
  /** The absolute path to the package directory. */
  readonly path: string;
  /** The absolute path to the main `.aster` source file. */
  readonly mainFile: string;
  /** Whether the package is expected to compile cleanly. */
  readonly isGoodCode: boolean;
}

/**
 * The absolute path to the project root (the directory containing
 * `package.json`). Used to locate the `src/compiler/main.ts` CLI entry
 * point and the `src/libaster/test/` prewritten test packages.
 */
const PROJECT_ROOT: string = resolve(dirname(fileURLToPath(import.meta.url)), "..", "..");

/**
 * The absolute path to the CLI entry point.
 */
const CLI_PATH: string = join(PROJECT_ROOT, "src", "compiler", "main.ts");

/**
 * The absolute path to the prewritten test packages directory.
 */
const LIBASTER_TEST_DIR: string = join(PROJECT_ROOT, "src", "libaster", "test");

/**
 * The list of prewritten test package names. Used by
 * `GET /api/packages` to populate the UI's "Load Package" dropdown.
 */
const KNOWN_PACKAGES: readonly string[] = [
  "comprehensive_good_code",
  "comprehensive_good_code_part_two",
  "comprehensive_bad_code",
  "const_fun_quick_test",
  "guessing_game",
  "task_smoke_test",
];

/**
 * Read a libaster package's declared identity hash from its canonical
 * `package.manifest` (`hash: "0x…"` field) at request time.
 *
 * Studio's synthetic app manifests previously PINNED the core/std
 * dependency hashes as literals; whenever the pinned value drifted from
 * the package's real identity (recomputed on every source change), the
 * loader correctly rejected the build with a fatal E0305 and every
 * Studio compile loading that package died. Reading the
 * canonical declaration keeps the synthetic manifest truthful.
 *
 * Fallible per plan §1.3: a missing manifest, an unreadable manifest, or
 * a manifest with no `hash` field returns `Err` — the request fails
 * loudly instead of silently pinning a stale value. No exceptions.
 *
 * @param pkgName - The package directory name under `src/libaster/`.
 * @returns The declared identity hash string (e.g. `"0x…"`), or `Err`
 *          with a precise description of what is missing.
 */
function readPackageIdentityHash(pkgName: string): Result<string, string> {
  const manifestPath: string = join(PROJECT_ROOT, "src", "libaster", pkgName, "package.manifest");
  if (!existsSync(manifestPath)) {
    return err(`package manifest for "${pkgName}" not found (expected ${manifestPath})`);
  }
  const manifestText: string = readFileSync(manifestPath, "utf8");
  const match: RegExpMatchArray | null = manifestText.match(/hash\s*:\s*"(0x[0-9a-fA-F]+)"/);
  if (match === null || typeof match[1] !== "string") {
    return err(
      `package manifest for "${pkgName}" declares no identity hash (expected hash: "0x…" in ${manifestPath})`,
    );
  }
  return ok(match[1]);
}

/**
 * Locate the primary `.aster` source file for a package directory.
 *
 * Checks `package.manifest` module list first, then falls back to
 * direct name matching and directory traversal.
 *
 * @param pkgDir  - The package directory path.
 * @param pkgName - The package name.
 * @returns The absolute path to the main `.aster` file, or null if not found.
 */
function getPackageMainFile(pkgDir: string, pkgName: string): string | null {
  const manifestPath: string = join(pkgDir, "package.manifest");
  if (existsSync(manifestPath)) {
    const manifestText: string = readFileSync(manifestPath, "utf8");
    const match: RegExpMatchArray | null = manifestText.match(/modules\s*:\s*\[\s*"([^"]+)"/);
    if (match !== null && typeof match[1] === "string") {
      const modName: string = match[1];
      const directFile: string = join(pkgDir, `${modName}.aster`);
      if (existsSync(directFile)) {
        return directFile;
      }
      const lastPart: string | undefined = modName.split(".").pop();
      if (lastPart !== undefined) {
        const lastFile: string = join(pkgDir, `${lastPart}.aster`);
        if (existsSync(lastFile)) {
          return lastFile;
        }
      }
    }
  }
  const defaultFile: string = join(pkgDir, `${pkgName}.aster`);
  if (existsSync(defaultFile)) {
    return defaultFile;
  }
  if (existsSync(pkgDir)) {
    const files: string[] = readdirSync(pkgDir);
    const asterFile: string | undefined = files.find((f: string) => f.endsWith(".aster"));
    if (asterFile !== undefined) {
      return join(pkgDir, asterFile);
    }
  }
  const absent: string | null = null;
  return absent;
}

/**
 * Coerce an `unknown` JSON value to a `string`, defaulting to `fallback`
 * when the value is not a string. Avoids the `no-base-to-string` lint
 * error by explicitly narrowing the type with `typeof`.
 *
 * @param v        - The unknown JSON value.
 * @param fallback - The fallback string when `v` is not a string.
 * @returns The coerced string.
 */
function coerceString(v: unknown, fallback: string): string {
  if (typeof v === "string") {
    return v;
  }
  return fallback;
}

/**
 * Coerce an `unknown` JSON value to a `number`, defaulting to `fallback`
 * when the value is not a finite number.
 *
 * @param v        - The unknown JSON value.
 * @param fallback - The fallback number when `v` is not a finite number.
 * @returns The coerced number.
 */
function coerceNumber(v: unknown, fallback: number): number {
  if (typeof v === "number" && Number.isFinite(v)) {
    return v;
  }
  return fallback;
}

/**
 * Coerce an `unknown` JSON value to a `string | null`, returning `null`
 * when the value is `null` or `undefined`, and otherwise returning the
 * string form (when `v` is a string) or `null` (when `v` is any other
 * type, since the diagnostic file field is always either a string or
 * null in the CLI's JSON output).
 *
 * @param v - The unknown JSON value.
 * @returns The coerced `string | null`.
 */
function coerceNullableString(v: unknown): string | null {
  if (v === null || v === undefined) {
    const absent: string | null = null;
    return absent;
  }
  if (typeof v === "string") {
    return v;
  }
  const absent: string | null = null;
  return absent;
}

/**
 * Spawn the `asterc` CLI as an external process and collect its
 * `stdout`, `stderr`, and exit code.
 *
 * @param target    - The CLI target path (the `main.aster` file).
 * @param emit      - The `--emit` mode.
 * @param outputDir - The `--output` directory (for `--emit c`).
 * @returns A promise resolving to the captured process output.
 */
function spawnCli(
  target: string,
  emit: StudioEmitMode,
  outputDir: string,
): Promise<{ stdout: string; stderr: string; exitCode: number }> {
  return new Promise((resolveFn, rejectFn) => {
    const args: readonly string[] = [
      CLI_PATH,
      "build",
      target,
      "--emit",
      emit,
      "--output",
      outputDir,
      "--format",
      "json",
    ];
    const child = spawn("npx", ["tsx", ...args], {
      cwd: PROJECT_ROOT,
      env: process.env,
      stdio: ["ignore", "pipe", "pipe"],
    });
    const stdoutChunks: Buffer[] = [];
    const stderrChunks: Buffer[] = [];
    child.stdout.on("data", (chunk: Buffer) => {
      stdoutChunks.push(chunk);
    });
    child.stderr.on("data", (chunk: Buffer) => {
      stderrChunks.push(chunk);
    });
    child.on("error", (err: Error) => {
      rejectFn(err);
    });
    child.on("close", (code: number | null) => {
      resolveFn({
        stdout: Buffer.concat(stdoutChunks).toString("utf8"),
        stderr: Buffer.concat(stderrChunks).toString("utf8"),
        exitCode: code ?? 0,
      });
    });
  });
}

/**
 * The shape of the parsed JSON diagnostic object emitted by the CLI on
 * `stderr` when invoked with `--format json`.
 */
interface JsonDiagnostic {
  readonly severity: string;
  readonly code: string;
  readonly message: string;
  readonly file: string | null;
  readonly line: number;
  readonly column: number;
  readonly length: number;
  readonly related: readonly {
    readonly message: string;
    readonly file: string | null;
    readonly line: number;
    readonly column: number;
  }[];
}

/**
 * The result of parsing the CLI's `--format json` `stderr` output. The
 * `ok` field discriminates between a successful parse (yielding the
 * array of diagnostics) and a parse failure (yielding the raw stderr
 * text for inclusion in a synthetic fatal diagnostic).
 */
type ParseDiagResult =
  | { readonly ok: true; readonly diagnostics: readonly JsonDiagnostic[] }
  | { readonly ok: false; readonly raw: string };

/**
 * Parse the CLI's `--format json` `stderr` output into a list of
 * {@link JsonDiagnostic} objects.
 *
 * @param stderr - The raw stderr string.
 * @returns The parsed diagnostics, or the raw stderr text on failure.
 */
function parseDiagnosticsJson(stderr: string): ParseDiagResult {
  const trimmed: string = stderr.trim();
  if (trimmed.length === 0) {
    return { ok: true, diagnostics: [] };
  }
  try {
    const parsed: unknown = JSON.parse(trimmed);
    if (!Array.isArray(parsed)) {
      return { ok: false, raw: trimmed };
    }
    const out: JsonDiagnostic[] = [];
    for (const entry of parsed) {
      const e: Record<string, unknown> = entry as Record<string, unknown>;
      const related: {
        message: string;
        file: string | null;
        line: number;
        column: number;
      }[] = [];
      const relatedRaw: unknown = e["related"];
      if (Array.isArray(relatedRaw)) {
        for (const r of relatedRaw) {
          const rr: Record<string, unknown> = r as Record<string, unknown>;
          related.push({
            message: coerceString(rr["message"], ""),
            file: coerceNullableString(rr["file"]),
            line: coerceNumber(rr["line"], 0),
            column: coerceNumber(rr["column"], 0),
          });
        }
      }
      out.push({
        severity: coerceString(e["severity"], "error"),
        code: coerceString(e["code"], "E0000"),
        message: coerceString(e["message"], ""),
        file: coerceNullableString(e["file"]),
        line: coerceNumber(e["line"], 0),
        column: coerceNumber(e["column"], 0),
        length: coerceNumber(e["length"], 0),
        related,
      });
    }
    return { ok: true, diagnostics: out };
  } catch {
    return { ok: false, raw: trimmed };
  }
}

/**
 * Parse the CLI's `--format json` `stderr` output into a list of
 * {@link StudioDiagnostic} objects, always returning a non-empty list
 * on parse failure (with a single synthetic `fatal` diagnostic).
 *
 * @param stderr - The raw stderr string.
 * @returns The parsed diagnostics.
 */
function parseDiagnostics(stderr: string): readonly StudioDiagnostic[] {
  const result: ParseDiagResult = parseDiagnosticsJson(stderr);
  if (result.ok) {
    return result.diagnostics;
  }
  return [
    {
      severity: "fatal",
      code: "E0000",
      message: `Failed to parse CLI diagnostics as JSON: ${result.raw}`,
      file: null,
      line: 0,
      column: 0,
      length: 0,
      related: [],
    },
  ];
}

/**
 * Read all generated C source files from the build directory.
 *
 * @param buildDir - The `--output` directory.
 * @returns A map of file name to file contents.
 */
async function readCFiles(buildDir: string): Promise<ReadonlyRecord<string, string>> {
  const out: Record<string, string> = {};
  if (!existsSync(buildDir)) {
    return out;
  }
  const entries: string[] = await readdir(buildDir);
  for (const entry of entries) {
    if (!entry.endsWith(".c") && !entry.endsWith(".h")) {
      continue;
    }
    const fullPath: string = join(buildDir, entry);
    const st: ReturnType<typeof statSync> = statSync(fullPath);
    if (!st.isFile()) {
      continue;
    }
    const content: string = await readFile(fullPath, { encoding: "utf8" });
    out[entry] = content;
  }
  return out;
}

/**
 * The result of parsing the CLI's `--emit ast-json` or `--emit ir-json`
 * `stdout` output. The `ok` field discriminates between a successful
 * parse (yielding the structured JSON value) and a parse failure
 * (yielding the raw stdout text).
 */
type ParseJsonResult =
  { readonly ok: true; readonly value: unknown } | { readonly ok: false; readonly raw: string };

/**
 * Parse the CLI's `--emit ast-json` or `--emit ir-json` `stdout` output
 * into a structured JSON object.
 *
 * @param stdout - The raw stdout string.
 * @returns The parse result (discriminated by `ok`).
 */
function parseJsonOutput(stdout: string): ParseJsonResult {
  const trimmed: string = stdout.trim();
  if (trimmed.length === 0) {
    return { ok: false, raw: "" };
  }
  try {
    return { ok: true, value: JSON.parse(trimmed) };
  } catch (e) {
    const msg: string = e instanceof Error ? e.message : String(e);
    return { ok: false, raw: `parse error: ${msg}; input was: ${trimmed.slice(0, 200)}` };
  }
}

/**
 * Handle `POST /api/compile`.
 *
 * @param req - The Express request.
 * @param res - The Express response.
 */
async function handleCompile(req: Request, res: Response): Promise<void> {
  const body: CompileRequest = req.body as CompileRequest;
  if (typeof body.source !== "string" || body.source.length === 0) {
    res.status(400).json({
      ok: false,
      error: "Request body must contain non-empty `source` string.",
    });
    return;
  }
  const emit: StudioEmitMode =
    body.emit === "ast-json" || body.emit === "ir-json" ? body.emit : "c";
  const startedAt: number = Date.now();
  const requestId: string = randomUUID();
  const workspaceDir: string = await mkdtemp(
    join(tmpdir(), `aster-studio-${requestId.slice(0, 8)}-`),
  );
  try {
    const buildDir: string = join(workspaceDir, "build");
    let targetManifestOrAster: string;

    const pkgName: string | undefined =
      typeof body.packageName === "string" && body.packageName.length > 0
        ? body.packageName
        : undefined;

    if (pkgName !== undefined && KNOWN_PACKAGES.includes(pkgName)) {
      const srcPkgDir: string = join(LIBASTER_TEST_DIR, pkgName);
      const entries: string[] = await readdir(srcPkgDir);
      for (const entry of entries) {
        const srcPath: string = join(srcPkgDir, entry);
        const destPath: string = join(workspaceDir, entry);
        const st: ReturnType<typeof statSync> = statSync(srcPath);
        if (st.isFile()) {
          await copyFile(srcPath, destPath);
        }
      }
      const mainFile: string =
        getPackageMainFile(workspaceDir, pkgName) ?? join(workspaceDir, `${pkgName}.aster`);
      await writeFile(mainFile, body.source, { encoding: "utf8" });
      targetManifestOrAster = join(workspaceDir, "package.manifest");
    } else {
      // Determine declared module name from source, defaulting to "main".
      const modMatch: RegExpMatchArray | null = body.source.match(/^\s*module\s+([a-zA-Z0-9_.]+)/m);
      const modName: string =
        modMatch !== null && typeof modMatch[1] === "string" ? modMatch[1] : "main";
      const modBaseName: string = modName.split(".").pop() ?? "main";
      const sourceFileName: string = `${modBaseName}.aster`;
      const sourceFilePath: string = join(workspaceDir, sourceFileName);
      await writeFile(sourceFilePath, body.source, { encoding: "utf8" });

      // Generate package manifest with core and std dependencies. The
      // identity hashes are read from the packages' canonical manifests;
      // a missing or hash-less manifest fails the request
      // loudly rather than pinning a stale value.
      const coreHash: Result<string, string> = readPackageIdentityHash("core");
      if (!coreHash.ok) {
        res.status(500).json({
          ok: false,
          error: `Studio server error: ${coreHash.error}`,
        });
        return;
      }
      const stdHash: Result<string, string> = readPackageIdentityHash("std");
      if (!stdHash.ok) {
        res.status(500).json({
          ok: false,
          error: `Studio server error: ${stdHash.error}`,
        });
        return;
      }
      const manifestContent: string = JSON.stringify(
        {
          name: "studio_app",
          version: "1.0.0",
          target: "executable",
          modules: [modName],
          dependencies: {
            core: {
              version: "^1.0.0",
              hash: coreHash.value,
            },
            std: {
              version: "^1.0.0",
              hash: stdHash.value,
            },
          },
          meta_capabilities: {
            read_env: false,
            filesystem: false,
            network: false,
          },
        },
        null,
        2,
      );
      await writeFile(join(workspaceDir, "package.manifest"), manifestContent, {
        encoding: "utf8",
      });
      targetManifestOrAster = join(workspaceDir, "package.manifest");
    }

    const result = await spawnCli(targetManifestOrAster, emit, buildDir);
    const diagnostics: readonly StudioDiagnostic[] = parseDiagnostics(result.stderr);
    const cFiles: ReadonlyRecord<string, string> = emit === "c" ? await readCFiles(buildDir) : {};
    const astResult: ParseJsonResult | null =
      emit === "ast-json" ? parseJsonOutput(result.stdout) : null;
    const irResult: ParseJsonResult | null =
      emit === "ir-json" ? parseJsonOutput(result.stdout) : null;
    const astJson: unknown = astResult !== null && astResult.ok ? astResult.value : null;
    const irJson: unknown = irResult !== null && irResult.ok ? irResult.value : null;
    const hasErrors: boolean = diagnostics.some(
      (d) => d.severity === "error" || d.severity === "fatal",
    );
    const response: CompileResponse = {
      ok: !hasErrors,
      emit,
      exitCode: result.exitCode,
      diagnostics,
      cFiles,
      astJson,
      irJson,
      durationMs: Date.now() - startedAt,
      workspaceDir,
    };
    res.json(response);
  } catch (e) {
    const msg: string = e instanceof Error ? e.message : String(e);
    res.status(500).json({
      ok: false,
      error: `Studio server error: ${msg}`,
    });
  } finally {
    // Best-effort cleanup of the ephemeral workspace. Any error here
    // is logged to stderr but does not affect the response (which has
    // already been sent). The OS will reap /tmp eventually if cleanup
    // fails.
    try {
      await rm(workspaceDir, { recursive: true, force: true });
    } catch (cleanupErr) {
      const cleanupMsg: string =
        cleanupErr instanceof Error ? cleanupErr.message : String(cleanupErr);
      process.stderr.write(`[studio] workspace cleanup failed: ${cleanupMsg}\n`);
    }
  }
}

/**
 * Handle `GET /api/packages`.
 *
 * @param _req - The Express request (unused).
 * @param res  - The Express response.
 */
function handlePackages(_req: Request, res: Response): void {
  const entries: PackageEntry[] = [];
  for (const name of KNOWN_PACKAGES) {
    const pkgDir: string = join(LIBASTER_TEST_DIR, name);
    if (!existsSync(pkgDir)) {
      continue;
    }
    const mainFile: string | null = getPackageMainFile(pkgDir, name);
    if (mainFile === null) {
      continue;
    }
    entries.push({
      name,
      path: pkgDir,
      mainFile,
      isGoodCode: name !== "comprehensive_bad_code",
    });
  }
  res.json({ packages: entries });
}

/**
 * Handle `GET /api/packages/:pkg`.
 *
 * @param req - The Express request.
 * @param res - The Express response.
 */
function handlePackageSource(req: Request, res: Response): void {
  const pkgRaw: string | string[] = req.params["pkg"] ?? "";
  const pkg: string = typeof pkgRaw === "string" ? pkgRaw : (pkgRaw[0] ?? "");
  if (!KNOWN_PACKAGES.includes(pkg)) {
    res.status(404).json({
      ok: false,
      error: `Unknown package: ${pkg}`,
    });
    return;
  }
  const pkgDir: string = join(LIBASTER_TEST_DIR, pkg);
  const mainFile: string | null = getPackageMainFile(pkgDir, pkg);
  if (mainFile === null || !existsSync(mainFile)) {
    res.status(404).json({
      ok: false,
      error: `Package main file not found in: ${pkgDir}`,
    });
    return;
  }
  const content: string = readFileSync(mainFile, { encoding: "utf8" });
  res.json({ name: pkg, source: content });
}

/**
 * The list of library packages that have prebuilt AMU cache files.
 * These are the dependency packages (`core`, `std`, `external_a`,
 * `external_b`) whose `.amu` files are generated during `--emit amu`
 * and can be inspected via the AMU dump endpoint.
 */
const LIBRARY_PACKAGES: readonly string[] = ["core", "std", "external_a", "external_b"];

/**
 * The absolute path to the library packages root (`src/libaster/`).
 */
const LIBASTER_DIR: string = join(PROJECT_ROOT, "src", "libaster");

/**
 * The absolute path to the AMU cache root used by the studio for
 * on-demand AMU generation. Separated from the project's main
 * `.aster-cache` so studio dumps don't interfere with test runs.
 */
const STUDIO_AMU_CACHE: string = join(tmpdir(), "aster-studio-amu");

/**
 * Spawn the `asterc` CLI with the given arguments and capture
 * stdout/stderr/exitCode. Used by the AMU dump and mono-JSON endpoints.
 *
 * @param args - The CLI arguments (after `build`/`dump`).
 * @returns The captured stdout, stderr, and exit code.
 */
function spawnCliRaw(
  args: readonly string[],
): Promise<{ stdout: string; stderr: string; exitCode: number }> {
  return new Promise((resolveFn, rejectFn) => {
    const child = spawn("npx", ["tsx", CLI_PATH, ...args], {
      cwd: PROJECT_ROOT,
      env: process.env,
      stdio: ["ignore", "pipe", "pipe"],
    });
    const stdoutChunks: Buffer[] = [];
    const stderrChunks: Buffer[] = [];
    child.stdout.on("data", (chunk: Buffer) => {
      stdoutChunks.push(chunk);
    });
    child.stderr.on("data", (chunk: Buffer) => {
      stderrChunks.push(chunk);
    });
    child.on("error", (err: Error) => {
      rejectFn(err);
    });
    child.on("close", (code: number | null) => {
      resolveFn({
        stdout: Buffer.concat(stdoutChunks).toString("utf8"),
        stderr: Buffer.concat(stderrChunks).toString("utf8"),
        exitCode: code ?? 0,
      });
    });
  });
}

/**
 * Locate or generate the `.amu` file for a library package.
 *
 * If the package's AMU already exists in the studio cache, return its
 * path directly. Otherwise, spawn `asterc build --emit amu` to generate
 * it into the studio cache, then return the path.
 *
 * @param pkgName - The library package name (e.g. `"core"`).
 * @returns The absolute path to the `.amu` file, or `null` on failure.
 */
async function ensureAmuForPackage(pkgName: string): Promise<{ path: string } | { error: string }> {
  const pkgDir: string =
    pkgName === "core" || pkgName === "std"
      ? join(LIBASTER_DIR, pkgName)
      : join(LIBASTER_DIR, "external", pkgName);
  const manifest: string = join(pkgDir, "package.manifest");
  if (!existsSync(manifest)) {
    return { error: `Package manifest not found: ${manifest}` };
  }
  // Generate AMU into the studio cache.
  const cacheRoot: string = STUDIO_AMU_CACHE;
  const result = await spawnCliRaw([
    "build",
    manifest,
    "--emit",
    "amu",
    "--amu-cache-root",
    cacheRoot,
  ]);
  if (result.exitCode !== 0) {
    return {
      error: `AMU generation failed (exit ${result.exitCode}): ${result.stderr.slice(0, 500)}`,
    };
  }
  // Find the generated .amu file in the cache.
  const cacheDir: string = join(cacheRoot);
  if (!existsSync(cacheDir)) {
    return { error: `AMU cache directory not found: ${cacheDir}` };
  }
  const entries: string[] = [];
  const subdirs: string[] = await readdir(cacheDir).catch((): string[] => []);
  for (const sub of subdirs) {
    const amuFile: string = join(cacheDir, sub, "module.amu");
    if (existsSync(amuFile)) {
      entries.push(amuFile);
    }
  }
  if (entries.length === 0) {
    return { error: "No .amu file found in cache after generation" };
  }
  // Return the most recently modified .amu (the one we just generated).
  let newest: string = entries[0]!;
  let newestMtime: number = statSync(newest).mtimeMs;
  for (const f of entries) {
    const m: number = statSync(f).mtimeMs;
    if (m > newestMtime) {
      newest = f;
      newestMtime = m;
    }
  }
  return { path: newest };
}

/**
 * The response payload for `GET /api/amu-dump/:pkg`.
 */
export interface AmuDumpResponse {
  /** Whether the dump succeeded. */
  readonly ok: boolean;
  /** The package name that was dumped. */
  readonly package: string;
  /** The human-readable AMU dump text (Section 0–6). */
  readonly dump: string;
  /** The absolute path to the `.amu` file that was dumped. */
  readonly amuPath: string;
  /** Wall-clock duration in milliseconds. */
  readonly durationMs: number;
  /** Error message (when `ok` is false). */
  readonly error?: string;
}

/**
 * Handle `GET /api/amu-dump/:pkg`.
 *
 * Generates (if needed) and dumps the AMU file for a library package
 * (`core`, `std`, `external_a`, `external_b`). The dump text includes
 * all six AMU sections: header, strings, dependencies, foreign symbols,
 * exports, conformances, query edges, and unresolved Section 5 MIR.
 *
 * @param req - The Express request.
 * @param res  - The Express response.
 */
async function handleAmuDump(req: Request, res: Response): Promise<void> {
  const pkgRaw: string | string[] = req.params["pkg"] ?? "";
  const pkg: string = typeof pkgRaw === "string" ? pkgRaw : (pkgRaw[0] ?? "");
  if (!LIBRARY_PACKAGES.includes(pkg)) {
    res.status(404).json({
      ok: false,
      error: `Unknown library package: ${pkg}. Available: ${LIBRARY_PACKAGES.join(", ")}`,
    });
    return;
  }
  const startedAt: number = Date.now();
  const amuResult = await ensureAmuForPackage(pkg);
  if (!("path" in amuResult)) {
    res.json({
      ok: false,
      package: pkg,
      dump: "",
      amuPath: "",
      durationMs: Date.now() - startedAt,
      error: amuResult.error,
    });
    return;
  }
  const dumpResult = await spawnCliRaw(["dump", amuResult.path]);
  res.json({
    ok: dumpResult.exitCode === 0,
    package: pkg,
    dump: dumpResult.stdout,
    amuPath: amuResult.path,
    durationMs: Date.now() - startedAt,
    error: dumpResult.exitCode !== 0 ? dumpResult.stderr.slice(0, 500) : undefined,
  });
}

/**
 * The response payload for `GET /api/library-packages`.
 */
export interface LibraryPackagesResponse {
  /** The list of library packages with AMU dump support. */
  readonly packages: readonly { readonly name: string; readonly description: string }[];
}

/**
 * Handle `GET /api/library-packages`.
 *
 * Returns the list of library packages that support AMU dump inspection.
 *
 * @param _req - The Express request (unused).
 * @param res  - The Express response.
 */
function handleLibraryPackages(_req: Request, res: Response): void {
  const descriptions: ReadonlyRecord<string, string> = {
    core: "Core runtime: Text, Span, Maybe, Task, MutBypass, intrinsics, meta AST",
    std: "Standard library: Display, Writer, Reader, String, File, Mutex, Heap, Counted",
    external_a: "External dependency package A (cross-package conformance tests)",
    external_b: "External dependency package B (cross-package conformance tests)",
  };
  const packages = LIBRARY_PACKAGES.map((name) => ({
    name,
    description: descriptions[name] ?? "",
  }));
  res.json({ packages });
}

/**
 * The response payload for `GET /api/stats`.
 */
export interface StatsResponse {
  /** Whether the stats collection succeeded. */
  readonly ok: boolean;
  /** Test package count. */
  readonly testPackageCount: number;
  /** Library package count. */
  readonly libraryPackageCount: number;
  /** The list of test packages with metadata. */
  readonly testPackages: readonly {
    readonly name: string;
    readonly isGoodCode: boolean;
    readonly sourceBytes: number;
    readonly sourceLines: number;
  }[];
  /** The list of library packages. */
  readonly libraryPackages: readonly { readonly name: string; readonly description: string }[];
  /** Compiler source file count. */
  readonly compilerFileCount: number;
  /** Compiler source total lines. */
  readonly compilerTotalLines: number;
  /** The AMU format version. */
  readonly amuVersion: number;
}

/**
 * Handle `GET /api/stats`.
 *
 * Returns aggregate project statistics: test package count, library
 * package count, compiler source file count and total lines, and AMU
 * format version. Used by the Studio's Stats Dashboard view.
 *
 * The handler is synchronous because all filesystem access uses the
 * blocking `*Sync` APIs from `node:fs`; the Express router invokes it
 * without `await`.
 *
 * @param _req - The Express request (unused).
 * @param res  - The Express response.
 */
function handleStats(_req: Request, res: Response): void {
  const testPackages: {
    name: string;
    isGoodCode: boolean;
    sourceBytes: number;
    sourceLines: number;
  }[] = [];
  for (const name of KNOWN_PACKAGES) {
    const mainFile: string = join(LIBASTER_TEST_DIR, name, `${name}.aster`);
    if (!existsSync(mainFile)) {
      continue;
    }
    const content: string = readFileSync(mainFile, { encoding: "utf8" });
    testPackages.push({
      name,
      isGoodCode: name !== "comprehensive_bad_code",
      sourceBytes: Buffer.byteLength(content, "utf8"),
      sourceLines: content.split("\n").length,
    });
  }
  const libraryPkgs: { name: string; description: string }[] = LIBRARY_PACKAGES.map(
    (name): { name: string; description: string } => ({
      name,
      description:
        name === "core"
          ? "Core runtime: Text, Span, Maybe, Task, MutBypass, intrinsics, meta AST"
          : name === "std"
            ? "Standard library: Display, Writer, Reader, String, File, Mutex, Heap, Counted"
            : name === "external_a"
              ? "External dependency package A (cross-package conformance tests)"
              : "External dependency package B (cross-package conformance tests)",
    }),
  );
  // Count compiler source files and total lines.
  const compilerDir: string = join(PROJECT_ROOT, "src", "compiler");
  let compilerFileCount: number = 0;
  let compilerTotalLines: number = 0;
  try {
    const walk = (dir: string): void => {
      const entries: string[] = [];
      try {
        const list: string[] = [];
        for (const e of readdirSync(dir)) {
          list.push(e);
        }
        entries.push(...list);
      } catch {
        return;
      }
      for (const entry of entries) {
        const full: string = join(dir, entry);
        let isDir: boolean;
        try {
          isDir = statSync(full).isDirectory();
        } catch (statErr) {
          const statMsg: string = statErr instanceof Error ? statErr.message : String(statErr);
          process.stderr.write(`[studio] stat failed for ${full}: ${statMsg}\n`);
          continue;
        }
        if (isDir) {
          walk(full);
          continue;
        }
        if (entry.endsWith(".ts")) {
          compilerFileCount += 1;
          try {
            const content: string = readFileSync(full, { encoding: "utf8" });
            compilerTotalLines += content.split("\n").length;
          } catch (readErr) {
            const readMsg: string = readErr instanceof Error ? readErr.message : String(readErr);
            process.stderr.write(`[studio] failed to read compiler source ${full}: ${readMsg}\n`);
          }
        }
      }
    };
    walk(compilerDir);
  } catch (walkErr) {
    const walkMsg: string = walkErr instanceof Error ? walkErr.message : String(walkErr);
    process.stderr.write(`[studio] compiler stats walk failed for ${compilerDir}: ${walkMsg}\n`);
  }
  res.json({
    ok: true,
    testPackageCount: testPackages.length,
    libraryPackageCount: libraryPkgs.length,
    testPackages,
    libraryPackages: libraryPkgs,
    compilerFileCount,
    compilerTotalLines,
    amuVersion: 2,
  });
}

/**
 * The path to the built UI static assets directory (`dist/ui`).
 */
const UI_DIST_DIR: string = join(PROJECT_ROOT, "dist", "ui");

/**
 * Construct and configure the Express application.
 *
 * @returns The configured Express `app`.
 */
export function createStudioApp(): express.Express {
  const app: express.Express = express();
  app.use(express.json({ limit: "5mb" }));
  app.get("/api/health", (_req: Request, res: Response) => {
    res.json({ ok: true });
  });
  app.post("/api/compile", handleCompile);
  app.get("/api/packages", handlePackages);
  app.get("/api/packages/:pkg", handlePackageSource);
  app.get("/api/library-packages", handleLibraryPackages);
  app.get("/api/amu-dump/:pkg", handleAmuDump);
  app.get("/api/stats", handleStats);

  // Serve static UI bundle if present (production / post-build mode).
  if (existsSync(UI_DIST_DIR)) {
    app.use(express.static(UI_DIST_DIR));
    app.get("*", (req: Request, res: Response, next) => {
      if (req.path.startsWith("/api/")) {
        next();
        return;
      }
      res.sendFile(join(UI_DIST_DIR, "index.html"));
    });
  }

  return app;
}

/**
 * The default port the Studio server listens on. Matches the Vite
 * proxy target in `vite.config.ts` (`127.0.0.1:3001`).
 */
const DEFAULT_PORT: number = 3001;

/**
 * The Studio server entry point. Constructs the Express app and
 * listens on the configured port.
 *
 * Only invoked when run as a top-level script (`tsx src/server/StudioServer.ts`),
 * not when imported as a module (e.g. by tests).
 */
if (import.meta.url === `file://${process.argv[1]}`) {
  const port: number = Number(process.env["STUDIO_PORT"] ?? DEFAULT_PORT);
  const app: express.Express = createStudioApp();
  app.listen(port, "127.0.0.1", () => {
    process.stdout.write(
      `[studio] Aster Transpiler Studio server listening on http://127.0.0.1:${port}\n`,
    );
  });
}
