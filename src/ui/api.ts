/**
 * @file api.ts
 * @module aster.studio.ui.api
 *
 * Client-side API contract for the Aster Transpiler Studio.
 *
 * These types mirror the {@link CompileResponse} and related types
 * exported from `src/server/StudioServer.ts`. The UI does NOT import
 * from the server module (that would violate the §21.1 airgap by
 * pulling the server's TypeScript types into the browser bundle);
 * instead, the types are redeclared here as the canonical UI-side
 * contract.
 *
 * The fetch helpers wrap the HTTP calls to the Express backend and
 * return {@link ApiResult} rather than throwing. The UI's call sites
 * inspect the `ok` field to dispatch between the success value and
 * the error message.
 */

/**
 * The supported `--emit` modes for the Studio compile endpoint.
 */
export type StudioEmitMode = "c" | "ast-json" | "ir-json";

/**
 * The request body for `POST /api/compile`.
 */
export interface CompileRequest {
  /** The Aster source code to compile. */
  readonly source: string;
  /** The emit mode; defaults to `"c"`. */
  readonly emit?: StudioEmitMode;
}

/**
 * A single diagnostic emitted by the CLI.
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
 * The response payload for `POST /api/compile`.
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
  readonly cFiles: Record<string, string>;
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
 * A prewritten test package entry returned by `GET /api/packages`.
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
 * The response payload for `GET /api/packages`.
 */
export interface PackagesResponse {
  readonly packages: readonly PackageEntry[];
}

/**
 * The response payload for `GET /api/packages/:pkg`.
 */
export interface PackageSourceResponse {
  readonly name: string;
  readonly source: string;
}

/**
 * The discriminated union returned by all UI fetch helpers. The `ok`
 * field discriminates between a successful response (yielding the
 * typed `value`) and a failure (yielding the error `message`).
 *
 * The UI's call sites pattern-match on `ok` rather than catching
 * exceptions, mirroring the compiler's own `Result<T, E>` convention
 * (Master Plan §3.3).
 */
export type ApiResult<T> =
  { readonly ok: true; readonly value: T } | { readonly ok: false; readonly message: string };

/**
 * Format an HTTP failure as a human-readable error message.
 *
 * @param status - The HTTP status code.
 * @param body   - The response body text.
 * @returns The formatted error message.
 */
function formatHttpError(status: number, body: string): string {
  return `HTTP ${status}: ${body.slice(0, 500)}`;
}

/**
 * Compile a single Aster source file by invoking the `POST /api/compile`
 * endpoint on the Studio server.
 *
 * @param source - The Aster source code to compile.
 * @param emit   - The emit mode.
 * @returns The {@link ApiResult} of {@link CompileResponse}.
 */
export async function compileSource(
  source: string,
  emit: StudioEmitMode,
): Promise<ApiResult<CompileResponse>> {
  const req: CompileRequest = { source, emit };
  let resp: Response;
  try {
    resp = await fetch("/api/compile", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify(req),
    });
  } catch (e) {
    const msg: string = e instanceof Error ? e.message : String(e);
    return { ok: false, message: `Compile request failed: ${msg}` };
  }
  if (!resp.ok) {
    const text: string = await resp.text();
    return { ok: false, message: formatHttpError(resp.status, text) };
  }
  const data: unknown = await resp.json();
  return { ok: true, value: data as CompileResponse };
}

/**
 * List the prewritten test packages by invoking the `GET /api/packages`
 * endpoint on the Studio server.
 *
 * @returns The {@link ApiResult} of {@link PackagesResponse}.
 */
export async function listPackages(): Promise<ApiResult<PackagesResponse>> {
  let resp: Response;
  try {
    resp = await fetch("/api/packages", { method: "GET" });
  } catch (e) {
    const msg: string = e instanceof Error ? e.message : String(e);
    return { ok: false, message: `List packages failed: ${msg}` };
  }
  if (!resp.ok) {
    const text: string = await resp.text();
    return { ok: false, message: formatHttpError(resp.status, text) };
  }
  const data: unknown = await resp.json();
  return { ok: true, value: data as PackagesResponse };
}

/**
 * Fetch the source code of a named prewritten test package by invoking
 * the `GET /api/packages/:pkg` endpoint on the Studio server.
 *
 * @param pkg - The package directory name.
 * @returns The {@link ApiResult} of {@link PackageSourceResponse}.
 */
export async function fetchPackageSource(pkg: string): Promise<ApiResult<PackageSourceResponse>> {
  let resp: Response;
  try {
    resp = await fetch(`/api/packages/${encodeURIComponent(pkg)}`, {
      method: "GET",
    });
  } catch (e) {
    const msg: string = e instanceof Error ? e.message : String(e);
    return { ok: false, message: `Fetch package source failed: ${msg}` };
  }
  if (!resp.ok) {
    const text: string = await resp.text();
    return { ok: false, message: formatHttpError(resp.status, text) };
  }
  const data: unknown = await resp.json();
  return { ok: true, value: data as PackageSourceResponse };
}
