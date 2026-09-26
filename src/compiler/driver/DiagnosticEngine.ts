/**
 * @file DiagnosticEngine.ts
 * @module asterc.driver.diagnostic
 *
 * Centralized formatter and printer for errors and warnings.
 *
 * Per §6.3 of the AsterToCTranspilerImplementationMasterPlan, all diagnostics
 * are first-class values. Diagnostics are NEVER thrown as JavaScript exceptions
 * (the ESLint configuration bans `ThrowStatement` outright). Instead they are
 * collected into an array within this engine.
 *
 * Severity semantics (§6.3):
 *  - `fatal`: catastrophic systemic failures (invalid UTF-8, file I/O failure,
 *    SRI hash mismatch, Namespace Firewall breach). Emitting a `fatal`
 *    diagnostic instantly aborts execution and terminates the process.
 *  - `error`: standard semantic violations. Increments the error count and
 *    substitutes an in-memory poison placeholder. Downstream queries
 *    short-circuit. Poisoned structures NEVER reach MIR lowering and are NEVER
 *    serialized into `.amu` (the Taint Barrier, §14.10).
 *  - `warning` / `note`: informational; never abort.
 *
 * The engine also maintains a {@link TaintRegistry} mapping {@link ModuleId}s
 * that have produced `error`/`fatal` diagnostics. The Taint Barrier (§14.10)
 * consults this registry before serializing any module to `.amu`.
 *
 * The `--max-errors` flag (default 50) caps the number of error-level
 * diagnostics before the engine forces an early intra-phase halt.
 *
 * Per §6.2 of the master plan, the default is 50. The test harness
 * for the comprehensive bad-code suite uses an explicit `--max-errors`
 * override when the full diagnostic set (75 distinct diagnostics) is
 * needed.
 */

import { ModuleId } from "../common/Symbol";
import { SourceSpan, formatSpan, isSyntheticSpan } from "../common/Span";

/**
 * The severity of a {@link Diagnostic}.
 */
export type Severity = "fatal" | "error" | "warning" | "note";

/**
 * A single related-location trace attached to a diagnostic.
 *
 * Satisfies §14.5.1 "chain-reaction trace paths".
 */
export interface Trace {
  /** Human-readable explanation of this trace step. */
  readonly message: string;
  /** The source location this trace points at. */
  readonly span: SourceSpan;
}

/**
 * A structured quick-fix payload attached to a diagnostic.
 *
 * Satisfies §14.5.4 "structured quick-fix payloads".
 */
export interface QuickFix {
  /** Human-readable description of the fix. */
  readonly message: string;
  /** The replacement source text to apply. */
  readonly replacementText: string;
  /** The span the replacement should be applied to. */
  readonly span: SourceSpan;
}

/**
 * A first-class diagnostic value.
 *
 * Diagnostics are immutable records. They are collected (never thrown) by the
 * {@link DiagnosticEngine}.
 */
export interface Diagnostic {
  /** The severity. */
  readonly severity: Severity;
  /** The diagnostic code, e.g. `"E0001"`, `"W0015"`, `"F0007"`. */
  readonly code: string;
  /** The human-readable message. */
  readonly message: string;
  /** The primary source location. */
  readonly span: SourceSpan;
  /** Related-location traces (§14.5.1 chain-reaction trace paths). */
  readonly related: ReadonlyArray<Trace>;
  /** Structured quick-fix payloads (§14.5.4). */
  readonly quickfixes: ReadonlyArray<QuickFix>;
  /** The module this diagnostic originated in (for taint tracking). */
  readonly module: ModuleId | null;
}

/**
 * Construct a {@link Diagnostic}.
 *
 * @param severity   - The severity.
 * @param code       - The diagnostic code.
 * @param message    - The human-readable message.
 * @param span       - The primary source location.
 * @param module     - The originating module, or `null`.
 * @param related    - Related-location traces (defaults to none).
 * @param quickfixes - Structured quick-fixes (defaults to none).
 * @returns A new `Diagnostic`.
 */
export function makeDiagnostic(
  severity: Severity,
  code: string,
  message: string,
  span: SourceSpan,
  module: ModuleId | null,
  related: ReadonlyArray<Trace> = [],
  quickfixes: ReadonlyArray<QuickFix> = [],
): Diagnostic {
  return { severity, code, message, span, related, quickfixes, module };
}

/**
 * The result of attempting to emit a diagnostic.
 *
 * When the engine has reached `--max-errors`, `emit` returns `{ halted: true }`
 * so callers can break out of their current phase cleanly.
 */
export interface EmitResult {
  /** Whether the engine has forced an early halt due to `--max-errors`. */
  readonly halted: boolean;
  /**
   * Whether the emitted diagnostic was `fatal`, meaning the caller MUST abort
   * the entire process immediately.
   */
  readonly fatal: boolean;
}

/** A non-halting, non-fatal emission result, reused for common cases. */
const CONTINUE_RESULT: EmitResult = { halted: false, fatal: false };

/**
 * The Taint Registry.
 *
 * Per §6.3, whenever a query emits an `error` or `fatal` diagnostic, the
 * originating {@link ModuleId} (and all modules that structurally depend on
 * it) are flagged as Tainted. The Taint Barrier (§14.10) checks this registry
 * to guarantee that in-memory poison is never written to disk.
 */
export class TaintRegistry {
  /**
   * The set of source-file IDs ({@link FileId}) that produced at least one
   * non-deduplicated error-level diagnostic during this compilation.
   *
   * This is the **single source of truth** for the Taint Barrier (§14.2 /
   * §14.10). The spec mandates: "If a module generates compilation errors,
   * the query engine flags the module as 'Tainted'. Tainted modules (and
   * their dependents) are strictly prohibited from serializing their
   * poisoned in-memory AST/MIR structures to disk."
   *
   * Per Spec §14.10, the Taint Barrier checks this registry before writing
   * `.amu` files. A package is "clean" iff none of its own modules' source
   * files produced error diagnostics. This file-anchored approach is robust
   * to cross-module diagnostic attribution drift in the `Diagnostic.module`
   * field (which can mark a clean dependency as tainted when a downstream
   * caller's body-check errors are attributed to an upstream module id).
   *
   * The module-level taint set (`taintedModules`) is derived from
   * `dirtyFiles` via `propagateTaint()` — it is NOT an independent tracking
   * system. It exists solely to support the `propagateTaint()` cascade
   * that marks dependent modules as structurally poisoned.
   */
  private readonly dirtyFiles: Set<number> = new Set();
  /**
   * The set of tainted module IDs, derived from {@link dirtyFiles} via
   * {@link taint} / {@link taintDependents} calls. This set is used by
   * {@link isTainted} for the module-level taint check in
   * `CacheManager.writeAmu` (the secondary gate). The primary gate is
   * the file-level check via {@link anyFileDirty} in
   * `writeAmuCacheForPackage`.
   */
  private readonly taintedModules: Set<number> = new Set();

  /**
   * Mark a module as tainted, optionally also tainting structural dependents.
   *
   * Per §6.3 / §14.10, error- and fatal-level diagnostics poison the originating
   * module and all modules that structurally depend on it so the Taint Barrier
   * never serializes poisoned structures to `.amu`.
   *
   * Existing call sites that pass only `moduleId` continue to work unchanged.
   *
   * @param moduleId           - The module to taint.
   * @param dependentModuleIds - Optional modules that structurally depend on
   *                             `moduleId` and must also be tainted.
   */
  public taint(moduleId: ModuleId, dependentModuleIds?: readonly ModuleId[]): void {
    this.taintedModules.add(moduleId);
    if (dependentModuleIds !== undefined) {
      for (const dependent of dependentModuleIds) {
        this.taintedModules.add(dependent);
      }
    }
  }

  /**
   * Taint an origin module and all of its structural dependents (§6.3 / §14.10).
   *
   * Equivalent to {@link taint} with an explicit dependents list. Dependent
   * invalidation DAG traversal remains owned by {@link CacheManager}; this
   * method only records the resulting module IDs in the taint set.
   *
   * @param origin             - The module that produced the error/fatal.
   * @param dependentModuleIds - Modules that structurally depend on `origin`.
   */
  public taintDependents(origin: ModuleId, dependentModuleIds: readonly ModuleId[]): void {
    this.taint(origin, dependentModuleIds);
  }

  /**
   * Check whether a module is tainted.
   *
   * @param moduleId - The module to check.
   * @returns `true` iff the module (or one of its dependencies) has produced an
   *          error-level diagnostic.
   */
  public isTainted(moduleId: ModuleId): boolean {
    return this.taintedModules.has(moduleId);
  }

  /**
   * Mark a source file as having produced an error-level diagnostic.
   *
   * Called by {@link DiagnosticEngine.emit} for every non-deduplicated
   * error diagnostic. The AMU writer consults {@link isFileDirty} /
   * {@link anyFileDirty} to scope the Taint Barrier to the package being
   * written (Master Plan §14.10).
   *
   * @param fileId - The {@link FileId} of the offending source file.
   */
  public markFileDirty(fileId: number): void {
    this.dirtyFiles.add(fileId);
  }

  /**
   * Whether a source file produced any error-level diagnostic.
   *
   * @param fileId - The {@link FileId} to test.
   * @returns `true` iff at least one error diagnostic was attributed to
   *          this file's source span.
   */
  public isFileDirty(fileId: number): boolean {
    return this.dirtyFiles.has(fileId);
  }

  /**
   * Whether any of the given source files produced an error-level diagnostic.
   *
   * Used by the AMU writer to decide whether a package's own source is clean
   * (no errors) and therefore safe to serialize to `.amu` even when other
   * packages in the workspace are tainted (Master Plan §14.10).
   * An empty file list is treated as clean.
   *
   * @param fileIds - The {@link FileId}s of a package's modules' source files.
   * @returns `true` iff none of the files produced an error diagnostic.
   */
  public anyFileDirty(fileIds: readonly number[]): boolean {
    for (const fid of fileIds) {
      if (this.dirtyFiles.has(fid)) {
        return true;
      }
    }
    return false;
  }

  /**
   * Clear all taint records (used between independent compilations).
   */
  public clear(): void {
    this.taintedModules.clear();
    this.dirtyFiles.clear();
  }
}

/**
 * Normalize a warning code (or a `-Wno-` flag argument) to its
 * case-insensitive comparison key: a leading `W` is stripped and the
 * remainder lowercased, so `W0039`, `w0039`, and `0039` all normalize
 * to `"0039"` and `-Wno-0039` suppresses `W0039` diagnostics.
 *
 * @param code - A diagnostic code (`"W0039"`, `"E1001"`) or flag value.
 * @returns The normalized comparison key.
 */
function normalizeWarningCode(code: string): string {
  return code.replace(/^W/i, "").toLowerCase();
}

/**
 * The central diagnostic collection and formatting engine.
 *
 * A single instance is constructed per compilation and shared across all query
 * providers. The engine is the sole authority on whether the compiler should
 * halt (due to `fatal` or `--max-errors`).
 */
export class DiagnosticEngine {
  /** All diagnostics collected so far, in emission order. */
  private readonly diagnostics: Diagnostic[] = [];
  /** The number of error-level diagnostics emitted so far. */
  private errorCount: number = 0;
  /** Whether a fatal diagnostic has been emitted. */
  private fatalEmitted: boolean = false;
  /** The maximum number of error-level diagnostics before a forced halt. */
  private readonly maxErrors: number;
  /**
   * Whether `-Werror` was given: every `warning`-severity diagnostic is
   * escalated to `error` at emission (recorded, counted, tainted, and
   * exit-code-relevant exactly like a native error).
   */
  private readonly werror: boolean;
  /**
   * Normalized `-Wno-<warning-code>` suppressions: warning diagnostics
   * whose code matches one of these are dropped entirely (not recorded,
   * not printed, not escalated).
   */
  private readonly suppressedWarningCodes: ReadonlySet<string>;
  /** The Taint Registry. */
  private readonly taint: TaintRegistry;
  /** A resolver from {@link FileId} to a display path, for formatting. */
  private readonly fileResolver: (fileId: number) => string;
  /**
   * Deduplication set for emitted diagnostics (§6.3 Memoization of Poison).
   *
   * Tracks `(code, message, span)` fingerprints so that distinct query
   * paths visiting the same source location do not re-emit an identical
   * diagnostic. The first emission is recorded; subsequent emissions of
   * the same tuple are silently dropped.
   */
  private readonly seenKeys: Set<string> = new Set();

  /**
   * Construct a `DiagnosticEngine`.
   *
   * @param maxErrors    - The `--max-errors` cap (default 50).
   * @param fileResolver - A function mapping a {@link FileId} index to its
   *                       display path, used when formatting diagnostics.
   * @param werror       - The `-Werror` flag: escalate every `warning`
   *                       to `error` at emission (§6.2).
   * @param wno          - The `-Wno-<warning-code>` suppressions (§6.2):
   *                       warnings with a matching code are dropped. Both
   *                       the spelled code (`W0039`) and the bare digits
   *                       (`0039`) are accepted and match case-insensitively.
   */
  public constructor(
    maxErrors: number = 50,
    fileResolver: (fileId: number) => string = () => "<unknown>",
    werror: boolean = false,
    wno: readonly string[] = [],
  ) {
    this.maxErrors = maxErrors;
    this.fileResolver = fileResolver;
    this.werror = werror;
    this.suppressedWarningCodes = new Set(wno.map(normalizeWarningCode));
    this.taint = new TaintRegistry();
  }

  /**
   * The Taint Registry.
   */
  public get taintRegistry(): TaintRegistry {
    return this.taint;
  }

  /**
   * All diagnostics collected so far, in emission order.
   */
  public get all(): readonly Diagnostic[] {
    return this.diagnostics;
  }

  /**
   * The number of error-level diagnostics emitted so far.
   */
  public get errors(): number {
    return this.errorCount;
  }

  /**
   * Whether a fatal diagnostic has been emitted (process must abort).
   */
  public get fatal(): boolean {
    return this.fatalEmitted;
  }

  /**
   * Whether `--max-errors` has been reached (current phase should halt).
   */
  public get halted(): boolean {
    return this.errorCount >= this.maxErrors;
  }

  /**
   * Emit a diagnostic.
   *
   * @param d - The diagnostic to emit.
   * @param dependentModuleIds - Optional modules that structurally depend on
   *   `d.module` and must also be tainted (§6.3 / §14.10). Callers that know
   *   the import/dependency DAG (e.g. {@link QueryOrchestrator}) may supply
   *   these; otherwise use {@link TaintRegistry.taintDependents} after the fact.
   * @returns An {@link EmitResult} indicating whether the caller should halt or
   *          abort.
   */
  public emit(d: Diagnostic, dependentModuleIds?: readonly ModuleId[]): EmitResult {
    // §6.2 `-Wno-<warning-code>` / `-Werror`: warning-severity diagnostics
    // are filtered and escalated HERE, at the single emission choke point,
    // so every producer (binding W-codes, codegen advisories, …) is
    // covered and the exit code accounts for escalations uniformly.
    if (d.severity === "warning") {
      if (this.suppressedWarningCodes.has(normalizeWarningCode(d.code))) {
        // Suppressed: not recorded, not printed, not escalated.
        return CONTINUE_RESULT;
      }
      if (this.werror) {
        // Escalate BEFORE any accounting so the diagnostic is recorded,
        // capped, tainted, and exit-code-relevant exactly like a native
        // error. The original code (W####) is preserved so the output
        // still identifies which warning fired.
        d = { ...d, severity: "error" };
      }
    }
    // Fatal diagnostics are never deduped — they must abort immediately.
    if (d.severity === "fatal") {
      this.diagnostics.push(d);
      this.fatalEmitted = true;
      if (d.module !== null) {
        this.taint.taint(d.module, dependentModuleIds);
      }
      this.taint.markFileDirty(d.span.file);
      return { halted: true, fatal: true };
    }
    // §6.3 Memoization of Poison: deduplicate identical diagnostics.
    // Multiple query paths can visit the same source location and emit
    // the same (code, message, span) tuple. Only the first emission is
    // recorded; subsequent duplicates are silently dropped.
    const fingerprint: string = `${d.code}:${d.message}:${d.span.file}:${d.span.line}:${d.span.column}:${d.span.length}`;
    if (this.seenKeys.has(fingerprint)) {
      return CONTINUE_RESULT;
    }
    this.seenKeys.add(fingerprint);
    // Enforce `--max-errors` as a HARD cap on error-severity diagnostics.
    // Once the cap is reached, additional error diagnostics are dropped
    // (warnings/notes are still recorded). This prevents runaway duplicate
    // emission from flooding stderr/JSON output when a caller ignores the
    // `halted` return value — the `bad_code_full` test gate captures JSON
    // diagnostics via a bounded pipe and cannot tolerate tens of thousands
    // of duplicate error lines.
    if (d.severity === "error" && this.errorCount >= this.maxErrors) {
      return { halted: true, fatal: false };
    }
    this.diagnostics.push(d);
    if (d.module !== null) {
      // Note: "fatal" severity is already handled (and returned) at the
      // top of this method, so only "error" diagnostics reach this point
      // with error-level severity. Warnings and notes do not taint.
      if (d.severity === "error") {
        this.taint.taint(d.module, dependentModuleIds);
      }
    }
    if (d.severity === "error") {
      // Master Plan §14.10: record the offending source
      // file so the AMU writer can scope the Taint Barrier to the package
      // being written (file-anchored, robust to cross-module attribution
      // drift in the `Diagnostic.module` field).
      this.taint.markFileDirty(d.span.file);
      this.errorCount += 1;
      if (this.errorCount >= this.maxErrors) {
        return { halted: true, fatal: false };
      }
    }
    return CONTINUE_RESULT;
  }

  /**
   * Format all collected diagnostics as a human-readable string.
   *
   * Source-located diagnostics are rendered as
   * `path:line:col: code: severity: message`. Diagnostics whose span is
   * {@link isSyntheticSpan | synthetic} (no physical source location — host
   * linker failures, CLI/driver fatals, etc.) omit the location prefix and are
   * rendered as `asterc: code: severity: message`, followed by any
   * related-location traces indented beneath.
   *
   * @returns The formatted diagnostic report.
   */
  public formatAll(): string {
    const lines: string[] = [];
    for (const d of this.diagnostics) {
      if (isSyntheticSpan(d.span)) {
        lines.push(`asterc: ${d.code}: ${d.severity}: ${d.message}`);
      } else {
        const path: string = this.fileResolver(d.span.file);
        const loc: string = formatSpan(d.span, path);
        lines.push(`${loc}: ${d.code}: ${d.severity}: ${d.message}`);
      }
      for (const t of d.related) {
        if (isSyntheticSpan(t.span)) {
          lines.push(`  note: ${t.message}`);
        } else {
          const tpath: string = this.fileResolver(t.span.file);
          const tloc: string = formatSpan(t.span, tpath);
          lines.push(`  ${tloc}: note: ${t.message}`);
        }
      }
    }
    return lines.join("\n");
  }

  /**
   * Format all collected diagnostics as a JSON array (for `--format json` and
   * the Studio UI / LSP consumers, §6.2).
   *
   * Synthetic (no-location) spans serialize `file`/`line`/`column` as `null`
   * so consumers do not treat `<unknown>:0:0` as a source anchor.
   *
   * @returns A JSON string array of diagnostic objects.
   */
  public formatJson(): string {
    const arr: object[] = this.diagnostics.map((d) => {
      const synthetic: boolean = isSyntheticSpan(d.span);
      return {
        severity: d.severity,
        code: d.code,
        message: d.message,
        file: synthetic ? null : this.fileResolver(d.span.file),
        line: synthetic ? null : d.span.line,
        column: synthetic ? null : d.span.column,
        length: d.span.length,
        related: d.related.map((t) => {
          const tSynthetic: boolean = isSyntheticSpan(t.span);
          return {
            message: t.message,
            file: tSynthetic ? null : this.fileResolver(t.span.file),
            line: tSynthetic ? null : t.span.line,
            column: tSynthetic ? null : t.span.column,
          };
        }),
      };
    });
    return JSON.stringify(arr);
  }

  /**
   * Whether any error-level (or fatal) diagnostic has been emitted.
   */
  public hasErrors(): boolean {
    return this.errorCount > 0 || this.fatalEmitted;
  }

  /**
   * Return a copy of all emitted diagnostics.
   */
  public getDiagnostics(): readonly Diagnostic[] {
    return this.diagnostics;
  }
}
