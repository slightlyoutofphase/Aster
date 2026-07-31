/**
 * @file DiagnosticList.tsx
 * @module aster.studio.ui.components.diagnostic_list
 *
 * Renders the list of diagnostics returned by the Studio server.
 *
 * Each diagnostic is rendered as a row with the severity color, the
 * diagnostic code, the file:line:column location, and the message.
 * Related spans (notes / help) are rendered as indented sub-rows.
 */

import type { StudioDiagnostic } from "../api";

/**
 * The props for the {@link DiagnosticList} component.
 */
export interface DiagnosticListProps {
  /** The diagnostics to render (may be empty). */
  readonly diagnostics: readonly StudioDiagnostic[];
}

/**
 * Map a diagnostic severity to a Tailwind text color class.
 *
 * @param severity - The severity string.
 * @returns The Tailwind text color class.
 */
function severityColor(severity: string): string {
  if (severity === "error" || severity === "fatal") {
    return "text-red-400";
  }
  if (severity === "warning") {
    return "text-amber-400";
  }
  return "text-zinc-400";
}

/**
 * Map a diagnostic severity to a Tailwind background chip class.
 *
 * @param severity - The severity string.
 * @returns The Tailwind background chip class.
 */
function severityChipBg(severity: string): string {
  if (severity === "error" || severity === "fatal") {
    return "bg-red-500/15 text-red-300 border-red-500/40";
  }
  if (severity === "warning") {
    return "bg-amber-500/15 text-amber-300 border-amber-500/40";
  }
  return "bg-zinc-500/15 text-zinc-300 border-zinc-500/40";
}

/**
 * Format a diagnostic location as `file:line:column`, omitting the file
 * when it is `null`.
 *
 * @param d - The diagnostic.
 * @returns The formatted location string.
 */
function formatLocation(d: StudioDiagnostic): string {
  const file: string = d.file === null ? "<synthetic>" : d.file;
  return `${file}:${d.line}:${d.column}`;
}

/**
 * Render a single diagnostic as a row with related spans.
 *
 * @param d     - The diagnostic.
 * @param index - The diagnostic's index in the list (for React keys).
 * @returns The rendered diagnostic row.
 */
function renderDiagnostic(d: StudioDiagnostic, index: number): React.ReactNode {
  return (
    <li key={`diag-${index}`} className="border-b border-zinc-800 px-3 py-2 last:border-b-0">
      <div className="flex items-start gap-2">
        <span
          className={`inline-flex shrink-0 items-center rounded border px-1.5 py-0.5 text-[10px] font-bold uppercase tracking-wider ${severityChipBg(d.severity)}`}>
          {d.severity}
        </span>
        <span className={`shrink-0 font-mono text-xs ${severityColor(d.severity)}`}>{d.code}</span>
        <span className="shrink-0 font-mono text-xs text-zinc-500">{formatLocation(d)}</span>
        <span className="flex-1 text-sm text-zinc-200">{d.message}</span>
      </div>
      {d.related.length > 0 && (
        <ul className="ml-8 mt-1 space-y-0.5 border-l border-zinc-700 pl-3">
          {d.related.map((r, ri) => (
            <li key={`rel-${index}-${ri}`} className="text-xs text-zinc-400">
              <span className="font-mono text-zinc-500">
                {r.file === null ? "<synthetic>" : r.file}:{r.line}:{r.column}
              </span>
              {" — "}
              {r.message}
            </li>
          ))}
        </ul>
      )}
    </li>
  );
}

/**
 * The {@link DiagnosticList} component: renders a list of diagnostics.
 *
 * @param props - The component props.
 * @returns The rendered list.
 */
export function DiagnosticList(props: DiagnosticListProps): React.ReactNode {
  if (props.diagnostics.length === 0) {
    return <div className="px-3 py-4 text-sm text-zinc-500">No diagnostics emitted.</div>;
  }
  return (
    <ul className="divide-y divide-zinc-800/50">
      {props.diagnostics.map((d, i) => renderDiagnostic(d, i))}
    </ul>
  );
}
