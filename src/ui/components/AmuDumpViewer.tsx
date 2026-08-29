/**
 * @file AmuDumpViewer.tsx
 * @module aster.studio.ui.components.amu_dump_viewer
 *
 * Renders the AMU binary format dump for a library package.
 *
 * The AMU (Aster Module Unit) format is the serialized binary IR
 * format used for incremental compilation and source-free dependency
 * loading (Spec §§14.1–14.6.5). This component fetches the
 * human-readable dump from the Studio server's `/api/amu-dump/:pkg`
 * endpoint and renders it as a scrollable, section-navigable text
 * viewer with syntax highlighting for section headers, canonical IDs,
 * and signature metadata.
 *
 * Features:
 *  - Package selector dropdown (core, std, external_a, external_b).
 *  - Loading / error / empty states.
 *  - Section jump links (Header, Strings, Deps, Foreign, Exports,
 *    Conformances, Query Edges, Section 5 MIR).
 *  - Line-numbered monospace text with subtle syntax highlighting.
 *  - Duration display showing how long the dump took.
 */

import { useState, useEffect, useCallback, useMemo } from "react";
import {
  listLibraryPackages,
  dumpAmu,
  type LibraryPackageEntry,
  type AmuDumpResponse,
  type ApiResult,
} from "../api";

/**
 * The props for the {@link AmuDumpViewer} component.
 */
export interface AmuDumpViewerProps {
  /** Optional CSS class name appended to the root container. */
  readonly className?: string;
}

/**
 * The set of AMU sections that can be jumped to from the sidebar.
 * Each entry maps to a heading pattern in the dump text.
 */
const AMU_SECTIONS: readonly { readonly label: string; readonly heading: string }[] = [
  { label: "Header", heading: "Section 0: Header" },
  { label: "Strings", heading: "Section 1: String Pool" },
  { label: "Dependencies", heading: "Section 2: Dependencies" },
  { label: "Foreign Symbols", heading: "Foreign Symbol Table" },
  { label: "Exports", heading: "Section 3: Exports" },
  { label: "Conformances", heading: "Section 4: Conformances" },
  { label: "Query Edges", heading: "Section 6: Query Dependency" },
  { label: "Section 5 MIR", heading: "Section 5: Typed IR Blocks" },
];

/**
 * A single line of the AMU dump with its 1-based line number.
 */
interface DumpLine {
  readonly num: number;
  readonly text: string;
  /** The section index this line belongs to, or `null` if before any section. */
  readonly sectionIdx: number | null;
}

/**
 * Split the dump text into lines and tag each line with its section
 * index for highlighting and jump navigation.
 *
 * @param dump - The raw AMU dump text.
 * @returns The array of dump lines with section tags.
 */
function parseDumpLines(dump: string): DumpLine[] {
  const rawLines: string[] = dump.split("\n");
  let currentSection: number | null = null;
  return rawLines.map((text, idx): DumpLine => {
    for (let i = 0; i < AMU_SECTIONS.length; i++) {
      if (text.includes(AMU_SECTIONS[i]!.heading)) {
        currentSection = i;
        break;
      }
    }
    return { num: idx + 1, text, sectionIdx: currentSection };
  });
}

/**
 * Determine the CSS color class for a dump line based on its content.
 * Provides subtle syntax highlighting for headers, canonical IDs,
 * signature fields, and section dividers.
 *
 * @param text - The line text.
 * @returns The Tailwind text color class.
 */
function highlightLine(text: string): string {
  const trimmed: string = text.trimStart();
  if (trimmed.startsWith("--- ") && trimmed.endsWith(" ---")) {
    return "text-amber-400 font-semibold";
  }
  if (trimmed.startsWith("=== ") || trimmed.startsWith("asterc dump")) {
    return "text-sky-400 font-semibold";
  }
  if (trimmed.startsWith("canonicalId=0x")) {
    return "text-emerald-400";
  }
  if (
    trimmed.startsWith("signature:") ||
    trimmed.startsWith("selfType=") ||
    trimmed.startsWith("fields:")
  ) {
    return "text-purple-300";
  }
  if (
    trimmed.startsWith("funKind=") ||
    trimmed.startsWith("visibility=") ||
    trimmed.startsWith("intrinsic=")
  ) {
    return "text-cyan-300";
  }
  if (trimmed.startsWith("capabilities:")) {
    return "text-rose-300";
  }
  if (trimmed.startsWith("[") && trimmed.includes("]")) {
    return "text-zinc-500";
  }
  if (
    trimmed.startsWith("magic:") ||
    trimmed.startsWith("version:") ||
    trimmed.startsWith("moduleHash:") ||
    trimmed.startsWith("fileSize:")
  ) {
    return "text-yellow-300";
  }
  return "text-zinc-300";
}

/**
 * The AMU Dump Viewer component.
 *
 * @param props - The component props.
 * @returns The React element.
 */
export function AmuDumpViewer(props: AmuDumpViewerProps): React.ReactElement {
  const [packages, setPackages] = useState<readonly LibraryPackageEntry[]>([]);
  const [selectedPkg, setSelectedPkg] = useState<string>("");
  const [dump, setDump] = useState<AmuDumpResponse | null>(null);
  const [loading, setLoading] = useState<boolean>(false);
  const [error, setError] = useState<string | null>(null);
  const [pkgError, setPkgError] = useState<string | null>(null);

  useEffect(() => {
    let cancelled: boolean = false;
    void (async (): Promise<void> => {
      const result: ApiResult<{ packages: readonly LibraryPackageEntry[] }> =
        await listLibraryPackages();
      if (cancelled) {
        return;
      }
      if (result.ok) {
        setPackages(result.value.packages);
        if (result.value.packages.length > 0 && selectedPkg === "") {
          setSelectedPkg(result.value.packages[0]!.name);
        }
      } else {
        setPkgError(result.message);
      }
    })();
    return () => {
      cancelled = true;
    };
  }, [selectedPkg]);

  const fetchDump = useCallback(async (pkg: string): Promise<void> => {
    if (pkg === "") {
      return;
    }
    setLoading(true);
    setError(null);
    const result: ApiResult<AmuDumpResponse> = await dumpAmu(pkg);
    if (result.ok) {
      setDump(result.value);
      if (!result.value.ok && result.value.error) {
        setError(result.value.error);
      }
    } else {
      setDump(null);
      setError(result.message);
    }
    setLoading(false);
  }, []);

  useEffect((): void => {
    if (selectedPkg !== "") {
      void fetchDump(selectedPkg);
    }
  }, [selectedPkg, fetchDump]);

  const lines: DumpLine[] = useMemo((): DumpLine[] => {
    if (dump === null || dump.dump === "") {
      return [];
    }
    return parseDumpLines(dump.dump);
  }, [dump]);

  const jumpToSection = useCallback(
    (heading: string): void => {
      const idx: number = lines.findIndex((l): boolean => l.text.includes(heading));
      if (idx >= 0) {
        const container: HTMLElement | null = document.getElementById("amu-dump-scroll");
        if (container !== null) {
          const lineEl: HTMLElement | null = document.getElementById(`amu-line-${idx + 1}`);
          if (lineEl !== null) {
            lineEl.scrollIntoView({ behavior: "smooth", block: "start" });
          } else {
            // Fallback: estimate scroll position by line index.
            container.scrollTop = (idx / lines.length) * container.scrollHeight;
          }
        }
      }
    },
    [lines],
  );

  return (
    <div className={`flex h-full flex-col ${props.className ?? ""}`}>
      {/* Toolbar */}
      <div className="flex shrink-0 items-center gap-3 border-b border-zinc-800 bg-zinc-900/50 px-3 py-2">
        <span className="text-xs font-semibold uppercase tracking-wider text-zinc-500">
          AMU Dump
        </span>
        <select
          value={selectedPkg}
          onChange={(e): void => setSelectedPkg(e.target.value)}
          className="rounded border border-zinc-700 bg-zinc-800 px-2 py-1 font-mono text-xs text-zinc-200 focus:border-sky-500 focus:outline-none">
          {pkgError !== null ? (
            <option value="">Error loading packages</option>
          ) : packages.length === 0 ? (
            <option value="">Loading…</option>
          ) : (
            packages.map((p): React.ReactElement => (
              <option key={p.name} value={p.name}>
                {p.name}
              </option>
            ))
          )}
        </select>
        <button
          type="button"
          onClick={(): void => {
            void fetchDump(selectedPkg);
          }}
          disabled={loading || selectedPkg === ""}
          className="rounded bg-sky-600 px-3 py-1 text-xs font-medium text-white transition-colors hover:bg-sky-500 disabled:cursor-not-allowed disabled:opacity-50">
          {loading ? "Dumping…" : "Refresh"}
        </button>
        {dump !== null && dump.ok && (
          <span className="ml-auto text-xs text-zinc-500">
            {dump.durationMs}ms · {lines.length} lines
          </span>
        )}
      </div>

      {/* Section jump links */}
      {lines.length > 0 && (
        <div className="flex shrink-0 flex-wrap gap-1 border-b border-zinc-800 bg-zinc-900/30 px-2 py-1">
          {AMU_SECTIONS.map((sec): React.ReactElement => (
            <button
              key={sec.label}
              type="button"
              onClick={(): void => jumpToSection(sec.heading)}
              className="rounded px-2 py-0.5 text-xs text-zinc-400 transition-colors hover:bg-zinc-800 hover:text-zinc-200">
              {sec.label}
            </button>
          ))}
        </div>
      )}

      {/* Content */}
      <div className="flex-1 overflow-hidden">
        {loading && (
          <div className="flex h-full items-center justify-center text-sm text-zinc-500">
            <div className="flex items-center gap-2">
              <svg className="h-4 w-4 animate-spin text-sky-500" viewBox="0 0 24 24" fill="none">
                <circle
                  className="opacity-25"
                  cx="12"
                  cy="12"
                  r="10"
                  stroke="currentColor"
                  strokeWidth="4"
                />
                <path
                  className="opacity-75"
                  fill="currentColor"
                  d="M4 12a8 8 0 018-8V0C5.373 0 0 5.373 0 12h4zm2 5.291A7.962 7.962 0 014 12H0c0 3.042 1.135 5.824 3 7.938l3-2.647z"
                />
              </svg>
              Generating AMU and dumping…
            </div>
          </div>
        )}
        {!loading && error !== null && (
          <div className="flex h-full items-center justify-center p-4">
            <div className="max-w-md rounded-lg border border-red-800 bg-red-950/50 p-4 text-sm text-red-300">
              <div className="mb-1 font-semibold">AMU Dump Failed</div>
              <div className="font-mono text-xs">{error}</div>
            </div>
          </div>
        )}
        {!loading && error === null && dump !== null && !dump.ok && (
          <div className="flex h-full items-center justify-center p-4">
            <div className="max-w-md rounded-lg border border-amber-800 bg-amber-950/50 p-4 text-sm text-amber-300">
              <div className="mb-1 font-semibold">Dump Incomplete</div>
              <div className="font-mono text-xs">{dump.error ?? "Unknown error"}</div>
            </div>
          </div>
        )}
        {!loading && error === null && (dump === null || lines.length === 0) && (
          <div className="flex h-full items-center justify-center text-sm text-zinc-500">
            Select a package and click Refresh to view its AMU dump.
          </div>
        )}
        {!loading && error === null && dump !== null && dump.ok && lines.length > 0 && (
          <div id="amu-dump-scroll" className="h-full overflow-auto">
            <pre className="min-w-full font-mono text-xs leading-relaxed">
              <code>
                {lines.map((line): React.ReactElement => (
                  <div
                    key={line.num}
                    id={`amu-line-${line.num}`}
                    className="flex hover:bg-zinc-900/60">
                    <span className="w-12 shrink-0 select-none pr-3 text-right text-zinc-700">
                      {line.num}
                    </span>
                    <span className={`whitespace-pre-wrap break-all ${highlightLine(line.text)}`}>
                      {line.text || " "}
                    </span>
                  </div>
                ))}
              </code>
            </pre>
          </div>
        )}
      </div>
    </div>
  );
}
