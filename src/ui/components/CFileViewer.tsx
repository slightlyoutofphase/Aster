/**
 * @file CFileViewer.tsx
 * @module aster.studio.ui.components.c_file_viewer
 *
 * Renders the generated C source files returned by the Studio server
 * as a tabbed code viewer.
 *
 * The user picks a file from the tab strip; the selected file's
 * contents are rendered in a `<pre>` block with line numbers. The
 * component is read-only (no editing) — the Studio UI is a
 * visualization tool, not an IDE.
 */

import { useState, useMemo } from "react";

/**
 * The props for the {@link CFileViewer} component.
 */
export interface CFileViewerProps {
  /** The generated C source files keyed by file name. */
  readonly files: Record<string, string>;
}

/**
 * The shape of a single source line: the 1-based line number and the
 * raw line text (without the trailing newline).
 */
interface SourceLine {
  /** The 1-based line number. */
  readonly num: number;
  /** The raw line text. */
  readonly text: string;
}

/**
 * Split a source string into an array of {@link SourceLine} records
 * for line-numbered rendering.
 *
 * @param source - The source text.
 * @returns The array of source lines.
 */
function splitLines(source: string): SourceLine[] {
  const lines: SourceLine[] = [];
  const parts: string[] = source.split("\n");
  for (let i = 0; i < parts.length; i++) {
    lines.push({ num: i + 1, text: parts[i] ?? "" });
  }
  return lines;
}

/**
 * The {@link CFileViewer} component.
 *
 * @param props - The component props.
 * @returns The rendered viewer.
 */
export function CFileViewer(props: CFileViewerProps): React.ReactNode {
  const fileNames: string[] = useMemo(() => Object.keys(props.files).sort(), [props.files]);
  const [selected, setSelected] = useState<string>(fileNames[0] ?? "");
  const current: string = props.files[selected] ?? "";
  const lines: SourceLine[] = useMemo(() => splitLines(current), [current]);

  if (fileNames.length === 0) {
    return <div className="px-3 py-4 text-sm text-zinc-500">No C files were emitted.</div>;
  }

  return (
    <div className="flex h-full flex-col">
      <div className="flex shrink-0 flex-wrap gap-1 border-b border-zinc-800 bg-zinc-900/50 px-2 py-1">
        {fileNames.map((name) => {
          const active: boolean = name === selected;
          return (
            <button
              key={name}
              type="button"
              onClick={() => setSelected(name)}
              className={`rounded px-2 py-1 font-mono text-xs transition-colors ${
                active
                  ? "bg-zinc-700 text-zinc-100"
                  : "text-zinc-400 hover:bg-zinc-800 hover:text-zinc-200"
              }`}>
              {name}
            </button>
          );
        })}
      </div>
      <div className="flex-1 overflow-auto">
        <pre className="min-w-full font-mono text-xs leading-relaxed">
          <code>
            {lines.map((line) => (
              <div key={line.num} className="flex hover:bg-zinc-900/60">
                <span className="w-12 shrink-0 select-none pr-3 text-right text-zinc-600">
                  {line.num}
                </span>
                <span className="whitespace-pre text-zinc-200">{line.text || " "}</span>
              </div>
            ))}
          </code>
        </pre>
      </div>
    </div>
  );
}
