/**
 * @file SourceEditor.tsx
 * @module aster.studio.ui.components.source_editor
 *
 * A lightweight, unstyled source-code editor for Aster source files.
 *
 * The Studio UI deliberately avoids embedding a heavyweight code editor
 * (Monaco, CodeMirror, etc.) to keep the bundle small and the build
 * fast. This component is a textarea with:
 *
 * - Tab-key handling that inserts two spaces (instead of moving focus).
 * - Line numbers in a sticky gutter.
 * - A monospace font and consistent dark theme.
 *
 * For serious editing, users should use their preferred IDE; the
 * Studio UI's purpose is to visualize the compiler's output, not to
 * replace an IDE.
 */

import { useMemo, type ChangeEvent } from "react";

/**
 * The props for the {@link SourceEditor} component.
 */
export interface SourceEditorProps {
  /** The current source text. */
  readonly value: string;
  /** Callback invoked when the source text changes. */
  readonly onChange: (next: string) => void;
  /** The placeholder text (shown when empty). */
  readonly placeholder?: string;
}

/**
 * The number of spaces to insert when the user presses Tab.
 */
const TAB_SPACES: number = 2;

/**
 * The maximum number of digits to reserve in the line-number gutter.
 * Caps at 6 (999,999 lines) to prevent the gutter from growing without
 * bound for very large inputs.
 */
const MAX_GUTTER_DIGITS: number = 6;

/**
 * The {@link SourceEditor} component.
 *
 * @param props - The component props.
 * @returns The rendered editor.
 */
export function SourceEditor(props: SourceEditorProps): React.ReactNode {
  const lineCount: number = useMemo(() => {
    if (props.value.length === 0) {
      return 1;
    }
    let n: number = 1;
    for (let i = 0; i < props.value.length; i++) {
      if (props.value.charCodeAt(i) === 10 /* \n */) {
        n += 1;
      }
    }
    return n;
  }, [props.value]);

  const gutterWidth: number = Math.min(MAX_GUTTER_DIGITS, Math.max(2, String(lineCount).length));

  const lineNumbers: string = useMemo(() => {
    const lines: string[] = [];
    for (let i = 1; i <= lineCount; i++) {
      lines.push(String(i).padStart(gutterWidth, " "));
    }
    return lines.join("\n");
  }, [lineCount, gutterWidth]);

  const handleKeyDown = (e: React.KeyboardEvent<HTMLTextAreaElement>) => {
    if (e.key === "Tab") {
      e.preventDefault();
      const ta: HTMLTextAreaElement = e.currentTarget;
      const start: number = ta.selectionStart;
      const end: number = ta.selectionEnd;
      const indent: string = " ".repeat(TAB_SPACES);
      const next: string = props.value.slice(0, start) + indent + props.value.slice(end);
      props.onChange(next);
      // Restore the cursor position after the React re-render.
      requestAnimationFrame(() => {
        ta.selectionStart = start + indent.length;
        ta.selectionEnd = start + indent.length;
      });
    }
  };

  const handleChange = (e: ChangeEvent<HTMLTextAreaElement>) => {
    props.onChange(e.target.value);
  };

  return (
    <div className="flex h-full overflow-hidden bg-zinc-950">
      <pre
        aria-hidden="true"
        className="select-none border-r border-zinc-800 bg-zinc-900/30 px-2 py-2 text-right font-mono text-xs leading-relaxed text-zinc-600">
        {lineNumbers}
      </pre>
      <textarea
        value={props.value}
        onChange={handleChange}
        onKeyDown={handleKeyDown}
        placeholder={props.placeholder ?? "Enter Aster source code..."}
        spellCheck={false}
        className="flex-1 resize-none overflow-auto bg-transparent px-3 py-2 font-mono text-xs leading-relaxed text-zinc-100 outline-none placeholder:text-zinc-700"
      />
    </div>
  );
}
