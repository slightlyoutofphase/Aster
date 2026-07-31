/**
 * @file JsonTree.tsx
 * @module aster.studio.ui.components.json_tree
 *
 * A collapsible JSON tree viewer for the `ast-json` and `ir-json` payloads
 * returned by the Studio server.
 *
 * The component recursively renders an `unknown` JSON value as a tree of
 * collapsible nodes. Each object/array node is collapsed by default
 * (when depth > 0) to avoid overwhelming the browser for large AST/MIR
 * payloads. Leaf values (strings, numbers, booleans, null) are rendered
 * inline with syntax-highlighted colors.
 *
 * `bigint`-as-string values (serialized as `"<digits>n` by the CLI's
 * `JsonEmitter` to preserve the type distinction through JSON) are
 * detected and rendered with a distinct color.
 */

import { useState, type ReactNode, useCallback } from "react";

/**
 * The props for the {@link JsonTree} component.
 */
export interface JsonTreeProps {
  /** The JSON value to render. */
  readonly value: unknown;
  /** The label for the root node (optional). */
  readonly label?: string;
  /** The initial expanded state for the root node (default `true`). */
  readonly defaultExpanded?: boolean;
}

/**
 * The maximum depth at which nodes are expanded by default. Deeper
 * nodes start collapsed to keep the initial render fast for large
 * AST/MIR payloads.
 */
const DEFAULT_EXPAND_DEPTH: number = 1;

/**
 * Detect whether a string value is a `bigint`-as-string (serialized as
 * `"<digits>n` by the CLI's `JsonEmitter`). The detection is purely
 * syntactic: the string must end in `n` and the preceding characters
 * must form a valid integer.
 *
 * @param s - The string to test.
 * @returns `true` if `s` matches the bigint-literal pattern.
 */
function isBigintString(s: string): boolean {
  if (s.length < 2) {
    return false;
  }
  if (s.charCodeAt(s.length - 1) !== 110 /* 'n' */) {
    return false;
  }
  const digits: string = s.slice(0, s.length - 1);
  return /^[0-9]+$/.test(digits);
}

/**
 * Render a leaf JSON value (string, number, boolean, null) with
 * syntax-highlighted colors.
 *
 * @param v - The leaf value.
 * @returns The rendered leaf node.
 */
function renderLeaf(v: string | number | boolean | null): ReactNode {
  if (v === null) {
    return <span className="text-zinc-500">null</span>;
  }
  if (typeof v === "boolean") {
    return <span className="text-purple-400">{String(v)}</span>;
  }
  if (typeof v === "number") {
    return <span className="text-amber-300">{String(v)}</span>;
  }
  // string
  if (isBigintString(v)) {
    return <span className="text-emerald-300">{v}</span>;
  }
  return <span className="text-emerald-300">"{v}"</span>;
}

/**
 * The props for an internal collapsible node.
 */
interface CollapsibleNodeProps {
  /** The label (object key or array index). */
  readonly label: string;
  /** The bracket character (`{` or `[`). */
  readonly open: string;
  /** The closing bracket character (`}` or `]`). */
  readonly close: string;
  /** The number of children. */
  readonly count: number;
  /** The rendered children. */
  readonly children: ReactNode;
  /** The depth of this node in the tree. */
  readonly depth: number;
}

/**
 * A collapsible tree node for an object or array.
 *
 * @param props - The component props.
 * @returns The rendered node.
 */
function CollapsibleNode(props: CollapsibleNodeProps): ReactNode {
  const [expanded, setExpanded] = useState<boolean>(props.depth < DEFAULT_EXPAND_DEPTH);
  const toggle = useCallback(() => {
    setExpanded((e) => !e);
  }, []);
  return (
    <div className="leading-relaxed">
      <button
        type="button"
        onClick={toggle}
        className="inline-flex items-center gap-1 text-zinc-300 hover:text-zinc-100">
        <span className="text-zinc-600 select-none">{expanded ? "▼" : "▶"}</span>
        <span className="text-zinc-400">{props.label}</span>
        <span className="text-zinc-500">{props.open}</span>
        {!expanded && (
          <span className="text-zinc-600">
            {props.count} {props.count === 1 ? "item" : "items"} {props.close}
          </span>
        )}
      </button>
      {expanded && (
        <div className="ml-4 border-l border-zinc-800 pl-3">
          {props.children}
          <div className="text-zinc-500">{props.close}</div>
        </div>
      )}
    </div>
  );
}

/**
 * Recursively render a JSON value as a tree node.
 *
 * @param value    - The JSON value.
 * @param label    - The label for this node (key or index).
 * @param depth    - The current depth.
 * @returns The rendered node.
 */
function renderNode(value: unknown, label: string, depth: number): ReactNode {
  if (value === null) {
    return (
      <div>
        <span className="text-zinc-400">{label}: </span>
        {renderLeaf(null)}
      </div>
    );
  }
  if (typeof value === "boolean" || typeof value === "number" || typeof value === "string") {
    return (
      <div>
        <span className="text-zinc-400">{label}: </span>
        {renderLeaf(value)}
      </div>
    );
  }
  if (Array.isArray(value)) {
    return (
      <CollapsibleNode label={label} open="[" close="]" count={value.length} depth={depth}>
        {value.map((v, i) => (
          <div key={`arr-${i}`}>{renderNode(v, `[${i}]`, depth + 1)}</div>
        ))}
      </CollapsibleNode>
    );
  }
  if (typeof value === "object") {
    const obj: Record<string, unknown> = value as Record<string, unknown>;
    const keys: string[] = Object.keys(obj).sort();
    return (
      <CollapsibleNode label={label} open="{" close="}" count={keys.length} depth={depth}>
        {keys.map((k) => (
          <div key={`obj-${k}`}>{renderNode(obj[k], k, depth + 1)}</div>
        ))}
      </CollapsibleNode>
    );
  }
  return (
    <div>
      <span className="text-zinc-400">{label}: </span>
      <span className="text-zinc-500">&lt;unknown&gt;</span>
    </div>
  );
}

/**
 * The {@link JsonTree} component: renders a JSON value as a tree.
 *
 * @param props - The component props.
 * @returns The rendered tree.
 */
export function JsonTree(props: JsonTreeProps): ReactNode {
  return (
    <div className="font-mono text-xs">{renderNode(props.value, props.label ?? "root", 0)}</div>
  );
}
