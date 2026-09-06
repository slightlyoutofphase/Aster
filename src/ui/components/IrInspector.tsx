/**
 * @file IrInspector.tsx
 * @module aster.studio.ui.components.ir_inspector
 *
 * Renders the lowered MIR (Mid-level IR) as an interactive inspector.
 *
 * The IR JSON is emitted by `asterc build --emit ir-json` and contains:
 *   - `modules[]` — each with `moduleId`, `namespace`, `functions[]`
 *   - `functions[]` — each with `defId`, `name`, `blockCount`,
 *     `instrCount`, `body` (locals + blocks + instructions)
 *   - `specialized[]` — Phase 9 MonoIr instantiations (same function shape)
 *
 * This component provides a three-pane layout:
 *
 * ```
 * ┌─────────────┬──────────────────────────────┐
 * │ Module/Fn   │ Block viewer                 │
 * │ tree (left) │ (instructions with syntax   │
 * │             │  highlighting)               │
 * └─────────────┴──────────────────────────────┘
 * ```
 *
 * Features:
 *  - Module → function tree with search filter.
 *  - Per-function stats (block count, instruction count, local count).
 *  - Instruction-kind badge legend with filter toggles.
 *  - Block-by-block instruction listing with syntax highlighting.
 *  - Click an instruction to expand its full JSON.
 */

import { useState, useMemo, useCallback } from "react";
import type { CompileResponse } from "../api";

/**
 * The props for the {@link IrInspector} component.
 */
export interface IrInspectorProps {
  /** The compile response containing the IR JSON (or null). */
  readonly response: CompileResponse | null;
}

/**
 * The shape of a MIR instruction in the IR JSON.
 *
 * The `kind` field discriminates the instruction variant; the remaining
 * fields are optional payload members that are only present on certain
 * kinds. They are declared explicitly (rather than via a string index
 * signature) so that dot-notation access satisfies the project's
 * `noPropertyAccessFromIndexSignature` compiler option.
 */
interface MirInstr {
  readonly kind: string;
  readonly place?: unknown;
  readonly rvalue?: unknown;
  readonly dest?: unknown;
  readonly func?: unknown;
  readonly args?: readonly unknown[];
  readonly mode?: unknown;
  readonly cond?: unknown;
  readonly then?: unknown;
  readonly else?: unknown;
  readonly target?: unknown;
  readonly value?: unknown;
  readonly src?: unknown;
  readonly resumeBlock?: unknown;
}

/**
 * The shape of a MIR block in the IR JSON.
 */
interface MirBlock {
  readonly id: number;
  readonly instructions: readonly MirInstr[];
}

/**
 * The shape of a MIR function body in the IR JSON.
 */
interface MirBody {
  readonly locals: readonly unknown[];
  readonly argCount: number;
  readonly blocks: readonly MirBlock[];
}

/**
 * The shape of a MIR function in the IR JSON.
 */
interface MirFunction {
  readonly defId: number;
  readonly name: string | null;
  readonly signatureType: number;
  readonly body: MirBody | null;
  readonly blockCount: number;
  readonly instrCount: number;
}

/**
 * The shape of a MIR module in the IR JSON.
 */
interface MirModule {
  readonly moduleId: number;
  readonly namespace: string;
  readonly filePaths: readonly string[];
  readonly functions: readonly MirFunction[];
}

/**
 * The top-level IR JSON shape.
 */
interface IrJson {
  readonly kind: string;
  readonly target: string;
  readonly modules: readonly MirModule[];
  /** Specialized MonoIr instantiations (Master Plan §6.2.1). */
  readonly specialized?: readonly MirFunction[];
}

/** Sentinel module index for the specialized MonoIr tree. */
const SPECIALIZED_MODULE_IDX: number = -1;

/**
 * The set of MIR instruction kinds with display colors.
 * Used for the legend and inline badges.
 */
const INSTR_KIND_COLORS: Record<string, string> = {
  Assign: "bg-sky-900/60 text-sky-300 border-sky-700",
  Call: "bg-emerald-900/60 text-emerald-300 border-emerald-700",
  Borrow: "bg-purple-900/60 text-purple-300 border-purple-700",
  Move: "bg-amber-900/60 text-amber-300 border-amber-700",
  Copy: "bg-amber-900/60 text-amber-300 border-amber-700",
  Branch: "bg-rose-900/60 text-rose-300 border-rose-700",
  Goto: "bg-zinc-800/60 text-zinc-400 border-zinc-700",
  Return: "bg-cyan-900/60 text-cyan-300 border-cyan-700",
  Drop: "bg-red-900/40 text-red-400 border-red-800",
  Suspend: "bg-fuchsia-900/60 text-fuchsia-300 border-fuchsia-700",
};

/**
 * Get the CSS classes for an instruction kind badge.
 *
 * @param kind - The instruction kind.
 * @returns The Tailwind classes for the badge.
 */
function instrKindBadgeClass(kind: string): string {
  const cls: string | undefined = INSTR_KIND_COLORS[kind];
  return cls ?? "bg-zinc-800/60 text-zinc-400 border-zinc-700";
}

/**
 * Convert an unknown value to a display string suitable for template
 * literal interpolation.
 *
 * Primitives (`string`, `number`, `boolean`, `bigint`) are stringified
 * directly via `String`. All other values (`null`, `undefined`, objects,
 * functions, symbols) yield the supplied `fallback` (default `"_"`),
 * avoiding the `[object Object]` output that `String` would produce for
 * plain objects and satisfying the `no-base-to-string` and
 * `restrict-template-expressions` lint rules.
 *
 * @param v        - The value to convert.
 * @param fallback - The placeholder to use for non-primitive values.
 * @returns The display string.
 */
function toDisplayString(v: unknown, fallback: string = "_"): string {
  if (typeof v === "string") {
    return v;
  }
  if (typeof v === "number" || typeof v === "boolean" || typeof v === "bigint") {
    return String(v);
  }
  return fallback;
}

/**
 * Format an instruction as a compact single-line summary for display.
 *
 * @param instr - The MIR instruction.
 * @returns A human-readable summary string.
 */
function formatInstrSummary(instr: MirInstr): string {
  switch (instr.kind) {
    case "Assign": {
      const place: unknown = instr.place;
      const rvalue: unknown = instr.rvalue;
      return `${formatPlace(place)} = ${formatRvalue(rvalue)}`;
    }
    case "Call": {
      const dest: unknown = instr.dest;
      const func: unknown = instr.func;
      const args: unknown = instr.args;
      const argCount: number = Array.isArray(args) ? args.length : 0;
      return `${formatPlace(dest)} = call ${formatOperand(func)}(${argCount} arg${argCount === 1 ? "" : "s"})`;
    }
    case "Borrow": {
      const dest: unknown = instr.dest;
      const place: unknown = instr.place;
      const mode: unknown = instr.mode;
      return `${formatPlace(dest)} = borrow(${toDisplayString(mode)}) ${formatPlace(place)}`;
    }
    case "Branch": {
      const cond: unknown = instr.cond;
      const thenB: unknown = instr.then;
      const elseB: unknown = instr.else;
      return `if ${formatOperand(cond)} → bb${toDisplayString(thenB)} else bb${toDisplayString(elseB)}`;
    }
    case "Goto": {
      const target: unknown = instr.target;
      return `→ bb${toDisplayString(target)}`;
    }
    case "Return": {
      const value: unknown = instr.value;
      return `return ${formatOperand(value)}`;
    }
    case "Drop": {
      const place: unknown = instr.place;
      return `drop ${formatPlace(place)}`;
    }
    case "Move": {
      const dest: unknown = instr.dest;
      const src: unknown = instr.src;
      return `${formatPlace(dest)} = move ${formatPlace(src)}`;
    }
    case "Copy": {
      const dest: unknown = instr.dest;
      const src: unknown = instr.src;
      return `${formatPlace(dest)} = copy ${formatPlace(src)}`;
    }
    case "Suspend": {
      const resume: unknown = instr.resumeBlock;
      return `suspend → bb${toDisplayString(resume)}`;
    }
    default:
      return JSON.stringify(instr).slice(0, 120);
  }
}

/**
 * Format a MIR place (local + projections) as a compact string.
 *
 * @param place - The place value (unknown).
 * @returns The formatted place string.
 */
function formatPlace(place: unknown): string {
  if (place === null || place === undefined) {
    return "_";
  }
  if (typeof place !== "object") {
    return toDisplayString(place);
  }
  const p: { local?: number; projections?: unknown[] } = place;
  const local: string = `_l${p.local ?? 0}`;
  const projs: unknown[] = p.projections ?? [];
  if (projs.length === 0) {
    return local;
  }
  const projStrs: string[] = projs.map((pr: unknown): string => {
    if (pr === null || typeof pr !== "object") {
      return "?";
    }
    const proj: { kind?: string; index?: number; field?: number; name?: unknown } = pr;
    const projKind: string = proj.kind ?? "?";
    switch (projKind) {
      case "Field":
        return `.f${proj.field ?? 0}`;
      case "Index":
        return `[${proj.index ?? 0}]`;
      case "Deref":
        return "*";
      case "Subslice":
        return `[..]`;
      case "Downcast":
        return `@${proj.index ?? 0}`;
      default:
        return `.${projKind}`;
    }
  });
  return `${local}${projStrs.join("")}`;
}

/**
 * Format a MIR operand as a compact string.
 *
 * @param operand - The operand value (unknown).
 * @returns The formatted operand string.
 */
function formatOperand(operand: unknown): string {
  if (operand === null || operand === undefined) {
    return "_";
  }
  if (typeof operand !== "object") {
    return toDisplayString(operand);
  }
  const op: { kind?: string; place?: unknown; value?: unknown } = operand;
  if (op.kind === "Use") {
    return formatPlace(op.place);
  }
  if (op.kind === "Const") {
    return formatConstant(op.value);
  }
  return op.kind ?? "_";
}

/**
 * Format a MIR constant value as a compact string.
 *
 * @param value - The constant value (unknown).
 * @returns The formatted constant string.
 */
function formatConstant(value: unknown): string {
  if (value === null || value === undefined) {
    return "0";
  }
  if (typeof value !== "object") {
    return toDisplayString(value, "0");
  }
  const c: { kind?: string; value?: unknown; defId?: number; type?: number } = value;
  const kindStr: string = c.kind ?? "_";
  switch (kindStr) {
    case "Int":
      return toDisplayString(c.value, "0");
    case "Float":
      return `${toDisplayString(c.value, "0")}f`;
    case "Bool":
      return c.value ? "true" : "false";
    case "Char":
      return `'${toDisplayString(c.value, "?")}'`;
    case "Str":
      return `"${toDisplayString(c.value, "?")}"`;
    case "Bytes":
      return `b"${toDisplayString(c.value, "?")}"`;
    case "Null":
      return `null`;
    case "GlobalRef":
      return `@DefId(${c.defId ?? 0})`;
    default:
      return kindStr;
  }
}

/**
 * Format a MIR rvalue as a compact string.
 *
 * @param rvalue - The rvalue (unknown).
 * @returns The formatted rvalue string.
 */
function formatRvalue(rvalue: unknown): string {
  if (rvalue === null || rvalue === undefined) {
    return "_";
  }
  if (typeof rvalue !== "object") {
    return toDisplayString(rvalue);
  }
  const rv: {
    kind?: string;
    operand?: unknown;
    op?: string;
    lhs?: unknown;
    rhs?: unknown;
    place?: unknown;
    mutable?: boolean;
    ty?: number;
    fields?: unknown[];
    count?: unknown;
    type?: number;
  } = rvalue;
  const kindStr: string = rv.kind ?? "_";
  switch (kindStr) {
    case "Use":
      return formatOperand(rv.operand);
    case "BinOp":
      return `${rv.op ?? "?"}(${formatOperand(rv.lhs)}, ${formatOperand(rv.rhs)})`;
    case "UnaryOp":
      return `${rv.op ?? "?"} ${formatOperand(rv.operand)}`;
    case "Cast":
      return `cast ${formatOperand(rv.operand)} → T${rv.type ?? 0}`;
    case "Ref":
      return `&${rv.mutable ? "mut " : ""}${formatPlace(rv.place)}`;
    case "Ptr":
      return `&raw ${formatPlace(rv.place)}`;
    case "Len":
      return `len(${formatOperand(rv.operand)})`;
    case "Discriminant":
      return `discrim(${formatOperand(rv.operand)})`;
    case "Aggregate":
      return `agg(T${rv.ty ?? 0}, ${(rv.fields ?? []).length} fields)`;
    case "Repeat":
      return `repeat(${formatOperand(rv.operand)}, ${toDisplayString(rv.count, "?")})`;
    case "Null":
      return `null`;
    default:
      return kindStr;
  }
}

/**
 * The {@link IrInspector} component.
 *
 * @param props - The component props.
 * @returns The React element.
 */
export function IrInspector(props: IrInspectorProps): React.ReactElement {
  const [selectedFn, setSelectedFn] = useState<{ moduleIdx: number; fnIdx: number } | null>(null);
  const [searchQuery, setSearchQuery] = useState<string>("");
  const [activeKinds, setActiveKinds] = useState<Set<string>>(new Set());
  const [expandedInstr, setExpandedInstr] = useState<number | null>(null);

  const irJson: IrJson | null = useMemo((): IrJson | null => {
    if (props.response === null || props.response.irJson === null) {
      const absent: IrJson | null = null;
      return absent;
    }
    return props.response.irJson as IrJson;
  }, [props.response]);

  // Compute instruction kind counts across the whole IR.
  const kindCounts: Map<string, number> = useMemo((): Map<string, number> => {
    const counts: Map<string, number> = new Map();
    if (irJson === null) {
      return counts;
    }
    const tallyFn = (fn: MirFunction): void => {
      if (fn.body === null) {
        return;
      }
      for (const block of fn.body.blocks) {
        for (const instr of block.instructions) {
          const k: string = instr.kind;
          counts.set(k, (counts.get(k) ?? 0) + 1);
        }
      }
    };
    for (const mod of irJson.modules) {
      for (const fn of mod.functions) {
        tallyFn(fn);
      }
    }
    for (const fn of irJson.specialized ?? []) {
      tallyFn(fn);
    }
    return counts;
  }, [irJson]);

  // Filter modules/functions by search query.
  const filteredModules: readonly MirModule[] = useMemo((): readonly MirModule[] => {
    if (irJson === null) {
      return [];
    }
    if (searchQuery === "") {
      return irJson.modules;
    }
    const q: string = searchQuery.toLowerCase();
    return irJson.modules
      .map((mod): MirModule => ({
        ...mod,
        functions: mod.functions.filter((fn): boolean => {
          const name: string = fn.name ?? "";
          return (
            name.toLowerCase().includes(q) ||
            mod.namespace.toLowerCase().includes(q) ||
            String(fn.defId).includes(q)
          );
        }),
      }))
      .filter((mod): boolean => mod.functions.length > 0);
  }, [irJson, searchQuery]);

  const filteredSpecialized: readonly MirFunction[] = useMemo((): readonly MirFunction[] => {
    if (irJson === null) {
      return [];
    }
    const specialized: readonly MirFunction[] = irJson.specialized ?? [];
    if (searchQuery === "") {
      return specialized;
    }
    const q: string = searchQuery.toLowerCase();
    return specialized.filter((fn): boolean => {
      const name: string = fn.name ?? "";
      return name.toLowerCase().includes(q) || String(fn.defId).includes(q);
    });
  }, [irJson, searchQuery]);

  // The selected function.
  const selectedFunction: MirFunction | null = useMemo((): MirFunction | null => {
    if (irJson === null || selectedFn === null) {
      const absent: MirFunction | null = null;
      return absent;
    }
    if (selectedFn.moduleIdx === SPECIALIZED_MODULE_IDX) {
      return (irJson.specialized ?? [])[selectedFn.fnIdx] ?? null;
    }
    const mod: MirModule | undefined = irJson.modules[selectedFn.moduleIdx];
    if (mod === undefined) {
      const absent: MirFunction | null = null;
      return absent;
    }
    return mod.functions[selectedFn.fnIdx] ?? null;
  }, [irJson, selectedFn]);

  const toggleKind = useCallback((kind: string): void => {
    setActiveKinds((prev: Set<string>): Set<string> => {
      const next: Set<string> = new Set(prev);
      if (next.has(kind)) {
        next.delete(kind);
      } else {
        next.add(kind);
      }
      return next;
    });
  }, []);

  const selectFunction = useCallback((moduleIdx: number, fnIdx: number): void => {
    setSelectedFn({ moduleIdx, fnIdx });
    setExpandedInstr(null);
  }, []);

  // Stats summary.
  const totalFunctions: number =
    (irJson?.modules.reduce((s, m) => s + m.functions.length, 0) ?? 0) +
    (irJson?.specialized?.length ?? 0);
  const totalBlocks: number =
    (irJson?.modules.reduce(
      (s, m) => s + m.functions.reduce((sf, f) => sf + (f.body?.blocks.length ?? 0), 0),
      0,
    ) ?? 0) + (irJson?.specialized?.reduce((s, f) => s + (f.body?.blocks.length ?? 0), 0) ?? 0);
  const totalInstrs: number = [...kindCounts.values()].reduce((a, b) => a + b, 0);

  if (irJson === null) {
    return (
      <div className="flex h-full items-center justify-center p-4">
        <div className="max-w-md rounded-lg border border-zinc-700 bg-zinc-900/50 p-4 text-center text-sm text-zinc-400">
          <div className="mb-2 font-semibold text-zinc-300">No MIR Available</div>
          <div>
            Set "Emit" to "MIR (JSON)" and click "Compile" to generate the MIR control-flow graph
            for inspection.
          </div>
        </div>
      </div>
    );
  }

  return (
    <div className="flex h-full flex-col">
      {/* Stats bar */}
      <div className="flex shrink-0 items-center gap-4 border-b border-zinc-800 bg-zinc-900/50 px-3 py-1.5 text-xs">
        <span className="text-zinc-500">
          <span className="font-mono text-zinc-300">{irJson.modules.length}</span> modules
        </span>
        <span className="text-zinc-500">
          <span className="font-mono text-zinc-300">{totalFunctions}</span> functions
        </span>
        <span className="text-zinc-500">
          <span className="font-mono text-zinc-300">{irJson.specialized?.length ?? 0}</span>{" "}
          specialized
        </span>
        <span className="text-zinc-500">
          <span className="font-mono text-zinc-300">{totalBlocks}</span> blocks
        </span>
        <span className="text-zinc-500">
          <span className="font-mono text-zinc-300">{totalInstrs}</span> instructions
        </span>
      </div>

      <div className="flex flex-1 flex-col overflow-hidden md:flex-row">
        {/* Left: module/function tree */}
        <div className="flex max-h-48 w-full shrink-0 flex-col border-b border-zinc-800 md:max-h-none md:w-72 md:border-b-0 md:border-r">
          <div className="shrink-0 border-b border-zinc-800 p-2">
            <input
              type="text"
              placeholder="Search functions…"
              value={searchQuery}
              onChange={(e): void => setSearchQuery(e.target.value)}
              className="w-full rounded border border-zinc-700 bg-zinc-900 px-2 py-1 text-xs text-zinc-200 placeholder:text-zinc-600 focus:border-sky-500 focus:outline-none"
            />
          </div>
          <div className="flex-1 overflow-auto">
            {filteredModules.map((mod: MirModule): React.ReactElement => {
              const modIdx: number = irJson.modules.indexOf(mod);
              return (
                <div key={mod.moduleId} className="border-b border-zinc-800/50">
                  <div className="sticky top-0 z-10 bg-zinc-900/90 px-2 py-1 text-[10px] font-mono uppercase tracking-wider text-zinc-500 backdrop-blur">
                    {mod.namespace} <span className="text-zinc-600">({mod.functions.length})</span>
                  </div>
                  {mod.functions.map((fn: MirFunction, fnIdx: number): React.ReactElement => {
                    const isActive: boolean =
                      selectedFn !== null &&
                      selectedFn.moduleIdx === modIdx &&
                      selectedFn.fnIdx === fnIdx;
                    return (
                      <button
                        key={fn.defId}
                        type="button"
                        onClick={(): void => selectFunction(modIdx, fnIdx)}
                        className={`flex w-full items-center gap-2 px-3 py-1 text-left text-xs transition-colors ${
                          isActive
                            ? "bg-sky-900/40 text-sky-200"
                            : "text-zinc-400 hover:bg-zinc-800/50 hover:text-zinc-200"
                        }`}>
                        <span className="font-mono text-zinc-600">#{fn.defId}</span>
                        <span className="flex-1 truncate font-mono">{fn.name ?? "<anon>"}</span>
                        <span className="shrink-0 text-[10px] text-zinc-600">{fn.blockCount}b</span>
                      </button>
                    );
                  })}
                </div>
              );
            })}
            {filteredSpecialized.length > 0 && (
              <div className="border-b border-zinc-800/50">
                <div className="sticky top-0 z-10 bg-zinc-900/90 px-2 py-1 text-[10px] font-mono uppercase tracking-wider text-amber-500/80 backdrop-blur">
                  Specialized MonoIr{" "}
                  <span className="text-zinc-600">({filteredSpecialized.length})</span>
                </div>
                {filteredSpecialized.map((fn: MirFunction): React.ReactElement => {
                  const origIdx: number = (irJson.specialized ?? []).indexOf(fn);
                  const isActive: boolean =
                    selectedFn !== null &&
                    selectedFn.moduleIdx === SPECIALIZED_MODULE_IDX &&
                    selectedFn.fnIdx === origIdx;
                  return (
                    <button
                      key={`spec-${fn.defId}-${origIdx}`}
                      type="button"
                      onClick={(): void => selectFunction(SPECIALIZED_MODULE_IDX, origIdx)}
                      className={`flex w-full items-center gap-2 px-3 py-1 text-left text-xs transition-colors ${
                        isActive
                          ? "bg-sky-900/40 text-sky-200"
                          : "text-zinc-400 hover:bg-zinc-800/50 hover:text-zinc-200"
                      }`}>
                      <span className="font-mono text-zinc-600">#{fn.defId}</span>
                      <span className="flex-1 truncate font-mono">{fn.name ?? "<anon>"}</span>
                      <span className="shrink-0 text-[10px] text-zinc-600">{fn.blockCount}b</span>
                    </button>
                  );
                })}
              </div>
            )}
            {filteredModules.length === 0 && filteredSpecialized.length === 0 && (
              <div className="px-3 py-4 text-xs text-zinc-600">
                No functions match "{searchQuery}".
              </div>
            )}
          </div>
        </div>

        {/* Right: block viewer */}
        <div className="flex flex-1 flex-col overflow-hidden">
          {selectedFunction === null ? (
            <div className="flex flex-1 items-center justify-center text-sm text-zinc-500">
              Select a function from the left to inspect its MIR blocks.
            </div>
          ) : (
            <>
              {/* Function header */}
              <div className="shrink-0 border-b border-zinc-800 bg-zinc-900/30 px-3 py-2">
                <div className="flex items-center gap-3">
                  <span className="font-mono text-sm font-semibold text-zinc-100">
                    {selectedFunction.name ?? "<anon>"}
                  </span>
                  <span className="rounded bg-zinc-800 px-1.5 py-0.5 text-[10px] font-mono text-zinc-400">
                    DefId #{selectedFunction.defId}
                  </span>
                  <span className="text-xs text-zinc-500">
                    {selectedFunction.blockCount} blocks · {selectedFunction.instrCount} instrs ·{" "}
                    {selectedFunction.body?.locals.length ?? 0} locals
                  </span>
                </div>
                {/* Instruction kind filter legend */}
                <div className="mt-2 flex flex-wrap gap-1">
                  {[...kindCounts.entries()]
                    .sort((a, b) => b[1] - a[1])
                    .map(([kind, count]): React.ReactElement => {
                      const isActive: boolean = !activeKinds.has(kind);
                      return (
                        <button
                          key={kind}
                          type="button"
                          onClick={(): void => toggleKind(kind)}
                          className={`rounded border px-1.5 py-0.5 text-[10px] font-mono transition-opacity ${instrKindBadgeClass(
                            kind,
                          )} ${isActive ? "opacity-100" : "opacity-30 hover:opacity-60"}`}>
                          {kind}
                          <span className="ml-1 opacity-60">{count}</span>
                        </button>
                      );
                    })}
                </div>
              </div>

              {/* Blocks */}
              <div className="flex-1 overflow-auto">
                {selectedFunction.body === null ? (
                  <div className="px-3 py-4 text-sm text-zinc-500">
                    This function has no body (declaration only).
                  </div>
                ) : (
                  selectedFunction.body.blocks.map((block: MirBlock): React.ReactElement => (
                    <div key={block.id} className="border-b border-zinc-800/50">
                      <div className="sticky top-0 z-10 flex items-center gap-2 bg-zinc-900/90 px-3 py-1 backdrop-blur">
                        <span className="rounded bg-zinc-700 px-1.5 py-0.5 text-[10px] font-mono font-semibold text-zinc-200">
                          bb{block.id}
                        </span>
                        <span className="text-[10px] text-zinc-600">
                          {block.instructions.length} instruction
                          {block.instructions.length === 1 ? "" : "s"}
                        </span>
                      </div>
                      <div className="px-3 pb-2">
                        {block.instructions.map(
                          (instr: MirInstr, idx: number): React.ReactElement | null => {
                            const kind: string = instr.kind;
                            if (activeKinds.size > 0 && !activeKinds.has(kind)) {
                              const absent: React.ReactElement | null = null;
                              return absent;
                            }
                            const instrKey: number = block.id * 10000 + idx;
                            const isExpanded: boolean = expandedInstr === instrKey;
                            return (
                              <div
                                key={idx}
                                className="flex items-start gap-2 py-0.5 hover:bg-zinc-800/30">
                                <span className="w-6 shrink-0 select-none text-right text-[10px] text-zinc-700">
                                  {idx}
                                </span>
                                <span
                                  className={`shrink-0 rounded border px-1 text-[10px] font-mono ${instrKindBadgeClass(kind)}`}>
                                  {kind}
                                </span>
                                <button
                                  type="button"
                                  onClick={(): void =>
                                    setExpandedInstr(isExpanded ? null : instrKey)
                                  }
                                  className="flex-1 text-left font-mono text-xs text-zinc-300 hover:text-zinc-100">
                                  {formatInstrSummary(instr)}
                                  {isExpanded && (
                                    <pre className="mt-1 rounded bg-zinc-950 p-2 text-[10px] text-zinc-400">
                                      {JSON.stringify(instr, null, 2)}
                                    </pre>
                                  )}
                                </button>
                              </div>
                            );
                          },
                        )}
                        {block.instructions.length === 0 && (
                          <div className="py-1 text-[10px] text-zinc-600">— empty block —</div>
                        )}
                      </div>
                    </div>
                  ))
                )}
              </div>
            </>
          )}
        </div>
      </div>
    </div>
  );
}
