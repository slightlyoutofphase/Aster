/**
 * @file App.tsx
 * @module aster.studio.ui.app
 *
 * The root component for the Aster Transpiler Studio React UI.
 *
 * ## Layout Architecture
 *
 * - **Top Bar:** 3-zone layout (Brand, View Mode Navigation, Quick Actions).
 * - **Workspace Toolbar:** Contextual package selection, emit target mode,
 *   compilation trigger, and responsive mobile tab switcher.
 * - **Workspace Panels:**
 *   - Desktop (>= 1024px): Split-pane layout (Source Editor on left,
 *     Tabbed Output Panel on right).
 *   - Mobile (< 1024px): Seamless single-pane switcher between Source Editor
 *     and Output Inspector, with auto-flip to output on compilation.
 *
 * The UI is fully airgapped from the compiler (§21.1): it never
 * imports anything from `src/compiler/`. It interacts solely through
 * the structured JSON API defined in {@link api}.
 */

import { useCallback, useEffect, useMemo, useState, type ReactNode } from "react";
import {
  compileSource,
  listPackages,
  fetchPackageSource,
  type CompileResponse,
  type PackageEntry,
  type StudioEmitMode,
} from "./api";
import { SourceEditor } from "./components/SourceEditor";
import { DiagnosticList } from "./components/DiagnosticList";
import { CFileViewer } from "./components/CFileViewer";
import { JsonTree } from "./components/JsonTree";
import { AmuDumpViewer } from "./components/AmuDumpViewer";
import { IrInspector } from "./components/IrInspector";
import { StatsDashboard } from "./components/StatsDashboard";

/**
 * The top-level view mode: compiler workspace, AMU binary format
 * inspector, or project statistics dashboard.
 */
type ViewMode = "compiler" | "amu-inspector" | "stats";

/**
 * The tab identifiers for the output panel.
 */
type OutputTab = "diagnostics" | "c" | "ast" | "mir" | "ir-inspector";

/**
 * The active panel in mobile viewport mode.
 */
type MobileWorkspaceTab = "editor" | "output";

/**
 * The default source code shown when the Studio UI first loads. A
 * valid "Hello World" Aster program that imports and exercises `println`.
 */
const DEFAULT_SOURCE: string = `module main

use std.{println}

pub fun main() -> Void do
  println("Hello from Aster Transpiler Studio!")
end
`;

/**
 * The props for the {@link Header} sub-component.
 */
interface HeaderProps {
  /** The current view mode. */
  readonly viewMode: ViewMode;
  /** Callback when the user changes the view mode. */
  readonly onChangeViewMode: (mode: ViewMode) => void;
}

/**
 * The {@link Header} component: Top navigation bar.
 *
 * @param props - The component props.
 * @returns The rendered header.
 */
function Header(props: HeaderProps): ReactNode {
  return (
    <header className="flex shrink-0 items-center justify-between border-b border-zinc-800 bg-zinc-950 px-3 py-2 sm:px-4">
      {/* Zone 1: Brand title */}
      <div className="flex items-center gap-2 overflow-hidden">
        <span className="truncate text-sm font-semibold text-zinc-100 sm:text-base">
          Aster Transpiler Studio
        </span>
        <span className="hidden shrink-0 rounded bg-zinc-800 px-1.5 py-0.5 font-mono text-[10px] uppercase tracking-wider text-zinc-400 sm:inline-block">
          v0.0.0
        </span>
      </div>

      {/* Zone 2: Navigation */}
      <nav
        aria-label="View Mode"
        className="flex items-center gap-0.5 rounded-lg border border-zinc-800 bg-zinc-900 p-0.5">
        <button
          type="button"
          onClick={() => props.onChangeViewMode("compiler")}
          className={`rounded-md px-2.5 py-1 text-xs font-medium transition-colors sm:px-3 ${
            props.viewMode === "compiler"
              ? "bg-zinc-700 text-zinc-100 shadow-sm"
              : "text-zinc-400 hover:text-zinc-200"
          }`}>
          Compiler
        </button>
        <button
          type="button"
          onClick={() => props.onChangeViewMode("amu-inspector")}
          className={`rounded-md px-2.5 py-1 text-xs font-medium transition-colors sm:px-3 ${
            props.viewMode === "amu-inspector"
              ? "bg-zinc-700 text-zinc-100 shadow-sm"
              : "text-zinc-400 hover:text-zinc-200"
          }`}>
          AMU Inspector
        </button>
        <button
          type="button"
          onClick={() => props.onChangeViewMode("stats")}
          className={`rounded-md px-2.5 py-1 text-xs font-medium transition-colors sm:px-3 ${
            props.viewMode === "stats"
              ? "bg-zinc-700 text-zinc-100 shadow-sm"
              : "text-zinc-400 hover:text-zinc-200"
          }`}>
          Stats
        </button>
      </nav>
    </header>
  );
}

/**
 * The props for the {@link CompilerToolbar} sub-component.
 */
interface CompilerToolbarProps {
  readonly packages: readonly PackageEntry[];
  readonly selectedPackage: string;
  readonly onSelectPackage: (name: string) => void;
  readonly emit: StudioEmitMode;
  readonly onChangeEmit: (mode: StudioEmitMode) => void;
  readonly compiling: boolean;
  readonly onCompile: () => void;
  readonly mobileTab: MobileWorkspaceTab;
  readonly onChangeMobileTab: (tab: MobileWorkspaceTab) => void;
  readonly diagnosticCount: number;
}

/**
 * The {@link CompilerToolbar} sub-component: handles package loading,
 * emit target mode, compile actions, and mobile panel toggling.
 */
function CompilerToolbar(props: CompilerToolbarProps): ReactNode {
  return (
    <div className="flex shrink-0 flex-wrap items-center justify-between gap-2 border-b border-zinc-800 bg-zinc-900/70 px-3 py-1.5 sm:px-4">
      {/* Mobile view switcher (visible on small/medium screens) */}
      <div className="flex items-center gap-1 rounded-md border border-zinc-700/60 bg-zinc-800/80 p-0.5 lg:hidden">
        <button
          type="button"
          onClick={() => props.onChangeMobileTab("editor")}
          className={`rounded px-2.5 py-1 text-xs font-medium transition-colors ${
            props.mobileTab === "editor"
              ? "bg-zinc-700 text-zinc-100 shadow-xs"
              : "text-zinc-400 hover:text-zinc-200"
          }`}>
          Code Editor
        </button>
        <button
          type="button"
          onClick={() => props.onChangeMobileTab("output")}
          className={`flex items-center gap-1 rounded px-2.5 py-1 text-xs font-medium transition-colors ${
            props.mobileTab === "output"
              ? "bg-zinc-700 text-zinc-100 shadow-xs"
              : "text-zinc-400 hover:text-zinc-200"
          }`}>
          <span>Output</span>
          {props.diagnosticCount > 0 && (
            <span className="rounded-full bg-red-500/20 px-1 py-0.2 font-mono text-[10px] text-red-300">
              {props.diagnosticCount}
            </span>
          )}
        </button>
      </div>

      {/* Package selector */}
      <div className="flex min-w-0 items-center gap-1.5">
        <label htmlFor="pkg-select" className="shrink-0 text-xs font-medium text-zinc-400">
          Package:
        </label>
        <select
          id="pkg-select"
          value={props.selectedPackage}
          onChange={(e) => props.onSelectPackage(e.target.value)}
          className="max-w-[140px] truncate rounded border border-zinc-700 bg-zinc-900 px-2 py-1 font-mono text-xs text-zinc-200 focus:border-sky-500 focus:outline-none sm:max-w-none">
          <option value="">— Custom Source —</option>
          {props.packages.map((p) => (
            <option key={p.name} value={p.name}>
              {p.name} {p.isGoodCode ? "" : "(bad)"}
            </option>
          ))}
        </select>
      </div>

      {/* Emit target & Compile trigger */}
      <div className="flex items-center gap-2">
        <div className="flex items-center gap-1.5">
          <label
            htmlFor="emit-select"
            className="hidden text-xs font-medium text-zinc-400 sm:inline">
            Emit:
          </label>
          <select
            id="emit-select"
            value={props.emit}
            onChange={(e) => props.onChangeEmit(e.target.value as StudioEmitMode)}
            className="rounded border border-zinc-700 bg-zinc-900 px-2 py-1 font-mono text-xs text-zinc-200 focus:border-sky-500 focus:outline-none">
            <option value="c">C Source</option>
            <option value="ast-json">AST (JSON)</option>
            <option value="ir-json">MIR (JSON)</option>
          </select>
        </div>

        <button
          type="button"
          onClick={props.onCompile}
          disabled={props.compiling}
          className="inline-flex min-h-[32px] min-w-[76px] items-center justify-center rounded bg-emerald-600 px-3.5 py-1 text-xs font-semibold text-white shadow-sm transition-colors hover:bg-emerald-500 active:bg-emerald-700 disabled:cursor-not-allowed disabled:bg-zinc-700 disabled:text-zinc-500">
          {props.compiling ? "Compiling…" : "Compile"}
        </button>
      </div>
    </div>
  );
}

/**
 * The props for the {@link OutputPanel} sub-component.
 */
interface OutputPanelProps {
  /** The active tab. */
  readonly activeTab: OutputTab;
  /** Callback when the user changes the active tab. */
  readonly onChangeTab: (tab: OutputTab) => void;
  /** The compile response (or `null` if no compile has been run). */
  readonly response: CompileResponse | null;
  /** Whether a compile is currently in progress. */
  readonly compiling: boolean;
  /** The error message from the compile request (or `null`). */
  readonly error: string | null;
}

/**
 * The {@link OutputPanel} sub-component: the tabbed output viewer for
 * Diagnostics, C source code, AST JSON, MIR JSON, and the MIR IR Inspector.
 *
 * @param props - The component props.
 * @returns The rendered output panel.
 */
function OutputPanel(props: OutputPanelProps): ReactNode {
  const tabs: ReadonlyArray<{ readonly id: OutputTab; readonly label: string }> = [
    { id: "diagnostics", label: "Diagnostics" },
    { id: "c", label: "C Output" },
    { id: "ast", label: "AST" },
    { id: "mir", label: "MIR" },
    { id: "ir-inspector", label: "IR Inspector" },
  ];

  const diagCount: number = props.response?.diagnostics.length ?? 0;
  const cFileCount: number = props.response ? Object.keys(props.response.cFiles).length : 0;
  const fnCount: number = props.response?.irJson
    ? (props.response.irJson as { modules: { functions: unknown[] }[] }).modules.reduce(
        (s, m) => s + m.functions.length,
        0,
      )
    : 0;

  return (
    <div className="flex h-full flex-col overflow-hidden bg-zinc-950">
      {/* Horizontally scrollable tab bar for mobile */}
      <div className="flex shrink-0 items-center gap-1 overflow-x-auto border-b border-zinc-800 bg-zinc-950 px-2 py-1">
        {tabs.map((tab) => {
          const active: boolean = tab.id === props.activeTab;
          let badge: string = "";
          if (tab.id === "diagnostics" && diagCount > 0) {
            badge = ` (${diagCount})`;
          } else if (tab.id === "c" && cFileCount > 0) {
            badge = ` (${cFileCount})`;
          } else if (tab.id === "ir-inspector" && fnCount > 0) {
            badge = ` (${fnCount})`;
          }
          return (
            <button
              key={tab.id}
              type="button"
              onClick={() => props.onChangeTab(tab.id)}
              className={`shrink-0 rounded px-2.5 py-1 text-xs font-medium whitespace-nowrap transition-colors sm:px-3 ${
                active
                  ? "bg-zinc-800 text-zinc-100 shadow-xs"
                  : "text-zinc-400 hover:bg-zinc-900 hover:text-zinc-200"
              }`}>
              {tab.label}
              {badge}
            </button>
          );
        })}
      </div>

      {/* Output content area */}
      <div
        className={`flex-1 ${
          props.activeTab === "ir-inspector" ? "overflow-hidden" : "overflow-auto"
        } bg-zinc-950`}>
        {props.compiling && (
          <div className="flex items-center gap-2 px-4 py-6 text-sm text-zinc-400">
            <svg className="h-4 w-4 animate-spin text-emerald-500" viewBox="0 0 24 24" fill="none">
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
            Compiling Aster source…
          </div>
        )}
        {!props.compiling && props.error !== null && (
          <div className="p-4 text-sm text-red-400">
            <div className="font-semibold">Compilation Error</div>
            <div className="mt-1 font-mono text-xs">{props.error}</div>
          </div>
        )}
        {!props.compiling && props.error === null && props.response === null && (
          <div className="p-4 text-sm text-zinc-500">
            Click &quot;Compile&quot; or select a test package to run the Aster transpiler.
          </div>
        )}
        {!props.compiling && props.error === null && props.response !== null && (
          <>
            {props.activeTab === "diagnostics" && (
              <DiagnosticList diagnostics={props.response.diagnostics} />
            )}
            {props.activeTab === "c" && <CFileViewer files={props.response.cFiles} />}
            {props.activeTab === "ast" && (
              <div className="p-3">
                {props.response.astJson === null ? (
                  <div className="text-sm text-zinc-500">
                    No AST JSON available. Set &quot;Emit&quot; to &quot;AST (JSON)&quot; and
                    recompile.
                  </div>
                ) : (
                  <JsonTree value={props.response.astJson} label="ast" defaultExpanded />
                )}
              </div>
            )}
            {props.activeTab === "mir" && (
              <div className="p-3">
                {props.response.irJson === null ? (
                  <div className="text-sm text-zinc-500">
                    No MIR JSON available. Set &quot;Emit&quot; to &quot;MIR (JSON)&quot; and
                    recompile.
                  </div>
                ) : (
                  <JsonTree value={props.response.irJson} label="mir" defaultExpanded />
                )}
              </div>
            )}
            {props.activeTab === "ir-inspector" && <IrInspector response={props.response} />}
          </>
        )}
      </div>

      {/* Status Bar */}
      {props.response !== null && (
        <div className="flex shrink-0 flex-wrap items-center gap-x-2.5 gap-y-0.5 border-t border-zinc-800 bg-zinc-950 px-3 py-1 font-mono text-[10px] text-zinc-500">
          <span className={props.response.ok ? "text-emerald-400" : "text-red-400"}>
            exit={props.response.exitCode} ({props.response.ok ? "OK" : "FAILED"})
          </span>
          <span>·</span>
          <span>{props.response.durationMs}ms</span>
          <span>·</span>
          <span>emit={props.response.emit}</span>
          <span>·</span>
          <span className="truncate max-w-[200px] sm:max-w-none">
            ws={props.response.workspaceDir}
          </span>
        </div>
      )}
    </div>
  );
}

/**
 * The {@link App} component: the root of the Studio UI.
 *
 * @returns The rendered app.
 */
export function App(): ReactNode {
  const [source, setSource] = useState<string>(DEFAULT_SOURCE);
  const [packages, setPackages] = useState<readonly PackageEntry[]>([]);
  const [selectedPackage, setSelectedPackage] = useState<string>("");
  const [emit, setEmit] = useState<StudioEmitMode>("c");
  const [compiling, setCompiling] = useState<boolean>(false);
  const [response, setResponse] = useState<CompileResponse | null>(null);
  const [error, setError] = useState<string | null>(null);
  const [activeTab, setActiveTab] = useState<OutputTab>("diagnostics");
  const [viewMode, setViewMode] = useState<ViewMode>("compiler");
  const [mobileTab, setMobileTab] = useState<MobileWorkspaceTab>("editor");

  // On mount, fetch the prewritten packages list.
  useEffect(() => {
    let cancelled: boolean = false;
    void listPackages().then((result) => {
      if (cancelled) {
        return;
      }
      if (result.ok) {
        setPackages(result.value.packages);
      } else {
        setError(`Failed to load packages: ${result.message}`);
      }
    });
    return () => {
      cancelled = true;
    };
  }, []);

  // When the user selects a package, fetch its source and load it into
  // the editor.
  const onSelectPackage = useCallback((name: string) => {
    setSelectedPackage(name);
    if (name === "") {
      return;
    }
    void fetchPackageSource(name).then((result) => {
      if (result.ok) {
        setSource(result.value.source);
      } else {
        setError(`Failed to load package ${name}: ${result.message}`);
      }
    });
  }, []);

  // When the user changes the emit mode, automatically switch the
  // active output tab to the matching panel.
  const onChangeEmit = useCallback((mode: StudioEmitMode) => {
    setEmit(mode);
    if (mode === "c") {
      setActiveTab("c");
    } else if (mode === "ast-json") {
      setActiveTab("ast");
    } else if (mode === "ir-json") {
      setActiveTab("mir");
    }
  }, []);

  // Compile the current source.
  const onCompile = useCallback(() => {
    setCompiling(true);
    setError(null);
    const targetPkg: string | undefined = selectedPackage.length > 0 ? selectedPackage : undefined;
    void compileSource(source, emit, targetPkg)
      .then((result) => {
        if (result.ok) {
          const resp: CompileResponse = result.value;
          setResponse(resp);
          // Auto-switch to the diagnostics tab if there are any errors/warnings.
          if (resp.diagnostics.length > 0) {
            setActiveTab("diagnostics");
          } else if (resp.emit === "c") {
            setActiveTab("c");
          } else if (resp.emit === "ast-json") {
            setActiveTab("ast");
          } else if (resp.emit === "ir-json") {
            setActiveTab("mir");
          }
          // On mobile viewports, automatically switch to output tab
          // so user immediately sees results.
          setMobileTab("output");
        } else {
          setError(result.message);
          setMobileTab("output");
        }
      })
      .finally(() => {
        setCompiling(false);
      });
  }, [source, emit, selectedPackage]);

  const diagnosticCount: number = response?.diagnostics.length ?? 0;

  // Memoize the layout to avoid unnecessary re-renders.
  const layout = useMemo<ReactNode>(
    () => (
      <div className="flex h-screen w-screen flex-col overflow-hidden bg-zinc-950 text-zinc-100">
        <Header viewMode={viewMode} onChangeViewMode={setViewMode} />

        {viewMode === "compiler" ? (
          <div className="flex flex-1 flex-col overflow-hidden">
            <CompilerToolbar
              packages={packages}
              selectedPackage={selectedPackage}
              onSelectPackage={onSelectPackage}
              emit={emit}
              onChangeEmit={onChangeEmit}
              compiling={compiling}
              onCompile={onCompile}
              mobileTab={mobileTab}
              onChangeMobileTab={setMobileTab}
              diagnosticCount={diagnosticCount}
            />

            <main className="flex flex-1 overflow-hidden">
              {/* Left pane: Source Editor (responsive: toggle on mobile, split on lg) */}
              <section
                className={`${
                  mobileTab === "editor" ? "flex" : "hidden"
                } w-full flex-col border-zinc-800 lg:flex lg:w-1/2 lg:border-r`}>
                <div className="shrink-0 border-b border-zinc-800 bg-zinc-900/50 px-3 py-1 font-mono text-[10px] uppercase tracking-wider text-zinc-500">
                  Source: {selectedPackage ? `${selectedPackage}.aster` : "main.aster"}
                </div>
                <div className="flex-1 overflow-hidden">
                  <SourceEditor value={source} onChange={setSource} />
                </div>
              </section>

              {/* Right pane: Output Panel (responsive: toggle on mobile, split on lg) */}
              <section
                className={`${
                  mobileTab === "output" ? "flex" : "hidden"
                } w-full flex-col lg:flex lg:w-1/2`}>
                <OutputPanel
                  activeTab={activeTab}
                  onChangeTab={setActiveTab}
                  response={response}
                  compiling={compiling}
                  error={error}
                />
              </section>
            </main>
          </div>
        ) : viewMode === "amu-inspector" ? (
          <main className="flex flex-1 overflow-hidden">
            <AmuDumpViewer className="w-full" />
          </main>
        ) : (
          <main className="flex flex-1 overflow-hidden">
            <StatsDashboard className="w-full" />
          </main>
        )}
      </div>
    ),
    [
      packages,
      selectedPackage,
      onSelectPackage,
      emit,
      onChangeEmit,
      compiling,
      onCompile,
      source,
      activeTab,
      response,
      error,
      viewMode,
      mobileTab,
      diagnosticCount,
    ],
  );

  return layout;
}
