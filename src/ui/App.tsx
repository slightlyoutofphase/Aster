/**
 * @file App.tsx
 * @module aster.studio.ui.app
 *
 * The root component for the Aster Transpiler Studio React UI.
 *
 * Layout:
 *
 * ```
 * ┌─────────────────────────────────────────────────────────────┐
 * │ Header: title + Load Package dropdown + Emit mode + Compile │
 * ├──────────────────────┬──────────────────────────────────────┤
 * │                      │ Output panel (right):                 │
 * │ Source editor (left) │ ┌─ Tabs ──────────────────────────┐  │
 * │                      │ │ Diagnostics | C | AST | MIR     │  │
 * │                      │ ├─────────────────────────────────┤  │
 * │                      │ │ Tab content (scrollable)        │  │
 * │                      │ └─────────────────────────────────┘  │
 * └──────────────────────┴──────────────────────────────────────┘
 * ```
 *
 * The user enters Aster source in the left editor (or loads a
 * prewritten package from the dropdown), selects an emit mode
 * (`c`, `ast-json`, or `ir-json`), and clicks "Compile". The compile
 * request is sent to the Studio Express server
 * (`src/server/StudioServer.ts`), which spawns the `asterc` CLI as an
 * external process (§21.3) and returns the structured response. The
 * right panel switches between Diagnostics, C output, AST tree, and
 * MIR tree based on the response's `emit` mode.
 *
 * The UI is fully airgapped from the compiler (§21.1): it never
 * imports anything from `src/compiler/`. It only knows the JSON
 * response shape declared in {@link api}.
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
 * The top-level view mode: the compiler workspace (source editor +
 * output panel), the AMU binary format inspector (dump viewer for
 * library packages), or the project statistics dashboard.
 */
type ViewMode = "compiler" | "amu-inspector" | "stats";

/**
 * The tab identifiers for the right-hand output panel.
 */
type OutputTab = "diagnostics" | "c" | "ast" | "mir" | "ir-inspector";

/**
 * The default source code shown when the Studio UI first loads. A
 * minimal "hello world" Aster program that exercises the `println`
 * builtin.
 */
const DEFAULT_SOURCE: string = `fun main(): Void
  do
    println("Hello from Aster!")
  end
`;

/**
 * The props for the {@link Header} sub-component.
 */
interface HeaderProps {
  /** The list of prewritten packages. */
  readonly packages: readonly PackageEntry[];
  /** The currently-selected package name (or `""` for none). */
  readonly selectedPackage: string;
  /** Callback when the user selects a package. */
  readonly onSelectPackage: (name: string) => void;
  /** The currently-selected emit mode. */
  readonly emit: StudioEmitMode;
  /** Callback when the user changes the emit mode. */
  readonly onChangeEmit: (mode: StudioEmitMode) => void;
  /** Whether a compile is currently in progress. */
  readonly compiling: boolean;
  /** Callback when the user clicks "Compile". */
  readonly onCompile: () => void;
  /** The current view mode. */
  readonly viewMode: ViewMode;
  /** Callback when the user changes the view mode. */
  readonly onChangeViewMode: (mode: ViewMode) => void;
}

/**
 * The {@link Header} sub-component: the top bar with the package
 * selector, emit-mode selector, compile button, and view-mode toggle.
 *
 * @param props - The component props.
 * @returns The rendered header.
 */
function Header(props: HeaderProps): ReactNode {
  return (
    <header className="flex shrink-0 items-center gap-3 border-b border-zinc-800 bg-zinc-950 px-4 py-2">
      <div className="flex items-center gap-2">
        <span className="text-base font-semibold text-zinc-100">Aster Transpiler Studio</span>
        <span className="rounded bg-zinc-800 px-1.5 py-0.5 text-[10px] font-mono uppercase tracking-wider text-zinc-400">
          v0.0.0
        </span>
      </div>
      {/* View mode toggle */}
      <div className="flex items-center gap-0.5 rounded-lg border border-zinc-800 bg-zinc-900 p-0.5">
        <button
          type="button"
          onClick={() => props.onChangeViewMode("compiler")}
          className={`rounded-md px-3 py-1 text-xs font-medium transition-colors ${
            props.viewMode === "compiler"
              ? "bg-zinc-700 text-zinc-100"
              : "text-zinc-400 hover:text-zinc-200"
          }`}>
          Compiler
        </button>
        <button
          type="button"
          onClick={() => props.onChangeViewMode("amu-inspector")}
          className={`rounded-md px-3 py-1 text-xs font-medium transition-colors ${
            props.viewMode === "amu-inspector"
              ? "bg-zinc-700 text-zinc-100"
              : "text-zinc-400 hover:text-zinc-200"
          }`}>
          AMU Inspector
        </button>
        <button
          type="button"
          onClick={() => props.onChangeViewMode("stats")}
          className={`rounded-md px-3 py-1 text-xs font-medium transition-colors ${
            props.viewMode === "stats"
              ? "bg-zinc-700 text-zinc-100"
              : "text-zinc-400 hover:text-zinc-200"
          }`}>
          Stats
        </button>
      </div>
      {props.viewMode === "compiler" && (
        <>
          <div className="ml-2 flex items-center gap-2">
            <label htmlFor="pkg-select" className="text-xs font-medium text-zinc-400">
              Load Package:
            </label>
            <select
              id="pkg-select"
              value={props.selectedPackage}
              onChange={(e) => props.onSelectPackage(e.target.value)}
              className="rounded border border-zinc-700 bg-zinc-900 px-2 py-1 text-xs text-zinc-200">
              <option value="">— none —</option>
              {props.packages.map((p) => (
                <option key={p.name} value={p.name}>
                  {p.name} {p.isGoodCode ? "" : "(bad code)"}
                </option>
              ))}
            </select>
          </div>
          <div className="ml-auto flex items-center gap-2">
            <label htmlFor="emit-select" className="text-xs font-medium text-zinc-400">
              Emit:
            </label>
            <select
              id="emit-select"
              value={props.emit}
              onChange={(e) => props.onChangeEmit(e.target.value as StudioEmitMode)}
              className="rounded border border-zinc-700 bg-zinc-900 px-2 py-1 text-xs text-zinc-200">
              <option value="c">C source</option>
              <option value="ast-json">AST (JSON)</option>
              <option value="ir-json">MIR (JSON)</option>
            </select>
            <button
              type="button"
              onClick={props.onCompile}
              disabled={props.compiling}
              className="rounded bg-emerald-600 px-4 py-1 text-xs font-semibold text-white transition-colors hover:bg-emerald-500 disabled:cursor-not-allowed disabled:bg-zinc-700 disabled:text-zinc-500">
              {props.compiling ? "Compiling..." : "Compile"}
            </button>
          </div>
        </>
      )}
    </header>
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
 * The {@link OutputPanel} sub-component: the right-hand output panel
 * with tabs for Diagnostics, C, AST, and MIR.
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
    <div className="flex h-full flex-col">
      <div className="flex shrink-0 items-center gap-1 border-b border-zinc-800 bg-zinc-950 px-2 py-1">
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
              className={`rounded px-3 py-1 text-xs font-medium transition-colors ${
                active
                  ? "bg-zinc-800 text-zinc-100"
                  : "text-zinc-400 hover:bg-zinc-900 hover:text-zinc-200"
              }`}>
              {tab.label}
              {badge}
            </button>
          );
        })}
      </div>
      <div
        className={`flex-1 ${props.activeTab === "ir-inspector" ? "overflow-hidden" : "overflow-auto"} bg-zinc-950`}>
        {props.compiling && <div className="px-3 py-4 text-sm text-zinc-400">Compiling...</div>}
        {!props.compiling && props.error !== null && (
          <div className="px-3 py-4 text-sm text-red-400">Error: {props.error}</div>
        )}
        {!props.compiling && props.error === null && props.response === null && (
          <div className="px-3 py-4 text-sm text-zinc-500">
            Click "Compile" to run the transpiler.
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
                    No AST JSON available. Set "Emit" to "AST (JSON)" and recompile.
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
                    No MIR JSON available. Set "Emit" to "MIR (JSON)" and recompile.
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
      {props.response !== null && (
        <div className="shrink-0 border-t border-zinc-800 bg-zinc-950 px-3 py-1 text-[10px] font-mono text-zinc-500">
          exit={props.response.exitCode} · {props.response.durationMs}ms · emit=
          {props.response.emit} · {props.response.ok ? "OK" : "FAILED"} · ws=
          {props.response.workspaceDir}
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
    void compileSource(source, emit)
      .then((result) => {
        if (result.ok) {
          const resp: CompileResponse = result.value;
          setResponse(resp);
          // Auto-switch to the diagnostics tab if there are any.
          if (resp.diagnostics.length > 0) {
            setActiveTab("diagnostics");
          } else if (resp.emit === "c") {
            setActiveTab("c");
          } else if (resp.emit === "ast-json") {
            setActiveTab("ast");
          } else if (resp.emit === "ir-json") {
            setActiveTab("mir");
          }
        } else {
          setError(result.message);
        }
      })
      .finally(() => {
        setCompiling(false);
      });
  }, [source, emit]);

  // Memoize the layout to avoid unnecessary re-renders.
  const layout = useMemo<ReactNode>(
    () => (
      <div className="flex h-screen w-screen flex-col">
        <Header
          packages={packages}
          selectedPackage={selectedPackage}
          onSelectPackage={onSelectPackage}
          emit={emit}
          onChangeEmit={onChangeEmit}
          compiling={compiling}
          onCompile={onCompile}
          viewMode={viewMode}
          onChangeViewMode={setViewMode}
        />
        {viewMode === "compiler" ? (
          <main className="flex flex-1 overflow-hidden">
            <section className="flex w-1/2 flex-col border-r border-zinc-800">
              <div className="shrink-0 border-b border-zinc-800 bg-zinc-900/50 px-3 py-1 text-[10px] font-mono uppercase tracking-wider text-zinc-500">
                Source
              </div>
              <div className="flex-1 overflow-hidden">
                <SourceEditor value={source} onChange={setSource} />
              </div>
            </section>
            <section className="flex w-1/2 flex-col">
              <OutputPanel
                activeTab={activeTab}
                onChangeTab={setActiveTab}
                response={response}
                compiling={compiling}
                error={error}
              />
            </section>
          </main>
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
    ],
  );

  return layout;
}
