/**
 * @file StatsDashboard.tsx
 * @module aster.studio.ui.components.stats_dashboard
 *
 * Renders a project-wide statistics dashboard for the Aster Transpiler.
 *
 * Aggregates data from the `GET /api/stats` endpoint into a visual
 * overview:
 *  - Compiler source size (files, lines).
 *  - Test package coverage (good code vs bad code, source lines).
 *  - Library package inventory.
 *  - AMU format version.
 *
 * This view helps developers quickly assess the project's scale and
 * health at a glance.
 */

import { useState, useEffect } from "react";
import { fetchStats, type StatsResponse, type ApiResult } from "../api";

/**
 * The props for the {@link StatsDashboard} component.
 */
export interface StatsDashboardProps {
  /** Optional CSS class name appended to the root container. */
  readonly className?: string;
}

/**
 * Format a number with thousands separators.
 *
 * @param n - The number.
 * @returns The formatted string (e.g. "1,234").
 */
function formatNumber(n: number): string {
  return n.toLocaleString("en-US");
}

/**
 * A single stat card with a label, value, and optional subtitle.
 */
function StatCard(props: {
  readonly label: string;
  readonly value: string;
  readonly subtitle?: string;
  readonly accent?: "sky" | "emerald" | "amber" | "purple" | "rose";
}): React.ReactElement {
  const accentClass: string =
    props.accent === "sky"
      ? "border-sky-800 bg-sky-950/30"
      : props.accent === "emerald"
        ? "border-emerald-800 bg-emerald-950/30"
        : props.accent === "amber"
          ? "border-amber-800 bg-amber-950/30"
          : props.accent === "purple"
            ? "border-purple-800 bg-purple-950/30"
            : props.accent === "rose"
              ? "border-rose-800 bg-rose-950/30"
              : "border-zinc-800 bg-zinc-900/50";
  const valueColor: string =
    props.accent === "sky"
      ? "text-sky-300"
      : props.accent === "emerald"
        ? "text-emerald-300"
        : props.accent === "amber"
          ? "text-amber-300"
          : props.accent === "purple"
            ? "text-purple-300"
            : props.accent === "rose"
              ? "text-rose-300"
              : "text-zinc-200";
  return (
    <div className={`rounded-lg border p-4 ${accentClass}`}>
      <div className="text-[10px] font-mono uppercase tracking-wider text-zinc-500">
        {props.label}
      </div>
      <div className={`mt-1 font-mono text-2xl font-bold ${valueColor}`}>{props.value}</div>
      {props.subtitle !== undefined && (
        <div className="mt-0.5 text-xs text-zinc-500">{props.subtitle}</div>
      )}
    </div>
  );
}

/**
 * The {@link StatsDashboard} component.
 *
 * @param props - The component props.
 * @returns The React element.
 */
export function StatsDashboard(props: StatsDashboardProps): React.ReactElement {
  const [stats, setStats] = useState<StatsResponse | null>(null);
  const [loading, setLoading] = useState<boolean>(true);
  const [error, setError] = useState<string | null>(null);

  useEffect(() => {
    let cancelled: boolean = false;
    void (async (): Promise<void> => {
      const result: ApiResult<StatsResponse> = await fetchStats();
      if (cancelled) {
        return;
      }
      if (result.ok) {
        setStats(result.value);
      } else {
        setError(result.message);
      }
      setLoading(false);
    })();
    return () => {
      cancelled = true;
    };
  }, []);

  if (loading) {
    return (
      <div className={`flex h-full items-center justify-center ${props.className ?? ""}`}>
        <div className="flex items-center gap-2 text-sm text-zinc-500">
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
          Loading project statistics…
        </div>
      </div>
    );
  }

  if (error !== null) {
    return (
      <div className={`flex h-full items-center justify-center p-4 ${props.className ?? ""}`}>
        <div className="max-w-md rounded-lg border border-red-800 bg-red-950/50 p-4 text-sm text-red-300">
          <div className="mb-1 font-semibold">Failed to load stats</div>
          <div className="font-mono text-xs">{error}</div>
        </div>
      </div>
    );
  }

  if (stats === null) {
    return <div className="p-4 text-sm text-zinc-500">No stats available.</div>;
  }

  const goodCodePkgs: number = stats.testPackages.filter((p) => p.isGoodCode).length;
  const badCodePkgs: number = stats.testPackages.length - goodCodePkgs;
  const totalSourceLines: number = stats.testPackages.reduce((s, p) => s + p.sourceLines, 0);
  const totalSourceBytes: number = stats.testPackages.reduce((s, p) => s + p.sourceBytes, 0);

  return (
    <div className={`h-full overflow-auto ${props.className ?? ""}`}>
      <div className="mx-auto max-w-5xl p-6">
        {/* Header */}
        <div className="mb-6">
          <h2 className="text-lg font-semibold text-zinc-100">Project Statistics</h2>
          <p className="mt-1 text-sm text-zinc-500">
            Aggregate view of the Aster Transpiler codebase, test packages, and library packages.
          </p>
        </div>

        {/* Top-level stat cards */}
        <div className="grid grid-cols-2 gap-4 sm:grid-cols-3 lg:grid-cols-5">
          <StatCard
            label="Compiler Files"
            value={formatNumber(stats.compilerFileCount)}
            subtitle=".ts source files"
            accent="sky"
          />
          <StatCard
            label="Compiler Lines"
            value={formatNumber(stats.compilerTotalLines)}
            subtitle="total lines of code"
            accent="emerald"
          />
          <StatCard
            label="Test Packages"
            value={formatNumber(stats.testPackageCount)}
            subtitle={`${goodCodePkgs} good · ${badCodePkgs} bad`}
            accent="amber"
          />
          <StatCard
            label="Library Packages"
            value={formatNumber(stats.libraryPackageCount)}
            subtitle="core + std + external"
            accent="purple"
          />
          <StatCard
            label="AMU Version"
            value={`v${stats.amuVersion}`}
            subtitle="binary format"
            accent="rose"
          />
        </div>

        {/* Test packages detail */}
        <div className="mt-8">
          <h3 className="mb-3 text-sm font-semibold text-zinc-300">Test Packages</h3>
          <div className="overflow-hidden rounded-lg border border-zinc-800">
            <table className="w-full text-sm">
              <thead>
                <tr className="border-b border-zinc-800 bg-zinc-900/50">
                  <th className="px-4 py-2 text-left text-xs font-medium text-zinc-500">Name</th>
                  <th className="px-4 py-2 text-left text-xs font-medium text-zinc-500">Type</th>
                  <th className="px-4 py-2 text-right text-xs font-medium text-zinc-500">Lines</th>
                  <th className="px-4 py-2 text-right text-xs font-medium text-zinc-500">Size</th>
                </tr>
              </thead>
              <tbody>
                {stats.testPackages.map((pkg) => (
                  <tr
                    key={pkg.name}
                    className="border-b border-zinc-800/50 last:border-0 hover:bg-zinc-800/30">
                    <td className="px-4 py-2 font-mono text-zinc-200">{pkg.name}</td>
                    <td className="px-4 py-2">
                      {pkg.isGoodCode ? (
                        <span className="rounded bg-emerald-900/60 px-1.5 py-0.5 text-[10px] font-mono text-emerald-300">
                          good
                        </span>
                      ) : (
                        <span className="rounded bg-red-900/60 px-1.5 py-0.5 text-[10px] font-mono text-red-300">
                          bad
                        </span>
                      )}
                    </td>
                    <td className="px-4 py-2 text-right font-mono text-zinc-300">
                      {formatNumber(pkg.sourceLines)}
                    </td>
                    <td className="px-4 py-2 text-right font-mono text-zinc-500">
                      {formatNumber(pkg.sourceBytes)} B
                    </td>
                  </tr>
                ))}
                <tr className="bg-zinc-900/50 font-semibold">
                  <td className="px-4 py-2 text-zinc-300" colSpan={2}>
                    Total
                  </td>
                  <td className="px-4 py-2 text-right font-mono text-zinc-200">
                    {formatNumber(totalSourceLines)}
                  </td>
                  <td className="px-4 py-2 text-right font-mono text-zinc-400">
                    {formatNumber(totalSourceBytes)} B
                  </td>
                </tr>
              </tbody>
            </table>
          </div>
        </div>

        {/* Library packages detail */}
        <div className="mt-8">
          <h3 className="mb-3 text-sm font-semibold text-zinc-300">Library Packages</h3>
          <div className="grid grid-cols-1 gap-3 sm:grid-cols-2">
            {stats.libraryPackages.map((pkg) => (
              <div key={pkg.name} className="rounded-lg border border-zinc-800 bg-zinc-900/50 p-3">
                <div className="flex items-center gap-2">
                  <span className="rounded bg-purple-900/60 px-1.5 py-0.5 text-[10px] font-mono text-purple-300">
                    lib
                  </span>
                  <span className="font-mono text-sm font-semibold text-zinc-200">{pkg.name}</span>
                </div>
                <p className="mt-1.5 text-xs text-zinc-500">{pkg.description}</p>
              </div>
            ))}
          </div>
        </div>

        {/* Footer */}
        <div className="mt-8 border-t border-zinc-800 pt-4 text-center text-xs text-zinc-600">
          Aster Transpiler Studio · Statistics gathered from the compiler source tree and prewritten
          test packages.
        </div>
      </div>
    </div>
  );
}
