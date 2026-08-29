/**
 * @file benchmark-borrow.ts
 * @module asterc.scripts.benchmark_borrow
 *
 * Standalone borrow-check benchmark script (`npm run benchmark:borrow`).
 *
 * Runs an in-process build of each benchmark case through the full
 * demand-driven pipeline (`Driver` + `QueryOrchestrator`) and reports the
 * wall-clock elapsed time and MIR-function count. The borrow-check phase
 * is exercised as part of `mir_of_module` aggregation (§14.10 / §18.5).
 */

import { performance } from "node:perf_hooks";
import { resolve } from "node:path";
import { DiagnosticEngine } from "../src/compiler/driver/DiagnosticEngine.ts";
import { Workspace } from "../src/compiler/driver/Workspace.ts";
import { CacheManager } from "../src/compiler/driver/CacheManager.ts";
import { Driver } from "../src/compiler/driver/Driver.ts";
import { QueryOrchestrator, type BuildResult } from "../src/compiler/driver/QueryOrchestrator.ts";
import { DEFAULT_CONFIG } from "../src/compiler/main.ts";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";

type BenchmarkCase = {
  readonly name: string;
  readonly target: string;
  readonly iterations: number;
};

const BENCHMARK_CASES: readonly BenchmarkCase[] = [
  {
    name: "const_fun_quick_test",
    target: "src/libaster/test/const_fun_quick_test",
    iterations: 3,
  },
  {
    name: "comprehensive_good_code",
    target: "src/libaster/test/comprehensive_good_code",
    iterations: 2,
  },
];

async function benchmarkCase(testCase: BenchmarkCase): Promise<void> {
  const target: string = resolve(testCase.target);
  let bestMs: number = Number.POSITIVE_INFINITY;
  let lastBuild: BuildResult | null = null;
  let lastSummary: string = "";
  for (let iteration: number = 0; iteration < testCase.iterations; iteration += 1) {
    const cacheRoot: string = mkdtempSync(`${tmpdir()}/aster-bench-`);
    try {
      const workspace: Workspace = new Workspace();
      const engine: DiagnosticEngine = new DiagnosticEngine(200, (fid: number) =>
        workspace.resolveFilePath(fid),
      );
      const cache: CacheManager = new CacheManager(cacheRoot, engine);
      cache.primeFromDisk();
      const driver: Driver = new Driver(cache, engine);
      const config = {
        ...DEFAULT_CONFIG,
        command: "build" as const,
        target,
        emit: "amu" as const,
        denyDependencySource: false,
        amuCacheRoot: cacheRoot,
        maxErrors: 200,
        format: "human" as const,
      };
      const orchestrator: QueryOrchestrator = new QueryOrchestrator(
        driver,
        workspace,
        engine,
        config,
      );
      orchestrator.registerProviders();
      const start: number = performance.now();
      const build: BuildResult = await orchestrator.run();
      const elapsedMs: number = performance.now() - start;
      if (elapsedMs < bestMs) {
        bestMs = elapsedMs;
      }
      lastBuild = build;
      lastSummary = build.summary;
    } finally {
      try {
        rmSync(cacheRoot, { recursive: true, force: true });
      } catch {
        // best-effort cleanup
      }
    }
  }
  if (lastBuild === null) {
    process.stderr.write(`${testCase.name}: no build completed\n`);
    process.exitCode = 1;
    return;
  }
  const exitOk: boolean = lastBuild.exitCode === 0;
  process.stdout.write(
    `${testCase.name}: ${bestMs.toFixed(2)}ms best-of-${String(testCase.iterations)} ` +
      `(exit=${String(lastBuild.exitCode)}, ${exitOk ? "OK" : "FAILED"})\n` +
      `  ${lastSummary}\n`,
  );
}

async function main(): Promise<void> {
  for (const testCase of BENCHMARK_CASES) {
    await benchmarkCase(testCase);
  }
}

void main();
