/**
 * @file clean.ts
 * @module aster.studio.scripts.clean
 *
 * Removes build artifacts from the project tree:
 *
 * - `dist/` — the Vite build output (`dist/ui/`) and the esbuild
 *   server bundle (`dist/server.mjs`).
 * - `build/` — the per-package C-codegen output produced by `asterc build`.
 * - `.aster-cache/` — the AMU / SRI cache directory.
 * - `node_modules/.cache/` — the Vite / esbuild cache.
 *
 * Usage: `npm run clean`
 *
 * The script is intentionally conservative: it only removes paths that
 * are either git-ignored or are reproducible build artifacts. It does
 * NOT touch `src/`, `package.json`, `tsconfig.json`, or any source
 * file.
 */

import { rm, stat } from "node:fs/promises";
import { resolve } from "node:path";

/**
 * The absolute path to the project root.
 */
const PROJECT_ROOT: string = resolve(import.meta.dirname ?? ".", "..");

/**
 * The list of paths to remove. Each path is resolved relative to the
 * project root.
 */
const TARGETS: readonly string[] = ["dist", "build", ".aster-cache", "node_modules/.cache", "tmp"];

/**
 * Check whether a path exists on disk.
 *
 * @param p - The absolute path.
 * @returns `true` if the path exists.
 */
async function pathExists(p: string): Promise<boolean> {
  try {
    await stat(p);
    return true;
  } catch {
    return false;
  }
}

/**
 * Remove a path if it exists, logging the outcome.
 *
 * @param rel - The project-relative path.
 */
async function cleanTarget(rel: string): Promise<void> {
  const abs: string = resolve(PROJECT_ROOT, rel);
  if (!(await pathExists(abs))) {
    process.stdout.write(`[clean] skip (not present): ${rel}\n`);
    return;
  }
  try {
    await rm(abs, { recursive: true, force: true });
    process.stdout.write(`[clean] removed: ${rel}\n`);
  } catch (e) {
    const msg: string = e instanceof Error ? e.message : String(e);
    process.stderr.write(`[clean] failed to remove ${rel}: ${msg}\n`);
  }
}

/**
 * The script entry point.
 */
async function main(): Promise<void> {
  process.stdout.write("[clean] removing build artifacts...\n");
  for (const target of TARGETS) {
    await cleanTarget(target);
  }
  process.stdout.write("[clean] done.\n");
}

void main();
