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
 * - `src/libaster/test/<package>/build/` — C-codegen output produced
 *   when an Aster test package under `src/libaster/test` is built in
 *   place. Only the `build` subdirectory of an *immediate* child of
 *   `src/libaster/test` is removed; nested paths and source files are
 *   left untouched.
 *
 * Usage: `npm run clean`
 *
 * The script is intentionally conservative: it only removes paths that
 * are either git-ignored or are reproducible build artifacts. It does
 * NOT touch `src/`, `package.json`, `tsconfig.json`, or any source
 * file.
 */

import type { Dirent } from "node:fs";
import { readdir, rm, stat } from "node:fs/promises";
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
 * Project-relative directory that holds first-party Aster test packages.
 * Each immediate subdirectory may contain a `build/` folder produced by
 * `asterc build`.
 */
const LIBASTER_TEST_DIR: string = "src/libaster/test";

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
 * Remove `build/` directories that sit immediately under a first-level
 * subdirectory of `src/libaster/test`.
 *
 * Only `src/libaster/test/<package>/build` is considered. Nested
 * `build/` folders deeper in the tree, and a `build/` folder directly
 * under `src/libaster/test` itself, are left untouched.
 */
async function cleanLibasterTestBuildFolders(): Promise<void> {
  const testRootAbs: string = resolve(PROJECT_ROOT, LIBASTER_TEST_DIR);
  if (!(await pathExists(testRootAbs))) {
    process.stdout.write(`[clean] skip (not present): ${LIBASTER_TEST_DIR}\n`);
    return;
  }

  let entries: Dirent[];
  try {
    entries = await readdir(testRootAbs, { withFileTypes: true });
  } catch (e) {
    const msg: string = e instanceof Error ? e.message : String(e);
    process.stderr.write(`[clean] failed to list ${LIBASTER_TEST_DIR}: ${msg}\n`);
    return;
  }

  for (const entry of entries) {
    if (!entry.isDirectory()) {
      continue;
    }
    const rel: string = `${LIBASTER_TEST_DIR}/${entry.name}/build`;
    await cleanTarget(rel);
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
  await cleanLibasterTestBuildFolders();
  process.stdout.write("[clean] done.\n");
}

void main();
