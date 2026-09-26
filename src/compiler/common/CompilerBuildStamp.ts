/**
 * @file CompilerBuildStamp.ts
 * @module asterc.common.compiler_build_stamp
 *
 * Content fingerprint of the running compiler generation.
 *
 * The AMU cache keys entries by the Package Identity Hash (Spec §14.6.5),
 * which covers a package's manifest and `.aster` sources but nothing about
 * the compiler that translated them. Without a compiler-generation axis, a
 * transpiler fix that changes translation behavior (MIR construction, CTFE
 * folding baked into the IR, borrow-check results recorded in the IR)
 * leaves warm `.aster-cache` AMUs from the previous compiler behavior
 * "valid", and stale pre-fix artifacts are silently linked.
 *
 * {@link compilerBuildStamp} supplies the missing axis: a deterministic
 * SHA-256 fingerprint over the sorted byte content of
 *  - every TypeScript source file under `src/compiler` (the compiler), and
 *  - every C header under `src/libaster/c_runtime` (the runtime headers the
 *    backend embeds into generated programs).
 *
 * Cache consumers pair this stamp with each on-disk AMU directory (see
 * {@link COMPILER_STAMP_SIDECAR_FILENAME}) and accept an artifact only when
 * its recorded stamp equals the running compiler's stamp. The stamp is a
 * generation tag, not a semver: any byte-level change to the hashed trees —
 * including a fix that does not alter emitted code — produces a new
 * generation, which costs one rebuild and can never produce a stale hit.
 *
 * The fingerprint is computed lazily on first use and memoized for the
 * process lifetime: within one compiler invocation every cache decision must
 * observe the same generation. Traversal is deterministic (sorted entries,
 * POSIX-style relative path keys, symlinks skipped); an unreadable file or
 * subtree contributes an explicit marker entry instead of failing the
 * compile, so the stamp stays deterministic while honestly reflecting that
 * the tree was not fully readable. If the hashed trees are absent entirely
 * (as in a deployment that ships only compiled output), the stamp
 * degenerates to the fingerprint of the empty input, which is still distinct
 * from any stamp a source tree produces.
 */

import { createHash } from "node:crypto";
import { readdirSync, readFileSync } from "node:fs";
import type { Dirent } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

/**
 * Name of the per-cache-directory sidecar file that records the build stamp
 * of the compiler generation that wrote the directory's `module.amu`.
 *
 * The sidecar lives next to the AMU inside the package-hash directory, so
 * the cache directory layout (`.aster-cache/<package_hash>/…`) is unchanged;
 * the stamp gates validation, not keying.
 */
export const COMPILER_STAMP_SIDECAR_FILENAME: string = "compiler.stamp";

/** Memoization slot for the process-wide stamp; unassigned until first use. */
let cachedStamp: string | undefined = undefined;

/** File extensions hashed from the compiler source tree. */
const COMPILER_SOURCE_EXTENSIONS: readonly string[] = [".ts"];

/** File extensions hashed from the C runtime header tree. */
const RUNTIME_HEADER_EXTENSIONS: readonly string[] = [".h"];

/** Domain-separation prefix hashed before any collected file content. */
const STAMP_DOMAIN: string = "aster-compiler-build-stamp-v1";

/**
 * Resolve the project root directory that contains `src/compiler` and
 * `src/libaster`. Derived from this module's own location so the result is
 * independent of the compiler process's working directory.
 *
 * @returns Absolute path to the project root.
 */
function projectRootDir(): string {
  // This module lives at <root>/src/compiler/common/; three `dirname` steps
  // reach <root>.
  const moduleDir: string = dirname(fileURLToPath(import.meta.url));
  return dirname(dirname(dirname(moduleDir)));
}

/**
 * Recursively collect the byte content of every regular file under `rootDir`
 * whose extension is in `extensions`, keyed by POSIX-style path relative to
 * the top of the tree (`prefix`). Symlinks are skipped so traversal can
 * neither loop nor escape the tree. Directory entries are visited in sorted
 * order and unreadable files or subtrees contribute deterministic marker
 * entries, so the accumulated map is a stable function of the tree state.
 *
 * @param rootDir    - Absolute directory whose tree is collected.
 * @param prefix     - POSIX-style relative path of `rootDir` within the
 *                     hashed tree (empty string at the top).
 * @param extensions - File extensions (with dot) to include.
 * @param files      - Accumulation map from relative path key to file bytes.
 */
function collectTreeFiles(
  rootDir: string,
  prefix: string,
  extensions: readonly string[],
  files: Map<string, Buffer>,
): void {
  let entries: Dirent[];
  try {
    entries = readdirSync(rootDir, { withFileTypes: true });
  } catch {
    // The whole subtree is unreadable: record a marker keyed by its prefix
    // so the stamp differs from both an absent tree and a readable one.
    files.set(`${prefix}/<unreadable>`, Buffer.alloc(0));
    return;
  }
  const sorted: readonly Dirent[] = entries
    .slice()
    .sort((a: Dirent, b: Dirent) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0));
  for (const entry of sorted) {
    const key: string = prefix === "" ? entry.name : `${prefix}/${entry.name}`;
    const fullPath: string = join(rootDir, entry.name);
    if (entry.isSymbolicLink()) {
      continue;
    }
    if (entry.isDirectory()) {
      collectTreeFiles(fullPath, key, extensions, files);
      continue;
    }
    if (!entry.isFile()) {
      continue;
    }
    const matched: string | undefined = extensions.find((ext: string) => entry.name.endsWith(ext));
    if (matched === undefined) {
      continue;
    }
    try {
      files.set(key, readFileSync(fullPath));
    } catch {
      files.set(`${key}\u0000<unreadable>`, Buffer.alloc(0));
    }
  }
}

/**
 * Compute the build stamp from the current source trees.
 *
 * @returns The first 16 hex characters (64 bits) of the SHA-256 fingerprint
 *          over the collected compiler sources and runtime headers.
 */
function computeCompilerBuildStamp(): string {
  const root: string = projectRootDir();
  const files: Map<string, Buffer> = new Map<string, Buffer>();
  collectTreeFiles(join(root, "src", "compiler"), "", COMPILER_SOURCE_EXTENSIONS, files);
  collectTreeFiles(
    join(root, "src", "libaster", "c_runtime"),
    "",
    RUNTIME_HEADER_EXTENSIONS,
    files,
  );
  const hasher = createHash("sha256");
  hasher.update(STAMP_DOMAIN, "utf8");
  hasher.update("\u0000");
  const sorted: readonly (readonly [string, Buffer])[] = Array.from(files.entries()).sort(
    (a: readonly [string, Buffer], b: readonly [string, Buffer]) =>
      a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0,
  );
  for (const pair of sorted) {
    hasher.update(pair[0], "utf8");
    hasher.update("\u0000");
    hasher.update(pair[1]);
    hasher.update("\u0000");
  }
  return hasher.digest("hex").slice(0, 16);
}

/**
 * Build stamp of the running compiler generation (memoized).
 *
 * @returns The 16-hex-character (64-bit) stamp identifying the exact content
 *          of the compiler sources and runtime headers this process runs.
 */
export function compilerBuildStamp(): string {
  if (cachedStamp === undefined) {
    cachedStamp = computeCompilerBuildStamp();
  }
  return cachedStamp;
}
