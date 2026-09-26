/**
 * One-off utility: re-stamp the self-declared `hash` field of every corpus
 * package manifest to its currently-computed Package Identity Hash.
 *
 * Self-hash verification exposed that the corpus manifests'
 * declared hashes are stale relative to their on-disk sources. Because
 * `stripHashValueForSri` removes the hash field's VALUE from the hashed
 * bytes, rewriting the stamp does not change the computed hash — one pass
 * converges.
 *
 * Run with: bun scripts/restamp_corpus_hashes.ts
 */
import { readdirSync, statSync, readFileSync, writeFileSync } from "node:fs";
import { join, relative, sep } from "node:path";
import { SriValidator } from "../src/compiler/phase1_workspace/SriValidator";

const TEST_ROOT = "src/libaster/test";

function collectAsterFiles(pkgDir: string): Map<string, Uint8Array> {
  const out = new Map<string, Uint8Array>();
  const walk = (dir: string): void => {
    for (const entry of readdirSync(dir)) {
      const full = join(dir, entry);
      const st = statSync(full);
      if (st.isDirectory()) {
        walk(full);
      } else if (st.isFile() && entry.endsWith(".aster")) {
        const rel = relative(pkgDir, full).split(sep).join("/");
        out.set(rel, new Uint8Array(readFileSync(full)));
      }
    }
  };
  walk(pkgDir);
  return out;
}

const sri = new SriValidator();
let restamped = 0;
let alreadyCorrect = 0;

for (const entry of readdirSync(TEST_ROOT)) {
  const pkgDir = join(TEST_ROOT, entry);
  if (!statSync(pkgDir).isDirectory()) continue;
  const manifestPath = join(pkgDir, "package.manifest");
  let bytes: Buffer;
  try {
    bytes = readFileSync(manifestPath);
  } catch {
    continue;
  }
  const files = collectAsterFiles(pkgDir);
  const computed = sri.computeIdentityHash(new Uint8Array(bytes), files);
  const text = bytes.toString("utf8");
  const replaced = text.replace(/(^\s*hash:\s*)"[^"]*"/m, `$1"${computed}"`);
  if (replaced === text) {
    console.log(`NO HASH FIELD PATCHED: ${manifestPath}`);
    continue;
  }
  const currentMatch = text.match(/(^\s*hash:\s*)"([^"]*)"/m);
  const current = currentMatch?.[2] ?? "";
  if (current === computed) {
    alreadyCorrect += 1;
  } else {
    restamped += 1;
    console.log(
      `restamped ${manifestPath}: ${current.slice(0, 14)}... -> ${computed.slice(0, 14)}...`,
    );
  }
  writeFileSync(manifestPath, replaced);
}

console.log(`done: ${restamped} restamped, ${alreadyCorrect} already correct`);
