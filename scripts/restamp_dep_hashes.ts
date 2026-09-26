/**
 * One-off utility: re-stamp dependency SRI hashes in every corpus package
 * manifest after the core.meta.ast → core.meta_ast namespace migration.
 *
 * For each package under src/libaster/test: locate each declared dependency
 * (src/libaster/<name> or src/libaster/external/<name>), compute its current
 * Package Identity Hash, and rewrite the dependency's `hash` field in the
 * parent manifest. Also re-stamps each package's own self-hash.
 *
 * Run with: bun scripts/restamp_dep_hashes.ts
 */
import { readdirSync, statSync, readFileSync, writeFileSync, existsSync } from "node:fs";
import { join, relative, sep } from "node:path";
import { SriValidator } from "../src/compiler/phase1_workspace/SriValidator";

const TEST_ROOT = "src/libaster/test";
const SEARCH_PATHS = ["src/libaster", "src/libaster/external"];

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

function packageHashOf(pkgDir: string): string | null {
  const manifestPath = join(pkgDir, "package.manifest");
  if (!existsSync(manifestPath)) return null;
  const bytes = readFileSync(manifestPath);
  const files = collectAsterFiles(pkgDir);
  return sri.computeIdentityHash(new Uint8Array(bytes), files);
}

const sri = new SriValidator();
let updated = 0;

function restampManifest(manifestPath: string): void {
  let text = readFileSync(manifestPath, "utf8");
  // comprehensive_bad_code_part_hash_mismatch DELIBERATELY records a wrong
  // dependency hash (that is the E0305 fixture) — never "fix" it here.
  const isCorruptionFixture = manifestPath.includes("hash_mismatch");
  // Re-stamp each dependency's hash.
  const depRe = /"([a-z0-9_]+)":\s*\{\s*version:\s*"[^"]*",\s*hash:\s*"(0x[0-9a-f]+)"\s*\}/g;
  let m: RegExpExecArray | null;
  let changed = false;
  while (!isCorruptionFixture && (m = depRe.exec(text)) !== null) {
    const depName = m[1]!;
    let depHash: string | null = null;
    for (const sp of SEARCH_PATHS) {
      const dir = join(sp, depName);
      if (existsSync(dir)) {
        depHash = packageHashOf(dir);
        break;
      }
    }
    if (depHash !== null && depHash !== m[2]) {
      text = text.replace(m[0], m[0].replace(m[2]!, depHash));
      changed = true;
      updated += 1;
      console.log(`  dep ${depName}: ${m[2]!.slice(0, 14)}... -> ${depHash.slice(0, 14)}...`);
    }
  }
  // Re-stamp the package's own self-hash (compute AFTER dep updates, since
  // the manifest bytes changed — the self-hash strips the hash VALUE but the
  // dep hash values are hashed, so the self-hash must be computed on the
  // post-dep-update bytes).
  if (changed) {
    writeFileSync(manifestPath, text);
  }
  const selfHash = packageHashOf(manifestPath.replace(/\/package\.manifest$/, ""));
  if (selfHash !== null) {
    const selfRe = /(^\s*hash:\s*)"[^"]*"/m;
    const current = text.match(selfRe)?.[2] ?? "";
    if (current !== selfHash) {
      text = text.replace(selfRe, `$1"${selfHash}"`);
      changed = true;
      updated += 1;
      console.log(`  self: ${current.slice(0, 14)}... -> ${selfHash.slice(0, 14)}...`);
    }
  }
  if (changed) {
    writeFileSync(manifestPath, text);
  }
}

const externalEntries = existsSync("src/libaster/external")
  ? readdirSync("src/libaster/external").map((e) => `external/${e}`)
  : [];
for (const entry of ["core", "std", ...externalEntries, ...readdirSync(TEST_ROOT)]) {
  const pkgDir2 =
    entry.includes("/") || existsSync(join("src/libaster", entry, "package.manifest"))
      ? join("src/libaster", entry)
      : join(TEST_ROOT, entry);
  if (!statSync(pkgDir2).isDirectory()) continue;
  const manifestPath = join(pkgDir2, "package.manifest");
  if (!existsSync(manifestPath)) continue;
  console.log(manifestPath);
  restampManifest(manifestPath);
}
console.log(`done: ${updated} updates`);
