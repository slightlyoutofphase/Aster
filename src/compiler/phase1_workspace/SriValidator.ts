/**
 * @file SriValidator.ts
 * @module asterc.phase1_workspace.sri_validator
 *
 * Calculates and verifies the Merkle-style Package Identity Hash (Spec §14.6.5,
 * Master Plan §7.2).
 *
 * The Package Identity Hash is the strict, non-negotiable Subresource Integrity
 * (SRI) lock that guarantees reproducible software supply chains. The
 * `SriValidator` is the sole authority that computes and verifies this hash.
 *
 *
 * ## Derivation (Spec §14.6.5 #1)
 *
 * The hash is a deterministic SHA-256 over a structured sequence of inputs:
 *
 * 1. The structural contents of the dependency's `package.manifest` file
 *    itself, with the `hash` field's own value replaced by the empty string
 *    (to prevent recursive impossibility). This is computed via
 *    {@link stripHashValueForSri}.
 * 2. The canonicalized, alphabetically sorted filesystem tree of all `.aster`
 *    source files enclosed within the declared `modules` Namespace Firewall
 *    boundary. The path of each file is its POSIX-style relative path from
 *    the package root directory (forward slashes, no leading `./`).
 * 3. The exact byte-for-byte UTF-8 contents of those source files, in
 *    sorted-path order.
 *
 * Each path is fed to SHA-256 followed by a single `NUL` byte; then the
 * file's contents are fed followed by a single `NUL` byte. The manifest's
 * structural bytes are fed first, before the per-file entries. The final
 * digest is rendered as `0x` followed by 64 lowercase hexadecimal characters.
 *
 * ## Enforcement (Spec §14.6.5 #2)
 *
 * When a package declares a dependency, the parent's manifest records the
 * expected Package Identity Hash of that dependency. The `SriValidator`
 * independently recalculates the dependency's hash and compares it against
 * the recorded value. If the hashes differ by even a single bit, the loader
 * aborts compilation with `E0305: Fatal Dependency Integrity Hash Mismatch`.
 *
 * ## Ephemeral Mode (Spec §14.6.5 #3)
 *
 * For single-file scripts lacking a physical `package.manifest`, the
 * validator synthesizes an ephemeral Package Identity Hash directly from the
 * normalized UTF-8 bytes of the single `.aster` file. Ephemeral scripts
 * cannot declare external dependencies, so dependency hash validation is
 * cleanly bypassed.
 */

import { createHash } from "node:crypto";
import { err, ok, type Result } from "../common/Result";
import { stripHashValueForSri } from "./ManifestParser";
import type { PackageManifest } from "../driver/Workspace";

/**
 * A pair of (relative path, UTF-8 file contents) used as input to the
 * Package Identity Hash computation.
 */
export interface PackageFileInput {
  /** The POSIX-style relative path from the package root (forward slashes). */
  readonly relativePath: string;
  /** The exact UTF-8 byte contents of the file. */
  readonly contents: Uint8Array;
}

/**
 * The result of an SRI verification.
 *
 * On success: `{ valid: true, computedHash }`.
 * On failure: `{ valid: false, computedHash, expectedHash, message }`.
 */
export interface SriVerificationResult {
  /** Whether the computed hash matched the expected hash. */
  readonly valid: boolean;
  /** The hash computed by the validator (always populated). */
  readonly computedHash: string;
  /** The expected hash from the parent's manifest (populated on failure). */
  readonly expectedHash: string | null;
  /** A human-readable message (populated on failure). */
  readonly message: string;
}

/**
 * The SRI validator: computes and verifies the Merkle-style Package Identity
 * Hash.
 *
 * Construct one validator per compilation. The validator is stateless aside
 * from holding a reference to the diagnostic engine (unused at present but
 * reserved for future taint-barrier integration).
 */
export class SriValidator {
  /**
   * Compute the Package Identity Hash of a package (Spec §14.6.5 #1).
   *
   * @param manifestBytes - The raw UTF-8 bytes of the `package.manifest` file.
   *                        The hash field's value is stripped internally
   *                        before hashing.
   * @param files          - The package's `.aster` source files, as a map
   *                        from POSIX-style relative path to UTF-8 contents.
   *                        The map keys are sorted alphabetically before
   *                        hashing.
   * @returns The Package Identity Hash, formatted as `0x` + 64 lowercase hex
   *          characters.
   */
  public computeIdentityHash(
    manifestBytes: Uint8Array,
    files: ReadonlyMap<string, Uint8Array>,
  ): string {
    const sortedPaths: string[] = Array.from(files.keys()).sort();
    const hasher = createHash("sha256");
    // 1. Manifest structural bytes (with hash field's value stripped).
    hasher.update(stripHashValueForSri(manifestBytes));
    hasher.update(NUL_BYTE);
    // 2. & 3. Sorted paths and file contents.
    for (const p of sortedPaths) {
      hasher.update(p, "utf8");
      hasher.update(NUL_BYTE);
      const contents: Uint8Array | undefined = files.get(p);
      if (contents !== undefined) {
        hasher.update(contents);
      }
      hasher.update(NUL_BYTE);
    }
    return `0x${hasher.digest("hex")}`;
  }

  /**
   * Compute the ephemeral Package Identity Hash of a single `.aster` file
   * (Spec §14.6.5 #3).
   *
   * Ephemeral scripts lack a physical `package.manifest`; their identity hash
   * is derived directly from the normalized UTF-8 bytes of the single file.
   *
   * @param fileContents - The UTF-8 bytes of the single `.aster` file.
   * @returns The ephemeral Package Identity Hash, formatted as `0x` + 64
   *          lowercase hex characters.
   */
  public computeEphemeralHash(fileContents: Uint8Array): string {
    const hasher = createHash("sha256");
    hasher.update(fileContents);
    return `0x${hasher.digest("hex")}`;
  }

  /**
   * Verify that a dependency's computed Package Identity Hash matches the
   * expected hash recorded in the parent package's manifest (Spec §14.6.5 #2).
   *
   * @param expectedHash  - The hash string recorded in the parent's
   *                        `dependencies` block (e.g. `0xabc...`).
   * @param manifestBytes - The dependency's raw `package.manifest` bytes.
   * @param files         - The dependency's `.aster` source files.
   * @returns A {@link SriVerificationResult}.
   */
  public verifyDependencyHash(
    expectedHash: string,
    manifestBytes: Uint8Array,
    files: ReadonlyMap<string, Uint8Array>,
  ): SriVerificationResult {
    const computedHash: string = this.computeIdentityHash(manifestBytes, files);
    if (computedHash === expectedHash) {
      return {
        valid: true,
        computedHash,
        expectedHash,
        message: "hash verified",
      };
    }
    return {
      valid: false,
      computedHash,
      expectedHash,
      message: `Fatal Dependency Integrity Hash Mismatch: computed ${computedHash} but parent manifest declares ${expectedHash}`,
    };
  }

  /**
   * Verify the package's own self-hash (the `hash` field at the root of its
   * manifest), if present.
   *
   * This is informational: the self-hash is not strictly enforced by the spec
   * (only dependency hashes are). But computing it lets `aster pkg lock` stamp
   * the correct value and lets the loader log a warning if the stored value
   * is stale.
   *
   * @param manifest      - The parsed manifest (whose `hash` field is to be
   *                        verified).
   * @param manifestBytes - The raw `package.manifest` bytes.
   * @param files         - The package's `.aster` source files.
   * @returns A `Result` of the computed hash string, or an error if the
   *          manifest's stored hash is present but does not match the
   *          computed hash.
   */
  public verifySelfHash(
    manifest: PackageManifest,
    manifestBytes: Uint8Array,
    files: ReadonlyMap<string, Uint8Array>,
  ): Result<string, string> {
    const computed: string = this.computeIdentityHash(manifestBytes, files);
    if (manifest.hash === null || manifest.hash === "") {
      // No stored self-hash (or an empty placeholder, the convention the
      // `aster pkg lock`-first workflow uses for a not-yet-stamped
      // manifest); return the computed value so the caller can stamp it
      // via `aster pkg lock`.
      return ok<string, string>(computed);
    }
    if (computed === manifest.hash) {
      return ok<string, string>(computed);
    }
    return err<string, string>(
      `stale self-hash: manifest declares ${manifest.hash} but computed ${computed}`,
    );
  }
}

/** A single NUL byte, used as the structural separator in the hash input. */
const NUL_BYTE: Uint8Array = new Uint8Array([0]);

/**
 * Build a {@link PackageFileInput} map from a flat list of files.
 *
 * Sorts the input by relative path to ensure deterministic iteration order
 * regardless of how the caller accumulated the list.
 *
 * @param files - The list of file inputs.
 * @returns A `Map` from relative path to contents.
 */
export function buildFileMap(files: readonly PackageFileInput[]): Map<string, Uint8Array> {
  const out: Map<string, Uint8Array> = new Map();
  const sorted: readonly PackageFileInput[] = [...files].sort((a, b) =>
    a.relativePath < b.relativePath ? -1 : a.relativePath > b.relativePath ? 1 : 0,
  );
  for (const f of sorted) {
    out.set(f.relativePath, f.contents);
  }
  return out;
}
