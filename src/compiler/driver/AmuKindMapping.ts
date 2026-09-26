/**
 * @file AmuKindMapping.ts
 * @module asterc.driver.amu_kind_mapping
 *
 * Static mapping tables between the compiler's symbol model and the AMU
 * (Aster Metadata Unit) binary format, used by the QueryOrchestrator's
 * AMU read/write paths.
 *
 * The mappings implemented here:
 *
 *  - DefTable `SymbolKind` ↔ AMU Section 3 `AmuItemKind` (exportable
 *    symbols only; non-exportable kinds fail closed with `NotFound`).
 *  - `AmuItemKind` → `SignatureKind` for signature-blob rows, plus the
 *    stored-kind parser that falls back to that mapping for legacy or
 *    unrecognized strings.
 *  - Witness conformance identity (Spec §11.4.5) → the 16-byte UUID
 *    stored in AMU Section 4 (Master Plan §18.2).
 *  - AMU layout `reprKind` strings → `LayoutInfo.repr` values.
 *
 * Every function is total and side-effect-free with no `this` context,
 * so the orchestrator logic that consumes them stays focused on query
 * orchestration rather than format tables.
 */

import type { SymbolKind } from "../common/Symbol";
import type { WitnessId } from "../phase4_resolve/ConformanceEnv";
import type { SignatureKind, LayoutRepr } from "../phase5_signature_type/SignatureCheck";
import type { AmuItemKind } from "../amu/AmuFormat";
import { ok, notFound, type LookupResult, type NotFound } from "../common/Result";

/**
 * Convert a `WitnessId` (the conformance-block UUID from
 * `computeWitnessId` per Spec §11.4.5) into the 16-byte Witness UUID
 * stored in AMU Section 4 (Master Plan §18.2).
 *
 * The WitnessId is a branded string like `0x<32 hex chars>` (128 bits),
 * derived from `SHA-256(moduleNamespace + targetType + interfaceType +
 * whereClauses + typeNodes)`. This function parses the hex into 16 raw
 * bytes for the `witnessUuid` field of an AMU Section 4 conformance
 * entry.
 *
 * @param id - The branded WitnessId hex string.
 * @returns A 16-byte UUID buffer.
 */
export function witnessIdToUuidBytes(id: WitnessId): Uint8Array {
  const hex: string = id.startsWith("0x") ? id.slice(2) : id;
  const bytes: Uint8Array = new Uint8Array(16);
  for (let i: number = 0; i < 16; i++) {
    bytes[i] = Number.parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  }
  return bytes;
}

/**
 * The inverse of {@link witnessIdToUuidBytes}: decode the 16-byte Witness
 * UUID an AMU Section 4 conformance entry stores back into the branded
 * `WitnessId` string form (`0x` + 32 hex chars) the producing compiler
 * derived from the conform block's identity (Spec §11.4.5).
 *
 * Producer/consumer Sec-4 UUID agreement: the AMU
 * replay path MUST register the PRODUCER's recorded UUID, not re-derive a
 * lookalike from incomplete replay-side data (the replay has no conform
 * AST, no module namespace, and no where clauses — any re-derivation is
 * a different identity than the source-side one, so witness stamps and
 * carried-witness equality disagree between cold and warm builds).
 *
 * @param bytes - The 16-byte `witnessUuid` field (guaranteed 16 bytes by
 *                the fixed §18.2 Section-4 row layout).
 * @returns The branded WitnessId string.
 */
export function uuidBytesToWitnessId(bytes: Uint8Array): WitnessId {
  let hex: string = "";
  for (let i: number = 0; i < 16; i++) {
    hex += (bytes[i] ?? 0).toString(16).padStart(2, "0");
  }
  return `0x${hex}` as WitnessId;
}

/**
 * Whether a 16-byte Witness UUID is all zeros — the poison value no
 * `computeWitnessId` digest can ever produce (a SHA-256 truncation).
 * Readers must fail closed on it: it means the writer stored a stamp
 * placeholder instead of a real witness identity.
 *
 * @param bytes - The bytes to check.
 * @returns `true` when every byte is zero.
 */
export function isZeroWitnessUuid(bytes: Uint8Array): boolean {
  for (let i: number = 0; i < 16; i++) {
    if ((bytes[i] ?? 0) !== 0) {
      return false;
    }
  }
  return true;
}

/**
 * Map a DefTable `SymbolKind` to an AMU Section 3 `AmuItemKind`.
 *
 * @param kind - The symbol kind.
 * @returns `LookupResult<AmuItemKind>` — succeeds with the AMU item kind,
 *   or fails with `NotFound` if the symbol is not exportable.
 */
export function symbolKindToAmuItemKind(kind: SymbolKind): LookupResult<AmuItemKind> {
  switch (kind) {
    case "function":
      return ok<AmuItemKind, NotFound>("function");
    case "struct":
      return ok<AmuItemKind, NotFound>("struct");
    case "enum":
      return ok<AmuItemKind, NotFound>("enum");
    case "union":
      return ok<AmuItemKind, NotFound>("union");
    case "interface":
      return ok<AmuItemKind, NotFound>("interface");
    case "typeAlias":
      return ok<AmuItemKind, NotFound>("typeAlias");
    case "opaqueType":
      return ok<AmuItemKind, NotFound>("opaqueType");
    case "constant":
      return ok<AmuItemKind, NotFound>("constant");
    case "static":
      return ok<AmuItemKind, NotFound>("static");
    case "ffiDecl":
      return ok<AmuItemKind, NotFound>("ffiDecl");
    case "associatedType":
      return ok<AmuItemKind, NotFound>("associatedType");
    case "module":
    case "local":
    case "field":
    case "enumVariant":
    case "genericParam":
    case "intrinsic": {
      return notFound<AmuItemKind>();
    }
  }
}

/**
 * Map an AMU Section 3 `AmuItemKind` back to a DefTable `SymbolKind`
 * for process-local handle DefIds allocated from Sec3 rows (rule 8: index
 * identity only — the name string is table metadata, not linkage).
 *
 * @param kind - The AMU item kind.
 * @returns The corresponding symbol kind.
 */
export function amuItemKindToSymbolKind(kind: AmuItemKind): SymbolKind {
  switch (kind) {
    case "function":
      return "function";
    case "struct":
      return "struct";
    case "enum":
      return "enum";
    case "union":
      return "union";
    case "interface":
      return "interface";
    case "typeAlias":
      return "typeAlias";
    case "opaqueType":
      return "opaqueType";
    case "constant":
      return "constant";
    case "static":
      return "static";
    case "ffiDecl":
      return "ffiDecl";
    case "associatedType":
      return "associatedType";
  }
}

/**
 * Map an `AmuItemKind` to a `SignatureKind`.
 *
 * @param kind - The AMU item kind.
 * @returns The signature kind.
 */
export function amuItemKindToSignatureKind(kind: AmuItemKind): SignatureKind {
  switch (kind) {
    case "function":
      return "function";
    case "struct":
      return "struct";
    case "enum":
      return "enum";
    case "union":
      return "union";
    case "interface":
      return "interface";
    case "typeAlias":
      return "typeAlias";
    case "opaqueType":
      return "typeAlias";
    case "constant":
      return "const";
    case "static":
      return "static";
    case "ffiDecl":
      return "extern";
    case "associatedType":
      return "typeAlias";
  }
}

/**
 * Parse a stored `SignatureKind` string, falling back to
 * {@link amuItemKindToSignatureKind} when the string is unrecognized.
 *
 * @param signatureKind - The stored kind string.
 * @param itemKind      - Fallback AMU item kind.
 * @returns A validated SignatureKind.
 */
export function parseSignatureKind(signatureKind: string, itemKind: AmuItemKind): SignatureKind {
  switch (signatureKind) {
    case "struct":
    case "enum":
    case "union":
    case "interface":
    case "typeAlias":
    case "function":
    case "const":
    case "static":
    case "conform":
    case "extend":
    case "extern":
      return signatureKind;
    default:
      return amuItemKindToSignatureKind(itemKind);
  }
}

/**
 * Reconstruct a `LayoutInfo.repr` value from an AMU layout `reprKind`
 * string.
 *
 * @param reprKind - The serialized layout discriminant.
 * @param alignN   - Optional `@align(N)` value.
 * @returns The layout representation.
 */
export function layoutReprFromKind(reprKind: string, alignN: number): LayoutRepr {
  switch (reprKind) {
    case "C":
      return { kind: "C" };
    case "Transparent":
      return { kind: "Transparent" };
    case "Packed":
      return { kind: "Packed" };
    case "Align":
      return { kind: "Align", n: alignN };
    default:
      return { kind: "Default" };
  }
}
