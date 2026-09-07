/**
 * @file MonomorphizeKey.ts
 * @module asterc.driver.monomorphize_key
 *
 * Deterministically interned `monomorphize(DefId, Substs)` query keys
 * (Master Plan §3.2.1 / §15.4).
 *
 * Compound keys must stringify to `"${defId}:${typeId},..."` (plus const
 * and witness fingerprints) so `Driver.internKey` yields
 * `"monomorphize:14:5,9"` for DefId 14 with TypeIds 5 and 9. Identical
 * instantiations therefore hit the Driver memo table.
 */

import { makeDefId } from "../common/Symbol";
import { makeTypeId, type TypeId } from "../common/Types";
import type { Constant } from "../mir/MirNodes";
import type { Substs } from "../phase9_mono/Monomorphizer";
import type { WitnessId } from "../phase4_resolve/ConformanceEnv";

/**
 * One type-parameter binding in declaration-key order.
 */
export interface MonomorphizeTypeBinding {
  /** Generic parameter DefId. */
  readonly param: number;
  /** Concrete substituted TypeId. */
  readonly typeId: number;
}

/**
 * JSON-safe encoding of a MIR {@link Constant} used as a const subst.
 */
export type SerializedConstant =
  | { readonly kind: "Int"; readonly value: string; readonly typeId: number }
  | { readonly kind: "Float"; readonly value: number; readonly typeId: number }
  | { readonly kind: "Bool"; readonly value: boolean }
  | { readonly kind: "Char"; readonly value: number }
  | { readonly kind: "Null"; readonly typeId: number }
  | { readonly kind: "Str"; readonly value: string }
  | { readonly kind: "Bytes"; readonly hex: string }
  | { readonly kind: "GlobalRef"; readonly defId: number; readonly typeId: number };

/**
 * One const-generic binding.
 */
export interface MonomorphizeConstBinding {
  /** Const-generic parameter DefId. */
  readonly param: number;
  /** Serialized compile-time value. */
  readonly constant: SerializedConstant;
}

/**
 * One interface-witness binding.
 */
export interface MonomorphizeWitnessBinding {
  /** Interface DefId. */
  readonly iface: number;
  /** Resolved witness UUID / id string. */
  readonly witness: string;
}

/**
 * Structured key for the registered `monomorphize` query.
 *
 * The Driver intern payload is {@link internMonomorphizePayload}; the
 * provider reconstructs {@link Substs} via {@link substsFromMonomorphizeKey}.
 */
export interface MonomorphizeKey {
  /** Source function DefId being specialized. */
  readonly defId: number;
  /** Type substs sorted by parameter DefId. */
  readonly types: readonly MonomorphizeTypeBinding[];
  /** Const substs sorted by parameter DefId. */
  readonly consts: readonly MonomorphizeConstBinding[];
  /** Witness substs sorted by interface DefId. */
  readonly witnesses: readonly MonomorphizeWitnessBinding[];
}

/**
 * Whether `key` is a {@link MonomorphizeKey} (as opposed to a primitive
 * DefId or another compound query key).
 *
 * @param key - Raw `ctx.demand` argument.
 * @returns `true` when the value carries the monomorphize key shape.
 */
export function isMonomorphizeKey(key: unknown): key is MonomorphizeKey {
  if (typeof key !== "object" || key === null) {
    return false;
  }
  if (!("defId" in key) || !("types" in key) || !("consts" in key) || !("witnesses" in key)) {
    return false;
  }
  const rec: MonomorphizeKey = key as MonomorphizeKey;
  return (
    typeof rec.defId === "number" &&
    Array.isArray(rec.types) &&
    Array.isArray(rec.consts) &&
    Array.isArray(rec.witnesses)
  );
}

/**
 * Fingerprint a MIR constant for interned keys and diagnostics.
 *
 * @param c - The constant.
 * @returns A deterministic fingerprint string.
 */
export function fingerprintConstant(c: Constant): string {
  if (c.kind === "Int") {
    return `I:${c.value.toString()}`;
  }
  if (c.kind === "Float") {
    return `F:${c.value.toString()}`;
  }
  if (c.kind === "Bool") {
    return `B:${c.value ? "1" : "0"}`;
  }
  if (c.kind === "Char") {
    return `C:${c.value}`;
  }
  if (c.kind === "Null") {
    return "N";
  }
  if (c.kind === "Str") {
    return `S:${c.value.length}:${c.value}`;
  }
  if (c.kind === "Bytes") {
    return `By:${c.value.length}:${bytesToHex(c.value)}`;
  }
  return `G:${c.defId as number}`;
}

/**
 * Build a {@link MonomorphizeKey} from a live substitution map.
 *
 * Bindings are sorted by parameter / interface DefId so intern strings
 * are independent of `Map` insertion order.
 *
 * @param defId  - Source function DefId.
 * @param substs - Type / const / witness substitutions.
 * @returns The structured query key.
 */
export function makeMonomorphizeKey(defId: number, substs: Substs): MonomorphizeKey {
  const types: MonomorphizeTypeBinding[] = Array.from(substs.types.entries())
    .map(([param, typeId]: [number, TypeId]): MonomorphizeTypeBinding => ({
      param,
      typeId,
    }))
    .sort((a: MonomorphizeTypeBinding, b: MonomorphizeTypeBinding): number => a.param - b.param);
  const consts: MonomorphizeConstBinding[] = Array.from(substs.consts.entries())
    .map(([param, constant]: [number, Constant]): MonomorphizeConstBinding => ({
      param,
      constant: serializeConstant(constant),
    }))
    .sort((a: MonomorphizeConstBinding, b: MonomorphizeConstBinding): number => a.param - b.param);
  const witnesses: MonomorphizeWitnessBinding[] = Array.from(substs.witnesses.entries())
    .map(([iface, witness]: [number, WitnessId]): MonomorphizeWitnessBinding => ({
      iface,
      witness: String(witness),
    }))
    .sort(
      (a: MonomorphizeWitnessBinding, b: MonomorphizeWitnessBinding): number => a.iface - b.iface,
    );
  return { defId, types, consts, witnesses };
}

/**
 * Reconstruct {@link Substs} from a structured monomorphize key.
 *
 * @param key - The interned structured key.
 * @returns Live substitution maps.
 */
export function substsFromMonomorphizeKey(key: MonomorphizeKey): Substs {
  const types: Substs["types"] = new Map();
  for (const binding of key.types) {
    types.set(binding.param, makeTypeId(binding.typeId));
  }
  const consts: Substs["consts"] = new Map();
  for (const binding of key.consts) {
    consts.set(binding.param, deserializeConstant(binding.constant));
  }
  const witnesses: Substs["witnesses"] = new Map();
  for (const binding of key.witnesses) {
    witnesses.set(binding.iface, binding.witness as WitnessId);
  }
  return { types, consts, witnesses };
}

/**
 * Master Plan §3.2.1 intern payload: `"${defId}:${typeId},..."` with
 * optional `;C…` const fingerprints and `;W…` witness stamps.
 *
 * @param key - The structured monomorphize key.
 * @returns Payload appended after `"monomorphize:"` by Driver internment.
 */
export function internMonomorphizePayload(key: MonomorphizeKey): string {
  const typeIds: string = key.types.map((b: MonomorphizeTypeBinding) => String(b.typeId)).join(",");
  let payload: string = `${key.defId}:${typeIds}`;
  if (key.consts.length > 0) {
    const constPart: string = key.consts
      .map(
        (b: MonomorphizeConstBinding) => `${b.param}=${fingerprintSerializedConstant(b.constant)}`,
      )
      .join(",");
    payload += `;C${constPart}`;
  }
  if (key.witnesses.length > 0) {
    const witnessPart: string = key.witnesses
      .map((b: MonomorphizeWitnessBinding) => `${b.iface}=${b.witness}`)
      .join(",");
    payload += `;W${witnessPart}`;
  }
  return payload;
}

/**
 * Serialize a MIR constant to a JSON-safe encoding.
 *
 * @param c - Session MIR constant.
 * @returns Serialized form.
 */
function serializeConstant(c: Constant): SerializedConstant {
  if (c.kind === "Int") {
    return { kind: "Int", value: c.value.toString(), typeId: c.type };
  }
  if (c.kind === "Float") {
    return { kind: "Float", value: c.value, typeId: c.type };
  }
  if (c.kind === "Bool") {
    return { kind: "Bool", value: c.value };
  }
  if (c.kind === "Char") {
    return { kind: "Char", value: c.value };
  }
  if (c.kind === "Null") {
    return { kind: "Null", typeId: c.type };
  }
  if (c.kind === "Str") {
    return { kind: "Str", value: c.value };
  }
  if (c.kind === "Bytes") {
    return { kind: "Bytes", hex: bytesToHex(c.value) };
  }
  return { kind: "GlobalRef", defId: c.defId, typeId: c.type };
}

/**
 * Deserialize a JSON-safe constant encoding back to session MIR.
 *
 * @param c - Serialized constant.
 * @returns Session {@link Constant}.
 */
function deserializeConstant(c: SerializedConstant): Constant {
  if (c.kind === "Int") {
    return { kind: "Int", value: BigInt(c.value), type: makeTypeId(c.typeId) };
  }
  if (c.kind === "Float") {
    return { kind: "Float", value: c.value, type: makeTypeId(c.typeId) };
  }
  if (c.kind === "Bool") {
    return { kind: "Bool", value: c.value };
  }
  if (c.kind === "Char") {
    return { kind: "Char", value: c.value };
  }
  if (c.kind === "Null") {
    return { kind: "Null", type: makeTypeId(c.typeId) };
  }
  if (c.kind === "Str") {
    return { kind: "Str", value: c.value };
  }
  if (c.kind === "Bytes") {
    return { kind: "Bytes", value: hexToBytes(c.hex) };
  }
  return {
    kind: "GlobalRef",
    defId: makeDefId(c.defId),
    type: makeTypeId(c.typeId),
  };
}

/**
 * Fingerprint a serialized constant (same scheme as {@link fingerprintConstant}).
 *
 * @param c - Serialized constant.
 * @returns Fingerprint string.
 */
function fingerprintSerializedConstant(c: SerializedConstant): string {
  if (c.kind === "Int") {
    return `I:${c.value}`;
  }
  if (c.kind === "Float") {
    return `F:${c.value.toString()}`;
  }
  if (c.kind === "Bool") {
    return `B:${c.value ? "1" : "0"}`;
  }
  if (c.kind === "Char") {
    return `C:${c.value}`;
  }
  if (c.kind === "Null") {
    return "N";
  }
  if (c.kind === "Str") {
    return `S:${c.value.length}:${c.value}`;
  }
  if (c.kind === "Bytes") {
    return `By:${c.hex.length / 2}:${c.hex}`;
  }
  return `G:${c.defId}`;
}

/**
 * Encode bytes as lowercase hex.
 *
 * @param bytes - Raw bytes.
 * @returns Hex string.
 */
function bytesToHex(bytes: Uint8Array): string {
  const parts: string[] = [];
  for (const b of bytes) {
    parts.push(b.toString(16).padStart(2, "0"));
  }
  return parts.join("");
}

/**
 * Decode a lowercase/uppercase hex string to bytes.
 *
 * @param hex - Even-length hex string.
 * @returns Byte array.
 */
function hexToBytes(hex: string): Uint8Array {
  const n: number = Math.floor(hex.length / 2);
  const out: Uint8Array = new Uint8Array(n);
  for (let i: number = 0; i < n; i += 1) {
    out[i] = Number.parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}
