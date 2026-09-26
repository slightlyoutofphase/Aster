/**
 * @file CtfeEvalKey.ts
 * @module asterc.driver.ctfe_eval_key
 *
 * Deterministically interned `ctfe_eval` query keys (Master Plan §12.1 /
 * interned before the provider runs).
 *
 * Macro / const evaluation results must never be keyed solely by callee
 * DefId, raw arena-handle number, or object identity. The key carries the
 * callee/initializer DefId, a structural fingerprint of compile-time
 * arguments (including AST-handle payloads), the caller query identity,
 * a package-relative call-site span, and the nested expansion path.
 */

import type { SourceSpan } from "../common/Span";
import type { DefId } from "../common/Symbol";
import type { MetaValue, MetaTypeInfo, MetaFieldInfo } from "../phase6_meta_ctfe/MetaVm";
import type { QueryKey } from "./Driver";

/**
 * Optional structural fingerprinter for AST-handle MetaValues.
 * Receives the handle kind and arena id; must return a content-based
 * fingerprint (never rely on the numeric id alone as the sole key).
 */
export type AstHandleFingerprinter = (kind: string, id: number) => string;

/**
 * The structured key for the `ctfe_eval` query.
 */
export interface CtfeEvalKey {
  /**
   * Callee FunDecl DefId, const/static DefId, or query-local ephemeral
   * DefId for a standalone expression body.
   */
  readonly targetDefId: number;
  /**
   * Deterministic fingerprint of compile-time argument values. Empty
   * string when there are no arguments (initializers / bare unquotes).
   */
  readonly argFingerprint: string;
  /** Interned caller query key, or empty for a root demand. */
  readonly callerQueryKey: string;
  /**
   * Package-relative call-site span fingerprint (`fileId:line:col:len`).
   * Empty when no call site applies.
   */
  readonly callSiteSpan: string;
  /**
   * Nested expansion path fingerprint (hygiene / macro depth identity).
   * Empty at the outermost evaluation.
   */
  readonly expansionPath: string;
}

/**
 * Build a {@link CtfeEvalKey} for a target DefId with optional call-site
 * context and compile-time arguments.
 *
 * @param targetDefId    - Callee / initializer / ephemeral DefId.
 * @param args           - Compile-time argument values (default none).
 * @param callerQueryKey - Active caller query key, or `null`.
 * @param callSite       - Optional call-site span.
 * @param expansionPath  - Nested expansion path string (default empty).
 * @param handleFp       - Optional structural AST-handle fingerprinter.
 * @returns The structured key.
 */
export function makeCtfeEvalKey(
  targetDefId: DefId,
  args: readonly MetaValue[] = [],
  callerQueryKey: QueryKey | null = null,
  callSite: SourceSpan | null = null,
  expansionPath: string = "",
  handleFp?: AstHandleFingerprinter,
): CtfeEvalKey {
  return {
    targetDefId: Number(targetDefId),
    argFingerprint: fingerprintMetaArgs(args, handleFp),
    callerQueryKey: callerQueryKey ?? "",
    callSiteSpan: callSite === null ? "" : fingerprintSpan(callSite),
    expansionPath,
  };
}

/**
 * Package-relative span fingerprint (never uses process-local pointers).
 *
 * @param span - The source span.
 * @returns A deterministic string key.
 */
export function fingerprintSpan(span: SourceSpan): string {
  return `${span.file as number}:${span.line}:${span.column}:${span.length}`;
}

/**
 * Structural fingerprint of compile-time MetaValue arguments.
 *
 * AST-handle arguments are fingerprinted via {@link AstHandleFingerprinter}
 * when provided (payload-based). The numeric arena id alone is never the
 * sole key material.
 *
 * @param args     - Compile-time argument values.
 * @param handleFp - Optional structural AST-handle fingerprinter.
 * @returns A deterministic fingerprint string.
 */
export function fingerprintMetaArgs(
  args: readonly MetaValue[],
  handleFp?: AstHandleFingerprinter,
): string {
  if (args.length === 0) {
    return "";
  }
  return args.map((a: MetaValue): string => fingerprintMetaValue(a, handleFp)).join("|");
}

/**
 * Fingerprint a single {@link MetaValue}.
 *
 * @param v        - The value.
 * @param handleFp - Optional structural AST-handle fingerprinter.
 * @returns A deterministic fingerprint fragment.
 */
function fingerprintMetaValue(v: MetaValue, handleFp?: AstHandleFingerprinter): string {
  switch (v.kind) {
    case "Unit":
      return "U";
    case "Bool":
      return `B:${v.b ? "1" : "0"}`;
    case "Int":
      return `I:${v.n.toString()}`;
    case "Float": {
      // `Number.prototype.toString` is deterministic and round-trip
      // exact; IEEE negative zero prints as "0" and is distinguished
      // explicitly so the two distinct values never share a key.
      if (Object.is(v.value, -0)) {
        return "F:-0";
      }
      return `F:${v.value.toString()}`;
    }
    case "Text":
      return `T:${JSON.stringify(v.s)}`;
    case "Bytes":
      return `Y:${bytesFingerprint(v.data)}`;
    case "Array":
      return `R:[${v.items.map((e: MetaValue): string => fingerprintMetaValue(e, handleFp)).join(",")}]`;
    case "AstList":
      return `AL:[${v.items.map((i: MetaValue): string => fingerprintMetaValue(i, handleFp)).join(",")}]`;
    case "TypeInfo":
      return `TI:${fingerprintTypeInfo(v.info)}`;
    case "Field":
      return `FD:${fingerprintField(v.field)}`;
    case "DeclHandle":
    case "ExprHandle":
    case "TypeHandle":
    case "PatHandle": {
      const id: number = Number(v.id);
      if (handleFp !== undefined) {
        return `${v.kind}:${handleFp(v.kind, id)}`;
      }
      // Without a payload fingerprinter, discriminate by category only —
      // never by raw arena id alone (caller/span/path still disambiguate).
      return `${v.kind}:payload`;
    }
    default: {
      const _exhaustive: never = v;
      void _exhaustive;
      return "?";
    }
  }
}

/**
 * Fingerprint reflective type info.
 *
 * @param info - The type info value.
 * @returns A deterministic fingerprint.
 */
function fingerprintTypeInfo(info: MetaTypeInfo): string {
  return `${JSON.stringify(info.name)}:${info.typeId as number}:${info.size}:${info.align}`;
}

/**
 * Fingerprint a reflective field info.
 *
 * @param field - The field info.
 * @returns A deterministic fingerprint.
 */
function fingerprintField(field: MetaFieldInfo): string {
  return `${JSON.stringify(field.name)}:${field.typeId as number}:${field.offset}`;
}

/**
 * Fingerprint a byte array without relying on object identity.
 *
 * @param bytes - The bytes.
 * @returns A length-prefixed hex fingerprint (truncated).
 */
function bytesFingerprint(bytes: Uint8Array): string {
  const max: number = Math.min(bytes.length, 64);
  let hex: string = "";
  for (let i: number = 0; i < max; i += 1) {
    hex += bytes[i]!.toString(16).padStart(2, "0");
  }
  return `${bytes.length}:${hex}`;
}
