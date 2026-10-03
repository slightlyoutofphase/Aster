/**
 * @file CMangler.ts
 * @module asterc.phase10_codegen_c.cmangler
 *
 * Deterministic C identifier mangling (Master Plan §19).
 *
 * The mangling scheme produces ASCII C identifiers from Aster's
 * fully-qualified `DefId`s and their instantiated type arguments. The
 * format is:
 *
 * ```text
 * _aster_<module_path>__<item_name>[__<type_args>][__W<witness_uuid_short>]
 * ```
 *
 * The mangling is deterministic: identical inputs always produce identical
 * outputs, so monomorphized instances of the same generic function with the
 * same type arguments always collide on the same C symbol name (and hence
 * deduplicate at link time).
 *
 * Per §19, all output names are strictly ASCII. Any Aster identifier with
 * non-ASCII characters is hashed to an ASCII digest using a stable SHA-256
 * truncation, preserving cross-compilation determinism.
 *
 * The mangler does NOT consult the {@link TypeInterner} for `TypeRepr`
 * fingerprints directly — it accepts pre-computed fingerprint strings so the
 * Phase 9 monomorphizer and Phase 10 codegen can share the same source of
 * truth (the `WitnessStamper.fingerprintTypeId` static method).
 */

import { createHash } from "node:crypto";
import type { DefId } from "../common/Symbol";

/**
 * The literal prefix attached to every mangled Aster symbol.
 *
 * Per §19, this is `_aster_`. The leading underscore is reserved by C for
 * file-scope identifiers, which is exactly the namespace Aster symbols
 * occupy.
 */
export const ASTER_SYMBOL_PREFIX: string = "_aster_";

/**
 * The separator between module-path segments and the item name (§19).
 *
 * Module-path separators (`::` or `.`) collapse to a double underscore.
 */
export const MODULE_SEPARATOR: string = "__";

/**
 * The separator prefixing each generic type argument (§19).
 *
 * Generic arguments use a single underscore followed by the canonical type
 * name; multiple arguments are concatenated with the same separator.
 */
export const GENERIC_ARG_SEPARATOR: string = "_";

/**
 * The separator prefixing the witness-UUID suffix (§19).
 *
 * Witness UUIDs use a `__W` prefix followed by 8 hex digits (a truncation
 * of the full SHA-256 witness UUID).
 */
export const WITNESS_PREFIX: string = "__W";

/**
 * The number of hex digits retained from the witness UUID (§19).
 */
export const WITNESS_SHORT_HEX_LEN: number = 8;

/**
 * A pre-resolved module-path / item-name pair suitable for mangling.
 *
 * The mangler does not resolve `DefId` → source name itself; the caller
 * (the codegen orchestrator) resolves that via the {@link DefTable} and
 * hands the mangler the canonical module path + item name. This keeps the
 * mangler a pure string-transformation module with no compiler-state
 * dependencies, making it trivially testable.
 */
export interface ManglableName {
  /** The fully-qualified module path (e.g. `core.maybe` or `test.foo`). */
  readonly modulePath: string;
  /** The item's source name (e.g. `Maybe_some`, `add`, `point_x`). */
  readonly itemName: string;
  /**
   * §19 `[__<type_args>]` fingerprints, in declaration order.
   * Each entry is the result of `WitnessStamper.fingerprintTypeRepr` for
   * the corresponding generic argument. Empty when the item has no
   * type arguments.
   */
  readonly typeArgFingerprints: readonly string[];
  /**
   * §19 `__W<witness_uuid_short>` — 8 hex digits (truncated SHA-256 of
   * the full witness UUID). `null` only when no witness applies.
   */
  readonly witnessShort: string | null;
}

/**
 * Test whether a string contains any non-ASCII characters.
 *
 * Per §19, non-ASCII identifiers must be hashed to an ASCII digest.
 *
 * @param s - The string to test.
 * @returns `true` iff `s` contains any character with code point > 127.
 */
export function hasNonAscii(s: string): boolean {
  for (let i: number = 0; i < s.length; i += 1) {
    const code: number = s.charCodeAt(i);
    if (code > 0x7f) {
      return true;
    }
  }
  return false;
}

/**
 * Test whether a string is a valid C identifier character sequence.
 *
 * A valid C identifier starts with `[A-Za-z_]` and continues with
 * `[A-Za-z0-9_]`. The mangler passes already-clean identifiers through
 * unchanged; any character outside the valid set triggers hashing.
 *
 * @param s - The string to test.
 * @returns `true` iff `s` is a valid C identifier.
 */
export function isValidCIdentifier(s: string): boolean {
  if (s.length === 0) {
    return false;
  }
  const first: number = s.charCodeAt(0);
  if (!((first >= 0x41 && first <= 0x5a) || (first >= 0x61 && first <= 0x7a) || first === 0x5f)) {
    return false;
  }
  for (let i: number = 1; i < s.length; i += 1) {
    const c: number = s.charCodeAt(i);
    if (!(
      (c >= 0x41 && c <= 0x5a) ||
      (c >= 0x61 && c <= 0x7a) ||
      (c >= 0x30 && c <= 0x39) ||
      c === 0x5f
    )) {
      return false;
    }
  }
  return true;
}

/**
 * Sanitize a single path segment into a valid C identifier fragment.
 *
 * Per §19, module path separators (`::` or `.`) collapse to a double
 * underscore. Non-ASCII characters and any character outside the C
 * identifier charset are hashed to an ASCII digest.
 *
 * @param segment - The raw segment string.
 * @returns A sanitized ASCII fragment.
 */
export function sanitizeSegment(segment: string): string {
  if (segment.length === 0) {
    return "_";
  }
  if (isValidCIdentifier(segment)) {
    return segment;
  }
  // Replace `.` and `::` separators with double underscore; replace any
  // other non-identifier character with `_`. If non-ASCII characters are
  // present, hash the entire segment to a stable ASCII digest.
  if (hasNonAscii(segment)) {
    const hash: string = createHash("sha256").update(segment, "utf8").digest("hex");
    return `u${hash.substring(0, 32)}`;
  }
  let out: string = "";
  for (let i: number = 0; i < segment.length; i += 1) {
    const c: string = segment.charAt(i);
    if (c === "." || c === ":") {
      out += "_";
      continue;
    }
    if ((c >= "A" && c <= "Z") || (c >= "a" && c <= "z") || (c >= "0" && c <= "9") || c === "_") {
      out += c;
    } else {
      out += "_";
    }
  }
  if (out.length === 0) {
    return "_";
  }
  // Ensure the first character is a letter or underscore.
  const first: string = out.charAt(0);
  if (!((first >= "A" && first <= "Z") || (first >= "a" && first <= "z") || first === "_")) {
    out = `_${out}`;
  }
  return out;
}

/**
 * Escape underscore-runs of length >= 2 inside a single name component.
 *
 * Per §19 the `__` sequence is the module/item separator, and §19's header
 * mandates "deterministic mangling scheme to avoid collisions" with
 * "ASCII-safe, unique C labels". A component that itself contains a run of
 * `k >= 2` underscores is therefore ambiguous with separator boundaries
 * (module `a__b` + item `c` and module `a` + item `b__c` both mangle to
 * `_aster_a__b__c`), so such runs are escaped as `__k__` (e.g. `a__b` →
 * `a__2__b`). The mapping is injective over the C-identifier alphabet:
 * the encoded text contains `__` only inside `__<digits>__` escapes, and a
 * left-to-right decode of that grammar reconstructs the original component
 * exactly. Single underscores stay literal (§19's own `Maybe_some`
 * spelling demonstrates this). Composed names built from ALREADY-MANGLED
 * inputs (e.g. the result-struct name, which embeds sanitized C type
 * names) must NOT pass through this escape — they bypass it via
 * {@link mangleNameRawItem}.
 *
 * @param segment - One raw module-path segment or item name.
 * @returns The component with every underscore-run of length >= 2 escaped.
 */
export function escapeUnderscoreRuns(segment: string): string {
  if (!segment.includes("__")) {
    return segment;
  }
  let out: string = "";
  let run: number = 0;
  for (let i: number = 0; i < segment.length; i += 1) {
    if (segment.charAt(i) === "_") {
      run += 1;
      continue;
    }
    if (run > 0) {
      out += run === 1 ? "_" : `__${run}__`;
      run = 0;
    }
    out += segment.charAt(i);
  }
  if (run > 0) {
    out += run === 1 ? "_" : `__${run}__`;
  }
  return out;
}

/**
 * Mangle a single module-path string into the `_aster_<module_path>`
 * prefix-portrait portion of a full mangled name.
 *
 * Per §19, module path separators (`::` or `.`) collapse to a double
 * underscore. Empty segments are preserved as `_` so the segment count is
 * unambiguous from the mangled name alone.
 *
 * @param modulePath - The fully-qualified module path.
 * @returns The mangled module-path portion (without the leading prefix).
 */
export function mangleModulePath(modulePath: string): string {
  if (modulePath.length === 0) {
    return "_";
  }
  // Split on either `.` or `::`. The `::` separator must be matched first
  // to avoid double-splitting on a single `.`.
  const segments: string[] = modulePath.split(/::|\./);
  const sanitized: string[] = segments.map((s: string) => escapeUnderscoreRuns(sanitizeSegment(s)));
  return sanitized.join(MODULE_SEPARATOR);
}

/**
 * Mangle a complete {@link ManglableName} into a C identifier.
 *
 * Per §19, the format is:
 *
 * ```text
 * _aster_<module_path>__<item_name>[__<type_args>][__W<witness_uuid_short>]
 * ```
 *
 * Type arguments are joined with `_` (single underscore) and prefixed
 * collectively by `__` (double underscore) to distinguish them from the
 * item name. The witness suffix is appended verbatim.
 *
 * The module-path segments and the item name are RAW source identifiers,
 * so underscore-runs of length >= 2 inside them are escaped (§19's
 * uniqueness mandate — see {@link escapeUnderscoreRuns}). Type-argument
 * fingerprints are already-mangled C type names and are passed through
 * unsanitized of this escape.
 *
 * @param name - The name to mangle.
 * @returns The mangled C identifier.
 */
export function mangleName(name: ManglableName): string {
  const modulePart: string = mangleModulePath(name.modulePath);
  const itemPart: string = escapeUnderscoreRuns(sanitizeSegment(name.itemName));
  return mangleNameFromParts(modulePart, itemPart, name);
}

/**
 * Mangle a {@link ManglableName} whose `itemName` embeds ALREADY-MANGLED
 * C type names (e.g. the §17.10 result-struct name composing sanitized Ok
 * / Err C type names). Such composed item text must not have its embedded
 * separator runs escaped — the embedded names' `__` runs ARE the real
 * component boundaries of the embedded types — so only the module path is
 * component-escaped here. Callers must only pass compiler-composed item
 * names built from mangled inputs, never raw user identifiers.
 *
 * @param name - The name to mangle.
 * @returns The mangled C identifier.
 */
export function mangleNameRawItem(name: ManglableName): string {
  const modulePart: string = mangleModulePath(name.modulePath);
  const itemPart: string = sanitizeSegment(name.itemName);
  return mangleNameFromParts(modulePart, itemPart, name);
}

/**
 * Join the mangled module path, item part, type-argument fingerprints and
 * witness suffix into the final §19 symbol (shared by the escaping and
 * raw-item variants).
 *
 * @param modulePart - The escaped, sanitized module-path portion.
 * @param itemPart   - The sanitized item-name portion.
 * @param name       - The original name (for fingerprints + witness).
 * @returns The mangled C identifier.
 */
function mangleNameFromParts(modulePart: string, itemPart: string, name: ManglableName): string {
  let result: string = `${ASTER_SYMBOL_PREFIX}${modulePart}${MODULE_SEPARATOR}${itemPart}`;
  if (name.typeArgFingerprints.length > 0) {
    const args: string = name.typeArgFingerprints
      .map((fp: string) => sanitizeSegment(fp))
      .join(GENERIC_ARG_SEPARATOR);
    result = `${result}${MODULE_SEPARATOR}${args}`;
  }
  if (name.witnessShort !== null) {
    result = `${result}${WITNESS_PREFIX}${name.witnessShort}`;
  }
  return result;
}

/**
 * Mangle a struct/enum/union typedef name.
 *
 * The naming convention for user-defined aggregate types is
 * `_aster_<module_path>__<TypeName>_t` (the trailing `_t` is a conventional
 * C typedef suffix that helps distinguish type names from function names in
 * the generated source).
 *
 * @param modulePath - The type's defining module path.
 * @param typeName   - The type's source name.
 * @returns The mangled typedef identifier.
 */
export function mangleTypeName(modulePath: string, typeName: string): string {
  return `${mangleName({ modulePath, itemName: typeName, typeArgFingerprints: [], witnessShort: null })}_t`;
}

/**
 * Mangle a struct/enum/union typedef name WITH generic instantiation
 * fingerprints.
 *
 * Per Master Plan §19, distinct generic instantiations
 * of the same aggregate type must produce distinct C typedefs so the
 * C linker never conflates them (e.g. `Matrix[F32,4,4]` ≠
 * `Matrix[F32,2,2]`, `OptimizedHeader[8]` ≠ `OptimizedHeader[16]`).
 *
 * Each type-argument fingerprint is joined into the mangled name per
 * the standard {@link mangleName} convention. When the `fingerprints`
 * array is empty, this falls back to the unparameterized
 * {@link mangleTypeName} form so non-generic aggregates keep their
 * existing symbol names.
 *
 * @param modulePath    - The type's defining module path.
 * @param typeName      - The type's source name.
 * @param fingerprints  - One sanitized fingerprint per generic argument
 *                        (type args use their C type name; const args
 *                        use a `k<value>` prefix).
 * @returns The mangled typedef identifier.
 */
export function mangleTypeNameWithArgs(
  modulePath: string,
  typeName: string,
  fingerprints: readonly string[],
): string {
  if (fingerprints.length === 0) {
    return mangleTypeName(modulePath, typeName);
  }
  return `${mangleName({ modulePath, itemName: typeName, typeArgFingerprints: [...fingerprints], witnessShort: null })}_t`;
}

/**
 * Mangle a top-level constant's C symbol name.
 *
 * Top-level Aster `const` declarations compile to `static const` C
 * declarations (Master Plan §17.18). The C symbol name is mangled using
 * the standard scheme so the constant can be referenced from any
 * translation unit that imports it.
 *
 * @param modulePath - The constant's defining module path.
 * @param constName  - The constant's source name.
 * @returns The mangled C symbol name.
 */
export function mangleConstName(modulePath: string, constName: string): string {
  return mangleName({
    modulePath,
    itemName: constName,
    typeArgFingerprints: [],
    witnessShort: null,
  });
}

/**
 * Mangle a top-level static variable's C symbol name.
 *
 * Per §17.18, Aster `static` declarations compile to C `static` (mutable)
 * declarations. The mangling distinguishes `static` from `const` so the
 * link-time symbol table is unambiguous.
 *
 * @param modulePath  - The static's defining module path.
 * @param staticName  - The static's source name.
 * @returns The mangled C symbol name.
 */
export function mangleStaticName(modulePath: string, staticName: string): string {
  return mangleName({
    modulePath,
    itemName: staticName,
    typeArgFingerprints: [],
    witnessShort: null,
  });
}

/**
 * Mangle the synthesized `TypeInfo` accessor function name for a type
 * annotated `@derive(RuntimeInfo)` (Spec §17.3).
 *
 * The naming convention is `_aster_<module_path>__<TypeName>__type_info`
 * — the `__type_info` suffix is appended to the type's mangled name to
 * form a globally-unique accessor symbol that:
 *
 *   1. Is distinct from the type's typedef symbol (`<...>_t`) so the C
 *      linker never confuses the two.
 *   2. Is distinct from any user-defined function symbol (which would
 *      never carry the `__type_info` suffix).
 *   3. Is deterministic so the CfgBuilder's `extractCalleeDefId` (which
 *      records the type's DefId as the callee) and the CCodegen's
 *      `emitTypeInfoVtables` (which emits the accessor function
 *      definition) agree on the symbol name without needing a shared
 *      side-table.
 *
 * @param modulePath - The type's defining module path.
 * @param typeName   - The type's source name.
 * @returns The mangled TypeInfo accessor function symbol.
 */
export function mangleTypeInfoAccessorName(modulePath: string, typeName: string): string {
  // The type name is composed as an additional MODULE-PATH segment (not a
  // pre-joined item suffix) so a raw user identifier containing the
  // `__type_info` text cannot collide with a real accessor symbol (§19's
  // uniqueness mandate). For identifiers without multi-underscore runs the
  // emitted text is identical to the previous `...__type_info` suffix form.
  return `${mangleName({
    modulePath: `${modulePath}.${typeName}`,
    itemName: "type_info",
    typeArgFingerprints: [],
    witnessShort: null,
  })}`;
}

/**
 * Mangle a local variable name within a single C function body.
 *
 * Local names are not globally unique across the workspace, so they are
 * prefixed with `_l` and the local index. The original source name is
 * preserved as a suffix for debugging readability when it is a valid C
 * identifier.
 *
 * @param localIndex - The MIR `LocalId` numeric value.
 * @param sourceName - The source-level variable name (or `null` for
 *                     compiler-generated temporaries).
 * @returns The mangled local-variable name.
 */
export function mangleLocalName(localIndex: number, sourceName: string | null): string {
  if (sourceName !== null && isValidCIdentifier(sourceName)) {
    return `_l${localIndex}_${sourceName}`;
  }
  return `_l${localIndex}`;
}

/**
 * Mangle a control-flow block label within a single C function body.
 *
 * Per §14.1, MIR control-flow blocks map to C `goto` labels. The label is
 * prefixed with `bb` and the block index.
 *
 * @param blockIndex - The MIR `BlockId` numeric value.
 * @returns The mangled label name.
 */
export function mangleBlockLabel(blockIndex: number): string {
  return `bb${blockIndex}`;
}

/**
 * Mangle a string-literal static-array symbol (Master Plan §17.2 / §19).
 *
 * Aster string literals compile to `static const uint8_t[]` arrays in
 * `.rodata`. The symbol follows §19:
 * `_aster_<module_path>__str_literal_<functionKey>_<N>`.
 *
 * @param modulePath   - Owning module path.
 * @param functionKey  - Stable per-function key (e.g. `f<DefId>`).
 * @param literalIndex - The literal pool index.
 * @returns The mangled literal-array symbol name.
 */
export function mangleStringLiteralName(
  modulePath: string,
  functionKey: string,
  literalIndex: number,
): string {
  return mangleName({
    modulePath,
    itemName: `str_literal_${functionKey}_${literalIndex}`,
    typeArgFingerprints: [],
    witnessShort: null,
  });
}

/**
 * Mangle a Text-literal struct symbol (Master Plan §17.2 / §19).
 *
 * Aster `Text` literals compile to `static const aster_text_t` structs
 * in `.rodata`. The symbol follows §19:
 * `_aster_<module_path>__text_literal_<functionKey>_<N>`.
 *
 * @param modulePath   - Owning module path.
 * @param functionKey  - Stable per-function key (e.g. `f<DefId>`).
 * @param literalIndex - The literal pool index.
 * @returns The mangled Text-literal struct symbol name.
 */
export function mangleTextLiteralName(
  modulePath: string,
  functionKey: string,
  literalIndex: number,
): string {
  return mangleName({
    modulePath,
    itemName: `text_literal_${functionKey}_${literalIndex}`,
    typeArgFingerprints: [],
    witnessShort: null,
  });
}

/**
 * Mangle a closure's environment struct typedef name.
 *
 * Per §17.7, each closure gets its own environment struct typedef. The
 * mangled name is unique per closure site so multiple closures in the
 * same function do not collide.
 *
 * @param closureIndex - The per-function closure index.
 * @returns The mangled closure-env struct name.
 */
export function mangleClosureEnvName(closureIndex: number): string {
  return `_closure_${closureIndex}_env_t`;
}

/**
 * Mangle a closure's execution function name.
 *
 * Per §17.7, the execution function is a static C function that takes the
 * opaque `void*` environment pointer plus the closure's declared
 * parameters and returns the closure's declared return type.
 *
 * @param closureIndex - The per-function closure index.
 * @returns The mangled closure-call function name.
 */
export function mangleClosureCallName(closureIndex: number): string {
  return `_closure_${closureIndex}_call`;
}

/**
 * Mangle a closure's full type struct name.
 *
 * Per §17.7, the closure type itself is a struct containing the function
 * pointer and the environment struct.
 *
 * @param closureIndex - The per-function closure index.
 * @returns The mangled closure-type struct name.
 */
export function mangleClosureTypeName(closureIndex: number): string {
  return `_closure_${closureIndex}_t`;
}

/**
 * Mangle an async state-machine frame struct name.
 *
 * Per §17.13, each async function compiles to a state-machine struct
 * holding the local variables across yield points.
 *
 * @param asyncIndex - The per-module async function index.
 * @returns The mangled async-state-machine struct name.
 */
export function mangleAsyncFrameName(asyncIndex: number): string {
  return `_SM_${asyncIndex}_t`;
}

/**
 * Mangle an async state-machine poll function name.
 *
 * Per §17.13, the poll function is the single entry point the executor
 * calls to advance the coroutine.
 *
 * @param asyncIndex - The per-module async function index.
 * @returns The mangled async-poll function name.
 */
export function mangleAsyncPollName(asyncIndex: number): string {
  return `_SM_${asyncIndex}_poll`;
}

/**
 * Mangle an enum's tag typedef name.
 *
 * Per §17.4, the enum's tag enum is emitted as a separate typedef so
 * variant types can reference it.
 *
 * Per Master Plan §19, distinct generic
 * instantiations of the same enum must produce distinct C tag-typedef
 * names so the C linker never conflates them (e.g.
 * `PollResult[TaskA]` ≠ `PollResult[TaskB]`,
 * `Result[I32, IOError]` ≠ `Result[F64, IOError]`).
 *
 * @param modulePath    - The enum's defining module path.
 * @param enumName      - The enum's source name.
 * @param typeArgFingerprints - Optional fingerprints per generic argument
 *                        (same scheme as {@link mangleTypeNameWithArgs}).
 *                        When absent or empty, the unparameterized form
 *                        is used (backward compatible with non-generic
 *                        enums).
 * @returns The mangled enum-tag typedef name.
 */
export function mangleEnumTagName(
  modulePath: string,
  enumName: string,
  typeArgFingerprints?: readonly string[],
): string {
  return `${mangleName({ modulePath, itemName: enumName, typeArgFingerprints: typeArgFingerprints ?? [], witnessShort: null })}_tag_t`;
}

/**
 * Mangle an interface's vtable typedef name.
 *
 * Per §17.8, each interface declaration compiles to a static C vtable
 * struct typedef. A GENERIC interface's per-instance vtable (the
 * interface's generic parameters substituted with the existential's
 * concrete type arguments) passes the argument C type names as
 * `typeArgFingerprints`, producing a distinct typedef per instantiation
 * (`any Source[U32]` and `any Source[U64]` carry differently-typed
 * slots — e.g. `Task[Maybe[U32]]` vs `Task[Maybe[U64]]` returns — and
 * must never share a C struct). Non-generic interfaces (and template
 * references) keep the unparameterized form.
 *
 * @param modulePath    - The interface's defining module path.
 * @param interfaceName - The interface's source name.
 * @param typeArgFingerprints - Per-instance argument C type names
 *        (already-mangled, per §19's raw-fingerprint convention). Empty
 *        for the unparameterized template form.
 * @returns The mangled vtable typedef name.
 */
export function mangleVtableTypeName(
  modulePath: string,
  interfaceName: string,
  typeArgFingerprints: readonly string[] = [],
): string {
  return `${mangleName({ modulePath, itemName: interfaceName, typeArgFingerprints, witnessShort: null })}_vtable_t`;
}

/**
 * Mangle an existential `any Interface` typedef name.
 *
 * Per §17.8, existentials compile to 2-word fat pointers (data + vtable).
 * A generic interface's per-instance existential passes the argument C
 * type names as `typeArgFingerprints` — each instantiation of
 * `any I[T]` is its own C type whose `_vtable` member points at that
 * instantiation's vtable. Non-generic existentials keep the
 * unparameterized form.
 *
 * @param modulePath    - The interface's defining module path.
 * @param interfaceName - The interface's source name.
 * @param typeArgFingerprints - Per-instance argument C type names (empty
 *        for the unparameterized form).
 * @returns The mangled existential typedef name.
 */
export function mangleExistentialTypeName(
  modulePath: string,
  interfaceName: string,
  typeArgFingerprints: readonly string[] = [],
): string {
  return `${mangleName({ modulePath, itemName: `any_${interfaceName}`, typeArgFingerprints, witnessShort: null })}_t`;
}

/**
 * Mangle a trampoline function name for a single (Concrete, Interface)
 * conformance pair (Master Plan §17.8 / §19).
 *
 * Format: `_aster_<module_path>__<Concrete>__<Interface>__<method>__trampoline`
 * under Master Plan §19:
 * `_aster_<module_path>__<item_name>[__<type_args>][__W<witness_uuid_short>]`.
 *
 * The Concrete / Interface / method components are composed as additional
 * MODULE-PATH segments (not as a pre-joined item name) so each raw source
 * identifier is component-escaped individually — a user function literally
 * named `<Concrete>__<Interface>__<method>__trampoline` can no longer
 * collide with the trampoline of that (Concrete, Interface, method) triple
 * (§19's uniqueness mandate). For identifiers without multi-underscore
 * runs the emitted text is identical to the pre-escape composed form.
 *
 * @param modulePath    - Defining module path for the conformance.
 * @param concreteName  - The concrete type's source name.
 * @param interfaceName - The interface's source name.
 * @param methodName    - The interface method's source name.
 * @param typeArgFingerprints - Monomorphization type-arg fingerprints (§19).
 * @param witnessShort  - `__W` witness UUID short (8 hex digits, §19).
 * @returns The mangled trampoline function name.
 */
export function mangleTrampolineName(
  modulePath: string,
  concreteName: string,
  interfaceName: string,
  methodName: string,
  typeArgFingerprints: readonly string[] = [],
  witnessShort: string | null = null,
): string {
  return mangleName({
    modulePath: `${modulePath}.${concreteName}.${interfaceName}.${methodName}`,
    itemName: "trampoline",
    typeArgFingerprints,
    witnessShort,
  });
}

/**
 * Mangle a vtable instance name for a single (Concrete, Interface) pair
 * (Master Plan §17.8 / §19).
 *
 * Format: `_aster_<module_path>__<Concrete>__<Interface>__vtable`
 * under Master Plan §19:
 * `_aster_<module_path>__<item_name>[__<type_args>][__W<witness_uuid_short>]`.
 *
 * The Concrete / Interface components are composed as additional
 * MODULE-PATH segments (not as a pre-joined item name) so each raw source
 * identifier is component-escaped individually — a user identifier
 * reproducing the composed form can no longer collide with the vtable
 * instance of that (Concrete, Interface) pair (§19's uniqueness mandate).
 * For identifiers without multi-underscore runs the emitted text is
 * identical to the pre-escape composed form.
 *
 * @param modulePath    - Interface (or conformance) module path.
 * @param concreteName  - The concrete type's source name.
 * @param interfaceName - The interface's source name.
 * @param typeArgFingerprints - Monomorphization type-arg fingerprints (§19).
 * @param witnessShort  - `__W` witness UUID short (8 hex digits, §19).
 * @returns The mangled vtable-instance name.
 */
export function mangleVtableInstanceName(
  modulePath: string,
  concreteName: string,
  interfaceName: string,
  typeArgFingerprints: readonly string[] = [],
  witnessShort: string | null = null,
): string {
  return mangleName({
    modulePath: `${modulePath}.${concreteName}.${interfaceName}`,
    itemName: "vtable",
    typeArgFingerprints,
    witnessShort,
  });
}

/**
 * Mangle a C-level unwind label for a single function's cleanup block.
 *
 * Per §17.9, each function with `defer` blocks emits a `_cleanup_<N>`
 * label that the `setjmp` unwind path jumps to.
 *
 * @param cleanupIndex - The per-function cleanup-block index.
 * @returns The mangled cleanup-label name.
 */
export function mangleCleanupLabel(cleanupIndex: number): string {
  return `_cleanup_${cleanupIndex}`;
}

/**
 * Mangle a result-struct typedef name for a `raises` function
 * (Master Plan §17.10 / §19).
 *
 * @param okTypeName  - The Ok payload's C type name.
 * @param errTypeName - The Err payload's C type name.
 * @returns The mangled result-struct typedef name.
 */
export function mangleResultTypeName(okTypeName: string, errTypeName: string): string {
  const okSan: string = sanitizeSegment(okTypeName);
  const errSan: string = sanitizeSegment(errTypeName);
  // The composed item name embeds ALREADY-MANGLED C type names, so the
  // raw-item path is mandatory here (escaping would corrupt the embedded
  // `__` component boundaries of the payload types).
  return `${mangleNameRawItem({
    modulePath: "_",
    itemName: `result_${okSan}_${errSan}`,
    typeArgFingerprints: [],
    witnessShort: null,
  })}_t`;
}

/**
 * Mangle a tuple typedef name.
 *
 * Per §17.23, tuples compile to struct typedefs with numerically-indexed
 * `_0`, `_1`, ... fields.
 *
 * @param elemTypeNames - The C type names of the tuple's elements, in order.
 * @returns The mangled tuple typedef name.
 */
export function mangleTupleTypeName(elemTypeNames: readonly string[]): string {
  const parts: string = elemTypeNames.map((n: string) => sanitizeSegment(n)).join("_");
  return `_tuple_${parts}_t`;
}

/**
 * Mangle a sum-type typedef name (anonymous `A | B | C`).
 *
 * Per §17.5, anonymous sum types share the tagged-union layout of enums.
 * The variant ordering is sorted alphabetically for stable layouts.
 *
 * @param armTypeNames - The C type names of the sum's arms, in canonical
 *                       (alphabetical) order.
 * @returns The mangled sum-type typedef name.
 */
export function mangleSumTypeName(armTypeNames: readonly string[]): string {
  const parts: string = armTypeNames.map((n: string) => sanitizeSegment(n)).join("_");
  return `_sum_${parts}_t`;
}

/**
 * Mangle a span typedef name.
 *
 * Per §17.2, spans compile to a 2-word fat pointer struct (data + length).
 *
 * @param elemTypeName - The C type name of the span's element type.
 * @returns The mangled span typedef name.
 */
export function mangleSpanTypeName(elemTypeName: string): string {
  return `aster_span_${sanitizeSegment(elemTypeName)}_t`;
}

/**
 * Mangle an array typedef name.
 *
 * Per §17.16, arrays compile to C arrays wrapped in a struct so they
 * carry their length in the type system.
 *
 * @param elemTypeName - The C type name of the array's element type.
 * @param length       - The array's length (a non-negative integer).
 * @returns The mangled array typedef name.
 */
export function mangleArrayTypeName(elemTypeName: string, length: bigint): string {
  return `aster_Array_${sanitizeSegment(elemTypeName)}_${length.toString()}_t`;
}

/**
 * Mangle a `MutBypass[T]` typedef name.
 *
 * Per §17.17, `MutBypass[T]` compiles to a wrapper struct that disables
 * C's Type-Based Alias Analysis (TBAA) for that specific structure.
 *
 * @param innerTypeName - The C type name of the wrapped type.
 * @returns The mangled MutBypass typedef name.
 */
export function mangleMutBypassTypeName(innerTypeName: string): string {
  return `aster_MutBypass_${sanitizeSegment(innerTypeName)}_t`;
}

/**
 * Mangle a `Task[T]` typedef name.
 *
 * Per §17.13, `Task[T]` compiles to a fat-pointer struct referencing the
 * coroutine frame + vtable.
 *
 * @param resultTypeName - The C type name of the task's result payload.
 * @returns The mangled Task typedef name.
 */
export function mangleTaskTypeName(resultTypeName: string): string {
  return `aster_Task_${sanitizeSegment(resultTypeName)}_t`;
}

/**
 * Mangle a `Maybe[T]` typedef name.
 *
 * Per §17.4, `Maybe[T]` for pointer-typed payloads uses the niche
 * optimization (NULL sentinel); for non-pointer payloads, it compiles to
 * the standard tagged-union layout.
 *
 * @param innerTypeName - The C type name of the payload type.
 * @returns The mangled Maybe typedef name.
 */
export function mangleMaybeTypeName(innerTypeName: string): string {
  return `aster_Maybe_${sanitizeSegment(innerTypeName)}_t`;
}

/**
 * Mangle an opaque typedef name.
 *
 * Per §17.25, opaque types compile to incomplete C structs in external
 * modules and to complete structs in the defining module.
 *
 * @param modulePath - The opaque type's defining module path.
 * @param typeName   - The opaque type's source name.
 * @returns The mangled opaque typedef name.
 */
export function mangleOpaqueTypeName(modulePath: string, typeName: string): string {
  return mangleTypeName(modulePath, typeName);
}

/**
 * Truncate a full witness UUID (64 hex chars) to the short form (8 hex
 * chars) used in mangled names per §19.
 *
 * @param fullWitnessHex - The full SHA-256 witness UUID hex string.
 * @returns The 8-char short form.
 */
export function truncateWitnessShort(fullWitnessHex: string): string {
  return fullWitnessHex.substring(0, WITNESS_SHORT_HEX_LEN);
}

/**
 * Convert a `DefId` to a stable, mangled "anon" placeholder name used
 * for synthetic compiler-generated items that have no source name.
 *
 * @param defId - The DefId of the synthetic item.
 * @returns A mangled placeholder name.
 */
export function mangleAnonFromDefId(defId: DefId): string {
  return `anon_${defId as number}`;
}
