/**
 * @file MetaVm.ts
 * @module asterc.phase6_meta_ctfe.metavm
 *
 * Sandboxed MIR bytecode interpreter for `meta fun` evaluation.
 *
 * Per Master Plan §12.1 and Spec §11.5, the MetaVm is the sandboxed
 * Turing-complete interpreter that executes `meta fun` declarations when
 * demanded by the query engine. It is a **MIR bytecode interpreter**, NOT an
 * AST interpreter (per the Master Plan): the `ctfe_eval`
 * query internally demands `mir_of(DefId)`, and the resulting `MirFunction`
 * is fed into the MetaVm for execution.
 *
 * ## Capabilities Sandbox (§11.5, §14.6.3)
 *
 * The MetaVm exposes no file I/O, no network I/O, no environment-variable
 * access, and no subprocess spawning unless the package's `meta_capabilities`
 * record explicitly grants them. Violations abort compilation with
 * `E0401: Meta capability violation`.
 *
 * ## Step Limit (§12.1, §12.4)
 *
 * A monotonic instruction step counter is maintained. If it exceeds the
 * configurable limit (default: 10,000,000 steps), the MetaVm emits
 * `E0402: CTFE step limit exceeded in meta function` and aborts.
 *
 * ## Meta→Const Call Discipline (§11.8)
 *
 * A `meta fun` may only call other `meta fun`s or `const fun`s. Calling a
 * plain runtime `fun` from inside a `meta fun` aborts with
 * `E0403: meta function cannot call non-const runtime function`.
 *
 * ## Compile-Time Meta Intrinsics Interception (§12.1)
 *
 * The MetaVm implements an interception table that wires the
 * `core.meta.ast` AST-manipulation intrinsics (e.g. `expr_unwrap_tuple`,
 * `ast_ident_new`, `expr_is_tuple`, `expr_into_list`, `ast_list_len`,
 * `ast_list_get`), the reflection intrinsics (e.g. `type_info_fields`,
 * `field_name`, `type_node_name`, `type_node_is_generic_instantiation_of`),
 * and the literal-constructor intrinsics (e.g. `expr_from_text`,
 * `expr_from_usize`, `expr_from_byte`, `expr_from_bool`) directly to native
 * TypeScript handlers.
 *
 * ## MetaValue
 *
 * The runtime value type used by the MetaVm. Per Spec §12.1, the value union
 * covers AST handles, primitive scalars, arrays, type info, and AstList
 * (for flat-splicing multiple decls from a single quote).
 */

import {
  type MirFunction,
  type MirBody,
  type MirInstr,
  type BasicBlock,
  type BlockId,
  type Operand,
  type Constant,
  type Rvalue,
  type Place,
  type Projection,
  type BinaryOp,
  type UnaryOp,
  type LocalDecl,
  makeBlockId,
} from "../mir/MirNodes";
import { type DefId, makeModuleId } from "../common/Symbol";
import { type TypeId, type TypeRepr, type PrimitiveType } from "../common/Types";
import { type Result, type LookupResult, ok, err, notFound, type NotFound } from "../common/Result";
import { readFileSync as hostReadFileSync, writeFileSync as hostWriteFileSync } from "node:fs";
import { SYNTHETIC_SPAN } from "../common/Span";
import { AST_ARENA_CONSTRUCT_DEFID } from "../common/Builtins";
import { type MetaCapabilities } from "../driver/Workspace";
import {
  HygieneContext,
  type HygieneId,
  type HygienicIdent,
  type ExpansionContext,
  type SyntaxProvenance,
  UNTAGGED_HYGIENE_ID,
  E0401_META_CAPABILITY_VIOLATION,
  E0402_CTFE_STEP_LIMIT,
  E0403_META_CALLS_NON_CONST,
  E0405_MACRO_RECURSION_LIMIT,
  E0501_UNSAFE_UNVERIFIABLE_IN_CTFE,
  E0502_CONST_VALUE_LEAKS_CTFE_PTR,
  E0503_CTFE_ARITHMETIC_TRAP,
  E0504_CTFE_INVALID_CONSTANT_OPERATION,
  E0505_CTFE_EVALUATOR_FAULT,
  makeHygieneId,
  makeUntaggedIdent,
  makeSynthesizedProvenance,
  makeExplicitArgumentProvenance,
  type OriginModuleId,
} from "./HygieneContext";
import type { QuoteExpander } from "./QuoteExpander";
import type { SourceSpan } from "../common/Span";

/**
 * A handle to a synthesized AST node held inside the MetaVm's arena.
 *
 * Handles are opaque to the rest of the compiler; only the MetaVm can
 * dereference them. The arena is per-compilation: handles are not stable
 * across `asterc build` invocations and must never be serialized into AMU
 *.
 */
export type AstHandleId = number & { readonly __brand: "AstHandleId" };

/**
 * Construct a branded {@link AstHandleId}.
 *
 * @param raw - The raw arena index.
 * @returns A branded `AstHandleId`.
 */
export function makeAstHandleId(raw: number): AstHandleId {
  return raw as AstHandleId;
}

/**
 * Upper bound on the shift amount accepted by the MetaVm's `Shl`/`Shr`
 * evaluation of unbounded meta integers.
 *
 * The language specification (§7.7 "Shifts & Zero-Division") traps on
 * out-of-range shift counts, and the runtime shift helpers (Master Plan
 * §17.11) trap for `shift < 0 || shift >= bit_width` on every concrete
 * integer width (max 128 bits). Meta-level integers are unbounded, so
 * the bound here exists to keep a single shift instruction's result —
 * a BigInt of `shift` bits — from consuming unbounded memory: at this
 * cap the result is at most 128 KiB. Negative amounts always trap,
 * matching the runtime; amounts above the cap are rejected with a CTFE
 * error rather than allocated.
 */
const MAX_CTFE_SHIFT_AMOUNT: bigint = 1n << 20n;

/**
 * Upper bound on the element count accepted by the MetaVm's `Repeat`
 * rvalue evaluation (array repeat aggregates such as `[0u8; N]`).
 *
 * The repeat path materializes every element as a `MetaValue` entry in
 * the CTFE arena in a single allocation whose size is driven by the
 * literal count — an allocation the per-root step budget cannot
 * interrupt (the fill loop performs no VM steps). Without a bound, a
 * huge count (e.g. `[0u8; 10_000_000_000]`) attempts a multi-gigabyte
 * array and OOMs the compiler process, which no `try`/`catch` can
 * convert into a diagnostic. Negative counts are rejected as well:
 * `new Array(n)` throws a JS `RangeError` that would otherwise surface
 * as a misleading internal-fault diagnostic. The cap (1,048,576
 * elements) comfortably exceeds every realistic compile-time array
 * while bounding one repeat to a modest allocation.
 */
const MAX_CTFE_REPEAT_COUNT: bigint = 1n << 20n;

/**
 * The inclusive representable-value range of a width-tracked primitive
 * integer type (§4.1).
 *
 * The CTFE arithmetic evaluator uses this range for two purposes that
 * mirror the runtime's checked/wrapping helpers (Master Plan §17.11):
 *
 *  - **Overflow detection**: a default `+`/`-`/`*` whose unbounded
 *    result falls outside the range is a compile-time error (Spec §7.7:
 *    "any compile-time constant arithmetic causing an overflow is
 *    evaluated as a strict compiler error"), matching the runtime's
 *    `__builtin_*_overflow` panic.
 *  - **Two's-complement wrapping**: the wrapping operators `+%`/`-%`/`*%`
 *    reduce their unbounded result back into the range, matching the
 *    runtime's unsigned-cast wrapping helpers.
 *
 * `Isize`/`Usize` are width-tracked at 64 bits, matching
 * {@link MetaVm.PRIM_BITS} and the fold-side range guard in
 * `intFitsPrimitiveRange`.
 */
interface IntRange {
  /** Smallest representable value (negative for signed types). */
  readonly min: bigint;
  /** Largest representable value. */
  readonly max: bigint;
  /** The primitive the range was computed from (for diagnostics). */
  readonly prim: PrimitiveType;
}

/**
 * Profiling counters for one `const`/`meta` call when `--profile-meta` is
 * enabled (Master Plan §12.1).
 *
 * Totals are exact measured per-function aggregates across nested source and
 * AMU-loaded meta/const execution. Sorted by canonical function identity
 * (DefId ascending) for deterministic emission.
 */
export interface MetaCallProfileEntry {
  /**
   * Canonical function identity (session DefId, or AMU Canonical ID when the
   * callee was loaded from Section 5).
   */
  readonly defId: DefId;
  /** Number of times this DefId was entered (including nested calls). */
  callCount: number;
  /** Cumulative wall-clock milliseconds spent in this callee (inclusive). */
  elapsedMs: number;
  /** Cumulative MIR steps charged to this callee. */
  steps: number;
  /**
   * Number of times evaluation of this DefId (or a nested tick while it was
   * the active frame) hit the CTFE step limit (E0402 / Phase 10 item 1).
   */
  stepLimitFailures: number;
}

/**
 * Reflection metadata for a single struct/enum/union field, returned by the
 * `type_info_fields` intrinsic.
 */
export interface MetaFieldInfo {
  /** The field's source-level name. */
  readonly name: string;
  /** The field's resolved `TypeId` (for downstream signature queries). */
  readonly typeId: TypeId;
  /** The field's offset in bytes within the enclosing struct (per §6.5). */
  readonly offset: number;
  /**
   * Arena-ready `TypeNode` payload for the field's declared type, used by
   * the `field_type_node` intrinsic.
   */
  readonly typeNodePayload: unknown;
}

/**
 * The reflective `TypeInfo` value (Spec §11.10). Returned by `T.info()` and
 * consumed by the reflection intrinsics.
 */
export interface MetaTypeInfo {
  /** The type's fully-qualified name. */
  readonly name: string;
  /** The type's interned `TypeId`. */
  readonly typeId: TypeId;
  /** The type's size in bytes. */
  readonly size: number;
  /** The type's alignment in bytes. */
  readonly align: number;
  /** The type's fields (empty for non-struct types). */
  readonly fields: readonly MetaFieldInfo[];
  /** Whether the type is a generic instantiation. */
  readonly isGenericInstantiation: boolean;
  /** The type's generic arguments (empty for non-generic types). */
  readonly genericArgs: readonly TypeId[];
}

/**
 * The runtime value type used by the MetaVm.
 *
 * Per Spec §12.1, this is the literal value union: AST handles, primitive
 * scalars, arrays, type info, and AstList (for flat-splicing).
 *
 * The {@link Bytes} variant is added because const expressions may
 * produce byte buffers (e.g. compile-time string manipulation in
 * `generate_getter`).
 *
 * The {@link Float} variant is required by the language's constant
 * surface: Spec §6.3 makes compile-time evaluable `const` items with
 * floating-point values (e.g. `pub const Pi: F64 = 3.141592653589793`)
 * part of the language, so the CTFE value domain must represent IEEE 754
 * floats exactly as the emitted C computes with them (`float`/`double`).
 *
 * The {@link Unit} variant represents the void value produced by `Void`
 * expressions and side-effect-only statements.
 */
/**
 * Runtime value type used by the MetaVm.
 *
 * Primitive scalar wrappers (`Int`/`Bool`/`Text`) intentionally expose
 * mutable payload fields so the interpreter can mutate them in-place
 * during tight CTFE loops (Master Plan §12.4 / Phase 5 item 9) without
 * allocating a fresh MetaValue object per arithmetic/store update.
 * Aggregate kinds keep mutable `items` arrays for the same reason.
 * Handle kinds remain opaque compilation-local arena references.
 */
export type MetaValue =
  | { readonly kind: "DeclHandle"; readonly id: AstHandleId }
  | { readonly kind: "ExprHandle"; readonly id: AstHandleId }
  | { readonly kind: "TypeHandle"; readonly id: AstHandleId }
  | { readonly kind: "PatHandle"; readonly id: AstHandleId }
  | { readonly kind: "Int"; n: bigint }
  | { readonly kind: "Float"; value: number }
  | { readonly kind: "Bool"; b: boolean }
  | { readonly kind: "Text"; s: string }
  | { readonly kind: "Bytes"; readonly data: Uint8Array }
  | { readonly kind: "Array"; readonly items: MetaValue[] }
  | { readonly kind: "TypeInfo"; readonly info: MetaTypeInfo }
  | { readonly kind: "Field"; readonly field: MetaFieldInfo }
  | { readonly kind: "AstList"; readonly items: MetaValue[] }
  | { readonly kind: "Unit" };

/**
 * Construct a {@link MetaValue} of kind `Int`.
 *
 * @param n - The bigint value.
 * @returns A `MetaValue::Int`.
 */
export function metaInt(n: bigint): MetaValue {
  return { kind: "Int", n };
}

/**
 * Construct a {@link MetaValue} of kind `Float`.
 *
 * The payload is the IEEE 754 value the CTFE computes with. Producers
 * are responsible for width fidelity: an F32 result must already be
 * rounded to single precision (`Math.fround`) so the folded value
 * matches the C `float` the runtime computes with.
 *
 * @param value - The IEEE 754 value.
 * @returns A `MetaValue::Float`.
 */
export function metaFloat(value: number): MetaValue {
  return { kind: "Float", value };
}

/**
 * Construct a {@link MetaValue} of kind `Bool`.
 *
 * @param b - The boolean value.
 * @returns A `MetaValue::Bool`.
 */
export function metaBool(b: boolean): MetaValue {
  return { kind: "Bool", b };
}

/**
 * Construct a {@link MetaValue} of kind `Text`.
 *
 * @param s - The string value.
 * @returns A `MetaValue::Text`.
 */
export function metaText(s: string): MetaValue {
  return { kind: "Text", s };
}

/**
 * Construct a {@link MetaValue} of kind `Unit`.
 *
 * @returns The `MetaValue::Unit`.
 */
export function metaUnit(): MetaValue {
  return { kind: "Unit" };
}

/**
 * Mutate an existing primitive MetaValue wrapper in-place when the
 * destination local already holds a matching kind (Master Plan §12.4).
 * Falls back to returning `src` when kinds differ so the caller can
 * replace the slot.
 *
 * Ownership precondition (§12.4 "In-Place Register Mutation"): the
 * in-place path is only sound when `dest` is exclusively owned by the
 * slot being stored into. Slot ownership is established by
 * {@link MetaVm.cloneSlotValue} at every binding boundary (parameter
 * binding, slot takeover, aggregate item binding); a wrapper that is
 * reachable from another slot, the caller's frame, or the const cache
 * must never reach the in-place path as `dest`.
 *
 * @param dest - Existing local slot value (may be mutated).
 * @param src  - Computed source value.
 * @returns The value that should occupy the local slot.
 */
export function assignMetaValueInPlace(dest: MetaValue | undefined, src: MetaValue): MetaValue {
  if (dest === undefined) {
    return src;
  }
  if (dest.kind === "Int" && src.kind === "Int") {
    dest.n = src.n;
    return dest;
  }
  if (dest.kind === "Bool" && src.kind === "Bool") {
    dest.b = src.b;
    return dest;
  }
  if (dest.kind === "Text" && src.kind === "Text") {
    dest.s = src.s;
    return dest;
  }
  return src;
}

/**
 * Whether a CTFE {@link MetaValue} carries a heap allocation that must not
 * cross the CTFE→runtime boundary (Spec §6.4.1 / Phase 9 item 8 / E0502).
 *
 * Only values that reference the CTFE AST arena by handle leak — today that
 * is an `AstList` whose items carry arena handles. A `Bytes` value is a
 * self-contained byte blob (`Uint8Array`, no arena handle inside), so it is
 * a legitimate compile-time constant and MUST NOT be flagged: flagging it
 * rejected the legal `const X: Span[Byte] = b"…"` (probe-proven
 * false positive, live once byte-string lexing landed).
 *
 * @param value - MetaValue to inspect.
 * @returns `true` if the value leaks CTFE heap state.
 */
export function metaValueLeaksCtfePointer(value: MetaValue): boolean {
  if (value.kind === "Array" || value.kind === "AstList") {
    return value.items.some(metaValueLeaksCtfePointer);
  }
  return false;
}

/**
 * The error type returned by the MetaVm.
 *
 * Per the Master Plan, all error handling uses `Result<T, E>`
 * instead of exceptions. The MetaVm accumulates errors and returns them
 * via `Result.err`.
 */
export interface MetaVmError {
  /** The diagnostic code (one of the `E0401`/`E0402`/etc. constants). */
  readonly code: string;
  /** Human-readable message. */
  readonly message: string;
  /** The DefId of the meta fun being executed when the error occurred. */
  readonly defId: DefId | null;
}

/**
 * A single entry in the AST arena: the AST node's serialized form, plus its
 * `HygieneId` and `OriginModuleId` tags for downstream name resolution.
 *
 * The arena is populated by `quote do ... end` expansion (see
 * {@link QuoteExpander}) and by the literal-constructor intrinsics
 * (`ast_ident_new`, `expr_from_text`, etc.).
 */
export interface ArenaEntry {
  /** The arena-assigned handle. */
  readonly id: AstHandleId;
  /**
   * The AST node's serialized form. The exact representation is determined
   * by the {@link QuoteExpander}; consumers treat it as opaque.
   */
  readonly payload: unknown;
  /** The hygiene id of the macro invocation that synthesized this node. */
  readonly hygieneId: HygieneId;
  /** The origin module of the macro that synthesized this node. */
  readonly originModule: unknown;
  /**
   * Syntax provenance (Phase 6): synthesized vs explicit-argument.
   * Absent on legacy entries is treated as synthesized.
   */
  readonly provenance?: SyntaxProvenance;
}

/**
 * The outcome of executing a single MIR instruction.
 *
 * The interpreter loop consumes these to decide whether to fall through,
 * jump to another block, return from the function, or abort.
 */
type InstrOutcome =
  | { readonly kind: "continue" }
  | { readonly kind: "jump"; readonly target: BlockId }
  | { readonly kind: "return"; readonly value: MetaValue }
  | { readonly kind: "error" };

/**
 * The MetaVm's per-compilation state: the AST arena, the meta-intrinsics
 * interception table, and the active capabilities.
 *
 * A single `MetaVm` instance is constructed per `asterc build` invocation
 * and shared across all `meta fun` and `const fun` evaluations in that
 * compilation.
 */
/**
 * Capability bits granted to a package's meta functions (Phase 9 item 1).
 * Alias of {@link MetaCapabilities} kept local for MetaVm call sites.
 */
export type MetaCapabilitySet = MetaCapabilities;

/**
 * Provider that returns the defining package's meta capability set for a
 * function DefId (Phase 9 item 1). Capabilities follow the defining package,
 * never the build-root package.
 */
export type CapabilitiesForDefProvider = (defId: DefId) => MetaCapabilities;

/**
 * Provider that validates dependency SRI before meta MIR from a package may
 * execute (Phase 9 item 2). Returns `true` when SRI is valid or not required.
 */
export type SriValidationProvider = (defId: DefId) => boolean;

/**
 * Async reflection demand provider (Phase 9 items 5–6). Routes Type.info /
 * layout / bounds through `QueryContext.demand` so Sec6 edges and cycles are
 * recorded identically for source and AMU-loaded macros.
 */
export type ReflectTypeInfoProvider = (
  typeNodePayload: unknown,
  callerDefId: DefId | null,
) => Promise<MetaTypeInfo | null>;

/**
 * Synchronous resolver from a {@link TypeId} to its canonical
 * {@link TypeRepr}. Used by the MIR `Cast` rvalue evaluator to determine
 * the target type's primitive kind (and thus the correct truncation /
 * sign-extension mask) when evaluating compile-time casts (§12.4).
 *
 * When no resolver is wired (e.g. in unit tests), the Cast evaluator
 * falls back to returning the operand unchanged (the typechecker
 * guarantees the cast is valid, but the CTFE value may be incorrect for
 * truncating casts).
 */
export type TypeReprResolver = (typeId: TypeId) => TypeRepr | null;

/**
 * Synchronous resolver from an enum `DefId` plus a variant name to the
 * variant's declaration-order index — the same index the pattern-match
 * lowering compares against `Discriminant` (Master Plan §17.24) and the C
 * codegen stores in the enum's `._tag` field. Used by the MIR `Aggregate`
 * rvalue evaluator to tag enum-variant values with their variant index
 * during compile-time evaluation.
 *
 * When no resolver is wired (e.g. in unit tests), enum-variant aggregates
 * materialize untagged and `Discriminant` on them is a diagnostic instead
 * of a folded tag.
 */
export type EnumVariantIndexResolver = (enumDefId: DefId, variantName: string) => number | null;

/**
 * Nominal field-type oracle for the CTFE place-projection type walk
 * (§6.4.1 operation-level E0501 sanitizer).
 *
 * Given a nominal type's `DefId` (struct / union / enum) and its concrete
 * generic arguments, returns the INSTANTIATED `TypeId` of every member
 * field in declaration order — for structs and unions the member fields,
 * for enums one entry per variant carrying the variant's payload type
 * (the same `Signature.fields` layout `specializedStructFieldsOf`
 * specializes for generic structs).
 *
 * The place-projection evaluator folds a place's static type alongside
 * its projection chain so the `Deref` projection can distinguish a
 * legitimate `ref T` dereference (transparent — the pointee IS the
 * value in CTFE) from a raw-pointer dereference (unverifiable — the
 * interpreter has no address space — E0501). The decision needs the
 * place's TYPE, not the value's shape: a `ref int` and a `ptr int`
 * dereference flow the exact same scalar `MetaValue`.
 *
 * When no provider is wired (e.g. in unit tests), field steps of the
 * type walk resolve to "unknown" and the `Deref` decision falls back to
 * the fail-closed scalar rule.
 */
export type NominalFieldTypesProvider = (
  defId: DefId,
  args: readonly TypeId[],
) => LookupResult<readonly TypeId[]>;

/**
 * The §6.4.1 classification of one `Deref` projection encountered during
 * compile-time evaluation, as classified by the place-projection type
 * walk:
 *
 * - `"raw-pointer"` — the place's static type is a raw `Ptr`: the pointee
 *   is unverifiable because the interpreter has no address space — E0501.
 * - `"unverified"` — the place's static type is unavailable and the value
 *   is scalar-shaped, the exact shape that cannot be classified without
 *   the type (a legal `ref int` and an unverifiable `ptr int` flow the
 *   same scalar MetaValue) — fail closed with E0501.
 *
 * The classifier signals "transparent dereference (no trap)" with a
 * `notFound` result rather than a third variant.
 */
export type DerefVerdict = "raw-pointer" | "unverified";

/**
 * Static argument-type information for one MIR `Call` argument, recovered
 * from the enclosing body's local declarations. Lets the intrinsic dispatch
 * compute type-level results (e.g. `size_of(v)` → the size of `v`'s type)
 * that value-level MetaValues cannot express.
 */
export interface CtfeArgTypeInfo {
  /** The argument operand's base TypeId (`undefined` when not static). */
  readonly baseType: TypeId | undefined;
  /** Projections applied to `baseType`, in left-to-right order. */
  readonly projections: readonly Projection[];
}

/**
 * Static layout oracle for CTFE layout intrinsics (`size_of` / `align_of`).
 *
 * The provider folds `baseType` through `projections` (Deref / Index) on
 * the orchestrator side — where the type interner lives — and returns the
 * layout record, or `null` when the type is not statically resolvable.
 */
export type TypeLayoutProvider = (
  baseType: TypeId,
  projections: readonly Projection[],
) => { readonly size: number; readonly align: number } | null;

/**
 * Denied capability set used when no defining package can be resolved.
 */
export const DENIED_META_CAPABILITIES: MetaCapabilities = {
  readEnv: false,
  filesystem: false,
  network: false,
};

/**
 * Maximum nested `evalCall` depth for const/meta evaluation.
 *
 * Direct JS recursion of `evalCall` would overflow the V8 stack long
 * before a multi-million `--ctfe-step-limit` could fire. Exceeding this
 * depth is reported as {@link E0402_CTFE_STEP_LIMIT} (runaway CTFE),
 * matching the step-limit diagnostic mandated by Master Plan §12.4.
 */
const MAX_CTFE_CALL_DEPTH: number = 256;

export class MetaVm {
  /** The AST arena (handles assigned monotonically). */
  private readonly arena: ArenaEntry[] = [];
  /**
   * Fallback capability set used only when no defining-package provider is
   * wired or the provider cannot resolve a DefId (all-denied by default).
   * Active capabilities always come from the defining package stack
   * (Phase 9 item 1).
   */
  private readonly fallbackCapabilities: MetaCapabilities;
  /**
   * Stack of active capability sets for nested meta/const evaluation
   * (Phase 9 item 1). Top of stack is the defining package of the currently
   * executing function.
   */
  private readonly capabilityStack: MetaCapabilities[] = [];
  /**
   * Optional provider mapping a DefId to its defining package capabilities.
   */
  private capabilitiesForDefProvider: CapabilitiesForDefProvider | null = null;
  /**
   * Optional SRI gate invoked before executing dependency meta MIR
   * (Phase 9 item 2).
   */
  private sriValidationProvider: SriValidationProvider | null = null;
  /**
   * Optional async reflection provider that demands signature/layout queries
   * through the active query context (Phase 9 items 5–6).
   */
  private reflectTypeInfoProvider: ReflectTypeInfoProvider | null = null;
  /**
   * Optional synchronous TypeHandle → MetaTypeInfo fallback used when no
   * query-context reflection provider is wired (legacy/tests).
   */
  private typeInfoProvider: ((typeNodePayload: unknown) => MetaTypeInfo | null) | null = null;
  /**
   * Optional provider classifying a DefId as `unsafe`, used to enrich
   * the operation-level E0501 diagnostics (§6.4.1: the trap fires at
   * the unverifiable operation; the classifier only annotates whether
   * the enclosing evaluation is an `unsafe fun`).
   */
  private unsafeFunctionProvider: ((defId: DefId) => boolean) | null = null;
  /**
   * Optional synchronous TypeId → TypeRepr resolver used by the MIR `Cast`
   * rvalue evaluator to apply correct integer truncation / sign-extension
   * during CTFE (§12.4) and by the place-projection type walk to fold
   * `Deref` / `Index` / `Downcast` steps (§6.4.1). When null, casts fall
   * back to identity (the typechecker guarantees validity, but truncating
   * casts produce wrong values) and the type walk reports unknown types.
   */
  private typeReprResolver: TypeReprResolver | null = null;
  /**
   * Optional nominal field-type oracle for the place-projection type walk
   * (§6.4.1 — see {@link NominalFieldTypesProvider}). When null, `Field`
   * steps of the walk resolve to unknown types.
   */
  private nominalFieldTypesProvider: NominalFieldTypesProvider | null = null;
  /**
   * Stack of the MIR bodies currently being executed, mirroring
   * {@link evalDefIdStack} frame-for-frame (pushed/popped by
   * {@link execBody}). The place-projection type walk reads the top body's
   * local declarations to recover a place's base static type — the same
   * stack-disciplined execution model the rest of the frame state relies
   * on (§12.4).
   */
  private readonly evalBodyStack: MirBody[] = [];
  /**
   * MIR body of the instruction currently being executed. Place types are
   * read from this body so a nested `const`/`meta` call that has already
   * pushed its own frame cannot retype the caller's places.
   */
  private placeTypeBody: MirBody | null = null;
  /**
   * Optional synchronous enum variant-index resolver (Master Plan §17.24).
   * Used by the MIR `Aggregate` rvalue evaluator to tag enum-variant /
   * Maybe aggregate values with their variant declaration index so that
   * `Discriminant` rvalues fold to the same tag the C codegen reads from
   * the enum's `._tag` field.
   */
  private enumVariantIndexResolver: EnumVariantIndexResolver | null = null;
  /**
   * Variant-tag side table for enum/Maybe aggregate values. The key is the
   * exact MetaValue object handed out by the `Aggregate` rvalue evaluator;
   * MetaValues flow through the interpreter by reference (locals, call
   * arguments, returns, and the const-value cache all share the object),
   * so identity survives every value copy the CTFE performs. Entry
   * presence distinguishes a tagged variant value from an ordinary
   * aggregate (struct / fixed-array) Array, keeping `Discriminant` and
   * `Downcast` unambiguous without shape heuristics.
   */
  private readonly enumVariantTags: WeakMap<object, number> = new WeakMap();
  /**
   * Pointer-provenance side table for the §6.4.1 operation-level E0501
   * sanitizer. `addr(x)` (and the MIR `Borrow` instruction) yield the
   * pointee's own value in the transparent CTFE model; tagging that value
   * object records "this pointer has a known pointee — the value itself",
   * so a subsequent dereference (including through `as ptr T` retyping
   * casts, which are identity at the value level) is VERIFIABLE and stays
   * transparent. Untagged pointer values (null, integer-forged addresses,
   * foreign provenance) have no pointee the interpreter can name — their
   * dereference is the unverifiable operation E0501 traps. Mirrors
   * {@link enumVariantTags}: identity survives every value copy the CTFE
   * performs, and {@link cloneSlotValue} re-registers the tag on clones.
   */
  private readonly knownPointeeTags: WeakMap<object, true> = new WeakMap();
  /**
   * Static layout oracle wired by the orchestrator (Phase 10 CTypeLayout).
   * Used by the `size_of` / `align_of` intrinsic dispatch when the argument
   * is a plain value operand whose MetaValue cannot carry layout info.
   */
  private typeLayoutProvider: TypeLayoutProvider | null = null;
  /** The hygiene context (shared with the {@link QuoteExpander}). */
  public readonly hygiene: HygieneContext;
  /** The step limit (per `--ctfe-step-limit`, default 10,000,000). */
  public readonly stepLimit: number;
  /** The current step counter. */
  private steps: number;
  /**
   * A flag set by {@link tick} every 10,000 steps, indicating the
   * interpreter should yield to the event loop at the next block
   * boundary (§12.4). The flag is set by `tick` and would
   * be checked by an async wrapper; the current sync interpreter
   * relies on the step limit as the primary guard. The field is
   * retained for future async-wrapper integration.
   */
  private yieldRequested: boolean = false;

  /**
   * Whether a yield to the event loop has been requested by the step
   * counter. Exposed for the async evalCall wrapper (§12.4).
   *
   * @returns `true` if 10,000 steps have elapsed since the last yield.
   */
  public get shouldYield(): boolean {
    return this.yieldRequested;
  }

  /**
   * Clear the yield-requested flag (called by the async wrapper after
   * yielding to the event loop).
   */
  public clearYieldRequest(): void {
    this.yieldRequested = false;
  }

  /**
   * Optional provider mapping a function DefId to its defining workspace
   * ModuleId for declaration-site visibility tagging (§12.3.1).
   */
  private moduleIdProvider: ((defId: DefId) => number | null) | null = null;

  /**
   * Pending expansion identity for the next meta `evalCall` (Phase 6).
   * Set by the query orchestrator from the interned `ctfe_eval` key so
   * HygieneIds are deterministic across parallel scheduling.
   */
  private pendingExpansionIdentity: {
    readonly invocationId: string;
    readonly invocationSpan: SourceSpan;
    readonly explicitArgSpanKeys: ReadonlySet<string>;
    readonly explicitArgHandleIds: ReadonlySet<number>;
  } | null = null;

  /**
   * Optional QuoteExpander owner for typed arena construction (Phase 5).
   * Wired by {@link CtfeInterpreter} so AST_ARENA_CONSTRUCT delegates to
   * QuoteExpander with MIR-evaluated operands only.
   */
  private arenaConstructOwner: QuoteExpander | null = null;

  /**
   * Optional async const/static value demander (Phase 6) for
   * const/static dependency propagation.
   *
   * When the MetaVm encounters a `GlobalRef` `Constant` operand referring
   * to a top-level `const` or `static` declaration, it must resolve that
   * reference to the declaration's CTFE-evaluated `MetaValue` so that
   * const/static initializers referencing other consts (e.g.
   * `const T: Usize = S + 2`) compute the correct value instead of
   * `Unit` (which previously produced `{0}` in emitted C).
   *
   * The demander demands `ctfe_eval` for the referenced DefId through
   * the active query context (demand-driven, memoized, cycle-safe).
   */
  private asyncConstValueDemander: ((defId: DefId) => Promise<MetaValue | null>) | null = null;

  /**
   * Per-instance cache of resolved const/static `MetaValue`s keyed by
   * DefId. Populated lazily by {@link preResolveGlobalRefs} before each
   * `execBody` execution and consulted by {@link evalConstant} when a
   * `GlobalRef` constant is evaluated. Const/static values are immutable
   * once computed, so caching across executions is safe.
   */
  private readonly constValueCache: Map<number, MetaValue> = new Map();

  /**
   * Whether `--profile-meta` counters are collected (Phase 10 items 1-2).
   */
  private profileMetaEnabled: boolean = false;

  /**
   * Per-DefId profiling counters when {@link profileMetaEnabled} is set.
   */
  private readonly metaProfile: Map<number, MetaCallProfileEntry> = new Map();

  /**
   * Stack of DefIds currently being evaluated (for step-limit attribution
   * under nested meta/const calls — Phase 10 item 1).
   */
  private readonly evalDefIdStack: DefId[] = [];

  /**
   * The lookup callback for resolving a `DefId` to its `MirFunction`.
   *
   * Per §12.1, this awaits `mir_of` through the
   * active query context — never a private AST→MIR builder.
   */
  private readonly mirProvider: (defId: DefId) => Promise<LookupResult<MirFunction>>;

  /**
   * The lookup callback for determining whether a `DefId` refers to a
   * `meta fun`, a `const fun`, or a plain runtime `fun`.
   *
   * Per §11.8, `meta fun`s may only call `meta fun` or `const fun` targets.
   */
  protected readonly funKindProvider: (defId: DefId) => "meta" | "const" | "runtime" | "extern";

  /** The error accumulator. */
  private readonly errors: MetaVmError[] = [];

  /**
   * Construct a `MetaVm`.
   *
   * @param capabilities - Fallback capabilities when no defining-package
   *   provider is available (should be all-denied except ephemeral CLI
   *   overrides applied at the package layer — Phase 9 items 1 / 3).
   * @param mirProvider - Async callback that resolves a DefId to its
   *   lowered `MirFunction` via `mir_of`, returned as a `LookupResult`
   *   (`NotFound` when no MIR is available).
   * @param funKindProvider - Classifies a function DefId as
   *   `meta`/`const`/`runtime`/`extern`.
   * @param stepLimit - The CTFE step limit (default 10,000,000).
   */
  public constructor(
    capabilities: MetaCapabilities,
    mirProvider: (defId: DefId) => Promise<LookupResult<MirFunction>>,
    funKindProvider: (defId: DefId) => "meta" | "const" | "runtime" | "extern",
    stepLimit: number = 10_000_000,
  ) {
    this.fallbackCapabilities = capabilities;
    this.mirProvider = mirProvider;
    this.funKindProvider = funKindProvider;
    this.stepLimit = stepLimit;
    this.steps = 0;
    this.hygiene = new HygieneContext();
  }

  /**
   * Install the defining-package capability provider (Phase 9 item 1).
   *
   * @param provider - Maps a function DefId to its package capability bits.
   */
  public setCapabilitiesForDefProvider(provider: CapabilitiesForDefProvider | null): void {
    this.capabilitiesForDefProvider = provider;
  }

  /**
   * Install the dependency SRI validation gate (Phase 9 item 2).
   *
   * @param provider - Returns `false` when SRI validation fails (blocks MIR).
   */
  public setSriValidationProvider(provider: SriValidationProvider | null): void {
    this.sriValidationProvider = provider;
  }

  /**
   * Install the async reflection provider that demands signature/layout
   * queries through `QueryContext` (Phase 9 items 5–6).
   *
   * @param provider - Async TypeHandle payload → MetaTypeInfo.
   */
  public setReflectTypeInfoProvider(provider: ReflectTypeInfoProvider | null): void {
    this.reflectTypeInfoProvider = provider;
  }

  /**
   * Install the unsafe-function classifier for the operation-level
   * E0501 diagnostics (§6.4.1).
   *
   * @param provider - Returns `true` when the DefId is an `unsafe fun`.
   */
  public setUnsafeFunctionProvider(provider: ((defId: DefId) => boolean) | null): void {
    this.unsafeFunctionProvider = provider;
  }

  /**
   * Install the nominal field-type oracle for the place-projection type
   * walk (§6.4.1).
   *
   * @param provider - Returns the instantiated member field / variant
   *                   payload `TypeId`s of a nominal type, or failure.
   */
  public setNominalFieldTypesProvider(provider: NominalFieldTypesProvider | null): void {
    this.nominalFieldTypesProvider = provider;
  }

  /**
   * Wire the synchronous TypeId → TypeRepr resolver (§12.4 CTFE Cast).
   *
   * The resolver is used by the MIR `Cast` rvalue evaluator to determine
   * the target type's primitive kind, enabling correct integer truncation
   * and sign-extension during compile-time evaluation, and by the
   * place-projection type walk to fold `Deref` / `Index` / `Downcast`
   * steps (§6.4.1). Without this, casts fall back to identity (the
   * typechecker guarantees validity, but truncating casts like
   * `9999 as U8` would produce 9999 instead of the correct
   * 15 = 9999 & 0xFF).
   *
   * @param resolver - The resolver, or `null` to disable.
   */
  public setTypeReprResolver(resolver: TypeReprResolver | null): void {
    this.typeReprResolver = resolver;
  }

  /**
   * Wire the synchronous enum variant-index resolver (Master Plan §17.24).
   *
   * @param resolver - Maps an enum `DefId` plus variant name to the
   *   variant's declaration-order index, or `null` to disable.
   */
  public setEnumVariantIndexResolver(resolver: EnumVariantIndexResolver | null): void {
    this.enumVariantIndexResolver = resolver;
  }

  /**
   * Wire the static type-layout oracle (Phase 10 `CTypeLayout`) used by
   * the `size_of` / `align_of` intrinsic dispatch when the argument is a
   * plain value operand (Spec §2.1 line 52: `size_of` introspection on
   * values evaluates the value's type). Without this provider, such
   * calls fall back to `0`, disagreeing with the runtime `sizeof` /
   * `_Alignof` codegen and corrupting CTFE-folded call sites.
   *
   * @param provider - Callback folding an argument's base TypeId through
   *                   its projections to a layout record, or `null` when
   *                   the type is not statically resolvable.
   */
  public setTypeLayoutProvider(provider: TypeLayoutProvider | null): void {
    this.typeLayoutProvider = provider;
  }

  /**
   * Wire the async const/static value demander (Phase 6) for
   * const/static dependency propagation.
   *
   * The demander resolves a `GlobalRef` to a top-level const/static DefId
   * by demanding `ctfe_eval` for it through the active query context.
   * This lets const/static initializers that reference other consts
   * (e.g. `const T: Usize = S + 2`) resolve `S` to its actual value.
   *
   * @param demander - Async callback that resolves a const/static DefId
   *                   to its CTFE-evaluated `MetaValue` (or `null` when
   *                   the DefId is not a const/static or evaluation
   *                   fails).
   */
  public setAsyncConstValueDemander(
    demander: ((defId: DefId) => Promise<MetaValue | null>) | null,
  ): void {
    this.asyncConstValueDemander = demander;
  }

  /**
   * Active capability set for the currently executing meta/const function
   * (Phase 9 item 1). Falls back to the constructor fallback set.
   *
   * @returns Capability bits of the defining package on the stack top.
   */
  public activeCapabilities(): MetaCapabilities {
    const top: MetaCapabilities | undefined = this.capabilityStack[this.capabilityStack.length - 1];
    return top ?? this.fallbackCapabilities;
  }

  /**
   * Push defining-package capabilities for a nested evaluation frame.
   *
   * @param caps - Capability set of the function about to execute.
   */
  private pushCapabilities(caps: MetaCapabilities): void {
    this.capabilityStack.push(caps);
  }

  /**
   * Pop the capability frame pushed by {@link pushCapabilities}.
   */
  private popCapabilities(): void {
    if (this.capabilityStack.length > 0) {
      this.capabilityStack.pop();
    }
  }

  /**
   * Resolve capabilities for a DefId via the wired provider.
   *
   * @param defId - Function DefId.
   * @returns Defining-package capabilities, or the denied fallback.
   */
  private resolveCapabilitiesForDef(defId: DefId): MetaCapabilities {
    if (this.capabilitiesForDefProvider !== null) {
      return this.capabilitiesForDefProvider(defId);
    }
    return this.fallbackCapabilities;
  }

  /**
   * Wire the QuoteExpander that owns typed arena construction (Phase 5).
   *
   * @param owner - QuoteExpander instance sharing this VM's arena callbacks.
   */
  public setArenaConstructOwner(owner: QuoteExpander): void {
    this.arenaConstructOwner = owner;
  }

  /**
   * Enable or disable `--profile-meta` counters (Phase 10 items 1-2).
   *
   * @param enabled - True when the CLI flag is set.
   */
  public setProfileMeta(enabled: boolean): void {
    this.profileMetaEnabled = enabled;
  }

  /**
   * Snapshot of profiling counters accumulated during this compilation,
   * sorted deterministically by canonical function identity (DefId ascending)
   * (Phase 10 item 2).
   *
   * @returns Readonly list of per-DefId profile entries (may be empty).
   */
  public getMetaProfileEntries(): readonly MetaCallProfileEntry[] {
    const entries: MetaCallProfileEntry[] = Array.from(this.metaProfile.values());
    entries.sort((a, b) => (a.defId as number) - (b.defId as number));
    return entries;
  }

  /**
   * Format profiling records for human diagnostic output (Phase 10 item 2).
   *
   * @returns Multi-line human-readable profile report (empty when disabled
   *   or no callees were recorded).
   */
  public formatMetaProfileHuman(): string {
    const entries: readonly MetaCallProfileEntry[] = this.getMetaProfileEntries();
    if (entries.length === 0) {
      return "profile-meta: 0 const/meta callee(s)";
    }
    const outLines: string[] = [
      `profile-meta: ${entries.length} const/meta callee(s) (sorted by canonical DefId)`,
    ];
    for (const e of entries) {
      outLines.push(
        `  DefId ${e.defId as number}: calls=${e.callCount} elapsedMs=${e.elapsedMs} steps=${e.steps} stepLimitFailures=${e.stepLimitFailures}`,
      );
    }
    return outLines.join("\n");
  }

  /**
   * Format profiling records as a JSON array for `--format json`
   * (Phase 10 item 2).
   *
   * @returns JSON string of sorted profile entries.
   */
  public formatMetaProfileJson(): string {
    const entries: readonly MetaCallProfileEntry[] = this.getMetaProfileEntries();
    const payload: readonly {
      readonly defId: number;
      readonly callCount: number;
      readonly elapsedMs: number;
      readonly steps: number;
      readonly stepLimitFailures: number;
    }[] = entries.map((e) => ({
      defId: e.defId,
      callCount: e.callCount,
      elapsedMs: e.elapsedMs,
      steps: e.steps,
      stepLimitFailures: e.stepLimitFailures,
    }));
    return JSON.stringify(payload, null, 2);
  }

  /**
   * Clear profiling counters (e.g. between independent CTFE sessions).
   */
  public clearMetaProfile(): void {
    this.metaProfile.clear();
    this.evalDefIdStack.length = 0;
  }

  /**
   * The current step count (for diagnostic reporting).
   */
  public get stepCount(): number {
    return this.steps;
  }

  /**
   * The accumulated errors. Consumers (e.g. `runBuild`) flush these into the
   * `DiagnosticEngine` after the MetaVm returns.
   */
  public get errorsRef(): readonly MetaVmError[] {
    return this.errors;
  }

  /**
   * Install the expansion identity for the next meta `evalCall`
   * (Phase 6 items 1–2). Derived from the interned `ctfe_eval` key.
   *
   * @param invocationId - Deterministic interned key string.
   * @param invocationSpan - Macro call-site span.
   * @param explicitArgSpanKeys - Span fingerprints of explicit arguments.
   * @param explicitArgHandleIds - Arena handles of explicit-argument syntax.
   */
  public setPendingExpansionIdentity(
    invocationId: string,
    invocationSpan: SourceSpan,
    explicitArgSpanKeys: ReadonlySet<string> = new Set(),
    explicitArgHandleIds: ReadonlySet<number> = new Set(),
  ): void {
    this.pendingExpansionIdentity = {
      invocationId,
      invocationSpan,
      explicitArgSpanKeys,
      explicitArgHandleIds,
    };
  }

  /**
   * Clear any pending expansion identity (after the call consumes it).
   */
  public clearPendingExpansionIdentity(): void {
    this.pendingExpansionIdentity = null;
  }

  /**
   * Allocate a fresh AST arena handle and store the payload.
   *
   * @param payload      - The AST node's serialized form.
   * @param hygieneId    - The hygiene id of the synthesizing macro.
   * @param originModule - The origin module of the synthesizing macro.
   * @param provenance   - Optional syntax provenance (Phase 6).
   * @returns The newly-assigned `AstHandleId`.
   */
  public allocAst(
    payload: unknown,
    hygieneId: HygieneId,
    originModule: unknown,
    provenance?: SyntaxProvenance,
  ): AstHandleId {
    const id: AstHandleId = makeAstHandleId(this.arena.length);
    const prov: SyntaxProvenance = provenance ?? makeSynthesizedProvenance(SYNTHETIC_SPAN);
    this.arena.push({ id, payload, hygieneId, originModule, provenance: prov });
    return id;
  }

  /**
   * Dereference an AST handle.
   *
   * @param id - The handle.
   * @returns `LookupResult<ArenaEntry>` — succeeds with the arena entry, or
   *          fails with `NotFound` when the handle is out of range.
   */
  public derefAst(id: AstHandleId): LookupResult<ArenaEntry> {
    if (id < 0 || id >= this.arena.length) {
      return notFound<ArenaEntry>();
    }
    const entry: ArenaEntry | undefined = this.arena[id];
    if (entry === undefined) {
      return notFound<ArenaEntry>();
    }
    return ok<ArenaEntry, NotFound>(entry);
  }

  /**
   * The number of AST nodes currently held in the arena.
   */
  public get arenaSize(): number {
    return this.arena.length;
  }

  /**
   * Emit a MetaVm error.
   *
   * @param code    - The diagnostic code.
   * @param message - The human-readable message.
   * @param defId   - The DefId of the executing meta fun.
   */
  public emitError(code: string, message: string, defId: DefId | null): void {
    this.errors.push({ code, message, defId });
  }

  /**
   * Check the given capability against the **defining package** of the
   * currently executing meta function (Phase 9 items 1 / 4) and emit
   * `E0401` if not granted.
   *
   * @param capability - The capability to check (`readEnv` / `filesystem` /
   *   `network`). Subprocess is always denied (Phase 9 item 4).
   * @param defId      - The DefId of the executing meta fun.
   * @returns `true` if the capability is granted; `false` (with `E0401`
   *          emitted) otherwise.
   */
  public checkCapability(
    capability: "readEnv" | "filesystem" | "network" | "subprocess",
    defId: DefId | null,
  ): boolean {
    if (capability === "subprocess") {
      this.emitError(
        E0401_META_CAPABILITY_VIOLATION,
        `Meta capability violation: "subprocess" is not granted by the package manifest`,
        defId,
      );
      return false;
    }
    const caps: MetaCapabilities = this.activeCapabilities();
    if (caps[capability]) {
      return true;
    }
    this.emitError(
      E0401_META_CAPABILITY_VIOLATION,
      `Meta capability violation: "${capability}" is not granted by the defining package manifest`,
      defId,
    );
    return false;
  }

  /**
   * Trap unauthorized environment access (Phase 9 item 4).
   *
   * @param defId - Executing meta fun DefId.
   * @returns `true` when `readEnv` is granted.
   */
  public allowReadEnv(defId: DefId | null): boolean {
    return this.checkCapability("readEnv", defId);
  }

  /**
   * Trap unauthorized filesystem access (Phase 9 item 4).
   *
   * @param defId - Executing meta fun DefId.
   * @returns `true` when `filesystem` is granted.
   */
  public allowFilesystem(defId: DefId | null): boolean {
    return this.checkCapability("filesystem", defId);
  }

  /**
   * Trap unauthorized network access (Phase 9 item 4).
   *
   * @param defId - Executing meta fun DefId.
   * @returns `true` when `network` is granted.
   */
  public allowNetwork(defId: DefId | null): boolean {
    return this.checkCapability("network", defId);
  }

  /**
   * Trap unauthorized subprocess spawn (Phase 9 item 4). Always fails closed.
   *
   * @param defId - Executing meta fun DefId.
   * @returns Always `false` after emitting E0401.
   */
  public allowSubprocess(defId: DefId | null): boolean {
    return this.checkCapability("subprocess", defId);
  }

  /**
   * Increment the step counter and yield to the event loop if needed.
   *
   * Per §12.4, the interpreter yields every 10,000 steps to prevent locking
   * the single-threaded V8 engine.
   *
   * @returns `true` if execution may continue; `false` if the step limit
   *          has been exceeded (with `E0402` emitted).
   */
  public tick(): boolean {
    this.steps += 1;
    if (this.steps > this.stepLimit) {
      const activeDef: DefId | null =
        this.evalDefIdStack.length > 0
          ? (this.evalDefIdStack[this.evalDefIdStack.length - 1] ?? null)
          : null;
      // Phase 10 item 1: attribute step-limit failures to the active frame.
      if (this.profileMetaEnabled && activeDef !== null) {
        this.recordStepLimitFailure(activeDef);
      }
      this.emitError(
        E0402_CTFE_STEP_LIMIT,
        `CTFE step limit (${this.stepLimit}) exceeded in meta function`,
        activeDef,
      );
      return false;
    }
    // Yield to the event loop every 10,000 steps to prevent
    // V8 starvation (§12.4). The `yieldToEventLoop` method is async; we
    // cannot `await` inside `tick` (which is sync for the interpreter
    // loop's hot path). Instead, we set a flag that the async evalCall
    // wrapper checks between blocks. The actual `await yieldToEventLoop()`
    // happens in {@link execBody}'s block loop.
    // For the sync interpreter loop, the step limit is the primary guard
    // against infinite loops; the yield is a cooperative-scheduling
    // concern handled by the async wrapper when CTFE is invoked from
    // the query engine.
    if (this.steps % 10_000 === 0) {
      this.yieldRequested = true;
    }
    return true;
  }

  /**
   * Yield to the event loop.
   *
   * Per §12.4, the interpreter must `await new Promise(resolve =>
   * setImmediate(resolve))` every 10,000 steps to prevent V8 starvation.
   *
   * @returns A `Promise` that resolves on the next event-loop tick.
   */
  public static async yieldToEventLoop(): Promise<void> {
    await new Promise<void>((resolve: () => void): void => {
      setImmediate(resolve);
    });
  }

  /**
   * Evaluate a `meta fun` or `const fun` by DefId (async entry).
   *
   * Resolves MIR via {@link mirProvider}, enforces meta→const call discipline
   * (§11.8), pushes Phase 6 expansion context (meta) or const depth frame,
   * executes the MIR body, and records optional `--profile-meta` counters.
   *
   * @param defId - Target function DefId.
   * @param args  - Compile-time argument MetaValues.
   * @returns `ok(result)` on success; `err(diagnostics)` otherwise.
   */
  public async evalCall(
    defId: DefId,
    args: readonly MetaValue[],
  ): Promise<Result<MetaValue, readonly MetaVmError[]>> {
    // Phase 9 item 2: no dependency meta MIR executes before SRI validation.
    if (this.sriValidationProvider !== null && !this.sriValidationProvider(defId)) {
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Cannot evaluate DefId ${defId}: dependency SRI validation failed before meta MIR execution`,
        defId,
      );
      return err(this.errors.slice());
    }
    // Phase 9 item 7: E0403 from serialized function-kind metadata (AMU or
    // source) when meta/const would call ordinary runtime or extern.
    const targetKind = this.funKindProvider(defId);
    if (targetKind === "runtime" || targetKind === "extern") {
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Meta function cannot call non-const runtime function (DefId ${defId})`,
        defId,
      );
      return err(this.errors.slice());
    }
    // §6.4.1: unsafe-flagged functions are NOT rejected wholesale here.
    // The Spec's UB-sanitizer traps the individual UNVERIFIABLE unsafe
    // operations as the interpreter executes them; the sole such
    // operation in the value model is the raw-pointer Deref, which the
    // place-projection evaluator classifies (Ptr static type → E0501,
    // Ref/MutBypass → transparent). Unsafe-but-pure const code therefore
    // evaluates to its value.
    const errorCountAtEntry: number = this.errors.length;
    if (this.evalDefIdStack.length >= MAX_CTFE_CALL_DEPTH) {
      this.emitError(
        E0402_CTFE_STEP_LIMIT,
        `CTFE step limit (${this.stepLimit}) exceeded in meta function`,
        defId,
      );
      return err(this.errors.slice());
    }
    // §12.4: each root (non-nested) evaluation starts with a fresh step
    // budget. Without this reset, a single runaway evaluation exhausts
    // the shared counter for the whole compilation session and every
    // subsequent CTFE query fails with E0402 without executing any
    // steps. Nested calls keep charging the shared counter, so the
    // limit still bounds one root evaluation's total work.
    if (this.evalDefIdStack.length === 0) {
      this.steps = 0;
    }
    if (!this.tick()) {
      return err(this.errors.slice());
    }
    // Phase 9 item 1: active capabilities = defining package of this callee.
    const definingCaps: MetaCapabilities = this.resolveCapabilitiesForDef(defId);
    this.pushCapabilities(definingCaps);
    const mirResult: LookupResult<MirFunction> = await Promise.resolve(this.mirProvider(defId));
    if (!mirResult.ok) {
      this.popCapabilities();
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Cannot evaluate ${this.describeDef(defId)}: no MIR available`,
        defId,
      );
      return err(this.errors.slice());
    }
    const mir: MirFunction = mirResult.value;
    if (mir.body === null) {
      this.popCapabilities();
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Cannot evaluate ${this.describeDef(defId)}: MIR body is null (extern or abstract)`,
        defId,
      );
      return err(this.errors.slice());
    }

    let pushedExpansion = false;
    if (targetKind === "meta") {
      const pending = this.pendingExpansionIdentity;
      this.pendingExpansionIdentity = null;
      const originModuleId: number | null =
        this.moduleIdProvider !== null ? this.moduleIdProvider(defId) : null;
      const invocationId: string =
        pending?.invocationId ?? `meta:${String(defId)}:depth${this.hygiene.currentDepth()}`;
      const invocationSpan: SourceSpan = pending?.invocationSpan ?? SYNTHETIC_SPAN;
      const explicitSpans: ReadonlySet<string> = pending?.explicitArgSpanKeys ?? new Set<string>();
      const explicitHandles: ReadonlySet<number> =
        pending?.explicitArgHandleIds ?? new Set<number>();
      // Mark argument AST handles as explicit-argument provenance (Phase 6 item 6).
      this.tagExplicitArgumentArgs(args, invocationId);
      const origin: OriginModuleId = originModuleId === null ? null : makeModuleId(originModuleId);
      const ctx: ExpansionContext = this.hygiene.pushExpansion(
        invocationId,
        origin,
        invocationSpan,
        explicitSpans,
        explicitHandles,
      );
      pushedExpansion = true;
      if (this.hygiene.isDepthExceeded()) {
        this.emitError(
          E0405_MACRO_RECURSION_LIMIT,
          `Infinite recursion in macro AST synthesis (depth > 100)`,
          defId,
        );
        this.hygiene.popExpansion();
        this.popCapabilities();
        return err(this.errors.slice());
      }
      if (this.arenaConstructOwner !== null) {
        this.arenaConstructOwner.setExpansionContext(ctx);
      }
    }

    // Phase 10 item 1: nested source and AMU-loaded frames share this stack
    // so step-limit failures attribute to the active callee identity.
    this.evalDefIdStack.push(defId);
    // §12.2.3: const-evaluation bodies occupy the same hygiene stack as
    // macro expansion so recursive const items hit the maximum nesting
    // depth and are diagnosed with E0405. Meta evaluations receive their
    // frame from pushExpansion instead.
    const constFramePushed: boolean = targetKind !== "meta";
    if (constFramePushed) {
      this.hygiene.pushFrame();
      if (this.hygiene.isDepthExceeded()) {
        this.hygiene.popFrame();
        this.emitError(
          E0405_MACRO_RECURSION_LIMIT,
          `const recursion exceeds the maximum nesting depth (100)`,
          defId,
        );
        return err(this.errors.slice());
      }
    }
    const profileStartMs: number = this.profileMetaEnabled ? Date.now() : 0;
    const profileStartSteps: number = this.profileMetaEnabled ? this.steps : 0;
    try {
      const result: MetaValue = await this.execBody(mir.body, args, defId);
      if (this.errors.length > errorCountAtEntry) {
        return err(this.errors.slice());
      }
      // Phase 9 item 8: E0502 at the CTFE→runtime value boundary for every
      // successful meta/const return that would leak CTFE heap state.
      if (metaValueLeaksCtfePointer(result)) {
        this.emitError(
          E0502_CONST_VALUE_LEAKS_CTFE_PTR,
          "const value cannot contain runtime pointer to CTFE allocation",
          defId,
        );
        return err(this.errors.slice());
      }
      return ok(result);
    } catch (e: unknown) {
      const msg: string = e instanceof Error ? e.message : String(e);
      this.emitError(E0505_CTFE_EVALUATOR_FAULT, `MetaVm execution threw: ${msg}`, defId);
      return err(this.errors.slice());
    } finally {
      this.evalDefIdStack.pop();
      if (constFramePushed) {
        this.hygiene.popFrame();
      }
      if (this.profileMetaEnabled) {
        this.recordMetaProfile(defId, Date.now() - profileStartMs, this.steps - profileStartSteps);
      }
      if (pushedExpansion) {
        this.hygiene.popExpansion();
        // Nested meta calls (e.g. `println` → `print`) must restore the
        // outer expansion tags so subsequent quote construction in the
        // parent still stamps free names with the defining module origin
        // (Phase 6 item 4 / item 8). Clearing unconditionally dropped
        // origin on the outer frame and left residual `stdout` paths
        // unresolvable at expansion sites that only imported the meta fun.
        if (this.arenaConstructOwner !== null) {
          const parentCtx: LookupResult<ExpansionContext> = this.hygiene.currentExpansion();
          if (parentCtx.ok) {
            this.arenaConstructOwner.setExpansionContext(parentCtx.value);
          } else {
            this.arenaConstructOwner.clearExpansionTags();
          }
        }
      }
      this.popCapabilities();
    }
  }

  /**
   * Accumulate `--profile-meta` counters for one completed call
   * (Phase 10 item 1: exact measured call count, elapsed time, steps).
   *
   * @param defId     - Callee DefId (canonical function identity).
   * @param elapsedMs - Wall-clock milliseconds for this invocation.
   * @param steps     - MIR steps charged during this invocation.
   */
  private recordMetaProfile(defId: DefId, elapsedMs: number, steps: number): void {
    const key: number = defId;
    const existing: MetaCallProfileEntry | undefined = this.metaProfile.get(key);
    if (existing === undefined) {
      this.metaProfile.set(key, {
        defId,
        callCount: 1,
        elapsedMs,
        steps,
        stepLimitFailures: 0,
      });
      return;
    }
    existing.callCount += 1;
    existing.elapsedMs += elapsedMs;
    existing.steps += steps;
  }

  /**
   * Record a CTFE step-limit failure against a canonical function identity
   * (Phase 10 item 1).
   *
   * @param defId - Active callee DefId when the limit was exceeded.
   */
  private recordStepLimitFailure(defId: DefId): void {
    const key: number = defId;
    const existing: MetaCallProfileEntry | undefined = this.metaProfile.get(key);
    if (existing === undefined) {
      this.metaProfile.set(key, {
        defId,
        callCount: 0,
        elapsedMs: 0,
        steps: 0,
        stepLimitFailures: 1,
      });
      return;
    }
    existing.stepLimitFailures += 1;
  }

  /**
   * Tag call-argument MetaValues as explicit-argument provenance
   * (Phase 6 item 6).
   *
   * @param args         - Call arguments.
   * @param invocationId - Receiving invocation identity.
   */
  private tagExplicitArgumentArgs(args: readonly MetaValue[], invocationId: string): void {
    for (const a of args) {
      this.tagExplicitArgumentValue(a, invocationId);
    }
  }

  /**
   * Recursively tag handle/list MetaValues as explicit arguments.
   *
   * @param v            - MetaValue.
   * @param invocationId - Receiving invocation identity.
   */
  private tagExplicitArgumentValue(v: MetaValue, invocationId: string): void {
    if (
      v.kind === "DeclHandle" ||
      v.kind === "ExprHandle" ||
      v.kind === "TypeHandle" ||
      v.kind === "PatHandle"
    ) {
      const entry: LookupResult<ArenaEntry> = this.derefAst(v.id);
      if (!entry.ok) {
        return;
      }
      // Mutate provenance in place on the arena entry record.
      const mutable = entry.value as {
        provenance?: SyntaxProvenance;
      };
      mutable.provenance = makeExplicitArgumentProvenance(
        invocationId,
        entry.value.provenance?.sourceSpan ?? SYNTHETIC_SPAN,
      );
      return;
    }
    if (v.kind === "AstList" || v.kind === "Array") {
      for (const item of v.items) {
        this.tagExplicitArgumentValue(item, invocationId);
      }
    }
  }

  /**
   * Execute a `MirBody` with the given arguments.
   *
   * This is the inner bytecode interpreter loop. It walks the control-flow
   * blocks starting at block `0`, executing each instruction in order until
   * a terminator (`Return`, `Suspend`, or a `Branch`/`Goto` cycle that
   * exits the function) is reached.
   *
   * Per §12.4, every 10,000 steps the loop awaits {@link yieldToEventLoop}
   * so heavy CTFE cannot starve the Node.js event loop.
   *
   * @param body - The MIR body to execute.
   * @param args - The argument values (one per parameter local).
   * @param defId - The DefId of the executing function (for diagnostics).
   * @returns The returned `MetaValue`.
   */
  protected async execBody(
    body: MirBody,
    args: readonly MetaValue[],
    defId: DefId,
  ): Promise<MetaValue> {
    // §6.4.1: register the executing body so the place-projection type
    // walk can recover a place's base static type from its local
    // declaration (the Deref sanitizer needs the place's TYPE — Ref vs
    // Ptr — not the value's shape). Mirrors the evalDefIdStack frame
    // discipline: nested calls strictly nest via await, so push/pop here
    // keeps the top entry equal to the currently executing frame's body.
    this.evalBodyStack.push(body);
    try {
      return await this.execBodyFrameWork(body, args, defId);
    } finally {
      this.evalBodyStack.pop();
    }
  }

  /**
   * Execute one MIR body frame (the {@link execBody} worker, running with
   * the body already registered on {@link evalBodyStack}).
   *
   * @param body  - The MIR body to execute.
   * @param args  - The argument values (locals `1..argCount`).
   * @param defId - The DefId of the executing function.
   * @returns The frame's return value.
   */
  private async execBodyFrameWork(
    body: MirBody,
    args: readonly MetaValue[],
    defId: DefId,
  ): Promise<MetaValue> {
    // The locals array: locals[0] is the return slot, locals[1..argCount]
    // are the parameters, remaining locals are uninitialized temporaries.
    const locals: MetaValue[] = new Array<MetaValue>(body.locals.length);
    locals[0] = metaUnit();
    for (let i: number = 0; i < args.length && i < body.argCount; i++) {
      const paramIdx: number = i + 1;
      if (paramIdx < locals.length) {
        // §12.4 slot ownership: the caller's argument wrapper (a caller
        // local, a const-cache entry, or a query-memoized CTFE result) is
        // aliased by reference elsewhere — binding it raw into this frame
        // would let in-place primitive mutation below corrupt it. Bind an
        // exclusive copy so the callee's slots are unshared.
        locals[paramIdx] = this.cloneSlotValue(args[i] ?? metaUnit());
      }
    }
    for (let i: number = body.argCount + 1; i < body.locals.length; i++) {
      locals[i] = metaUnit();
    }
    // Pre-resolve all GlobalRef constants in this body to their
    // const/static MetaValues before synchronous execution begins
    //. This lets const/static initializers
    // that reference other consts (e.g. `const T = S + 2`) resolve `S`
    // to its actual value instead of Unit. The resolution is async
    // because it demands `ctfe_eval` through the query context; the
    // interpreter's hot loop stays synchronous and consults the cache.
    await this.preResolveGlobalRefs(body);
    let currentBlock: BlockId = makeBlockId(0);
    while (true) {
      const block: BasicBlock | undefined = body.blocks[currentBlock];
      if (block === undefined) {
        this.emitError(
          E0505_CTFE_EVALUATOR_FAULT,
          `MetaVm jumped to invalid block ${currentBlock}`,
          defId,
        );
        return metaUnit();
      }
      let nextBlock: BlockId | null = null;
      let returnValue: MetaValue | null = null;
      for (const instr of block.instructions) {
        // Master Plan §12.1: the step counter is an instruction counter.
        // Tick per executed instruction so a straight-line block of N
        // instructions charges N steps and `--ctfe-step-limit` bounds
        // actual evaluator work.
        if (!this.tick()) {
          return metaUnit();
        }
        // §12.4: cooperative yield every 10k steps (flag set by tick()).
        if (this.shouldYield) {
          await MetaVm.yieldToEventLoop();
          this.clearYieldRequest();
        }
        const outcome: InstrOutcome = await this.execInstr(instr, locals, defId, body);
        if (outcome.kind === "jump") {
          nextBlock = outcome.target;
          break;
        }
        if (outcome.kind === "return") {
          returnValue = outcome.value;
          break;
        }
        if (outcome.kind === "error") {
          return metaUnit();
        }
      }
      if (returnValue !== null) {
        return returnValue;
      }
      if (nextBlock !== null) {
        currentBlock = nextBlock;
        continue;
      }
      // No terminator executed; this is a malformed body. Emit an error.
      this.emitError(
        E0505_CTFE_EVALUATOR_FAULT,
        `MetaVm reached end of block ${currentBlock} without a terminator`,
        defId,
      );
      return metaUnit();
    }
  }

  /**
   * Execute a single MIR instruction.
   *
   * @param instr  - The instruction.
   * @param locals - The locals array (mutated in place).
   * @param defId  - The DefId of the executing function.
   * @param body   - The enclosing MIR body (provides local declarations
   *                 so static argument types can be recovered for type-
   *                 level intrinsic dispatch such as `size_of`).
   * @returns The outcome: jump, return, or continue.
   */
  private async execInstr(
    instr: MirInstr,
    locals: MetaValue[],
    defId: DefId,
    body: MirBody,
  ): Promise<InstrOutcome> {
    const prevBody: MirBody | null = this.placeTypeBody;
    this.placeTypeBody = body;
    try {
      return await this.execInstrTagged(instr, locals, defId, body);
    } finally {
      this.placeTypeBody = prevBody;
    }
  }

  /**
   * Execute one instruction with {@link placeTypeBody} already set.
   *
   * @param instr  - The instruction.
   * @param locals - The locals array (mutated in place).
   * @param defId  - The DefId of the executing function.
   * @param body   - The enclosing MIR body.
   * @returns The outcome: jump, return, or continue.
   */
  private async execInstrTagged(
    instr: MirInstr,
    locals: MetaValue[],
    defId: DefId,
    body: MirBody,
  ): Promise<InstrOutcome> {
    if (instr.kind === "Call") {
      const argValues: MetaValue[] = instr.args.map((op: Operand): MetaValue =>
        this.evalOperand(op, locals),
      );
      // Recover each argument's static type information from the enclosing
      // body's local declarations so type-level intrinsics (`size_of(v)`,
      // `align_of(v)`) can evaluate the operand's TYPE, which value-level
      // MetaValues cannot express.
      const argTypeInfos: readonly CtfeArgTypeInfo[] = instr.args.map(
        (op: Operand): CtfeArgTypeInfo => this.argTypeInfoOf(op, body),
      );
      const fnDefId: LookupResult<DefId> = this.extractDefIdFromOperand(instr.func);
      if (!fnDefId.ok) {
        this.emitError(
          E0505_CTFE_EVALUATOR_FAULT,
          `MetaVm Call: cannot extract DefId from operand`,
          defId,
        );
        return { kind: "error" };
      }
      const errorsBeforeCall: number = this.errors.length;
      const result: MetaValue = await this.nestedEvalCall(
        fnDefId.value,
        argValues,
        defId,
        argTypeInfos,
      );
      if (this.errors.length > errorsBeforeCall) {
        return { kind: "error" };
      }
      this.storePlace(instr.dest, result, locals);
      return { kind: "jump", target: instr.next };
    }
    return this.execInstrNonCall(instr, locals, defId);
  }

  /**
   * Non-`Call` MIR instruction execution.
   *
   * @param instr  - The instruction (must not be `Call`).
   * @param locals - The locals array (mutated in place).
   * @param defId  - The DefId of the executing function.
   * @returns The outcome: jump, return, or continue.
   */
  private execInstrNonCall(instr: MirInstr, locals: MetaValue[], defId: DefId): InstrOutcome {
    switch (instr.kind) {
      case "Assign":
        this.execAssign(instr.place, instr.rvalue, locals, defId);
        return { kind: "continue" };
      case "Borrow":
        // §6.4.1: a Borrow's result has a known pointee (the borrowed
        // place's value — the transparent model), so a dereference of it
        // is a verifiable operation. Evaluate, tag the provenance, store.
        {
          const borrowed: MetaValue = this.evalPlace(instr.place, locals);
          this.storePlace(instr.dest, this.tagKnownPointee(borrowed), locals);
        }
        return { kind: "continue" };
      case "Move":
      case "Copy":
        this.copyPlace(instr.dest, instr.src, locals);
        return { kind: "continue" };
      case "Drop":
        return { kind: "continue" };
      case "Call":
        this.emitError(
          E0505_CTFE_EVALUATOR_FAULT,
          `MetaVm Call must be handled by async Call dispatch`,
          defId,
        );
        return { kind: "error" };
      case "Goto":
        return { kind: "jump", target: instr.target };
      case "Branch": {
        const cond: MetaValue = this.evalOperand(instr.cond, locals);
        if (cond.kind === "Bool") {
          return { kind: "jump", target: cond.b ? instr.then : instr.else };
        }
        return { kind: "jump", target: this.isTruthy(cond) ? instr.then : instr.else };
      }
      case "Return":
        return { kind: "return", value: this.evalOperand(instr.value, locals) };
      case "Suspend":
        return { kind: "continue" };
      default: {
        const _exhaustive: never = instr;
        void _exhaustive;
        return { kind: "continue" };
      }
    }
  }

  // The outcome of executing a single MIR instruction is represented
  // by an `InstrOutcome` value (declared at module scope below).

  /**
   * Execute an `Assign` instruction: compute the rvalue and store into the
   * place.
   *
   * @param dest    - The destination place.
   * @param rvalue  - The right-hand-side value.
   * @param locals  - The locals array.
   * @param callerDefId - The DefId of the executing function.
   */
  private execAssign(dest: Place, rvalue: Rvalue, locals: MetaValue[], callerDefId: DefId): void {
    const value: MetaValue = this.evalRvalue(rvalue, locals, callerDefId);
    this.storePlace(dest, value, locals);
  }

  /**
   * Resolve the variant tag an `Aggregate` rvalue must carry.
   *
   * A `Maybe` aggregate (`Maybe.none` / `Maybe.some(v)`, Spec §6.5) is
   * tagged by its field count: `none` constructs zero fields and is
   * variant 0, `some` constructs the payload and is variant 1 — the same
   * indices the pattern-match lowering compares against. A user-enum
   * variant aggregate carries an `EnumVariant` self-type whose variant
   * name resolves to its declaration-order index through the wired
   * resolver — the same index the C codegen stores in the enum's `._tag`
   * field (Master Plan §17.24). Every other aggregate (structs,
   * fixed-array zero-init placeholders) is not a variant value and stays
   * untagged.
   *
   * @param ty    - The `Aggregate` rvalue's self `TypeId`.
   * @param items - The already-evaluated field values.
   * @returns `ok(index)` for variant aggregates; `err(NotFound)` when the
   *          type is not a variant aggregate or cannot be resolved.
   */
  private enumAggregateVariantTag(ty: TypeId, items: readonly MetaValue[]): LookupResult<number> {
    if (this.typeReprResolver === null) {
      return notFound<number>();
    }
    const repr: TypeRepr | null = this.typeReprResolver(ty);
    if (repr === null) {
      return notFound<number>();
    }
    if (repr.kind === "Maybe") {
      return ok<number, NotFound>(items.length === 0 ? 0 : 1);
    }
    if (repr.kind === "EnumVariant") {
      if (this.enumVariantIndexResolver === null) {
        return notFound<number>();
      }
      const idx: number | null = this.enumVariantIndexResolver(repr.enumDefId, repr.variantName);
      if (idx === null) {
        return notFound<number>();
      }
      return ok<number, NotFound>(idx);
    }
    return notFound<number>();
  }

  /**
   * Evaluate an `Rvalue` to a `MetaValue`.
   *
   * @param rvalue - The rvalue.
   * @param locals - The locals array.
   * @param defId  - The DefId of the executing function.
   * @returns The resulting `MetaValue`.
   */
  private evalRvalue(rvalue: Rvalue, locals: MetaValue[], callerDefId: DefId): MetaValue {
    switch (rvalue.kind) {
      case "Use":
        return this.evalOperand(rvalue.operand, locals);
      case "BinOp":
        return this.evalBinOp(rvalue.op, rvalue.lhs, rvalue.rhs, locals, rvalue.type);
      case "UnaryOp":
        return this.evalUnaryOp(rvalue.op, rvalue.operand, locals, rvalue.type);
      case "Cast":
        return this.evalCast(rvalue.operand, rvalue.type, locals);
      case "Ref":
      case "Ptr":
        // References and pointers are first-class MetaValues in the CTFE
        // arena; we treat them as the underlying value. The Leak Boundary
        // (§6.4.1) check at function return catches pointer leaks.
        return this.evalPlace(rvalue.place, locals);
      case "Len": {
        const v: MetaValue = this.evalOperand(rvalue.operand, locals);
        if (v.kind === "Array" || v.kind === "AstList") {
          return metaInt(BigInt(v.items.length));
        }
        if (v.kind === "Text") {
          return metaInt(utf8TextByteLength(v.s));
        }
        if (v.kind === "Bytes") {
          return metaInt(BigInt(v.data.length));
        }
        // Only aggregate views (arrays / lists), Text, and Bytes have a
        // defined length. Any other kind reaching here is an internal
        // lowering bug or an operand the typechecker should have rejected,
        // so diagnose instead of folding a plausible-looking 0 (Spec
        // §6.4.1: the CTFE fails closed rather than approving a wrong
        // constant).
        this.emitError(
          E0504_CTFE_INVALID_CONSTANT_OPERATION,
          `CTFE: len() is not defined for operand kind "${v.kind}"`,
          callerDefId,
        );
        return metaInt(0n);
      }
      case "Discriminant": {
        const v: MetaValue = this.evalOperand(rvalue.operand, locals);
        // A direct Int operand is already a tag (the typecheck-narrowing
        // lowering feeds tag locals straight through).
        if (v.kind === "Int") {
          return v;
        }
        // Enum/Maybe aggregates carry their variant index in the tag side
        // table (Master Plan §17.24) — the same index the C codegen reads
        // from the enum's `._tag` field, so a folded match dispatches to
        // the same arm the runtime would take.
        if (v.kind === "Array") {
          const tag: number | undefined = this.enumVariantTags.get(v);
          if (tag !== undefined) {
            return metaInt(BigInt(tag));
          }
        }
        // Any other operand kind is not a materializable enum value:
        // diagnose instead of silently folding tag 0, which would steer
        // the enclosing match to its first arm with a wrong constant
        // (Spec §6.4.1 fail-closed CTFE).
        this.emitError(
          E0504_CTFE_INVALID_CONSTANT_OPERATION,
          `CTFE: discriminant is not defined for operand kind "${v.kind}"`,
          callerDefId,
        );
        return metaInt(0n);
      }
      case "Aggregate": {
        // Construct an Array from the field operands. For struct/enum
        // aggregates, the items are the field values in declaration order.
        // §12.4 slot ownership: field operands may be references to other
        // slots (e.g. `Point { x: p, y: q }`); the fresh aggregate must own
        // its items or any subsequent in-place mutation of the source slot
        // would corrupt the constructed value.
        const items: MetaValue[] = rvalue.fields.map((op: Operand): MetaValue =>
          this.cloneSlotValue(this.evalOperand(op, locals)),
        );
        // Enum-variant / Maybe aggregates are tagged with their variant
        // index (Master Plan §17.24) so `Discriminant` and `Downcast` fold
        // to the same tag/payload the C memory model stores. The tag rides
        // on the side table keyed by value identity; the value shape stays
        // the plain field Array so every existing projection (including
        // in-place item mutation) keeps its semantics.
        const tag: LookupResult<number> = this.enumAggregateVariantTag(rvalue.ty, items);
        const value: MetaValue = { kind: "Array", items };
        if (tag.ok) {
          this.enumVariantTags.set(value, tag.value);
        }
        return value;
      }
      case "Repeat": {
        const elem: MetaValue = this.evalOperand(rvalue.operand, locals);
        // Reject repeat counts the CTFE arena cannot materialize before
        // the uninterruptible fill allocation (see MAX_CTFE_REPEAT_COUNT).
        if (rvalue.count < 0n || rvalue.count > MAX_CTFE_REPEAT_COUNT) {
          this.emitError(
            E0504_CTFE_INVALID_CONSTANT_OPERATION,
            `CTFE: repeat count out of range (${rvalue.count})`,
            null,
          );
          return { kind: "Array", items: [] };
        }
        // §12.4 slot ownership: `[expr; N]` copies the element value N
        // times — binding the same wrapper into every slot would make one
        // in-place update (or nested aggregate mutation) visible through
        // all N positions.
        const items: MetaValue[] = new Array<MetaValue>(Number(rvalue.count));
        for (let i: number = 0; i < items.length; i++) {
          items[i] = this.cloneSlotValue(elem);
        }
        return { kind: "Array", items };
      }
      case "Null":
        return metaUnit();
      default: {
        const _exhaustive: never = rvalue;
        void _exhaustive;
        void callerDefId;
        return metaUnit();
      }
    }
  }

  /**
   * Evaluate a `BinaryOp` over two operands.
   *
   * @param op     - The binary operator.
   * @param lhsOp  - The left operand.
   * @param rhsOp  - The right operand.
   * @param locals - The locals array.
   * @param resultTypeId - The interned result type of the `BinOp` rvalue
   *                       (MIR stamps the operator's result type on every
   *                       `BinOp`); used to width-check shifts.
   * @returns The resulting `MetaValue`.
   */
  private evalBinOp(
    op: BinaryOp,
    lhsOp: Operand,
    rhsOp: Operand,
    locals: MetaValue[],
    resultTypeId: TypeId,
  ): MetaValue {
    const lhs: MetaValue = this.evalOperand(lhsOp, locals);
    const rhs: MetaValue = this.evalOperand(rhsOp, locals);
    if (lhs.kind === "Int" && rhs.kind === "Int") {
      return this.evalIntBinOp(op, lhs.n, rhs.n, resultTypeId);
    }
    if (lhs.kind === "Float" && rhs.kind === "Float") {
      return this.evalFloatBinOp(op, lhs.value, rhs.value, resultTypeId);
    }
    if (lhs.kind === "Bool" && rhs.kind === "Bool") {
      return this.evalBoolBinOp(op, lhs.b, rhs.b);
    }
    if (lhs.kind === "Text" && rhs.kind === "Text") {
      return this.evalTextBinOp(op, lhs.s, rhs.s);
    }
    // Every operator surface is defined per primitive-kind pair above.
    // Any other kind pair (mismatched kinds, aggregates, handles) must
    // have been rejected by the typechecker (core.ops conformances define
    // exactly which primitive pairs each operator accepts), so reaching
    // here means an internal lowering bug. Diagnose instead of folding a
    // plausible-looking constant (Spec §6.4.1 fail-closed CTFE); the
    // values returned after the diagnostic are inert placeholders — the
    // recorded error fails the enclosing constant evaluation.
    this.emitError(
      E0504_CTFE_INVALID_CONSTANT_OPERATION,
      `CTFE: operator ${op} is not defined for operand kinds "${lhs.kind}" and "${rhs.kind}"`,
      null,
    );
    if (op === "Eq") {
      return metaBool(false);
    }
    if (op === "Ne") {
      return metaBool(true);
    }
    if (op === "Lt" || op === "Le" || op === "Gt" || op === "Ge") {
      return metaBool(false);
    }
    return metaUnit();
  }

  /**
   * Evaluate a `BinaryOp` over two IEEE 754 operands.
   *
   * The host `number` arithmetic is exact IEEE 754 double arithmetic,
   * matching C `double` operators. When the result type is F32, every
   * arithmetic result is rounded to single precision with
   * `Math.fround` — for `+`/`-`/`*`/`/` the wider-format computation
   * followed by one rounding to the narrower format is provably
   * identical to direct narrow-format computation (the double format
   * has more than `2p+2` significand bits for `p = 24`), so this
   * reproduces C `float` semantics exactly. Comparisons follow IEEE 754
   * (`NaN === NaN` is false, matching Spec §7.7).
   *
   * Float division by zero produces the IEEE result (±inf/NaN) — the
   * emitted C uses the plain `/` operator for floats, so the CTFE
   * mirrors that instead of the integer div-by-zero trap.
   *
   * @param op  - The binary operator.
   * @param lhs - The left operand value.
   * @param rhs - The right operand value.
   * @param resultTypeId - The interned result type of the `BinOp`
   *                       rvalue, used to round F32 results.
   * @returns The resulting `MetaValue`.
   */
  private evalFloatBinOp(op: BinaryOp, lhs: number, rhs: number, resultTypeId: TypeId): MetaValue {
    const isF32: boolean = this.floatTypeIdIsF32(resultTypeId);
    const round: (x: number) => number = isF32 ? Math.fround : (x: number): number => x;
    switch (op) {
      case "Add":
        return metaFloat(round(lhs + rhs));
      case "Sub":
        return metaFloat(round(lhs - rhs));
      case "Mul":
        return metaFloat(round(lhs * rhs));
      case "Div":
        return metaFloat(round(lhs / rhs));
      case "Eq":
        return metaBool(lhs === rhs);
      case "Ne":
        return metaBool(lhs !== rhs);
      case "Lt":
        return metaBool(lhs < rhs);
      case "Le":
        return metaBool(lhs <= rhs);
      case "Gt":
        return metaBool(lhs > rhs);
      case "Ge":
        return metaBool(lhs >= rhs);
      case "Rem":
      case "BitAnd":
      case "BitOr":
      case "BitXor":
      case "Shl":
      case "Shr":
      case "AddChecked":
      case "SubChecked":
      case "MulChecked":
      case "WrapAdd":
      case "WrapSub":
      case "WrapMul":
      case "And":
      case "Or":
        // Remainder, shift, bitwise, and checked-integer operators are
        // integer-only operators: the core operator surface defines
        // them for integer primitives only, and the typechecker rejects
        // them on floating operands (Spec §7.7). Reaching here means an
        // unvalidated body; fail closed with a diagnostic.
        this.emitError(
          E0504_CTFE_INVALID_CONSTANT_OPERATION,
          `CTFE: operator not defined for floating-point operands`,
          null,
        );
        return metaUnit();
      default: {
        const _exhaustive: never = op;
        void _exhaustive;
        this.emitError(
          E0504_CTFE_INVALID_CONSTANT_OPERATION,
          `CTFE: operator not defined for floating-point operands`,
          null,
        );
        return metaUnit();
      }
    }
  }

  /**
   * Evaluate a `BinaryOp` over two bigint operands (with overflow checking
   * on the `*Checked` variants).
   *
   * @param op  - The binary operator.
   * @param lhs - The left operand.
   * @param rhs - The right operand.
   * @param resultTypeId - The interned result type of the `BinOp` rvalue,
   *                       used to width-check shifts against their operand
   *                       width (Master Plan §17.11 runtime parity).
   * @returns The resulting `MetaValue`.
   */
  private evalIntBinOp(op: BinaryOp, lhs: bigint, rhs: bigint, resultTypeId: TypeId): MetaValue {
    switch (op) {
      case "Add":
      case "AddChecked":
      case "Sub":
      case "SubChecked":
      case "Mul":
      case "MulChecked": {
        // Spec §7.7: default `+`/`-`/`*` trap on overflow at runtime
        // (Master Plan §17.11 checked helpers panic via
        // `__builtin_*_overflow`), and any compile-time constant
        // arithmetic causing an overflow is a strict compiler error.
        // The CTFE therefore rejects each overflowing operation *as it
        // happens* — not merely a final out-of-range result — so a
        // constant can never fold through an intermediate overflow the
        // runtime would have panicked on. The `*Checked` MIR spellings
        // lower to the same trapping helpers.
        const isAddOp: boolean = op === "Add" || op === "AddChecked";
        const isSubOp: boolean = op === "Sub" || op === "SubChecked";
        const raw: bigint = isAddOp ? lhs + rhs : isSubOp ? lhs - rhs : lhs * rhs;
        const opSymbol: string = isAddOp ? "+" : isSubOp ? "-" : "*";
        const rangeRes: LookupResult<IntRange> = this.intOperandRange(resultTypeId);
        if (rangeRes.ok && (raw < rangeRes.value.min || raw > rangeRes.value.max)) {
          this.emitError(
            E0503_CTFE_ARITHMETIC_TRAP,
            `CTFE: integer overflow in '${opSymbol}': ${lhs} ${opSymbol} ${rhs} = ${raw} does not fit ` +
              `${rangeRes.value.prim} range [${rangeRes.value.min}, ${rangeRes.value.max}]`,
            null,
          );
          return metaInt(0n);
        }
        return metaInt(raw);
      }
      case "Div": {
        if (rhs === 0n) {
          this.emitError(E0503_CTFE_ARITHMETIC_TRAP, `CTFE: integer division by zero`, null);
          return metaInt(0n);
        }
        // Signed `MIN / -1` overflows the result type (the quotient does
        // not fit); in C it is undefined behavior and faults the hardware
        // divide instruction. The runtime div helpers trap that shape as
        // a defined "Integer overflow" panic, so the CTFE rejects it too
        // (Spec §7.7 overflow-trap parity).
        const divRangeRes: LookupResult<IntRange> = this.intOperandRange(resultTypeId);
        if (
          divRangeRes.ok &&
          divRangeRes.value.min < 0n &&
          lhs === divRangeRes.value.min &&
          rhs === -1n
        ) {
          this.emitError(
            E0503_CTFE_ARITHMETIC_TRAP,
            `CTFE: integer overflow in '/': ${lhs} / ${rhs} does not fit ` +
              `${divRangeRes.value.prim} range ` +
              `[${divRangeRes.value.min}, ${divRangeRes.value.max}]`,
            null,
          );
          return metaInt(0n);
        }
        return metaInt(lhs / rhs);
      }
      case "Rem": {
        if (rhs === 0n) {
          this.emitError(E0503_CTFE_ARITHMETIC_TRAP, `CTFE: integer remainder by zero`, null);
          return metaInt(0n);
        }
        // Signed `MIN % -1` traps at runtime exactly like `MIN / -1`:
        // the hardware remainder is computed by the same divide
        // instruction, whose quotient overflows. The runtime rem helpers
        // turn that fault into the defined "Integer overflow" panic, so
        // the CTFE must reject the shape as well (even though the
        // mathematical remainder 0 would fit) to preserve parity.
        const remRangeRes: LookupResult<IntRange> = this.intOperandRange(resultTypeId);
        if (
          remRangeRes.ok &&
          remRangeRes.value.min < 0n &&
          lhs === remRangeRes.value.min &&
          rhs === -1n
        ) {
          this.emitError(
            E0503_CTFE_ARITHMETIC_TRAP,
            `CTFE: integer overflow in '%': ${lhs} % ${rhs} traps at runtime ` +
              `(quotient overflow of ${remRangeRes.value.prim})`,
            null,
          );
          return metaInt(0n);
        }
        return metaInt(lhs % rhs);
      }
      case "WrapAdd":
      case "WrapSub":
      case "WrapMul": {
        // Spec §7.7: the wrapping operators `+%`/`-%`/`*%` are the only
        // forms allowed to overflow. The runtime wrapping helpers (Master
        // Plan §17.11) compute the two's-complement result of the operand
        // width; the CTFE mirrors that exactly by reducing the unbounded
        // bigint result into the result type's representable range.
        const raw: bigint = op === "WrapAdd" ? lhs + rhs : op === "WrapSub" ? lhs - rhs : lhs * rhs;
        const rangeRes: LookupResult<IntRange> = this.intOperandRange(resultTypeId);
        if (rangeRes.ok) {
          return metaInt(MetaVm.wrapIntoRange(raw, rangeRes.value));
        }
        // Unbounded meta-level integers carry no concrete width, so the
        // unbounded result is the only representable value.
        return metaInt(raw);
      }
      case "BitAnd":
        return metaInt(lhs & rhs);
      case "BitOr":
        return metaInt(lhs | rhs);
      case "BitXor":
        return metaInt(lhs ^ rhs);
      case "Shl":
      case "Shr": {
        // Runtime shift helpers trap for `shift < 0 || shift >=
        // bit_width` on every concrete integer width (Master Plan
        // §17.11). The CTFE must reject the same shapes so a folded
        // constant never diverges from the trapped runtime behavior.
        // An in-range left shift can still overflow the result type;
        // the runtime helpers wrap such results through the unsigned C
        // type, and the wrap below mirrors that bit-for-bit.
        const widthRes: LookupResult<number> = this.intOperandBitWidth(resultTypeId);
        if (widthRes.ok && (rhs < 0n || rhs >= BigInt(widthRes.value))) {
          this.emitError(
            E0503_CTFE_ARITHMETIC_TRAP,
            `CTFE: shift amount out of range (${rhs} not in [0, ${widthRes.value}))`,
            null,
          );
          return metaInt(0n);
        }
        // Unbounded meta-level integers carry no concrete width; the
        // allocation cap below is then the only guard against a
        // single shift materializing an unbounded BigInt.
        if (rhs < 0n || rhs > MAX_CTFE_SHIFT_AMOUNT) {
          this.emitError(
            E0503_CTFE_ARITHMETIC_TRAP,
            `CTFE: shift amount out of range (${rhs})`,
            null,
          );
          return metaInt(0n);
        }
        const shifted: bigint = op === "Shl" ? lhs << rhs : lhs >> rhs;
        const shiftRangeRes: LookupResult<IntRange> = this.intOperandRange(resultTypeId);
        if (shiftRangeRes.ok) {
          return metaInt(MetaVm.wrapIntoRange(shifted, shiftRangeRes.value));
        }
        return metaInt(shifted);
      }
      case "Eq":
        return metaBool(lhs === rhs);
      case "Ne":
        return metaBool(lhs !== rhs);
      case "Lt":
        return metaBool(lhs < rhs);
      case "Le":
        return metaBool(lhs <= rhs);
      case "Gt":
        return metaBool(lhs > rhs);
      case "Ge":
        return metaBool(lhs >= rhs);
      case "And":
        return metaBool(lhs !== 0n && rhs !== 0n);
      case "Or":
        return metaBool(lhs !== 0n || rhs !== 0n);
      default: {
        const _exhaustive: never = op;
        void _exhaustive;
        return metaUnit();
      }
    }
  }

  /**
   * Evaluate a `BinaryOp` over two boolean operands.
   *
   * @param op  - The binary operator.
   * @param lhs - The left operand.
   * @param rhs - The right operand.
   * @returns The resulting `MetaValue`.
   */
  private evalBoolBinOp(op: BinaryOp, lhs: boolean, rhs: boolean): MetaValue {
    switch (op) {
      case "Eq":
        return metaBool(lhs === rhs);
      case "Ne":
        return metaBool(lhs !== rhs);
      case "And":
        return metaBool(lhs && rhs);
      case "Or":
        return metaBool(lhs || rhs);
      case "BitAnd":
        return metaBool(lhs && rhs);
      case "BitOr":
        return metaBool(lhs || rhs);
      case "BitXor":
        return metaBool(lhs !== rhs);
      case "Add":
      case "Sub":
      case "Mul":
      case "Div":
      case "Rem":
      case "AddChecked":
      case "SubChecked":
      case "MulChecked":
      case "WrapAdd":
      case "WrapSub":
      case "WrapMul":
      case "Shl":
      case "Shr":
      case "Lt":
      case "Le":
      case "Gt":
      case "Ge":
        // Arithmetic / shift / ordering operators are not defined for
        // booleans. Return false to indicate the result is not truthy.
        return metaBool(false);
      default: {
        const _exhaustive: never = op;
        void _exhaustive;
        return metaBool(false);
      }
    }
  }

  /**
   * Evaluate a `BinaryOp` over two string operands.
   *
   * Text is a UTF-8 byte view (a fat pointer holding a start address and
   * a byte length), so ordering compares the UTF-8 byte sequences (the
   * runtime's byte-wise `memcmp`) and equality compares content. Both
   * are computed through {@link compareTextUtf8Bytes}-grade byte
   * semantics rather than the host string's UTF-16 code-unit ordering.
   *
   * @param op  - The binary operator.
   * @param lhs - The left operand.
   * @param rhs - The right operand.
   * @returns The resulting `MetaValue`.
   */
  private evalTextBinOp(op: BinaryOp, lhs: string, rhs: string): MetaValue {
    switch (op) {
      case "Add":
        // String concatenation. UTF-8 encodes code points independently,
        // so the encoding of a concatenation is the concatenation of the
        // encodings and the host string concat is byte-exact.
        return metaText(lhs + rhs);
      case "Eq":
        // Host string equality compares UTF-16 code units; both UTF-16
        // and UTF-8 are injective encodings of the same content, so the
        // result matches byte equality exactly.
        return metaBool(lhs === rhs);
      case "Ne":
        return metaBool(lhs !== rhs);
      case "Lt":
        return metaBool(compareTextUtf8Bytes(lhs, rhs) < 0);
      case "Le":
        return metaBool(compareTextUtf8Bytes(lhs, rhs) <= 0);
      case "Gt":
        return metaBool(compareTextUtf8Bytes(lhs, rhs) > 0);
      case "Ge":
        return metaBool(compareTextUtf8Bytes(lhs, rhs) >= 0);
      case "Sub":
      case "Mul":
      case "Div":
      case "Rem":
      case "AddChecked":
      case "SubChecked":
      case "MulChecked":
      case "WrapAdd":
      case "WrapSub":
      case "WrapMul":
      case "BitAnd":
      case "BitOr":
      case "BitXor":
      case "Shl":
      case "Shr":
      case "And":
      case "Or":
        // Arithmetic / bitwise / logical operators are not defined for
        // strings. Return false to indicate the result is not truthy.
        return metaBool(false);
      default: {
        const _exhaustive: never = op;
        void _exhaustive;
        return metaBool(false);
      }
    }
  }

  /**
   * Evaluate a `UnaryOp`.
   *
   * @param op           - The unary operator.
   * @param operand      - The operand.
   * @param locals       - The locals array.
   * @param resultTypeId - The interned result type of the `UnaryOp`
   *                       rvalue, used to range-check integer `Neg`
   *                       against the destination width (Master Plan
   *                       §17.11 runtime parity).
   * @returns The resulting `MetaValue`.
   */
  private evalUnaryOp(
    op: UnaryOp,
    operand: Operand,
    locals: MetaValue[],
    resultTypeId: TypeId,
  ): MetaValue {
    const v: MetaValue = this.evalOperand(operand, locals);
    if (v.kind === "Int") {
      switch (op) {
        case "Neg": {
          // Spec §7.7: negating the most-negative value of a signed type
          // (or any non-zero unsigned value) overflows the result type.
          // The runtime lowers `Neg` through the same checked-subtract
          // helper as binary `-` (Master Plan §17.11), which panics
          // "Integer overflow"; a compile-time constant arithmetic
          // overflow is a strict compiler error, so the CTFE rejects the
          // out-of-range result exactly like the overflowing binary
          // operations in `evalIntBinOp`.
          const raw: bigint = -v.n;
          const rangeRes: LookupResult<IntRange> = this.intOperandRange(resultTypeId);
          if (rangeRes.ok && (raw < rangeRes.value.min || raw > rangeRes.value.max)) {
            this.emitError(
              E0503_CTFE_ARITHMETIC_TRAP,
              `CTFE: integer overflow in '-': 0 - ${v.n} = ${raw} does not fit ` +
                `${rangeRes.value.prim} range [${rangeRes.value.min}, ${rangeRes.value.max}]`,
              null,
            );
            return metaInt(0n);
          }
          return metaInt(raw);
        }
        case "Not":
          return metaBool(v.n === 0n);
        case "BitNot":
          return metaInt(~v.n);
        default: {
          const _exhaustive: never = op;
          void _exhaustive;
          return metaUnit();
        }
      }
    }
    if (v.kind === "Bool") {
      switch (op) {
        case "Not":
          return metaBool(!v.b);
        case "Neg":
        case "BitNot":
          // Negation and bitwise-not are not defined for booleans.
          return metaUnit();
        default: {
          const _exhaustive: never = op;
          void _exhaustive;
          return metaUnit();
        }
      }
    }
    if (v.kind === "Float") {
      switch (op) {
        case "Neg":
          // IEEE 754 negation is an exact sign flip (it cannot change a
          // value's precision), so no width re-rounding is needed:
          // -fround(x) === fround(-x).
          return metaFloat(-v.value);
        case "Not":
        case "BitNot":
          // Logical and bitwise negation are integer/boolean operators.
          return metaUnit();
        default: {
          const _exhaustive: never = op;
          void _exhaustive;
          return metaUnit();
        }
      }
    }
    return metaUnit();
  }

  /**
   * Bit-width lookup for each integer primitive type (§4.1).
   *
   * Returns `null` for non-integer primitives (Bool, Char, F16, F32, F64)
   * and for types that are not `Primitive`.
   */
  private static readonly PRIM_BITS: ReadonlyMap<PrimitiveType, number> = new Map([
    ["I8", 8],
    ["I16", 16],
    ["I32", 32],
    ["I64", 64],
    ["I128", 128],
    ["U8", 8],
    ["U16", 16],
    ["U32", 32],
    ["U64", 64],
    ["U128", 128],
    ["Isize", 64],
    ["Usize", 64],
  ]);

  /**
   * Whether a primitive type is unsigned (U8..U128, Bool, Char).
   *
   * Bool and Char are treated as unsigned for truncation purposes (Bool
   * is 1-bit; Char is the 32-bit unsigned `aster_Char_t` code-point
   * storage, so both are non-negative in Aster).
   */
  private static isUnsignedPrim(prim: PrimitiveType): boolean {
    return (
      prim === "U8" ||
      prim === "U16" ||
      prim === "U32" ||
      prim === "U64" ||
      prim === "U128" ||
      prim === "Usize" ||
      prim === "Bool" ||
      prim === "Char"
    );
  }

  /**
   * Reduce an unbounded integer into a type's representable range with
   * two's-complement wraparound semantics.
   *
   * This is the exact arithmetic the runtime wrapping helpers (Master
   * Plan §17.11) implement via the unsigned C type:
   * `(${cType})((${unsignedCType})a OP (${unsignedCType})b)` keeps the
   * low `bit_width` bits and reinterprets them in the type's range. The
   * reduction `(value - min) mod (max - min + 1) + min` produces the
   * same bit pattern for every input, so a folded wrapping constant is
   * bit-for-bit identical to the runtime computation.
   *
   * @param value - The unbounded integer to reduce.
   * @param range - The destination type's representable range.
   * @returns The wrapped value inside `[range.min, range.max]`.
   */
  private static wrapIntoRange(value: bigint, range: IntRange): bigint {
    const size: bigint = range.max - range.min + 1n;
    const offset: bigint = value - range.min;
    const reduced: bigint = ((offset % size) + size) % size;
    return reduced + range.min;
  }

  /**
   * The bit width of a width-tracked primitive integer type.
   *
   * Used by the shift evaluation to enforce the runtime's shift-range
   * trap (Master Plan §17.11: `shift < 0 || shift >= bit_width` panics)
   * against the `BinOp` rvalue's own result type. `Isize`/`Usize` are
   * width-tracked at 64 bits, matching {@link MetaVm.PRIM_BITS}. Types
   * without a concrete width — unbounded meta-level integers, or the
   * `Error` poison type — yield `notFound`, in which case the shift
   * guard falls back to the allocation cap only.
   *
   * @param typeId - The interned type to measure.
   * @returns `ok` with the bit width, or `notFound` when the type is
   *          not a width-tracked primitive integer.
   */
  private intOperandBitWidth(typeId: TypeId): LookupResult<number> {
    if (this.typeReprResolver === null) {
      return notFound<number>();
    }
    const repr: TypeRepr | null = this.typeReprResolver(typeId);
    if (repr === null || repr.kind !== "Primitive") {
      return notFound<number>();
    }
    const bits: number | undefined = MetaVm.PRIM_BITS.get(repr.prim);
    if (bits === undefined) {
      return notFound<number>();
    }
    return ok<number, NotFound>(bits);
  }

  /**
   * Inclusive representable-value range of the `BinOp` result type.
   *
   * Used by the integer arithmetic evaluation to (a) reject overflowing
   * default `+`/`-`/`*`/`/` operations as strict compile-time errors
   * (Spec §7.7) and (b) reduce `+%`/`-%`/`*%` results two's-complement
   * style into the range, matching the runtime's checked and wrapping
   * helpers (Master Plan §17.11). Types without a concrete width —
   * unbounded meta-level integers, or the `Error` poison type — yield
   * `notFound`, in which case the arithmetic falls back to unbounded
   * bigint semantics.
   *
   * @param typeId - The interned type to measure.
   * @returns `ok` with the value range, or `notFound` when the type is
   *          not a width-tracked primitive integer.
   */
  private intOperandRange(typeId: TypeId): LookupResult<IntRange> {
    if (this.typeReprResolver === null) {
      return notFound<IntRange>();
    }
    const repr: TypeRepr | null = this.typeReprResolver(typeId);
    if (repr === null || repr.kind !== "Primitive") {
      return notFound<IntRange>();
    }
    const bits: number | undefined = MetaVm.PRIM_BITS.get(repr.prim);
    if (bits === undefined) {
      return notFound<IntRange>();
    }
    const width: bigint = BigInt(bits);
    if (MetaVm.isUnsignedPrim(repr.prim)) {
      return ok<IntRange, NotFound>({
        min: 0n,
        max: (1n << width) - 1n,
        prim: repr.prim,
      });
    }
    return ok<IntRange, NotFound>({
      min: -(1n << (width - 1n)),
      max: (1n << (width - 1n)) - 1n,
      prim: repr.prim,
    });
  }

  /**
   * Evaluate a MIR `Cast` rvalue (§12.4 CTFE, §7.7 `as` cast).
   *
   * The cast applies the target type's semantics to the evaluated operand:
   *
   *  - **Integer → Integer**: truncates to the target bit width via bitmask,
   *    then sign-extends if the target is signed and the sign bit is set.
   *    E.g. `9999 as U8` → `15` (9999 & 0xFF); `-1 as U8` → `255`.
   *  - **Integer → Bool**: returns `true` iff the integer is non-zero.
   *  - **Bool → Integer**: returns `0` or `1`.
   *  - **Integer → Float**: converts via `Number()` (may lose precision for
   *    large i128/u128; acceptable for CTFE where float consts are rare).
   *  - **Float → Integer**: truncates toward zero via `Math.trunc`.
   *  - **Integer/Bool → Char**: reduces the source mod 2³² (the exact
   *    `uint32_t` conversion the codegen emits for `as Char`), then
   *    validates the Unicode scalar-value invariant: surrogates
   *    (U+D800..U+DFFF) and code points above U+10FFFF are rejected
   *    with a diagnostic instead of folding a Char no Char value may
   *    hold (Spec §6.4.1 UB-sanitizer; the lexer applies the same
   *    invariant to Char literals per §8.5).
   *  - **Non-numeric casts** (struct → interface, enum → enum, etc.):
   *    return the operand unchanged (the typechecker guarantees the cast
   *    is valid; CTFE treats them as identity at the value level).
   *
   * When no {@link TypeReprResolver} is wired, the cast falls back to
   * identity (the typechecker guarantees validity, but truncating casts
   * produce incorrect values — this is the pre-fix behavior, retained as
   * a fallback for unit tests that bypass the full compiler pipeline).
   *
   * @param operand - The source operand.
   * @param type    - The target {@link TypeId}.
   * @param locals  - The locals array.
   * @returns The casted `MetaValue`.
   */
  private evalCast(operand: Operand, type: TypeId, locals: MetaValue[]): MetaValue {
    const v: MetaValue = this.evalOperand(operand, locals);
    // Without a TypeRepr resolver, we cannot determine the target type's
    // primitive kind. Fall back to identity (the typechecker guarantees
    // the cast is valid; only truncating casts produce wrong values).
    if (this.typeReprResolver === null) {
      return v;
    }
    const targetRepr: TypeRepr | null = this.typeReprResolver(type);
    if (targetRepr === null || targetRepr.kind !== "Primitive") {
      // Non-primitive targets (struct, enum, interface, etc.) are
      // identity casts at the CTFE value level.
      return v;
    }
    const prim: PrimitiveType = targetRepr.prim;
    const bits: number | undefined = MetaVm.PRIM_BITS.get(prim);
    // Bool target: non-zero → true, zero → false.
    if (prim === "Bool") {
      if (v.kind === "Int") {
        return metaBool(v.n !== 0n);
      }
      if (v.kind === "Bool") {
        return v;
      }
      if (v.kind === "Float") {
        // C `(bool)d` is `d != 0`; IEEE NaN compares unequal to zero, so
        // a NaN float casts to true — the host `!==` mirrors that.
        return metaBool(v.value !== 0);
      }
      return metaBool(false);
    }
    // Integer target: truncate/widen the source integer.
    if (bits !== undefined && v.kind === "Int") {
      const mask: bigint = (1n << BigInt(bits)) - 1n;
      const truncated: bigint = v.n & mask;
      if (MetaVm.isUnsignedPrim(prim)) {
        return metaInt(truncated);
      }
      // Signed: sign-extend if the sign bit is set.
      const signBit: bigint = 1n << BigInt(bits - 1);
      if (truncated & signBit) {
        const extended: bigint = truncated - (1n << BigInt(bits));
        return metaInt(extended);
      }
      return metaInt(truncated);
    }
    // Bool → Integer: 0 or 1.
    if (bits !== undefined && v.kind === "Bool") {
      return metaInt(v.b ? 1n : 0n);
    }
    // Char target: the codegen emits a plain C conversion to the
    // `uint32_t` code-point storage (`(aster_Char_t)(expr)`), so the
    // folded value must first be reduced mod 2^32 exactly as C does
    // (bigint `&` on a negative source yields the same low-32-bit
    // pattern as the two's-complement C conversion). The converted
    // value is then validated against Char's Unicode scalar-value
    // invariant: a Char is a single Unicode code point, so surrogate
    // halves (U+D800..U+DFFF) and values above U+10FFFF are not values
    // a Char may hold. The lexer already rejects non-scalar escapes in
    // Char literals (Spec §8.5), and per the CTFE UB-sanitizer rule
    // (Spec §6.4.1) a constant cast that would produce such an invalid
    // Char traps here instead of folding a value the type cannot hold.
    // Runtime `as Char` casts keep the defined plain-C conversion; the
    // invariant gate is compile-time-only, so a folded result (always
    // scalar-valid) and the runtime conversion can never diverge.
    if (prim === "Char" && v.kind === "Int") {
      const charStorageMask: bigint = 0xffffffffn;
      const codePoint: bigint = v.n & charStorageMask;
      if (codePoint > 0x10ffffn || (codePoint >= 0xd800n && codePoint <= 0xdfffn)) {
        this.emitError(
          E0504_CTFE_INVALID_CONSTANT_OPERATION,
          `CTFE: cast of ${v.n} to Char yields U+${codePoint.toString(16).toUpperCase()}, ` +
            "which is not a Unicode scalar value (surrogates U+D800..U+DFFF and values above U+10FFFF are not valid Char code points)",
          null,
        );
        return metaInt(0n);
      }
      return metaInt(codePoint);
    }
    // Bool → Char: C converts a `_Bool` operand to exactly 0 or 1.
    if (prim === "Char" && v.kind === "Bool") {
      return metaInt(v.b ? 1n : 0n);
    }
    // Integer target from a float source: C truncates toward zero, but
    // the plain C cast the runtime emits has undefined behavior for
    // non-finite or out-of-range values. Per the CTFE UB-sanitizer rule
    // (Spec §6.4.1) the evaluation traps with a diagnostic instead of
    // folding a value the runtime would not define.
    if (bits !== undefined && v.kind === "Float") {
      const src: number = v.value;
      if (!Number.isFinite(src)) {
        this.emitError(
          E0504_CTFE_INVALID_CONSTANT_OPERATION,
          `CTFE: float-to-integer cast of ${src} to ${prim} is not finite and would be undefined at runtime`,
          null,
        );
        return metaInt(0n);
      }
      const truncated: bigint = BigInt(Math.trunc(src));
      const rangeRes: LookupResult<IntRange> = this.intOperandRange(type);
      if (rangeRes.ok && (truncated < rangeRes.value.min || truncated > rangeRes.value.max)) {
        this.emitError(
          E0504_CTFE_INVALID_CONSTANT_OPERATION,
          `CTFE: float-to-integer cast of ${src} to ${prim} is out of range ` +
            `[${rangeRes.value.min}, ${rangeRes.value.max}] and would be undefined at runtime`,
          null,
        );
        return metaInt(0n);
      }
      return metaInt(truncated);
    }
    // Float target: convert from integer or float source. C float casts
    // round to nearest, which is exactly what `Number(bigint)` does for
    // int→double and `Math.fround` for anything→float.
    if (prim === "F32" || prim === "F64") {
      if (v.kind === "Int") {
        return metaFloat(prim === "F32" ? Math.fround(Number(v.n)) : Number(v.n));
      }
      if (v.kind === "Float") {
        return metaFloat(prim === "F32" ? Math.fround(v.value) : v.value);
      }
      if (v.kind === "Bool") {
        return metaFloat(v.b ? 1 : 0);
      }
    }
    // Default: identity (typechecker guarantees validity).
    return v;
  }

  /**
   * The width-corrected IEEE 754 value of a MIR float constant.
   *
   * The lexer stores float literals as host doubles; an F32 constant
   * must be rounded to single precision so the folded value matches the
   * C `float` the runtime computes with. F64 constants pass through
   * unchanged (host doubles are IEEE 754 doubles).
   *
   * @param constant - The MIR `Float` constant.
   * @returns The constant's value in its declared width.
   */
  private floatValueOfConstant(constant: Extract<Constant, { kind: "Float" }>): number {
    if (this.floatTypeIdIsF32(constant.type)) {
      return Math.fround(constant.value);
    }
    return constant.value;
  }

  /**
   * Whether an interned type resolves to the F32 primitive.
   *
   * Defaults to `false` (F64 semantics) when the type resolver is
   * unavailable or the type is not a primitive, matching the language's
   * rule that unconstrained float literals default to F64.
   *
   * @param typeId - The interned type.
   * @returns `true` when the type is the F32 primitive.
   */
  private floatTypeIdIsF32(typeId: TypeId): boolean {
    if (this.typeReprResolver === null) {
      return false;
    }
    const repr: TypeRepr | null = this.typeReprResolver(typeId);
    return repr !== null && repr.kind === "Primitive" && repr.prim === "F32";
  }

  /**
   * Evaluate an `Operand` (Use or Const) to a `MetaValue`.
   *
   * @param operand - The operand.
   * @param locals  - The locals array.
   * @returns The resulting `MetaValue`.
   */
  private evalOperand(operand: Operand, locals: MetaValue[]): MetaValue {
    if (operand.kind === "Const") {
      return this.evalConstant(operand.value);
    }
    return this.evalPlace(operand.place, locals);
  }

  /**
   * Pre-resolve all `GlobalRef` constants in a MIR body to their
   * const/static `MetaValue`s before synchronous execution begins.
   *
   * Per the demand-driven architecture (Master Plan §12.1 / §12.4), a
   * const/static initializer that references another const/static
   * (e.g. `const T: Usize = S + 2`) must demand `ctfe_eval` for the
   * referenced DefId so the reference resolves to the actual value
   * rather than `Unit`. Because `evalOperand`/`evalConstant` are
   * synchronous (they run inside the interpreter's hot loop), the
   * resolution must happen before the loop starts. Each resolved value
   * is cached in {@link constValueCache} so subsequent reads during
   * execution are free.
   *
   * @param body - The MIR body about to be executed.
   */
  private async preResolveGlobalRefs(body: MirBody): Promise<void> {
    if (this.asyncConstValueDemander === null) {
      return;
    }
    const defIds: Set<number> = this.collectGlobalRefDefIds(body);
    for (const rawId of defIds) {
      if (this.constValueCache.has(rawId)) {
        continue;
      }
      const defId: DefId = rawId as DefId;
      const value: MetaValue | null = await this.asyncConstValueDemander(defId);
      if (value !== null) {
        this.constValueCache.set(rawId, value);
      }
    }
  }

  /**
   * Collect every `DefId` referenced by a `GlobalRef` `Constant` operand
   * anywhere in a MIR body's instructions.
   *
   * Scans all instructions in all blocks and recursively visits every
   * `Operand` carried by rvalues, branch conditions, call args, return
   * values, and projection index offsets.
   *
   * @param body - The MIR body to scan.
   * @returns A set of raw DefId numbers.
   */
  private collectGlobalRefDefIds(body: MirBody): Set<number> {
    const result: Set<number> = new Set<number>();
    for (const block of body.blocks) {
      for (const instr of block.instructions) {
        this.collectGlobalRefsFromInstr(instr, result);
      }
    }
    return result;
  }

  /**
   * Collect `GlobalRef` DefIds from a single instruction's operands.
   *
   * @param instr - The instruction.
   * @param acc   - The accumulator set.
   */
  private collectGlobalRefsFromInstr(instr: MirInstr, acc: Set<number>): void {
    switch (instr.kind) {
      case "Assign":
        this.collectGlobalRefsFromRvalue(instr.rvalue, acc);
        break;
      case "Call":
        this.collectGlobalRefsFromOperand(instr.func, acc);
        for (const arg of instr.args) {
          this.collectGlobalRefsFromOperand(arg, acc);
        }
        break;
      case "Branch":
        this.collectGlobalRefsFromOperand(instr.cond, acc);
        break;
      case "Return":
        this.collectGlobalRefsFromOperand(instr.value, acc);
        break;
      case "Borrow":
        this.collectGlobalRefsFromPlace(instr.place, acc);
        break;
      case "Move":
      case "Copy":
        this.collectGlobalRefsFromPlace(instr.src, acc);
        break;
      case "Drop":
        this.collectGlobalRefsFromPlace(instr.place, acc);
        break;
      case "Goto":
      case "Suspend":
        break;
      default: {
        const _exhaustive: never = instr;
        void _exhaustive;
      }
    }
  }

  /**
   * Collect `GlobalRef` DefIds from an rvalue's operands.
   *
   * @param rv  - The rvalue.
   * @param acc - The accumulator set.
   */
  private collectGlobalRefsFromRvalue(rv: Rvalue, acc: Set<number>): void {
    switch (rv.kind) {
      case "Use":
        this.collectGlobalRefsFromOperand(rv.operand, acc);
        break;
      case "BinOp":
        this.collectGlobalRefsFromOperand(rv.lhs, acc);
        this.collectGlobalRefsFromOperand(rv.rhs, acc);
        break;
      case "UnaryOp":
        this.collectGlobalRefsFromOperand(rv.operand, acc);
        break;
      case "Cast":
        this.collectGlobalRefsFromOperand(rv.operand, acc);
        break;
      case "Ref":
      case "Ptr":
        this.collectGlobalRefsFromPlace(rv.place, acc);
        break;
      case "Len":
      case "Discriminant":
        this.collectGlobalRefsFromOperand(rv.operand, acc);
        break;
      case "Aggregate":
        for (const f of rv.fields) {
          this.collectGlobalRefsFromOperand(f, acc);
        }
        break;
      case "Repeat":
        this.collectGlobalRefsFromOperand(rv.operand, acc);
        break;
      case "Null":
        break;
      default: {
        const _exhaustive: never = rv;
        void _exhaustive;
      }
    }
  }

  /**
   * Collect a `GlobalRef` DefId from an operand, if it is a `Const`
   * operand carrying a `GlobalRef` constant.
   *
   * @param op  - The operand.
   * @param acc - The accumulator set.
   */
  private collectGlobalRefsFromOperand(op: Operand, acc: Set<number>): void {
    if (op.kind === "Const" && op.value.kind === "GlobalRef") {
      acc.add(op.value.defId);
    }
  }

  /**
   * Collect `GlobalRef` DefIds from a place's projection index/subslice
   * offset operands.
   *
   * @param p   - The place.
   * @param acc - The accumulator set.
   */
  private collectGlobalRefsFromPlace(p: Place, acc: Set<number>): void {
    for (const proj of p.projections) {
      if (proj.kind === "Index") {
        this.collectGlobalRefsFromOperand(proj.offset, acc);
      } else if (proj.kind === "Subslice") {
        this.collectGlobalRefsFromOperand(proj.from, acc);
        this.collectGlobalRefsFromOperand(proj.to, acc);
      }
    }
  }

  /**
   * Evaluate a `Constant` to a `MetaValue`.
   *
   * @param constant - The constant.
   * @returns The resulting `MetaValue`.
   */
  private evalConstant(constant: Constant): MetaValue {
    switch (constant.kind) {
      case "Int":
        return metaInt(constant.value);
      case "Float":
        // The constant carries its interned type, so an F32 literal is
        // rounded to single precision here: the folded value must match
        // the C `float` the runtime computes with, not the host double
        // the lexer parsed.
        return metaFloat(this.floatValueOfConstant(constant));
      case "Bool":
        return metaBool(constant.value);
      case "Char":
        return metaInt(BigInt(constant.value));
      case "Null":
        return metaUnit();
      case "Str":
        return metaText(constant.value);
      case "Bytes":
        return { kind: "Bytes", data: constant.value };
      case "GlobalRef": {
        // A GlobalRef references a top-level const/static by DefId.
        // The pre-resolution pass (execBody → preResolveGlobalRefs)
        // demands ctfe_eval for each referenced const/static and caches
        // the resulting MetaValue before synchronous execution begins.
        // This lets const/static initializers that reference other
        // consts (e.g. `const T = S + 2`) resolve `S` to its actual
        // value instead of Unit (which previously produced `{0}` in
        // emitted C.
        const cached: MetaValue | undefined = this.constValueCache.get(constant.defId);
        if (cached !== undefined) {
          return cached;
        }
        // Spec §11.5 (type-as-value): a GlobalRef whose DefId denotes a
        // nominal TYPE synthesizes a TypeHandle arena value — this is
        // how a `type T` meta-call argument (`select_type_by_size(
        // CompactStruct)`) carries the type's identity into the callee
        // frame. Without this, the argument evaluates to `Unit` and
        // every layout query inside the callee (`size_of(T)`) can only
        // produce 0.
        if (this.typeEntryNameProvider !== null) {
          const typeName: string | null = this.typeEntryNameProvider(constant.defId);
          if (typeName !== null) {
            const typeNode = {
              kind: "Path" as const,
              path: {
                segments: [{ name: typeName, generics: [], span: SYNTHETIC_SPAN }],
                span: SYNTHETIC_SPAN,
              },
              span: SYNTHETIC_SPAN,
            };
            const handle: AstHandleId = this.allocAst(typeNode, UNTAGGED_HYGIENE_ID, null);
            return { kind: "TypeHandle", id: handle };
          }
        }
        return metaUnit();
      }
      default: {
        const _exhaustive: never = constant;
        void _exhaustive;
        return metaUnit();
      }
    }
  }

  /**
   * Evaluate a `Place` (local + projections) to a `MetaValue`.
   *
   * @param place  - The place.
   * @param locals - The locals array.
   * @returns The resulting `MetaValue`.
   */
  private evalPlace(place: Place, locals: MetaValue[]): MetaValue {
    const localIdx: number = place.local;
    if (localIdx < 0 || localIdx >= locals.length) {
      return metaUnit();
    }
    let v: MetaValue = locals[localIdx] ?? metaUnit();
    // §6.4.1: fold the place's STATIC type alongside its projection chain
    // so the Deref projection can classify the operation (Ref = transparent
    // vs Ptr = unverifiable). Starts from the base local's declared type;
    // an unresolvable step makes the rest of the chain unknown.
    let staticType: LookupResult<TypeId> = this.baseLocalStaticType(localIdx);
    for (const proj of place.projections) {
      v = this.applyProjection(v, proj, locals, staticType.ok ? staticType.value : null);
      staticType = this.foldStaticType(staticType, proj);
    }
    return v;
  }

  /**
   * The declared static type of a frame local.
   *
   * Reads {@link placeTypeBody} when an instruction is executing, and
   * otherwise the {@link evalBodyStack} top. Nested const/meta evaluation
   * pushes its own body before the caller's place walk has finished;
   * typing the caller's place from that inner body drops the static type
   * and turns a legal reference dereference into E0501.
   *
   * @param localIdx - The local's index.
   * @returns The local's declared `TypeId`, or failure when the body or
   *          declaration is unavailable.
   */
  private baseLocalStaticType(localIdx: number): LookupResult<TypeId> {
    const body: MirBody | undefined =
      this.placeTypeBody ?? this.evalBodyStack[this.evalBodyStack.length - 1];
    if (body === undefined) {
      return notFound<TypeId>();
    }
    const decl: LocalDecl | undefined = body.locals[localIdx];
    if (decl === undefined) {
      return notFound<TypeId>();
    }
    return ok<TypeId, NotFound>(decl.type);
  }

  /**
   * Fold one projection step of the place-projection static type walk.
   *
   * Mirrors the CfgBuilder's own place typing (`projectOneType` /
   * `inferExprType` Deref): `Deref` peels Ref / Ptr / MutBypass to their
   * inner, `Index` steps into Span / Array element types, `Downcast`
   * yields the enum variant's payload type (single value or tuple),
   * `Field` resolves through the nominal field-type oracle (structs,
   * unions, enums) or structurally (tuples, records). An unknown input
   * type, or a step the walk cannot resolve, keeps the rest of the
   * chain unknown (failure) — the Deref decision then falls back to the
   * fail-closed scalar rule.
   *
   * @param current - The static type before the projection (failure =
   *                  already unknown).
   * @param proj    - The projection step.
   * @returns The static type after the projection, or failure when
   *          unknown.
   */
  private foldStaticType(current: LookupResult<TypeId>, proj: Projection): LookupResult<TypeId> {
    if (!current.ok) {
      return current;
    }
    const repr: LookupResult<TypeRepr> = this.resolveTypeRepr(current.value);
    if (!repr.ok) {
      return notFound<TypeId>();
    }
    switch (proj.kind) {
      case "Deref":
        if (
          repr.value.kind === "Ref" ||
          repr.value.kind === "Ptr" ||
          repr.value.kind === "MutBypass"
        ) {
          return ok<TypeId, NotFound>(repr.value.inner);
        }
        return notFound<TypeId>();
      case "Index":
        if (repr.value.kind === "Span" || repr.value.kind === "Array") {
          return ok<TypeId, NotFound>(repr.value.elem);
        }
        return notFound<TypeId>();
      case "Subslice":
        if (repr.value.kind === "Span") {
          return current;
        }
        return notFound<TypeId>();
      case "Downcast":
        if (repr.value.kind === "Enum") {
          return this.nominalFieldType(repr.value.defId, repr.value.args, proj.variantIndex);
        }
        return notFound<TypeId>();
      case "Field":
        if (repr.value.kind === "Tuple") {
          const elem: TypeId | undefined = repr.value.elems[proj.index];
          if (elem !== undefined) {
            return ok<TypeId, NotFound>(elem);
          }
          return notFound<TypeId>();
        }
        if (
          repr.value.kind === "Struct" ||
          repr.value.kind === "Union" ||
          repr.value.kind === "Enum"
        ) {
          return this.nominalFieldType(repr.value.defId, repr.value.args, proj.index);
        }
        if (repr.value.kind === "StructRecord") {
          return this.structRecordFieldType(repr.value, proj.index, proj.deferredName);
        }
        return notFound<TypeId>();
      default: {
        const _exhaustive: never = proj;
        void _exhaustive;
        return notFound<TypeId>();
      }
    }
  }

  /**
   * Resolve a `TypeId` through the wired {@link typeReprResolver}.
   *
   * @param typeId - The interned type handle.
   * @returns The canonical `TypeRepr`, or failure when no resolver is
   *          wired (unit-test VMs) or the id is out of range.
   */
  private resolveTypeRepr(typeId: TypeId): LookupResult<TypeRepr> {
    if (this.typeReprResolver === null) {
      return notFound<TypeRepr>();
    }
    const repr: TypeRepr | null = this.typeReprResolver(typeId);
    if (repr === null) {
      return notFound<TypeRepr>();
    }
    return ok<TypeRepr, NotFound>(repr);
  }

  /**
   * The `TypeId` of one member field / variant payload of a nominal type
   * (struct, union, or enum), via the wired field-type oracle.
   *
   * @param defId  - The nominal type's DefId.
   * @param args   - The concrete generic arguments.
   * @param index  - The declaration-order field / variant index.
   * @returns The field's `TypeId`, or failure when unavailable.
   */
  private nominalFieldType(
    defId: DefId,
    args: readonly TypeId[],
    index: number,
  ): LookupResult<TypeId> {
    if (this.nominalFieldTypesProvider === null) {
      return notFound<TypeId>();
    }
    const fields: LookupResult<readonly TypeId[]> = this.nominalFieldTypesProvider(defId, args);
    if (!fields.ok) {
      return notFound<TypeId>();
    }
    const ty: TypeId | undefined = fields.value[index];
    if (ty === undefined) {
      return notFound<TypeId>();
    }
    return ok<TypeId, NotFound>(ty);
  }

  /**
   * The `TypeId` of one field of an open structural record (§4.5).
   *
   * MIR `Field` projections on bound records carry the canonical
   * (alphabetical) index — with the source name in `deferredName` when
   * the projection was lowered through a generic bound. Names win when
   * present; otherwise the alphabetical key order indexes the map.
   *
   * @param repr         - The record's `TypeRepr`.
   * @param index        - The projection's (alphabetical) field index.
   * @param deferredName - The source field name, when carried.
   * @returns The field's `TypeId`, or failure when unavailable.
   */
  private structRecordFieldType(
    repr: Extract<TypeRepr, { readonly kind: "StructRecord" }>,
    index: number,
    deferredName: string | undefined,
  ): LookupResult<TypeId> {
    if (deferredName !== undefined) {
      const named: TypeId | undefined = repr.fields.get(deferredName);
      if (named !== undefined) {
        return ok<TypeId, NotFound>(named);
      }
      return notFound<TypeId>();
    }
    const names: string[] = [...repr.fields.keys()].sort();
    const name: string | undefined = names[index];
    if (name === undefined) {
      return notFound<TypeId>();
    }
    const ty: TypeId | undefined = repr.fields.get(name);
    if (ty === undefined) {
      return notFound<TypeId>();
    }
    return ok<TypeId, NotFound>(ty);
  }

  /**
   * Record a `MetaValue` as a pointer with a known pointee (§6.4.1 — see
   * {@link knownPointeeTags}).
   *
   * @param v - The pointer's underlying value (tagged by identity).
   * @returns The same value, for call-site ergonomics.
   */
  private tagKnownPointee(v: MetaValue): MetaValue {
    if (v.kind !== "Unit") {
      this.knownPointeeTags.set(v, true);
    }
    return v;
  }

  /**
   * Whether a `MetaValue` is a pointer with a known pointee (§6.4.1).
   *
   * @param v - The value to inspect.
   * @returns `true` when the value was tagged by `addr` / `Borrow` (or a
   *          clone thereof).
   */
  private isKnownPointee(v: MetaValue): boolean {
    return this.knownPointeeTags.get(v) === true;
  }

  /**
   * Classify one `Deref` projection per §6.4.1 (see {@link DerefVerdict}).
   *
   * @param value      - The value being dereferenced.
   * @param staticType - The value's static `TypeId` per the projection-type
   *                     walk, or `null` when unavailable.
   * @returns The trap verdict (`"raw-pointer"` / `"unverified"`), or
   *          failure for a transparent dereference (no trap).
   */
  private classifyDerefTrap(
    value: MetaValue,
    staticType: TypeId | null,
  ): LookupResult<DerefVerdict> {
    if (staticType !== null) {
      const repr: LookupResult<TypeRepr> = this.resolveTypeRepr(staticType);
      if (repr.ok && repr.value.kind === "Ptr") {
        // A raw pointer whose pointee the interpreter can NAME (the
        // transparent `addr(x)` / Borrow model: the pointer value IS the
        // pointee value) is verifiable — the dereference yields that
        // value, including through `as ptr T` retyping casts (identity at
        // the value level). Untagged pointer values (null, integer-forged
        // addresses, foreign provenance) have no pointee in the
        // interpreter's model — dereferencing them is the unverifiable
        // operation §6.4.1 traps, whatever shape the value has.
        if (this.isKnownPointee(value)) {
          return notFound<DerefVerdict>();
        }
        return ok<DerefVerdict, NotFound>("raw-pointer");
      }
      // Ref / MutBypass are transparent (the pointee IS the value in
      // CTFE); any other known non-pointer type is likewise transparent
      // (CfgBuilder emits Deref only for ref/ptr/autoderef shapes — a
      // non-ref/ptr declared type here is the closure env-mapping
      // capture whose declared type is the captured T itself).
      return notFound<DerefVerdict>();
    }
    // Unknown static type. Scalars are the ambiguous shape — a `ref int`
    // and a `ptr int` dereference flow the same MetaValue — so they fail
    // closed unless the value carries known-pointee provenance; everything
    // else keeps the pre-existing transparent behavior. (`Const(Null)`
    // materializes as `Unit` in the value model, so there is no distinct
    // null value shape to trap here.)
    if (value.kind === "Int" || value.kind === "Float" || value.kind === "Bool") {
      if (this.isKnownPointee(value)) {
        return notFound<DerefVerdict>();
      }
      return ok<DerefVerdict, NotFound>("unverified");
    }
    return notFound<DerefVerdict>();
  }

  /**
   * Apply a single projection to a `MetaValue`.
   *
   * @param value      - The base value.
   * @param proj       - The projection.
   * @param locals     - The locals array (for nested index operands).
   * @param staticType - The static `TypeId` of `value` per the caller's
   *                     projection-type walk, or `null` when unknown. The
   *                     `Deref` projection consults it to classify the
   *                     operation (§6.4.1: Ref = transparent, Ptr = the
   *                     unverifiable-operation E0501 trap).
   * @returns The resulting `MetaValue`.
   */
  private applyProjection(
    value: MetaValue,
    proj: Projection,
    locals: MetaValue[],
    staticType: TypeId | null = null,
  ): MetaValue {
    switch (proj.kind) {
      case "Field": {
        // Field access: index into Array items. Text/Bytes are treated as
        // Span[Byte]-shaped aggregates (field 0 = data, field 1 = len) so
        // Phase 8 MIR for `text.as_slice().len` works under CTFE.
        if (value.kind === "Array" || value.kind === "AstList") {
          const item: MetaValue | undefined = value.items[proj.index];
          return item ?? metaUnit();
        }
        if (value.kind === "Text") {
          if (proj.index === 1) {
            return metaInt(utf8TextByteLength(value.s));
          }
          if (proj.index === 0) {
            return value;
          }
          return metaUnit();
        }
        if (value.kind === "Bytes") {
          if (proj.index === 1) {
            return metaInt(BigInt(value.data.length));
          }
          if (proj.index === 0) {
            return value;
          }
          return metaUnit();
        }
        if (value.kind === "TypeInfo") {
          // TypeInfo has no indexed fields; `fields` is a readonly array.
          return metaUnit();
        }
        return metaUnit();
      }
      case "Index": {
        const idx: MetaValue = this.evalOperand(proj.offset, locals);
        if (idx.kind !== "Int") {
          return metaUnit();
        }
        const i: number = Number(idx.n);
        if (value.kind === "Array" || value.kind === "AstList") {
          return value.items[i] ?? metaUnit();
        }
        if (value.kind === "Bytes") {
          return metaInt(BigInt(value.data[i] ?? 0));
        }
        if (value.kind === "Text") {
          return metaInt(BigInt(value.s.charCodeAt(i) ?? 0));
        }
        return metaUnit();
      }
      case "Deref": {
        // §6.4.1 operation-level UB-sanitizer: the trap fires at the
        // UNVERIFIABLE OPERATION, never at the enclosing unsafe function.
        // The place's STATIC type decides — a `ref int` and a `ptr int`
        // dereference flow the exact same scalar MetaValue, so the value's
        // shape cannot classify the operation:
        //
        //  - static type Ptr            -> raw-pointer dereference. The
        //    interpreter has no address space, so the pointee is
        //    unverifiable: E0501 at the operation, for every value shape
        //    (a ptr-to-aggregate holding the transparent pointee copy is
        //    exactly as unverifiable as a null one).
        //  - static type Ref/MutBypass  -> transparent. References are
        //    first-class in CTFE — dereferencing yields the underlying
        //    value (`ref int` derefs are legitimate; unsafe Text/Span
        //    views flow MutBypass and stay legal).
        //  - other known static type    -> transparent. CfgBuilder emits
        //    Deref only for ref/ptr/autoderef shapes; a non-ref/ptr
        //    declared type here is the closure env-mapping capture whose
        //    declared type is the captured T itself.
        //  - unknown static type        -> fail closed on scalar-shaped
        //    values (a scalar pointee is precisely the shape that cannot
        //    be verified without the type — it could be either a legal
        //    `ref int` or an unverifiable `ptr int`); aggregates, text,
        //    bytes, and arena handles stay transparent (no address-space
        //    semantics involved — the pre-existing behavior).
        const trap: LookupResult<DerefVerdict> = this.classifyDerefTrap(value, staticType);
        if (trap.ok) {
          const enclosing: DefId | undefined = this.evalDefIdStack[this.evalDefIdStack.length - 1];
          const inUnsafeFn: boolean =
            enclosing !== undefined &&
            this.unsafeFunctionProvider !== null &&
            this.unsafeFunctionProvider(enclosing);
          const detail: string =
            trap.value === "raw-pointer"
              ? "deref of a raw pointer is unverifiable in CTFE"
              : "deref cannot be verified in CTFE (place static type unavailable)";
          this.emitError(
            E0501_UNSAFE_UNVERIFIABLE_IN_CTFE,
            inUnsafeFn ? `${detail} (unsafe function)` : detail,
            enclosing ?? null,
          );
          return metaUnit();
        }
        return value;
      }
      case "Subslice": {
        const fromVal: MetaValue = this.evalOperand(proj.from, locals);
        const toVal: MetaValue = this.evalOperand(proj.to, locals);
        const from: number = fromVal.kind === "Int" ? Number(fromVal.n) : 0;
        const to: number = toVal.kind === "Int" ? Number(toVal.n) : 0;
        const start: number = Math.max(0, from);
        const end: number = Math.max(start, to);
        if (value.kind === "Array" || value.kind === "AstList") {
          return {
            kind: value.kind,
            items: value.items.slice(start, end),
          };
        }
        if (value.kind === "Text") {
          return metaText(value.s.slice(start, end));
        }
        if (value.kind === "Bytes") {
          return { kind: "Bytes", data: value.data.slice(start, end) };
        }
        return metaUnit();
      }
      case "Downcast": {
        // Enum variant downcast (Master Plan §17.24 / Spec §7.2.1): yields
        // the variant's payload — the scalar itself for a single-field
        // variant, the field tuple for a multi-field variant. Tagged
        // enum/Maybe aggregates carry their fields as the payload list, so
        // the projection unwraps accordingly; the multi-field tuple view
        // shares the same items array so writes through the view land in
        // the original value. Untagged values (ordinary arrays, legacy
        // shapes) keep the identity behavior.
        if (value.kind === "Array") {
          const tag: number | undefined = this.enumVariantTags.get(value);
          if (tag !== undefined) {
            if (value.items.length === 1) {
              return value.items[0]!;
            }
            if (value.items.length > 1) {
              return { kind: "Array", items: value.items };
            }
            return metaUnit();
          }
        }
        return value;
      }
      default: {
        const _exhaustive: never = proj;
        void _exhaustive;
        return metaUnit();
      }
    }
  }

  /**
   * Produce an exclusively-owned deep copy of a MetaValue for binding into
   * a frame slot or aggregate item (Master Plan §12.4 "In-Place Register
   * Mutation" precondition).
   *
   * §12.4 mandates mutating primitive wrappers in place so tight CTFE loops
   * do not allocate a fresh object per store. That optimization is only
   * sound when every wrapper reachable from a local slot is exclusively
   * owned by that slot: an aliased wrapper mutated in place would corrupt
   * every other reference (caller locals, the const-value cache, query-
   * memoized CTFE results) with no diagnostic. Ownership is established at
   * each binding boundary by cloning here; kinds whose payload is immutable
   * (arena handles, `TypeInfo`, `Field`, `Unit`) are shared as-is.
   *
   * @param v - The value to copy.
   * @returns A value safe to mutate in place from the owning slot.
   */
  private cloneSlotValue(v: MetaValue): MetaValue {
    const knownPointee: boolean = this.knownPointeeTags.get(v) === true;
    const clone: MetaValue = this.cloneSlotValueInner(v);
    if (knownPointee) {
      // A cloned pointer value keeps its provenance (§6.4.1): the clone
      // denotes the same known pointee as the original.
      this.knownPointeeTags.set(clone, true);
    }
    return clone;
  }

  /**
   * The {@link cloneSlotValue} worker (tag propagation handled by the
   * wrapper).
   *
   * @param v - The value to copy.
   * @returns A value safe to mutate in place from the owning slot.
   */
  private cloneSlotValueInner(v: MetaValue): MetaValue {
    switch (v.kind) {
      case "Int":
        return { kind: "Int", n: v.n };
      case "Float":
        return { kind: "Float", value: v.value };
      case "Bool":
        return { kind: "Bool", b: v.b };
      case "Text":
        return { kind: "Text", s: v.s };
      case "Bytes":
        return { kind: "Bytes", data: v.data.slice() };
      case "Array": {
        const clone: MetaValue = {
          kind: "Array",
          items: v.items.map((item: MetaValue): MetaValue => this.cloneSlotValue(item)),
        };
        // Enum/Maybe aggregates carry their variant index in the identity-
        // keyed side table (Master Plan §17.24). A cloned value is a
        // distinct identity, so the tag must be re-registered for the clone
        // or Discriminant/Downcast would misread it as untagged and fold
        // matches to the wrong arm.
        const tag: number | undefined = this.enumVariantTags.get(v);
        if (tag !== undefined) {
          this.enumVariantTags.set(clone, tag);
        }
        return clone;
      }
      case "AstList":
        return {
          kind: "AstList",
          items: v.items.map((item: MetaValue): MetaValue => this.cloneSlotValue(item)),
        };
      case "DeclHandle":
      case "ExprHandle":
      case "TypeHandle":
      case "PatHandle":
      case "TypeInfo":
      case "Field":
      case "Unit":
        // DeclHandle/ExprHandle/TypeHandle/PatHandle are opaque arena ids;
        // TypeInfo/Field/Unit carry immutable payloads — sharing is sound.
        return v;
    }
  }

  /**
   * Store a value into a `Place`.
   *
   * @param place  - The destination place.
   * @param value  - The value to store.
   * @param locals - The locals array (mutated in place).
   */
  private storePlace(place: Place, value: MetaValue, locals: MetaValue[]): void {
    if (place.projections.length === 0) {
      const localIdx: number = place.local;
      if (localIdx >= 0 && localIdx < locals.length) {
        const dest: MetaValue | undefined = locals[localIdx];
        const bound: MetaValue = assignMetaValueInPlace(dest, value);
        if (bound === value && dest !== value) {
          // §12.4 slot ownership: the kind-match in-place path did not
          // apply, so the slot is taking over a new wrapper. Bind an
          // exclusive deep copy — the wrapper may be aliased by another
          // slot, the caller's frame, or the const-value cache, and any
          // subsequent in-place mutation of this slot must never be
          // observable through those references.
          locals[localIdx] = this.cloneSlotValue(value);
        } else {
          // Master Plan §12.4 / Phase 5 item 9: the kind-match path
          // mutated the slot's own exclusively-owned wrapper in place, so
          // tight CTFE loops (e.g. `i += 1`) do not allocate a fresh
          // object per store.
          locals[localIdx] = bound;
        }
      }
      return;
    }
    // Projections: navigate to the parent and replace the indexed slot.
    const localIdx: number = place.local;
    if (localIdx < 0 || localIdx >= locals.length) {
      return;
    }
    let container: MetaValue = locals[localIdx] ?? metaUnit();
    // §6.4.1: walk the static type alongside the container projections
    // exactly as evalPlace does, so a Deref intermediate (e.g. storing
    // through `*ptr.field`) hits the same operation-level classification.
    let staticType: LookupResult<TypeId> = this.baseLocalStaticType(localIdx);
    // We walk all but the last projection, then mutate via the last.
    const lastIdx: number = place.projections.length - 1;
    if (lastIdx < 0) {
      return;
    }
    for (let i: number = 0; i < lastIdx; i++) {
      container = this.applyProjection(
        container,
        place.projections[i]!,
        locals,
        staticType.ok ? staticType.value : null,
      );
      staticType = this.foldStaticType(staticType, place.projections[i]!);
    }
    const last: Projection = place.projections[lastIdx]!;
    if (last.kind === "Field" || last.kind === "Index") {
      if (container.kind === "Array" || container.kind === "AstList") {
        const idxVal: MetaValue =
          last.kind === "Field"
            ? metaInt(BigInt(last.index))
            : this.evalOperand(last.offset, locals);
        const idx: number = idxVal.kind === "Int" ? Number(idxVal.n) : 0;
        if (idx >= 0) {
          // Phase 8 lowers `[T; N] = Aggregate { fields: [] }` as a
          // zero-init placeholder whose concrete length lives only in the
          // TypeId. MetaVm Arrays are value-backed, so grow-on-write pads
          // with Unit until `idx` is in range — matching Spec §7.3.2 fill
          // loops used by `parse_format` / array comprehensions under CTFE.
          while (container.items.length <= idx) {
            container.items.push(metaUnit());
          }
          // Mutate the array slot. §12.4 slot ownership: the stored value
          // may be a reference to another slot's wrapper (or a const-cache
          // entry); bind an exclusive copy so the element is not aliased.
          container.items[idx] = this.cloneSlotValue(value);
        }
      }
    }
  }

  /**
   * Copy a value from `src` place to `dest` place.
   *
   * @param dest   - The destination place.
   * @param src    - The source place.
   * @param locals - The locals array.
   */
  private copyPlace(dest: Place, src: Place, locals: MetaValue[]): void {
    const v: MetaValue = this.evalPlace(src, locals);
    this.storePlace(dest, v, locals);
  }

  /**
   * Evaluate a nested call from a MIR `Call` instruction.
   *
   * Shares the outer {@link execBody} step counter and awaits the same
   * event-loop yield path (§12.4). Intrinsics and quote synthesis are
   * intercepted before ordinary function evaluation.
   *
   * @param fnDefId - The DefId of the function to call.
   * @param args    - The argument values.
   * @param callerDefId - The DefId of the calling function (for diagnostics).
   * @returns The result of the call.
   */
  private async nestedEvalCall(
    fnDefId: DefId,
    args: readonly MetaValue[],
    callerDefId: DefId,
    argTypeInfos: readonly CtfeArgTypeInfo[] = [],
  ): Promise<MetaValue> {
    // Single compiler-internal arena-construction primitive (Phase 5 item 3).
    // Recognized by Intrinsic-Space Canonical ID before fun-kind checks.
    if (fnDefId === AST_ARENA_CONSTRUCT_DEFID) {
      return this.executeArenaConstructCall(args, callerDefId);
    }
    // Intercept source-declared `@intrinsic` functions by canonical DefId
    // and serialized signature metadata (Phase 5 item 2) BEFORE fun-kind
    // rejection so const-safe intrinsics remain callable. Reflection
    // intrinsics may await QueryContext.demand (Phase 9 items 5–6).
    const intrinsicResult: LookupResult<MetaValue> = await this.tryInterceptIntrinsic(
      fnDefId,
      args,
      callerDefId,
      argTypeInfos,
    );
    if (intrinsicResult.ok) {
      return intrinsicResult.value;
    }
    // Phase 9 item 7: E0403 from serialized function-kind metadata when a
    // meta function calls an ordinary runtime or extern function.
    const targetKind = this.funKindProvider(fnDefId);
    if (targetKind === "runtime" || targetKind === "extern") {
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Meta function (DefId ${callerDefId}) cannot call non-const runtime function (DefId ${fnDefId})`,
        callerDefId,
      );
      return metaUnit();
    }
    // Nested calls await the public evalCall path so hygiene frames, the
    // shared step counter, §12.4 event-loop yields, and profiling stay
    // consistent (Phase 5 items 8 / 10).
    const r: Result<MetaValue, readonly MetaVmError[]> = await this.evalCall(fnDefId, args);
    if (r.ok) {
      return r.value;
    }
    return metaUnit();
  }

  /**
   * Execute {@link AST_ARENA_CONSTRUCT_DEFID}: `(category: Int, variant: Text, ...fields)`.
   *
   * Delegates to {@link QuoteExpander.executeArenaConstruct} with only
   * MIR-evaluated operands and the active expansion context (Phase 5 item 3).
   *
   * @param args        - Call arguments.
   * @param callerDefId - Calling function DefId.
   * @returns Constructed handle / AstList MetaValue.
   */
  private executeArenaConstructCall(args: readonly MetaValue[], callerDefId: DefId): MetaValue {
    if (this.arenaConstructOwner === null) {
      this.emitError(
        E0505_CTFE_EVALUATOR_FAULT,
        `AST_ARENA_CONSTRUCT: QuoteExpander owner is not wired`,
        callerDefId,
      );
      return metaUnit();
    }
    if (args.length < 2) {
      this.emitError(
        E0504_CTFE_INVALID_CONSTANT_OPERATION,
        `AST_ARENA_CONSTRUCT: expected category Int and variant Text`,
        callerDefId,
      );
      return metaUnit();
    }
    const catArg: MetaValue = args[0]!;
    const varArg: MetaValue = args[1]!;
    if (catArg.kind !== "Int" || varArg.kind !== "Text") {
      this.emitError(
        E0504_CTFE_INVALID_CONSTANT_OPERATION,
        `AST_ARENA_CONSTRUCT: category must be Int and variant must be Text`,
        callerDefId,
      );
      return metaUnit();
    }
    const category: number = Number(catArg.n);
    const variant: string = varArg.s;
    const fields: readonly MetaValue[] = args.slice(2);
    // Charge one step for the construction itself under the shared counter.
    if (!this.tick()) {
      return metaUnit();
    }
    // A malformed construction is an evaluator fault (E0505),
    // never a silent Unit — QuoteExpander's materialize faults surface
    // here with their message so quote synthesis cannot fail silently.
    const constructed: Result<MetaValue, string> = this.arenaConstructOwner.executeArenaConstruct(
      category,
      variant,
      fields,
    );
    if (constructed.ok) {
      return constructed.value;
    }
    this.emitError(
      E0505_CTFE_EVALUATOR_FAULT,
      `AST_ARENA_CONSTRUCT failed for category ${category} variant "${variant}": ${constructed.error}`,
      callerDefId,
    );
    return metaUnit();
  }

  /**
   * Attempt to intercept a call as a compile-time meta intrinsic.
   *
   * Per §12.1, the MetaVm implements an interception table for:
   *   - AST-manipulation intrinsics (`core.meta.ast.*`)
   *   - Reflection intrinsics (`type_info_*`, `field_name`, etc.)
   *   - Literal-constructor intrinsics (`expr_from_*`, `ast_ident_new`)
   *
   * @param fnDefId     - The DefId of the called function.
   * @param args        - The argument values.
   * @param callerDefId - The DefId of the calling function.
   * @returns `LookupResult<MetaValue>` — succeeds with the result `MetaValue`,
   *          or fails with `NotFound` if the call is not an intrinsic.
   */
  private async tryInterceptIntrinsic(
    fnDefId: DefId,
    args: readonly MetaValue[],
    callerDefId: DefId,
    argTypeInfos: readonly CtfeArgTypeInfo[] = [],
  ): Promise<LookupResult<MetaValue>> {
    // The intrinsic name is looked up via the builtin table. We use the
    // DefId to find the name, then dispatch.
    const name: LookupResult<string> = this.lookupIntrinsicName(fnDefId);
    if (!name.ok) {
      return notFound<MetaValue>();
    }
    return this.tryInterceptIntrinsicByName(name.value, args, callerDefId, argTypeInfos);
  }

  /**
   * Dispatch a named meta intrinsic (§12.1).
   *
   * @param name        - Intrinsic name (e.g. `ast_ident_new`).
   * @param args        - Call arguments.
   * @param callerDefId - Calling function DefId.
   * @param argTypeInfos - Static argument type information recovered from
   *                      the calling body (empty when unavailable).
   * @returns `LookupResult<MetaValue>` — succeeds with the result, or fails
   *          with `NotFound` when the name is not an intrinsic.
   */
  private async tryInterceptIntrinsicByName(
    name: string,
    args: readonly MetaValue[],
    callerDefId: DefId,
    argTypeInfos: readonly CtfeArgTypeInfo[] = [],
  ): Promise<LookupResult<MetaValue>> {
    switch (name) {
      // Literal constructor intrinsics (core.meta.ast Expr::from_*).
      case "expr_from_text": {
        if (args.length < 1 || args[0] === undefined) {
          return ok<MetaValue, NotFound>(metaUnit());
        }
        const textArg: MetaValue = args[0];
        if (textArg.kind !== "Text") {
          this.emitError(
            E0504_CTFE_INVALID_CONSTANT_OPERATION,
            `${name}: expected Text argument, got ${textArg.kind}`,
            callerDefId,
          );
          return ok<MetaValue, NotFound>(metaUnit());
        }
        const handle: AstHandleId = this.allocAst(
          { kind: "StringLit", value: textArg.s, span: SYNTHETIC_SPAN },
          UNTAGGED_HYGIENE_ID,
          null,
        );
        return ok<MetaValue, NotFound>({ kind: "ExprHandle", id: handle });
      }
      case "ast_ident_new": {
        // `ast.Ident::new`: Text → untagged DeclHandle Ident (§11.7 /
        // Phase 6 item 5). Untagged hygiene with the creating macro's
        // origin retained; does NOT become an explicit argument.
        if (args.length < 1 || args[0] === undefined) {
          return ok<MetaValue, NotFound>(metaUnit());
        }
        const textArg: MetaValue = args[0];
        if (textArg.kind !== "Text") {
          this.emitError(
            E0504_CTFE_INVALID_CONSTANT_OPERATION,
            `${name}: expected Text argument, got ${textArg.kind}`,
            callerDefId,
          );
          return ok<MetaValue, NotFound>(metaUnit());
        }
        const active: LookupResult<ExpansionContext> = this.hygiene.currentExpansion();
        const activeSpan: SourceSpan = active.ok ? active.value.invocationSpan : SYNTHETIC_SPAN;
        const originNum: number | null =
          active.ok && active.value.originModuleId !== null
            ? active.value.originModuleId
            : this.moduleIdProvider !== null
              ? this.moduleIdProvider(callerDefId)
              : null;
        const originModule: OriginModuleId = originNum === null ? null : makeModuleId(originNum);
        const hygieneId: HygieneId = UNTAGGED_HYGIENE_ID;
        const ident: HygienicIdent = makeUntaggedIdent(textArg.s, originModule);
        // Also store as DeclIdent.Name so NameBinder/quote conversion see tags.
        const declIdent = {
          kind: "Name" as const,
          name: textArg.s,
          span: activeSpan,
          hygieneId: 0,
          ...(originNum !== null ? { originModuleId: originNum } : {}),
        };
        const handle: AstHandleId = this.allocAst(
          { kind: "Ident", ident, declIdent },
          hygieneId,
          originModule,
          makeSynthesizedProvenance(activeSpan),
        );
        return ok<MetaValue, NotFound>({ kind: "DeclHandle", id: handle });
      }
      case "expr_from_usize": {
        if (args.length < 1 || args[0] === undefined) {
          return ok<MetaValue, NotFound>(metaUnit());
        }
        const v: MetaValue = args[0];
        const n: bigint = v.kind === "Int" ? v.n : 0n;
        const handle: AstHandleId = this.allocAst(
          { kind: "IntLit", value: n, suffix: "usize", span: SYNTHETIC_SPAN },
          UNTAGGED_HYGIENE_ID,
          null,
        );
        return ok<MetaValue, NotFound>({ kind: "ExprHandle", id: handle });
      }
      case "expr_from_byte": {
        if (args.length < 1 || args[0] === undefined) {
          return ok<MetaValue, NotFound>(metaUnit());
        }
        const v: MetaValue = args[0];
        let byteVal: number = 0;
        if (v.kind === "Int") {
          byteVal = Number(v.n) & 0xff;
        } else if (v.kind === "Bytes" && v.data.length > 0) {
          byteVal = v.data[0]!;
        }
        // `Byte` is a U8 alias (Spec §4.1). `ByteLit` is a byte-string
        // (`b"..."` → Span[Byte]); a byte *value* is an integer literal
        // so `FormatOptions.fill: Byte` and every other `from_byte` site
        // typechecks as U8.
        const handle: AstHandleId = this.allocAst(
          { kind: "IntLit", value: BigInt(byteVal), suffix: "u8", span: SYNTHETIC_SPAN },
          UNTAGGED_HYGIENE_ID,
          null,
        );
        return ok<MetaValue, NotFound>({ kind: "ExprHandle", id: handle });
      }
      case "expr_from_bool": {
        if (args.length < 1 || args[0] === undefined) {
          return ok<MetaValue, NotFound>(metaUnit());
        }
        const v: MetaValue = args[0];
        const b: boolean = v.kind === "Bool" ? v.b : false;
        const handle: AstHandleId = this.allocAst(
          { kind: "BoolLit", value: b, span: SYNTHETIC_SPAN },
          UNTAGGED_HYGIENE_ID,
          null,
        );
        return ok<MetaValue, NotFound>({ kind: "ExprHandle", id: handle });
      }
      // AST inspection intrinsics.
      case "expr_is_tuple": {
        if (args.length < 1 || args[0] === undefined) {
          return ok<MetaValue, NotFound>(metaBool(false));
        }
        const a: MetaValue = args[0];
        if (a.kind !== "ExprHandle") {
          return ok<MetaValue, NotFound>(metaBool(false));
        }
        const entry: LookupResult<ArenaEntry> = this.derefAst(a.id);
        if (!entry.ok) {
          return ok<MetaValue, NotFound>(metaBool(false));
        }
        const payload = entry.value.payload as { readonly kind: string };
        return ok<MetaValue, NotFound>(metaBool(payload.kind === "Tuple"));
      }
      case "expr_unwrap_tuple": {
        if (args.length < 1 || args[0] === undefined) {
          return ok<MetaValue, NotFound>(metaUnit());
        }
        const a: MetaValue = args[0];
        if (a.kind !== "ExprHandle") {
          return ok<MetaValue, NotFound>(metaUnit());
        }
        const entry: LookupResult<ArenaEntry> = this.derefAst(a.id);
        if (!entry.ok) {
          return ok<MetaValue, NotFound>(metaUnit());
        }
        const payload = entry.value.payload as {
          readonly kind: string;
          readonly elems?: readonly unknown[];
        };
        if (payload.kind !== "Tuple" || payload.elems === undefined) {
          return ok<MetaValue, NotFound>(metaUnit());
        }
        // Wrap each tuple element as an ExprHandle and return as AstList.
        const items: MetaValue[] = payload.elems.map((p: unknown): MetaValue => {
          const h: AstHandleId = this.allocAst(p, entry.value.hygieneId, entry.value.originModule);
          return { kind: "ExprHandle", id: h };
        });
        return ok<MetaValue, NotFound>({ kind: "AstList", items });
      }
      case "expr_into_list": {
        // Convert a single ExprHandle into a single-element AstList.
        if (args.length < 1 || args[0] === undefined) {
          return ok<MetaValue, NotFound>({ kind: "AstList", items: [] });
        }
        return ok<MetaValue, NotFound>({ kind: "AstList", items: [args[0]] });
      }
      case "ast_list_len": {
        if (args.length < 1 || args[0] === undefined) {
          return ok<MetaValue, NotFound>(metaInt(0n));
        }
        const a: MetaValue = args[0];
        if (a.kind === "AstList" || a.kind === "Array") {
          return ok<MetaValue, NotFound>(metaInt(BigInt(a.items.length)));
        }
        return ok<MetaValue, NotFound>(metaInt(0n));
      }
      case "ast_list_get": {
        if (args.length < 2 || args[0] === undefined || args[1] === undefined) {
          return ok<MetaValue, NotFound>(metaUnit());
        }
        const list: MetaValue = args[0];
        const idx: MetaValue = args[1];
        if ((list.kind !== "AstList" && list.kind !== "Array") || idx.kind !== "Int") {
          return ok<MetaValue, NotFound>(metaUnit());
        }
        return ok<MetaValue, NotFound>(list.items[Number(idx.n)] ?? metaUnit());
      }
      // Reflection intrinsics (Phase 9 items 5–6 / Spec §11.10). Prefer the
      // async QueryContext-demand provider so Sec6 edges match source and AMU.
      case "type_info": {
        if (args.length < 1 || args[0] === undefined) {
          return ok<MetaValue, NotFound>(metaUnit());
        }
        const a: MetaValue = args[0];
        if (a.kind !== "TypeHandle") {
          this.emitError(
            E0504_CTFE_INVALID_CONSTANT_OPERATION,
            `type_info: expected TypeHandle, got ${a.kind}`,
            callerDefId,
          );
          return ok<MetaValue, NotFound>(metaUnit());
        }
        const entry: LookupResult<ArenaEntry> = this.derefAst(a.id);
        if (!entry.ok) {
          this.emitError(
            E0504_CTFE_INVALID_CONSTANT_OPERATION,
            `type_info: TypeHandle is not in the arena`,
            callerDefId,
          );
          return ok<MetaValue, NotFound>(metaUnit());
        }
        let info: MetaTypeInfo | null;
        if (this.reflectTypeInfoProvider !== null) {
          info = await this.reflectTypeInfoProvider(entry.value.payload, callerDefId);
        } else if (this.typeInfoProvider !== null) {
          // Synchronous fallback when no query context is active.
          info = this.typeInfoProvider(entry.value.payload);
        } else {
          this.emitError(
            E0505_CTFE_EVALUATOR_FAULT,
            `type_info: reflection provider is not wired`,
            callerDefId,
          );
          return ok<MetaValue, NotFound>(metaUnit());
        }
        if (info === null) {
          this.emitError(
            E0504_CTFE_INVALID_CONSTANT_OPERATION,
            `type_info: cannot resolve TypeHandle to a nominal signature`,
            callerDefId,
          );
          return ok<MetaValue, NotFound>(metaUnit());
        }
        return ok<MetaValue, NotFound>({ kind: "TypeInfo", info });
      }
      case "type_info_fields": {
        if (args.length < 1 || args[0] === undefined) {
          return ok<MetaValue, NotFound>(metaUnit());
        }
        const a: MetaValue = args[0];
        if (a.kind !== "TypeInfo") {
          this.emitError(
            E0504_CTFE_INVALID_CONSTANT_OPERATION,
            `type_info_fields: expected TypeInfo, got ${a.kind}`,
            callerDefId,
          );
          return ok<MetaValue, NotFound>(metaUnit());
        }
        const items: MetaValue[] = a.info.fields.map((field: MetaFieldInfo): MetaValue => ({
          kind: "Field",
          field,
        }));
        return ok<MetaValue, NotFound>({ kind: "Array", items });
      }
      case "field_name": {
        if (args.length < 1 || args[0] === undefined) {
          return ok<MetaValue, NotFound>(metaText(""));
        }
        const a: MetaValue = args[0];
        if (a.kind === "Field") {
          return ok<MetaValue, NotFound>(metaText(a.field.name));
        }
        // Tolerate legacy TypeInfo receivers by returning the first field name.
        if (a.kind === "TypeInfo") {
          if (a.info.fields.length === 0) {
            return ok<MetaValue, NotFound>(metaText(""));
          }
          return ok<MetaValue, NotFound>(metaText(a.info.fields[0]!.name));
        }
        return ok<MetaValue, NotFound>(metaText(""));
      }
      case "field_type_node": {
        if (args.length < 1 || args[0] === undefined || args[0].kind !== "Field") {
          return ok<MetaValue, NotFound>(metaUnit());
        }
        const handle: AstHandleId = this.allocAst(
          args[0].field.typeNodePayload,
          UNTAGGED_HYGIENE_ID,
          null,
        );
        return ok<MetaValue, NotFound>({ kind: "TypeHandle", id: handle });
      }
      case "type_node_name": {
        if (args.length < 1 || args[0] === undefined) {
          return ok<MetaValue, NotFound>(metaText(""));
        }
        const a: MetaValue = args[0];
        if (a.kind !== "TypeHandle") {
          return ok<MetaValue, NotFound>(metaText(""));
        }
        const entry: LookupResult<ArenaEntry> = this.derefAst(a.id);
        if (!entry.ok) {
          return ok<MetaValue, NotFound>(metaText(""));
        }
        return ok<MetaValue, NotFound>(metaText(typeNodeDisplayName(entry.value.payload)));
      }
      case "type_node_is_generic_instantiation_of": {
        if (args.length < 2 || args[0] === undefined || args[1] === undefined) {
          return ok<MetaValue, NotFound>(metaBool(false));
        }
        const selfArg: MetaValue = args[0];
        const templateArg: MetaValue = args[1];
        if (selfArg.kind !== "TypeHandle" || templateArg.kind !== "TypeHandle") {
          return ok<MetaValue, NotFound>(metaBool(false));
        }
        const selfEntry: LookupResult<ArenaEntry> = this.derefAst(selfArg.id);
        const templateEntry: LookupResult<ArenaEntry> = this.derefAst(templateArg.id);
        if (!selfEntry.ok || !templateEntry.ok) {
          return ok<MetaValue, NotFound>(metaBool(false));
        }
        return ok<MetaValue, NotFound>(
          metaBool(
            typeNodeIsGenericInstantiationOf(selfEntry.value.payload, templateEntry.value.payload),
          ),
        );
      }
      // Standard library / C-like intrinsics callable from const/meta fun.
      case "addr":
        // CTFE pointers are the underlying values (Leak Boundary checked
        // at return). `addr(x)` yields `x` so unsafe Text/Span views that
        // reinterpret `addr(*self)` as a fat pointer keep working. The
        // yielded value is tagged with its pointer provenance (§6.4.1):
        // a dereference of this pointer has a known pointee — the value
        // itself — and is therefore verifiable (transparent) instead of
        // an E0501 unverifiable operation.
        return ok<MetaValue, NotFound>(
          args.length > 0 && args[0] !== undefined ? this.tagKnownPointee(args[0]) : metaUnit(),
        );
      case "as_slice": {
        // `Text.as_slice` / `Bytes.as_slice`: under CTFE the value already
        // is the byte view; return it unchanged.
        if (args.length < 1 || args[0] === undefined) {
          return ok<MetaValue, NotFound>(metaUnit());
        }
        return ok<MetaValue, NotFound>(args[0]);
      }
      case "array_len":
      case "span_len": {
        if (args.length < 1 || args[0] === undefined) {
          return ok<MetaValue, NotFound>(metaInt(0n));
        }
        const a: MetaValue = args[0];
        if (a.kind === "Array" || a.kind === "AstList") {
          return ok<MetaValue, NotFound>(metaInt(BigInt(a.items.length)));
        }
        if (a.kind === "Text") {
          return ok<MetaValue, NotFound>(metaInt(utf8TextByteLength(a.s)));
        }
        if (a.kind === "Bytes") {
          return ok<MetaValue, NotFound>(metaInt(BigInt(a.data.length)));
        }
        return ok<MetaValue, NotFound>(metaInt(0n));
      }
      case "span_ptr": {
        if (args.length < 1 || args[0] === undefined) {
          return ok<MetaValue, NotFound>(metaUnit());
        }
        return ok<MetaValue, NotFound>(args[0]);
      }
      case "size_of":
      case "align_of":
      case "offset_of": {
        // Phase 9 items 5–6: layout queries demand signature/layout via the
        // reflection provider when a TypeHandle is supplied.
        if (args.length < 1 || args[0] === undefined) {
          return ok<MetaValue, NotFound>(metaInt(0n));
        }
        const layoutArg: MetaValue = args[0];
        if (layoutArg.kind === "TypeInfo") {
          if (name === "size_of") {
            return ok<MetaValue, NotFound>(metaInt(BigInt(layoutArg.info.size)));
          }
          if (name === "align_of") {
            return ok<MetaValue, NotFound>(metaInt(BigInt(layoutArg.info.align)));
          }
          // offset_of requires a field index/name as second arg.
          if (args.length >= 2 && args[1] !== undefined) {
            const fieldKey: MetaValue = args[1];
            if (fieldKey.kind === "Int") {
              const fi: number = Number(fieldKey.n);
              const f = layoutArg.info.fields[fi];
              return ok<MetaValue, NotFound>(metaInt(BigInt(f?.offset ?? 0)));
            }
            if (fieldKey.kind === "Text") {
              const f = layoutArg.info.fields.find((x) => x.name === fieldKey.s);
              return ok<MetaValue, NotFound>(metaInt(BigInt(f?.offset ?? 0)));
            }
          }
          return ok<MetaValue, NotFound>(metaInt(0n));
        }
        if (layoutArg.kind === "TypeHandle") {
          const entry: LookupResult<ArenaEntry> = this.derefAst(layoutArg.id);
          if (!entry.ok) {
            return ok<MetaValue, NotFound>(metaInt(0n));
          }
          let info: MetaTypeInfo | null = null;
          if (this.reflectTypeInfoProvider !== null) {
            info = await this.reflectTypeInfoProvider(entry.value.payload, callerDefId);
          } else if (this.typeInfoProvider !== null) {
            info = this.typeInfoProvider(entry.value.payload);
          }
          if (info === null) {
            return ok<MetaValue, NotFound>(metaInt(0n));
          }
          if (name === "size_of") {
            return ok<MetaValue, NotFound>(metaInt(BigInt(info.size)));
          }
          if (name === "align_of") {
            return ok<MetaValue, NotFound>(metaInt(BigInt(info.align)));
          }
          if (args.length >= 2 && args[1] !== undefined) {
            const fieldKey: MetaValue = args[1];
            if (fieldKey.kind === "Int") {
              const fi: number = Number(fieldKey.n);
              const f = info.fields[fi];
              return ok<MetaValue, NotFound>(metaInt(BigInt(f?.offset ?? 0)));
            }
            if (fieldKey.kind === "Text") {
              const f = info.fields.find((x) => x.name === fieldKey.s);
              return ok<MetaValue, NotFound>(metaInt(BigInt(f?.offset ?? 0)));
            }
          }
          return ok<MetaValue, NotFound>(metaInt(0n));
        }
        // Static-type layout path (Spec §2.1 line 52): when the argument
        // is a plain value operand (e.g. `size_of(structValue)`), the
        // result is the layout of the operand's TYPE — the same quantity
        // the C codegen emits as `sizeof(...)` / `_Alignof(...)`. The
        // orchestrator wires the CTypeLayout-backed provider; when it is
        // not wired (unit tests) the result stays 0.
        const argTypeInfo: CtfeArgTypeInfo | undefined = argTypeInfos[0];
        if (
          argTypeInfo !== undefined &&
          argTypeInfo.baseType !== undefined &&
          this.typeLayoutProvider !== null
        ) {
          const layout: { readonly size: number; readonly align: number } | null =
            this.typeLayoutProvider(argTypeInfo.baseType, argTypeInfo.projections);
          if (layout !== null) {
            if (name === "size_of") {
              return ok<MetaValue, NotFound>(metaInt(BigInt(layout.size)));
            }
            if (name === "align_of") {
              return ok<MetaValue, NotFound>(metaInt(BigInt(layout.align)));
            }
          }
        }
        return ok<MetaValue, NotFound>(metaInt(0n));
      }
      // Phase 9 item 4: capability-gated host operations. Always trap when
      // the defining package has not granted the bit (E0401). The GRANTED
      // path is real now — env reads and file I/O actually
      // touch the host (that is the entire meaning of granting the
      // capability); network fetches remain a loud E0504 unsupported-
      // operation trap because the CTFE host has no synchronous network
      // client, and a silent Unit return was the inert-grant defect.
      case "env_get":
      case "env_var":
      case "read_env": {
        if (!this.allowReadEnv(callerDefId)) {
          return ok<MetaValue, NotFound>(metaUnit());
        }
        const nameArg: MetaValue | undefined = args[0];
        if (nameArg === undefined || nameArg.kind !== "Text") {
          this.emitError(
            E0504_CTFE_INVALID_CONSTANT_OPERATION,
            "env_get requires a compile-time Text argument naming the variable",
            callerDefId,
          );
          return ok<MetaValue, NotFound>(metaUnit());
        }
        const value: string | undefined = process.env[nameArg.s];
        return ok<MetaValue, NotFound>(metaText(value ?? ""));
      }
      case "fs_read":
      case "file_read": {
        if (!this.allowFilesystem(callerDefId)) {
          return ok<MetaValue, NotFound>(metaUnit());
        }
        const pathArg: MetaValue | undefined = args[0];
        if (pathArg === undefined || pathArg.kind !== "Text") {
          this.emitError(
            E0504_CTFE_INVALID_CONSTANT_OPERATION,
            "file_read requires a compile-time Text argument naming the path",
            callerDefId,
          );
          return ok<MetaValue, NotFound>(metaUnit());
        }
        try {
          const contents: string = hostReadFileSync(pathArg.s, "utf8");
          return ok<MetaValue, NotFound>(metaText(contents));
        } catch (e: unknown) {
          const msg: string = e instanceof Error ? e.message : String(e);
          this.emitError(
            E0504_CTFE_INVALID_CONSTANT_OPERATION,
            `file_read("${pathArg.s}") failed at compile time: ${msg}`,
            callerDefId,
          );
          return ok<MetaValue, NotFound>(metaUnit());
        }
      }
      case "fs_write":
      case "file_write": {
        if (!this.allowFilesystem(callerDefId)) {
          return ok<MetaValue, NotFound>(metaUnit());
        }
        const writePathArg: MetaValue | undefined = args[0];
        const writeDataArg: MetaValue | undefined = args[1];
        if (
          writePathArg === undefined ||
          writePathArg.kind !== "Text" ||
          writeDataArg === undefined ||
          writeDataArg.kind !== "Text"
        ) {
          this.emitError(
            E0504_CTFE_INVALID_CONSTANT_OPERATION,
            "file_write requires compile-time Text arguments (path, contents)",
            callerDefId,
          );
          return ok<MetaValue, NotFound>(metaUnit());
        }
        try {
          hostWriteFileSync(writePathArg.s, writeDataArg.s, "utf8");
          return ok<MetaValue, NotFound>(metaUnit());
        } catch (e: unknown) {
          const msg: string = e instanceof Error ? e.message : String(e);
          this.emitError(
            E0504_CTFE_INVALID_CONSTANT_OPERATION,
            `file_write("${writePathArg.s}") failed at compile time: ${msg}`,
            callerDefId,
          );
          return ok<MetaValue, NotFound>(metaUnit());
        }
      }
      case "net_fetch":
      case "http_get":
      case "network_request": {
        if (!this.allowNetwork(callerDefId)) {
          return ok<MetaValue, NotFound>(metaUnit());
        }
        // Granted, but the CTFE host has no synchronous network client —
        // a silent Unit return here was the inert-grant defect;
        // an unsupported host operation at compile time is a loud E0504.
        this.emitError(
          E0504_CTFE_INVALID_CONSTANT_OPERATION,
          "network fetches are not supported by the compile-time evaluator host",
          callerDefId,
        );
        return ok<MetaValue, NotFound>(metaUnit());
      }
      case "subprocess_spawn":
      case "process_spawn":
      case "exec": {
        void this.allowSubprocess(callerDefId);
        return ok<MetaValue, NotFound>(metaUnit());
      }
      case "panic":
        this.emitError(
          E0504_CTFE_INVALID_CONSTANT_OPERATION,
          `CTFE: panic called at compile time`,
          callerDefId,
        );
        return ok<MetaValue, NotFound>(metaUnit());
      case "spawn":
      case "await":
        this.emitError(
          E0504_CTFE_INVALID_CONSTANT_OPERATION,
          `CTFE: async intrinsic "${name}" cannot be invoked at compile time`,
          callerDefId,
        );
        return ok<MetaValue, NotFound>(metaUnit());
      default: {
        // Not an intrinsic we recognize. Return `NotFound` to fall through
        // to the user-defined function call path.
        return notFound<MetaValue>();
      }
    }
  }

  /**
   * The intrinsic-name lookup callback.
   *
   * Set by the compiler driver before evaluation begins. Maps a builtin
   * DefId to its source-level name (e.g. `ast_ident_new`).
   */
  private intrinsicNameProvider: ((defId: DefId) => string | null) | null = null;

  /**
   * The type-entry-name lookup callback (Spec §11.5 type-as-value).
   *
   * Set by the compiler driver before evaluation begins. Maps a DefId to
   * its source-level TYPE name when the DefId denotes a nominal type
   * (`struct` / `enum` / `union` / `interface` / `typeAlias` /
   * `opaqueType`), and returns `null` for every other DefId (functions,
   * consts, statics, intrinsics). Used by `evalConstant` to synthesize a
   * `TypeHandle` when a MIR `GlobalRef` operand names a type in value
   * position (e.g. a `type T` meta-call argument lowered by the
   * CfgBuilder).
   */
  private typeEntryNameProvider: ((defId: DefId) => string | null) | null = null;

  /**
   * Source name of any DefId, used so CTFE failures name the function
   * instead of printing only its numeric id.
   */
  private valueNameProvider: ((defId: DefId) => string | null) | null = null;

  /**
   * Set the intrinsic-name lookup callback.
   *
   * @param provider - The callback.
   */
  public setIntrinsicNameProvider(provider: (defId: DefId) => string | null): void {
    this.intrinsicNameProvider = provider;
  }

  /**
   * Set the type-entry-name lookup callback (Spec §11.5 type-as-value).
   *
   * @param provider - Maps a nominal-type DefId to its source name, or
   *                   `null` when the DefId does not denote a type.
   */
  public setTypeEntryNameProvider(provider: (defId: DefId) => string | null): void {
    this.typeEntryNameProvider = provider;
  }

  /**
   * Set the callback that prints a DefId's source name in CTFE errors.
   *
   * @param provider - Maps a DefId to its symbol name, or `null`.
   */
  public setValueNameProvider(provider: (defId: DefId) => string | null): void {
    this.valueNameProvider = provider;
  }

  /**
   * Render a DefId for a diagnostic, preferring its source name.
   *
   * @param defId - The DefId to describe.
   * @returns `"name"` when known, otherwise `DefId N`.
   */
  private describeDef(defId: DefId): string {
    const named: string | null =
      this.valueNameProvider !== null ? this.valueNameProvider(defId) : null;
    if (named !== null && named.length > 0) {
      return `"${named}"`;
    }
    return `DefId ${defId as number}`;
  }

  /**
   * Install the Phase-5 signature-backed type-info provider used by
   * `type_info` / `type_info_fields` (§11.10 / §12.1).
   *
   * @param provider - Maps a TypeHandle arena payload to {@link MetaTypeInfo},
   *                   or `null` when the type cannot be resolved.
   */
  public setTypeInfoProvider(
    provider: ((typeNodePayload: unknown) => MetaTypeInfo | null) | null,
  ): void {
    this.typeInfoProvider = provider;
  }

  /**
   * Install the DefId → workspace ModuleId provider used for
   * declaration-site visibility tagging (Master Plan §12.3.1).
   *
   * @param provider - Maps a function DefId to its defining module id.
   */
  public setModuleIdProvider(provider: ((defId: DefId) => number | null) | null): void {
    this.moduleIdProvider = provider;
  }

  /**
   * Active expansion tags for the innermost `meta fun` frame, if any
   * (Phase 6 full expansion context).
   *
   * @returns `LookupResult` — succeeds with hygiene id and origin module, or
   *          fails with `NotFound` when not expanding.
   */
  public currentExpansionTags(): LookupResult<{
    readonly hygieneId: HygieneId;
    readonly originModuleId: number | null;
  }> {
    const ctx: LookupResult<ExpansionContext> = this.hygiene.currentExpansion();
    if (!ctx.ok) {
      return notFound<{
        readonly hygieneId: HygieneId;
        readonly originModuleId: number | null;
      }>();
    }
    return ok<{ readonly hygieneId: HygieneId; readonly originModuleId: number | null }, NotFound>({
      hygieneId: ctx.value.hygieneId,
      originModuleId: ctx.value.originModuleId,
    });
  }

  /**
   * Active full expansion context (Phase 6), if any.
   *
   * @returns `LookupResult<ExpansionContext>` — succeeds with the active
   *          expansion context, or fails with `NotFound` when not expanding.
   */
  public currentExpansionContext(): LookupResult<ExpansionContext> {
    return this.hygiene.currentExpansion();
  }

  /**
   * Look up the source-level name of an intrinsic function by its DefId.
   *
   * @param defId - The DefId.
   * @returns `LookupResult<string>` — succeeds with the intrinsic name, or
   *          fails with `NotFound` if not an intrinsic.
   */
  private lookupIntrinsicName(defId: DefId): LookupResult<string> {
    if (this.intrinsicNameProvider === null) {
      return notFound<string>();
    }
    const name: string | null = this.intrinsicNameProvider(defId);
    return name === null ? notFound<string>() : ok<string, NotFound>(name);
  }

  /**
   * Extract a `DefId` from a `Call` instruction's `func` operand.
   *
   * Phase 7 item 1: statically resolved direct callees are
   * `Const(GlobalRef)`. Integer constants are never DefId carriers.
   * Portable AMU MIR may also carry partitioned Canonical IDs on
   * `GlobalRef.defId`; those are session-remapped before MetaVm execution.
   *
   * @param operand - The operand.
   * @returns `LookupResult<DefId>` — succeeds with the DefId, or fails with
   *          `NotFound` if not extractable.
   */
  private extractDefIdFromOperand(operand: Operand): LookupResult<DefId> {
    if (operand.kind === "Const") {
      if (operand.value.kind === "GlobalRef") {
        return ok<DefId, NotFound>(operand.value.defId);
      }
      // Phase 7 item 5: no special Const(Int) callee path.
      return notFound<DefId>();
    }
    // Use: function-pointer / indirect call — not a static DefId.
    return notFound<DefId>();
  }

  /**
   * Recover an operand's static type information from the enclosing body's
   * local declarations.
   *
   * Constant operands carry their own TypeId (when the constant variant
   * has one). `Use` operands resolve to their base local's declared type
   * plus the place's projection chain; the projection folding itself
   * happens on the orchestrator side (which owns the type interner).
   *
   * @param op   - The operand.
   * @param body - The enclosing MIR body.
   * @returns The operand's static type information.
   */
  private argTypeInfoOf(op: Operand, body: MirBody): CtfeArgTypeInfo {
    if (op.kind === "Const") {
      const withType =
        op.value.kind === "Int" ||
        op.value.kind === "Float" ||
        op.value.kind === "Null" ||
        op.value.kind === "GlobalRef";
      return {
        baseType: withType ? (op.value as { readonly type: TypeId }).type : undefined,
        projections: [],
      };
    }
    const decl: LocalDecl | undefined = body.locals[op.place.local];
    return {
      baseType: decl?.type,
      projections: op.place.projections,
    };
  }

  /**
   * Determine whether a `MetaValue` is truthy.
   *
   * @param v - The value.
   * @returns `true` iff the value is truthy.
   */
  private isTruthy(v: MetaValue): boolean {
    if (v.kind === "Bool") {
      return v.b;
    }
    if (v.kind === "Int") {
      return v.n !== 0n;
    }
    if (v.kind === "Text") {
      // Emptiness is encoding-independent: an empty host string encodes
      // to zero UTF-8 bytes and a non-empty one to at least one byte, so
      // the host code-unit count is a valid byte-view emptiness test.
      return v.s.length > 0;
    }
    if (v.kind === "Array" || v.kind === "AstList") {
      return v.items.length > 0;
    }
    return false;
  }
}

/**
 * The UTF-8 byte length of a Text value's contents.
 *
 * Text is specified as a fat pointer holding a start address and a byte
 * length over a UTF-8 byte buffer, and the emitted C observes exactly
 * those bytes (`aster_text_t` is a `uint8_t` span). The MetaVm holds
 * Text contents as a host string whose `length` counts UTF-16 code
 * units, so every CTFE length must be converted to the UTF-8 byte count
 * here to stay in parity with the runtime. The C string-literal escaper
 * encodes through the same `TextEncoder` UTF-8 mapping, so both sides
 * observe identical bytes (the language already rejects surrogate
 * halves in literals, so the encoder's substitution behavior is
 * unreachable for well-formed Text).
 *
 * @param s - The host string contents of a Text value.
 * @returns The length of the contents in UTF-8 bytes.
 */
function utf8TextByteLength(s: string): bigint {
  return BigInt(new TextEncoder().encode(s).length);
}

/**
 * Compare two Text values' UTF-8 byte sequences lexicographically.
 *
 * The runtime orders Text with a byte-wise `memcmp` over the UTF-8
 * buffers, and UTF-8 byte order preserves code-point order. Comparing
 * the host string's UTF-16 code units instead would order supplementary
 * characters (encoded as surrogate pairs) inconsistently with the
 * byte view, so the CTFE compares the encoded bytes.
 *
 * @param lhs - The left operand's host string contents.
 * @param rhs - The right operand's host string contents.
 * @returns A negative value when `lhs` orders first, zero when the
 *          contents are equal, and a positive value when `rhs` orders
 *          first.
 */
function compareTextUtf8Bytes(lhs: string, rhs: string): number {
  const lhsBytes: Uint8Array = new TextEncoder().encode(lhs);
  const rhsBytes: Uint8Array = new TextEncoder().encode(rhs);
  const shared: number = Math.min(lhsBytes.length, rhsBytes.length);
  for (let i: number = 0; i < shared; i++) {
    const a: number = lhsBytes[i]!;
    const b: number = rhsBytes[i]!;
    if (a !== b) {
      return a < b ? -1 : 1;
    }
  }
  if (lhsBytes.length < rhsBytes.length) {
    return -1;
  }
  if (lhsBytes.length > rhsBytes.length) {
    return 1;
  }
  return 0;
}

/**
 * Extract a display name from a TypeHandle arena payload (typically a Path
 * TypeNode).
 *
 * @param payload - Arena payload.
 * @returns The last path segment name, or the empty string.
 */
function typeNodeDisplayName(payload: unknown): string {
  if (payload === null || typeof payload !== "object") {
    return "";
  }
  const record: Record<string, unknown> = payload as Record<string, unknown>;
  if (record["kind"] === "Path") {
    const path: unknown = record["path"];
    if (path !== null && typeof path === "object") {
      const segments: unknown = (path as { segments?: unknown }).segments;
      if (Array.isArray(segments) && segments.length > 0) {
        const last: unknown = segments[segments.length - 1];
        if (last !== null && typeof last === "object") {
          const name: unknown = (last as { name?: unknown }).name;
          if (typeof name === "string") {
            return name;
          }
        }
      }
    }
  }
  if (typeof record["name"] === "string") {
    return record["name"];
  }
  return "";
}

/**
 * Whether `selfPayload` is a generic instantiation of `templatePayload`.
 *
 * Both payloads are TypeNode-shaped. A Path with a non-empty trailing
 * generic list whose base name matches the template's trailing segment
 * counts as a generic instantiation.
 *
 * @param selfPayload - Candidate instantiation TypeNode payload.
 * @param templatePayload - Template TypeNode payload.
 * @returns True when `self` instantiates `template`.
 */
function typeNodeIsGenericInstantiationOf(selfPayload: unknown, templatePayload: unknown): boolean {
  const selfName: string = typeNodeDisplayName(selfPayload);
  const templateName: string = typeNodeDisplayName(templatePayload);
  if (selfName.length === 0 || templateName.length === 0 || selfName !== templateName) {
    return false;
  }
  if (selfPayload === null || typeof selfPayload !== "object") {
    return false;
  }
  const record: Record<string, unknown> = selfPayload as Record<string, unknown>;
  if (record["kind"] !== "Path") {
    return false;
  }
  const path: unknown = record["path"];
  if (path === null || typeof path !== "object") {
    return false;
  }
  const segments: unknown = (path as { segments?: unknown }).segments;
  if (!Array.isArray(segments) || segments.length === 0) {
    return false;
  }
  const last: unknown = segments[segments.length - 1];
  if (last === null || typeof last !== "object") {
    return false;
  }
  const generics: unknown = (last as { generics?: unknown }).generics;
  return Array.isArray(generics) && generics.length > 0;
}

/**
 * Re-export commonly-used helpers for downstream modules.
 */
export { HygieneContext, UNTAGGED_HYGIENE_ID, makeHygieneId, type HygieneId, type HygienicIdent };
