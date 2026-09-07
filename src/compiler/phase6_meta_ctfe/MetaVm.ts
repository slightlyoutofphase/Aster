/**
 * @file MetaVm.ts
 * @module asterc.phase6_meta_ctfe.metavm
 *
 * Sandboxed MIR bytecode interpreter for `meta fun` evaluation.
 *
 * Per Master Plan §12.1 and Spec §11.5, the MetaVm is the sandboxed
 * Turing-complete interpreter that executes `meta fun` declarations when
 * demanded by the query engine. It is a **MIR bytecode interpreter**, NOT an
 * AST interpreter (per AGENTS.md and the master plan): the `ctfe_eval`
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
  makeBlockId,
} from "../mir/MirNodes";
import { type DefId, makeModuleId } from "../common/Symbol";
import { type TypeId, type TypeRepr, type PrimitiveType } from "../common/Types";
import { type Result, type LookupResult, ok, err, notFound, type NotFound } from "../common/Result";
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
 * (remediation Phase 5 item 6).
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
 * Profiling counters for one `const`/`meta` call when `--profile-meta` is
 * enabled (Master Plan §12.1 / remediation Phase 10 items 1–2).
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
 * @param value - MetaValue to inspect.
 * @returns `true` if the value leaks CTFE heap state.
 */
export function metaValueLeaksCtfePointer(value: MetaValue): boolean {
  if (value.kind === "Bytes") {
    return true;
  }
  if (value.kind === "Array" || value.kind === "AstList") {
    return value.items.some(metaValueLeaksCtfePointer);
  }
  return false;
}

/**
 * The error type returned by the MetaVm.
 *
 * Per AGENTS.md and the master plan, all error handling uses `Result<T, E>`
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
   * Optional provider classifying a DefId as `unsafe` for E0501 (Phase 9 item 8).
   */
  private unsafeFunctionProvider: ((defId: DefId) => boolean) | null = null;
  /**
   * Optional synchronous TypeId → TypeRepr resolver used by the MIR `Cast`
   * rvalue evaluator to apply correct integer truncation / sign-extension
   * during CTFE (§12.4). When null, casts fall back to identity (the
   * typechecker guarantees validity, but truncating casts produce wrong
   * values).
   */
  private typeReprResolver: TypeReprResolver | null = null;
  /** The hygiene context (shared with the {@link QuoteExpander}). */
  public readonly hygiene: HygieneContext;
  /** The step limit (per `--ctfe-step-limit`, default 10,000,000). */
  public readonly stepLimit: number;
  /** The current step counter. */
  private steps: number;
  /**
   * A flag set by {@link tick} every 10,000 steps, indicating the
   * interpreter should yield to the event loop at the next block
   * boundary (Issue 14, §12.4). The flag is set by `tick` and would
   * be checked by an async wrapper; the current sync interpreter
   * relies on the step limit as the primary guard. The field is
   * retained for future async-wrapper integration.
   */
  private yieldRequested: boolean = false;

  /**
   * Whether a yield to the event loop has been requested by the step
   * counter. Exposed for the async evalCall wrapper (Issue 14, §12.4).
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
   * Optional async const/static value demander (Phase 6 / remediation
   * for const/static dependency propagation — PROJECT_STATUS_REPORT §4.3).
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
   * Per §12.1 / remediation Phase 2, this awaits `mir_of` through the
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
   * Install the unsafe-function classifier for E0501 (Phase 9 item 8).
   *
   * @param provider - Returns `true` when the DefId is an `unsafe fun`.
   */
  public setUnsafeFunctionProvider(provider: ((defId: DefId) => boolean) | null): void {
    this.unsafeFunctionProvider = provider;
  }

  /**
   * Wire the synchronous TypeId → TypeRepr resolver (§12.4 CTFE Cast).
   *
   * The resolver is used by the MIR `Cast` rvalue evaluator to determine
   * the target type's primitive kind, enabling correct integer truncation
   * and sign-extension during compile-time evaluation. Without this, casts
   * fall back to identity (the typechecker guarantees validity, but
   * truncating casts like `9999 as U8` would produce 9999 instead of
   * the correct 15 = 9999 & 0xFF).
   *
   * @param resolver - The resolver, or `null` to disable.
   */
  public setTypeReprResolver(resolver: TypeReprResolver | null): void {
    this.typeReprResolver = resolver;
  }

  /**
   * Wire the async const/static value demander (Phase 6 / remediation
   * for const/static dependency propagation — PROJECT_STATUS_REPORT §4.3).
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
    // Issue 14: Yield to the event loop every 10,000 steps to prevent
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
    // Phase 9 item 8: unverifiable unsafe CTFE operations are E0501.
    if (this.unsafeFunctionProvider !== null && this.unsafeFunctionProvider(defId)) {
      this.emitError(
        E0501_UNSAFE_UNVERIFIABLE_IN_CTFE,
        `unsafe operation is unverifiable in CTFE (DefId ${defId})`,
        defId,
      );
      return err(this.errors.slice());
    }
    const errorCountAtEntry: number = this.errors.length;
    if (this.evalDefIdStack.length >= MAX_CTFE_CALL_DEPTH) {
      this.emitError(
        E0402_CTFE_STEP_LIMIT,
        `CTFE step limit (${this.stepLimit}) exceeded in meta function`,
        defId,
      );
      return err(this.errors.slice());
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
        `Cannot evaluate DefId ${defId}: no MIR available (function not yet lowered)`,
        defId,
      );
      return err(this.errors.slice());
    }
    const mir: MirFunction = mirResult.value;
    if (mir.body === null) {
      this.popCapabilities();
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Cannot evaluate DefId ${defId}: MIR body is null (extern or abstract)`,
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
      this.emitError(E0403_META_CALLS_NON_CONST, `MetaVm execution threw: ${msg}`, defId);
      return err(this.errors.slice());
    } finally {
      this.evalDefIdStack.pop();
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
    // The locals array: locals[0] is the return slot, locals[1..argCount]
    // are the parameters, remaining locals are uninitialized temporaries.
    const locals: MetaValue[] = new Array<MetaValue>(body.locals.length);
    locals[0] = metaUnit();
    for (let i: number = 0; i < args.length && i < body.argCount; i++) {
      const paramIdx: number = i + 1;
      if (paramIdx < locals.length) {
        locals[paramIdx] = args[i] ?? metaUnit();
      }
    }
    for (let i: number = body.argCount + 1; i < body.locals.length; i++) {
      locals[i] = metaUnit();
    }
    // Pre-resolve all GlobalRef constants in this body to their
    // const/static MetaValues before synchronous execution begins
    // (PROJECT_STATUS_REPORT §4.3). This lets const/static initializers
    // that reference other consts (e.g. `const T = S + 2`) resolve `S`
    // to its actual value instead of Unit. The resolution is async
    // because it demands `ctfe_eval` through the query context; the
    // interpreter's hot loop stays synchronous and consults the cache.
    await this.preResolveGlobalRefs(body);
    let currentBlock: BlockId = makeBlockId(0);
    while (true) {
      if (!this.tick()) {
        return metaUnit();
      }
      // §12.4: cooperative yield every 10k steps (flag set by tick()).
      if (this.shouldYield) {
        await MetaVm.yieldToEventLoop();
        this.clearYieldRequest();
      }
      const block: BasicBlock | undefined = body.blocks[currentBlock];
      if (block === undefined) {
        this.emitError(
          E0403_META_CALLS_NON_CONST,
          `MetaVm jumped to invalid block ${currentBlock}`,
          defId,
        );
        return metaUnit();
      }
      let nextBlock: BlockId | null = null;
      let returnValue: MetaValue | null = null;
      for (const instr of block.instructions) {
        const outcome: InstrOutcome = await this.execInstr(instr, locals, defId);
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
        E0403_META_CALLS_NON_CONST,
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
   * @returns The outcome: jump, return, or continue.
   */
  private async execInstr(
    instr: MirInstr,
    locals: MetaValue[],
    defId: DefId,
  ): Promise<InstrOutcome> {
    if (instr.kind === "Call") {
      const argValues: MetaValue[] = instr.args.map((op: Operand): MetaValue =>
        this.evalOperand(op, locals),
      );
      const fnDefId: LookupResult<DefId> = this.extractDefIdFromOperand(instr.func);
      if (!fnDefId.ok) {
        this.emitError(
          E0403_META_CALLS_NON_CONST,
          `MetaVm Call: cannot extract DefId from operand`,
          defId,
        );
        return { kind: "error" };
      }
      const errorsBeforeCall: number = this.errors.length;
      const result: MetaValue = await this.nestedEvalCall(fnDefId.value, argValues, defId);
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
        this.copyPlace(instr.dest, instr.place, locals);
        return { kind: "continue" };
      case "Move":
      case "Copy":
        this.copyPlace(instr.dest, instr.src, locals);
        return { kind: "continue" };
      case "Drop":
        return { kind: "continue" };
      case "Call":
        this.emitError(
          E0403_META_CALLS_NON_CONST,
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
        return this.evalBinOp(rvalue.op, rvalue.lhs, rvalue.rhs, locals);
      case "UnaryOp":
        return this.evalUnaryOp(rvalue.op, rvalue.operand, locals);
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
          return metaInt(BigInt(v.s.length));
        }
        if (v.kind === "Bytes") {
          return metaInt(BigInt(v.data.length));
        }
        return metaInt(0n);
      }
      case "Discriminant": {
        const v: MetaValue = this.evalOperand(rvalue.operand, locals);
        // For enum variants, the discriminant is the variant index. We
        // store it as an Int. For non-enum values, the discriminant is 0.
        if (v.kind === "Int") {
          return v;
        }
        return metaInt(0n);
      }
      case "Aggregate": {
        // Construct an Array from the field operands. For struct/enum
        // aggregates, the items are the field values in declaration order.
        const items: MetaValue[] = rvalue.fields.map((op: Operand): MetaValue =>
          this.evalOperand(op, locals),
        );
        return { kind: "Array", items };
      }
      case "Repeat": {
        const elem: MetaValue = this.evalOperand(rvalue.operand, locals);
        const items: MetaValue[] = new Array<MetaValue>(Number(rvalue.count));
        for (let i: number = 0; i < items.length; i++) {
          items[i] = elem;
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
   * @returns The resulting `MetaValue`.
   */
  private evalBinOp(op: BinaryOp, lhsOp: Operand, rhsOp: Operand, locals: MetaValue[]): MetaValue {
    const lhs: MetaValue = this.evalOperand(lhsOp, locals);
    const rhs: MetaValue = this.evalOperand(rhsOp, locals);
    if (lhs.kind === "Int" && rhs.kind === "Int") {
      return this.evalIntBinOp(op, lhs.n, rhs.n);
    }
    if (lhs.kind === "Bool" && rhs.kind === "Bool") {
      return this.evalBoolBinOp(op, lhs.b, rhs.b);
    }
    if (lhs.kind === "Text" && rhs.kind === "Text") {
      return this.evalTextBinOp(op, lhs.s, rhs.s);
    }
    // Fallback for mismatched types: Eq returns false (values are
    // not equal), Ne returns true (values are definitely not equal).
    // Other comparison ops return false (undefined ordering).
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
   * Evaluate a `BinaryOp` over two bigint operands (with overflow checking
   * on the `*Checked` variants).
   *
   * @param op  - The binary operator.
   * @param lhs - The left operand.
   * @param rhs - The right operand.
   * @returns The resulting `MetaValue`.
   */
  private evalIntBinOp(op: BinaryOp, lhs: bigint, rhs: bigint): MetaValue {
    switch (op) {
      case "Add":
        return metaInt(lhs + rhs);
      case "Sub":
        return metaInt(lhs - rhs);
      case "Mul":
        return metaInt(lhs * rhs);
      case "Div":
        if (rhs === 0n) {
          this.emitError(E0403_META_CALLS_NON_CONST, `CTFE: integer division by zero`, null);
          return metaInt(0n);
        }
        return metaInt(lhs / rhs);
      case "Rem":
        if (rhs === 0n) {
          this.emitError(E0403_META_CALLS_NON_CONST, `CTFE: integer remainder by zero`, null);
          return metaInt(0n);
        }
        return metaInt(lhs % rhs);
      case "AddChecked":
      case "SubChecked":
      case "MulChecked":
        // For CTFE, we use BigInt which is unbounded, so checked arithmetic
        // never overflows. We still return the result.
        if (op === "AddChecked") return metaInt(lhs + rhs);
        if (op === "SubChecked") return metaInt(lhs - rhs);
        return metaInt(lhs * rhs);
      case "BitAnd":
        return metaInt(lhs & rhs);
      case "BitOr":
        return metaInt(lhs | rhs);
      case "BitXor":
        return metaInt(lhs ^ rhs);
      case "Shl":
        return metaInt(lhs << rhs);
      case "Shr":
        return metaInt(lhs >> rhs);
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
   * @param op  - The binary operator.
   * @param lhs - The left operand.
   * @param rhs - The right operand.
   * @returns The resulting `MetaValue`.
   */
  private evalTextBinOp(op: BinaryOp, lhs: string, rhs: string): MetaValue {
    switch (op) {
      case "Add":
        // String concatenation.
        return metaText(lhs + rhs);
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
      case "Sub":
      case "Mul":
      case "Div":
      case "Rem":
      case "AddChecked":
      case "SubChecked":
      case "MulChecked":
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
   * @param op      - The unary operator.
   * @param operand - The operand.
   * @param locals  - The locals array.
   * @returns The resulting `MetaValue`.
   */
  private evalUnaryOp(op: UnaryOp, operand: Operand, locals: MetaValue[]): MetaValue {
    const v: MetaValue = this.evalOperand(operand, locals);
    if (v.kind === "Int") {
      switch (op) {
        case "Neg":
          return metaInt(-v.n);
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
   * is 1-bit, Char is 21-bit, but both are non-negative in Aster).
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
    // Char target: store the codepoint as an integer.
    if (prim === "Char" && v.kind === "Int") {
      const charMask: bigint = 0x1fffffn;
      return metaInt(v.n & charMask);
    }
    // Float target: convert from integer.
    if (prim === "F32" || prim === "F64") {
      if (v.kind === "Int") {
        return { kind: "Int", n: v.n };
      }
    }
    // Default: identity (typechecker guarantees validity).
    return v;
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
        return metaInt(BigInt(Math.trunc(constant.value)));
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
        // emitted C — PROJECT_STATUS_REPORT §4.3).
        const cached: MetaValue | undefined = this.constValueCache.get(constant.defId);
        if (cached !== undefined) {
          return cached;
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
    for (const proj of place.projections) {
      v = this.applyProjection(v, proj, locals);
    }
    return v;
  }

  /**
   * Apply a single projection to a `MetaValue`.
   *
   * @param value    - The base value.
   * @param proj     - The projection.
   * @param locals   - The locals array (for nested index operands).
   * @returns The resulting `MetaValue`.
   */
  private applyProjection(value: MetaValue, proj: Projection, locals: MetaValue[]): MetaValue {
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
            return metaInt(BigInt(value.s.length));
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
      case "Deref":
        // References are first-class in CTFE; deref returns the underlying.
        return value;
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
      case "Downcast":
        // Enum variant downcast: the discriminant is the variant index.
        return value;
      default: {
        const _exhaustive: never = proj;
        void _exhaustive;
        return metaUnit();
      }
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
        // Master Plan §12.4 / Phase 5 item 9: mutate primitive MetaValue
        // wrappers in-place when the destination kind matches, so tight
        // CTFE loops (e.g. `i += 1`) do not allocate a fresh object per
        // store.
        locals[localIdx] = assignMetaValueInPlace(locals[localIdx], value);
      }
      return;
    }
    // Projections: navigate to the parent and replace the indexed slot.
    const localIdx: number = place.local;
    if (localIdx < 0 || localIdx >= locals.length) {
      return;
    }
    let container: MetaValue = locals[localIdx] ?? metaUnit();
    // We walk all but the last projection, then mutate via the last.
    const lastIdx: number = place.projections.length - 1;
    if (lastIdx < 0) {
      return;
    }
    for (let i: number = 0; i < lastIdx; i++) {
      container = this.applyProjection(container, place.projections[i]!, locals);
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
          // Mutate the array slot. We rely on the fact that Array is mutable
          // in JavaScript; the MetaValue items themselves remain immutable.
          container.items[idx] = value;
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
        E0403_META_CALLS_NON_CONST,
        `AST_ARENA_CONSTRUCT: QuoteExpander owner is not wired`,
        callerDefId,
      );
      return metaUnit();
    }
    if (args.length < 2) {
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `AST_ARENA_CONSTRUCT: expected category Int and variant Text`,
        callerDefId,
      );
      return metaUnit();
    }
    const catArg: MetaValue = args[0]!;
    const varArg: MetaValue = args[1]!;
    if (catArg.kind !== "Int" || varArg.kind !== "Text") {
      this.emitError(
        E0403_META_CALLS_NON_CONST,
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
    return this.arenaConstructOwner.executeArenaConstruct(category, variant, fields);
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
  ): Promise<LookupResult<MetaValue>> {
    // The intrinsic name is looked up via the builtin table. We use the
    // DefId to find the name, then dispatch.
    const name: LookupResult<string> = this.lookupIntrinsicName(fnDefId);
    if (!name.ok) {
      return notFound<MetaValue>();
    }
    return this.tryInterceptIntrinsicByName(name.value, args, callerDefId);
  }

  /**
   * Dispatch a named meta intrinsic (§12.1).
   *
   * @param name        - Intrinsic name (e.g. `ast_ident_new`).
   * @param args        - Call arguments.
   * @param callerDefId - Calling function DefId.
   * @returns `LookupResult<MetaValue>` — succeeds with the result, or fails
   *          with `NotFound` when the name is not an intrinsic.
   */
  private async tryInterceptIntrinsicByName(
    name: string,
    args: readonly MetaValue[],
    callerDefId: DefId,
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
            E0403_META_CALLS_NON_CONST,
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
            E0403_META_CALLS_NON_CONST,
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
            E0403_META_CALLS_NON_CONST,
            `type_info: expected TypeHandle, got ${a.kind}`,
            callerDefId,
          );
          return ok<MetaValue, NotFound>(metaUnit());
        }
        const entry: LookupResult<ArenaEntry> = this.derefAst(a.id);
        if (!entry.ok) {
          this.emitError(
            E0403_META_CALLS_NON_CONST,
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
            E0403_META_CALLS_NON_CONST,
            `type_info: reflection provider is not wired`,
            callerDefId,
          );
          return ok<MetaValue, NotFound>(metaUnit());
        }
        if (info === null) {
          this.emitError(
            E0403_META_CALLS_NON_CONST,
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
            E0403_META_CALLS_NON_CONST,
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
        // reinterpret `addr(*self)` as a fat pointer keep working.
        return ok<MetaValue, NotFound>(
          args.length > 0 && args[0] !== undefined ? args[0] : metaUnit(),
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
          return ok<MetaValue, NotFound>(metaInt(BigInt(a.s.length)));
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
        return ok<MetaValue, NotFound>(metaInt(0n));
      }
      // Phase 9 item 4: capability-gated host operations. Always trap when
      // the defining package has not granted the bit (E0401).
      case "env_get":
      case "env_var":
      case "read_env": {
        if (!this.allowReadEnv(callerDefId)) {
          return ok<MetaValue, NotFound>(metaUnit());
        }
        // Capability granted: still no host I/O in this host-safe CTFE —
        // return empty rather than reading process.env (deterministic).
        return ok<MetaValue, NotFound>(metaText(""));
      }
      case "fs_read":
      case "fs_write":
      case "file_read":
      case "file_write": {
        if (!this.allowFilesystem(callerDefId)) {
          return ok<MetaValue, NotFound>(metaUnit());
        }
        return ok<MetaValue, NotFound>(metaUnit());
      }
      case "net_fetch":
      case "http_get":
      case "network_request": {
        if (!this.allowNetwork(callerDefId)) {
          return ok<MetaValue, NotFound>(metaUnit());
        }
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
          E0403_META_CALLS_NON_CONST,
          `CTFE: panic called at compile time`,
          callerDefId,
        );
        return ok<MetaValue, NotFound>(metaUnit());
      case "spawn":
      case "await":
      case "yield_now":
        this.emitError(
          E0403_META_CALLS_NON_CONST,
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
   * Set the intrinsic-name lookup callback.
   *
   * @param provider - The callback.
   */
  public setIntrinsicNameProvider(provider: (defId: DefId) => string | null): void {
    this.intrinsicNameProvider = provider;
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
      return v.s.length > 0;
    }
    if (v.kind === "Array" || v.kind === "AstList") {
      return v.items.length > 0;
    }
    return false;
  }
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
