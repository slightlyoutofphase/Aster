/**
 * @file CExprLowering.ts
 * @module asterc.phase10_codegen_c.cexpr_lowering
 *
 * MIR Operand and Rvalue → C expression lowering
 * (Master Plan §16.3, §17.11, §17.12, §17.16, §17.20).
 *
 * The expression lowering is the leaf-level of the C codegen: it
 * converts each MIR `Operand` and `Rvalue` into a single C expression
 * string. The statement lowering ({@link CStmtLowering}) uses these
 * expressions inside `Assign` statements and other instruction
 * contexts.
 *
 * Per §17.20, when a MIR `Call` instruction's callee has an
 * `@intrinsic("...")` attribute, the expression lowering intercepts
 * the call via the {@link IntrinsicRegistry} and emits the mapped C
 * operator directly. The `@borrowstrip` attribute modifies the
 * arguments before they reach the intrinsic callback (structurally
 * stripping the pointer indirection).
 */

import type {
  Operand,
  Rvalue,
  Constant,
  Place,
  Projection,
  BinaryOp,
  UnaryOp,
  MirFunction,
} from "../mir/MirNodes";
import type { TypeId, TypeInterner, TypeRepr } from "../common/Types";
import { primType } from "../common/Types";
import { ok, err, notFound, type Result, type NotFound, type LookupResult } from "../common/Result";
import type { DefId, SymbolEntry } from "../common/Symbol";
import type { SignatureChecker, Signature } from "../phase5_signature_type/SignatureCheck";
import type { DefTable } from "../phase4_resolve/DefTable";
import { CTypeLayout, sanitizeCIdent } from "./CTypeLayout";
import {
  buildSumArmInjection,
  freshInjectionTempName,
  type SumInjectionSequence,
} from "./SumInjection";
import { IntrinsicRegistry, getSharedIntrinsicRegistry } from "./IntrinsicRegistry";
import {
  CHECKED_ARITH_INTRINSICS,
  checkedArithHelperSuffix,
  isFloatOperandType,
  lowerCheckedArithHelper,
} from "./CheckedArith";
import { F0901_MISSING_CALLEE, type CodegenIceCode, type CodegenIceReporter } from "./CodegenIce";
import { lengthExceedsExactRange } from "../common/LengthGuard";
import {
  mangleLocalName,
  mangleBlockLabel,
  mangleName,
  mangleTypeInfoAccessorName,
  mangleStringLiteralName,
  mangleStaticName,
  mangleTypeName,
} from "./CMangler";

export type ProjectionTypeReason =
  "NotRefOrPtr" | "UnsupportedProjection" | "IndexOutOfRange" | "FieldMissing" | "NotComposite";

/**
 * A callback that resolves a DefId to its enclosing module's namespace
 * path (e.g. `"core.meta.ast"`).
 *
 * The codegen orchestrator ({@link CCodegen}) builds this index at
 * construction time by walking every `ResolvedModule`'s
 * `topLevelDefIds`. The expression lowering uses it to recover the
 * canonical module namespace for a callee's DefId so that the
 * mangled C name matches the prototype emission in
 * `aster_workspace.h`.
 *
 * If the callback returns `undefined` for a given DefId, the lowering
 * falls back to the legacy `modulePathOf` lookup (which uses the
 * parent module's local name, not the full namespace path).
 */
export type NamespaceResolver = (defId: DefId) => string | undefined;

/**
 * A callback that mangles a function's C symbol name, qualifying it
 * with the type name when the function is an `extend`-block static
 * method. The CCodegen installs this callback so the CExprLowering
 * can produce the same mangled name that appears in the workspace
 * header's prototype declarations.
 *
 * @param defId      - The function's DefId.
 * @param modulePath - The function's module namespace path.
 * @param itemName   - The function's source-level name.
 * @returns The mangled C identifier.
 */
export type FunctionNameMangler = (defId: DefId, modulePath: string, itemName: string) => string;

/**
 * Optional resolver that maps a generic call site to its specialized
 * MonoIr mangled C symbol (Master Plan §15.4 / §16 / §19).
 *
 * @param calleeDefId  - Generic function DefId.
 * @param argTypeIds   - Concrete argument types (receiver first).
 * @param resultTypeId - Optional call destination type.
 * @param calleeFnType - Optional `GlobalRef.type` encoding explicit
 *                       generic args from the MIR Call func operand.
 * @returns Mangled specialized symbol, or `NotFound` if no specialization
 *          is available.
 */
export type MonoCalleeResolver = (
  calleeDefId: DefId,
  argTypeIds: readonly TypeId[],
  resultTypeId?: TypeId,
  calleeFnType?: TypeId,
) => LookupResult<string>;

/**
 * Resolves an interface-method call on a concrete, fully-monomorphized
 * receiver to the mangled C symbol of the concrete conform method
 * (Master Plan §15, §17.20).
 *
 * When Phase 9 has fully resolved a
 * call on a concrete receiver, the codegen must emit a direct call
 * (or a correctly-stamped vtable call) to the concrete implementation
 * rather than emitting a residual empty stub. This callback is
 * invoked by {@link CExprLowering.lowerCall} for interface-method
 * callees whose receiver is NOT an existential (`any I`).
 *
 * @param ifaceMethodDefId - The interface method's DefId.
 * @param ifaceDefId      - The interface's DefId (parent module).
 * @param recvTypeId      - The receiver's TypeId (may be Ref/Ptr wrapped).
 * @returns The mangled C symbol of the concrete implementation, or
 *          `NotFound` if no concrete conformance is known.
 */
/**
 * A concretely-resolved interface-method
 * implementation. `intrinsicName` carries the concrete method's
 * `@intrinsic("...")` token when present — an intrinsic conform method
 * (e.g. core.ops.impls' `U64::add` = `@intrinsic("+")`) has NO C body,
 * so the call must be intercepted at the call site, never named as a
 * plain C symbol.
 */
export interface ConcreteMethodImpl {
  readonly cName: string;
  readonly defId: DefId;
  readonly intrinsicName: string | undefined;
}

export type ConcreteMethodResolver = (
  ifaceMethodDefId: DefId,
  ifaceDefId: DefId,
  recvTypeId: TypeId,
) => LookupResult<ConcreteMethodImpl>;

/**
 * Registers a Master Plan §17.7 function-item trampoline and returns
 * its mangled C name (`ret (void* _env, params...)` forwarding to the
 * global `fun`).
 *
 * @param targetFunctionName - Mangled name of the underlying function.
 * @param returnTypeName    - C return type.
 * @param paramTypeNames    - C parameter types (excluding `_env`).
 * @param returnsVoid       - Whether the underlying function is Void.
 * @returns The trampoline's C identifier.
 */
export type FunctionItemTrampolineRegistrar = (
  targetFunctionName: string,
  returnTypeName: string,
  paramTypeNames: readonly string[],
  returnsVoid: boolean,
) => string;

/**
 * Reports an unrecoverable call-resolution failure to the codegen driver.
 *
 * C expression lowering has no ownership of the compilation diagnostic
 * engine, so the driver supplies this callback and prevents tainted C output
 * from being treated as a successful build.
 */
/**
 * Fail-closed ICE reporter for C expression lowering (Master Plan §17).
 *
 * @param code    - The `F09xx` ICE code.
 * @param message - Specific hole description.
 */
export type UnresolvedCalleeReporter = CodegenIceReporter;

/**
 * Diagnostic code for a missing callee / body during C emission
 * (Master Plan §17). Formerly `E0901`; holes after analysis are `fatal`.
 */
export const E0901_UNRESOLVED_CALLEE: string = F0901_MISSING_CALLEE;

/**
 * The result of applying a single projection to a C expression.
 *
 * Carries both the projected C expression text and the projected
 * TypeId (when known), so that subsequent projections in the chain
 * can look up named field names by index.
 */
interface ProjectionResult {
  /** The projected C expression text. */
  readonly expr: string;
  /**
   * The TypeId of the projected expression, or `undefined` when the
   * type cannot be determined (e.g. for `Index` / `Subslice` /
   * `Downcast` projections, or when the base type was unknown).
   */
  readonly projectedType: TypeId | undefined;
}

/**
 * Reason why a field-name or field-type lookup by index declined to
 * produce a value.
 *
 * Used as the `Err` payload of {@link Result} returns from
 * {@link CExprLowering.lookupFieldNameByIndex} and
 * {@link CExprLowering.lookupFieldTypeByIndex}. The caller treats any
 * error as "fall back to the positional `._index` access".
 */
type FieldLookupReason = "TypeUnknown" | "NotComposite" | "IndexOutOfRange" | "FieldMissing";

/**
 * The MIR Operand/Rvalue → C expression lowering.
 *
 * Constructed once per function being lowered. The lowering maintains
 * a per-function intrinsic registry reference, a per-function local
 * name table (mapping `LocalId` → source name), and the MIR function
 * being lowered (for callee resolution).
 */
export class CExprLowering {
  /** The type layout computer. */
  private readonly layout: CTypeLayout;
  /** The signature checker. */
  private readonly checker: SignatureChecker;
  /** The DefTable. */
  private readonly defTable: DefTable;
  /** The intrinsic registry. */
  private readonly intrinsics: IntrinsicRegistry;
  /** The MIR function being lowered (for callee resolution). */
  private readonly mirFunc: MirFunction;
  /** The per-function local name table (LocalId → source name). */
  private readonly localNames: Map<number, string> = new Map();
  /**
   * The per-function global-alias table (LocalId → static DefId),
   * shared from {@link CStmtLowering}. When a `Place` references a
   * local in this map, {@link lowerPlace} emits the raw mangled
   * global symbol (computed via {@link #namespaceResolver} +
   * {@link mangleStaticName}) instead of the usual `_l{index}` local
   * name. This is how `StaticGlobal = value` assignments reach the
   * file-scope global (Spec §17.18).
   */
  private globalDefIds: Map<number, DefId> = new Map();
  /**
   * Memoized mangled C symbols for global-alias locals (LocalId →
   * mangled static symbol). Populated lazily by {@link lowerPlace}
   * on first reference to a global-alias local, so the module-path
   * resolution and mangling run at most once per alias per function.
   */
  private readonly globalSymbolCache: Map<number, string> = new Map();
  /** The string-literal pool (deduplicated by value). */
  private readonly stringLiterals: string[] = [];
  /** The string-literal dedup map (value → index). */
  private readonly stringLiteralIndex: Map<string, number> = new Map();
  /**
   * The TU-wide shared literal pool (codegen improvement review Finding
   * 9 item 2), or `null` for legacy per-function pooling.
   */
  private readonly sharedLiterals: WorkspaceLiteralPool | null;
  /**
   * Parallel to {@link #stringLiterals}: the shared-pool symbol for each
   * interned literal, or `null` when no shared pool is installed.
   */
  private readonly sharedLiteralSymbols: (string | null)[] = [];
  /**
   * The namespace resolver callback. Used to recover a callee's
   * canonical module namespace so the mangled C name matches the
   * prototype emission in `aster_workspace.h`.
   */
  private readonly namespaceResolver: NamespaceResolver;
  /**
   * An optional callback that mangles a function's C symbol name,
   * qualifying it with the type name when the function is an
   * `extend`-block static method. If not provided, the lowering
   * falls back to the unqualified `mangleName` call.
   */
  private readonly functionNameMangler: FunctionNameMangler | null;
  /**
   * The type interner. Used to inspect TypeReprs for BinOp/UnaryOp/Cast
   * result types when recovering from `Error`-typed locals.
   */
  private readonly interner: TypeInterner;
  /**
   * The set of callee DefIds that were resolved as synthesized
   * `Type::info()` accessor calls (Spec §17.3) by the CfgBuilder.
   * Each entry is a struct/enum/union DefId whose signature carries
   * `@derive(RuntimeInfo)`. When {@link lowerCall} encounters a
   * callee DefId in this set, it emits a call to the synthesized
   * `<mangled>__type_info()` function (defined by
   * {@link CCodegen.emitTypeInfoVtables}) instead of attempting
   * normal function-symbol resolution (which would fail because the
   * callee DefId refers to a type, not a function).
   */
  private readonly typeInfoAccessorCallees: ReadonlySet<DefId>;
  /** Reports a direct call which has neither a DefId nor a function-pointer type. */
  private readonly reportUnresolvedCallee: UnresolvedCalleeReporter | null;
  /**
   * Resolves generic call sites to specialized MonoIr mangled names
   * (Master Plan §16).
   */
  private readonly monoCalleeResolver: MonoCalleeResolver | null;
  /**
   * Resolves interface-method calls on concrete receivers to the
   * concrete conform method's mangled C symbol (§15 / §17.20).
   * When `null`, non-existential interface-method calls fall through
   * to the residual stub path.
   */
  private readonly concreteMethodResolver: ConcreteMethodResolver | null;
  /**
   * Registers function-item trampolines (Master Plan §17.7). When
   * `null`, a function GlobalRef lowers to the bare mangled symbol.
   */
  private functionItemTrampolineRegistrar: FunctionItemTrampolineRegistrar | null = null;
  /**
   * CTFE literal for a `const` item, used when a `GlobalRef` would
   * otherwise name a symbol with internal linkage. `null` means the
   * use site emits the mangled symbol.
   */
  private constLiteralResolver: ((defId: DefId) => string | null) | null = null;
  /**
   * Interface-method DefIds invoked on non-existential receivers (Tier
   * 2/3 TypeVar / bound calls). CCodegen emits linkable stubs for these
   * symbols so translation units compile before monomorphization
   * rewrites them to concrete conform methods.
   */
  private readonly boundInterfaceCallees: Set<DefId> = new Set();
  /**
   * The per-function local-type table (LocalId → TypeId), shared with
   * the {@link CStmtLowering}. Used by {@link lowerBinOp} to recover
   * a concrete type for operands whose own declared type is `Error`.
   */
  private localTypes: Map<number, TypeId> = new Map();
  /**
   * Variant-injection form: pre-statement lines queued by
   * expression-position §6.4 injections (aggregate-literal fields) during
   * {@link lowerRvalue}. The statement lowering drains the buffer and
   * emits the lines before the consuming statement.
   */
  private pendingInjectionLines: string[] = [];
  /**
   * Shared injection-temp counter (variant-injection form). The
   * CExprLowering instance is shared with CStmtLowering, so ONE counter
   * serves every injection site in the function — temp names can never
   * collide across statement- and expression-position sequences.
   */
  private readonly injectionTempCounter: { next: number } = { next: 0 };
  /**
   * The set of injection temp names minted by {@link freshInjectionTemp}
   * for this function. The statement lowering's composite-assignment
   * guards consult {@link isInjectionTemp} so a mandated-sequence temp
   * (a fully-built composite value) is never mistaken for a scalar.
   */
  private readonly injectedTemps: Set<string> = new Set<string>();

  /**
   * Per-function env-mapping table for closure-body locals (Master
   * Plan §17.7). When a {@link Place} refers to a local in this map,
   * {@link lowerPlace} emits `<envVarName>-><fieldName>` (a field of
   * the closure's env struct) instead of the usual `_l{index}` local
   * name.
   *
   * Populated by {@link setEnvMapping} when the CStmtLowering
   * initializes the closure-body lowering context.
   */
  private readonly envMappings: Map<
    number,
    { readonly envVarName: string; readonly fieldName: string; readonly byReference: boolean }
  > = new Map();
  /**
   * When true, intrinsic `await` / `spawn` lower for a
   * poll function (Master Plan §17.13) rather than a synchronous body.
   */
  private asyncPollMode: boolean = false;

  /**
   * Interface-method DefIds that need stub definitions in this TU.
   *
   * @returns Read-only view of {@link boundInterfaceCallees}.
   */
  public getBoundInterfaceCallees(): ReadonlySet<DefId> {
    return this.boundInterfaceCallees;
  }

  /**
   * Construct an expression lowering.
   *
   * @param interner         - The type interner.
   * @param layout           - The type layout computer.
   * @param checker          - The signature checker.
   * @param defTable         - The DefTable.
   * @param mirFunc          - The MIR function being lowered.
   * @param namespaceResolver - Callback that resolves a DefId to its
   *                             enclosing module's namespace. If the
   *                             callback returns `undefined` for a given
   *                             DefId, the lowering falls back to the
   *                             `modulePathOf` lookup.
   * @param functionNameMangler - Optional callback that overrides the
   *                             default function-name mangling. Used by
   *                             the test runner to remap symbol names
   *                             for stub-replacement.
   * @param typeInfoAccessorCallees - The set of callee DefIds that were
   *                             resolved as synthesized `Type::info()`
   *                             accessor calls (Spec §17.3) by the
   *                             CfgBuilder. Defaults to an empty set
   *                             when not provided (e.g. for unit-test
   *                             expression lowerings that don't involve
   *                             TypeInfo accessor calls).
   * @param reportUnresolvedCallee - Receives unresolved direct-call failures.
   * @param monoCalleeResolver - Optional MonoIr specialized-callee resolver.
   * @param concreteMethodResolver - Optional resolver for interface-method
   *                             calls on concrete receivers.
   */
  public constructor(
    interner: TypeInterner,
    layout: CTypeLayout,
    checker: SignatureChecker,
    defTable: DefTable,
    mirFunc: MirFunction,
    namespaceResolver: NamespaceResolver = () => undefined,
    functionNameMangler: FunctionNameMangler | null = null,
    typeInfoAccessorCallees: ReadonlySet<DefId> = new Set<DefId>(),
    reportUnresolvedCallee: UnresolvedCalleeReporter | null = null,
    monoCalleeResolver: MonoCalleeResolver | null = null,
    concreteMethodResolver: ConcreteMethodResolver | null = null,
    sharedLiterals: WorkspaceLiteralPool | null = null,
  ) {
    this.interner = interner;
    this.layout = layout;
    this.checker = checker;
    this.defTable = defTable;
    this.mirFunc = mirFunc;
    this.intrinsics = getSharedIntrinsicRegistry();
    this.namespaceResolver = namespaceResolver;
    this.functionNameMangler = functionNameMangler;
    this.typeInfoAccessorCallees = typeInfoAccessorCallees;
    this.reportUnresolvedCallee = reportUnresolvedCallee;
    this.monoCalleeResolver = monoCalleeResolver;
    this.concreteMethodResolver = concreteMethodResolver;
    this.sharedLiterals = sharedLiterals;
  }

  /**
   * Install the function-item trampoline registrar (Master Plan §17.7).
   *
   * @param registrar - Callback that registers a trampoline and returns
   *                    its C name, or `null` to disable wrapping.
   */
  public setFunctionItemTrampolineRegistrar(
    registrar: FunctionItemTrampolineRegistrar | null,
  ): void {
    this.functionItemTrampolineRegistrar = registrar;
  }

  /**
   * Install the resolver that turns a `const` GlobalRef into its CTFE
   * literal (Master Plan §17.18).
   *
   * A private `const` has C internal linkage. An `@inline` body copied
   * into another translation unit still names that const; emitting the
   * literal keeps the use site from depending on a symbol the header
   * does not declare.
   *
   * @param resolver - Callback from DefId to a C literal, or `null`.
   */
  public setConstLiteralResolver(resolver: ((defId: DefId) => string | null) | null): void {
    this.constLiteralResolver = resolver;
  }

  /**
   * Enable poll-function lowering for async intrinsics (Master Plan §17.13).
   *
   * @param enabled - `true` when emitting a coroutine `poll` body.
   */
  public setAsyncPollMode(enabled: boolean): void {
    this.asyncPollMode = enabled;
  }

  /**
   * Whether `typeId` is `Task[T]` (intrinsic or `struct Task`).
   *
   * @param typeId - Candidate type.
   * @returns `true` iff the type is a Task handle.
   */
  public isTaskTypeId(typeId: TypeId): boolean {
    const repr: TypeRepr = this.interner.resolve(typeId);
    if (repr.kind === "Task") {
      return true;
    }
    if (repr.kind === "Struct" || repr.kind === "Opaque") {
      const entry = this.defTable.lookup(repr.defId);
      return entry !== undefined && entry.name === "Task";
    }
    return false;
  }

  /**
   * Whether `typeId` is the `@repr(C)` `core::Waker` struct whose layout
   * Spec §13.2 / Master Plan §17.13 mandate to be identical to the
   * executor's `aster_waker_t` (aster_executor.h). Only this pair — and
   * no other struct type — may cross an `extern "C"` boundary through the
   * common-initial-sequence reinterpretation emitted by the extern-call
   * lowering.
   *
   * @param typeId - Candidate type.
   * @returns `true` iff the type is the executor-mirrored Waker struct.
   */
  private isCoreWakerTypeId(typeId: TypeId): boolean {
    const repr: TypeRepr = this.interner.resolve(typeId);
    if (repr.kind !== "Struct" && repr.kind !== "Opaque") {
      return false;
    }
    const entry: SymbolEntry | undefined = this.defTable.lookup(repr.defId);
    return (
      entry !== undefined && entry.name === "Waker" && this.modulePathOf(repr.defId) === "core"
    );
  }

  /**
   * Report a fatal Phase 10 ICE. Statement lowering uses this so a
   * dropped value or type-mismatch hole cannot continue as `{0}`/`NULL`.
   *
   * @param code    - The `F09xx` code.
   * @param message - Specific hole description.
   */
  public reportIce(code: CodegenIceCode, message: string): void {
    this.reportUnresolvedCallee?.(code, message);
  }

  /**
   * Drain the pending §6.4 injection pre-statement lines queued during
   * the last expression lowering (variant-injection form).
   *
   * The statement lowering calls this AFTER lowering an rvalue and BEFORE
   * emitting the consuming statement, so the mandated memset+tag+copy
   * sequences execute in the same block, ahead of the value's use.
   *
   * @returns The queued lines in queue order (possibly empty).
   */
  public drainPendingInjectionLines(): readonly string[] {
    if (this.pendingInjectionLines.length === 0) {
      return [];
    }
    const lines: string[] = this.pendingInjectionLines;
    this.pendingInjectionLines = [];
    return lines;
  }

  /**
   * Reserve a fresh compiler-reserved temp identifier for a §6.4
   * injection sequence (shared counter — see `injectionTempCounter`).
   * The minted name is recorded as an injection temp so the statement
   * lowering's braceness guards classify it as a composite value.
   *
   * @returns A unique `_aster_inj_N` identifier.
   */
  public freshInjectionTemp(): string {
    const name: string = freshInjectionTempName(this.injectionTempCounter);
    this.injectedTemps.add(name);
    return name;
  }

  /**
   * Whether `name` is an injection-sequence temp minted by
   * {@link freshInjectionTemp} — i.e. a fully-built tagged composite
   * value (Master Plan §17.4 memset+tag+copy sequence), never a scalar.
   *
   * @param name - Candidate C expression (usually a whole lowered value).
   * @returns `true` when the expression IS an injection temp.
   */
  public isInjectionTemp(name: string): boolean {
    return this.injectedTemps.has(name);
  }

  /**
   * Share the per-function local-type table with the statement lowering.
   *
   * The statement lowering populates this map from the MIR locals and
   * refines `Error`-typed entries using rvalue types. The expression
   * lowering consults it to recover concrete types for operands whose
   * own declared type is `Error`.
   *
   * @param localTypes - The shared local-type table.
   */
  public setLocalTypeMap(localTypes: Map<number, TypeId>): void {
    this.localTypes = localTypes;
  }

  /**
   * Save the current expression-lowering state (localTypes + envMappings)
   * so a nested closure-body lowering can use a fresh state and restore
   * the enclosing function's state afterward. Without this, the closure
   * body's lowerBody call overwrites the shared expr's localTypes with
   * the closure body's locals, causing subsequent enclosing-function
   * Place references to resolve to undefined types (Master Plan §17.7).
   *
   * @returns An opaque state handle to pass to {@link restoreExprState}.
   */
  public saveExprState(): {
    localTypes: Map<number, TypeId>;
    envMappings: Map<
      number,
      { readonly envVarName: string; readonly fieldName: string; readonly byReference: boolean }
    >;
  } {
    return {
      localTypes: this.localTypes,
      envMappings: new Map(this.envMappings),
    };
  }

  /**
   * Restore the expression-lowering state saved by {@link saveExprState}.
   *
   * @param state - The state handle from {@link saveExprState}.
   */
  public restoreExprState(state: {
    localTypes: Map<number, TypeId>;
    envMappings: Map<
      number,
      { readonly envVarName: string; readonly fieldName: string; readonly byReference: boolean }
    >;
  }): void {
    this.localTypes = state.localTypes;
    this.envMappings.clear();
    for (const [k, v] of state.envMappings) {
      this.envMappings.set(k, v);
    }
  }

  /**
   * Register an env-mapping for a closure-body local (Master Plan
   * §17.7).
   *
   * When the CStmtLowering initializes the closure-body lowering
   * context, it calls this for each env-mapped local in the body's
   * locals[] array. Subsequent {@link lowerPlace} calls for that
   * local emit `<envVarName>-><fieldName>` instead of the usual
   * `_l{index}` local name.
   *
   * @param localId    - The closure-body local id (env-mapped).
   * @param envMapping - The env-mapping descriptor.
   */
  public setEnvMapping(
    localId: number,
    envMapping: {
      readonly envVarName: string;
      readonly fieldName: string;
      readonly byReference: boolean;
    },
  ): void {
    this.envMappings.set(localId, envMapping);
  }

  /**
   * Remove any env-mapping registered for a local id.
   *
   * Nested-body lowerings (closure bodies inside async poll bodies)
   * reuse the shared `envMappings` table, and MIR local ids from
   * different bodies numerically overlap. A stale `_f->_lN` mapping
   * registered by an enclosing poll body would otherwise leak into the
   * closure's exec function (whose locals are plain stack locals),
   * producing C that references an undeclared `_f`. The nested body
   * lowering clears the mapping for every local it does NOT itself
   * env-map.
   *
   * @param localId - The local id whose mapping must be dropped.
   */
  public clearEnvMapping(localId: number): void {
    this.envMappings.delete(localId);
  }

  /**
   * Install the per-function global-alias table (LocalId → static DefId).
   *
   * Shared by {@link CStmtLowering.lowerBody} so the expression lowering
   * can recognize synthetic locals that alias a top-level `var static`
   * (Spec §17.18). For any `Place` referencing such a local,
   * {@link lowerPlace} emits the raw mangled global symbol instead of
   * the usual `_l{index}` local name, producing a direct store/load
   * against the file-scope global (e.g. `_aster_pkg__RNG_SEEDED = 1;`).
   *
   * @param globalDefIds - The shared global-alias table.
   */
  public setGlobalDefIdMap(globalDefIds: Map<number, DefId>): void {
    this.globalDefIds = globalDefIds;
  }

  /**
   * Set the source name for a single local.
   *
   * @param localId - The local's MIR ID.
   * @param name    - The source name (or `null` for compiler-generated
   *                  temporaries).
   */
  public setLocalName(localId: number, name: string | null): void {
    if (name !== null) {
      this.localNames.set(localId, name);
    }
  }

  /**
   * Lower a single MIR `Operand` to a C expression string.
   *
   * @param operand - The operand to lower.
   * @returns The C expression text.
   */
  public lowerOperand(operand: Operand): string {
    switch (operand.kind) {
      case "Use":
        return this.lowerPlace(operand.place);
      case "Const":
        return this.lowerConstant(operand.value);
    }
  }

  /**
   * Lower a single MIR `Constant` to a C expression string.
   */
  public lowerConstant(c: Constant): string {
    switch (c.kind) {
      case "Int":
        return this.lowerIntConstant(c.value, c.type);
      case "Float":
        return this.lowerFloatConstant(c.value, c.type);
      case "Bool":
        return c.value ? "1" : "0";
      case "Char":
        return `${c.value}u`;
      case "Null":
        return "NULL";
      case "Str":
        return this.lowerStringConstant(c.value);
      case "Bytes":
        return this.lowerBytesConstant(c.value);
      case "GlobalRef": {
        // A `GlobalRef` constant references a top-level `const`,
        // `static`, or function item by its DefId. Emit the mangled C
        // symbol so generated C references the definition directly.
        const entry: SymbolEntry | undefined = this.defTable.lookup(c.defId);
        if (entry === undefined) {
          // A GlobalRef whose DefId is absent from the DefTable reached
          // codegen. Emitting a zero constant instead would be silently
          // wrong output, so this is a fatal Phase 10 ICE (Master Plan
          // §6.3): the translation unit is discarded and compilation
          // fails. The zero marker is still returned so dry-run prescan
          // passes (which carry no ICE reporter) remain side-effect
          // free; the real emission pass always aborts via the reporter.
          this.reportIce(
            "F0901",
            `GlobalRef DefId ${c.defId as number} is absent from the DefTable at C codegen`,
          );
          return `((/* unknown GlobalRef DefId ${c.defId} */) 0)`;
        }
        const modulePath: string = this.modulePathOf(c.defId);
        // Spec §11.5 (type-as-value): a GlobalRef whose DefId denotes a
        // nominal TYPE (a `type T` meta-call argument / `size_of(T)`
        // type operand lowered by the CfgBuilder) references the type
        // itself, not a runtime symbol. Emit the mangled C typedef name
        // so C-level consumers (`sizeof(...)` / `_Alignof(...)` in the
        // IntrinsicRegistry) receive a valid type operand.
        const isTypeEntry: boolean =
          entry.kind === "struct" ||
          entry.kind === "enum" ||
          entry.kind === "union" ||
          entry.kind === "interface" ||
          entry.kind === "typeAlias" ||
          entry.kind === "opaqueType";
        if (isTypeEntry) {
          return mangleTypeName(modulePath, entry.name);
        }
        // `const` items are values, not addresses (Master Plan §17.18).
        // Substitute the CTFE literal so a private const referenced from
        // an inlined body does not require a cross-TU declaration.
        if (entry.kind === "constant" && this.constLiteralResolver !== null) {
          const literal: string | null = this.constLiteralResolver(c.defId);
          if (literal !== null) {
            return literal;
          }
        }
        const mangled: string =
          this.functionNameMangler !== null
            ? this.functionNameMangler(c.defId, modulePath, entry.name)
            : mangleName({
                modulePath,
                itemName: entry.name,
                typeArgFingerprints: [],
                witnessShort: null,
              });
        const fnRepr: TypeRepr = this.interner.resolve(c.type);
        if (
          entry.kind === "function" &&
          fnRepr.kind === "Fn" &&
          this.functionItemTrampolineRegistrar !== null
        ) {
          const sig: Signature = this.checker.signatureOf(c.defId);
          const returnsVoid: boolean = sig.returnType === null || sig.returnType.kind === "Void";
          const returnTypeName: string = returnsVoid
            ? "void"
            : this.layout.layoutOf(this.interner.intern(sig.returnType!)).cTypeName;
          const paramTypeNames: string[] = sig.params.map((p) => {
            const rec = this.layout.layoutOf(this.interner.intern(p.ty));
            return rec.cTypeName === "aster_void_t" ? "void" : rec.cTypeName;
          });
          const trampolineName: string = this.functionItemTrampolineRegistrar(
            mangled,
            returnTypeName,
            paramTypeNames,
            returnsVoid,
          );
          const fnLayout = this.layout.layoutOf(c.type);
          return `((${fnLayout.cTypeName}){ ._fn = ${trampolineName}, ._env = NULL })`;
        }
        return mangled;
      }
    }
  }

  /**
   * Mangled C symbol of a function-item `GlobalRef`, with no §17.7
   * trampoline wrap. Used when the destination is a `@repr(C)`
   * function-pointer field (`Waker.wake_fn`, `TaskVTable.poll`, …).
   *
   * @param defId - Function DefId.
   * @returns The mangled C identifier. Reports a fatal `F0901` ICE when
   *   the DefId is absent from the DefTable.
   */
  private lowerFunctionItemCSymbol(defId: DefId): string {
    const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
    if (entry === undefined) {
      // Same hole class as the GlobalRef constant branch: an absent
      // DefId at codegen is an internal inconsistency, so report the
      // fatal ICE instead of silently emitting a zero-initialized
      // function pointer (Master Plan §6.3).
      this.reportIce(
        "F0901",
        `function-item DefId ${defId as number} is absent from the DefTable at C codegen`,
      );
      return `((/* unknown GlobalRef DefId ${defId as number} */) 0)`;
    }
    const modulePath: string = this.modulePathOf(defId);
    if (this.functionNameMangler !== null) {
      return this.functionNameMangler(defId, modulePath, entry.name);
    }
    return mangleName({
      modulePath,
      itemName: entry.name,
      typeArgFingerprints: [],
      witnessShort: null,
    });
  }

  /**
   * Mangled C symbol name for a top-level const/static item DefId.
   *
   * This is the name the const/static definition emitter
   * (`emitModuleConstStaticDefinitions`) and the `GlobalRef` constant
   * operand lowering both use, so an emitted `&(_aster_pkg__NAME)`
   * address-of expression resolves to the same object the value read
   * does. Used by the statement lowering's const use-site
   * materialization elision.
   *
   * @param defId - The const/static DefId.
   * @returns `ok` with the mangled symbol, or `err` (NotFound) when the
   *          DefId is absent from the DefTable (the caller keeps its
   *          fallback lowering).
   */
  public globalItemSymbolName(defId: DefId): LookupResult<string> {
    const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
    if (entry === undefined) {
      return notFound<string>();
    }
    const modulePath: string = this.modulePathOf(defId);
    if (this.functionNameMangler !== null) {
      return ok<string, NotFound>(this.functionNameMangler(defId, modulePath, entry.name));
    }
    return ok<string, NotFound>(
      mangleName({
        modulePath,
        itemName: entry.name,
        typeArgFingerprints: [],
        witnessShort: null,
      }),
    );
  }

  /**
   * Whether `place` names a `@repr(C)` function-typed field (C function
   * pointer, not a §17.7 closure struct).
   *
   * @param place - Callee place of an indirect Call.
   * @returns `true` when the last projection is a C ABI fn field.
   */
  private placeIsCAbiFunctionPointer(place: Place): boolean {
    if (place.projections.length === 0) {
      return false;
    }
    const last: Projection = place.projections[place.projections.length - 1]!;
    if (last.kind !== "Field") {
      return false;
    }
    const baseType: TypeId | undefined = this.localTypes.get(place.local);
    if (baseType === undefined) {
      return false;
    }
    const ownerType: TypeId = this.projectTypeThroughProjections(
      baseType,
      place.projections.slice(0, -1),
    );
    return this.layout.isReprCFunctionPointerField(ownerType, last.index);
  }

  /**
   * Lower an integer constant.
   *
   * Per §17.1, untyped integer literals default to `I64`. The C
   * literal is suffixed with `LL` for 64-bit types and `U` for
   * unsigned types.
   */
  private lowerIntConstant(value: bigint, type: TypeId): string {
    const record = this.layout.layoutOf(type);
    const cTypeName: string = record.cTypeName;
    // When the constant's type is a pointer (e.g. `String_t*`
    // from a Cast of 0 to a struct pointer), emit `0` (not a typed cast)
    // so comparison code can cast it to the correct comparison type. A
    // pointer-typed `0` is NULL; emitting `((String_t*)0)` would cause
    // GCC -Wpointer-integer-comparison when compared with a size_t.
    const isPointer: boolean = cTypeName.endsWith("*") || cTypeName === "void*";
    if (isPointer) {
      return `${value.toString()}`;
    }
    if (cTypeName === "aster_I128_t" || cTypeName === "aster_U128_t") {
      const absVal = value < 0n ? -value : value;
      const lo = absVal & 0xffffffffffffffffn;
      const hi = absVal >> 64n;
      const loHex = `0x${lo.toString(16)}ULL`;
      const hiHex = `0x${hi.toString(16)}ULL`;
      const expr = `(((${cTypeName})${hiHex} << 64) | (${cTypeName})${loHex})`;
      return value < 0n ? `(-(${expr}))` : expr;
    }
    const isUnsigned: boolean = cTypeName.startsWith("uint") || cTypeName === "size_t";
    const suffix: string = isUnsigned ? "U" : "";
    if (cTypeName === "int8_t" || cTypeName === "int16_t" || cTypeName === "int32_t") {
      return `(${cTypeName})${value.toString()}${suffix}`;
    }
    if (cTypeName === "int64_t" || cTypeName === "uint64_t") {
      return `(${cTypeName})${value.toString()}${suffix}LL`;
    }
    return `${value.toString()}${suffix}`;
  }

  /**
   * Lower a floating-point constant.
   */
  private lowerFloatConstant(value: number, type: TypeId): string {
    const record = this.layout.layoutOf(type);
    const cTypeName: string = record.cTypeName;
    const strVal = Number.isInteger(value) ? `${value}.0` : `${value}`;
    if (cTypeName === "float") {
      return `${strVal}f`;
    }
    return `${strVal}`;
  }

  /**
   * Lower a string constant.
   *
   * Per §17.2, string literals compile to `static const char[]`
   * arrays in `.rodata` (NUL-terminated). The lowered expression is the
   * address of the array, typed as `const char*` (not `uint8_t*`). This
   * makes the literal directly usable with `printf`/`puts`/`fprintf`
   * without triggering GCC's `-Wformat` or `-Wpointer-type` warnings.
   *
   * The literal's symbol name is prefixed with the function's mangled
   * name to avoid symbol collisions across functions in the same
   * translation unit.
   */
  private lowerStringConstant(value: string): string {
    const index: number = this.internStringLiteral(value);
    return `(const char*)${this.stringLiteralSymbol(index)}`;
  }

  /**
   * Lower a byte-string constant.
   *
   * Byte strings (`Bytes`) are NOT NUL-terminated and may contain
   * arbitrary bytes including embedded NULs and bytes ≥ 0x80. The byte
   * sequence is escaped BYTE-EXACTLY (`escapeCStringBytes`) — never
   * round-tripped through a latin1 string and the UTF-8 text escaper,
   * which would expand every byte ≥ 0x80 into two UTF-8 bytes and
   * silently corrupt the `.rodata` contents. It is pooled like any
   * literal (deduplicated by its escaped C form) and the lowered
   * expression is the array address cast to `uint8_t*`.
   */
  private lowerBytesConstant(value: Uint8Array): string {
    const index: number = this.internEscapedLiteral(escapeCStringBytes(value));
    return `(uint8_t*)${this.stringLiteralSymbol(index)}`;
  }

  /**
   * §19-mangled symbol for a pooled string literal in this function.
   *
   * When a translation-unit-wide {@link WorkspaceLiteralPool} is
   * installed, the symbol
   * is the pool's content-deduplicated one, so identical literal text
   * across every function in the TU resolves to a single definition.
   *
   * @param index - Literal pool index.
   * @returns Mangled C identifier.
   */
  private stringLiteralSymbol(index: number): string {
    const shared: string | null | undefined = this.sharedLiteralSymbols[index];
    if (typeof shared === "string") {
      return shared;
    }
    const funcKey: string = `f${this.mirFunc.defId as number}`;
    const modulePath: string = this.namespaceResolver(this.mirFunc.defId) ?? "_";
    return mangleStringLiteralName(modulePath, funcKey, index);
  }

  /**
   * Intern a string literal into the per-function literal pool.
   *
   * When a TU-wide {@link WorkspaceLiteralPool} is installed, the
   * content is additionally registered there (deduplicated by content
   * across every function in the translation unit) and the shared
   * symbol is recorded for {@link stringLiteralSymbol}.
   *
   * @param value - The literal text.
   * @returns The literal's index in the pool.
   */
  public internStringLiteral(value: string): number {
    return this.internEscapedLiteral(escapeCStringLiteral(value));
  }

  /**
   * Intern an ALREADY-ESCAPED C string-literal body into the per-function
   * literal pool.
   *
   * The pool stores escaped forms (not source text): the escaped C literal
   * is a byte-exact, injective key, so text literals and raw byte-string
   * literals dedup correctly (identical byte content ⟺ identical escaped
   * form ⟺ one shared `.rodata` array) while byte sequences ≥ 0x80 can
   * never be widened by a text-encoding step.
   *
   * @param escaped - The escaped C string-literal body, including quotes.
   * @returns The literal's index in the pool.
   */
  private internEscapedLiteral(escaped: string): number {
    const existing: number | undefined = this.stringLiteralIndex.get(escaped);
    if (existing !== undefined) {
      return existing;
    }
    const index: number = this.stringLiterals.length;
    this.stringLiterals.push(escaped);
    this.stringLiteralIndex.set(escaped, index);
    if (this.sharedLiterals !== null) {
      this.sharedLiteralSymbols.push(this.sharedLiterals.internEscaped(escaped));
    } else {
      this.sharedLiteralSymbols.push(null);
    }
    return index;
  }

  /**
   * Lower a single MIR `Place` to a C lvalue expression string.
   *
   * Per §14.1, a `Place` is a base local optionally suffixed with
   * projections (field access, deref, index).
   */
  /**
   * Lower a `Place` (base local + projections) to a C expression.
   *
   * Per §14.1, a `Place` is a base local optionally suffixed with
   * projections (field access, deref, index).
   *
   * When the base local's declared type is Error-poison, field
   * projections cannot be expressed as C. That is `fatal` `F0906`.
   *
   * @param p - The place to lower.
   * @returns The C expression text.
   */
  public lowerPlace(p: Place): string {
    const localIdNum: number = p.local;
    // Master Plan §17.7: if this local is an env-mapped closure-body
    // capture, emit `<envVarName>-><fieldName>` (a field of the
    // closure's env struct) instead of the usual `_l{index}` local
    // name. The local has no C storage. A by-reference env field is
    // a pointer; one dereference yields the captured value. The MIR
    // place does not add a second `Deref` for that pointer.
    const envMapping = this.envMappings.get(localIdNum);
    if (envMapping !== undefined) {
      // For byReference captures, the env field is a POINTER (`T* _cap_<name>`)
      // but the local's type is the pointee `T`. Dereference the pointer
      // so reads/writes go through to the captured variable. For byValue
      // (move) captures, the env field holds the value directly.
      const fieldExpr: string = `${envMapping.envVarName}->${envMapping.fieldName}`;
      let expr: string = envMapping.byReference ? `(*${fieldExpr})` : fieldExpr;
      let currentType: TypeId | undefined = this.localTypes.get(localIdNum);
      for (const proj of p.projections) {
        const result: ProjectionResult = this.applyProjectionTyped(expr, proj, currentType);
        expr = result.expr;
        currentType = result.projectedType;
      }
      return expr;
    }
    // Spec §17.18: if this local is a synthetic alias for a top-level
    // `var static` global, emit the raw mangled global symbol instead
    // of the usual `_l{index}` local name. This makes
    // `StaticGlobal = value` assignments (and reads of the same global
    // via its alias local) produce direct C references to the
    // file-scope global (e.g. `_aster_pkg__RNG_SEEDED`). The symbol is
    // computed once per local and memoized in {@link #globalSymbolCache}
    // so repeated references don't re-resolve the module path.
    const globalDefId: DefId | undefined = this.globalDefIds.get(localIdNum);
    // The global-alias base name feeds the same projection
    // walk the normal-local path uses below. A field path rooted at a
    // const/static (`P.a`, `S.field = x`) lowers to
    // `_aster_pkg__P.a` / `_aster_pkg__S.field` — a direct C access on
    // the global's storage object. The previous early return rendered
    // only the bare global symbol and discarded every projection, so a
    // projected alias produced an invalid composite cast at C level.
    let baseName: string;
    if (globalDefId !== undefined) {
      const cached: string | undefined = this.globalSymbolCache.get(localIdNum);
      if (cached !== undefined) {
        baseName = cached;
      } else {
        const modulePath: string = this.modulePathOf(globalDefId);
        const entry: SymbolEntry | undefined = this.defTable.lookup(globalDefId);
        const staticName: string =
          entry !== undefined
            ? entry.name
            : `_aster_${modulePath.split(/\.|::/).join("__")}__static`;
        const mangled: string = mangleStaticName(modulePath, staticName);
        this.globalSymbolCache.set(localIdNum, mangled);
        baseName = mangled;
      }
    } else {
      baseName = mangleLocalName(localIdNum, this.localNames.get(localIdNum) ?? null);
    }
    // Error-typed locals with projections cannot be expressed as C
    // (Master Plan §6.3 / F0906).
    if (p.projections.length > 0) {
      const baseType: TypeId | undefined = this.localTypes.get(localIdNum);
      if (baseType !== undefined) {
        const baseRepr: TypeRepr = this.interner.resolve(baseType);
        if (baseRepr.kind === "Error") {
          this.reportIce("F0906", `field projection on Error-typed local _l${localIdNum}`);
          return "";
        }
      }
    }
    // Track the current type as we apply projections, so that Field
    // projections can look up the actual field name from the type's
    // signature (named-field structs use `.fieldname`, not `._index`).
    // The base type comes from the shared `localTypes` map; each
    // projection updates the current type to the projected field's
    // type (or `undefined` if unknown — in which case we fall back to
    // the positional `._index` access).
    let currentType: TypeId | undefined = this.localTypes.get(localIdNum);
    let expr: string = baseName;
    for (const proj of p.projections) {
      const result: ProjectionResult = this.applyProjectionTyped(expr, proj, currentType);
      expr = result.expr;
      currentType = result.projectedType;
    }
    return expr;
  }

  /**
   * Resolve the concrete element count of an array `TypeId` by
   * consulting the type layout.
   *
   * The raw `TypeRepr.length` returned by {@link TypeInterner.resolve}
   * may be `0n` for const-generic arrays whose length is a compile-time
   * expression (e.g. `[T; Rows * Cols]`) rather than an integer literal;
   * the layout evaluates the const expression via the signature
   * checker's `arrayLengthConsts` / `constValues` tables (see
   * {@link CTypeLayout.layoutArray}) and returns the true element count.
   *
   * Callers that emit `_aster_bounds_check` for fixed-size array indexing
   * MUST use this method instead of reading `TypeRepr.length` directly,
   * otherwise const-generic arrays will be bounds-checked against `0`
   * and panic on every access — a direct violation of the Master Plan
   * §1.1 "Bounds-Checked Indexing" mandate and Master Plan §17.12.
   *
   * @param arrayTypeId - The `TypeId` of the `[T; N]` array type.
   * @returns The resolved element count, or `0n` if the type is not an
   *          array or the length cannot be determined.
   */
  private resolveArrayLength(arrayTypeId: TypeId): bigint {
    const layoutRepr: TypeRepr = this.layout.layoutOf(arrayTypeId).repr;
    return layoutRepr.kind === "Array" ? layoutRepr.length : 0n;
  }

  /**
   * Emit a bounds-checked index expression, folding the check away when
   * both the index and the bound are compile-time integers and the check
   * provably passes.
   *
   * Semantics preservation argument: `_aster_bounds_check(idx, len)`
   * panics iff `(size_t)idx >= (size_t)len` and otherwise returns `idx`.
   * When both values are compile-time known:
   *
   * - `0 <= idx < len` — the check always succeeds, so dropping it
   *   leaves the program's observable behavior identical (the helper
   *   contributes exactly `idx`, which is what the caller now uses
   *   directly).
   * - anything else (negative signed index, or `idx >= len`) — the
   *   runtime call is preserved verbatim so the defined panic path
   *   (message, file/line reporting through the prelude helper) is
   *   bit-identical to the unfavored emission. No panic is ever
   *   statically redirected, reordered, or dropped.
   *
   * @param operand    - The MIR index operand (inspected for an inline
   *                     integer constant).
   * @param indexText  - Lowered C text of the index operand.
   * @param boundText  - Lowered C text of the length bound (as already
   *                     emitted into the `_aster_bounds_check` call).
   * @param boundConst - Compile-time bound value, or `undefined` when
   *                     not compile-time known.
   * @returns The C subscript expression: either the raw index (check
   *          folded away) or the `_aster_bounds_check(...)` call.
   */
  private boundsCheckCall(
    operand: Operand,
    indexText: string,
    boundText: string,
    boundConst: bigint | undefined,
  ): string {
    if (boundConst !== undefined && operand.kind === "Const") {
      const constant: Constant = operand.value;
      if (constant.kind === "Int" && constant.value >= 0n && constant.value < boundConst) {
        return indexText;
      }
    }
    return `_aster_bounds_check(${indexText}, ${boundText})`;
  }

  /**
   * Fold a subslice span length to a compile-time literal.
   *
   * When both range endpoints are `Const` `Int` operands with
   * `0 <= from <= to < bound` (the same admissibility region the
   * bounds checks fold under), the runtime `(to - from)` length
   * subtraction is a compile-time constant and is rendered as a
   * plain unsigned literal (e.g. `1U`), matching the bound-literal
   * style of the folded index. Returns `undefined` when any endpoint
   * is non-constant, out of the admissible region, or in the
   * wrapping `from > to` case whose unsigned-difference behavior the
   * runtime subtraction must preserve.
   *
   * @param from  - The range's lower endpoint operand.
   * @param to    - The range's upper endpoint operand (exclusive).
   * @param bound - The exclusive upper bound the endpoints are
   *                validated against (`arrayLen + 1`).
   * @returns `ok` with the folded length literal, or `NotFound` when
   *          any endpoint is non-constant, out of the admissible
   *          region, or in the wrapping `from > to` case whose
   *          unsigned-difference behavior the runtime subtraction
   *          must preserve.
   */
  private foldedSubsliceLen(from: Operand, to: Operand, bound: bigint): LookupResult<string> {
    if (from.kind !== "Const" || from.value.kind !== "Int") {
      return notFound<string>();
    }
    if (to.kind !== "Const" || to.value.kind !== "Int") {
      return notFound<string>();
    }
    const fromValue: bigint = from.value.value;
    const toValue: bigint = to.value.value;
    if (fromValue < 0n || fromValue > toValue || toValue >= bound) {
      return notFound<string>();
    }
    return ok<string, NotFound>(`${toValue - fromValue}U`);
  }

  /**
   * Apply a single projection to a C expression, tracking the
   * projected type through the projection chain.
   *
   * @param expr           - The current C expression text.
   * @param proj           - The projection to apply.
   * @param currentType    - The type of {@link expr} (or `undefined` if
   *                         unknown). Used to look up named field names
   *                         for Field projections on named-field
   *                         structs.
   * @returns The projected C expression and the projected type (or
   *          `undefined` if the projected type cannot be determined).
   */
  private applyProjectionTyped(
    expr: string,
    proj: Projection,
    currentType: TypeId | undefined,
  ): ProjectionResult {
    switch (proj.kind) {
      case "Field": {
        // @repr(transparent) (Spec §13.2 / Master Plan §17.4): the
        // wrapper struct's C type is a bare typedef of its single
        // non-ZST field's type, so a field projection through it is
        // IDENTITY — the base expression IS the inner value. A Ref/Ptr
        // base dereferences (the pointer's pointee type is the inner
        // type itself). Projected type tracking continues with the
        // field's (inner) type so subsequent projections chain correctly.
        if (currentType !== undefined && this.layout.isTransparentStruct(currentType)) {
          const curReprT: TypeRepr = this.interner.resolve(currentType);
          const throughPointer: boolean = curReprT.kind === "Ref" || curReprT.kind === "Ptr";
          const valueTypeId: TypeId =
            throughPointer && (curReprT.kind === "Ref" || curReprT.kind === "Ptr")
              ? curReprT.inner
              : currentType;
          const fieldTypeResT: Result<TypeId, FieldLookupReason> = this.lookupFieldTypeByIndex(
            valueTypeId,
            proj.index,
          );
          return {
            expr: throughPointer ? `(*${expr})` : expr,
            projectedType: fieldTypeResT.ok ? fieldTypeResT.value : undefined,
          };
        }
        // Determine the field name. For named-field structs
        // (Struct/Enum/Union/StructRecord), look up the field name by
        // index from the signature or the StructRecord's fields map.
        // For tuple-like anonymous records, fall back to the
        // positional `._index` access.
        const fieldNameResult: Result<string, FieldLookupReason> = this.lookupFieldNameByIndex(
          currentType,
          proj.index,
        );
        const projectedTypeResult: Result<TypeId, FieldLookupReason> = this.lookupFieldTypeByIndex(
          currentType,
          proj.index,
        );
        const projectedType: TypeId | undefined = projectedTypeResult.ok
          ? projectedTypeResult.value
          : undefined;
        if (fieldNameResult.ok) {
          // Spec §17.3: `Type::info()` returns `aster_TypeInfo_t`
          // (name + field_count + fields_ptr/len). The surface
          // typechecker models that return as `{ fields: Span[U8] }`,
          // so MIR Field index 0 is named `fields`. Reconstruct an
          // `aster_bytes_t` span from the C layout so `.fields.len` /
          // `.fields.data_ptr` still work.
          if (
            fieldNameResult.value === "fields" &&
            currentType !== undefined &&
            this.isRuntimeTypeInfoStructRecord(currentType)
          ) {
            return {
              expr:
                `((aster_bytes_t){ .data_ptr = (uint8_t*)${expr}.fields_ptr, ` +
                `.len = ${expr}.fields_len })`,
              projectedType,
            };
          }
          return { expr: `${expr}.${fieldNameResult.value}`, projectedType };
        }
        // Positional `._N` only for tuples / structural records. Other
        // composites (e.g. niche Maybe with only `_ptr`) must not invent
        // a missing `_1` member.
        if (currentType !== undefined) {
          const curRepr: TypeRepr = this.interner.resolve(currentType);
          if (curRepr.kind === "Tuple" || curRepr.kind === "StructRecord") {
            return { expr: `${expr}._${proj.index}`, projectedType };
          }
        }
        {
          const kind: string =
            currentType !== undefined ? this.interner.resolve(currentType).kind : "unknown";
          const cName: string =
            currentType !== undefined ? this.layout.layoutOf(currentType).cTypeName : "?";
          const fnEntry: SymbolEntry | undefined = this.defTable.lookup(this.mirFunc.defId);
          const fnName: string = fnEntry !== undefined ? fnEntry.name : "?";
          this.reportIce(
            "F0903",
            `unlowered Field projection index ${proj.index} on ${kind} ${cName} in ${fnName} (base ${expr})`,
          );
        }
        return {
          expr: expr,
          projectedType,
        };
      }
      case "Deref": {
        // `ptr ref T` shares the C layout of `ref T` (both are `T*`).
        // Peeling the `ptr` layer is a MIR-level type adjustment only —
        // emitting `(*expr)` would load through the pointer and yield
        // a `T` value instead of the `ref T` the type expects.
        if (currentType !== undefined) {
          const ptrRepr: TypeRepr = this.interner.resolve(currentType);
          if (ptrRepr.kind === "Ptr") {
            const pointed: TypeRepr = this.interner.resolve(ptrRepr.inner);
            if (pointed.kind === "Ref") {
              return { expr, projectedType: ptrRepr.inner };
            }
          }
        }
        const derefResult: Result<TypeId, "NotRefOrPtr"> = this.derefType(currentType);
        if (!derefResult.ok) {
          // The Deref projection was emitted by the CfgBuilder (e.g.
          // for `*expr` prefix operator) but the current type is not
          // a pointer or reference. This happens when the operand is
          // already a value type (e.g. `bytes[i]` returns the
          // element value directly, not a reference). Emit the
          // expression unchanged — applying `*` to a non-pointer
          // would be invalid C (`invalid type argument of unary '*'`).
          return { expr, projectedType: currentType };
        }
        return { expr: `(*${expr})`, projectedType: derefResult.value };
      }
      case "Index": {
        // Determine the projected type for type-tracking purposes,
        // and emit the correct C access form based on the base type:
        //  - `Span[T]` (structurally `{ T* data_ptr; size_t len; }`):
        //    indexing yields `(${expr}.data_ptr[_aster_bounds_check(${index}, ${expr}.len)])`,
        //    accessing the `data_ptr` field and then indexing into
        //    the raw element pointer with a runtime bounds check
        //    (Spec §4.1, §17.12, §17.16, Master Plan §1.1).
        //  - `[T; N]` (C layout `{ T _data[N]; }`): indexing yields
        //    `(${expr}._data[_aster_bounds_check(${index}, N)])`,
        //    accessing the inline array field with a compile-time-
        //    known length check (Spec §17.12).
        //  - `Ptr<T>` (raw pointer): indexing yields
        //    `(${expr}[${index}])` using C pointer arithmetic.
        //    Raw pointers carry no length metadata, so no runtime
        //    bounds check is emitted (unsafe by design).
        //  - `Ref<T>` (reference): auto-dereferences through the
        //    reference first, then indexes the inner type. Emits
        //    `(*${expr}).<field>[${index}]` or `(*${expr})[${index}]`
        //    depending on the inner type. This handles the common
        //    case where the CfgBuilder couldn't insert a `Deref`
        //    projection because the local's type was refined after
        //    MIR lowering (e.g. `let bytes = fmt.as_slice()` where
        //    `bytes` is typed as `Error` during CfgBuilder lowering
        //    but refined to `Ref<Span<U8>>` during C codegen).
        //  - Unknown / Error: fall back to `._data[${index}]` (default fallback, which produces valid C for arrays).
        //
        // Per Master Plan §1.1 "Bounds-Checked Indexing" mandate and
        // Master Plan §17.12, every dynamic index that
        // reaches generated C MUST be guarded by `_aster_bounds_check`
        // prior to the memory access, for both `Span[T]` / `Text` /
        // `Bytes` and fixed-size arrays. Only raw `Ptr<T>` indexing
        // is exempt (it carries no length metadata).
        const rawIndexExpr: string = this.lowerOperand(proj.offset);
        if (currentType !== undefined) {
          const baseRepr: TypeRepr = this.interner.resolve(currentType);
          if (baseRepr.kind === "Span") {
            // Span[T]: bounds-check against the .len field.
            const checkedIdx: string = `_aster_bounds_check(${rawIndexExpr}, ${expr}.len)`;
            return {
              expr: `${expr}.data_ptr[${checkedIdx}]`,
              projectedType: baseRepr.elem,
            };
          }
          if (baseRepr.kind === "Array") {
            // [T; N]: bounds-check against the compile-time length N.
            // Use the layout-resolved length so const-generic arrays
            // (e.g. `[T; Rows * Cols]`) are checked against the
            // evaluated constant rather than the raw `0n` sentinel.
            // When the index is itself a compile-time integer strictly
            // below N, the check provably passes and is folded away;
            // a failing constant index keeps the runtime
            // call so the defined panic path is unchanged.
            const arrayLenBig: bigint = this.resolveArrayLength(currentType);
            const arrayLen: string = String(arrayLenBig);
            const checkedIdx: string = this.boundsCheckCall(
              proj.offset,
              rawIndexExpr,
              arrayLen,
              arrayLenBig,
            );
            // When the array's C layout uses `void*` elements
            // (unsubstituted generic struct) but the type system
            // knows the concrete element type, cast the base to the
            // correct pointer type before indexing.
            const elemLayout = this.layout.layoutOf(baseRepr.elem);
            if (elemLayout.cTypeName !== "void*") {
              return {
                expr: `((${elemLayout.cTypeName}*)${expr}._data)[${checkedIdx}]`,
                projectedType: baseRepr.elem,
              };
            }
            return {
              expr: `${expr}._data[${checkedIdx}]`,
              projectedType: baseRepr.elem,
            };
          }
          if (baseRepr.kind === "Ptr") {
            // Ptr<T>: raw pointer — no bounds check (no length metadata).
            // Master Plan §17.16.1: ZST pointees are intercepted
            // — every element shares the base address (stride 0), so the
            // subscript is elided to the deref-of-base form. The 0-size
            // struct load/store through `(*p)` moves no bytes, satisfying
            // the dereference-elision mandate, and no C pointer-stride
            // arithmetic (which may evaluate empty structs as 1 byte on
            // some compilers) is ever emitted.
            if (this.layout.layoutOf(baseRepr.inner).isZst) {
              return {
                expr: `(*${expr})`,
                projectedType: baseRepr.inner,
              };
            }
            return {
              expr: `${expr}[${rawIndexExpr}]`,
              projectedType: baseRepr.inner,
            };
          }
          if (baseRepr.kind === "Ref") {
            // Auto-deref through the reference, then index the inner type.
            const innerTypeId: TypeId = baseRepr.inner;
            const innerRepr: TypeRepr = this.interner.resolve(innerTypeId);
            if (innerRepr.kind === "Span") {
              // Ref<Span[T]>: bounds-check against the dereferenced .len.
              const checkedIdx: string = `_aster_bounds_check(${rawIndexExpr}, (*${expr}).len)`;
              return {
                expr: `(*${expr}).data_ptr[${checkedIdx}]`,
                projectedType: innerRepr.elem,
              };
            }
            if (innerRepr.kind === "Array") {
              // Ref<[T; N]>: bounds-check against the compile-time length N.
              // Use the layout-resolved length for const-generic arrays.
              // Constant in-bounds indices fold the check away exactly
              // as for the direct-array case above.
              const arrayLenBig: bigint = this.resolveArrayLength(innerTypeId);
              const arrayLen: string = String(arrayLenBig);
              const checkedIdx: string = this.boundsCheckCall(
                proj.offset,
                rawIndexExpr,
                arrayLen,
                arrayLenBig,
              );
              const innerElemLayout = this.layout.layoutOf(innerRepr.elem);
              if (innerElemLayout.cTypeName !== "void*") {
                return {
                  expr: `((${innerElemLayout.cTypeName}*)(*${expr})._data)[${checkedIdx}]`,
                  projectedType: innerRepr.elem,
                };
              }
              return {
                expr: `(*${expr})._data[${checkedIdx}]`,
                projectedType: innerRepr.elem,
              };
            }
            if (innerRepr.kind === "Ptr") {
              // Ref<Ptr<T>>: raw pointer — no bounds check.
              // ZST pointees elide the subscript (§17.16.1).
              if (this.layout.layoutOf(innerRepr.inner).isZst) {
                return {
                  expr: `(*${expr})`,
                  projectedType: innerRepr.inner,
                };
              }
              return {
                expr: `(*${expr})[${rawIndexExpr}]`,
                projectedType: innerRepr.inner,
              };
            }
          }
        }
        // An Index on an unknown base — the previous fallback
        // emitted an unguarded `${expr}._data[idx]` with no bounds check
        // and no diagnostic.
        this.reportIce(
          "F0903",
          `Index projection on an unknown base type; the previous fallback emitted an unguarded '._data[idx]' access`,
        );
        return {
          expr: `${expr}._data[${rawIndexExpr}]`,
          projectedType: undefined,
        };
      }
      case "Subslice": {
        // Slicing an `Array` or `Span[T]` yields a `Span[T]` (Spec §3.5
        // `Subscript[Range]` → `Span[T]`). The C layout of `Span[T]`
        // is `{ T* data_ptr; size_t len; }`, so a subslice from
        // `from` to `to` produces `{ &data_ptr[from], to - from }`.
        //
        // Per Master Plan §1.1 "Bounds-Checked Indexing" mandate and
        // Master Plan §17.12, both `from` and `to` are
        // validated via `_aster_bounds_check` before being used in
        // pointer arithmetic. For a range `[from, to)` on a
        // collection of length `len`, both `from` and `to` must be
        // in `[0, len]` (both endpoints are valid positions — from
        // == len and to == len produce an empty slice at the end).
        // We check `_aster_bounds_check(from, len + 1)` and
        // `_aster_bounds_check(to, len + 1)`, which allows idx <= len.
        const fromExpr: string = this.lowerIndexBoundOperand(proj.from);
        const toExpr: string = this.lowerIndexBoundOperand(proj.to);
        if (currentType !== undefined) {
          const baseRepr: TypeRepr = this.interner.resolve(currentType);
          let innerRepr: TypeRepr = baseRepr;
          let innerTypeId: TypeId | undefined = currentType;
          let isRef = false;
          if (innerRepr.kind === "Ref" || innerRepr.kind === "Ptr") {
            innerTypeId = innerRepr.inner;
            innerRepr = this.interner.resolve(innerRepr.inner);
            isRef = true;
          }
          if (innerRepr.kind === "Span") {
            const spanType: string = this.layout.layoutOf(
              this.interner.intern({ kind: "Span", elem: innerRepr.elem }),
            ).cTypeName;
            const dataAccess: string = isRef ? `(*${expr}).data_ptr` : `${expr}.data_ptr`;
            // Span.len is the runtime length. Bounds-check both from and to.
            const lenExpr: string = isRef ? `(*${expr}).len` : `${expr}.len`;
            const checkedFrom: string = `_aster_bounds_check(${fromExpr}, ${lenExpr} + 1)`;
            const checkedTo: string = `_aster_bounds_check(${toExpr}, ${lenExpr} + 1)`;
            return {
              expr: `((${spanType}){ .data_ptr = &${dataAccess}[${checkedFrom}], .len = (${checkedTo} - ${checkedFrom}) })`,
              projectedType: this.interner.intern({ kind: "Span", elem: innerRepr.elem }),
            };
          }
          if (innerRepr.kind === "Array") {
            const spanType: string = this.layout.layoutOf(
              this.interner.intern({ kind: "Span", elem: innerRepr.elem }),
            ).cTypeName;
            const dataAccess: string = isRef ? `(*${expr})._data` : `${expr}._data`;
            // Array length is a compile-time constant N. Use the
            // layout-resolved length so const-generic arrays are
            // checked against the evaluated constant, not the raw 0n.
            // Both endpoints are validated against `N + 1` (a [from, to)
            // range allows from/to == N for an empty tail slice); when
            // both bounds are compile-time integers inside `[0, N]` the
            // checks provably pass and fold away.
            const arrayLenBig: bigint =
              innerTypeId !== undefined ? this.resolveArrayLength(innerTypeId) : innerRepr.length;
            const arrayLen: string = String(arrayLenBig);
            const subsliceBound: bigint = arrayLenBig + 1n;
            const checkedFrom: string = this.boundsCheckCall(
              proj.from,
              fromExpr,
              `${arrayLen} + 1`,
              subsliceBound,
            );
            const checkedTo: string = this.boundsCheckCall(
              proj.to,
              toExpr,
              `${arrayLen} + 1`,
              subsliceBound,
            );
            // When both range bounds are compile-time integers inside
            // `[0, N]` with `from <= to`, the span length is
            // compile-time too: emit the folded literal instead of the
            // runtime `(to - from)` subtraction. `from > to` keeps the
            // runtime subtraction (the bounds check admits both
            // endpoints in `[0, N]`, and the wrapping behavior of the
            // unsigned difference is then observable).
            const foldedLenRes: LookupResult<string> = this.foldedSubsliceLen(
              proj.from,
              proj.to,
              subsliceBound,
            );
            const lenPart: string = foldedLenRes.ok
              ? foldedLenRes.value
              : `(${checkedTo} - ${checkedFrom})`;
            return {
              expr: `((${spanType}){ .data_ptr = &${dataAccess}[${checkedFrom}], .len = ${lenPart} })`,
              projectedType: this.interner.intern({ kind: "Span", elem: innerRepr.elem }),
            };
          }
          // A Subslice on an unknown non-Span/non-Array base —
          // the previous fallback emitted `${expr}._data` (fabricating a
          // field the base may not have) with no diagnostic.
          this.reportIce(
            "F0903",
            `Subslice projection on a non-Span/non-Array base type (${innerRepr.kind}); the previous fallback emitted a fabricated '._data' access`,
          );
          return { expr: `${expr}._data`, projectedType: undefined };
        }
        return { expr: `${expr}._data`, projectedType: undefined };
      }
      case "Downcast": {
        // Anonymous Sum: payload lives at `_data._arm_<variantIndex>`
        // (CTypeLayout.layoutSum). Enum payloads live at
        // `_data.<variant>` (CTypeLayout.layoutEnum).
        if (currentType !== undefined) {
          let innerRepr: TypeRepr = this.interner.resolve(currentType);
          while (innerRepr.kind === "Ref" || innerRepr.kind === "Ptr") {
            innerRepr = this.interner.resolve(innerRepr.inner);
          }
          if (innerRepr.kind === "Sum") {
            const armType: TypeId | undefined = innerRepr.arms[proj.variantIndex];
            return {
              expr: `${expr}._data._arm_${proj.variantIndex}`,
              projectedType: armType,
            };
          }
          if (innerRepr.kind === "Enum" || innerRepr.kind === "EnumVariant") {
            const enumDefId: DefId =
              innerRepr.kind === "Enum" ? innerRepr.defId : innerRepr.enumDefId;
            const enumArgs: readonly TypeId[] = innerRepr.args;
            const sig: Signature = this.checker.signatureOf(enumDefId);
            const variant: (typeof sig.fields)[number] | undefined = sig.fields[proj.variantIndex];
            if (variant === undefined) {
              this.reportIce(
                "F0903",
                `enum Downcast variantIndex ${proj.variantIndex} is out of range`,
              );
              return { expr, projectedType: undefined };
            }
            let payloadTy: TypeRepr = variant.ty;
            if (enumArgs.length > 0 && sig.genericParams.length > 0) {
              payloadTy = this.layout.instantiatedFieldType(
                enumDefId,
                enumArgs,
                payloadTy,
                proj.variantIndex,
              );
            }
            const payloadName: string = sanitizeCIdent(variant.name);
            if (payloadTy.kind === "Void") {
              return {
                expr,
                projectedType: this.interner.intern(payloadTy),
              };
            }
            const payloadAccess: string =
              payloadTy.kind === "StructRecord" || payloadTy.kind === "Tuple"
                ? `${expr}._data.${payloadName}`
                : `${expr}._data.${payloadName}._0`;
            return {
              expr: payloadAccess,
              projectedType: this.interner.intern(payloadTy),
            };
          }
        }
        this.reportIce("F0903", "unlowered Downcast projection");
        return { expr, projectedType: undefined };
      }
    }
  }

  /**
   * Lower a Subslice/Index bound operand to a C integer expression.
   *
   * When the bound's MIR type is still `Void`/`Error` (an unresolved
   * temporary), emit `((size_t)0)` so `to - from` stays well-typed C
   * rather than `aster_void_t - int64_t`.
   *
   * @param operand - The `from`/`to`/`offset` operand.
   * @returns A C expression of integer type.
   */
  private lowerIndexBoundOperand(operand: Operand): string {
    const expr: string = this.lowerOperand(operand);
    const typeIdRes: LookupResult<TypeId> = this.operandTypeId(operand);
    if (!typeIdRes.ok) {
      return expr;
    }
    const repr: TypeRepr = this.interner.resolve(typeIdRes.value);
    if (repr.kind === "Void" || repr.kind === "Error") {
      this.reportIce("F0903", "Index/Subslice bound has Void or Error type");
      return expr;
    }
    return expr;
  }

  /**
   * Return whether {@link typeId} is the synthesized
   * `StructRecord { fields: Span[U8] }` used as the surface return type
   * of `Type::info()` (Spec §17.3). Codegen maps that record onto
   * `aster_TypeInfo_t`.
   *
   * @param typeId - Candidate type (may be wrapped in Ref/Ptr).
   * @returns `true` iff the underlying type is the RuntimeInfo StructRecord.
   */
  private isRuntimeTypeInfoStructRecord(typeId: TypeId): boolean {
    let repr: TypeRepr = this.interner.resolve(typeId);
    while (repr.kind === "Ref" || repr.kind === "Ptr") {
      repr = this.interner.resolve(repr.inner);
    }
    if (repr.kind !== "StructRecord" || repr.open || repr.fields.size !== 1) {
      return false;
    }
    if (!repr.fields.has("fields")) {
      return false;
    }
    const fieldRepr: TypeRepr = this.interner.resolve(repr.fields.get("fields")!);
    if (fieldRepr.kind !== "Span") {
      return false;
    }
    const elemRepr: TypeRepr = this.interner.resolve(fieldRepr.elem);
    return elemRepr.kind === "Primitive" && elemRepr.prim === "U8";
  }

  /**
   * Look up a field's source name by its 0-based index within a
   * composite type's field list.
   *
   * Used by {@link applyProjectionTyped} to emit `.fieldname` (instead
   * of the positional `._index`) for Field projections on named-field
   * structs. Returns an `Err` when the type is unknown, not a
   * composite type, or the index is out of range — in which case the
   * caller falls back to `._index`.
   *
   * For `StructRecord`, the field order is the alphabetically-sorted
   * order of field names (matching {@link CTypeLayout.layoutStructRecord}).
   * For `Struct` / `Enum` / `Union`, the field order is the signature's
   * `fields` array order.
   *
   * For `Span[T]` (the builtin fat-pointer view, Spec §4.1, §17.16),
   * the C layout is `struct { T* data_ptr; size_t len; }`, so
   * `data_ptr` is index 0 and `len` is index 1. This is the same
   * mapping the CfgBuilder's `resolveBuiltinSpanFieldIndex` produces
   * for source-level field accesses like `bytes.len` / `bytes.ptr` —
   * the body typechecker accepts both `.ptr` and `.data_ptr` for the
   * same underlying field (ExprChecker.tryBuiltinIntrinsicField).
   *
   * @param typeId - The composite type's TypeId (or `undefined`).
   * @param index  - The 0-based field index.
   * @returns `Ok` with the field's source name, or `Err` with the
   *          lookup-skip reason.
   */
  private lookupFieldNameByIndex(
    typeId: TypeId | undefined,
    index: number,
  ): Result<string, FieldLookupReason> {
    if (typeId === undefined) {
      return err("TypeUnknown");
    }
    const repr: TypeRepr = this.interner.resolve(typeId);
    // Strip Ref/Ptr to get to the underlying composite type.
    let innerRepr: TypeRepr = repr;
    while (innerRepr.kind === "Ref" || innerRepr.kind === "Ptr") {
      innerRepr = this.interner.resolve(innerRepr.inner);
    }
    if (innerRepr.kind === "Span") {
      // C layout: `struct { T* data_ptr; size_t len; }` (§17.16).
      if (index === 0) {
        return ok("data_ptr");
      }
      if (index === 1) {
        return ok("len");
      }
      return err("IndexOutOfRange");
    }
    if (innerRepr.kind === "Maybe") {
      // Tagged: `{ _tag, _data }`; niche (pointer payload): `{ _ptr }`.
      const payloadLayout = this.layout.layoutOf(innerRepr.inner);
      const niche: boolean = payloadLayout.cTypeName.endsWith("*");
      if (niche) {
        if (index === 0) {
          return ok("_ptr");
        }
        // Niche Maybe has no second field — treat as missing rather than
        // falling through to the `._N` positional fallback.
        return err("IndexOutOfRange");
      }
      if (index === 0) {
        return ok("_tag");
      }
      if (index === 1) {
        return ok("_data");
      }
      return err("IndexOutOfRange");
    }
    // Spec §4.1: `Text` / `Bytes` share the Span[U8] fat-pointer layout
    // (`aster_text_t` / `aster_bytes_t` with `data_ptr` + `len`).
    if (innerRepr.kind === "Opaque" || innerRepr.kind === "Struct") {
      const entry: SymbolEntry | undefined = this.defTable.lookup(innerRepr.defId);
      if (entry !== undefined && (entry.name === "Text" || entry.name === "Bytes")) {
        if (index === 0) {
          return ok("data_ptr");
        }
        if (index === 1) {
          return ok("len");
        }
        return err("IndexOutOfRange");
      }
    }
    if (innerRepr.kind === "StructRecord") {
      const sortedNames: string[] = Array.from(innerRepr.fields.keys()).sort();
      if (index < 0 || index >= sortedNames.length) {
        return err("IndexOutOfRange");
      }
      return ok(sortedNames[index]!);
    }
    if (innerRepr.kind === "Tuple") {
      if (index < 0 || index >= innerRepr.elems.length) {
        return err("IndexOutOfRange");
      }
      return ok(`_${index}`);
    }
    if (innerRepr.kind === "EnumVariant") {
      const enumSig: Signature = this.checker.signatureOf(innerRepr.enumDefId);
      const variant: (typeof enumSig.fields)[number] | undefined = enumSig.fields.find(
        (fi) => fi.name === innerRepr.variantName,
      );
      if (variant === undefined) {
        return err("FieldMissing");
      }
      const payloadTy: TypeRepr = variant.ty;
      if (payloadTy.kind === "StructRecord") {
        const sortedNames: string[] = Array.from(payloadTy.fields.keys()).sort();
        if (index < 0 || index >= sortedNames.length) {
          return err("IndexOutOfRange");
        }
        return ok(sortedNames[index]!);
      }
      if (payloadTy.kind === "Tuple") {
        if (index < 0 || index >= payloadTy.elems.length) {
          return err("IndexOutOfRange");
        }
        return ok(`_${index}`);
      }
      if (index === 0) {
        return ok("_0");
      }
      return err("IndexOutOfRange");
    }
    if (
      innerRepr.kind === "Struct" ||
      innerRepr.kind === "Enum" ||
      innerRepr.kind === "Union" ||
      innerRepr.kind === "Opaque"
    ) {
      const sig: Signature = this.checker.signatureOf(innerRepr.defId);
      if (index < 0 || index >= sig.fields.length) {
        return err("IndexOutOfRange");
      }
      return ok(sig.fields[index]!.name);
    }
    return err("NotComposite");
  }

  /**
   * Look up a field's TypeId by its 0-based index within a composite
   * type's field list. Companion to {@link lookupFieldNameByIndex}.
   *
   * For `Span[T]`, the field types follow the C layout
   * `struct { T* data_ptr; size_t len; }` (§17.16):
   *  - index 0 (`data_ptr`): `Ptr<T>` (the raw element pointer)
   *  - index 1 (`len`):      `Usize` (the runtime length)
   *
   * This mirrors the body typechecker's `tryBuiltinIntrinsicField`
   * helper (ExprChecker.ts), which types `Span[T].ptr`/`.data_ptr` as
   * `ptr T` and `Span[T].len` as `Usize`. The MIR/C codegen must
   * agree with the typechecker so that downstream uses of the
   * projected value (e.g. `bytes.len + 1`) get the correct C type.
   *
   * @param typeId - The composite type's TypeId (or `undefined`).
   * @param index  - The 0-based field index.
   * @returns `Ok` with the field's TypeId, or `Err` with the
   *          lookup-skip reason.
   */
  private lookupFieldTypeByIndex(
    typeId: TypeId | undefined,
    index: number,
  ): Result<TypeId, FieldLookupReason> {
    if (typeId === undefined) {
      return err("TypeUnknown");
    }
    const repr: TypeRepr = this.interner.resolve(typeId);
    let innerRepr: TypeRepr = repr;
    while (innerRepr.kind === "Ref" || innerRepr.kind === "Ptr") {
      innerRepr = this.interner.resolve(innerRepr.inner);
    }
    if (innerRepr.kind === "Span") {
      if (index === 0) {
        // data_ptr: `Ptr<T>` — raw pointer to the element type.
        return ok(this.interner.intern({ kind: "Ptr", inner: innerRepr.elem }));
      }
      if (index === 1) {
        // len: `Usize` — runtime length of the fat pointer.
        return ok(this.interner.intern(primType("Usize")));
      }
      return err("IndexOutOfRange");
    }
    if (innerRepr.kind === "Maybe") {
      const payloadLayout = this.layout.layoutOf(innerRepr.inner);
      const niche: boolean = payloadLayout.cTypeName.endsWith("*");
      if (niche) {
        if (index === 0) {
          return ok(innerRepr.inner);
        }
        return err("IndexOutOfRange");
      }
      if (index === 0) {
        return ok(this.interner.intern(primType("U8")));
      }
      if (index === 1) {
        return ok(innerRepr.inner);
      }
      return err("IndexOutOfRange");
    }
    // Spec §4.1: `Text` / `Bytes` share Span[U8]'s field types.
    if (innerRepr.kind === "Opaque" || innerRepr.kind === "Struct") {
      const entry: SymbolEntry | undefined = this.defTable.lookup(innerRepr.defId);
      if (entry !== undefined && (entry.name === "Text" || entry.name === "Bytes")) {
        const u8Id: TypeId = this.interner.intern(primType("U8"));
        if (index === 0) {
          return ok(this.interner.intern({ kind: "Ptr", inner: u8Id }));
        }
        if (index === 1) {
          return ok(this.interner.intern(primType("Usize")));
        }
        return err("IndexOutOfRange");
      }
    }
    if (innerRepr.kind === "StructRecord") {
      const sortedNames: string[] = Array.from(innerRepr.fields.keys()).sort();
      if (index < 0 || index >= sortedNames.length) {
        return err("IndexOutOfRange");
      }
      const fieldName: string = sortedNames[index]!;
      const fieldType: TypeId | undefined = innerRepr.fields.get(fieldName);
      if (fieldType === undefined) {
        return err("FieldMissing");
      }
      return ok(fieldType);
    }
    if (innerRepr.kind === "Tuple") {
      if (index < 0 || index >= innerRepr.elems.length) {
        return err("IndexOutOfRange");
      }
      return ok(innerRepr.elems[index]!);
    }
    if (
      innerRepr.kind === "Struct" ||
      innerRepr.kind === "Enum" ||
      innerRepr.kind === "Union" ||
      innerRepr.kind === "Opaque"
    ) {
      const sig: Signature = this.checker.signatureOf(innerRepr.defId);
      if (index < 0 || index >= sig.fields.length) {
        return err("IndexOutOfRange");
      }
      // Instantiate the field type: substitute generic type arguments
      // AND evaluate const-generic array lengths (e.g. `[T; Rows*Cols]`
      // → `[F32; 16]`). Using bare `substituteTypeVarsForCodegen` would
      // leave const-generic array lengths as the `0n` sentinel, causing
      // `_aster_bounds_check` to panic on every array index access
      // (Master Plan §17.12).
      let fieldTy: TypeRepr = sig.fields[index]!.ty;
      if (innerRepr.args.length > 0 && sig.genericParams.length > 0) {
        fieldTy = this.layout.instantiatedFieldType(
          innerRepr.defId,
          innerRepr.args,
          fieldTy,
          index,
        );
      }
      return ok(this.interner.intern(fieldTy));
    }
    return err("NotComposite");
  }

  /**
   * Strip a single layer of `Ref` or `Ptr` from a type (mirroring
   * the `Deref` projection).
   *
   * Returns `Ok(innerType)` when the type is a `Ref` or `Ptr`, or
   * `Err("NotRefOrPtr")` otherwise (including when the input type is
   * unknown). The caller treats any error as "the projected type is
   * unknown — stop tracking types through the rest of the projection
   * chain".
   */
  private derefType(typeId: TypeId | undefined): Result<TypeId, "NotRefOrPtr"> {
    if (typeId === undefined) {
      return err("NotRefOrPtr");
    }
    const repr: TypeRepr = this.interner.resolve(typeId);
    if (repr.kind === "Ref" || repr.kind === "Ptr") {
      return ok(repr.inner);
    }
    return err("NotRefOrPtr");
  }

  /**
   * Lower a single MIR `Rvalue` to a C expression string.
   *
   * @param rv - The rvalue to lower.
   * @returns The C expression text.
   */
  public lowerRvalue(rv: Rvalue): string {
    switch (rv.kind) {
      case "Use":
        return this.lowerOperand(rv.operand);
      case "BinOp":
        return this.lowerBinOp(rv.op, rv.lhs, rv.rhs, rv.type);
      case "UnaryOp":
        return this.lowerUnaryOp(rv.op, rv.operand, rv.type);
      case "Cast":
        return this.lowerCast(rv.operand, rv.type);
      case "Ref":
        return this.lowerRef(rv.place);
      case "Ptr":
        return this.lowerPtr(rv.place);
      case "Len":
        return this.lowerLen(rv.operand);
      case "Discriminant":
        return this.lowerDiscriminant(rv.operand);
      case "Aggregate":
        return this.lowerAggregate(rv.ty, rv.fields);
      case "Repeat":
        return this.lowerRepeat(rv.operand, rv.count, rv.type);
      case "Null":
        return "NULL";
    }
  }

  /**
   * The C type name of an operand when it can be determined statically.
   *
   * Used to skip provably no-op casts: when an operand's C type already
   * equals the cast target, the C cast is a no-op and the operand is
   * emitted bare. `err` (NotFound) means "unknown" — every cast site
   * keeps the cast for unknown operand types (the conservative
   * fallback).
   *
   * @param op - The operand to inspect.
   * @returns `ok` with the operand's C type name, or `err` when unknown.
   */
  private operandCTypeNameIfKnown(op: Operand): LookupResult<string> {
    const res: LookupResult<TypeId> = this.operandTypeIdStrict(op);
    if (!res.ok) {
      return notFound<string>();
    }
    const repr: TypeRepr = this.interner.resolve(res.value);
    if (repr.kind === "Error") {
      return notFound<string>();
    }
    // Unsubstituted generic templates must never reach C layout (F0907);
    // their operands keep the conservative cast.
    if (this.layout.isGenericTemplateType(res.value)) {
      return notFound<string>();
    }
    return ok<string, NotFound>(this.layout.layoutOf(res.value).cTypeName);
  }

  /**
   * Lower a binary operator.
   *
   * Per §17.11, default integer operations use GCC/Clang builtins to
   * satisfy Aster's mandate that integer overflow traps/panics. The
   * wrapping variants (`+%`, `-%`, `*%`) cast to unsigned for defined
   * overflow behavior.
   */
  private lowerBinOp(op: BinaryOp, lhs: Operand, rhs: Operand, type: TypeId): string {
    const effectiveType: TypeId = type;
    const typeRepr: TypeRepr = this.interner.resolve(type);
    if (typeRepr.kind === "Error") {
      // The previous lowering GUESSED the
      // BinOp's result type from the first non-Error operand. A guessed
      // type is the silent-wrong-data class — the guess can disagree
      // with the destination local's actual type (and with the other
      // operand's width), producing silently mis-typed C. An
      // Error-stamped BinOp at codegen is a checker-contract violation:
      // Phase 7 must stamp the operator's resolved result type.
      this.reportIce(
        "F0903",
        "BinOp result type is Error (poison) at C codegen; the previous lowering guessed the first non-Error operand's type — Phase 7 must stamp the operator's resolved result type",
      );
      return "";
    }
    const record = this.layout.layoutOf(effectiveType);
    const cTypeName: string = record.cTypeName;
    // A `void*` result type here is now a LEGAL pointer-to-void BinOp
    // (e.g. `p == q` on `*void` operands) — the Error-stamped case that
    // used to reach this point as an implicit void* was converted to a
    // fail-closed F0903 above. Arithmetic/
    // bitwise on void* stays invalid C and fails closed below; void*
    // comparisons are legal C and emit directly.
    const isVoidPtrResult: boolean = cTypeName === "void*";
    const isArithBitwise: boolean =
      op === "Add" ||
      op === "Sub" ||
      op === "Mul" ||
      op === "Div" ||
      op === "Rem" ||
      op === "BitAnd" ||
      op === "BitOr" ||
      op === "BitXor" ||
      op === "AddChecked" ||
      op === "SubChecked" ||
      op === "MulChecked" ||
      op === "WrapAdd" ||
      op === "WrapSub" ||
      op === "WrapMul" ||
      op === "Shl" ||
      op === "Shr";
    if (isVoidPtrResult && isArithBitwise) {
      this.reportUnresolvedCallee?.(
        "F0903",
        "arithmetic/bitwise BinOp on void* (Error or unsubstituted type)",
      );
      return "";
    }
    // Composite arithmetic BinOp is illegal MIR after Phase 7 operator
    // desugaring (Master Plan §13.3). If it still occurs, that is an ICE.
    if (this.isCompositeType(effectiveType) && isArithBitwise) {
      this.reportUnresolvedCallee?.(
        "F0903",
        "composite arithmetic BinOp reached C codegen; expected a Call to the operator method",
      );
      return "";
    }
    // For arithmetic/bitwise/comparison operators, cast each operand
    // to the result type. This is necessary because:
    //  - If an operand's local was typed as `Error` (poison) by the
    //    body typechecker, it lowers to `void*`, which the C compiler
    //    rejects for arithmetic/bitwise operations.
    //  - Even for correctly-typed operands, the cast is a no-op when
    //    the operand's type matches the result type.
    //  - For mismatched numeric types (e.g. `int32_t` vs `int64_t`),
    //    the cast handles the conversion explicitly.
    // The result-type-aware cast is suppressed for `And`/`Or` (logical
    // operators on Bool) and for the checked-arithmetic intrinsics
    // (which take raw operands of the matching type). For void*
    // comparison results (e.g. `void* == void*`), cast operands to
    // `int64_t` first so gcc treats the comparison as integer
    // comparison (silencing `-Wpointer-compare` warnings).
    const isLogical: boolean = op === "And" || op === "Or";
    const isCheckedArith: boolean =
      op === "AddChecked" ||
      op === "SubChecked" ||
      op === "MulChecked" ||
      op === "WrapAdd" ||
      op === "WrapSub" ||
      op === "WrapMul" ||
      op === "Shl" ||
      op === "Shr";
    // For COMPARISON operators (Lt/Le/Gt/Ge/Eq/Ne), the result
    // type is Bool (uint8_t in C), but the OPERANDS should NOT be narrowed
    // to uint8_t — that would truncate e.g. `size_t` values to `uint8_t`
    // before the comparison, changing the semantics. Instead, comparison
    // operands keep their own types (cast to the wider of the two). The
    // Bool result type only applies to the comparison RESULT, not the
    // operands. For arithmetic/bitwise ops, cast operands to the result
    // type as before.
    const isComparison: boolean =
      op === "Lt" || op === "Le" || op === "Gt" || op === "Ge" || op === "Eq" || op === "Ne";
    const castOperands: boolean = !isLogical && !isCheckedArith && !isComparison;
    let lhsExpr: string = this.lowerOperand(lhs);
    let rhsExpr: string = this.lowerOperand(rhs);
    // Master Plan §17.16.1 Offset Elision: a pointer Add/Sub
    // targeting a ZST pointee returns the BASE POINTER unmodified —
    // standard C may evaluate empty structs as 1 byte, so a raw
    // `(p + i)` could advance i bytes instead of the mandated 0. The
    // BinOp's declared type names the pointer; its inner is the ZST.
    if (
      (op === "Add" || op === "Sub") &&
      typeRepr.kind === "Ptr" &&
      this.layout.layoutOf(typeRepr.inner).isZst
    ) {
      return `(${lhsExpr})`;
    }
    // For comparison operators, cast operands to the WIDER of their own
    // types (not the Bool result type) to preserve the comparison's full
    // width. This handles `size_t < uint8_t` by casting the
    // uint8_t operand UP to size_t, not the size_t DOWN to uint8_t.
    if (isComparison && !isVoidPtrResult) {
      const lhsTypeRes: LookupResult<TypeId> = this.operandTypeIdStrict(lhs);
      const rhsTypeRes: LookupResult<TypeId> = this.operandTypeIdStrict(rhs);
      let compareType: string = "int64_t";
      let lhsCType: string = "";
      let rhsCType: string = "";
      if (lhsTypeRes.ok) {
        const lhsLayout = this.layout.layoutOf(lhsTypeRes.value);
        lhsCType = lhsLayout.cTypeName;
      }
      if (rhsTypeRes.ok) {
        const rhsLayout = this.layout.layoutOf(rhsTypeRes.value);
        rhsCType = rhsLayout.cTypeName;
      }
      // Detect composite-typed operands (struct/enum/union/etc.) in
      // comparisons. Comparing a composite value with an integer is
      // invalid C. Use both operandIsComposite (checks the MIR-level
      // type) and isCompositeType (checks the resolved TypeId) for
      // maximum coverage.
      const lhsComposite: boolean =
        (lhsTypeRes.ok && this.isCompositeType(lhsTypeRes.value)) || this.operandIsComposite(lhs);
      const rhsComposite: boolean =
        (rhsTypeRes.ok && this.isCompositeType(rhsTypeRes.value)) || this.operandIsComposite(rhs);
      if (lhsComposite || rhsComposite) {
        this.reportIce(
          "F0903",
          "comparison BinOp operand is composite where a scalar C comparison is required",
        );
        return "";
      }
      // Pick the wider type. If both are concrete numeric types, use the
      // one with the larger size; on tie, use lhs's type.
      if (lhsTypeRes.ok && rhsTypeRes.ok) {
        const lhsLayout = this.layout.layoutOf(lhsTypeRes.value);
        const rhsLayout = this.layout.layoutOf(rhsTypeRes.value);
        if (rhsLayout.sizeOf > lhsLayout.sizeOf) {
          compareType = rhsLayout.cTypeName;
        } else {
          compareType = lhsLayout.cTypeName;
        }
      }
      const lhsIsNull: boolean = lhs.kind === "Const" && lhs.value.kind === "Null";
      const rhsIsNull: boolean = rhs.kind === "Const" && rhs.value.kind === "Null";
      const lhsIsComposite: boolean = this.operandIsComposite(lhs);
      const rhsIsComposite: boolean = this.operandIsComposite(rhs);
      if (lhsIsNull || lhsIsComposite || rhsIsNull || rhsIsComposite) {
        this.reportIce(
          "F0903",
          "comparison BinOp operand is Null or composite where a scalar C comparison is required",
        );
        return "";
      }
      if (lhsCType !== compareType && compareType !== "" && compareType !== "void*") {
        lhsExpr = `((${compareType})(${lhsExpr}))`;
      }
      if (rhsCType !== compareType && compareType !== "" && compareType !== "void*") {
        rhsExpr = `((${compareType})(${rhsExpr}))`;
      }
    }
    // For comparison operators with void* result (Error-typed
    // BinOp result), OR when either operand's lowered expression contains
    // a pointer cast, cast both operands to int64_t so pointer-typed
    // operands are compared as integers. Without this, a comparison like
    // `size_t_field == (size_t*)(int64_t)0LL` would compare a size_t
    // with a size_t* (GCC -Wpointer-integer-comparison).
    const opHasPointerCast: boolean =
      isComparison &&
      (lhsExpr.includes("*)") ||
        rhsExpr.includes("*)") ||
        lhsExpr.includes("(void*)") ||
        rhsExpr.includes("(void*)"));
    if (isComparison && (isVoidPtrResult || opHasPointerCast)) {
      lhsExpr = `((int64_t)(${lhsExpr}))`;
      rhsExpr = `((int64_t)(${rhsExpr}))`;
    }
    if (castOperands && isVoidPtrResult) {
      // void* comparison: cast operands to int64_t so gcc treats the
      // comparison as integer comparison.
      lhsExpr = `((int64_t)(${lhsExpr}))`;
      rhsExpr = `((int64_t)(${rhsExpr}))`;
    } else if (castOperands && cTypeName !== "void*" && cTypeName !== "") {
      // Replace Const(Null) operands with the type's zero value to
      // avoid invalid `((double)(NULL))` casts.
      const lhsIsNull: boolean = lhs.kind === "Const" && lhs.value.kind === "Null";
      const rhsIsNull: boolean = rhs.kind === "Const" && rhs.value.kind === "Null";
      // Detect composite-typed operands being cast to a non-pointer
      // primitive result type. Casting a struct/enum/union/sum/etc.
      // to an integer is invalid C — gcc rejects it as `aggregate
      // value used where an integer was expected`. Emit the result
      // type's zero value instead. This occurs when the body
      // typechecker stamps a BinOp's operands as Sum/Struct types
      // (e.g. `item is Text` lowers to `item == false` where `item`
      // is a Sum type — the comparison is semantically a tag check,
      // but the codegen emits a scalar equality).
      const lhsIsComposite: boolean = this.operandIsComposite(lhs);
      const rhsIsComposite: boolean = this.operandIsComposite(rhs);
      if (lhsIsNull || lhsIsComposite || rhsIsNull || rhsIsComposite) {
        this.reportIce(
          "F0903",
          "BinOp operand is Null or composite where a scalar C operator is required",
        );
        return "";
      }
      lhsExpr = this.castToTypeUnlessNoop(lhs, lhsExpr, cTypeName);
      rhsExpr = this.castToTypeUnlessNoop(rhs, rhsExpr, cTypeName);
    }
    switch (op) {
      case "Add":
        return this.emitCheckedArith("add", cTypeName, lhsExpr, rhsExpr, "+");
      case "Sub":
        return this.emitCheckedArith("sub", cTypeName, lhsExpr, rhsExpr, "-");
      case "Mul":
        return this.emitCheckedArith("mul", cTypeName, lhsExpr, rhsExpr, "*");
      case "Div":
        return this.emitCheckedArith("div", cTypeName, lhsExpr, rhsExpr, "/");
      case "Rem":
        return this.emitCheckedArith("rem", cTypeName, lhsExpr, rhsExpr, "%");
      case "AddChecked":
        return this.emitCheckedArith("add", cTypeName, lhsExpr, rhsExpr, "+", true);
      case "SubChecked":
        return this.emitCheckedArith("sub", cTypeName, lhsExpr, rhsExpr, "-", true);
      case "MulChecked":
        return this.emitCheckedArith("mul", cTypeName, lhsExpr, rhsExpr, "*", true);
      case "WrapAdd":
        return this.emitWrapArith("wrap_add", cTypeName, lhsExpr, rhsExpr);
      case "WrapSub":
        return this.emitWrapArith("wrap_sub", cTypeName, lhsExpr, rhsExpr);
      case "WrapMul":
        return this.emitWrapArith("wrap_mul", cTypeName, lhsExpr, rhsExpr);
      case "BitAnd":
        return `(${lhsExpr} & ${rhsExpr})`;
      case "BitOr":
        return `(${lhsExpr} | ${rhsExpr})`;
      case "BitXor":
        return `(${lhsExpr} ^ ${rhsExpr})`;
      case "Shl":
        return this.emitShiftArith("shl", cTypeName, lhsExpr, rhsExpr);
      case "Shr":
        return this.emitShiftArith("shr", cTypeName, lhsExpr, rhsExpr);
      case "Eq":
        return `(${lhsExpr} == ${rhsExpr})`;
      case "Ne":
        return `(${lhsExpr} != ${rhsExpr})`;
      case "Lt":
        return `(${lhsExpr} < ${rhsExpr})`;
      case "Le":
        return `(${lhsExpr} <= ${rhsExpr})`;
      case "Gt":
        return `(${lhsExpr} > ${rhsExpr})`;
      case "Ge":
        return `(${lhsExpr} >= ${rhsExpr})`;
      case "And":
        return `(${lhsExpr} && ${rhsExpr})`;
      case "Or":
        return `(${lhsExpr} || ${rhsExpr})`;
    }
  }

  /**
   * Emit a wrapping arithmetic helper call (`+%`/`-%`/`*%`, Spec §7.7:
   * two's-complement reduction into the operand width) for the given
   * integer C type. Wrapping ops are integer-only — a non-integer type
   * reaching here is a codegen ICE, never a raw-operator fallback.
   *
   * @param op        - Helper op name (`"wrap_add"`, `"wrap_sub"`,
   *                    `"wrap_mul"`).
   * @param cTypeName - Destination C type name.
   * @param lhsExpr   - Lowered left operand.
   * @param rhsExpr   - Lowered right operand.
   * @returns The C expression text.
   */
  private emitWrapArith(
    op: "wrap_add" | "wrap_sub" | "wrap_mul",
    cTypeName: string,
    lhsExpr: string,
    rhsExpr: string,
  ): string {
    const suffixRes: LookupResult<string> = this.arithHelperSuffix(cTypeName);
    if (!suffixRes.ok) {
      this.reportUnresolvedCallee?.(
        "F0903",
        `wrapping arithmetic ${op} on non-integer type ${cTypeName}`,
      );
      return "";
    }
    return `_aster_${op}_${suffixRes.value}(${lhsExpr}, ${rhsExpr})`;
  }

  /**
   * Map a C primitive type name to the `_aster_*_<suffix>` helper suffix
   * used by {@link RuntimeHeaders} checked-arithmetic helpers.
   *
   * @param cTypeName - The C type name (e.g. `"int32_t"`, `"size_t"`).
   * @returns The helper suffix, or `NotFound` when the type is not an
   *          integer width with a dedicated helper.
   */
  private arithHelperSuffix(cTypeName: string): LookupResult<string> {
    return checkedArithHelperSuffix(cTypeName);
  }

  /**
   * Emit a checked arithmetic helper call for the given C type, falling
   * back to a raw C operator only for non-integer types (floats, etc.).
   *
   * @param op         - Helper op name (`"add"`, `"sub"`, …).
   * @param cTypeName  - Destination C type name.
   * @param lhsExpr    - Lowered left operand.
   * @param rhsExpr    - Lowered right operand.
   * @param rawOp      - Raw C operator used as the non-integer fallback.
   * @param forceHelper - When true, fall back to the i64 helper rather
   *                      than a raw operator if the type is unknown.
   * @returns The C expression text.
   */
  private emitCheckedArith(
    op: string,
    cTypeName: string,
    lhsExpr: string,
    rhsExpr: string,
    rawOp: string,
    forceHelper: boolean = false,
  ): string {
    const suffixRes: LookupResult<string> = this.arithHelperSuffix(cTypeName);
    if (suffixRes.ok) {
      return `_aster_${op}_${suffixRes.value}(${lhsExpr}, ${rhsExpr})`;
    }
    if (forceHelper) {
      return `_aster_${op}_i64(${lhsExpr}, ${rhsExpr})`;
    }
    return `(${lhsExpr} ${rawOp} ${rhsExpr})`;
  }

  /**
   * Intercept an arithmetic intrinsic call (`+`, `-`, `*`, `/`, `%`,
   * `<<`, `>>`, `+%`, `-%`, `*%`) and emit a checked helper call
   * using the operand type information (§17.11 / §1.1).
   *
   * This is called BEFORE the IntrinsicRegistry callback so that the
   * checked helpers (`_aster_add_i32`, `_aster_div_u64`, etc.) are used
   * instead of the raw C operators the IntrinsicRegistry emits. Without
   * this interception, `@intrinsic("+")` calls (reached via generic-call
   * monomorphization or vtable dispatch) would bypass the overflow /
   * division-by-zero / shift-range checks mandated by §1.1.
   *
   * Delegates to the shared {@link lowerCheckedArithHelper} — the single
   * source of truth also used by the vtable trampoline builder's
   * existential-slot inlining.
   *
   * @param intrinsicName - The intrinsic name (e.g. `"+"`, `"<<"`).
   * @param args          - The lowered C expression arguments.
   * @param argTypeIds    - The TypeIds of the arguments.
   * @returns The checked helper C expression, or `NotFound` if the intrinsic
   *          is not an arithmetic intrinsic or the operand type is unknown.
   */
  private lowerCheckedArithIntrinsic(
    intrinsicName: string,
    args: readonly string[],
    argTypeIds: readonly TypeId[],
  ): LookupResult<string> {
    return lowerCheckedArithHelper(this.interner, this.layout, intrinsicName, args, argTypeIds);
  }

  /**
   * Emit a shift helper call with out-of-range checking for the given
   * integer C type. Falls back to the i64 helper when the type is not
   * a known integer width.
   *
   * @param op        - `"shl"` or `"shr"`.
   * @param cTypeName - Destination C type name.
   * @param lhsExpr   - Lowered left operand.
   * @param rhsExpr   - Lowered shift amount.
   * @returns The C expression text.
   */
  private emitShiftArith(
    op: "shl" | "shr",
    cTypeName: string,
    lhsExpr: string,
    rhsExpr: string,
  ): string {
    const suffixRes: LookupResult<string> = this.arithHelperSuffix(cTypeName);
    const resolved: string = suffixRes.ok ? suffixRes.value : "i64";
    return `_aster_${op}_${resolved}(${lhsExpr}, ${rhsExpr})`;
  }

  /**
   * Extract the `TypeId` of an operand. For `Const` operands, this is
   * the constant's own `.type` field; for `Use` operands, this is the
   * referenced local's type from the shared `localTypes` map.
   *
   * @param op - The operand to inspect.
   * @returns The operand's `TypeId`, or `NotFound` if not available.
   */
  private operandTypeId(op: Operand): LookupResult<TypeId> {
    switch (op.kind) {
      case "Const": {
        const val = op.value;
        if (val.kind === "Int" || val.kind === "Float" || val.kind === "Null") {
          return ok<TypeId, NotFound>(val.type);
        }
        if (val.kind === "Bool") {
          return ok<TypeId, NotFound>(this.interner.intern(primType("Bool")));
        }
        if (val.kind === "Char") {
          return ok<TypeId, NotFound>(this.interner.intern(primType("Char")));
        }
        if (val.kind === "Str" || val.kind === "Bytes") {
          return ok<TypeId, NotFound>(
            this.interner.intern({ kind: "Span", elem: this.interner.intern(primType("U8")) }),
          );
        }
        if (val.kind === "GlobalRef") {
          return ok<TypeId, NotFound>(val.type);
        }
        return notFound<TypeId>();
      }
      case "Use": {
        const baseType: TypeId | undefined = this.localTypes.get(op.place.local);
        if (baseType === undefined) {
          return notFound<TypeId>();
        }
        return ok<TypeId, NotFound>(
          this.projectTypeThroughProjections(baseType, op.place.projections),
        );
      }
    }
  }

  /**
   * Walk a projection chain starting from a base `TypeId` and return
   * the projected `TypeId` after applying all projections.
   *
   * @param srcType     - The base type (before projections).
   * @param projections - The projection chain to walk.
   * @returns The projected type after applying all projections, or
   *          `srcType` if any step's type cannot be determined.
   */
  public projectTypeThroughProjections(
    srcType: TypeId,
    projections: readonly Projection[],
  ): TypeId {
    let currentType: TypeId = srcType;
    for (const proj of projections) {
      const nextTypeResult: Result<TypeId, ProjectionTypeReason> = this.projectOneType(
        currentType,
        proj,
      );
      if (!nextTypeResult.ok) {
        if (proj.kind === "Downcast") {
          this.reportIce("F0903", "unlowered Downcast in projection type walk");
        }
        return currentType;
      }
      currentType = nextTypeResult.value;
    }
    return currentType;
  }

  /**
   * Apply a single projection to a type and return the projected type.
   *
   * @param typeId - The current type (before the projection).
   * @param proj   - The projection to apply.
   * @returns `Ok` with the projected type, or `Err` with the
   *          projection-skip reason.
   */
  public projectOneType(typeId: TypeId, proj: Projection): Result<TypeId, ProjectionTypeReason> {
    switch (proj.kind) {
      case "Field":
        return this.fieldTypeByIndex(typeId, proj.index);
      case "Deref": {
        const repr: TypeRepr = this.interner.resolve(typeId);
        if (repr.kind === "Ref" || repr.kind === "Ptr") {
          return ok(repr.inner);
        }
        return err("NotRefOrPtr");
      }
      case "Index": {
        const repr: TypeRepr = this.interner.resolve(typeId);
        let innerRepr: TypeRepr = repr;
        while (innerRepr.kind === "Ref" || innerRepr.kind === "Ptr") {
          innerRepr = this.interner.resolve(innerRepr.inner);
        }
        if (innerRepr.kind === "Array") {
          return ok(innerRepr.elem);
        }
        if (innerRepr.kind === "Span") {
          return ok(innerRepr.elem);
        }
        return err("UnsupportedProjection");
      }
      case "Subslice": {
        const repr: TypeRepr = this.interner.resolve(typeId);
        let innerRepr: TypeRepr = repr;
        while (innerRepr.kind === "Ref" || innerRepr.kind === "Ptr") {
          innerRepr = this.interner.resolve(innerRepr.inner);
        }
        if (innerRepr.kind === "Array" || innerRepr.kind === "Span") {
          return ok(this.interner.intern({ kind: "Span", elem: innerRepr.elem }));
        }
        return err("UnsupportedProjection");
      }
      case "Downcast": {
        const repr: TypeRepr = this.interner.resolve(typeId);
        let innerRepr: TypeRepr = repr;
        while (innerRepr.kind === "Ref" || innerRepr.kind === "Ptr") {
          innerRepr = this.interner.resolve(innerRepr.inner);
        }
        if (innerRepr.kind === "Sum") {
          const armType: TypeId | undefined = innerRepr.arms[proj.variantIndex];
          if (armType !== undefined) {
            return ok(armType);
          }
        }
        if (innerRepr.kind === "Enum" || innerRepr.kind === "EnumVariant") {
          const enumDefId: DefId =
            innerRepr.kind === "Enum" ? innerRepr.defId : innerRepr.enumDefId;
          const enumArgs: readonly TypeId[] = innerRepr.args;
          const sig: Signature = this.checker.signatureOf(enumDefId);
          const variant = sig.fields[proj.variantIndex];
          if (variant === undefined) {
            return err("UnsupportedProjection");
          }
          let payloadTy: TypeRepr = variant.ty;
          if (enumArgs.length > 0 && sig.genericParams.length > 0) {
            payloadTy = this.layout.instantiatedFieldType(
              enumDefId,
              enumArgs,
              payloadTy,
              proj.variantIndex,
            );
          }
          return ok(this.interner.intern(payloadTy));
        }
        return err("UnsupportedProjection");
      }
    }
  }

  /**
   * Look up a field's TypeId by its 0-based index within a composite type.
   * Strips Ref/Ptr indirection first.
   *
   * @param typeId - The composite type's TypeId.
   * @param index  - The 0-based field index.
   * @returns `Ok` with the field's TypeId, or `Err` with the lookup-skip reason.
   */
  public fieldTypeByIndex(typeId: TypeId, index: number): Result<TypeId, ProjectionTypeReason> {
    const repr: TypeRepr = this.interner.resolve(typeId);
    let innerRepr: TypeRepr = repr;
    while (innerRepr.kind === "Ref" || innerRepr.kind === "Ptr") {
      innerRepr = this.interner.resolve(innerRepr.inner);
    }
    if (innerRepr.kind === "Span") {
      if (index === 0) {
        return ok(this.interner.intern({ kind: "Ptr", inner: innerRepr.elem }));
      }
      if (index === 1) {
        return ok(this.interner.intern(primType("Usize")));
      }
      return err("IndexOutOfRange");
    }
    if (innerRepr.kind === "Maybe") {
      const payloadRepr: TypeRepr = this.interner.resolve(innerRepr.inner);
      const niche: boolean = payloadRepr.kind === "Ptr" || payloadRepr.kind === "Ref";
      if (niche) {
        if (index === 0) {
          return ok(innerRepr.inner);
        }
        return err("IndexOutOfRange");
      }
      if (index === 0) {
        return ok(this.interner.intern(primType("U8")));
      }
      if (index === 1) {
        return ok(innerRepr.inner);
      }
      return err("IndexOutOfRange");
    }
    if (innerRepr.kind === "StructRecord") {
      const sortedNames: string[] = Array.from(innerRepr.fields.keys()).sort();
      if (index < 0 || index >= sortedNames.length) {
        return err("IndexOutOfRange");
      }
      const fieldName: string = sortedNames[index]!;
      const fieldType: TypeId | undefined = innerRepr.fields.get(fieldName);
      if (fieldType === undefined) {
        return err("FieldMissing");
      }
      return ok(fieldType);
    }
    if (innerRepr.kind === "Tuple") {
      if (index < 0 || index >= innerRepr.elems.length) {
        return err("IndexOutOfRange");
      }
      return ok(innerRepr.elems[index]!);
    }
    if (innerRepr.kind === "EnumVariant") {
      const enumSig: Signature = this.checker.signatureOf(innerRepr.enumDefId);
      const variant: (typeof enumSig.fields)[number] | undefined = enumSig.fields.find(
        (fi) => fi.name === innerRepr.variantName,
      );
      if (variant === undefined) {
        return err("FieldMissing");
      }
      const payloadTy: TypeRepr = variant.ty;
      if (payloadTy.kind === "StructRecord") {
        const sortedNames: string[] = Array.from(payloadTy.fields.keys()).sort();
        if (index < 0 || index >= sortedNames.length) {
          return err("IndexOutOfRange");
        }
        const payloadFieldName: string = sortedNames[index]!;
        const payloadFieldType: TypeId | undefined = payloadTy.fields.get(payloadFieldName);
        if (payloadFieldType === undefined) {
          return err("FieldMissing");
        }
        return ok(payloadFieldType);
      }
      if (payloadTy.kind === "Tuple") {
        if (index < 0 || index >= payloadTy.elems.length) {
          return err("IndexOutOfRange");
        }
        return ok(payloadTy.elems[index]!);
      }
      if (index === 0) {
        return ok(this.interner.intern(payloadTy));
      }
      return err("IndexOutOfRange");
    }
    if (
      innerRepr.kind === "Struct" ||
      innerRepr.kind === "Enum" ||
      innerRepr.kind === "Union" ||
      innerRepr.kind === "Opaque"
    ) {
      const sig: Signature = this.checker.signatureOf(innerRepr.defId);
      if (index < 0 || index >= sig.fields.length) {
        return err("IndexOutOfRange");
      }
      // Instantiate the field type: substitute generic type arguments
      // AND evaluate const-generic array lengths (e.g. `[T; Rows*Cols]`
      // → `[F32; 16]`) so projections on parameterized structs (e.g.
      // `Matrix[F32,4,4].data`) yield the concrete field type. Using
      // bare `substituteTypeVarsForCodegen` would leave const-generic
      // array lengths as the `0n` sentinel, causing
      // `_aster_bounds_check` to panic on every access.
      let fieldTy: TypeRepr = sig.fields[index]!.ty;
      if (innerRepr.args.length > 0 && sig.genericParams.length > 0) {
        fieldTy = this.layout.instantiatedFieldType(
          innerRepr.defId,
          innerRepr.args,
          fieldTy,
          index,
        );
      }
      return ok(this.interner.intern(fieldTy));
    }
    return err("NotComposite");
  }

  /**
   * A stricter variant of {@link operandTypeId} that returns
   * `LookupResult<TypeId>` (rather than `TypeId | undefined`) so
   * callers can use it in non-`Result`-returning control flow without
   * tripping the `no-restricted-syntax` rule that bans `return
   * undefined`/`return null`.
   *
   * Used by {@link lowerAggregate} to decide whether to wrap an
   * operand in `{ ... }` for sub-initialization. Also exposed
   * publicly so the statement lowering ({@link CStmtLowering}) can
   * determine an operand's type for Call argument coercion.
   *
   * @param op - The operand to inspect.
   * @returns The operand's `TypeId`, or `NotFound` if not available.
   */
  public operandTypeIdStrict(op: Operand): LookupResult<TypeId> {
    return this.operandTypeId(op);
  }

  /**
   * Lower a unary operator.
   *
   * `Neg` on an integer result type emits the same checked subtraction
   * helper the binary `-` lowering uses (§17.11): `-x` is `0 - x`, and
   * negating the type's most-negative value (or any non-zero unsigned
   * value) is integer overflow, which Spec §7.7 requires to trap
   * deterministically — plain C `(-x)` is signed-negation undefined
   * behavior for the most-negative value and silently wraps for
   * unsigned operands. Float result types keep the plain IEEE 754 sign
   * flip, which cannot overflow.
   *
   * @param op      - The unary operator.
   * @param operand - The operand.
   * @param type    - The result type of the `UnaryOp` rvalue.
   * @returns The C expression text.
   */
  private lowerUnaryOp(op: UnaryOp, operand: Operand, type: TypeId): string {
    const expr: string = this.lowerOperand(operand);
    switch (op) {
      case "Neg": {
        // Route integer negation through the checked-subtract helper so
        // the overflow trap matches binary `-` and the CTFE's
        // range-checked fold (the CTFE evaluates `Neg` against the same
        // result type). Non-integer (float) and unknown/Error result
        // types keep the plain sign flip: IEEE 754 negation cannot
        // overflow, and Error-typed operands are already poisoned
        // translations.
        const typeRepr: TypeRepr = this.interner.resolve(type);
        if (typeRepr.kind === "Primitive") {
          const cTypeName: string = this.layout.layoutOf(type).cTypeName;
          const suffixRes: LookupResult<string> = this.arithHelperSuffix(cTypeName);
          if (suffixRes.ok) {
            return `_aster_sub_${suffixRes.value}(0, ${expr})`;
          }
        }
        return `(-${expr})`;
      }
      case "Not":
        return `(!${expr})`;
      case "BitNot":
        return `(~${expr})`;
    }
  }

  /**
   * Lower a cast expression.
   *
   * Per Master Plan §17.12, a MIR `Cast` reinterprets a value's static
   * type without changing its runtime representation. Scalar-to-scalar
   * casts emit as C casts. A scalar-to-composite or otherwise
   * inexpressible mapping is `fatal` `F0903`.
   *
   * @param operand - The value being cast.
   * @param type    - The target type.
   * @returns The C expression text.
   */
  private lowerCast(operand: Operand, type: TypeId): string {
    const record = this.layout.layoutOf(type);
    const operandExpr: string = this.lowerOperand(operand);
    const opTypeRes: LookupResult<TypeId> = this.operandTypeId(operand);
    if (this.isCompositeType(type)) {
      if (opTypeRes.ok && this.isCompositeType(opTypeRes.value)) {
        const opLayout = this.layout.layoutOf(opTypeRes.value);
        if (
          opLayout.cTypeName === record.cTypeName ||
          this.enumVariantTypesCompatible(opTypeRes.value, type)
        ) {
          return operandExpr;
        }
      }
      this.reportIce(
        "F0903",
        `Cast to composite ${record.cTypeName} from an incompatible source` +
          (opTypeRes.ok
            ? ` (src ${this.interner.resolve(opTypeRes.value).kind} ${this.layout.layoutOf(opTypeRes.value).cTypeName})`
            : " (src type unknown)"),
      );
      return "";
    }
    if (
      operandExpr.includes("unresolved callee") ||
      operandExpr.includes("__aster_unresolved_callee__") ||
      operandExpr === "NULL"
    ) {
      const targetRepr: TypeRepr = this.interner.resolve(type);
      const isTargetPointer: boolean = targetRepr.kind === "Ref" || targetRepr.kind === "Ptr";
      if (!isTargetPointer) {
        this.reportIce("F0903", "Cast of unresolved/NULL operand to a non-pointer type");
        return "";
      }
      return `NULL`;
    }
    if (operand.kind === "Const" && operand.value.kind === "Null") {
      const targetReprN: TypeRepr = this.interner.resolve(type);
      if (targetReprN.kind === "Ref" || targetReprN.kind === "Ptr") {
        return "NULL";
      }
      this.reportIce("F0903", "Cast of Const Null to a non-pointer type");
      return "";
    }
    const targetRepr: TypeRepr = this.interner.resolve(type);
    const isTargetPointer: boolean =
      targetRepr.kind === "Ref" ||
      targetRepr.kind === "Ptr" ||
      record.cTypeName === "void*" ||
      record.cTypeName.endsWith("*");
    if (isTargetPointer) {
      const opTypeRes2: LookupResult<TypeId> = this.operandTypeId(operand);
      if (opTypeRes2.ok) {
        const opRepr: TypeRepr = this.interner.resolve(opTypeRes2.value);
        const isFloat: boolean =
          opRepr.kind === "Primitive" && (opRepr.prim === "F32" || opRepr.prim === "F64");
        if (isFloat) {
          this.reportIce("F0903", "Cast of float to a pointer type");
          return "";
        }
      }
    }
    if (!isTargetPointer && !this.isCompositeType(type) && operand.kind === "Use") {
      const opTypeRes3: LookupResult<TypeId> = this.operandTypeId(operand);
      if (opTypeRes3.ok) {
        const opRepr: TypeRepr = this.interner.resolve(opTypeRes3.value);
        const isOpAggregate: boolean =
          opRepr.kind === "Void" || this.isCompositeType(opTypeRes3.value);
        if (isOpAggregate) {
          this.reportIce("F0903", "Cast of aggregate to a non-pointer primitive");
          return "";
        }
      }
    }
    const expr: string = operandExpr;
    if (expr === "NULL") {
      if (isTargetPointer) {
        return "NULL";
      }
      this.reportIce("F0903", "Cast of NULL to a non-pointer type");
      return "";
    }
    let isOpPointer = false;
    if (operand.kind === "Use") {
      const opType: TypeId | undefined = this.localTypes.get(operand.place.local);
      if (opType !== undefined) {
        const opLayout = this.layout.layoutOf(opType);
        isOpPointer = opLayout.cTypeName === "void*" || opLayout.cTypeName.endsWith("*");
        // Per Master Plan §17.12: also recognise the operand
        // as a pointer when its Aster type is Ref or Ptr, even if the C
        // type name does not end with `*` (e.g. a typedef to a pointer).
        // This ensures pointer-to-pointer casts emit a direct C cast
        // `((target_type)(expr))` instead of going through `uintptr_t`,
        // which would break layout-compatible bit-casts like
        // `addr(span_val) as ptr Text`.
        if (!isOpPointer) {
          const opRepr: TypeRepr = this.interner.resolve(opType);
          if (opRepr.kind === "Ref" || opRepr.kind === "Ptr") {
            isOpPointer = true;
          }
        }
      }
    }
    if (isTargetPointer && !isOpPointer) {
      return `((${record.cTypeName})((uintptr_t)(${expr})))`;
    }
    if (!isTargetPointer && isOpPointer && !this.isCompositeType(type)) {
      return `((${record.cTypeName})((uintptr_t)(${expr})))`;
    }
    // A cast whose source C type already equals the
    // target C type is a semantic no-op — emit the operand bare. This
    // sits after every validation branch above, all of which compare
    // against DIFFERENT C types (float→pointer, aggregate→primitive,
    // NULL markers) and therefore can never be bypassed by an
    // equal-C-type skip.
    if (operand.kind === "Use" || operand.kind === "Const") {
      const opCTypeRes: LookupResult<string> = this.operandCTypeNameIfKnown(operand);
      if (opCTypeRes.ok && opCTypeRes.value === record.cTypeName) {
        return expr;
      }
    }
    return `((${record.cTypeName})${expr})`;
  }

  /**
   * Wrap an expression in a C cast to `cTypeName` unless the operand's
   * own C type is already exactly that type.
   *
   * The cast is load-bearing whenever the widths differ (narrowing /
   * widening), when the operand type is unknown (the conservative
   * fallback keeps the cast), and for pointer↔integer conversions —
   * all of which have distinct C type names, so the exact-equality
   * check cannot elide a conversion that changes representation.
   *
   * @param operand   - The MIR operand (for C-type lookup).
   * @param expr      - The already-lowered operand expression.
   * @param cTypeName - The target C type name.
   * @returns The (possibly un-wrapped) expression.
   */
  private castToTypeUnlessNoop(operand: Operand, expr: string, cTypeName: string): string {
    const opCTypeRes: LookupResult<string> = this.operandCTypeNameIfKnown(operand);
    if (opCTypeRes.ok && opCTypeRes.value === cTypeName) {
      return expr;
    }
    return `((${cTypeName})(${expr}))`;
  }

  /**
   * Emit a zero-value C literal for the given type.
   *
   * Used by {@link lowerCast}, {@link lowerBinOp}, and the statement
   * lowering's {@link CStmtLowering.lowerReturn} when an operand is
   * `Const(Null)` and the target type is a non-pointer primitive.
   * Casting `NULL` (which is `void*`) to a non-pointer primitive is
   * invalid C, so we emit the type's typed zero literal instead:
   *
   *  - Float types (`F32`/`F64`): `0.0` (with `f` suffix for F32)
   *  - Other primitives (`I8`/`I16`/`I32`/`I64`/`U*`/`Bool`/`Char`/`Nat`): `0`
   *  - Pointer types (`Ref`/`Ptr`): `NULL`
   *  - Composite types: `((type){ 0 })` (zero-init compound literal)
   *
   * @param typeId - The target type.
   * @returns The C zero-value literal for the type.
   */
  public lowerZeroValue(typeId: TypeId): string {
    const repr: TypeRepr = this.interner.resolve(typeId);
    switch (repr.kind) {
      case "Primitive": {
        if (repr.prim === "F32") {
          return "0.0f";
        }
        if (repr.prim === "F64") {
          return "0.0";
        }
        return "0";
      }
      case "Ref":
      case "Ptr":
        return "NULL";
      case "Struct":
      case "Enum":
      case "EnumVariant":
      case "Union":
      case "Tuple":
      case "Array":
      case "Span":
      case "StructRecord":
      case "Any": {
        const record = this.layout.layoutOf(typeId);
        return `((${record.cTypeName}){ 0 })`;
      }
      case "Opaque": {
        const record = this.layout.layoutOf(typeId);
        return `((${record.cTypeName}){ 0 })`;
      }
      case "Void":
        return "((void)0)";
      case "Fn": {
        // Per Master Plan §17.7, a zero-initialized closure struct is
        // `((fn_type){ 0 })`. The C codegen registers a concrete
        // ClosureSite at the placeholder `Assign Const Null` site so
        // this branch only fires for genuine zero-initialization.
        const record = this.layout.layoutOf(typeId);
        return `((${record.cTypeName}){ 0 })`;
      }
      case "Sum": {
        // A Sum has a real C layout — the zero value is the
        // all-zero struct (tag 0 = the first arm with a zeroed payload),
        // not a bare `0` (invalid C for a struct-typed destination and
        // silently wrong data where a cast absorbed it).
        const record = this.layout.layoutOf(typeId);
        return `((${record.cTypeName}){ 0 })`;
      }
      case "Task":
      case "MutBypass":
      case "Maybe": {
        // All three are struct-layout wrappers — the zero value
        // is the zeroed struct, never a bare `0`.
        const record = this.layout.layoutOf(typeId);
        return `((${record.cTypeName}){ 0 })`;
      }
      case "TypeVar":
        // F0907: an unsubstituted TypeVar reached C layout (CodegenIce).
        this.reportIce("F0907", "zero value requested for an unsubstituted TypeVar at codegen");
        return "0";
      case "Error":
        // F0906: Error-typed (poison) value at codegen (CodegenIce).
        this.reportIce("F0906", "zero value requested for an Error-typed value at codegen");
        return "0";
      case "Never":
        // Never-typed values are unreachable by construction (the panic
        // landing / noreturn paths own them); a bare 0 is never consumed.
        return "0";
    }
  }

  /**
   * Lower a `ref` expression (borrow).
   *
   * When the borrowed place's lowered expression is not an
   * lvalue (e.g. `NULL` from a Null constant), `&NULL` is invalid C.
   * That is `fatal` `F0903`.
   *
   * Per Master Plan §17.12: When the borrowed place's type
   * is `Ref<T>` or `Ptr<T>` (the place already holds a pointer value),
   * and the place has no projections (whole-local borrow), taking
   * `&(ptr_local)` gives a pointer-to-pointer. This is incorrect for
   * the `addr(x) as ptr T` pattern — the intent is to obtain the
   * pointer value itself for a layout-compatible bit-cast, not to
   * create a double indirection. In this case, emit the place
   * expression directly (the pointer value) instead of `&(place)`.
   */
  private lowerRef(place: Place): string {
    const placeExpr: string = this.lowerPlace(place);
    const isNonLvalue: boolean =
      placeExpr === "0" ||
      placeExpr === "NULL" ||
      /^-?\d+$/.test(placeExpr) ||
      placeExpr.includes("NULL");
    if (isNonLvalue) {
      this.reportIce("F0903", `ref of non-lvalue place: ${placeExpr}`);
      return "";
    }
    // Per Master Plan §17.12: when the place's type is
    // already a pointer (Ref or Ptr) and the place has no projections,
    // the place already holds an address. Taking `&(ptr_local)` would
    // create a pointer-to-pointer, which is wrong for the
    // `addr(x) as ptr T` bit-cast pattern. Emit the place expression
    // directly — it IS the address.
    if (place.projections.length === 0) {
      const placeType: TypeId | undefined = this.localTypes.get(place.local);
      if (placeType !== undefined) {
        const repr: TypeRepr = this.interner.resolve(placeType);
        if (repr.kind === "Ref" || repr.kind === "Ptr") {
          return placeExpr;
        }
      }
    }
    return `(&${placeExpr})`;
  }

  /**
   * Lower a `ptr` expression (raw pointer cast).
   */
  private lowerPtr(place: Place): string {
    return `((void*)${this.lowerPlace(place)})`;
  }

  /**
   * Lower a `len` expression.
   *
   * Per Spec §4.1, `Span[T]` is a fat-pointer view `{ data_ptr, len }`
   * and `Bytes` is structurally `Span[U8]`. The `len` field yields
   * `Usize`. The MIR `Len` rvalue is emitted by the CfgBuilder's
   * `lowerPathExpr` for 2-segment paths like `bytes.len` (where
   * `bytes: ref Span[Byte]` or `bytes: Span[Byte]`).
   *
   * Auto-dereferences through `Ref<T>` / `Ptr<T>` bases: when the
   * operand is a `Use` of a local whose type lowers to a C pointer
   * (because the source type was `ref Span[T]` or `ptr Span[T]`),
   * emits `(${expr}->len)` (arrow access) instead of
   * `(${expr}.len)` (dot access). Without this, gcc rejects the
   * expression with `error: <expr> is a pointer; did you mean to
   * use '->'?`.
   *
   * @param operand - The operand whose `.len` field is being read.
   * @returns The C expression for the field access.
   */
  private lowerLen(operand: Operand): string {
    const expr: string = this.lowerOperand(operand);
    const opTypeRes: LookupResult<TypeId> = this.operandTypeId(operand);
    if (opTypeRes.ok) {
      const repr: TypeRepr = this.interner.resolve(opTypeRes.value);
      if (repr.kind === "Ref" || repr.kind === "Ptr") {
        return `(${expr}->len)`;
      }
    }
    return `(${expr}.len)`;
  }

  /**
   * Lower a `discriminant` expression (enum tag read).
   */
  private lowerDiscriminant(operand: Operand): string {
    const expr: string = this.lowerOperand(operand);
    const opTypeRes: LookupResult<TypeId> = this.operandTypeId(operand);
    let isPtrAccess: boolean = false;
    let valueType: TypeId | undefined = opTypeRes.ok ? opTypeRes.value : undefined;
    if (valueType !== undefined) {
      let repr: TypeRepr = this.interner.resolve(valueType);
      if (repr.kind === "Ref" || repr.kind === "Ptr") {
        isPtrAccess = true;
        valueType = repr.inner;
        repr = this.interner.resolve(valueType);
      }
      // Niche Maybe[ptr T]: NULL = none, non-NULL = some. Encode as
      // a 0/1 tag so Branch Eq comparisons stay uniform (§17.4).
      if (repr.kind === "Maybe") {
        const innerLayout = this.layout.layoutOf(repr.inner);
        if (innerLayout.cTypeName.endsWith("*")) {
          const ptrAccess: string = isPtrAccess ? `${expr}->_ptr` : `${expr}._ptr`;
          return `((uint8_t)((${ptrAccess}) != ((void*)0)))`;
        }
      }
    }
    return isPtrAccess ? `(${expr}->_tag)` : `(${expr}._tag)`;
  }

  /**
   * Lower an `Aggregate` rvalue (struct/tuple/array construction).
   *
   * Per Master Plan §17.11, an `Aggregate` constructs a composite value
   * from one operand per top-level field. The C initializer emitted
   * here mirrors the struct's field order exactly.
   *
   * When a field's declared type is itself a composite (struct, span,
   * tuple, array, union, enum, StructRecord) AND the operand provided
   * for that field is a single scalar expression (e.g. a pointer for a
   * `Span[U8]` field whose `len` was not separately lowered by Phase 7),
   * the operand is wrapped in `{ ... }` so the C compiler treats it as a
   * sub-initializer for the composite field rather than flat-filling
   * the next leaf field. Without this wrapping, gcc would assign the
   * operand to the composite's first leaf field, then assign the
   * *next* operand to the composite's second leaf field, producing
   * type-mismatch errors when the next operand is the *next* top-level
   * field (e.g. assigning `FormatOptions` to `Span.len`).
   */
  private lowerAggregate(ty: TypeId, fields: readonly Operand[]): string {
    const tyRepr: TypeRepr = this.interner.resolve(ty);
    if (tyRepr.kind === "Error") {
      // The previous lowering GUESSED the
      // aggregate's concrete type from the first non-Error field operand
      // (and silently emitted `((void*){ 0 })` for the zero-field case).
      // A guessed type is the silent-wrong-data class — the field layout
      // of the guess can disagree with the destination local's actual
      // type. An Error-stamped Aggregate at codegen is a
      // checker-contract violation: Phase 7 must stamp the aggregate's
      // concrete type.
      this.reportIce(
        "F0903",
        `aggregate literal declared type is Error (poison) at C codegen (${fields.length} field operands); the previous lowering guessed the first non-Error field operand's type — Phase 7 must stamp the aggregate's concrete type`,
      );
      return "";
    }
    // The declared type is concrete (the Error case fails closed above);
    // the former operand-type guessing mutated `effectiveType`, so it was
    // a `let` — the value never changes now.
    const effectiveType: TypeId = ty;
    // Enum variant construction (Master Plan §17.4): stamp the parent
    // enum tag. Unit variants have no payload operands; payload-bearing
    // variants pack operands into `_data.<variant>`.
    const effectiveReprEarly: TypeRepr = this.interner.resolve(effectiveType);
    if (effectiveReprEarly.kind === "EnumVariant") {
      return this.lowerEnumVariantAggregate(effectiveReprEarly, fields);
    }
    // Maybe[T] construction (Spec §6.5): empty fields → none; one field → some.
    // Niche (pointer payload): `{ ._ptr = p }` / `{ ._ptr = NULL }`.
    // Tagged: `{ ._tag = some, ._data = v }` / `{ ._tag = none }`.
    if (effectiveReprEarly.kind === "Maybe") {
      return this.lowerMaybeAggregate(effectiveReprEarly, fields);
    }
    // @repr(transparent) (Spec §13.2 / Master Plan §17.4): the wrapper
    // struct is STRIPPED — its C type is a bare typedef of the single
    // non-ZST field's type, so constructing the wrapper IS constructing
    // the inner value. Emit the operand bare (the destination's C type
    // and the operand's type coincide through the typedef).
    if (effectiveReprEarly.kind === "Struct" && this.layout.isTransparentStruct(effectiveType)) {
      if (fields.length === 1) {
        return this.lowerOperand(fields[0]!);
      }
    }
    const record = this.layout.layoutOf(effectiveType);
    const cTypeName: string = record.cTypeName;
    if (fields.length === 0) {
      return `((${cTypeName}){ 0 })`;
    }
    // Detect the body-typechecker bug where an Aggregate's declared
    // type is a primitive (e.g. `int64_t` or `void*`) but the operand
    // count is greater than 1. This is invalid C — you cannot
    // initialize a scalar with multiple values. The body typechecker
    // intended a composite type (e.g. `Span[U8]` with 2 operands:
    // data_ptr + len) but stamped the wrong type. Emit just the first
    // operand cast to the declared primitive type — the subsequent
    // Cast instruction (if any) handles the conversion to the
    // destination local's actual type. If the destination type is a
    // composite, `lowerCast` emits a zero-init compound literal; if
    // the destination type is a pointer/primitive, the cast produces
    // a valid scalar-to-scalar conversion. The remaining operands'
    // data is lost — the proper fix is in Phase 7 (body typechecker
    // should stamp the Aggregate's declared type as `Span[U8]`, not
    // `int64_t`).
    const isPrimitiveMultiOp: boolean = !this.isCompositeType(effectiveType) && fields.length > 1;
    if (isPrimitiveMultiOp) {
      // Fail closed. The previous emission kept only the first
      // operand — "the remaining operands' data is lost" (its own words),
      // a silent wrong-data class for every Text/Bytes-style aggregate
      // the checker mis-stamped as a primitive. The root fix belongs in
      // Phase 7 (stamp the aggregate's declared type as the composite);
      // until that lands, an occurrence here is a loud contract-violation
      // report, never silent data loss.
      this.reportIce(
        "F0903",
        `multi-operand Aggregate declared as primitive type ${cTypeName} (${fields.length} operands); the previous lowering silently kept only the first operand — Phase 7 must stamp the composite type`,
      );
      const firstExpr: string = this.lowerOperand(fields[0]!);
      return `((${cTypeName})${firstExpr})`;
    }
    // Detect the body-typechecker bug where an Aggregate's declared
    // type is a pointer (e.g. `void*`) with exactly 1 operand. This
    // is invalid C — you cannot initialize a pointer with `{ x }`.
    // Emit just the operand (no braces, no cast); the downstream
    // Assign provides the pointer cast.
    const isPointerSingleOp: boolean = !this.isCompositeType(effectiveType) && fields.length === 1;
    if (isPointerSingleOp) {
      return this.lowerOperand(fields[0]!);
    }
    // Compute the per-field TypeIds for the effective composite type,
    // excluding ZST fields (which are stripped from the C layout by
    // §16.2.1 #2). If we can recover a field-type list whose length
    // matches the operand count, we wrap each composite-typed field's
    // operand in `{ ... }` to produce a properly nested C initializer.
    const fieldTypeIds: TypeId[] | null = this.compositeFieldTypes(effectiveType);
    const fieldExprs: string[] = fields.map((f: Operand, idx: number) => {
      // String/byte-string literal → Span[U8] coercion in struct field
      // initializers. When a field's type is Span[U8] and the operand is
      // a string or byte-string literal, construct a proper span literal
      // instead of the raw pointer (which would discard const from the
      // now-const char[] literal pool). Cast through (void*) to avoid
      // -Wdiscarded-qualifiers. The span length is the pooled bytes'
      // count: UTF-8 byte length for text, raw sequence length for
      // byte strings.
      if (
        f.kind === "Const" &&
        (f.value.kind === "Str" || f.value.kind === "Bytes") &&
        fieldTypeIds !== null &&
        idx < fieldTypeIds.length
      ) {
        const fieldRepr: TypeRepr = this.interner.resolve(fieldTypeIds[idx]!);
        if (fieldRepr.kind === "Span") {
          const litPtr: string =
            f.value.kind === "Str"
              ? this.emitStringLiteral(f.value.value)
              : this.emitBytesLiteral(f.value.value);
          const litLen: number =
            f.value.kind === "Str" ? utf8ByteLength(f.value.value) : f.value.value.length;
          return `{ .data_ptr = (uint8_t*)(void*)${litPtr}, .len = (size_t)${litLen} }`;
        }
      }
      if (
        fieldTypeIds !== null &&
        idx < fieldTypeIds.length &&
        this.interner.resolve(fieldTypeIds[idx]!).kind === "Fn" &&
        this.layout.isReprCStruct(effectiveType)
      ) {
        if (f.kind === "Const" && f.value.kind === "GlobalRef") {
          return this.lowerFunctionItemCSymbol(f.value.defId);
        }
        return this.lowerOperand(f);
      }
      const expr: string = this.lowerOperand(f);
      if (fieldTypeIds === null) {
        return expr;
      }
      if (idx >= fieldTypeIds.length) {
        return expr;
      }
      const fieldTypeId: TypeId = fieldTypeIds[idx]!;
      // Always check type match first, regardless of whether the
      // field is composite. If the operand's type matches the
      // field's type, emit the bare expression — gcc will copy
      // the value (scalar or struct) correctly.
      const operandTypeIdRes: LookupResult<TypeId> = this.operandTypeIdStrict(f);
      const operandTypeId: TypeId | null = operandTypeIdRes.ok ? operandTypeIdRes.value : null;
      if (operandTypeId !== null && this.interner.resolve(operandTypeId).kind === "Error") {
        const fnEntry: SymbolEntry | undefined = this.defTable.lookup(this.mirFunc.defId);
        const fnName: string = fnEntry !== undefined ? fnEntry.name : "?";
        this.reportIce(
          "F0906",
          `Aggregate field ${idx} operand is Error in ${fnName} (DefId ${this.mirFunc.defId as number})`,
        );
        return "";
      }
      if (this.interner.resolve(fieldTypeId).kind === "Error") {
        const fnEntry: SymbolEntry | undefined = this.defTable.lookup(this.mirFunc.defId);
        const fnName: string = fnEntry !== undefined ? fnEntry.name : "?";
        this.reportIce(
          "F0906",
          `Aggregate field ${idx} type is Error in ${fnName} (DefId ${this.mirFunc.defId as number})`,
        );
        return "";
      }
      const typesMatch: boolean =
        operandTypeId !== null &&
        ((operandTypeId as number) === (fieldTypeId as number) ||
          this.enumVariantTypesCompatible(operandTypeId, fieldTypeId));
      if (typesMatch) {
        return expr;
      }
      // Same C layout under different TypeIds (e.g. EnumVariant → Enum
      // injection): emit the bare expression so the struct field is
      // initialized as a whole, not brace-elided into `._tag`.
      if (operandTypeId !== null) {
        const opLayoutEarly = this.layout.layoutOf(operandTypeId);
        const fieldLayoutEarly = this.layout.layoutOf(fieldTypeId);
        if (
          opLayoutEarly.cTypeName === fieldLayoutEarly.cTypeName &&
          this.isCompositeType(fieldTypeId)
        ) {
          return expr;
        }
      }
      // Type mismatch. Determine the appropriate coercion:
      const fieldLayout = this.layout.layoutOf(fieldTypeId);
      const fieldIsComposite: boolean = this.isCompositeType(fieldTypeId);
      if (operandTypeId !== null) {
        const opLayout = this.layout.layoutOf(operandTypeId);
        // If the operand is void* (Error type or Ptr<ZST>), emit
        // `{ 0 }` to zero-initialize the field. This avoids gcc
        // errors like "initialization of 'long unsigned int' from
        // 'void *'".
        const isOpVoidPtr: boolean =
          opLayout.cTypeName === "void*" || opLayout.cTypeName.endsWith("*");
        if (isOpVoidPtr && !fieldIsComposite) {
          const isFieldPointer: boolean =
            fieldLayout.cTypeName === "void*" || fieldLayout.cTypeName.endsWith("*");
          if (isFieldPointer) {
            return `((${fieldLayout.cTypeName})((void*)${expr}))`;
          }
          return `((${fieldLayout.cTypeName})((uintptr_t)(${expr})))`;
        }
        if (isOpVoidPtr && fieldIsComposite) {
          this.reportIce(
            "F0903",
            `void* aggregate field operand for composite field ${fieldLayout.cTypeName}`,
          );
          return "";
        }
        // If the operand's C type does not match the field's C type:
        const isFieldPointer: boolean =
          fieldLayout.cTypeName === "void*" || fieldLayout.cTypeName.endsWith("*");
        const isOpPointer: boolean =
          opLayout.cTypeName === "void*" || opLayout.cTypeName.endsWith("*");
        // Pointer-to-pointer mismatch: cast through `void*` to
        // satisfy gcc's type system. This occurs when the field's
        // type is a runtime struct pointer (e.g.
        // `const aster_task_vtable_t*`) but the operand is a
        // user-defined struct pointer (e.g.
        // `_aster_core__TaskVTable_t*`). The C standard allows
        // pointer-to-pointer conversion via `void*`, and the
        // runtime's vtable layout is structurally compatible with
        // the user's vtable (both are function-pointer tables).
        if (isFieldPointer && isOpPointer) {
          return `((${fieldLayout.cTypeName})((void*)${expr}))`;
        }
        // Primitive-to-primitive mismatch (e.g. untyped IntLit I64 into
        // a `Byte`/`U8` array element): emit an explicit C cast so the
        // value is preserved. Previously this path emitted `0`, which
        // zeroed format-string / buffer array literals.
        if (!fieldIsComposite && !isFieldPointer && !isOpPointer) {
          const opRepr: TypeRepr = this.interner.resolve(operandTypeId);
          const fieldRepr: TypeRepr = this.interner.resolve(fieldTypeId);
          if (opRepr.kind === "Primitive" && fieldRepr.kind === "Primitive") {
            return `((${fieldLayout.cTypeName})(${expr}))`;
          }
        }
        // Composite-vs-primitive mismatch after analysis is an ICE
        // (Master Plan §17 / F0903), not a silent zero — unless the
        // field is an anonymous Sum and the operand is one of its arm
        // types: Spec §6.4 injection in the Master Plan §17.4 mandated
        // memset+tag+copy form, never a raw scalar store (invalid C, or
        // inside a brace initializer silently brace-elided into the
        // Sum's tag member). The mandated sequence's pre-statement lines
        // are queued on the expression lowering's pending buffer; the
        // statement lowering (CStmtLowering.lowerAssign) drains it before
        // the consuming assignment line.
        if (opLayout.cTypeName !== fieldLayout.cTypeName) {
          if (this.interner.resolve(fieldTypeId).kind === "Sum") {
            const injectionRes: LookupResult<SumInjectionSequence> = buildSumArmInjection(
              this.interner,
              this.layout,
              fieldTypeId,
              operandTypeId,
              expr,
              f,
              freshInjectionTempName(this.injectionTempCounter),
            );
            if (injectionRes.ok) {
              this.pendingInjectionLines.push(...injectionRes.value.preLines);
              return injectionRes.value.expr;
            }
          }
          this.reportIce(
            "F0903",
            `aggregate ${cTypeName} field[${idx}] type ${fieldLayout.cTypeName} vs operand ${opLayout.cTypeName}`,
          );
          return "";
        }
      }
      // Types match at the C level but not at the TypeId level (e.g.
      // the operand is a Const whose type couldn't be determined
      // precisely). Wrap composite fields in `{ ... }` to initialize
      // the first sub-field; emit bare expr for primitive fields.
      if (!fieldIsComposite) {
        return expr;
      }
      return `{ ${expr} }`;
    });
    // Fixed-size arrays are `{ T _data[N]; }` in C (§17.12). Wrap the
    // element list in an inner `_data` initializer so every element is
    // applied (plain `{ e0, e1, ... }` only brace-elides reliably for
    // some compilers / warning levels).
    const effectiveRepr: TypeRepr = this.interner.resolve(effectiveType);
    if (effectiveRepr.kind === "Array") {
      return `((${cTypeName}){ ._data = { ${fieldExprs.join(", ")} } })`;
    }
    // Copy each referent into `_store_i`. The call site retargets the
    // reference fields at those copies once the tuple sits in the caller.
    const stores = this.layout.refTupleStoreLayouts(effectiveType);
    if (stores !== null && stores.length === fieldExprs.length) {
      const stored: string[] = fieldExprs.map(
        (expr: string, i: number): string => `._${i} = ${expr}, ._store_${i} = *(${expr})`,
      );
      return `((${cTypeName}){ ${stored.join(", ")} })`;
    }
    return `((${cTypeName}){ ${fieldExprs.join(", ")} })`;
  }

  /**
   * Lower an Aggregate whose type is an isolated enum variant
   * (Master Plan §17.4 variant injection).
   *
   * Builds the MANDATED injection sequence: a clean-zeroed parent-enum
   * temp (`memset`), the `._tag` stamp, and the payload member copy.
   * Unit variants have no `_data` member; payload-bearing variants copy
   * operands into `_data.<variant>`.
   *
   * @param repr   - The EnumVariant TypeRepr.
   * @param fields - Payload operands (empty for unit variants).
   * @returns The C expression naming the injected temp (the mandated
   *   sequence's pre-lines are queued on the pending buffer).
   */
  private lowerEnumVariantAggregate(
    repr: Extract<TypeRepr, { kind: "EnumVariant" }>,
    fields: readonly Operand[],
  ): string {
    const parentTypeId: TypeId = this.interner.intern({
      kind: "Enum",
      defId: repr.enumDefId,
      args: [...repr.args],
    });
    const parentRecord = this.layout.layoutOf(parentTypeId);
    // The tag constant is derived from the PARENT RECORD's fingerprinted
    // C type name — the exact prefix CTypeLayout.layoutEnum uses when it
    // declares `<cTypeName>_tag_<variant>`. Deriving the constant from
    // the module path + source name alone (without the type-arg
    // fingerprints) referenced an identifier that does not exist for
    // any generic enum instantiation.
    const tagConst: string = `${parentRecord.cTypeName}_tag_${sanitizeCIdent(repr.variantName)}`;
    // Resolve each payload operand's declared field type so the operand
    // is coerced to the field's full C value. The variant payload lives
    // in a nested variant struct (`_0` / named fields): the initializer
    // `{ e0, e1, ... }` assigns positionally, and C brace elision
    // silently flattens a bare composite-typed operand into the field
    // struct's FIRST SCALAR MEMBER. For a `Text`/`Span`-typed payload
    // that discarded the `.len` (a `Color.blue("wxyz")` payload stored
    // `data_ptr` with `len == 0` — silently truncated payload, exit
    // success). Mirror {@link lowerAggregate}'s per-field coercion:
    // string/byte-string literals targeting a Span field emit the full
    // `{ .data_ptr, .len }` span literal; composite-typed operands are
    // explicitly cast to the field's C type so brace elision can never
    // reinterpret them.
    const payloadFieldTypes: readonly (TypeId | null)[] = this.enumVariantPayloadFieldTypes(
      repr,
      fields.length,
    );
    const payloadExprs: string[] = fields.map((f: Operand, idx: number) =>
      this.lowerEnumVariantPayloadOperand(f, payloadFieldTypes[idx] ?? null),
    );
    const variantField: string = sanitizeCIdent(repr.variantName);
    // Variant-injection form: the Master Plan §17.4 MANDATED
    // injection sequence replaces the compound literal. A compound
    // literal assigned to the destination copies indeterminate PADDING
    // bytes from the literal's own storage (stack leakage into the
    // destination); the mandated form clean-zeroes the ENTIRE footprint
    // first, stamps the tag, then copies the payload member:
    //
    //   enum_t _aster_inj_N;
    //   memset(&_aster_inj_N, 0, sizeof(enum_t));
    //   _aster_inj_N._tag = <tag>;
    //   _aster_inj_N._data.<variant> = ((variant_t){ e0, e1 });
    //
    // The pre-statement lines are queued on the expression lowering's
    // pending buffer; the statement lowering drains them before the
    // consuming statement. The payload store is a whole-variant-member
    // copy of a typed compound literal — the mandate's own shape
    // (`injected._data.circle = circle_val; // Safe copy`).
    const tmp: string = this.freshInjectionTemp();
    const preLines: string[] = [
      `${parentRecord.cTypeName} ${tmp};`,
      `memset(&${tmp}, 0, sizeof(${parentRecord.cTypeName}));`,
      `${tmp}._tag = ${tagConst};`,
    ];
    if (fields.length > 0) {
      const variantStructName: string = this.layout.enumVariantStructNameOf(
        parentTypeId,
        this.enumVariantIndex(repr),
      );
      preLines.push(
        `${tmp}._data.${variantField} = ((${variantStructName}){ ${payloadExprs.join(", ")} });`,
      );
    }
    this.pendingInjectionLines.push(...preLines);
    return tmp;
  }

  /**
   * The signature-order index of this variant within its parent enum
   * (used to recover the variant struct typedef name recorded by
   * {@link CTypeLayout.layoutEnum}).
   *
   * @param repr - The EnumVariant TypeRepr.
   * @returns The variant's index in the parent enum's fields.
   */
  private enumVariantIndex(repr: Extract<TypeRepr, { kind: "EnumVariant" }>): number {
    const sig: Signature = this.checker.signatureOf(repr.enumDefId);
    return sig.fields.findIndex((fi) => fi.name === repr.variantName);
  }

  /**
   * Resolve the declared field type of each variant-payload operand
   * (generic-argument-substituted), used by
   * {@link lowerEnumVariantPayloadOperand} to coerce the operand to the
   * field's full C value.
   *
   * A bare payload (`Color.blue(Text)`) contributes its own type; a
   * tuple payload contributes its element types; a struct-record
   * payload contributes its fields in the canonical alphabetical order
   * (the same order CTypeLayout.layoutStructRecord lays out).
   *
   * @param repr       - The EnumVariant TypeRepr being constructed.
   * @param fieldCount - The payload operand count (bounds the result).
   * @returns One TypeId per operand (or `null` where unresolvable).
   */
  private enumVariantPayloadFieldTypes(
    repr: Extract<TypeRepr, { kind: "EnumVariant" }>,
    fieldCount: number,
  ): readonly (TypeId | null)[] {
    const missing: (TypeId | null)[] = Array.from({ length: fieldCount }, () => null);
    const sig: Signature = this.checker.signatureOf(repr.enumDefId);
    const variantIdx: number = sig.fields.findIndex((fi) => fi.name === repr.variantName);
    if (variantIdx < 0) {
      return missing;
    }
    let payloadTy: TypeRepr = sig.fields[variantIdx]!.ty;
    if (repr.args.length > 0 && sig.genericParams.length > 0) {
      payloadTy = this.layout.instantiatedFieldType(
        repr.enumDefId,
        [...repr.args],
        sig.fields[variantIdx]!.ty,
        variantIdx,
      );
    }
    if (payloadTy.kind === "Tuple") {
      // `elems` entries are already interned TypeIds — return them
      // as-is (re-interning a TypeId number would fabricate a new,
      // wrong type).
      return [...payloadTy.elems];
    }
    if (payloadTy.kind === "StructRecord") {
      const sortedNames: string[] = Array.from(payloadTy.fields.keys()).sort();
      return sortedNames.map((name) => {
        const fieldTy: TypeId | undefined = payloadTy.fields.get(name);
        return fieldTy !== undefined ? fieldTy : null;
      });
    }
    if (payloadTy.kind === "Void") {
      return missing;
    }
    return [this.interner.intern(payloadTy)];
  }

  /**
   * Lower one variant-payload operand to its C initializer expression.
   *
   * @param f           - The payload operand.
   * @param fieldTypeId - The payload field's declared type (or `null`).
   * @returns The C expression initializing that field.
   */
  private lowerEnumVariantPayloadOperand(f: Operand, fieldTypeId: TypeId | null): string {
    // String / byte-string literal → Span[U8] payload coercion (the
    // enum-variant counterpart of {@link lowerAggregate}'s struct-field
    // span-literal path). Without it the payload stores only the pooled
    // pointer; brace elision assigns it to `.data_ptr` and the `.len`
    // stays zero — a silently truncated payload.
    if (
      f.kind === "Const" &&
      (f.value.kind === "Str" || f.value.kind === "Bytes") &&
      fieldTypeId !== null
    ) {
      const fieldRepr: TypeRepr = this.interner.resolve(fieldTypeId);
      if (fieldRepr.kind === "Span") {
        const litPtr: string =
          f.value.kind === "Str"
            ? this.emitStringLiteral(f.value.value)
            : this.emitBytesLiteral(f.value.value);
        const litLen: number =
          f.value.kind === "Str" ? utf8ByteLength(f.value.value) : f.value.value.length;
        const fieldCType: string = this.layout.layoutOf(fieldTypeId).cTypeName;
        return `((${fieldCType}){ .data_ptr = (uint8_t*)(void*)${litPtr}, .len = (size_t)${litLen} })`;
      }
    }
    const expr: string = this.lowerOperand(f);
    // Composite-typed operand initializing a composite-typed field:
    // emit an explicit cast to the field's C type. The bare operand is
    // a struct lvalue/reference that C brace elision would flatten into
    // the nested field struct's first scalar member (the same
    // silent-truncation hazard as the span-literal case).
    if (fieldTypeId !== null) {
      const operandTypeRes: LookupResult<TypeId> = this.operandTypeIdStrict(f);
      if (
        operandTypeRes.ok &&
        this.isCompositeType(fieldTypeId) &&
        this.isCompositeType(operandTypeRes.value)
      ) {
        const operandCType: string = this.layout.layoutOf(operandTypeRes.value).cTypeName;
        const fieldCType: string = this.layout.layoutOf(fieldTypeId).cTypeName;
        if (operandCType === fieldCType) {
          return `((${fieldCType})${expr})`;
        }
      }
    }
    return expr;
  }

  /**
   * Lower an Aggregate whose type is `Maybe[T]` (Spec §6.5).
   *
   * @param repr   - The Maybe TypeRepr.
   * @param fields - Empty for `none`; one payload operand for `some`.
   * @returns The C compound-literal expression.
   */
  private lowerMaybeAggregate(
    repr: Extract<TypeRepr, { kind: "Maybe" }>,
    fields: readonly Operand[],
  ): string {
    const maybeTypeId: TypeId = this.interner.intern(repr);
    const record = this.layout.layoutOf(maybeTypeId);
    const innerLayout = this.layout.layoutOf(repr.inner);
    const niche: boolean = innerLayout.cTypeName.endsWith("*");
    if (niche) {
      if (fields.length === 0) {
        return `((${record.cTypeName}){ ._ptr = ((${innerLayout.cTypeName})((void*)0)) })`;
      }
      const payload: string = this.lowerOperand(fields[0]!);
      return `((${record.cTypeName}){ ._ptr = ((${innerLayout.cTypeName})(${payload})) })`;
    }
    if (fields.length === 0) {
      return `((${record.cTypeName}){ ._tag = ${record.cTypeName}_tag_none })`;
    }
    const payload: string = this.lowerOperand(fields[0]!);
    return `((${record.cTypeName}){ ._tag = ${record.cTypeName}_tag_some, ._data = (${payload}) })`;
  }

  /**
   * Whether two TypeIds are compatible under Spec §8.5 enum variant
   * injection (EnumVariant ↔ parent Enum).
   *
   * @param a - First type.
   * @param b - Second type.
   * @returns `true` when they share an enum DefId via injection.
   */
  private enumVariantTypesCompatible(a: TypeId, b: TypeId): boolean {
    const ar: TypeRepr = this.interner.resolve(a);
    const br: TypeRepr = this.interner.resolve(b);
    if (ar.kind === "EnumVariant" && br.kind === "Enum") {
      return ar.enumDefId === br.defId;
    }
    if (br.kind === "EnumVariant" && ar.kind === "Enum") {
      return br.enumDefId === ar.defId;
    }
    if (ar.kind === "EnumVariant" && br.kind === "EnumVariant") {
      return ar.enumDefId === br.enumDefId;
    }
    return false;
  }

  /**
   * Resolve the per-field `TypeId` list for a composite type, excluding
   * ZST fields (which are stripped from the C layout by §16.2.1 #2).
   *
   * Returns `null` for non-composite types (Primitive, Ref, Ptr, Fn,
   * TypeVar, Never, Void, Task, MutBypass, Maybe, Any, Error) and for
   * 1-tuples (which share their inner type's layout and have no
   * separate field list).
   *
   * @param typeId - The composite type whose field types to recover.
   * @returns The non-ZST field types in declaration order, or `null`.
   */
  private compositeFieldTypes(typeId: TypeId): TypeId[] | null {
    const repr: TypeRepr = this.interner.resolve(typeId);
    switch (repr.kind) {
      case "Struct":
      case "Enum":
      case "EnumVariant":
      case "Union":
      case "Opaque": {
        // EnumVariant carries the parent enum's DefId under
        // `enumDefId`; for codegen purposes (which never execute on
        // an isolated variant value, since the body typechecker
        // injects variants into their parent enum at every binding
        // boundary per Spec §8.5 line 697), we treat the variant as
        // equivalent to its parent enum.
        const defId: DefId = repr.kind === "EnumVariant" ? repr.enumDefId : repr.defId;
        const sig: Signature = this.checker.signatureOf(defId);
        const out: TypeId[] = [];
        for (let fi: number = 0; fi < sig.fields.length; fi += 1) {
          const f = sig.fields[fi]!;
          // Apply TypeVar substitution AND const-generic-dependent
          // array length re-evaluation (Phase 4) so the field type
          // matches the type used by `CTypeLayout.layoutStruct` when
          // emitting the struct's C typedef. Without this, the
          // expression lowering would use the UNINSTANTIATED field
          // type (with TypeVars), producing a different C type name
          // than the struct definition — a type-mismatch error at
          // C compile time. This defect was masked before the
          // Phase 4 name-mangling fix because all instantiations
          // shared the same mangled typedef name.
          const instantiatedFieldTy: TypeRepr =
            repr.args.length > 0
              ? this.layout.instantiatedFieldType(defId, repr.args, f.ty, fi)
              : f.ty;
          const fieldTypeId: TypeId = this.interner.intern(instantiatedFieldTy);
          const fieldLayout = this.layout.layoutOf(fieldTypeId);
          if (fieldLayout.isZst) {
            continue;
          }
          out.push(fieldTypeId);
        }
        return out;
      }
      case "Tuple": {
        if (repr.elems.length === 1) {
          // 1-tuple has the same layout as the inner type — no
          // separate field list to recover.
          const oneTupleSkipped: TypeId[] | null = null;
          return oneTupleSkipped;
        }
        const out: TypeId[] = [];
        for (const e of repr.elems) {
          const fieldLayout = this.layout.layoutOf(e);
          if (fieldLayout.isZst) {
            continue;
          }
          out.push(e);
        }
        return out;
      }
      case "Span": {
        // Span is `{ data_ptr: *elem, len: Usize }` per §17.16.
        const elemPtrRepr: TypeRepr = { kind: "Ptr", inner: repr.elem };
        const elemPtrTypeId: TypeId = this.interner.intern(elemPtrRepr);
        const lenTypeId: TypeId = this.interner.intern(primType("Usize"));
        return [elemPtrTypeId, lenTypeId];
      }
      case "Array": {
        // Array fields are N copies of `repr.elem`. The C layout
        // wraps them in an inner `_data[N]` member, so the Aggregate
        // operands correspond positionally to array elements. We
        // return `elem` repeated `length` times so the wrapping logic
        // in `lowerAggregate` treats each element uniformly (only
        // wrapping when the element type is itself composite).
        // Use the layout-resolved length so const-generic arrays
        // (e.g. `[T; Rows * Cols]`) expand to the correct element
        // count rather than `0` (Master Plan §17.12).
        const arrayLength: bigint = this.resolveArrayLength(typeId);
        if (lengthExceedsExactRange(arrayLength)) {
          // Fail closed: the expansion loop runs in the JS `number`
          // domain, so a length outside the exactly representable range
          // would silently expand to a different element count (or loop
          // forever on an `Infinity` conversion). The ICE aborts the
          // compilation and discards every translation unit.
          this.reportIce(
            "F0903",
            `array element expansion for TypeId ${typeId as number} would need ${arrayLength} elements (outside the representable range 0..(2^53 - 1))`,
          );
          return [];
        }
        const len: number = Number(arrayLength);
        const out: TypeId[] = [];
        for (let i: number = 0; i < len; i += 1) {
          out.push(repr.elem);
        }
        return out;
      }
      case "StructRecord": {
        const out: TypeId[] = [];
        const sortedNames: string[] = Array.from(repr.fields.keys()).sort();
        for (const name of sortedNames) {
          const fieldTypeId: TypeId = repr.fields.get(name)!;
          const fieldLayout = this.layout.layoutOf(fieldTypeId);
          if (fieldLayout.isZst) {
            continue;
          }
          out.push(fieldTypeId);
        }
        return out;
      }
      case "MutBypass": {
        // MutBypass<T> is `{ T value }` in C (§17.1).
        return [repr.inner];
      }
      case "Maybe": {
        // Maybe<T> is a tagged union `{ _tag, T value }` in C.
        // The Aggregate provides the payload value; the tag is
        // implicitly `some` (1). Return the inner type as the
        // single field.
        return [repr.inner];
      }
      case "Task": {
        // Task<T> now delegates to layoutStruct (core.aster's struct Task[T])
        // which has fields: coro_ptr: ptr Void, vtable: ptr TaskVTable[T],
        // consumed: Bool, is_spawned: Bool. Return the 4 field types for
        // per-field type coercion. (If layoutTask falls back to the
        // standalone layout, the fields are _frame/_vtable/_ready/_cancelled
        // — same structural types: void*, void*, uint8, uint8.)
        const voidPtrType: TypeId = this.interner.intern({
          kind: "Ptr",
          inner: this.interner.intern({ kind: "Void" }),
        });
        const uint8Type: TypeId = this.interner.intern({ kind: "Primitive", prim: "U8" });
        return [voidPtrType, voidPtrType, uint8Type, uint8Type];
      }
      case "Sum": {
        // Sum types are tagged unions; the Aggregate provides the
        // payload for the active arm. Return the first arm's type
        // as a fallback (the proper arm is determined by the tag).
        if (repr.arms.length === 0) {
          const empty: TypeId[] | null = null;
          return empty;
        }
        return [repr.arms[0]!];
      }
      case "Any": {
        // Any is a trait-object struct `{ vtable, data }` in C.
        // The Aggregate provides the data pointer; the vtable is
        // implicitly null. Return null because the field layout
        // depends on the specific Any instantiation and is handled
        // elsewhere by the vtable builder.
        const notComposite: TypeId[] | null = null;
        return notComposite;
      }
      case "Fn": {
        // Fn types are now closure structs (Master Plan §17.7). A
        // closure literal is registered by `CStmtLowering` at the
        // placeholder `Assign Const Null` site, so sub-initialization
        // via Aggregate does not apply here. Return `null` so
        // `lowerAggregate` treats the rvalue as a scalar wrapping.
        const notComposite: TypeId[] | null = null;
        return notComposite;
      }
      case "Primitive":
      case "Ref":
      case "Ptr":
      case "Never":
      case "Void":
      case "TypeVar":
      case "Error": {
        const notComposite: TypeId[] | null = null;
        return notComposite;
      }
    }
  }

  /**
   * Determine whether a `TypeId` refers to a composite type (a type
   * whose C layout is a `struct`/`union`/array, as opposed to a
   * primitive scalar or pointer).
   *
   * Used by {@link lowerAggregate} to decide whether to wrap an
   * operand in `{ ... }` for sub-initialization. Also exposed
   * publicly so the statement lowering ({@link CStmtLowering}) can
   * detect composite destination types and avoid emitting invalid
   * scalar-to-composite C casts in `Assign` statements.
   *
   * @param typeId - The type to inspect.
   * @returns `true` if the type is composite, `false` otherwise.
   */
  public isCompositeType(typeId: TypeId): boolean {
    const repr: TypeRepr = this.interner.resolve(typeId);
    switch (repr.kind) {
      case "Struct":
      case "Enum":
      case "EnumVariant":
      case "Union":
      case "Tuple":
      case "Span":
      case "Array":
      case "StructRecord":
      case "Any":
      case "MutBypass":
      case "Maybe":
      case "Task":
      case "Sum":
      case "Void":
        return true;
      case "Opaque": {
        // Spec §4.1: `Text` / `Bytes` are opaque names for the Span[U8]
        // fat-pointer layout (`aster_text_t` / `aster_bytes_t`). They
        // are C structs, not scalars.
        const entry: SymbolEntry | undefined = this.defTable.lookup(repr.defId);
        if (entry !== undefined && (entry.name === "Text" || entry.name === "Bytes")) {
          return true;
        }
        return false;
      }
      case "Primitive":
      case "Ref":
      case "Ptr":
      case "Never":
      case "TypeVar":
      case "Error":
        return false;
      case "Fn":
        // Fn types are now closure structs (Master Plan §17.7).
        return true;
    }
  }

  /**
   * Determine whether an operand's type is a composite (struct/enum/
   * union/tuple/span/array/sum/etc.). Used by {@link lowerBinOp} to
   * detect invalid casts of composite values to scalar result types.
   *
   * @param op - The operand to inspect.
   * @returns `true` if the operand's type is composite, `false`
   *          otherwise (including when the type is unknown).
   */
  private operandIsComposite(op: Operand): boolean {
    const opTypeRes: LookupResult<TypeId> = this.operandTypeId(op);
    if (!opTypeRes.ok) {
      return false;
    }
    return this.isCompositeType(opTypeRes.value);
  }

  /**
   * Lower a `Repeat` rvalue (array of N copies of a value).
   */
  private lowerRepeat(operand: Operand, count: bigint, type: TypeId): string {
    const record = this.layout.layoutOf(type);
    const cTypeName: string = record.cTypeName;
    const value: string = this.lowerOperand(operand);
    if (lengthExceedsExactRange(count)) {
      // Fail closed: the element-copy loop runs in the JS `number`
      // domain, so a count outside the exactly representable range would
      // silently emit a different element count (and a negative count
      // would emit an empty initializer). The ICE aborts the compilation
      // and discards every translation unit, so the inert one-element
      // initializer returned here never reaches a written file.
      this.reportIce(
        "F0903",
        `repeat count ${count} is outside the representable range 0..(2^53 - 1)`,
      );
      return `((${cTypeName}){ { ${value} } })`;
    }
    const n: number = Number(count);
    const parts: string[] = [];
    for (let i: number = 0; i < n; i += 1) {
      parts.push(value);
    }
    return `((${cTypeName}){ { ${parts.join(", ")} } })`;
  }

  /**
   * Lower a MIR `Call` instruction.
   *
   * Per §17.20, if the callee has an `@intrinsic("...")` attribute,
   * the call is intercepted via the {@link IntrinsicRegistry} and
   * the mapped C operator is emitted directly. Otherwise, the call
   * is emitted as a direct C function call.
   *
   * When `calleeDefId` is `undefined` (an indirect call through a
   * function-pointer value, e.g. `action(addr(stack_buf[0]))` where
   * `action` is a `ref (ptr Byte) -> R` parameter), the func operand
   * carries the function-pointer expression. The operand's `TypeId`
   * resolves to a `Fn` TypeRepr whose `cTypeName` is a function-pointer
   * typedef (e.g. `aster_fn_void__uint8_t__t` for `void (*)(uint8_t)`).
   * Emitting `func_expr(args)` produces a well-formed indirect C call.
   * The function-pointer typedef is already declared in the workspace
   * header by {@link CTypeLayout.layoutFn}, so no forward declaration
   * is needed. When the operand's type is not statically resolvable
   * (e.g. `Error` from an unresolved method call), code generation reports
   * an error and emits an inert expression only for downstream recovery.
   *
   * @param calleeDefId  - The callee's DefId (extracted from the MIR
   *                       Call instruction's `func` operand). `undefined`
   *                       for indirect calls.
   * @param args         - The C expressions for each argument.
   * @param funcOperand  - The MIR `func` operand, used to recover the
   *                       function-pointer expression for indirect calls.
   *                       Pass `null` when only direct calls are expected.
   * @param recvTypeId   - Optional TypeId of the receiver (argument 0),
   *                       used to select `_vtable` vs `_vt_i` for
   *                       intersection existentials (§17.8).
   * @returns The C expression text for the call.
   */
  public lowerCall(
    calleeDefId: DefId | undefined,
    args: readonly string[],
    funcOperand: Operand | null,
    recvTypeId?: TypeId,
    argTypeIds?: readonly TypeId[],
    resultTypeId?: TypeId,
  ): string {
    const calleeFnType: TypeId | undefined =
      funcOperand !== null && funcOperand.kind === "Const" && funcOperand.value.kind === "GlobalRef"
        ? funcOperand.value.type
        : undefined;
    // Trait-object / existential (Any) vtable dispatch (Spec §6.9, Master Plan §17.8).
    // Per Spec §6.9.1, calls to interface methods are dynamic. When the
    // callee is a member of an interface, we must perform vtable
    // dispatch regardless of the receiver's C expression form (it might
    // be a local `_l5`, a field access `_l5.writer`, or a deref
    // `(*_l5)`). The vtable is looked up via the existential's
    // `_vtable` / `_vt_i` field and the erased `_data` pointer is
    // passed as the first argument.
    if (calleeDefId !== undefined && args.length > 0) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(calleeDefId);
      if (entry !== undefined && entry.parentModule !== null) {
        const parentEntry: SymbolEntry | undefined = this.defTable.lookup(entry.parentModule);
        if (parentEntry !== undefined && parentEntry.kind === "interface") {
          // Vtable dispatch only for existential (`any I`) receivers.
          // Tier 2/3 calls on TypeVar / concrete receivers carry the
          // interface method DefId as a placeholder until monomorphization;
          // they must not read `->_vtable` from a non-fat pointer.
          if (this.isExistentialReceiver(recvTypeId)) {
            const methodName: string = sanitizeCIdent(entry.name);
            const recvArg: string = args[0]!;
            const methodSig: Signature = this.checker.signatureOf(calleeDefId);
            const selfParam: TypeRepr | undefined = methodSig.params[0]?.ty;
            const selfIsPtr: boolean =
              selfParam !== undefined && (selfParam.kind === "Ref" || selfParam.kind === "Ptr");
            const isPtr: boolean =
              selfIsPtr ||
              recvArg.includes("->") ||
              recvArg.startsWith("&") ||
              (recvArg.startsWith("(") && recvArg.includes("*)"));
            const dataExpr: string = isPtr ? `(${recvArg})->_data` : `(${recvArg})._data`;
            const vtField: string = this.existentialVtableFieldName(recvTypeId, entry.parentModule);
            const vtableExpr: string = isPtr
              ? `(${recvArg})->${vtField}`
              : `(${recvArg}).${vtField}`;
            const callArgs: string = [dataExpr, ...args.slice(1)].join(", ");
            const rawCall: string = `${vtableExpr}->${methodName}(${callArgs})`;
            if (resultTypeId !== undefined) {
              const expectedCType: string = this.layout.layoutOf(resultTypeId).cTypeName;
              const retTid: TypeId =
                methodSig.returnType !== null
                  ? this.interner.intern(methodSig.returnType)
                  : this.interner.intern({ kind: "Void" });
              const slotRetRes = this.layout.vtableOperandCType(retTid);
              const slotCType: string = slotRetRes.ok ? slotRetRes.value : expectedCType;
              if (
                expectedCType !== "void" &&
                expectedCType !== "aster_Void_ret_t" &&
                expectedCType !== "aster_void_t" &&
                slotCType !== "void" &&
                slotCType !== "aster_Void_ret_t" &&
                slotCType !== "aster_void_t" &&
                slotCType !== expectedCType
              ) {
                return `({ ${expectedCType} _res; ${slotCType} _tmp = ${rawCall}; memcpy(&_res, &_tmp, sizeof(_res)); _res; })`;
              }
            }
            return rawCall;
          }
          // Non-existential interface-method call (per
          // Master Plan §18.5, every interface-method call
          // on a concrete, fully-monomorphized receiver must be
          // lowered to a direct call or a correctly-stamped vtable
          // call to the concrete implementation; residual empty stubs
          // must not be emitted for types whose conformances have
          // already been resolved by Phase 9).
          //
          // Primary path: use the concrete method resolver to
          // dispatch directly to the concrete conform method's
          // mangled C symbol.
          if (
            this.concreteMethodResolver !== null &&
            recvTypeId !== undefined &&
            entry.parentModule !== null
          ) {
            const concreteImplRes: LookupResult<ConcreteMethodImpl> = this.concreteMethodResolver(
              calleeDefId,
              entry.parentModule,
              recvTypeId,
            );
            if (concreteImplRes.ok) {
              const impl: ConcreteMethodImpl = concreteImplRes.value;
              // An @intrinsic witness method
              // (core.ops.impls' `U64::add` = `@intrinsic("+")` & co.)
              // has NO C body — the call MUST go through the same
              // intrinsic interception the generic callee path uses
              // (checked arithmetic helpers per §17.11, §16.3.3
              // borrowstrip, §17.20 no-fallback), never through a plain
              // C symbol that no TU defines.
              if (impl.intrinsicName !== undefined) {
                const implSig: Signature = this.checker.signatureOf(impl.defId);
                const dispatched: LookupResult<string> = this.dispatchIntrinsicCall(
                  impl.intrinsicName,
                  implSig,
                  args,
                  argTypeIds,
                );
                if (dispatched.ok) {
                  return dispatched.value;
                }
                this.reportUnresolvedCallee?.(
                  "F0904",
                  `no intercept registered for @intrinsic("${impl.intrinsicName}") on conformance method`,
                );
                return "";
              }
              return `${impl.cName}(${args.join(", ")})`;
            }
          }
          // Fallback: try the mono callee resolver. If Phase 9
          // produced a concrete monomorphization for this pair,
          // emit a direct call and skip the stub.
          if (this.monoCalleeResolver !== null) {
            const monoNameRes: LookupResult<string> = this.monoCalleeResolver(
              calleeDefId,
              argTypeIds ?? (recvTypeId !== undefined ? [recvTypeId] : []),
              resultTypeId,
              calleeFnType,
            );
            if (monoNameRes.ok) {
              return `${monoNameRes.value}(${args.join(", ")})`;
            }
          }
          // Neither resolver produced a concrete symbol. This can
          // happen for truly generic (unresolved) receivers where no
          // conformance is yet known. Emit the mangled interface-
          // method symbol; CCodegen emits matching stubs so Tier
          // 2/3 sites link before monomorphization rewrites them.
          this.boundInterfaceCallees.add(calleeDefId);
        }
      }
    }

    if (calleeDefId !== undefined) {
      // Unexpanded `meta fun` is not a C symbol (Master Plan §15.4 /
      // Spec §11.8). Emitting `0` would silently drop the expansion.
      // A Call that still names a meta function is a codegen ICE.
      if (this.checker.isMetaFunction(calleeDefId)) {
        const metaEntry: SymbolEntry | undefined = this.defTable.lookup(calleeDefId);
        const metaName: string =
          metaEntry !== undefined ? metaEntry.name : `DefId(${calleeDefId as number})`;
        this.reportIce(
          "F0903",
          `unexpanded meta fun ${metaName} reached C call lowering; meta expansion must splice a runtime AST before codegen`,
        );
        return "";
      }
      // Master Plan §16 / §19: generic callees MUST resolve to a
      // specialized MonoIr symbol (`__<type_args>` / `__W<witness>`).
      // Never emit an unspecialized template name — those are not C symbols.
      const calleeSigForMono: Signature = this.checker.signatureOf(calleeDefId);
      const intrinsicName: string | undefined = this.findIntrinsicName(calleeSigForMono);
      if (intrinsicName !== undefined) {
        const dispatched: LookupResult<string> = this.dispatchIntrinsicCall(
          intrinsicName,
          calleeSigForMono,
          args,
          argTypeIds,
          recvTypeId,
        );
        if (dispatched.ok) {
          return dispatched.value;
        }
        this.reportUnresolvedCallee?.(
          "F0904",
          `no intercept registered for @intrinsic("${intrinsicName}")`,
        );
        return "";
      }
      // Master Plan §16 / §19: generic callees MUST resolve to a
      // specialized MonoIr symbol (`__<type_args>` / `__W<witness>`).
      // Never emit an unspecialized template name — those are not C symbols.
      // `@intrinsic` generics are intercepted above (they are not C symbols).
      if (calleeSigForMono.genericParams.length > 0) {
        if (this.monoCalleeResolver !== null) {
          const monoNameRes: LookupResult<string> = this.monoCalleeResolver(
            calleeDefId,
            argTypeIds ?? (recvTypeId !== undefined ? [recvTypeId] : []),
            resultTypeId,
            calleeFnType,
          );
          if (monoNameRes.ok) {
            return `${monoNameRes.value}(${args.join(", ")})`;
          }
        }
        const calEntry: SymbolEntry | undefined = this.defTable.lookup(calleeDefId);
        const calName: string =
          calEntry !== undefined ? calEntry.name : `DefId(${calleeDefId as number})`;
        this.reportUnresolvedCallee?.(
          "F0901",
          `generic mono failed for ${calName} args=${(argTypeIds ?? []).length} result=${resultTypeId ?? "none"}`,
        );
        return "";
      }
      // @derive(RuntimeInfo) synthesis (Spec §17.3): when the callee
      // DefId is the type's DefId (not a function's), and the
      // CfgBuilder recorded it as a synthesized `Type::info()`
      // accessor call, emit a call to the synthesized
      // `<mangled>__type_info()` function (defined by
      // {@link CCodegen.emitTypeInfoVtables}). The synthesized
      // function returns an `aster_TypeInfo_t` value by copy, which
      // CTypeLayout aliases from the synthesized
      // `StructRecord { fields: Span[U8] }`. Downstream `.fields` /
      // `.fields.len` projections reconstruct an `aster_bytes_t` view
      // from `fields_ptr`/`fields_len` (Spec §17.3).
      if (this.typeInfoAccessorCallees.has(calleeDefId)) {
        const typeEntry: SymbolEntry | undefined = this.defTable.lookup(calleeDefId);
        if (typeEntry !== undefined) {
          const modulePath: string = this.modulePathOf(calleeDefId);
          // The accessor symbol MUST come from the same single source of
          // truth the definition side uses (CCodegen's
          // mangleTypeInfoAccessorName): the composed text
          // `${name}__type_info` must never be re-fed through the generic
          // function mangler, whose §19 uniqueness escape would rewrite
          // the `__type_info` run and diverge from the definition.
          const accessorName: string = mangleTypeInfoAccessorName(modulePath, typeEntry.name);
          return `${accessorName}(${args.join(", ")})`;
        }
      }
      // Per Spec §7.6 (FFI Extern Blocks): a `Fun` decl inside an
      // `extern "C" do ... end` block is a foreign-function
      // declaration. Its body is provided by the C ABI (the C
      // standard library, a system call, or another native library),
      // NOT by an Aster translation unit. The C codegen must
      // reference it by its UNMANGLED C name (e.g. `rand`,
      // `srand`, `time`) so the C linker can resolve the symbol
      // from the system library. Without this, calls would emit
      // `_aster_pkg__rand(...)` and the linker would fail with
      // `undefined reference to _aster_pkg__rand`.
      if (this.checker.isExternFunction(calleeDefId)) {
        const externEntry: SymbolEntry | undefined = this.defTable.lookup(calleeDefId);
        const externName: string = externEntry !== undefined ? externEntry.name : "extern_unknown";
        // Spec §13.2 / Master Plan §17.13 ABI-mirror conversion: the
        // executor's C prototypes (aster_executor.h) take `aster_waker_t`
        // by value, while the Aster-side declaration names the `@repr(C)`
        // `core::Waker` struct. The two layouts are spec-mandated to be
        // identical (same field sequence; `wake_fn`'s parameter tag is the
        // only nominal difference), so the argument crosses the boundary
        // through a common-initial-sequence reinterpretation of a
        // by-value temporary. Without this, gcc rejects the direct call
        // ("incompatible type for argument") because the visible C
        // prototype's parameter type differs nominally from the emitted
        // argument type.
        const mirroredArgs: string[] = args.map((arg: string, i: number): string => {
          const argTid: TypeId | undefined = argTypeIds !== undefined ? argTypeIds[i] : undefined;
          if (argTid === undefined) {
            return arg;
          }
          if (!this.isCoreWakerTypeId(argTid)) {
            return arg;
          }
          const wakerCType: string = this.layout.layoutOf(argTid).cTypeName;
          return `({ ${wakerCType} _aw = (${arg}); (*(aster_waker_t*)(void*)&_aw); })`;
        });
        return `${externName}(${mirroredArgs.join(", ")})`;
      }
      const entry: SymbolEntry | undefined = this.defTable.lookup(calleeDefId);
      if (entry !== undefined) {
        // If the callee has no parent module and no @intrinsic
        // attribute, check if it's a compiler builtin (panic, etc.).
        // Builtins are intercepted via the
        // IntrinsicRegistry by their source name.
        if (entry.parentModule === null) {
          // Per Master Plan §17.12: The `addr` builtin
          // unconditionally wraps its argument in `&(...)`. But when
          // the argument is already a pointer (Ref/Ptr) — e.g. the
          // result of a Borrow from a Subslice — taking `&(pointer)`
          // produces a pointer-to-pointer, which breaks the
          // `addr(x) as ptr T` bit-cast pattern. The MIR CfgBuilder
          // sometimes generates `addr(borrow_result)` where the
          // Borrow already produced the address; in that case the
          // `addr` call is redundant and the argument IS the address.
          // Return the argument directly instead of wrapping it.
          if (entry.name === "addr" && args.length === 1) {
            const argTypeId: TypeId | undefined =
              argTypeIds !== undefined ? argTypeIds[0] : undefined;
            if (argTypeId !== undefined) {
              const argRepr: TypeRepr = this.interner.resolve(argTypeId);
              if (argRepr.kind === "Ref" || argRepr.kind === "Ptr") {
                return args[0]!;
              }
            }
          }
          // Master Plan §17.13: `spawn` of an already-constructed Task
          // (async call / async do constructor) registers the frame with
          // the executor. `spawn` of a ready value `T` wraps it in a
          // ready-task frame. Blocking await is only used in synchronous
          // functions (including `main`).
          if (entry.name === "spawn" && args.length >= 1) {
            const innerTypeId: TypeId | undefined =
              argTypeIds !== undefined ? argTypeIds[0] : undefined;
            if (innerTypeId !== undefined && resultTypeId !== undefined) {
              const taskLayout = this.layout.layoutOf(resultTypeId);
              const taskCType: string = taskLayout.cTypeName;
              if (this.isTaskTypeId(innerTypeId)) {
                return `({ ${taskCType} _tmp = (${args[0]!}); aster_spawn_task(_tmp.coro_ptr, (void*)_tmp.vtable); _tmp.is_spawned = 1; (${args[0]!}).consumed = 1; (${args[0]!}).coro_ptr = NULL; _tmp; })`;
              }
              const innerLayout = this.layout.layoutOf(innerTypeId);
              const innerSize: number = innerLayout.sizeOf;
              return `({ ${taskCType} _tmp; memset(&_tmp, 0, sizeof(_tmp)); _tmp.coro_ptr = _aster_spawn_value(&(${args[0]!}), ${innerSize}UL); *(void**)((char*)&_tmp + sizeof(void*)) = (void*)&_aster_ready_task_vtable; _tmp.is_spawned = 1; _tmp; })`;
            }
            this.reportUnresolvedCallee?.("F0904", `@intrinsic("spawn") missing type information`);
            return "";
          }
          if (entry.name === "await" && args.length === 1) {
            const taskTypeId: TypeId | undefined =
              argTypeIds !== undefined ? argTypeIds[0] : undefined;
            if (taskTypeId !== undefined && resultTypeId !== undefined) {
              const resultLayout = this.layout.layoutOf(resultTypeId);
              const resultCType: string = resultLayout.cTypeName;
              if (this.asyncPollMode) {
                // Statement lowering intercepts `await` in poll mode
                // (cannot `return ASTER_POLL_PENDING` from an expression).
                // This expression form is only reached if the intercept
                // is skipped; poll the subtask once without a blocking loop.
                return `(*((${resultCType}*)((${args[0]!}).vtable->get_result((${args[0]!}).coro_ptr))))`;
              }
              return `({ ${resultCType} _ar = *((${resultCType}*)_aster_await_task(${args[0]!}.coro_ptr, (void*)${args[0]!}.vtable, (int)(${args[0]!}).is_spawned)); (${args[0]!}).consumed = 1; _ar; })`;
            }
            this.reportUnresolvedCallee?.("F0904", `@intrinsic("await") missing type information`);
            return "";
          }
          // §17.11 Checked arithmetic intrinsics: intercept `+`, `-`,
          // `*`, `/`, `%`, `<<`, `>>` BEFORE the IntrinsicRegistry
          // callback so the checked helpers (_aster_<op>_<suffix>) are
          // used instead of raw C operators. The IntrinsicRegistry's
          // callbacks emit raw operators (violating §1.1's mandate that
          // "checked arithmetic MUST physically include runtime overflow
          // checks"); this interception uses the operand type info
          // (available here via argTypeIds) to dispatch to the same
          // checked helpers used by lowerBinOp.
          if (args.length === 2 && argTypeIds !== undefined && argTypeIds.length >= 2) {
            const checkedRes: LookupResult<string> = this.lowerCheckedArithIntrinsic(
              entry.name,
              args,
              argTypeIds,
            );
            if (checkedRes.ok) {
              return checkedRes.value;
            }
          }
          const builtinCallback = this.intrinsics.lookup(entry.name);
          if (builtinCallback !== undefined) {
            // `size_of` / `align_of` take a type, not a value (Master
            // Plan §16.3.1). The MIR argument is a placeholder
            // (`NULL`, or a GlobalRef naming the type), so the C
            // operand must be the argument's C type name. Using the
            // placeholder text emits `sizeof(NULL)` or a value symbol
            // that is not a type.
            if (entry.name === "size_of" || entry.name === "align_of") {
              const typeArgId: TypeId | undefined =
                argTypeIds !== undefined ? argTypeIds[0] : undefined;
              if (typeArgId === undefined) {
                this.reportUnresolvedCallee?.(
                  "F0904",
                  `@intrinsic("${entry.name}") without type-argument information`,
                );
                return "";
              }
              return builtinCallback([this.layout.layoutOf(typeArgId).cTypeName]);
            }
            return builtinCallback(args);
          }
        }
        const modulePath: string = this.modulePathOf(calleeDefId);
        const mangledName: string =
          this.functionNameMangler !== null
            ? this.functionNameMangler(calleeDefId, modulePath, entry.name)
            : mangleName({
                modulePath,
                itemName: entry.name,
                typeArgFingerprints: [],
                witnessShort: null,
              });
        return `${mangledName}(${args.join(", ")})`;
      }
    }
    // Indirect call through a `@repr(C)` function-pointer field
    // (Spec §13.2): `TaskVTable.poll` / `Waker.wake_fn` match
    // `aster_task_vtable_t` / `aster_waker_t` (Master Plan §17.13).
    if (funcOperand !== null && funcOperand.kind === "Use") {
      if (this.placeIsCAbiFunctionPointer(funcOperand.place)) {
        const funcExpr: string = this.lowerPlace(funcOperand.place);
        return `${funcExpr}(${args.join(", ")})`;
      }
    }
    // Indirect call through a closure struct value (Master Plan §17.7).
    // When the MIR Call's `func` operand is a `Use` of a local whose
    // type is a `Fn` TypeRepr (or a `Ref` to a `Fn`), the local's C
    // declaration uses the closure-struct typedef emitted by
    // {@link CTypeLayout.layoutFn} (e.g.
    // `aster_fn_void__uint8_t__t _l5;` for a direct `Fn` local, or
    // `aster_fn_void__uint8_t__t* _l5;` for a `ref Fn` parameter).
    // Calling such a local dispatches through the closure's `._fn`
    // pointer with `._env` as the leading argument:
    //
    //   Fn local:        `_l5._fn(_l5._env, args...)`
    //   ref Fn local:    `(*_l5)._fn((*_l5)._env, args...)`
    //
    // This is the §17.7 closure-call protocol; it is what makes the
    // env struct reachable from inside the exec function and what
    // makes a global `fun` reference coercible to a closure.
    if (funcOperand !== null && funcOperand.kind === "Use") {
      const funcTypeIdRes: LookupResult<TypeId> = this.operandTypeId(funcOperand);
      if (funcTypeIdRes.ok) {
        const funcRepr: TypeRepr = this.interner.resolve(funcTypeIdRes.value);
        // Direct closure-struct local: type is `Fn`.
        if (funcRepr.kind === "Fn") {
          const funcExpr: string = this.lowerOperand(funcOperand);
          const argsList: string = args.length > 0 ? `, ${args.join(", ")}` : "";
          return `${funcExpr}._fn(${funcExpr}._env${argsList})`;
        }
        // Reference-to-closure parameter: type is `Ref<Fn>`.
        // The C declaration is `fn_struct_typedef* local`, so we
        // dereference the pointer before accessing `._fn` / `._env`
        // (Spec §6.3: `ref T` parameters are passed by pointer in C).
        if (funcRepr.kind === "Ref") {
          const innerRepr: TypeRepr = this.interner.resolve(funcRepr.inner);
          if (innerRepr.kind === "Fn") {
            const funcExpr: string = this.lowerOperand(funcOperand);
            const argsList: string = args.length > 0 ? `, ${args.join(", ")}` : "";
            return `(*${funcExpr})._fn((*${funcExpr})._env${argsList})`;
          }
        }
      }
    }
    // Poison / unresolved direct callees. Fail closed: emit E0901 and do not
    // produce a callable C expression (Master Plan §17).
    const funcKind: string =
      funcOperand === null
        ? "null-func"
        : funcOperand.kind === "Const"
          ? `Const(${funcOperand.value.kind})`
          : funcOperand.kind;
    let calDetail: string;
    if (calleeDefId !== undefined) {
      const ce: SymbolEntry | undefined = this.defTable.lookup(calleeDefId);
      const nm: string = ce !== undefined ? ce.name : "?";
      const kind: string = ce !== undefined ? ce.kind : "?";
      calDetail = `DefId(${calleeDefId as number}) name=${nm} kind=${kind} via ${funcKind}`;
    } else {
      const fnEntry: SymbolEntry | undefined = this.defTable.lookup(this.mirFunc.defId);
      const fnName: string = fnEntry !== undefined ? fnEntry.name : "?";
      calDetail = `no DefId via ${funcKind} in ${fnName} (DefId ${this.mirFunc.defId as number})`;
    }
    this.reportUnresolvedCallee?.("F0901", calDetail);
    return "";
  }

  /**
   * Select the C field name for an existential's vtable pointer.
   *
   * Single-interface `any I` uses `_vtable`. Intersection
   * `any (A & B & …)` uses `_vt_i` matching the owning interface's
   * index in the canonical interface list (Master Plan §17.8 /
   * {@link CTypeLayout} multi-interface layout).
   *
   * @param recvTypeId - Receiver TypeId (`Any`, or Ref/Ptr wrapping it).
   * @param ifaceDefId - Interface that owns the method being dispatched.
   * @returns `_vtable` or `_vt_<index>`.
   */
  private existentialVtableFieldName(recvTypeId: TypeId | undefined, ifaceDefId: DefId): string {
    if (recvTypeId === undefined) {
      return "_vtable";
    }
    let repr: TypeRepr = this.interner.resolve(recvTypeId);
    if (repr.kind === "Ref" || repr.kind === "Ptr") {
      repr = this.interner.resolve(repr.inner);
    }
    if (repr.kind !== "Any" || repr.interfaces.length <= 1) {
      return "_vtable";
    }
    const idx: number = repr.interfaces.findIndex(
      (i: { defId: DefId; args: TypeId[] }) => i.defId === ifaceDefId,
    );
    if (idx < 0) {
      return "_vtable";
    }
    return `_vt_${idx}`;
  }

  /**
   * Whether `recvTypeId` is an existential (`any I` / `any (A & B)`)
   * after stripping Ref/Ptr wrappers.
   *
   * @param recvTypeId - Optional receiver type from statement lowering.
   * @returns `true` when vtable dispatch is appropriate.
   */
  private isExistentialReceiver(recvTypeId: TypeId | undefined): boolean {
    if (recvTypeId === undefined) {
      return false;
    }
    let repr: TypeRepr = this.interner.resolve(recvTypeId);
    while (repr.kind === "Ref" || repr.kind === "Ptr") {
      repr = this.interner.resolve(repr.inner);
    }
    return repr.kind === "Any";
  }

  /**
   * Report whether a Call's callee DefId is an interface method
   * (SymbolEntry.parentModule points at an interface). Used by
   * statement lowering to skip Self-typed receiver coercion before
   * vtable dispatch (Master Plan §17.8).
   *
   * @param calleeDefId - The callee's DefId.
   * @returns `true` when the callee is an interface method.
   */
  public isInterfaceMethodCallee(calleeDefId: DefId): boolean {
    const entry: SymbolEntry | undefined = this.defTable.lookup(calleeDefId);
    if (entry === undefined || entry.parentModule === null) {
      return false;
    }
    const parentEntry: SymbolEntry | undefined = this.defTable.lookup(entry.parentModule);
    return parentEntry !== undefined && parentEntry.kind === "interface";
  }

  /**
   * Look up any callee's source-level name (module-qualified defs
   * included). Used for libc special-casing (`snprintf`, …).
   *
   * @param calleeDefId - The callee's DefId.
   * @returns `LookupResult<string>` — succeeds with the source name, or
   *          fails with `NotFound` if unresolved.
   */
  public lookupCalleeSourceName(calleeDefId: DefId | undefined): LookupResult<string> {
    if (calleeDefId === undefined) {
      return notFound<string>();
    }
    const entry: SymbolEntry | undefined = this.defTable.lookup(calleeDefId);
    if (entry === undefined) {
      return notFound<string>();
    }
    return ok<string, NotFound>(entry.name);
  }

  /**
   * Intern a string literal into the per-function literal pool and return
   * the C expression referencing it.
   *
   * @param value - The literal text.
   * @returns The C expression (e.g. `(uint8_t*)_str_literal_f206_0`).
   */
  public emitStringLiteral(value: string): string {
    return this.lowerStringConstant(value);
  }

  /**
   * Emit a byte-string literal operand: intern the byte sequence into the
   * literal pool and return the C expression referencing its `.rodata`
   * array (a `uint8_t*`).
   *
   * @param value - The raw byte sequence (from a `b"..."` literal).
   * @returns The C expression (e.g. `(uint8_t*)_aster_…_str_literal_ws_0`).
   */
  public emitBytesLiteral(value: Uint8Array): string {
    return this.lowerBytesConstant(value);
  }

  /**
   * Find the `@intrinsic("...")` attribute's string value in a signature.
   *
   * @param sig - The signature.
   * @returns The intrinsic name, or `undefined` if not annotated.
   */

  /**
   * Shared @intrinsic call-site dispatch, used by
   * BOTH the generic-callee path and the concrete-witness-method path
   * (an `@intrinsic("+")` conform method such as core.ops.impls'
   * `U64::add` has no C body — the call site must intercept it).
   *
   * Handles the type_info residual gate, §16.3.3 borrowstrip, §17.11
   * checked arithmetic, §17.7 size_of/align_of type arguments, and the
   * plain registry callback.
   *
   * @param intrinsicName - The `@intrinsic("...")` token.
   * @param calleeSig     - The signature CARRYING the attribute (checked
   *                        for @borrowstrip; supplies dispatch types).
   * @param args          - Lowered C argument expressions.
   * @param argTypeIds    - Lowered argument TypeIds (may be undefined).
   * @returns `ok(expression)` when intercepted (the empty string when a
   *          fail-closed gate already reported), or `NotFound` when no
   *          intercept is registered for the name (caller reports F0904).
   */
  private dispatchIntrinsicCall(
    intrinsicName: string,
    calleeSig: Signature,
    args: readonly string[],
    argTypeIds: readonly TypeId[] | undefined,
    recvTypeId?: TypeId,
  ): LookupResult<string> {
    // Residual `@intrinsic("type_info")` after the RuntimeInfo
    // accessor rewrite missed this Call. Spec §17.20 forbids a
    // silent NULL fallback; fail closed with E0413.
    if (intrinsicName === "type_info") {
      this.reportUnresolvedCallee?.(
        "F0904",
        `residual @intrinsic("type_info") without RuntimeInfo accessor rewrite`,
      );
      return ok<string, NotFound>("");
    }
    // Master Plan §16.3.3: when the intercepted callee carries
    // `@borrowstrip`, strip the pointer indirection from every
    // `Ref`/`Ptr`-typed argument BEFORE any callback runs. Without
    // this, an `eq`/`lt` reached through `ref T` conformance args
    // emitted `&_l3 == &_l4` — a POINTER-IDENTITY comparison of
    // the two addresses, exactly the §16.3.3 failure mode.
    let dispatchArgs: readonly string[] = args;
    let dispatchTypes: readonly TypeId[] | undefined = argTypeIds;
    if (this.sigHasBorrowStrip(calleeSig)) {
      dispatchArgs = args.map((argText: string, i: number): string =>
        this.stripBorrowIndirection(argText, argTypeIds?.[i]),
      );
      dispatchTypes =
        argTypeIds !== undefined
          ? argTypeIds.map((tid: TypeId): TypeId => this.borrowStrippedTypeId(tid))
          : undefined;
    }
    // Spec §16.3.1 / §17.20 no-fallback: volatile access must
    // deref through the POINTEE's actual C type. The registry's default
    // callbacks read/write a single `uint8_t` — silently truncating every
    // wider access. The typechecker (typeIntrinsicVolatileRead/Write,
    // E0640 gate) guarantees argument 0 is a raw `Ptr[T]`, so the pointee
    // C type is always resolvable here; a missing or non-Pointer operand
    // type at codegen is a contract violation → fail closed F0904.
    if (intrinsicName === "volatile_read" || intrinsicName === "volatile_write") {
      const ptrTid: TypeId | undefined = dispatchTypes?.[0];
      if (ptrTid === undefined) {
        this.reportUnresolvedCallee?.(
          "F0904",
          `@intrinsic("${intrinsicName}") without pointer operand type information (§17.20 no fallback)`,
        );
        return ok<string, NotFound>("");
      }
      const ptrRepr: TypeRepr = this.interner.resolve(ptrTid);
      if (ptrRepr.kind !== "Ptr") {
        this.reportUnresolvedCallee?.(
          "F0904",
          `@intrinsic("${intrinsicName}") operand type is not a raw pointer (typechecker contract violated)`,
        );
        return ok<string, NotFound>("");
      }
      const pointeeCType: string = this.layout.layoutOf(ptrRepr.inner).cTypeName;
      if (intrinsicName === "volatile_read") {
        return ok<string, NotFound>(`(*((volatile ${pointeeCType}*)${dispatchArgs[0]!}))`);
      }
      return ok<string, NotFound>(
        `(*((volatile ${pointeeCType}*)${dispatchArgs[0]!}) = (${pointeeCType})(${dispatchArgs[1]!}))`,
      );
    }
    // Master Plan §17.20 #4: expression-position cancellation
    // awaits (e.g. the `await task.cancel()` method body's
    // `await aster_await_cancellation(...)` operand call) lower to the
    // cancellation-Task VALUE construction — the exact form the statement
    // path (CStmtLowering.tryLowerAsyncCallOrAwait) emits. The previous
    // registry fallback emitted a blocking
    // `aster_join_unwinding_spawned(...)` (deadlock class); the
    // state-machine yield form is only meaningful integrated with an
    // await, which the statement/poll paths own. The intrinsic's
    // signature is concrete (`ptr Void -> Void`), so the Task C type is
    // always `_aster_core__Task__Void_t`.
    if (intrinsicName === "aster_await_cancellation") {
      const coro: string = dispatchArgs.length > 0 ? dispatchArgs[0]! : "NULL";
      return ok<string, NotFound>(
        `((_aster_core__Task__Void_t){ .coro_ptr = (void*)(${coro}), ` +
          `.vtable = (void*)&_aster_cancellation_vtable, .consumed = 0, .is_spawned = 1 })`,
      );
    }
    // §17.11 / §1.1 bullet 1: arithmetic operator intrinsics MUST go
    // through the checked runtime helpers (overflow / division /
    // shift-range traps) — the registry callbacks emit raw C
    // operators. Route two-operand arithmetic intrinsics through
    // {@link lowerCheckedArithIntrinsic} FIRST: integer widths
    // dispatch to the width-correct helper (including the wrapping
    // `+%`/`-%`/`*%` helpers); float operands use the registry's
    // IEEE operator callback (§17.11 mandates trap checks for
    // integer arithmetic only). Anything else is fail-closed F0904
    // per §17.20's no-fallback rule.
    if (CHECKED_ARITH_INTRINSICS.has(intrinsicName)) {
      if (dispatchArgs.length === 2 && dispatchTypes !== undefined && dispatchTypes.length >= 2) {
        const checkedRes: LookupResult<string> = this.lowerCheckedArithIntrinsic(
          intrinsicName,
          dispatchArgs,
          dispatchTypes,
        );
        if (checkedRes.ok) {
          return checkedRes;
        }
        const isFloatOperand: boolean = isFloatOperandType(this.interner, dispatchTypes[0]!);
        if (!isFloatOperand) {
          this.reportUnresolvedCallee?.(
            "F0904",
            `@intrinsic("${intrinsicName}") cannot resolve a checked-helper operand type (§17.20 no fallback)`,
          );
          return ok<string, NotFound>("");
        }
      } else {
        this.reportUnresolvedCallee?.(
          "F0904",
          `@intrinsic("${intrinsicName}") arithmetic dispatch without operand type information (§17.20 no fallback)`,
        );
        return ok<string, NotFound>("");
      }
    }
    // For type-argument intrinsics (size_of, align_of), the lowered
    // arg expression is `NULL` (because the argument is a type, not
    // a value). Replace it with the C type name derived from the
    // argTypeId so the intrinsic callback emits `sizeof(uint64_t)`
    // instead of `sizeof(NULL)`.
    if (intrinsicName === "size_of" || intrinsicName === "align_of") {
      const resolvedArgTypes: readonly TypeId[] =
        dispatchTypes ?? (recvTypeId !== undefined ? [recvTypeId] : []);
      const typeArgs: string[] = resolvedArgTypes.map((tid: TypeId): string => {
        const layout = this.layout.layoutOf(tid);
        return layout.cTypeName;
      });
      const typeCallback = this.intrinsics.lookup(intrinsicName);
      if (typeCallback === undefined) {
        return notFound<string>();
      }
      return ok<string, NotFound>(typeCallback(typeArgs, this.reportUnresolvedCallee ?? undefined));
    }
    const callback = this.intrinsics.lookup(intrinsicName);
    if (callback === undefined) {
      return notFound<string>();
    }
    return ok<string, NotFound>(callback(dispatchArgs, this.reportUnresolvedCallee ?? undefined));
  }

  private findIntrinsicName(sig: Signature): string | undefined {
    const intrinsicAttr = sig.attributes.find((a) => a.name === "intrinsic" && a.args.length > 0);
    if (intrinsicAttr === undefined) {
      const noAttr: string | undefined = undefined;
      return noAttr;
    }
    const arg = intrinsicAttr.args[0]!;
    if (arg.kind !== "StringLit") {
      const notStr: string | undefined = undefined;
      return notStr;
    }
    return arg.value;
  }

  /**
   * Whether the signature carries `@borrowstrip` (Master Plan §16.3.3).
   *
   * Operator conformances are satisfied by `ref T`, but at the C level
   * the intercepted intrinsic must perform the raw hardware operation on
   * the pointee, not a pointer comparison/arithmetic on the address.
   *
   * @param sig - The callee's signature.
   * @returns `true` iff `@borrowstrip` is attached.
   */
  private sigHasBorrowStrip(sig: Signature): boolean {
    return sig.attributes.some((a) => a.name === "borrowstrip");
  }

  /**
   * Apply §16.3.3 `@borrowstrip` to one lowered argument: when the
   * argument's MIR type is a `Ref`/`Ptr`, structurally strip the pointer
   * indirection so the IntrinsicRegistry callback receives the raw
   * unboxed value. `&(place)` (the lowered form of a `ref T` argument)
   * becomes `(*(&(place)))`, collapsing back to the place's value; an
   * opaque reference variable `p` becomes an explicit deref `(*p)`.
   * Non-pointer arguments pass through unchanged (a monomorphized site
   * may already supply raw values).
   *
   * @param argText   - The lowered C argument expression.
   * @param argTypeId - The argument's MIR type, or `undefined`.
   * @returns The derefenced C expression, or `argText` unchanged.
   */
  private stripBorrowIndirection(argText: string, argTypeId: TypeId | undefined): string {
    let isPointer: boolean = false;
    if (argTypeId !== undefined) {
      const repr: TypeRepr = this.interner.resolve(argTypeId);
      isPointer = repr.kind === "Ref" || repr.kind === "Ptr";
    }
    // The call-argument coercion (CStmtLowering) may have taken a VALUE
    // argument's address (`&(temp)`) to satisfy a `ref T` parameter —
    // after the MIR types were fixed. Such an argument is a pointer at
    // the C level even though its MIR type is the pointee value, so the
    // lowered address-of text is an equally authoritative pointer sign.
    if (!isPointer && argText.startsWith("&")) {
      isPointer = true;
    }
    if (!isPointer) {
      return argText;
    }
    return `(*(${argText}))`;
  }

  /**
   * The §16.3.3 inner type of an argument after borrow stripping: the
   * pointee for a `Ref`/`Ptr`, otherwise the type itself. Used so the
   * checked-arithmetic helper selection sees the RAW operand width, not
   * the reference wrapper.
   *
   * @param argTypeId - The argument's MIR type (always defined at the
   *                    dispatch site — the array element type).
   * @returns The stripped type.
   */
  private borrowStrippedTypeId(argTypeId: TypeId): TypeId {
    const repr: TypeRepr = this.interner.resolve(argTypeId);
    if (repr.kind === "Ref" || repr.kind === "Ptr") {
      return repr.inner;
    }
    return argTypeId;
  }

  /**
   * Look up the module path for a DefId.
   *
   * First consults the {@link NamespaceResolver} callback (which is
   * the canonical source: it returns the full module namespace path
   * like `"core.meta.ast"`, built by the codegen orchestrator from
   * the `ResolvedModule.namespace` field). If the callback returns
   * `undefined`, falls back to the legacy lookup of walking the
   * `SymbolEntry.parentModule` chain.
   */
  private modulePathOf(defId: DefId): string {
    const resolved: string | undefined = this.namespaceResolver(defId);
    if (resolved !== undefined) {
      return resolved;
    }
    const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
    if (entry === undefined) {
      return "_anon";
    }
    if (entry.parentModule !== null) {
      const parentEntry: SymbolEntry | undefined = this.defTable.lookup(entry.parentModule);
      if (parentEntry !== undefined) {
        return parentEntry.name;
      }
    }
    return entry.name;
  }

  /**
   * Emit the string-literal pool for this function.
   *
   * The pool is emitted at file scope (not function scope) so it can
   * be referenced from any function in the translation unit. String literals are emitted as `static const char[]` arrays (NUL-
   * terminated) so they are directly usable with `printf`/`puts`/`fprintf`
   * without triggering GCC's `-Wformat` or `-Wpointer-type` warnings.
   *
   * When a TU-wide {@link WorkspaceLiteralPool} is installed, emission
   * is delegated to the pool, which writes only the content-
   * deduplicated definitions not yet emitted at file scope.
   *
   * @param emitter - The C emitter to write to.
   */
  public emitStringLiteralPool(emitter: import("./CEmitter").CEmitter): void {
    if (this.sharedLiterals !== null) {
      this.sharedLiterals.emitPendingDefinitions(emitter);
      return;
    }
    if (this.stringLiterals.length === 0) {
      return;
    }
    const funcKey: string = `f${this.mirFunc.defId as number}`;
    emitter.appendBlank();
    emitter.appendComment(`String-literal pool for function ${funcKey} (§19 mangled).`);
    for (let i: number = 0; i < this.stringLiterals.length; i += 1) {
      // Entries are stored ALREADY-ESCAPED (see internEscapedLiteral) so
      // byte-string literals are written byte-exactly; no re-escaping here.
      const escaped: string = this.stringLiterals[i]!;
      const symbol: string = this.stringLiteralSymbol(i);
      emitter.appendLine(`static const char ${symbol}[] ASTER_UNUSED = ${escaped};`);
    }
  }

  /**
   * The total number of string literals interned by this function.
   */
  public get stringLiteralCount(): number {
    return this.stringLiterals.length;
  }

  /**
   * The MIR function being lowered (exposed for the statement lowering).
   */
  public get mirFunction(): MirFunction {
    return this.mirFunc;
  }
}

/**
 * The exported block-label mangler, for use by the statement lowering.
 */
export { mangleBlockLabel };

/**
 * Escape a string for inclusion in a C string-literal initializer
 * (module-level form shared by the per-function pool, the TU-wide
 * {@link WorkspaceLiteralPool}, and the TypeInfo name literals).
 *
 * The string is encoded to UTF-8 bytes first, so non-BMP characters
 * become their proper multi-byte sequences. Bytes outside the safely
 * printable ASCII range are emitted as three-digit octal escapes
 * (`\ooo`) rather than hex escapes (`\xNN`): C hex escapes greedily
 * consume every following hex-digit character, so a `\xNN` followed
 * by a literal byte such as `2` or `a` would merge into a single
 * out-of-range escape. Octal escapes are exactly three digits long
 * and therefore unambiguous in every position.
 *
 * @param s - The string to escape.
 * @returns The C string-literal text (including surrounding quotes).
 */
export function escapeCStringLiteral(s: string): string {
  const bytes: Uint8Array = new TextEncoder().encode(s);
  const chunks: string[] = ['"'];
  for (const b of bytes) {
    if (b === 0x22) {
      chunks.push('\\"');
    } else if (b === 0x5c) {
      chunks.push("\\\\");
    } else if (b === 0x0a) {
      chunks.push("\\n");
    } else if (b === 0x0d) {
      chunks.push("\\r");
    } else if (b === 0x09) {
      chunks.push("\\t");
    } else if (b >= 0x20 && b < 0x7f) {
      chunks.push(String.fromCharCode(b));
    } else {
      chunks.push(`\\${b.toString(8).padStart(3, "0")}`);
    }
  }
  chunks.push('"');
  return chunks.join("");
}

/**
 * Escape a RAW BYTE SEQUENCE for inclusion in a C string-literal
 * initializer (byte-string `b"..."` literal pools).
 *
 * Unlike {@link escapeCStringLiteral} — which takes TEXT and encodes it to
 * UTF-8 first — this function escapes the input bytes verbatim, so a byte
 * sequence containing bytes ≥ 0x80 or embedded NULs is preserved byte-for-
 * byte in the emitted `.rodata` array. The escape rules are identical to
 * the text escaper (three-digit octal escapes for non-printable bytes;
 * never hex escapes, which C's longest-match rule would merge with a
 * following hex-digit character).
 *
 * @param bytes - The raw byte sequence.
 * @returns The C string-literal text (including surrounding quotes).
 */
export function escapeCStringBytes(bytes: Uint8Array): string {
  const chunks: string[] = ['"'];
  for (const b of bytes) {
    if (b === 0x22) {
      chunks.push('\\"');
    } else if (b === 0x5c) {
      chunks.push("\\\\");
    } else if (b === 0x0a) {
      chunks.push("\\n");
    } else if (b === 0x0d) {
      chunks.push("\\r");
    } else if (b === 0x09) {
      chunks.push("\\t");
    } else if (b >= 0x20 && b < 0x7f) {
      chunks.push(String.fromCharCode(b));
    } else {
      chunks.push(`\\${b.toString(8).padStart(3, "0")}`);
    }
  }
  chunks.push('"');
  return chunks.join("");
}

/**
 * The UTF-8 byte length of a source-level string.
 *
 * Emitted `aster_text_t` spans pair a UTF-8 C string literal with the
 * byte count of its contents. Source strings are held as host strings
 * whose `length` counts UTF-16 code units, so the byte count must be
 * computed through the same `TextEncoder` UTF-8 mapping this file's
 * escaper uses — the counts coincide for ASCII content but diverge for
 * non-ASCII identifiers and literals (e.g. `é` is 1 code unit but 2
 * bytes, `🚀` is 2 code units but 4 bytes).
 *
 * @param s - The source-level string.
 * @returns The length of the string's UTF-8 encoding in bytes.
 */
export function utf8ByteLength(s: string): number {
  return new TextEncoder().encode(s).length;
}

/**
 * Translation-unit-wide string-literal pool keyed by literal content.
 *
 * Deduplicating identical literal text at TU scope shrinks the emitted
 * C and keeps identical byte sequences in a single `.rodata` entry per
 * translation unit.
 *
 * Every `CExprLowering` in one module TU that is constructed with the
 * same pool instance registers its literals here instead of defining a
 * per-function `_aster_…_str_literal_f<DefId>_<i>` array. Identical
 * text across functions therefore collapses to ONE file-scope
 * `static const char[]` definition per TU:
 *
 * ```text
 * _aster_<module>__str_literal_ws_<poolIndex>
 * ```
 *
 * The pool preserves first-intern emission order and hands out symbols
 * lazily, so definitions can be flushed incrementally at any point
 * while guaranteeing every referenced symbol is defined before any
 * function body that uses it (the prescan walk flushes at TU top).
 * Pooling is scoped per TU: cross-TU deduplication would require
 * external linkage and is deliberately not attempted (host linkers
 * already merge identical `.rodata` contents at `-O1` and above).
 */
export class WorkspaceLiteralPool {
  /** Content → assigned symbol (dedup map). */
  private readonly symbolByContent: Map<string, string> = new Map();
  /** Contents in first-intern order (drives deterministic emission). */
  private readonly contents: string[] = [];
  /** Symbols parallel to {@link #contents}. */
  private readonly symbols: string[] = [];
  /** How many leading entries have been emitted at file scope. */
  private definedUpTo: number = 0;
  /** The owning module namespace (§19 symbol prefix). */
  private readonly modulePath: string;

  /**
   * @param modulePath - The module namespace the TU belongs to.
   */
  public constructor(modulePath: string) {
    this.modulePath = modulePath;
  }

  /**
   * Register a literal and return its (content-deduplicated) symbol.
   *
   * @param content - The literal text.
   * @returns The mangled C identifier for the shared definition.
   */
  public intern(content: string): string {
    return this.internEscaped(escapeCStringLiteral(content));
  }

  /**
   * Register an ALREADY-ESCAPED C string-literal body and return its
   * (content-deduplicated) symbol.
   *
   * Deduplication is keyed on the escaped C form, which is byte-exact and
   * injective: identical byte content always yields one shared `.rodata`
   * array, and raw byte sequences (from `b"..."` literals) can never be
   * widened by a text-encoding step.
   *
   * @param escaped - The escaped C string-literal body, including quotes.
   * @returns The mangled C identifier for the shared definition.
   */
  public internEscaped(escaped: string): string {
    const existing: string | undefined = this.symbolByContent.get(escaped);
    if (existing !== undefined) {
      return existing;
    }
    const index: number = this.contents.length;
    const symbol: string = mangleStringLiteralName(this.modulePath, "ws", index);
    this.symbolByContent.set(escaped, symbol);
    this.contents.push(escaped);
    this.symbols.push(symbol);
    return symbol;
  }

  /**
   * Emit definitions for every interned literal not yet written at
   * file scope. Safe to call any number of times; each call flushes
   * only the pending suffix, keeping definition-before-use ordering.
   *
   * @param emitter - The C emitter to write to.
   */
  public emitPendingDefinitions(emitter: import("./CEmitter").CEmitter): void {
    if (this.definedUpTo >= this.contents.length) {
      return;
    }
    if (this.definedUpTo === 0) {
      emitter.appendBlank();
      emitter.appendComment(
        "=== Shared string-literal pool (content-deduplicated, file scope) ===",
      );
    }
    while (this.definedUpTo < this.contents.length) {
      const i: number = this.definedUpTo;
      this.definedUpTo += 1;
      // Entries are stored ALREADY-ESCAPED (see internEscaped) so raw byte
      // sequences from `b"..."` literals are written byte-exactly.
      const escaped: string = this.contents[i]!;
      emitter.appendLine(`static const char ${this.symbols[i]}[] ASTER_UNUSED = ${escaped};`);
    }
  }

  /** The number of distinct literals registered so far. */
  public get entryCount(): number {
    return this.contents.length;
  }
}
