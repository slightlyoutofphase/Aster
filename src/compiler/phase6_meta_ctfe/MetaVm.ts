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
import { type DefId, makeDefId } from "../common/Symbol";
import { type TypeId } from "../common/Types";
import { type Result, ok, err } from "../common/Result";
import { SYNTHETIC_SPAN } from "../common/Span";
import { type MetaCapabilities } from "../driver/Workspace";
import {
  HygieneContext,
  type HygieneId,
  type HygienicIdent,
  UNTAGGED_HYGIENE_ID,
  E0401_META_CAPABILITY_VIOLATION,
  E0402_CTFE_STEP_LIMIT,
  E0403_META_CALLS_NON_CONST,
  E0405_MACRO_RECURSION_LIMIT,
  makeHygieneId,
  makeUntaggedIdent,
} from "./HygieneContext";

/**
 * A handle to a synthesized AST node held inside the MetaVm's arena.
 *
 * Handles are opaque to the rest of the compiler; only the MetaVm can
 * dereference them. The arena is per-compilation: handles are not stable
 * across `asterc build` invocations.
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
 * The reserved sentinel `DefId` for the quote-synthesis pseudo-intrinsic.
 *
 * Per §11.1 / §12.3, a `quote do ... end` expression must synthesize an AST
 * handle into the MetaVm arena when executed. Because the MIR `Constant` type
 * cannot carry arena handles directly, the {@link MirBuilder} (in
 * `CtfeInterpreter.ts`) lowers a `Quote` expression to a `Call` instruction
 * whose callee is this sentinel DefId and whose sole argument is an `Int`
 * index into the CtfeInterpreter's quote-body side-table.
 *
 * The {@link MetaVm.nestedEvalCall} method recognizes this sentinel BEFORE the
 * meta→const call-discipline check and delegates to
 * {@link MetaVm.handleQuoteSynthesis}, which the {@link CtfeInterpreter}
 * overrides to allocate the body's AST into the arena and return the
 * appropriate `MetaValue` handle (`TypeHandle` for type-position quotes,
 * `ExprHandle` / `DeclHandle` / `AstList` otherwise).
 *
 * The value is a deeply-negative ephemeral id that cannot collide with any
 * real allocated DefId (canonical ids are `>= 0`; ephemeral ids descend from
 * `-1`).
 */
export const QUOTE_SYNTH_DEFID: DefId = makeDefId(-1_000_000);

/**
 * Sentinel DefId for `Ident::new` / `@intrinsic("ast_ident_new")` when the
 * call is recognized by path during MIR lowering (before the extend-method
 * DefId is available in the CTFE name map).
 */
export const AST_IDENT_NEW_DEFID: DefId = makeDefId(-1_000_001);

/**
 * Sentinel DefId for `Expr::from_text` / `@intrinsic("expr_from_text")`.
 */
export const EXPR_FROM_TEXT_DEFID: DefId = makeDefId(-1_000_002);

/**
 * Sentinel DefIds for `Expr` / `AstList` meta-AST methods recognized by
 * path during MIR lowering before extend-method DefIds are available in
 * the CTFE name map. Dispatched via {@link MetaVm.tryInterceptIntrinsicByName}.
 */
export const EXPR_IS_TUPLE_DEFID: DefId = makeDefId(-1_000_003);
export const EXPR_UNWRAP_TUPLE_DEFID: DefId = makeDefId(-1_000_004);
export const EXPR_INTO_LIST_DEFID: DefId = makeDefId(-1_000_005);
export const AST_LIST_LEN_DEFID: DefId = makeDefId(-1_000_006);
export const AST_LIST_GET_DEFID: DefId = makeDefId(-1_000_007);
export const EXPR_FROM_USIZE_DEFID: DefId = makeDefId(-1_000_008);
export const EXPR_FROM_BYTE_DEFID: DefId = makeDefId(-1_000_009);
export const EXPR_FROM_BOOL_DEFID: DefId = makeDefId(-1_000_010);

/**
 * Map a CTFE sentinel DefId to its meta-intrinsic name.
 *
 * @param fnDefId - Callee DefId from a MIR Call.
 * @returns The intrinsic name, or `null` if not a known sentinel.
 */
export function sentinelDefIdToIntrinsicName(fnDefId: DefId): string | null {
  if (fnDefId === EXPR_IS_TUPLE_DEFID) {
    return "expr_is_tuple";
  }
  if (fnDefId === EXPR_UNWRAP_TUPLE_DEFID) {
    return "expr_unwrap_tuple";
  }
  if (fnDefId === EXPR_INTO_LIST_DEFID) {
    return "expr_into_list";
  }
  if (fnDefId === AST_LIST_LEN_DEFID) {
    return "ast_list_len";
  }
  if (fnDefId === AST_LIST_GET_DEFID) {
    return "ast_list_get";
  }
  if (fnDefId === EXPR_FROM_USIZE_DEFID) {
    return "expr_from_usize";
  }
  if (fnDefId === EXPR_FROM_BYTE_DEFID) {
    return "expr_from_byte";
  }
  if (fnDefId === EXPR_FROM_BOOL_DEFID) {
    return "expr_from_bool";
  }
  const absent: string | null = null;
  return absent;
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
export type MetaValue =
  | { readonly kind: "DeclHandle"; readonly id: AstHandleId }
  | { readonly kind: "ExprHandle"; readonly id: AstHandleId }
  | { readonly kind: "TypeHandle"; readonly id: AstHandleId }
  | { readonly kind: "PatHandle"; readonly id: AstHandleId }
  | { readonly kind: "Int"; readonly n: bigint }
  | { readonly kind: "Bool"; readonly b: boolean }
  | { readonly kind: "Text"; readonly s: string }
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
export class MetaVm {
  /** The AST arena (handles assigned monotonically). */
  private readonly arena: ArenaEntry[] = [];
  /** The granted meta capabilities (per the root package's manifest). */
  private readonly capabilities: MetaCapabilities;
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
  /** The error accumulator. */
  private readonly errors: MetaVmError[] = [];
  /**
   * The lookup callback for resolving a `DefId` to its `MirFunction`.
   *
   * Per §12.1, the `ctfe_eval` query demands `mir_of(DefId)`; the lookup
   * callback is the bridge to the demand-driven query engine.
   */
  private readonly mirProvider: (defId: DefId) => MirFunction | null;
  /**
   * The lookup callback for determining whether a `DefId` refers to a
   * `meta fun`, a `const fun`, or a plain runtime `fun`.
   *
   * Per §11.8, `meta fun`s may only call `meta fun` or `const fun` targets.
   */
  protected readonly funKindProvider: (defId: DefId) => "meta" | "const" | "runtime" | "extern";

  /**
   * Optional provider mapping a function DefId to its defining workspace
   * {@link ModuleId} for declaration-site visibility tagging (§12.3.1).
   */
  private moduleIdProvider: ((defId: DefId) => number | null) | null = null;

  /**
   * Stack of active macro-expansion tags (hygiene + origin module).
   * Pushed for each `meta fun` `evalCall` frame.
   */
  private readonly expansionTagStack: {
    readonly hygieneId: HygieneId;
    readonly originModuleId: number | null;
  }[] = [];

  /**
   * Optional provider that materializes {@link MetaTypeInfo} from a
   * TypeHandle arena payload (typically a {@link TypeNode}). Wired by the
   * query orchestrator after Phase 5 so reflection intrinsics demand
   * `signature_of` rather than returning empty stubs (§12.1).
   */
  private typeInfoProvider: ((typeNodePayload: unknown) => MetaTypeInfo | null) | null = null;

  /**
   * Construct a `MetaVm`.
   *
   * @param capabilities     - The granted meta capabilities.
   * @param mirProvider      - The callback that resolves a DefId to its
   *                           lowered `MirFunction` (or `null` if unavailable).
   * @param funKindProvider  - The callback that classifies a function DefId
   *                           as `meta`/`const`/`runtime`/`extern`.
   * @param stepLimit        - The CTFE step limit (default 10,000,000).
   */
  public constructor(
    capabilities: MetaCapabilities,
    mirProvider: (defId: DefId) => MirFunction | null,
    funKindProvider: (defId: DefId) => "meta" | "const" | "runtime" | "extern",
    stepLimit: number = 10_000_000,
  ) {
    this.capabilities = capabilities;
    this.mirProvider = mirProvider;
    this.funKindProvider = funKindProvider;
    this.stepLimit = stepLimit;
    this.steps = 0;
    this.hygiene = new HygieneContext();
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
   * Allocate a fresh AST arena handle and store the payload.
   *
   * @param payload      - The AST node's serialized form.
   * @param hygieneId    - The hygiene id of the synthesizing macro.
   * @param originModule - The origin module of the synthesizing macro.
   * @returns The newly-assigned `AstHandleId`.
   */
  public allocAst(payload: unknown, hygieneId: HygieneId, originModule: unknown): AstHandleId {
    const id: AstHandleId = makeAstHandleId(this.arena.length);
    this.arena.push({ id, payload, hygieneId, originModule });
    return id;
  }

  /**
   * Dereference an AST handle.
   *
   * @param id - The handle.
   * @returns The arena entry, or `null` if the handle is out of range.
   */
  public derefAst(id: AstHandleId): ArenaEntry | null {
    if (id < 0 || id >= this.arena.length) {
      const absent: ArenaEntry | null = null;
      return absent;
    }
    const entry: ArenaEntry | undefined = this.arena[id];
    if (entry === undefined) {
      const absent: ArenaEntry | null = null;
      return absent;
    }
    return entry;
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
   * Check the given capability and emit `E0401` if not granted.
   *
   * @param capability - The capability to check.
   * @param defId      - The DefId of the executing meta fun.
   * @returns `true` if the capability is granted; `false` (with `E0401`
   *          emitted) otherwise.
   */
  public checkCapability(
    capability: "readEnv" | "filesystem" | "network",
    defId: DefId | null,
  ): boolean {
    if (this.capabilities[capability]) {
      return true;
    }
    this.emitError(
      E0401_META_CAPABILITY_VIOLATION,
      `Meta capability violation: "${capability}" is not granted by the package manifest`,
      defId,
    );
    return false;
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
      this.emitError(
        E0402_CTFE_STEP_LIMIT,
        `CTFE step limit (${this.stepLimit}) exceeded in meta function`,
        null,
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
   * Evaluate a `meta fun` or `const fun` call.
   *
   * This is the public entry point invoked by the `ctfe_eval` query.
   *
   * @param defId - The DefId of the target function.
   * @param args  - The compile-time-known arguments.
   * @returns `ok(MetaValue)` on success; `err(MetaVmError[])` on failure.
   */
  public async evalCall(
    defId: DefId,
    args: readonly MetaValue[],
  ): Promise<Result<MetaValue, readonly MetaVmError[]>> {
    const mir: MirFunction | null = this.mirProvider(defId);
    if (mir === null) {
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Cannot evaluate DefId ${defId}: no MIR available (function not yet lowered)`,
        defId,
      );
      return err(this.errors.slice());
    }
    if (mir.body === null) {
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Cannot evaluate DefId ${defId}: function has no body (extern declaration)`,
        defId,
      );
      return err(this.errors.slice());
    }
    // Check the meta→const call discipline (§11.8). A `meta fun` may call
    // only `meta fun` or `const fun` targets; a `const fun` may call only
    // other `const fun`s.
    const targetKind = this.funKindProvider(defId);
    if (targetKind === "runtime" || targetKind === "extern") {
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Meta function cannot call non-const runtime function (DefId ${defId})`,
        defId,
      );
      return err(this.errors.slice());
    }
    // Push a fresh macro-expansion frame for hygiene depth tracking.
    this.hygiene.pushFrame();
    if (this.hygiene.isDepthExceeded()) {
      this.emitError(
        E0405_MACRO_RECURSION_LIMIT,
        `Infinite recursion in macro AST synthesis (depth > 100)`,
        defId,
      );
      this.hygiene.popFrame();
      return err(this.errors.slice());
    }
    const pushedExpansionTags: boolean = targetKind === "meta";
    if (pushedExpansionTags) {
      const originModuleId: number | null =
        this.moduleIdProvider !== null ? this.moduleIdProvider(defId) : null;
      this.expansionTagStack.push({
        hygieneId: this.hygiene.freshHygieneId(),
        originModuleId,
      });
    }
    try {
      const result: MetaValue = await this.execBody(mir.body, args, defId);
      return ok(result);
    } catch (e: unknown) {
      const msg: string = e instanceof Error ? e.message : String(e);
      this.emitError(E0403_META_CALLS_NON_CONST, `MetaVm execution threw: ${msg}`, defId);
      return err(this.errors.slice());
    } finally {
      if (pushedExpansionTags) {
        this.expansionTagStack.pop();
      }
      this.hygiene.popFrame();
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
   * Blocking MIR execution for sync Phase-5 / Phase-8 CTFE callbacks.
   *
   * Shares the step limit and yield-request flag with {@link execBody}, but
   * clears the flag without awaiting the event loop. The cooperative
   * `await` yield path (§12.4) is provided by {@link evalCall} /
   * {@link execBody} for `ctfe_eval` and other async entry points.
   *
   * @param body - The MIR body to execute.
   * @param args - The argument values (one per parameter local).
   * @param defId - The DefId of the executing function (for diagnostics).
   * @returns The returned `MetaValue`.
   */
  protected execBodyBlocking(body: MirBody, args: readonly MetaValue[], defId: DefId): MetaValue {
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
    let currentBlock: BlockId = makeBlockId(0);
    while (true) {
      if (!this.tick()) {
        return metaUnit();
      }
      if (this.shouldYield) {
        // Sync callers cannot await; clear the flag and continue under the
        // step limit. Async {@link execBody} performs the real yield.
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
        const outcome: InstrOutcome = this.execInstrBlocking(instr, locals, defId);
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
      const fnDefId: DefId | null = this.extractDefIdFromOperand(instr.func);
      if (fnDefId === null) {
        this.emitError(
          E0403_META_CALLS_NON_CONST,
          `MetaVm Call: cannot extract DefId from operand`,
          defId,
        );
        return { kind: "error" };
      }
      const result: MetaValue = await this.nestedEvalCall(fnDefId, argValues, defId);
      this.storePlace(instr.dest, result, locals);
      return { kind: "jump", target: instr.next };
    }
    return this.execInstrNonCall(instr, locals, defId);
  }

  /**
   * Blocking instruction execution for {@link execBodyBlocking}.
   *
   * @param instr  - The instruction.
   * @param locals - The locals array (mutated in place).
   * @param defId  - The DefId of the executing function.
   * @returns The outcome: jump, return, or continue.
   */
  private execInstrBlocking(instr: MirInstr, locals: MetaValue[], defId: DefId): InstrOutcome {
    if (instr.kind === "Call") {
      const argValues: MetaValue[] = instr.args.map((op: Operand): MetaValue =>
        this.evalOperand(op, locals),
      );
      const fnDefId: DefId | null = this.extractDefIdFromOperand(instr.func);
      if (fnDefId === null) {
        this.emitError(
          E0403_META_CALLS_NON_CONST,
          `MetaVm Call: cannot extract DefId from operand`,
          defId,
        );
        return { kind: "error" };
      }
      const result: MetaValue = this.nestedEvalCallBlocking(fnDefId, argValues, defId);
      this.storePlace(instr.dest, result, locals);
      return { kind: "jump", target: instr.next };
    }
    return this.execInstrNonCall(instr, locals, defId);
  }

  /**
   * Non-`Call` MIR instruction execution shared by async and blocking paths.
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
          `MetaVm Call must be handled by async/blocking Call dispatch`,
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
        return this.evalOperand(rvalue.operand, locals);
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
    // Fallback: comparison ops return false; arithmetic returns Unit.
    if (op === "Eq" || op === "Ne" || op === "Lt" || op === "Le" || op === "Gt" || op === "Ge") {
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
      case "GlobalRef":
        // A GlobalRef references a top-level const/static by DefId.
        // The CTFE interpreter's constValueCache (if populated) has
        // the resolved value. The MetaVm base class does not have
        // access to the cache, so it returns Unit. The CtfeInterpreter
        // subclass overrides this via its lowerPathExpr which checks
        // the cache before emitting a GlobalRef.
        return metaUnit();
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
        // In-place mutation for primitive wrappers (per §12.4): we replace
        // the slot, but the MetaValue itself is immutable so this is
        // safe.
        locals[localIdx] = value;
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
    // Quote-synthesis pseudo-intrinsic (§11.1 / §12.3). Recognized BEFORE
    // the meta→const call-discipline check so the sentinel never reaches
    // `funKindProvider` (which would reject an unknown id as runtime). The
    // CtfeInterpreter overrides {@link handleQuoteSynthesis} to allocate
    // the quote body's AST into the arena and return the handle.
    if (fnDefId === QUOTE_SYNTH_DEFID) {
      return this.handleQuoteSynthesis(args, callerDefId);
    }
    if (fnDefId === AST_IDENT_NEW_DEFID || fnDefId === EXPR_FROM_TEXT_DEFID) {
      const iname: string = fnDefId === AST_IDENT_NEW_DEFID ? "ast_ident_new" : "expr_from_text";
      const intercepted: MetaValue | null = this.tryInterceptIntrinsicByName(
        iname,
        args,
        callerDefId,
      );
      if (intercepted !== null) {
        return intercepted;
      }
      return metaUnit();
    }
    const sentinelIntrinsic: string | null = sentinelDefIdToIntrinsicName(fnDefId);
    if (sentinelIntrinsic !== null) {
      const intercepted: MetaValue | null = this.tryInterceptIntrinsicByName(
        sentinelIntrinsic,
        args,
        callerDefId,
      );
      if (intercepted !== null) {
        return intercepted;
      }
      return metaUnit();
    }
    // Check meta→const call discipline (§11.8).
    const targetKind = this.funKindProvider(fnDefId);
    if (targetKind === "runtime" || targetKind === "extern") {
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Meta function (DefId ${callerDefId}) cannot call non-const runtime function (DefId ${fnDefId})`,
        callerDefId,
      );
      return metaUnit();
    }
    // Intercept meta intrinsics (§12.1).
    const intrinsicResult: MetaValue | null = this.tryInterceptIntrinsic(
      fnDefId,
      args,
      callerDefId,
    );
    if (intrinsicResult !== null) {
      return intrinsicResult;
    }
    // Nested calls await the public evalCall path so hygiene frames, the
    // step counter, and §12.4 event-loop yields stay consistent.
    const r: Result<MetaValue, readonly MetaVmError[]> = await this.evalCall(fnDefId, args);
    if (r.ok) {
      return r.value;
    }
    return metaUnit();
  }

  /**
   * Blocking nested call for {@link execBodyBlocking}.
   *
   * @param fnDefId - Callee DefId.
   * @param args - Arguments.
   * @param callerDefId - Caller DefId for diagnostics.
   * @returns Call result.
   */
  private nestedEvalCallBlocking(
    fnDefId: DefId,
    args: readonly MetaValue[],
    callerDefId: DefId,
  ): MetaValue {
    if (fnDefId === QUOTE_SYNTH_DEFID) {
      return this.handleQuoteSynthesis(args, callerDefId);
    }
    if (fnDefId === AST_IDENT_NEW_DEFID || fnDefId === EXPR_FROM_TEXT_DEFID) {
      const iname: string = fnDefId === AST_IDENT_NEW_DEFID ? "ast_ident_new" : "expr_from_text";
      const intercepted: MetaValue | null = this.tryInterceptIntrinsicByName(
        iname,
        args,
        callerDefId,
      );
      if (intercepted !== null) {
        return intercepted;
      }
      return metaUnit();
    }
    const sentinelIntrinsic: string | null = sentinelDefIdToIntrinsicName(fnDefId);
    if (sentinelIntrinsic !== null) {
      const intercepted: MetaValue | null = this.tryInterceptIntrinsicByName(
        sentinelIntrinsic,
        args,
        callerDefId,
      );
      if (intercepted !== null) {
        return intercepted;
      }
      return metaUnit();
    }
    const targetKind = this.funKindProvider(fnDefId);
    if (targetKind === "runtime" || targetKind === "extern") {
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Meta function (DefId ${callerDefId}) cannot call non-const runtime function (DefId ${fnDefId})`,
        callerDefId,
      );
      return metaUnit();
    }
    const intrinsicResult: MetaValue | null = this.tryInterceptIntrinsic(
      fnDefId,
      args,
      callerDefId,
    );
    if (intrinsicResult !== null) {
      return intrinsicResult;
    }
    const r: Result<MetaValue, readonly MetaVmError[]> = this.evalCallBlocking(fnDefId, args);
    if (r.ok) {
      return r.value;
    }
    return metaUnit();
  }

  /**
   * Blocking `evalCall` for sync Phase-5 / Phase-8 CTFE entry points.
   *
   * @param defId - Target function DefId.
   * @param args - Compile-time arguments.
   * @returns Evaluation result.
   */
  public evalCallBlocking(
    defId: DefId,
    args: readonly MetaValue[],
  ): Result<MetaValue, readonly MetaVmError[]> {
    const mir: MirFunction | null = this.mirProvider(defId);
    if (mir === null) {
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Cannot evaluate DefId ${defId}: no MIR available (function not yet lowered)`,
        defId,
      );
      return err(this.errors.slice());
    }
    if (mir.body === null) {
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Cannot evaluate DefId ${defId}: function has no body (extern declaration)`,
        defId,
      );
      return err(this.errors.slice());
    }
    const targetKind = this.funKindProvider(defId);
    if (targetKind === "runtime" || targetKind === "extern") {
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Meta function cannot call non-const runtime function (DefId ${defId})`,
        defId,
      );
      return err(this.errors.slice());
    }
    this.hygiene.pushFrame();
    if (this.hygiene.isDepthExceeded()) {
      this.emitError(
        E0405_MACRO_RECURSION_LIMIT,
        `Infinite recursion in macro AST synthesis (depth > 100)`,
        defId,
      );
      this.hygiene.popFrame();
      return err(this.errors.slice());
    }
    const pushedExpansionTags: boolean = targetKind === "meta";
    if (pushedExpansionTags) {
      const originModuleId: number | null =
        this.moduleIdProvider !== null ? this.moduleIdProvider(defId) : null;
      this.expansionTagStack.push({
        hygieneId: this.hygiene.freshHygieneId(),
        originModuleId,
      });
    }
    try {
      const result: MetaValue = this.execBodyBlocking(mir.body, args, defId);
      return ok(result);
    } catch (e: unknown) {
      const msg: string = e instanceof Error ? e.message : String(e);
      this.emitError(E0403_META_CALLS_NON_CONST, `MetaVm execution threw: ${msg}`, defId);
      return err(this.errors.slice());
    } finally {
      if (pushedExpansionTags) {
        this.expansionTagStack.pop();
      }
      this.hygiene.popFrame();
    }
  }

  /**
   * Quote-synthesis hook, invoked when {@link nestedEvalCall} recognizes the
   * {@link QUOTE_SYNTH_DEFID} sentinel.
   *
   * The base implementation returns `Unit`; the {@link CtfeInterpreter}
   * overrides this to read the quote-body index from `args[0]`, look up the
   * registered `Stmt[]` body, synthesize the corresponding AST handle(s)
   * into the arena via {@link allocAst}, and return the appropriate
   * `MetaValue` (`TypeHandle` / `ExprHandle` / `DeclHandle` / `AstList`).
   *
   * @param args        - The call arguments. `args[0]` is an `Int` index into
   *                      the CtfeInterpreter's quote-body side-table.
   * @param callerDefId - The DefId of the calling function (for diagnostics).
   * @returns The synthesized `MetaValue` handle. The base returns `Unit`.
   */
  protected handleQuoteSynthesis(args: readonly MetaValue[], callerDefId: DefId): MetaValue {
    void args;
    void callerDefId;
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
   * @returns The result `MetaValue`, or `null` if the call is not an
   *          intrinsic.
   */
  private tryInterceptIntrinsic(
    fnDefId: DefId,
    args: readonly MetaValue[],
    callerDefId: DefId,
  ): MetaValue | null {
    // The intrinsic name is looked up via the builtin table. We use the
    // DefId to find the name, then dispatch.
    const name: string | null = this.lookupIntrinsicName(fnDefId);
    if (name === null) {
      const absent: MetaValue | null = null;
      return absent;
    }
    return this.tryInterceptIntrinsicByName(name, args, callerDefId);
  }

  /**
   * Dispatch a named meta intrinsic (§12.1).
   *
   * @param name        - Intrinsic name (e.g. `ast_ident_new`).
   * @param args        - Call arguments.
   * @param callerDefId - Calling function DefId.
   * @returns The result, or `null` when the name is not an intrinsic.
   */
  private tryInterceptIntrinsicByName(
    name: string,
    args: readonly MetaValue[],
    callerDefId: DefId,
  ): MetaValue | null {
    switch (name) {
      // Literal constructor intrinsics (core.meta.ast Expr::from_*).
      case "expr_from_text": {
        if (args.length < 1 || args[0] === undefined) {
          return metaUnit();
        }
        const textArg: MetaValue = args[0];
        if (textArg.kind !== "Text") {
          this.emitError(
            E0403_META_CALLS_NON_CONST,
            `${name}: expected Text argument, got ${textArg.kind}`,
            callerDefId,
          );
          return metaUnit();
        }
        const handle: AstHandleId = this.allocAst(
          { kind: "StringLit", value: textArg.s, span: SYNTHETIC_SPAN },
          UNTAGGED_HYGIENE_ID,
          null,
        );
        return { kind: "ExprHandle", id: handle };
      }
      case "ast_ident_new": {
        // `ast.Ident::new`: Text → untagged DeclHandle Ident (§11.7).
        if (args.length < 1 || args[0] === undefined) {
          return metaUnit();
        }
        const textArg: MetaValue = args[0];
        if (textArg.kind !== "Text") {
          this.emitError(
            E0403_META_CALLS_NON_CONST,
            `${name}: expected Text argument, got ${textArg.kind}`,
            callerDefId,
          );
          return metaUnit();
        }
        const hygieneId: HygieneId = UNTAGGED_HYGIENE_ID;
        const ident: HygienicIdent = makeUntaggedIdent(textArg.s, null);
        const handle: AstHandleId = this.allocAst({ kind: "Ident", ident }, hygieneId, null);
        return { kind: "DeclHandle", id: handle };
      }
      case "expr_from_usize": {
        if (args.length < 1 || args[0] === undefined) {
          return metaUnit();
        }
        const v: MetaValue = args[0];
        const n: bigint = v.kind === "Int" ? v.n : 0n;
        const handle: AstHandleId = this.allocAst(
          { kind: "IntLit", value: n, suffix: "usize", span: SYNTHETIC_SPAN },
          UNTAGGED_HYGIENE_ID,
          null,
        );
        return { kind: "ExprHandle", id: handle };
      }
      case "expr_from_byte": {
        if (args.length < 1 || args[0] === undefined) {
          return metaUnit();
        }
        const v: MetaValue = args[0];
        let byteVal: number = 0;
        if (v.kind === "Int") {
          byteVal = Number(v.n) & 0xff;
        } else if (v.kind === "Bytes" && v.data.length > 0) {
          byteVal = v.data[0]!;
        }
        const bytes: Uint8Array = new Uint8Array([byteVal]);
        const handle: AstHandleId = this.allocAst(
          { kind: "ByteLit", value: bytes, span: SYNTHETIC_SPAN },
          UNTAGGED_HYGIENE_ID,
          null,
        );
        return { kind: "ExprHandle", id: handle };
      }
      case "expr_from_bool": {
        if (args.length < 1 || args[0] === undefined) {
          return metaUnit();
        }
        const v: MetaValue = args[0];
        const b: boolean = v.kind === "Bool" ? v.b : false;
        const handle: AstHandleId = this.allocAst(
          { kind: "BoolLit", value: b, span: SYNTHETIC_SPAN },
          UNTAGGED_HYGIENE_ID,
          null,
        );
        return { kind: "ExprHandle", id: handle };
      }
      // AST inspection intrinsics.
      case "expr_is_tuple": {
        if (args.length < 1 || args[0] === undefined) {
          return metaBool(false);
        }
        const a: MetaValue = args[0];
        if (a.kind !== "ExprHandle") {
          return metaBool(false);
        }
        const entry: ArenaEntry | null = this.derefAst(a.id);
        if (entry === null) {
          return metaBool(false);
        }
        const payload = entry.payload as { readonly kind: string };
        return metaBool(payload.kind === "Tuple");
      }
      case "expr_unwrap_tuple": {
        if (args.length < 1 || args[0] === undefined) {
          return metaUnit();
        }
        const a: MetaValue = args[0];
        if (a.kind !== "ExprHandle") {
          return metaUnit();
        }
        const entry: ArenaEntry | null = this.derefAst(a.id);
        if (entry === null) {
          return metaUnit();
        }
        const payload = entry.payload as {
          readonly kind: string;
          readonly elems?: readonly unknown[];
        };
        if (payload.kind !== "Tuple" || payload.elems === undefined) {
          return metaUnit();
        }
        // Wrap each tuple element as an ExprHandle and return as AstList.
        const items: MetaValue[] = payload.elems.map((p: unknown): MetaValue => {
          const h: AstHandleId = this.allocAst(p, entry.hygieneId, entry.originModule);
          return { kind: "ExprHandle", id: h };
        });
        return { kind: "AstList", items };
      }
      case "expr_into_list": {
        // Convert a single ExprHandle into a single-element AstList.
        if (args.length < 1 || args[0] === undefined) {
          return { kind: "AstList", items: [] };
        }
        return { kind: "AstList", items: [args[0]] };
      }
      case "ast_list_len": {
        if (args.length < 1 || args[0] === undefined) {
          return metaInt(0n);
        }
        const a: MetaValue = args[0];
        if (a.kind === "AstList" || a.kind === "Array") {
          return metaInt(BigInt(a.items.length));
        }
        return metaInt(0n);
      }
      case "ast_list_get": {
        if (args.length < 2 || args[0] === undefined || args[1] === undefined) {
          return metaUnit();
        }
        const list: MetaValue = args[0];
        const idx: MetaValue = args[1];
        if ((list.kind !== "AstList" && list.kind !== "Array") || idx.kind !== "Int") {
          return metaUnit();
        }
        return list.items[Number(idx.n)] ?? metaUnit();
      }
      // Reflection intrinsics.
      case "type_info": {
        if (args.length < 1 || args[0] === undefined) {
          return metaUnit();
        }
        const a: MetaValue = args[0];
        if (a.kind !== "TypeHandle") {
          this.emitError(
            E0403_META_CALLS_NON_CONST,
            `type_info: expected TypeHandle, got ${a.kind}`,
            callerDefId,
          );
          return metaUnit();
        }
        const entry: ArenaEntry | null = this.derefAst(a.id);
        if (entry === null) {
          this.emitError(
            E0403_META_CALLS_NON_CONST,
            `type_info: TypeHandle is not in the arena`,
            callerDefId,
          );
          return metaUnit();
        }
        if (this.typeInfoProvider === null) {
          this.emitError(
            E0403_META_CALLS_NON_CONST,
            `type_info: SignatureProvider is not wired`,
            callerDefId,
          );
          return metaUnit();
        }
        const info: MetaTypeInfo | null = this.typeInfoProvider(entry.payload);
        if (info === null) {
          this.emitError(
            E0403_META_CALLS_NON_CONST,
            `type_info: cannot resolve TypeHandle to a nominal signature`,
            callerDefId,
          );
          return metaUnit();
        }
        return { kind: "TypeInfo", info };
      }
      case "type_info_fields": {
        if (args.length < 1 || args[0] === undefined) {
          return metaUnit();
        }
        const a: MetaValue = args[0];
        if (a.kind !== "TypeInfo") {
          this.emitError(
            E0403_META_CALLS_NON_CONST,
            `type_info_fields: expected TypeInfo, got ${a.kind}`,
            callerDefId,
          );
          return metaUnit();
        }
        const items: MetaValue[] = a.info.fields.map((field: MetaFieldInfo): MetaValue => ({
          kind: "Field",
          field,
        }));
        return { kind: "Array", items };
      }
      case "field_name": {
        if (args.length < 1 || args[0] === undefined) {
          return metaText("");
        }
        const a: MetaValue = args[0];
        if (a.kind === "Field") {
          return metaText(a.field.name);
        }
        // Tolerate legacy TypeInfo receivers by returning the first field name.
        if (a.kind === "TypeInfo") {
          if (a.info.fields.length === 0) {
            return metaText("");
          }
          return metaText(a.info.fields[0]!.name);
        }
        return metaText("");
      }
      case "field_type_node": {
        if (args.length < 1 || args[0] === undefined || args[0].kind !== "Field") {
          return metaUnit();
        }
        const handle: AstHandleId = this.allocAst(
          args[0].field.typeNodePayload,
          UNTAGGED_HYGIENE_ID,
          null,
        );
        return { kind: "TypeHandle", id: handle };
      }
      case "type_node_name": {
        if (args.length < 1 || args[0] === undefined) {
          return metaText("");
        }
        const a: MetaValue = args[0];
        if (a.kind !== "TypeHandle") {
          return metaText("");
        }
        const entry: ArenaEntry | null = this.derefAst(a.id);
        if (entry === null) {
          return metaText("");
        }
        return metaText(typeNodeDisplayName(entry.payload));
      }
      case "type_node_is_generic_instantiation_of": {
        if (args.length < 2 || args[0] === undefined || args[1] === undefined) {
          return metaBool(false);
        }
        const selfArg: MetaValue = args[0];
        const templateArg: MetaValue = args[1];
        if (selfArg.kind !== "TypeHandle" || templateArg.kind !== "TypeHandle") {
          return metaBool(false);
        }
        const selfEntry: ArenaEntry | null = this.derefAst(selfArg.id);
        const templateEntry: ArenaEntry | null = this.derefAst(templateArg.id);
        if (selfEntry === null || templateEntry === null) {
          return metaBool(false);
        }
        return metaBool(typeNodeIsGenericInstantiationOf(selfEntry.payload, templateEntry.payload));
      }
      // Standard library / C-like intrinsics callable from const/meta fun.
      case "addr":
        // CTFE pointers are the underlying values (Leak Boundary checked
        // at return). `addr(x)` yields `x` so unsafe Text/Span views that
        // reinterpret `addr(*self)` as a fat pointer keep working.
        return args.length > 0 && args[0] !== undefined ? args[0] : metaUnit();
      case "as_slice": {
        // `Text.as_slice` / `Bytes.as_slice`: under CTFE the value already
        // is the byte view; return it unchanged.
        if (args.length < 1 || args[0] === undefined) {
          return metaUnit();
        }
        return args[0];
      }
      case "array_len":
      case "span_len": {
        if (args.length < 1 || args[0] === undefined) {
          return metaInt(0n);
        }
        const a: MetaValue = args[0];
        if (a.kind === "Array" || a.kind === "AstList") {
          return metaInt(BigInt(a.items.length));
        }
        if (a.kind === "Text") {
          return metaInt(BigInt(a.s.length));
        }
        if (a.kind === "Bytes") {
          return metaInt(BigInt(a.data.length));
        }
        return metaInt(0n);
      }
      case "span_ptr": {
        if (args.length < 1 || args[0] === undefined) {
          return metaUnit();
        }
        return args[0];
      }
      case "size_of":
      case "align_of":
        return metaInt(0n);
      case "panic":
        this.emitError(
          E0403_META_CALLS_NON_CONST,
          `CTFE: panic called at compile time`,
          callerDefId,
        );
        return metaUnit();
      case "spawn":
      case "await":
      case "yield_now":
        this.emitError(
          E0403_META_CALLS_NON_CONST,
          `CTFE: async intrinsic "${name}" cannot be invoked at compile time`,
          callerDefId,
        );
        return metaUnit();
      default: {
        // Not an intrinsic we recognize. Return null to fall through to
        // the user-defined function call path.
        const absent: MetaValue | null = null;
        return absent;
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
   * Active expansion tags for the innermost `meta fun` frame, if any.
   *
   * @returns Hygiene id and origin module, or null when not expanding.
   */
  public currentExpansionTags(): {
    readonly hygieneId: HygieneId;
    readonly originModuleId: number | null;
  } | null {
    if (this.expansionTagStack.length === 0) {
      const absent: {
        readonly hygieneId: HygieneId;
        readonly originModuleId: number | null;
      } | null = null;
      return absent;
    }
    return this.expansionTagStack[this.expansionTagStack.length - 1]!;
  }

  /**
   * Look up the source-level name of an intrinsic function by its DefId.
   *
   * @param defId - The DefId.
   * @returns The intrinsic name, or `null` if not an intrinsic.
   */
  private lookupIntrinsicName(defId: DefId): string | null {
    if (this.intrinsicNameProvider === null) {
      const absent: string | null = null;
      return absent;
    }
    return this.intrinsicNameProvider(defId);
  }

  /**
   * Extract a `DefId` from a `Call` instruction's `func` operand.
   *
   * The operand is either a `Use` of a place that holds a function pointer
   * (whose DefId we stored as a constant), or a `Const` of kind `Int`
   * carrying the DefId directly.
   *
   * @param operand - The operand.
   * @returns The DefId, or `null` if not extractable.
   */
  private extractDefIdFromOperand(operand: Operand): DefId | null {
    if (operand.kind === "Const") {
      if (operand.value.kind === "Int") {
        // MIR Const(Int) stores DefIds as bigint (CfgBuilder) or as a
        // numeric cast (CTFE MirBuilder). Normalize to a number DefId so
        // Map lookups in funDeclByDefId / funKindProvider succeed
        // (`Map.get(810n)` !== `Map.get(810)` → false E0403 on const funs).
        const raw: bigint | number = operand.value.value;
        const asNumber: number = typeof raw === "bigint" ? Number(raw) : Number(raw);
        // Allow negative sentinel DefIds (QUOTE_SYNTH, AST constructors).
        if (!Number.isSafeInteger(asNumber)) {
          const absentBad: DefId | null = null;
          return absentBad;
        }
        return asNumber as DefId;
      }
      const absent: DefId | null = null;
      return absent;
    }
    // Use: look up the place's value. For a function reference, the
    // lowering would have stored the DefId as an Int MetaValue.
    // For the minimal interpreter, we rely on the Const path.
    const absent: DefId | null = null;
    return absent;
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
