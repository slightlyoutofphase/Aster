/**
 * @file CtfeInterpreter.ts
 * @module asterc.phase6_meta_ctfe.ctfe
 *
 * Compile-Time Function Evaluation (CTFE) interpreter.
 *
 * Per Master Plan §12.4, CTFE evaluates:
 *   - `const` declarations whose initializers are `const fun` calls or
 *     literal expressions.
 *   - `const fun` bodies called with compile-time-known arguments.
 *   - Const generic parameters (type-level constants).
 *   - Compile-time overflow checks on numeric literals.
 *   - `static` initializers (which must be completely evaluable at compile
 *     time).
 *   - `meta fun` helper calls to `const fun`.
 *
 * ## MIR Interpretation
 *
 * Per AGENTS.md and §12.1, the CTFE interpreter is a MIR bytecode
 * interpreter (NOT an AST interpreter). It inherits from {@link MetaVm}
 * and shares the AST arena, capabilities sandbox, and step counter.
 *
 * ## MIR Source: Phase 8 `mir_of`
 *
 * Per §12.1, the `ctfe_eval` query demands `mir_of(DefId)` from Phase 8's
 * BorrowChecker. The query orchestrator wires the BorrowChecker's
 * `mirOf(defId)` as the external MIR provider via
 * {@link CtfeInterpreter.setExternalMirProvider}. When the external
 * provider is set, {@link provideMir} delegates to it, returning the real
 * Phase 8-lowered MIR for every const/meta function.
 *
 * A fallback internal `MirBuilder` remains for const initializer
 * *expressions* (which are not function declarations and therefore have no
 * `mir_of` entry). The `MirBuilder.buildExpr` method lowers these
 * expressions to MIR for direct execution by the MetaVm.
 *
 * ## Async Yielding (§12.4)
 *
 * The interpreter is `Promise`-based. Every 10,000 steps, it explicitly
 * yields to the event loop via `setImmediate` to prevent locking the
 * single-threaded V8 engine.
 *
 * ## In-Place Register Mutation (§12.4)
 *
 * Local variable slots are mutated in place rather than reallocating
 * `MetaValue` wrappers per assignment. The {@link MetaValue} primitive
 * wrappers (`Int`, `Bool`, `Text`) are immutable; the locals array holds
 * direct references that are replaced wholesale on assignment.
 *
 * ## Leak Boundary (§6.4.1)
 *
 * A `const fun` may internally allocate during CTFE, but the final yielded
 * value must be a flat, structurally verifiable value. If the result
 * contains a pointer derived from an internal CTFE allocation (not from a
 * `static`/`const`), the interpreter emits
 * `E0502: const value cannot contain runtime pointer to CTFE allocation`.
 */

import {
  type MirFunction,
  type MirBody,
  type MirInstr,
  type BasicBlock,
  type LocalId,
  type LocalDecl,
  type Operand,
  type Constant,
  type Rvalue,
  type Place,
  type Projection,
  type BinaryOp,
  type UnaryOp,
  makeBlockId,
  makeLocalId,
} from "../mir/MirNodes";
import { type DefId } from "../common/Symbol";
import { type TypeId, type TypeRepr } from "../common/Types";
import { type Result, ok, err } from "../common/Result";
import { type MetaCapabilities } from "../driver/Workspace";
import {
  UNTAGGED_HYGIENE_ID,
  E0403_META_CALLS_NON_CONST,
  E0405_MACRO_RECURSION_LIMIT,
  E0502_CONST_VALUE_LEAKS_CTFE_PTR,
} from "./HygieneContext";
import {
  MetaVm,
  type MetaValue,
  type AstHandleId,
  type MetaVmError,
  metaUnit,
  metaInt,
  metaBool,
  metaText,
  QUOTE_SYNTH_DEFID,
  AST_IDENT_NEW_DEFID,
  EXPR_FROM_TEXT_DEFID,
  EXPR_IS_TUPLE_DEFID,
  EXPR_UNWRAP_TUPLE_DEFID,
  EXPR_INTO_LIST_DEFID,
  AST_LIST_LEN_DEFID,
  AST_LIST_GET_DEFID,
  EXPR_FROM_USIZE_DEFID,
  EXPR_FROM_BYTE_DEFID,
  EXPR_FROM_BOOL_DEFID,
} from "./MetaVm";
import { BUILTINS_BY_NAME } from "../common/Builtins";
import {
  type FunDecl,
  type Expr,
  type Stmt,
  type Pattern,
  type BinOp as AstBinOp,
  type UnaryOp as AstUnaryOp,
  type FunBody,
  type Path,
  type MatchCase,
  type Condition,
  type ElseIf,
  type Arg,
  type FieldInit,
  type Param,
  type TypeNode,
} from "../phase3_parser/AstNodes";
import {
  QuoteExpander,
  collectQuoteUnquoteExprs,
  exprContainsUnquote,
  metaValueToExpr,
} from "./QuoteExpander";

/**
 * Whether a CTFE `MetaValue` carries a heap allocation that must not
 * cross the CTFE→runtime boundary (Spec §6.4.1 / audit §2.3).
 *
 * Flat scalars, `Text` (rodata views), and AST handles are permitted.
 * `Bytes` buffers are treated as CTFE heap allocations.
 *
 * @param value - The MetaValue to inspect.
 * @returns `true` if the value leaks CTFE heap state.
 */
function metaValueLeaksCtfeHeap(value: MetaValue): boolean {
  if (value.kind === "Bytes") {
    return true;
  }
  if (value.kind === "Array" || value.kind === "AstList") {
    return value.items.some(metaValueLeaksCtfeHeap);
  }
  return false;
}

/**
 * Map an AST `BinOp` (the symbolic form: `+`, `-`, `==`, `and`, etc.) to
 * the corresponding MIR `BinaryOp` enum variant.
 *
 * Per §17, the MIR binary operators map 1:1 onto the C code generator's
 * expression lowering. The AST uses symbolic forms; the MIR uses enum
 * strings.
 *
 * @param op - The AST binary operator.
 * @returns The MIR binary operator.
 */
function astBinOpToMir(op: AstBinOp): BinaryOp {
  switch (op) {
    case "+":
      return "Add";
    case "-":
      return "Sub";
    case "*":
      return "Mul";
    case "/":
      return "Div";
    case "%":
      return "Rem";
    case "+%":
      return "AddChecked";
    case "-%":
      return "SubChecked";
    case "*%":
      return "MulChecked";
    case "&":
      return "BitAnd";
    case "|":
      return "BitOr";
    case "^":
      return "BitXor";
    case "<<":
      return "Shl";
    case ">>":
      return "Shr";
    case "==":
      return "Eq";
    case "!=":
      return "Ne";
    case "<":
      return "Lt";
    case ">":
      return "Gt";
    case "<=":
      return "Le";
    case ">=":
      return "Ge";
    case "and":
      return "And";
    case "or":
      return "Or";
    default: {
      const _exhaustive: never = op;
      void _exhaustive;
      return "Add";
    }
  }
}

/**
 * Map an AST `UnaryOp` to the corresponding MIR `UnaryOp` enum variant.
 *
 * Only the operators that produce real UnaryOp rvalues (`-` and `!`) are
 * mapped here. The pass-through operators (`*`, `ref`, `mut`, `move`,
 * `try`, `spawn`, `await`) are handled by {@link MirBuilder.lowerUnaryOpExpr}
 * before this function is called.
 *
 * @param op - The AST unary operator.
 * @returns The MIR unary operator.
 */
function astUnaryOpToMir(op: AstUnaryOp): UnaryOp {
  switch (op) {
    case "-":
      return "Neg";
    case "!":
      return "Not";
    case "*":
    case "ref":
    case "mut":
    case "move":
    case "try":
    case "spawn":
    case "await":
      // Pass-through operators; should never reach here. Return Not as a
      // safe default (the caller has already returned the operand directly).
      return "Not";
    default: {
      const _exhaustive: never = op;
      void _exhaustive;
      return "Not";
    }
  }
}

/**
 * The signature of a callback that retrieves the AST `FunDecl` for a given
 * `DefId`. Used by the {@link CtfeInterpreter} to lower const fun bodies
 * on demand.
 */
export type FunDeclProvider = (defId: DefId) => FunDecl | null;

/**
 * The signature of a callback that classifies a function DefId as `meta`,
 * `const`, `runtime`, or `extern`. Used to enforce the meta→const call
 * discipline (§11.8).
 */
export type FunKindProvider = (defId: DefId) => "meta" | "const" | "runtime" | "extern";

/**
 * Convenience type aliases for narrowed `Expr` variants. Used by the
 * `MirBuilder`'s lower* methods to avoid structural-typing pitfalls when
 * narrowing the discriminated union.
 */
type CallExpr = Extract<Expr, { readonly kind: "Call" }>;
type MethodCallExpr = Extract<Expr, { readonly kind: "MethodCall" }>;
type FieldAccessExpr = Extract<Expr, { readonly kind: "FieldAccess" }>;
type IndexExpr = Extract<Expr, { readonly kind: "Index" }>;
type BinOpExpr = Extract<Expr, { readonly kind: "BinOp" }>;
type UnaryOpExpr = Extract<Expr, { readonly kind: "UnaryOp" }>;
type IfExpr = Extract<Expr, { readonly kind: "If" }>;
type WhileExpr = Extract<Expr, { readonly kind: "While" }>;
type BlockExpr = Extract<Expr, { readonly kind: "Block" }>;
type TupleExpr = Extract<Expr, { readonly kind: "Tuple" }>;
type ArrayExpr = Extract<Expr, { readonly kind: "Array" }>;
type StructExpr = Extract<Expr, { readonly kind: "StructExpr" }>;
type AnonStructExpr = Extract<Expr, { readonly kind: "AnonStruct" }>;
type RangeExpr = Extract<Expr, { readonly kind: "Range" }>;
type MatchExpr = Extract<Expr, { readonly kind: "Match" }>;
type PipelineExpr = Extract<Expr, { readonly kind: "Pipeline" }>;
type LoopExpr = Extract<Expr, { readonly kind: "Loop" }>;
type ForExpr = Extract<Expr, { readonly kind: "For" }>;
type WithExpr = Extract<Expr, { readonly kind: "With" }>;
type ArrayComprehensionExpr = Extract<Expr, { readonly kind: "ArrayComprehension" }>;
type AssignExpr = Extract<Expr, { readonly kind: "Assign" }>;

/**
 * The CTFE interpreter: a MIR bytecode interpreter that inherits from
 * {@link MetaVm} and adds AST→MIR lowering for const fun bodies.
 *
 * Per §12.4, the interpreter is async-yielding and step-limited. Per
 * §12.1, it is a MIR interpreter (NOT an AST interpreter).
 */
export class CtfeInterpreter extends MetaVm {
  /**
   * The cache of lowered MIR functions, keyed by DefId. Once a const fun
   * or meta fun body is lowered, the result is reused for subsequent calls.
   */
  private readonly mirCache: Map<number, MirFunction>;
  /**
   * The cache of CTFE-resolved const/static values, keyed by DefId. When
   * a const initializer is successfully evaluated via
   * {@link evalConstInitializer}, the result is stored here. Subsequent
   * const initializers that reference earlier consts (e.g.
   * `const T: Usize = S + 2` where `S` was already resolved) can look
   * up the value from this cache via {@link lowerPathExpr}.
   */
  private readonly constValueCache: Map<number, MetaValue>;
  /**
   * The callback that retrieves the AST `FunDecl` for a given DefId. Used
   * to drive the AST→MIR lowering.
   */
  private readonly funDeclProvider: FunDeclProvider;
  /**
   * The set of DefIds currently being lowered (for recursive cycle
   * detection during lowering).
   */
  private readonly loweringInProgress: Set<number>;
  /**
   * The external MIR provider, set by the query orchestrator when Phase 8
   * (BorrowChecker) is available. When set, `provideMir` delegates to this
   * provider instead of the internal `MirBuilder`, fulfilling §12.1's
   * requirement that `ctfe_eval` demand the real `mir_of(DefId)` query.
   *
   * This is `null` until `setExternalMirProvider` is called.
   */
  private externalMirProvider: ((defId: DefId) => MirFunction | null) | null = null;
  /**
   * Field-name → declaration-order index resolver for CTFE MirBuilder
   * Field projections on aggregate MetaValues.
   */
  private fieldIndexResolver: ((fieldName: string) => number | null) | null = null;
  /**
   * Enum variant discriminant resolver for CTFE `match` on enums
   * (e.g. `Alignment.Left` in `std` Formatter macros).
   */
  private enumVariantIndexResolver: ((key: string) => number | null) | null = null;

  /** Owns MIR quote templates and `QUOTE_SYNTH` AST materialization. */
  private readonly quoteExpander: QuoteExpander;

  /**
   * Construct a `CtfeInterpreter`.
   *
   * @param capabilities     - The granted meta capabilities.
   * @param funDeclProvider  - The callback that retrieves a `FunDecl` by
   *                           DefId.
   * @param funKindProvider  - The callback that classifies a function
   *                           DefId as `meta`/`const`/`runtime`/`extern`.
   * @param stepLimit        - The CTFE step limit (default 10,000,000).
   */
  public constructor(
    capabilities: MetaCapabilities,
    funDeclProvider: FunDeclProvider,
    funKindProvider: FunKindProvider,
    stepLimit: number = 10_000_000,
  ) {
    super(
      capabilities,
      (defId: DefId): MirFunction | null => this.provideMir(defId),
      funKindProvider,
      stepLimit,
    );
    this.funDeclProvider = funDeclProvider;
    this.mirCache = new Map();
    this.constValueCache = new Map();
    this.loweringInProgress = new Set();
    this.quoteExpander = new QuoteExpander(this.allocAst.bind(this), this.derefAst.bind(this));
  }

  /**
   * Set the external MIR provider (Phase 8's `mir_of`).
   *
   * When set, {@link provideMir} delegates to this provider instead of the
   * internal `MirBuilder`. This fulfills §12.1's requirement that
   * `ctfe_eval` demand the real `mir_of(DefId)` query from Phase 8 rather
   * than using a private AST→MIR lowering path.
   *
   * The provider should be the `BorrowChecker.mirOf(defId).mir` accessor,
   * which returns the Phase 8-lowered `MirFunction` (memoized internally).
   *
   * @param provider - The external MIR provider callback.
   */
  public setExternalMirProvider(provider: (defId: DefId) => MirFunction | null): void {
    this.externalMirProvider = provider;
  }

  /**
   * Install a field-name → index resolver used by the internal CTFE
   * {@link MirBuilder} when lowering `base.field` projections for meta
   * fun bodies (which do not use Phase 8 MIR).
   *
   * @param resolver - Maps a field name to its declaration-order index,
   *                   or `null` when the name is ambiguous / unknown.
   */
  public setFieldIndexResolver(resolver: ((fieldName: string) => number | null) | null): void {
    this.fieldIndexResolver = resolver;
    // Drop cached meta MIR so bodies re-lower with correct field indices.
    this.mirCache.clear();
  }

  /**
   * Install an enum-variant → discriminant index resolver for CTFE
   * `match` lowering of patterns such as `Alignment.Left`.
   *
   * @param resolver - Maps `Enum::Variant` or unique `Variant` to index.
   */
  public setEnumVariantIndexResolver(resolver: ((key: string) => number | null) | null): void {
    this.enumVariantIndexResolver = resolver;
    this.mirCache.clear();
  }

  /**
   * The MIR provider callback passed to the {@link MetaVm} superclass.
   *
   * If an external MIR provider (Phase 8's `mir_of`) is set, delegates to
   * it. Otherwise, falls back to the internal `MirBuilder` for const
   * initializer expressions and for environments where Phase 8 has not yet
   * been set up.
   *
   * Looks up the cached MIR for the given DefId; if not cached, lowers the
   * corresponding `FunDecl` to MIR and caches the result.
   *
   * @param defId - The DefId of the function to provide MIR for.
   * @returns The lowered `MirFunction`, or `null` if the DefId does not
   *          refer to a lowerable `FunDecl`.
   */
  private provideMir(defId: DefId): MirFunction | null {
    // Issue 6: For `meta fun` declarations, use the internal MirBuilder
    // (which handles Quote synthesis via QUOTE_SYNTH_DEFID) instead of
    // Phase 8's mir_of. Phase 8's CfgBuilder lowers Quote→Null (it
    // assumes Quote is expanded pre-Phase-8), so meta funs that contain
    // `quote do <Type> end` would produce Null when run through Phase 8,
    // causing type-level unquotes to defer with E0402. The internal
    // MirBuilder correctly lowers Quote to the QUOTE_SYNTH_DEFID sentinel
    // call, which handleQuoteSynthesis intercepts at execution time to
    // produce a TypeHandle.
    //
    // For `const fun` declarations, use the external Phase 8 mir_of per
    // Issue 5 (§12.1: ctfe_eval must demand the real mir_of query).
    // const funs don't contain Quote expressions (they're compile-time
    // value evaluators, not type synthesizers), so Phase 8's Quote→Null
    // lowering doesn't affect them.
    const funKind: "meta" | "const" | "runtime" | "extern" = this.funKindProvider(defId);
    if (funKind !== "meta" && this.externalMirProvider !== null) {
      const externalMir: MirFunction | null = this.externalMirProvider(defId);
      if (externalMir !== null) {
        return externalMir;
      }
    }
    const key: number = defId;
    const cached: MirFunction | undefined = this.mirCache.get(key);
    if (cached !== undefined) {
      return cached;
    }
    if (this.loweringInProgress.has(key)) {
      // Recursive lowering cycle: return null to break the cycle. The
      // MetaVm will emit E0403 when it tries to evaluate this.
      const absent: MirFunction | null = null;
      return absent;
    }
    this.loweringInProgress.add(key);
    try {
      const decl: FunDecl | null = this.funDeclProvider(defId);
      if (decl === null) {
        const absent: MirFunction | null = null;
        return absent;
      }
      const lowered: MirFunction = this.lowerFunDecl(decl, defId);
      this.mirCache.set(key, lowered);
      return lowered;
    } finally {
      this.loweringInProgress.delete(key);
    }
  }

  /**
   * Lower a `FunDecl` (a `const fun` or `meta fun` body) into a
   * `MirFunction` for execution by the MetaVm.
   *
   * The lowering handles the subset of constructs that appear in
   * compile-time contexts. Constructs outside this subset cause the
   * lowering to emit a placeholder MIR that returns `Unit` and emits an
   * E0501 diagnostic when executed.
   *
   * @param decl  - The function declaration.
   * @param defId - The DefId of the function.
   * @returns The lowered `MirFunction`.
   */
  private lowerFunDecl(decl: FunDecl, defId: DefId): MirFunction {
    const builder: MirBuilder = new MirBuilder(
      defId,
      decl,
      this.constValueCache,
      (body: readonly Stmt[]): number => this.registerQuoteBody(body),
      this.fieldIndexResolver,
      this.enumVariantIndexResolver,
    );
    return builder.build();
  }

  /**
   * Evaluate a `const` declaration's initializer to a `MetaValue`.
   *
   * This is the entry point used by the Phase 6 query engine to resolve
   * `const NAME: T = expr` declarations. If the initializer is a literal
   * or a `const fun` call, this returns the resolved value.
   *
   * @param defId     - The DefId of the const declaration.
   * @param initExpr  - The initializer expression.
   * @returns `ok(MetaValue)` on success; `err(MetaVmError[])` on failure.
   */
  public async evalConstInitializer(
    defId: DefId,
    initExpr: Expr,
  ): Promise<Result<MetaValue, readonly MetaVmError[]>> {
    // The const initializer may be a literal expression (no function body
    // to lower) or a call to a const fun. We lower the expression directly
    // into a synthetic MirFunction with a single block that assigns the
    // expression's rvalue to the return slot and returns.
    const builder: MirBuilder = new MirBuilder(
      defId,
      null,
      this.constValueCache,
      (body: readonly Stmt[]): number => this.registerQuoteBody(body),
      this.fieldIndexResolver,
      this.enumVariantIndexResolver,
    );
    const lowered: MirFunction = builder.buildExpr(initExpr);
    // Cache the lowered MIR for the const's DefId so subsequent queries
    // reuse it.
    this.mirCache.set(defId, lowered);
    // Evaluate the lowered MIR directly. We do NOT call `evalCall` here
    // because `defId` refers to the const declaration, not a function —
    // the fun-kind check would incorrectly reject it as a runtime value.
    // The const's MIR body is a single-block expression evaluator that
    // returns the initializer's value.
    if (lowered.body === null) {
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Const initializer for DefId ${defId} has no lowered MIR body`,
        defId,
      );
      return err(this.errorsRef.slice());
    }
    // Push a fresh hygiene frame for the evaluation.
    this.hygiene.pushFrame();
    if (this.hygiene.isDepthExceeded()) {
      this.emitError(
        E0405_MACRO_RECURSION_LIMIT,
        `Infinite recursion in macro AST synthesis (depth > 100)`,
        defId,
      );
      this.hygiene.popFrame();
      return err(this.errorsRef.slice());
    }
    try {
      const result: MetaValue = await this.execBody(lowered.body, [], defId);
      // If the interpreter emitted errors during execution (step limit,
      // purity violation, etc.), surface them as a failed Result rather
      // than silently returning a Unit placeholder (audit §2.5).
      if (this.errorsRef.length > 0) {
        return err(this.errorsRef.slice());
      }
      // Spec §6.4.1 / audit §2.3: reject heap-owning MetaValues that
      // would leak CTFE allocations into the runtime binary.
      if (metaValueLeaksCtfeHeap(result)) {
        this.emitError(
          E0502_CONST_VALUE_LEAKS_CTFE_PTR,
          "const value cannot contain runtime pointer to CTFE allocation",
          defId,
        );
        return err(this.errorsRef.slice());
      }
      // Cache the resolved const value so that subsequent const
      // initializers that reference this const (e.g. `const T = S + 2`)
      // can look it up via {@link lowerPathExpr} instead of getting a
      // Null placeholder.
      this.constValueCache.set(defId, result);
      return ok(result);
    } catch (e: unknown) {
      const msg: string = e instanceof Error ? e.message : String(e);
      this.emitError(E0403_META_CALLS_NON_CONST, `CTFE evaluation threw: ${msg}`, defId);
      return err(this.errorsRef.slice());
    } finally {
      this.hygiene.popFrame();
    }
  }

  /**
   * Register a `quote do ... end` body for runtime synthesis (§11.1 / §12.3).
   *
   * Called by the {@link MirBuilder} when it lowers a `Quote` expression. The
   * body is stored in a side-table and an integer index is returned; the
   * MirBuilder emits a `Call` to {@link QUOTE_SYNTH_DEFID} carrying that index
   * as an `Int` argument. When the MetaVm executes the call,
   * {@link handleQuoteSynthesis} reads the index back and synthesizes the
   * body's AST into the arena.
   *
   * @param body - The quote block's statement list.
   * @returns The side-table index used as the runtime argument.
   */
  public registerQuoteBody(body: readonly Stmt[]): number {
    return this.quoteExpander.registerQuoteBody(body);
  }

  /**
   * Quote-synthesis override (§11.1 / §12.3).
   *
   * `args[0]` is the quote-body index. Trailing args are pre-evaluated
   * unquote MetaValues in DFS order matching {@link collectQuoteUnquoteExprs}.
   * Nested `#{...}` nodes inside the template are spliced before the Decl /
   * TypeNode is allocated into the arena — without this, core.ops.impls
   * generators would emit conformances still containing Unquote type nodes.
   *
   * @param args        - Quote index plus splice values.
   * @param callerDefId - Calling meta function DefId.
   * @returns The synthesized `MetaValue` handle.
   */
  protected override handleQuoteSynthesis(
    args: readonly MetaValue[],
    callerDefId: DefId,
  ): MetaValue {
    void callerDefId;
    const tags = this.currentExpansionTags();
    if (tags !== null) {
      this.quoteExpander.setExpansionTags(tags.hygieneId, tags.originModuleId);
    }
    try {
      return this.quoteExpander.synthesize(args);
    } finally {
      this.quoteExpander.clearExpansionTags();
    }
  }

  /**
   * Evaluate a type-level unquote expression and dereference the result to a
   * `TypeNode` (§11.1).
   *
   * This is the entry point used by the Phase 5 `SignatureChecker` to resolve
   * type-position `#{...}` unquotes: it lowers the unquote's inner expression
   * to MIR, executes it via the MetaVm, and — if the result is a `TypeHandle`
   * — dereferences the arena entry to recover the synthesized `TypeNode`.
   *
   * On success the caller recursively resolves the `TypeNode` to a canonical
   * `TypeRepr`. On failure (non-TypeHandle result, MetaVm error, or lowering
   * failure) the caller falls back to the `E0402` deferral warning so that
   * compilation proceeds without spurious hard errors.
   *
   * @param expr          - The unquote's inner expression (e.g.
   *                        `SelectFloat(P)` or `select_type_by_size(T)`).
   * @param contextDefId  - The DefId of the enclosing declaration (used for
   *                        MIR cache keying and error attribution).
   * @returns `ok(TypeNode)` when the meta fun returns a `TypeHandle`;
   *          `err(MetaVmError[])` otherwise.
   */
  public evalMetaExprForType(
    expr: Expr,
    contextDefId: DefId,
  ): Result<TypeNode, readonly MetaVmError[]> {
    // Lower the expression to a synthetic single-block MirFunction, mirroring
    // `evalConstInitializer` but for an arbitrary (non-const-decl) expression.
    const builder: MirBuilder = new MirBuilder(
      contextDefId,
      null,
      this.constValueCache,
      (body: readonly Stmt[]): number => this.registerQuoteBody(body),
      this.fieldIndexResolver,
      this.enumVariantIndexResolver,
    );
    const lowered: MirFunction = builder.buildExpr(expr);
    if (lowered.body === null) {
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Type-level unquote expression has no lowered MIR body`,
        contextDefId,
      );
      return err(this.errorsRef.slice());
    }
    this.hygiene.pushFrame();
    if (this.hygiene.isDepthExceeded()) {
      this.emitError(
        E0405_MACRO_RECURSION_LIMIT,
        `Infinite recursion in macro AST synthesis (depth > 100)`,
        contextDefId,
      );
      this.hygiene.popFrame();
      return err(this.errorsRef.slice());
    }
    let result: MetaValue;
    try {
      result = this.execBodyBlocking(lowered.body, [], contextDefId);
    } catch (e: unknown) {
      const msg: string = e instanceof Error ? e.message : String(e);
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Type-level unquote evaluation threw: ${msg}`,
        contextDefId,
      );
      this.hygiene.popFrame();
      return err(this.errorsRef.slice());
    } finally {
      this.hygiene.popFrame();
    }
    if (result.kind !== "TypeHandle") {
      // The meta fun did not return a type-level quote (e.g. it returned a
      // scalar, Unit, or an ExprHandle). This is a deferral, not a hard
      // error — the SignatureChecker emits an E0402 warning.
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Type-level unquote did not yield a TypeNode (got ${result.kind})`,
        contextDefId,
      );
      return err(this.errorsRef.slice());
    }
    const entry = this.derefAst(result.id);
    if (entry === null) {
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Type-level unquote TypeHandle is not in the arena`,
        contextDefId,
      );
      return err(this.errorsRef.slice());
    }
    const typeNode: TypeNode = entry.payload as TypeNode;
    return ok(typeNode);
  }

  /**
   * Evaluate a meta expression and return the resulting MetaValue (§11.1).
   *
   * This is used by the QueryOrchestrator during top-level macro expansion
   * to evaluate the inner expression of top-level unquote declarations (`UnquoteDecl`).
   *
   * @param expr          - The unquote's inner expression.
   * @param contextDefId  - The DefId of the enclosing context.
   * @returns `ok(MetaValue)` on success; `err(MetaVmError[])` on failure.
   */
  public async evalMetaExprForDecls(
    expr: Expr,
    contextDefId: DefId,
  ): Promise<Result<MetaValue, readonly MetaVmError[]>> {
    const builder: MirBuilder = new MirBuilder(
      contextDefId,
      null,
      this.constValueCache,
      (body: readonly Stmt[]): number => this.registerQuoteBody(body),
      this.fieldIndexResolver,
      this.enumVariantIndexResolver,
    );
    const lowered: MirFunction = builder.buildExpr(expr);
    if (lowered.body === null) {
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Macro/unquote expression has no lowered MIR body`,
        contextDefId,
      );
      return err(this.errorsRef.slice());
    }
    this.hygiene.pushFrame();
    if (this.hygiene.isDepthExceeded()) {
      this.emitError(
        E0405_MACRO_RECURSION_LIMIT,
        `Infinite recursion in macro AST synthesis (depth > 100)`,
        contextDefId,
      );
      this.hygiene.popFrame();
      return err(this.errorsRef.slice());
    }
    let result: MetaValue;
    try {
      result = await this.execBody(lowered.body, [], contextDefId);
    } catch (e: unknown) {
      const msg: string = e instanceof Error ? e.message : String(e);
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Macro/unquote evaluation threw: ${msg}`,
        contextDefId,
      );
      this.hygiene.popFrame();
      return err(this.errorsRef.slice());
    } finally {
      this.hygiene.popFrame();
    }
    return ok(result);
  }

  /**
   * Expand a runtime call targeting an `@implicit_unquote` meta fun
   * (Spec §14.3 / Master Plan §10.2).
   *
   * The call is evaluated as a meta invocation: ordinary formals receive
   * compile-time values, while formals typed as the AST opaque `Expr`
   * receive quoted {@link ExprHandle}s of the corresponding argument
   * AST (trailing value args pack into one `Expr` formal as a tuple).
   * The meta fun's returned `ExprHandle` is dereferenced into a runtime
   * {@link Expr} that the caller splices in place of the original call.
   *
   * This path is fully generic — it never keys off individual library
   * macro names.
   *
   * @param call            - The runtime call expression.
   * @param calleeDefId     - DefId of the `@implicit_unquote` meta fun.
   * @param contextDefId    - Enclosing function DefId (error attribution).
   * @param paramTypes      - Callee parameter `TypeRepr`s in order.
   * @param isAstExprFormal - Predicate true for the AST opaque `Expr` type.
   * @returns `ok(Expr)` on successful expansion; `err` on CTFE failure.
   */
  public expandImplicitUnquoteCall(
    call: Extract<Expr, { kind: "Call" }>,
    calleeDefId: DefId,
    contextDefId: DefId,
    paramTypes: readonly TypeRepr[],
    isAstExprFormal: (ty: TypeRepr) => boolean,
  ): Result<Expr, readonly MetaVmError[]> {
    void contextDefId;
    // Re-lower meta-fun MIR with current MirBuilder rules (Path method
    // sentinels, field indices, enum match discriminants). Nested helpers
    // such as `print` called from `println` must not reuse stale MIR.
    this.mirCache.clear();
    const metaArgs: MetaValue[] = [];
    let callArgIdx: number = 0;
    for (let i: number = 0; i < paramTypes.length; i++) {
      const paramTy: TypeRepr = paramTypes[i]!;
      if (isAstExprFormal(paramTy)) {
        const remaining: readonly Arg[] = call.args.slice(callArgIdx);
        let quoted: Expr;
        if (remaining.length === 0) {
          quoted = { kind: "Tuple", elems: [], span: call.span };
        } else if (remaining.length === 1) {
          quoted = remaining[0]!.expr;
        } else {
          quoted = {
            kind: "Tuple",
            elems: remaining.map((a: Arg): Expr => a.expr),
            span: call.span,
          };
        }
        const handle: AstHandleId = this.allocAst(quoted, UNTAGGED_HYGIENE_ID, null);
        metaArgs.push({ kind: "ExprHandle", id: handle });
        break;
      }
      if (callArgIdx >= call.args.length) {
        metaArgs.push(metaUnit());
        continue;
      }
      const argExpr: Expr = call.args[callArgIdx]!.expr;
      callArgIdx += 1;
      metaArgs.push(this.literalOrEvalToMetaValue(argExpr, calleeDefId));
    }
    const evaluated: Result<MetaValue, readonly MetaVmError[]> = this.evalCallBlocking(
      calleeDefId,
      metaArgs,
    );
    if (!evaluated.ok) {
      return err(evaluated.error);
    }
    const converted: Expr | null = metaValueToExpr(evaluated.value, call.span, (id) =>
      this.derefAst(id),
    );
    if (converted === null) {
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `@implicit_unquote expansion did not produce an Expr AST handle`,
        calleeDefId,
      );
      return err(this.errorsRef.slice());
    }
    if (exprContainsUnquote(converted)) {
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `@implicit_unquote expansion left residual Unquote nodes (quote splice incomplete)`,
        calleeDefId,
      );
      return err(this.errorsRef.slice());
    }
    return ok(converted);
  }

  /**
   * Convert a call-site argument expression into a {@link MetaValue} for
   * `@implicit_unquote` expansion. Prefer direct literal mapping; otherwise
   * demand a nested CTFE evaluation of the expression.
   *
   * @param expr         - The argument expression.
   * @param contextDefId - Attribution DefId for nested evaluation errors.
   * @returns The MetaValue to pass to the meta fun.
   */
  private literalOrEvalToMetaValue(expr: Expr, contextDefId: DefId): MetaValue {
    if (expr.kind === "StringLit") {
      return metaText(expr.value);
    }
    if (expr.kind === "IntLit") {
      return metaInt(expr.value);
    }
    if (expr.kind === "BoolLit") {
      return metaBool(expr.value);
    }
    if (expr.kind === "ByteLit") {
      return { kind: "Bytes", data: expr.value };
    }
    // Nested argument evaluation uses the blocking CTFE path so
    // `@implicit_unquote` expansion remains usable from sync Phase-8
    // CFG construction.
    const nested: Result<MetaValue, readonly MetaVmError[]> = this.evalMetaExprForDeclsBlocking(
      expr,
      contextDefId,
    );
    if (nested.ok) {
      return nested.value;
    }
    return metaUnit();
  }

  /**
   * Blocking variant of {@link evalMetaExprForDecls} for sync callers.
   *
   * @param expr - Expression to evaluate.
   * @param contextDefId - Attribution DefId.
   * @returns Evaluation result.
   */
  private evalMetaExprForDeclsBlocking(
    expr: Expr,
    contextDefId: DefId,
  ): Result<MetaValue, readonly MetaVmError[]> {
    const builder: MirBuilder = new MirBuilder(
      contextDefId,
      null,
      this.constValueCache,
      (body: readonly Stmt[]): number => this.registerQuoteBody(body),
      this.fieldIndexResolver,
      this.enumVariantIndexResolver,
    );
    const lowered: MirFunction = builder.buildExpr(expr);
    if (lowered.body === null) {
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Macro/unquote expression has no lowered MIR body`,
        contextDefId,
      );
      return err(this.errorsRef.slice());
    }
    this.hygiene.pushFrame();
    if (this.hygiene.isDepthExceeded()) {
      this.emitError(
        E0405_MACRO_RECURSION_LIMIT,
        `Infinite recursion in macro AST synthesis (depth > 100)`,
        contextDefId,
      );
      this.hygiene.popFrame();
      return err(this.errorsRef.slice());
    }
    try {
      const result: MetaValue = this.execBodyBlocking(lowered.body, [], contextDefId);
      return ok(result);
    } catch (e: unknown) {
      const msg: string = e instanceof Error ? e.message : String(e);
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `Macro/unquote evaluation threw: ${msg}`,
        contextDefId,
      );
      return err(this.errorsRef.slice());
    } finally {
      this.hygiene.popFrame();
    }
  }
}

/**
 * The process-global name→DefId resolver. Set by the compiler driver
 * before CTFE evaluation begins via {@link CtfeInterpreter.setDefIdResolver}.
 *
 * Default returns `null` (no resolver wired); the MirBuilder treats this as
 * "name not found" and falls back to the Const operand path.
 */
let globalDefIdResolver: (name: string) => DefId | null = (): DefId | null => {
  const absent: DefId | null = null;
  return absent;
};

/**
 * A helper builder that lowers an AST `FunDecl` or expression into a
 * `MirFunction`. Internal to {@link CtfeInterpreter}.
 *
 * The builder maintains:
 *   - A list of `LocalDecl`s (locals 0 = return slot, 1..argCount = params,
 *     remaining = temporaries).
 *   - A list of `BasicBlock`s (control-flow blocks).
 *   - A symbol table mapping source-level names to `LocalId`s for the
 *     current scope.
 *
 * The lowering walks the AST in source order, emitting MIR instructions
 * into the current block. Control-flow constructs (`if`, `while`, `for`,
 * `match`) allocate new control-flow blocks and link them with `Branch`/`Goto`
 * terminators.
 */
class MirBuilder {
  /** The DefId of the function being lowered. */
  private readonly defId: DefId;
  /** The function declaration (or `null` if building an expression). */
  private readonly decl: FunDecl | null;
  /** The local declarations. */
  private readonly locals: LocalDecl[];
  /** The control-flow blocks. */
  private readonly blocks: BasicBlock[];
  /** The current block's id. */
  private currentBlockId: number;
  /** The instructions accumulated in the current block. */
  private currentInstrs: MirInstr[];
  /** The symbol table: name -> LocalId. */
  private readonly symbols: Map<string, LocalId>;
  /** The next local id to allocate. */
  private nextLocalId: number;
  /** The next block id to allocate. */
  private nextBlockId: number;
  /** The parameter count (excludes the return slot). */
  private readonly argCount: number;
  /**
   * The cache of already-resolved const/static values, shared with the
   * enclosing {@link CtfeInterpreter}. Used by {@link lowerPathExpr} to
   * inline const references (e.g. `S` in `const T = S + 2`) as Const
   * operands instead of Null placeholders.
   */
  private readonly constValueCache: Map<number, MetaValue>;
  /**
   * The quote-body registrar callback, shared with the enclosing
   * {@link CtfeInterpreter}. When the MirBuilder lowers a `Quote`
   * expression, it calls this callback to store the body `Stmt[]` in the
   * CtfeInterpreter's side-table and obtain an integer index, which is then
   * emitted as the sole `Int` argument to a `Call` targeting
   * {@link QUOTE_SYNTH_DEFID}. At execution time the MetaVm intercepts that
   * sentinel and synthesizes the body's AST into the arena (§11.1 / §12.3).
   */
  private readonly quoteRegistrar: (body: readonly Stmt[]) => number;
  /**
   * Resolves a struct/enum field name to its declaration-order index for
   * CTFE Field projections. Wired from {@link CtfeInterpreter} after
   * Phase 5 signatures are available. Without this, every field access
   * would incorrectly use index 0 (breaking `spec.opts`, etc.).
   */
  private readonly fieldIndexResolver: ((fieldName: string) => number | null) | null;
  /**
   * Maps `EnumName::VariantName` (or bare `VariantName` when unique) to
   * the variant's declaration-order discriminant for CTFE `match`.
   */
  private readonly enumVariantIndexResolver: ((key: string) => number | null) | null;

  /**
   * Construct a `MirBuilder`.
   *
   * @param defId                   - The DefId of the function being lowered.
   * @param decl                    - The function declaration (or `null` for an expression).
   * @param constValueCache         - The shared const-value cache (for inlining
   *                                  const references during lowering).
   * @param quoteRegistrar          - The callback that registers a `quote do ... end`
   *                                  body and returns its side-table index.
   * @param fieldIndexResolver      - Optional field-name → index resolver.
   * @param enumVariantIndexResolver - Optional enum variant → discriminant resolver.
   */
  public constructor(
    defId: DefId,
    decl: FunDecl | null,
    constValueCache: Map<number, MetaValue>,
    quoteRegistrar: (body: readonly Stmt[]) => number,
    fieldIndexResolver: ((fieldName: string) => number | null) | null = null,
    enumVariantIndexResolver: ((key: string) => number | null) | null = null,
  ) {
    this.defId = defId;
    this.constValueCache = constValueCache;
    this.quoteRegistrar = quoteRegistrar;
    this.fieldIndexResolver = fieldIndexResolver;
    this.enumVariantIndexResolver = enumVariantIndexResolver;
    this.decl = decl;
    this.locals = [];
    this.blocks = [];
    this.currentBlockId = 0;
    this.currentInstrs = [];
    this.symbols = new Map();
    this.nextLocalId = 0;
    this.nextBlockId = 0;
    // Local 0 is the return slot.
    const returnLocal: LocalDecl = {
      id: makeLocalId(0),
      type: 0 as TypeId,
      mutable: false,
    };
    this.locals.push(returnLocal);
    this.nextLocalId = 1;
    // Allocate locals for the parameters (if any).
    if (decl !== null) {
      this.argCount = decl.params.params.length;
      for (let i: number = 0; i < this.argCount; i++) {
        const param: Param = decl.params.params[i]!;
        const localId: LocalId = makeLocalId(this.nextLocalId);
        this.nextLocalId += 1;
        this.locals.push({
          id: localId,
          type: 0 as TypeId,
          mutable: param.kind === "Regular" ? !param.const : false,
        });
        // Bind the parameter's name to its local id.
        if (param.kind === "Regular" && param.name.kind === "Name") {
          this.symbols.set(param.name.name, localId);
        } else if (param.kind === "TypeParam" && param.name.kind === "Name") {
          this.symbols.set(param.name.name, localId);
        }
      }
    } else {
      this.argCount = 0;
    }
    // Allocate the entry block.
    this.currentBlockId = this.allocBlockId();
  }

  /**
   * Allocate a fresh block id.
   *
   * @returns The new `BlockId`.
   */
  private allocBlockId(): number {
    const id: number = this.nextBlockId;
    this.nextBlockId += 1;
    // Push a placeholder block; will be filled in `finishBlock`.
    this.blocks.push({
      id: makeBlockId(id),
      instructions: [],
    });
    return id;
  }

  /**
   * Allocate a fresh local id.
   *
   * @returns The new `LocalId`.
   */
  private allocLocal(): LocalId {
    const id: LocalId = makeLocalId(this.nextLocalId);
    this.nextLocalId += 1;
    this.locals.push({
      id,
      type: 0 as TypeId,
      mutable: true,
    });
    return id;
  }

  /**
   * Build the `MirFunction` from the `FunDecl`.
   *
   * @returns The lowered `MirFunction`.
   */
  public build(): MirFunction {
    if (this.decl === null) {
      // No decl: build an empty function that returns Unit.
      this.emitReturn(this.makeConstOperand({ kind: "Null", type: 0 as TypeId }));
      this.finishBlock();
      return this.finalize();
    }
    const body: FunBody | null = this.decl.body;
    if (body === null) {
      this.emitReturn(this.makeConstOperand({ kind: "Null", type: 0 as TypeId }));
      this.finishBlock();
      return this.finalize();
    }
    if (body.kind === "Expr") {
      // `= expr` form: lower the expression and return it.
      const operand: Operand = this.lowerExpr(body.expr);
      this.emitReturn(operand);
      this.finishBlock();
      return this.finalize();
    }
    // Block form. The trailing statement, when it is a bare
    // expression (Stmt.kind === "Expr") that is NOT a control-flow
    // keyword expression (return / break / continue / raise / panic),
    // is the function's implicit return value. We lower all preceding
    // statements in source order, then lower the trailing expression
    // and emit an explicit `Return` of its operand. This preserves
    // the Aster trailing-expression-as-return-value semantics.
    const stmts: readonly Stmt[] = body.stmts;
    const lastIdx: number = stmts.length - 1;
    if (lastIdx >= 0) {
      const lastStmt: Stmt = stmts[lastIdx]!;
      if (lastStmt.kind === "Expr") {
        const lastExpr: Expr = lastStmt.expr;
        const isControlFlow: boolean =
          lastExpr.kind === "Return" ||
          lastExpr.kind === "Break" ||
          lastExpr.kind === "Continue" ||
          lastExpr.kind === "Raise" ||
          lastExpr.kind === "Panic";
        if (!isControlFlow) {
          // Lower all preceding statements.
          for (let i: number = 0; i < lastIdx; i += 1) {
            this.lowerStmt(stmts[i]!);
            if (this.isTerminated(this.currentInstrs)) {
              // If a preceding statement already terminated the block,
              // the trailing expression is unreachable.
              return this.finalize();
            }
          }
          // Lower the trailing expression and emit the implicit return.
          const operand: Operand = this.lowerExpr(lastExpr);
          if (!this.isTerminated(this.currentInstrs)) {
            this.emitReturn(operand);
            this.finishBlock();
          }
          return this.finalize();
        }
      }
    }
    // No trailing expression (or trailing statement is control-flow).
    // Lower all statements in sequence.
    this.lowerStmts(stmts);
    // After lowerStmts, there are two possibilities:
    //  1. The last statement was a terminator (e.g. `return ...`) which
    //     called finishBlock() internally. In this case, currentInstrs
    //     is empty AND the current block already has its instructions
    //     written. We must NOT emit an implicit return or call
    //     finishBlock again — doing so would overwrite the block with
    //     a single Return instruction, silently dropping all preceding
    //     Assign instructions.
    //  2. The last statement was non-terminating (or there were no
    //     statements). In this case, currentInstrs may be non-empty
    //     (pending instructions) or empty (no statements). We emit an
    //     implicit return of Unit and finish the block.
    const currentBlock: BasicBlock | undefined = this.blocks[this.currentBlockId];
    const blockAlreadyWritten: boolean =
      currentBlock !== undefined &&
      currentBlock.instructions.length > 0 &&
      this.currentInstrs.length === 0;
    if (!blockAlreadyWritten) {
      if (this.currentInstrs.length === 0 || !this.isTerminated(this.currentInstrs)) {
        this.emitReturn(this.makeConstOperand({ kind: "Null", type: 0 as TypeId }));
      }
      this.finishBlock();
    }
    return this.finalize();
  }

  /**
   * Build a `MirFunction` from a single expression (used for const
   * initializers).
   *
   * @param expr - The initializer expression.
   * @returns The lowered `MirFunction`.
   */
  public buildExpr(expr: Expr): MirFunction {
    const operand: Operand = this.lowerExpr(expr);
    this.emitReturn(operand);
    this.finishBlock();
    return this.finalize();
  }

  /**
   * Lower a sequence of statements into the current block.
   *
   * @param stmts - The statements.
   */
  private lowerStmts(stmts: readonly Stmt[]): void {
    for (const stmt of stmts) {
      this.lowerStmt(stmt);
      // If the current block is terminated, stop lowering further stmts.
      if (this.isTerminated(this.currentInstrs)) {
        break;
      }
    }
  }

  /**
   * Lower a single statement.
   *
   * @param stmt - The statement.
   */
  private lowerStmt(stmt: Stmt): void {
    switch (stmt.kind) {
      case "Let":
        this.lowerLetStmt(stmt);
        break;
      case "Var":
        this.lowerVarStmt(stmt);
        break;
      case "Expr": {
        // An expression statement. If the expression is a control-flow
        // expression (Return, Break, Continue, Raise, Panic), it acts as
        // a terminator for the current block.
        const e: Expr = stmt.expr;
        if (
          e.kind === "Return" ||
          e.kind === "Break" ||
          e.kind === "Continue" ||
          e.kind === "Raise" ||
          e.kind === "Panic"
        ) {
          this.lowerExpr(e);
        } else if (e.kind === "Assign") {
          this.lowerAssignStmt(e);
        } else {
          this.lowerExpr(e);
        }
        break;
      }
      case "Defer":
        // Defer is a runtime concept; in CTFE, we treat it as a no-op.
        // The actual cleanup logic is irrelevant for compile-time evaluation.
        break;
      case "Decl":
        // Nested declarations inside a function body. For CTFE, these do
        // not contribute to the function's return value and are skipped.
        break;
      case "ErrorStmt":
        // Emit a return of Unit; the error has already been reported by
        // the parser.
        this.emitReturn(this.makeConstOperand({ kind: "Null", type: 0 as TypeId }));
        this.finishBlock();
        break;
      default: {
        const _exhaustive: never = stmt;
        void _exhaustive;
        break;
      }
    }
  }

  /**
   * Lower a `let` statement.
   *
   * @param stmt - The `let` statement.
   */
  private lowerLetStmt(stmt: { readonly pattern: Pattern; readonly init: Expr }): void {
    const initOperand: Operand = this.lowerExpr(stmt.init);
    // Allocate a local for the binding.
    const localId: LocalId = this.allocLocal();
    // Bind the name (if the pattern is an Ident).
    if (stmt.pattern.kind === "Ident") {
      this.symbols.set(stmt.pattern.name, localId);
    }
    // Emit Assign: place = init.
    this.emitAssign({ local: localId, projections: [] }, { kind: "Use", operand: initOperand });
  }

  /**
   * Lower a `var` statement (mutable binding).
   *
   * @param stmt - The `var` statement.
   */
  private lowerVarStmt(stmt: { readonly pattern: Pattern; readonly init: Expr }): void {
    // Same as `let` but the local is mutable. The LocalDecl is created
    // with mutable=true by allocLocal by default; we'd want to mark it
    // immutable for `let` if we tracked that distinction. For CTFE, both
    // are treated the same.
    this.lowerLetStmt(stmt);
  }

  /**
   * Lower an `assign` statement (`x = expr`, `x += expr`, etc.).
   *
   * @param stmt - The `assign` statement.
   */
  private lowerAssignStmt(expr: AssignExpr): void {
    const targetLocal: LocalId | null = this.lookupTarget(expr.target);
    if (targetLocal === null) {
      // Cannot assign to a non-place; emit nothing.
      return;
    }
    const valueOperand: Operand = this.lowerExpr(expr.value);
    if (expr.op === "=") {
      this.emitAssign(
        { local: targetLocal, projections: [] },
        { kind: "Use", operand: valueOperand },
      );
      return;
    }
    // Compound assignment: desugar to `target = target OP value`.
    const op: AstBinOp | null = this.compoundAssignOp(expr.op);
    if (op === null) {
      return;
    }
    const targetOperand: Operand = { kind: "Use", place: { local: targetLocal, projections: [] } };
    const mirOp: BinaryOp = astBinOpToMir(op);
    const binRvalue: Rvalue = {
      kind: "BinOp",
      op: mirOp,
      lhs: targetOperand,
      rhs: valueOperand,
      type: 0 as TypeId,
    };
    this.emitAssign({ local: targetLocal, projections: [] }, binRvalue);
  }

  /**
   * Look up the `LocalId` for an assignment target expression.
   *
   * @param target - The target expression (must be a Path or FieldAccess).
   * @returns The `LocalId`, or `null` if the target is not a direct place.
   */
  private lookupTarget(target: Expr): LocalId | null {
    if (target.kind === "Path" && target.path.segments.length === 1) {
      const name: string = target.path.segments[0]!.name;
      const local: LocalId | undefined = this.symbols.get(name);
      if (local !== undefined) {
        return local;
      }
    }
    const absent: LocalId | null = null;
    return absent;
  }

  /**
   * Map a compound-assign operator string to its corresponding `BinOp`.
   *
   * @param op - The operator string (e.g. `"+="`).
   * @returns The `BinOp`, or `null` if not a compound-assign.
   */
  private compoundAssignOp(op: string): AstBinOp | null {
    switch (op) {
      case "+=":
        return "+";
      case "-=":
        return "-";
      case "*=":
        return "*";
      case "/=":
        return "/";
      case "%=":
        return "%";
      case "&=":
        return "&";
      case "|=":
        return "|";
      case "^=":
        return "^";
      case "<<=":
        return "<<";
      case ">>=":
        return ">>";
      case "+%=":
        return "+%";
      case "-%=":
        return "-%";
      case "*%=":
        return "*%";
      default: {
        const absent: AstBinOp | null = null;
        return absent;
      }
    }
  }

  /**
   * Lower an expression to an `Operand`.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerExpr(expr: Expr): Operand {
    switch (expr.kind) {
      case "IntLit":
        return this.makeConstOperand({ kind: "Int", value: expr.value, type: 0 as TypeId });
      case "FloatLit": {
        const n: number = Number.parseFloat(expr.value);
        return this.makeConstOperand({ kind: "Float", value: n, type: 0 as TypeId });
      }
      case "StringLit":
        return this.makeConstOperand({ kind: "Str", value: expr.value });
      case "ByteLit":
        return this.makeConstOperand({ kind: "Bytes", value: expr.value });
      case "CharLit":
        return this.makeConstOperand({ kind: "Char", value: expr.codePoint });
      case "BoolLit":
        return this.makeConstOperand({ kind: "Bool", value: expr.value });
      case "Path":
        return this.lowerPathExpr(expr.path);
      case "BinOp":
        return this.lowerBinOpExpr(expr);
      case "UnaryOp":
        return this.lowerUnaryOpExpr(expr);
      case "Call":
        return this.lowerCallExpr(expr);
      case "MethodCall":
        return this.lowerMethodCallExpr(expr);
      case "FieldAccess":
        return this.lowerFieldAccessExpr(expr);
      case "Index":
        return this.lowerIndexExpr(expr);
      case "If":
        return this.lowerIfExpr(expr);
      case "While":
        return this.lowerWhileExpr(expr);
      case "Block":
        return this.lowerBlockExpr(expr);
      case "Tuple":
        return this.lowerTupleExpr(expr);
      case "Array":
        return this.lowerArrayExpr(expr);
      case "StructExpr":
        return this.lowerStructExpr(expr);
      case "Range":
        return this.lowerRangeExpr(expr);
      case "Match":
        return this.lowerMatchExpr(expr);
      case "Cast":
        // Casts are no-ops at the MIR level for CTFE (the value's runtime
        // type is determined by the MetaValue variant).
        return this.lowerExpr(expr.expr);
      case "Pipeline":
        // `lhs |> rhs` desugars to `rhs(lhs)`.
        return this.lowerPipelineExpr(expr);
      case "Assign":
        // An Assign expression statement: lower it as a statement-style
        // assignment (mutates the target local in place).
        this.lowerAssignStmt(expr);
        return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
      case "Unsafe":
        // Unsafe blocks: lower the body but emit a marker. The CTFE
        // interpreter will emit E0501 if the body contains an unverifiable
        // operation.
        return this.lowerBlockStmts(expr.body);
      case "Ref":
      case "Deref":
      case "Move":
        // References / derefs are pass-throughs in CTFE.
        return this.lowerExpr(expr.expr);
      case "Return":
        if (expr.value !== null) {
          this.emitReturn(this.lowerExpr(expr.value));
        } else {
          this.emitReturn(this.makeConstOperand({ kind: "Null", type: 0 as TypeId }));
        }
        this.finishBlock();
        return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
      case "Break":
      case "Continue":
        // Outside a loop context: emit a return of Unit.
        this.emitReturn(this.makeConstOperand({ kind: "Null", type: 0 as TypeId }));
        this.finishBlock();
        return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
      case "Panic":
        // Panic at compile time: emit a return of Unit and let the
        // MetaVm emit the error when it intercepts the panic call.
        this.emitReturn(this.makeConstOperand({ kind: "Null", type: 0 as TypeId }));
        this.finishBlock();
        return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
      case "Quote": {
        // Quote blocks produce an AST handle. Register the body, evaluate
        // every nested unquote expression in the parent frame (so type
        // params like `Target` resolve), and pass those MetaValues as
        // trailing args to QUOTE_SYNTH for splicing (§12.3).
        const quoteIndex: number = this.quoteRegistrar(expr.body);
        const unquoteExprs: Expr[] = collectQuoteUnquoteExprs(expr.body);
        const unquoteOperands: Operand[] = unquoteExprs.map((uq: Expr): Operand =>
          this.lowerExpr(uq),
        );
        const dest: LocalId = this.allocLocal();
        const nextBlock: number = this.allocBlockId();
        this.currentInstrs.push({
          kind: "Call",
          dest: { local: dest, projections: [] },
          func: {
            kind: "Const",
            value: {
              kind: "Int",
              value: QUOTE_SYNTH_DEFID as unknown as bigint,
              type: 0 as TypeId,
            },
          },
          args: [
            {
              kind: "Const",
              value: {
                kind: "Int",
                value: BigInt(quoteIndex),
                type: 0 as TypeId,
              },
            },
            ...unquoteOperands,
          ],
          next: makeBlockId(nextBlock),
          unwind: null,
        });
        this.finishBlock();
        this.currentBlockId = nextBlock;
        return { kind: "Use", place: { local: dest, projections: [] } };
      }
      case "Unquote":
        // Unquote evaluates the inner expression to a MetaValue and
        // splices the result into the surrounding quote template.
        return this.lowerExpr(expr.expr);
      case "AnonStruct":
        return this.lowerAnonStructExpr(expr);
      case "Closure":
        // Closures: not supported in CTFE in the minimal lowering.
        return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
      case "AsyncBlock":
      case "Await":
      case "Spawn":
        // Async constructs: not supported in CTFE.
        return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
      case "Try":
      case "Handle":
      case "Raise":
        // Error handling: not supported in CTFE in the minimal lowering.
        return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
      case "Loop":
        return this.lowerLoopExpr(expr);
      case "For":
        return this.lowerForExpr(expr);
      case "With":
        return this.lowerWithExpr(expr);
      case "ArrayComprehension":
        return this.lowerArrayComprehensionExpr(expr);
      case "TypeCheck":
        return this.lowerExpr(expr.expr);
      case "ErrorExpr":
        return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
      default: {
        const _exhaustive: never = expr;
        void _exhaustive;
        return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
      }
    }
  }

  /**
   * Lower a `Path` expression to an operand.
   *
   * If the path resolves to a local variable, returns a `Use` operand.
   * Otherwise, treats it as a function reference and returns a `Const`
   * operand carrying the resolved DefId (which the MetaVm will extract
   * from the call site).
   *
   * @param path - The path.
   * @returns The resulting `Operand`.
   */
  private lowerPathExpr(path: Path): Operand {
    if (path.segments.length >= 1) {
      const name: string = path.segments[0]!.name;
      const local: LocalId | undefined = this.symbols.get(name);
      if (local !== undefined) {
        return { kind: "Use", place: { local, projections: [] } };
      }
      // Not a local: check if it's a top-level const that was already
      // resolved by a prior `evalConstInitializer` call.
      const defId: DefId | null = globalDefIdResolver(name);
      if (defId !== null) {
        const cached: MetaValue | undefined = this.constValueCache.get(defId);
        if (cached !== undefined) {
          return this.metaValueToOperand(cached);
        }
      }
      // Meta-level type / nominal path reference (e.g. `I8`, `Add` passed
      // as `type` arguments to a meta fun). Encode as Text so quote
      // splicing can materialize a Path TypeNode (§11.9 / core.ops.impls).
      const fullName: string = path.segments.map((s) => s.name).join(".");
      return this.makeConstOperand({ kind: "Str", value: fullName });
    }
    return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
  }

  /**
   * Convert a {@link MetaValue} to a MIR {@link Operand} (a `Const`
   * operand carrying the equivalent {@link Constant}).
   *
   * Used by {@link lowerPathExpr} to inline already-resolved const
   * values into the MIR of subsequent const initializers.
   *
   * @param value - The resolved MetaValue.
   * @returns A Const operand carrying the value.
   */
  private metaValueToOperand(value: MetaValue): Operand {
    switch (value.kind) {
      case "Int":
        return this.makeConstOperand({ kind: "Int", value: value.n, type: 0 as TypeId });
      case "Bool":
        return this.makeConstOperand({ kind: "Bool", value: value.b });
      case "Text":
        return this.makeConstOperand({ kind: "Str", value: value.s });
      case "Bytes":
        return this.makeConstOperand({ kind: "Bytes", value: value.data });
      case "Unit":
        return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
      case "Array":
      case "TypeInfo":
      case "Field":
      case "AstList":
      case "DeclHandle":
      case "ExprHandle":
      case "TypeHandle":
      case "PatHandle":
        // Composite / AST-handle values are not representable as a
        // single MIR Constant; fall back to Null (Unit).
        return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
      default: {
        const _exhaustive: never = value;
        void _exhaustive;
        return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
      }
    }
  }

  /**
   * Lower a `BinOp` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerBinOpExpr(expr: BinOpExpr): Operand {
    const lhs: Operand = this.lowerExpr(expr.lhs);
    const rhs: Operand = this.lowerExpr(expr.rhs);
    const mirOp: import("../mir/MirNodes").BinaryOp = astBinOpToMir(expr.op);
    const dest: LocalId = this.allocLocal();
    const rvalue: Rvalue = {
      kind: "BinOp",
      op: mirOp,
      lhs,
      rhs,
      type: 0 as TypeId,
    };
    this.emitAssign({ local: dest, projections: [] }, rvalue);
    return { kind: "Use", place: { local: dest, projections: [] } };
  }

  /**
   * Lower a `UnaryOp` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerUnaryOpExpr(expr: UnaryOpExpr): Operand {
    const operand: Operand = this.lowerExpr(expr.operand);
    // Deref (`*x`), ref (`ref x`), mut (`mut x`), move (`move x`), try
    // (`try x`), spawn (`spawn x`), and await (`await x`) are all
    // pass-throughs in CTFE: the underlying value flows unchanged. Only
    // Neg (`-x`) and Not (`!x`) produce real UnaryOp rvalues.
    if (
      expr.op === "*" ||
      expr.op === "ref" ||
      expr.op === "mut" ||
      expr.op === "move" ||
      expr.op === "try" ||
      expr.op === "spawn" ||
      expr.op === "await"
    ) {
      return operand;
    }
    const mirOp: UnaryOp = astUnaryOpToMir(expr.op);
    const dest: LocalId = this.allocLocal();
    const rvalue: Rvalue = {
      kind: "UnaryOp",
      op: mirOp,
      operand,
      type: 0 as TypeId,
    };
    this.emitAssign({ local: dest, projections: [] }, rvalue);
    return { kind: "Use", place: { local: dest, projections: [] } };
  }

  /**
   * Lower a `Call` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerCallExpr(expr: CallExpr): Operand {
    // Parser may emit `Call(Path("recv.method"), args)` or
    // `Call(Path("recv.field.method"), args)` for method-call sugar.
    // Map Expr/AstList meta-AST methods to CTFE sentinels; map `as_slice`
    // to an identity load of the projected receiver (Spec §4.1 / CTFE).
    if (expr.callee.kind === "Path" && expr.callee.path.segments.length >= 2) {
      const segs = expr.callee.path.segments;
      const recvName: string = segs[0]!.name;
      const methodName: string = segs[segs.length - 1]!.name;
      const recvLocal: LocalId | undefined = this.symbols.get(recvName);
      const methodSentinel: DefId | null = this.methodToSentinelDefId(methodName);
      if (recvLocal !== undefined) {
        const fieldProjs: Projection[] = [];
        for (let i = 1; i < segs.length - 1; i++) {
          const fieldName: string = segs[i]!.name;
          let fieldIndex: number = 0;
          if (this.fieldIndexResolver !== null) {
            const resolved: number | null = this.fieldIndexResolver(fieldName);
            if (resolved !== null) {
              fieldIndex = resolved;
            }
          }
          fieldProjs.push({ kind: "Field", index: fieldIndex });
        }
        const recvOperand: Operand = {
          kind: "Use",
          place: { local: recvLocal, projections: fieldProjs },
        };
        if (methodSentinel !== null) {
          const argOperands: Operand[] = [
            recvOperand,
            ...expr.args.map((arg: Arg): Operand => this.lowerExpr(arg.expr)),
          ];
          const dest: LocalId = this.allocLocal();
          const nextBlock: number = this.allocBlockId();
          this.currentInstrs.push({
            kind: "Call",
            dest: { local: dest, projections: [] },
            func: {
              kind: "Const",
              value: {
                kind: "Int",
                value: methodSentinel as unknown as bigint,
                type: 0 as TypeId,
              },
            },
            args: argOperands,
            next: makeBlockId(nextBlock),
            unwind: null,
          });
          this.finishBlock();
          this.currentBlockId = nextBlock;
          return { kind: "Use", place: { local: dest, projections: [] } };
        }
        // `Text.as_slice` / `Bytes.as_slice`: under CTFE the value already
        // is the byte view; load the projected receiver unchanged.
        if (methodName === "as_slice") {
          const dest: LocalId = this.allocLocal();
          this.emitAssign({ local: dest, projections: [] }, { kind: "Use", operand: recvOperand });
          return { kind: "Use", place: { local: dest, projections: [] } };
        }
      }
    }
    // Extract the callee's DefId from the path. For const fun calls, the
    // callee is a single-segment path naming a top-level const fun.
    const calleeDefId: DefId | null = this.extractCalleeDefId(expr.callee);
    if (calleeDefId === null) {
      // Not a statically-resolvable call: emit a Unit placeholder.
      return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
    }
    // Lower the arguments.
    const argOperands: Operand[] = expr.args.map((arg: Arg): Operand => this.lowerExpr(arg.expr));
    // Allocate a destination local for the call's result.
    const dest: LocalId = this.allocLocal();
    // The Call instruction's `next` field points to a fresh block that
    // the MetaVm jumps to after the call returns. We allocate that block
    // and make it the new current block.
    const nextBlock: number = this.allocBlockId();
    // Emit the Call instruction in the CURRENT block, then finish it.
    this.currentInstrs.push({
      kind: "Call",
      dest: { local: dest, projections: [] },
      func: {
        kind: "Const",
        value: { kind: "Int", value: calleeDefId as unknown as bigint, type: 0 as TypeId },
      },
      args: argOperands,
      next: makeBlockId(nextBlock),
      unwind: null,
    });
    this.finishBlock();
    this.currentBlockId = nextBlock;
    return { kind: "Use", place: { local: dest, projections: [] } };
  }

  /**
   * Lower a `MethodCall` expression (`receiver.method(args)`).
   *
   * For CTFE, method calls on primitives (e.g. `s.len()`, `s.as_slice()`)
   * are desugared to intrinsic calls. Method calls on user types are not
   * supported in the minimal lowering.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerMethodCallExpr(expr: MethodCallExpr): Operand {
    // Map common method calls to intrinsics.
    const methodName: string = expr.method.kind === "Name" ? expr.method.name : "";
    // `Ident::new` / `Expr::from_*` UFCS-style method calls.
    if (expr.receiver.kind === "Path" && expr.receiver.path.segments.length >= 1) {
      const recvName: string =
        expr.receiver.path.segments[expr.receiver.path.segments.length - 1]!.name;
      let sentinel: DefId | null = null;
      if (recvName === "Ident" && methodName === "new") {
        sentinel = AST_IDENT_NEW_DEFID;
      } else if (recvName === "Expr" && methodName === "from_text") {
        sentinel = EXPR_FROM_TEXT_DEFID;
      } else if (recvName === "Expr" && methodName === "from_usize") {
        sentinel = EXPR_FROM_USIZE_DEFID;
      } else if (recvName === "Expr" && methodName === "from_byte") {
        sentinel = EXPR_FROM_BYTE_DEFID;
      } else if (recvName === "Expr" && methodName === "from_bool") {
        sentinel = EXPR_FROM_BOOL_DEFID;
      }
      if (sentinel !== null) {
        const argOperands: Operand[] = expr.args.map((arg: Arg): Operand =>
          this.lowerExpr(arg.expr),
        );
        const dest: LocalId = this.allocLocal();
        const nextBlock: number = this.allocBlockId();
        this.currentInstrs.push({
          kind: "Call",
          dest: { local: dest, projections: [] },
          func: {
            kind: "Const",
            value: {
              kind: "Int",
              value: sentinel as unknown as bigint,
              type: 0 as TypeId,
            },
          },
          args: argOperands,
          next: makeBlockId(nextBlock),
          unwind: null,
        });
        this.finishBlock();
        this.currentBlockId = nextBlock;
        return { kind: "Use", place: { local: dest, projections: [] } };
      }
    }
    // Lower the receiver and args.
    const receiverOperand: Operand = this.lowerExpr(expr.receiver);
    const argOperands: Operand[] = [
      receiverOperand,
      ...expr.args.map((arg: Arg): Operand => this.lowerExpr(arg.expr)),
    ];
    // Map instance methods on Expr / AstList to meta-intrinsic sentinels
    // (core.meta.ast @intrinsic methods).
    const methodSentinel: DefId | null = this.methodToSentinelDefId(methodName);
    if (methodSentinel !== null) {
      const dest: LocalId = this.allocLocal();
      const nextBlock: number = this.allocBlockId();
      this.currentInstrs.push({
        kind: "Call",
        dest: { local: dest, projections: [] },
        func: {
          kind: "Const",
          value: {
            kind: "Int",
            value: methodSentinel as unknown as bigint,
            type: 0 as TypeId,
          },
        },
        args: argOperands,
        next: makeBlockId(nextBlock),
        unwind: null,
      });
      this.finishBlock();
      this.currentBlockId = nextBlock;
      return { kind: "Use", place: { local: dest, projections: [] } };
    }
    // Map remaining method names to compiler builtins (e.g. array_len).
    const intrinsicName: string | null = this.methodToIntrinsic(methodName);
    if (intrinsicName === null) {
      return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
    }
    // `as_slice` is a CTFE identity on Text/Bytes (not a BUILTINS_BY_NAME entry).
    if (intrinsicName === "as_slice") {
      return receiverOperand;
    }
    const builtin = builtinByName(intrinsicName);
    if (builtin === null) {
      return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
    }
    const dest: LocalId = this.allocLocal();
    const nextBlock: number = this.allocBlockId();
    this.currentInstrs.push({
      kind: "Call",
      dest: { local: dest, projections: [] },
      func: {
        kind: "Const",
        value: { kind: "Int", value: builtin.defId as unknown as bigint, type: 0 as TypeId },
      },
      args: argOperands,
      next: makeBlockId(nextBlock),
      unwind: null,
    });
    this.finishBlock();
    this.currentBlockId = nextBlock;
    return { kind: "Use", place: { local: dest, projections: [] } };
  }

  /**
   * Map an instance-method name to a CTFE sentinel DefId for meta-AST
   * intrinsics (`Expr.is_tuple`, `AstList.get`, …).
   *
   * @param methodName - The method name.
   * @returns The sentinel DefId, or `null`.
   */
  private methodToSentinelDefId(methodName: string): DefId | null {
    switch (methodName) {
      case "is_tuple":
        return EXPR_IS_TUPLE_DEFID;
      case "unwrap_tuple":
        return EXPR_UNWRAP_TUPLE_DEFID;
      case "into_list":
        return EXPR_INTO_LIST_DEFID;
      case "len":
        return AST_LIST_LEN_DEFID;
      case "get":
        return AST_LIST_GET_DEFID;
      default: {
        const absent: DefId | null = null;
        return absent;
      }
    }
  }

  /**
   * Map a method name to a compiler intrinsic name.
   *
   * @param methodName - The method name (e.g. `"len"`).
   * @returns The intrinsic name (e.g. `"array_len"`), or `null`.
   */
  private methodToIntrinsic(methodName: string): string | null {
    switch (methodName) {
      case "as_slice":
        return "as_slice";
      case "to_text":
        return "expr_from_text";
      case "info":
        return "type_info";
      default: {
        const absent: string | null = null;
        return absent;
      }
    }
  }

  /**
   * Lower a `FieldAccess` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerFieldAccessExpr(expr: FieldAccessExpr): Operand {
    const base: Operand = this.lowerExpr(expr.base);
    const dest: LocalId = this.allocLocal();
    const fieldName: string = expr.field.kind === "Name" ? expr.field.name : "_";
    let fieldIndex: number = 0;
    if (this.fieldIndexResolver !== null) {
      const resolved: number | null = this.fieldIndexResolver(fieldName);
      if (resolved !== null) {
        fieldIndex = resolved;
      }
    }
    const projections: Projection[] = [{ kind: "Field", index: fieldIndex }];
    this.emitAssign(
      { local: dest, projections: [] },
      {
        kind: "Use",
        operand: { kind: "Use", place: { local: this.operandLocal(base), projections } },
      },
    );
    return { kind: "Use", place: { local: dest, projections: [] } };
  }

  /**
   * Lower an `Index` expression.
   *
   * Range indices (`base[a..b]`) become {@link Projection} `Subslice`
   * so quote flat-splices like `#{statements[0..stmt_idx]}` and
   * `parse_format`'s `bytes[last_idx..i]` evaluate correctly under CTFE.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerIndexExpr(expr: IndexExpr): Operand {
    const base: Operand = this.lowerExpr(expr.base);
    const dest: LocalId = this.allocLocal();
    let projections: Projection[];
    if (expr.index.kind === "Range") {
      const fromOperand: Operand = this.lowerExpr(expr.index.start);
      const toOperand: Operand = this.lowerExpr(expr.index.finish);
      projections = [{ kind: "Subslice", from: fromOperand, to: toOperand }];
    } else {
      const index: Operand = this.lowerExpr(expr.index);
      projections = [{ kind: "Index", offset: index }];
    }
    this.emitAssign(
      { local: dest, projections: [] },
      {
        kind: "Use",
        operand: { kind: "Use", place: { local: this.operandLocal(base), projections } },
      },
    );
    return { kind: "Use", place: { local: dest, projections: [] } };
  }

  /**
   * Lower an `If` expression.
   *
   * Emits a `Branch` instruction and three blocks: the then-block, the
   * else-block, and the merge-block. The result is stored in a fresh
   * local in both branches and read at the merge point.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerIfExpr(expr: IfExpr): Operand {
    const condOperand: Operand = this.lowerCondition(expr.condition);
    const dest: LocalId = this.allocLocal();
    // Allocate then-block, else-block, merge-block.
    const thenBlock: number = this.allocBlockId();
    const elseBlock: number = this.allocBlockId();
    const mergeBlock: number = this.allocBlockId();
    // Emit Branch in the current block.
    this.currentInstrs.push({
      kind: "Branch",
      cond: condOperand,
      then: makeBlockId(thenBlock),
      else: makeBlockId(elseBlock),
    });
    this.finishBlock();
    // Then-block: lower thenBody, store result into dest, goto merge.
    this.currentBlockId = thenBlock;
    const thenResult: Operand = this.lowerBlockStmts(expr.thenBody);
    this.emitAssign({ local: dest, projections: [] }, { kind: "Use", operand: thenResult });
    this.emitGoto(mergeBlock);
    this.finishBlock();
    // Else-block: lower elseIfs (if any) or elseBody.
    this.currentBlockId = elseBlock;
    if (expr.elseIfs.length > 0) {
      const elseIfResult: Operand = this.lowerElseIfs(expr.elseIfs, expr.elseBody);
      this.emitAssign({ local: dest, projections: [] }, { kind: "Use", operand: elseIfResult });
    } else if (expr.elseBody !== null) {
      const elseResult: Operand = this.lowerBlockStmts(expr.elseBody);
      this.emitAssign({ local: dest, projections: [] }, { kind: "Use", operand: elseResult });
    } else {
      this.emitAssign(
        { local: dest, projections: [] },
        { kind: "Use", operand: this.makeConstOperand({ kind: "Null", type: 0 as TypeId }) },
      );
    }
    this.emitGoto(mergeBlock);
    this.finishBlock();
    // Merge-block: continue here.
    this.currentBlockId = mergeBlock;
    return { kind: "Use", place: { local: dest, projections: [] } };
  }

  /**
   * Lower a chain of `else if` clauses.
   *
   * @param elseIfs   - The else-if clauses.
   * @param elseBody  - The final else body (or null).
   * @returns The resulting `Operand`.
   */
  private lowerElseIfs(elseIfs: readonly ElseIf[], elseBody: readonly Stmt[] | null): Operand {
    // Recursive: treat the first else-if as a nested If expression.
    if (elseIfs.length === 0) {
      if (elseBody !== null) {
        return this.lowerBlockStmts(elseBody);
      }
      return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
    }
    const head: ElseIf = elseIfs[0]!;
    const tail: readonly ElseIf[] = elseIfs.slice(1);
    // Construct a synthetic If expression for the nested else-if chain.
    const nestedIf: IfExpr = {
      kind: "If",
      condition: head.condition,
      thenBody: head.thenBody,
      elseIfs: tail,
      elseBody,
      span: head.span,
    };
    return this.lowerIfExpr(nestedIf);
  }

  /**
   * Lower a `While` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerWhileExpr(expr: WhileExpr): Operand {
    const condBlock: number = this.allocBlockId();
    const bodyBlock: number = this.allocBlockId();
    const exitBlock: number = this.allocBlockId();
    this.emitGoto(condBlock);
    this.finishBlock();
    // Cond-block: lower the condition, branch to body or exit.
    this.currentBlockId = condBlock;
    const condOperand: Operand = this.lowerCondition(expr.condition);
    this.currentInstrs.push({
      kind: "Branch",
      cond: condOperand,
      then: makeBlockId(bodyBlock),
      else: makeBlockId(exitBlock),
    });
    this.finishBlock();
    // Body-block: lower the body, goto cond.
    this.currentBlockId = bodyBlock;
    this.lowerBlockStmts(expr.body);
    this.emitGoto(condBlock);
    this.finishBlock();
    // Exit-block: continue here. While returns Unit.
    this.currentBlockId = exitBlock;
    return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
  }

  /**
   * Lower a `Loop` expression (infinite loop; exits via break).
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerLoopExpr(expr: LoopExpr): Operand {
    const bodyBlock: number = this.allocBlockId();
    const exitBlock: number = this.allocBlockId();
    this.emitGoto(bodyBlock);
    this.finishBlock();
    this.currentBlockId = bodyBlock;
    this.lowerBlockStmts(expr.body);
    this.emitGoto(bodyBlock);
    this.finishBlock();
    this.currentBlockId = exitBlock;
    return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
  }

  /**
   * Lower a `For` expression.
   *
   * For CTFE, `for ... in start..finish` is supported. Other forms
   * (`for x in span`, `for ref x in iter`) are not.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerForExpr(expr: ForExpr): Operand {
    // For CTFE, desugar `for x in start..finish` into a while loop over
    // the integer range, and `for x in arr` into an indexed while over
    // `Len(arr)`.
    if (expr.iterable.kind === "Range") {
      const startOperand: Operand = this.lowerExpr(expr.iterable.start);
      const finishOperand: Operand = this.lowerExpr(expr.iterable.finish);
      const counterLocal: LocalId = this.allocLocal();
      const finishLocal: LocalId = this.allocLocal();
      this.emitAssign(
        { local: counterLocal, projections: [] },
        { kind: "Use", operand: startOperand },
      );
      this.emitAssign(
        { local: finishLocal, projections: [] },
        { kind: "Use", operand: finishOperand },
      );
      if (expr.pattern.kind === "Ident") {
        this.symbols.set(expr.pattern.name, counterLocal);
      }
      const condBlock: number = this.allocBlockId();
      const bodyBlock: number = this.allocBlockId();
      const exitBlock: number = this.allocBlockId();
      this.emitGoto(condBlock);
      this.finishBlock();
      this.currentBlockId = condBlock;
      const condRvalue: Rvalue = {
        kind: "BinOp",
        op: "Lt",
        lhs: { kind: "Use", place: { local: counterLocal, projections: [] } },
        rhs: { kind: "Use", place: { local: finishLocal, projections: [] } },
        type: 0 as TypeId,
      };
      const condLocal: LocalId = this.allocLocal();
      this.emitAssign({ local: condLocal, projections: [] }, condRvalue);
      this.currentInstrs.push({
        kind: "Branch",
        cond: { kind: "Use", place: { local: condLocal, projections: [] } },
        then: makeBlockId(bodyBlock),
        else: makeBlockId(exitBlock),
      });
      this.finishBlock();
      this.currentBlockId = bodyBlock;
      this.lowerBlockStmts(expr.body);
      const incrRvalue: Rvalue = {
        kind: "BinOp",
        op: "Add",
        lhs: { kind: "Use", place: { local: counterLocal, projections: [] } },
        rhs: this.makeConstOperand({ kind: "Int", value: 1n, type: 0 as TypeId }),
        type: 0 as TypeId,
      };
      this.emitAssign({ local: counterLocal, projections: [] }, incrRvalue);
      this.emitGoto(condBlock);
      this.finishBlock();
      this.currentBlockId = exitBlock;
      return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
    }
    // Indexed iteration over an array / AstList local.
    const iterableOperand: Operand = this.lowerExpr(expr.iterable);
    const iterableLocal: LocalId = this.operandLocal(iterableOperand);
    const counterLocal: LocalId = this.allocLocal();
    const lenLocal: LocalId = this.allocLocal();
    this.emitAssign(
      { local: counterLocal, projections: [] },
      {
        kind: "Use",
        operand: this.makeConstOperand({ kind: "Int", value: 0n, type: 0 as TypeId }),
      },
    );
    this.emitAssign(
      { local: lenLocal, projections: [] },
      {
        kind: "Len",
        operand: { kind: "Use", place: { local: iterableLocal, projections: [] } },
      },
    );
    const elemLocal: LocalId = this.allocLocal();
    if (expr.pattern.kind === "Ident") {
      this.symbols.set(expr.pattern.name, elemLocal);
    }
    const condBlock: number = this.allocBlockId();
    const bodyBlock: number = this.allocBlockId();
    const exitBlock: number = this.allocBlockId();
    this.emitGoto(condBlock);
    this.finishBlock();
    this.currentBlockId = condBlock;
    const condRvalue: Rvalue = {
      kind: "BinOp",
      op: "Lt",
      lhs: { kind: "Use", place: { local: counterLocal, projections: [] } },
      rhs: { kind: "Use", place: { local: lenLocal, projections: [] } },
      type: 0 as TypeId,
    };
    const condLocal: LocalId = this.allocLocal();
    this.emitAssign({ local: condLocal, projections: [] }, condRvalue);
    this.currentInstrs.push({
      kind: "Branch",
      cond: { kind: "Use", place: { local: condLocal, projections: [] } },
      then: makeBlockId(bodyBlock),
      else: makeBlockId(exitBlock),
    });
    this.finishBlock();
    this.currentBlockId = bodyBlock;
    this.emitAssign(
      { local: elemLocal, projections: [] },
      {
        kind: "Use",
        operand: {
          kind: "Use",
          place: {
            local: iterableLocal,
            projections: [
              {
                kind: "Index",
                offset: { kind: "Use", place: { local: counterLocal, projections: [] } },
              },
            ],
          },
        },
      },
    );
    this.lowerBlockStmts(expr.body);
    const incrRvalue: Rvalue = {
      kind: "BinOp",
      op: "Add",
      lhs: { kind: "Use", place: { local: counterLocal, projections: [] } },
      rhs: this.makeConstOperand({ kind: "Int", value: 1n, type: 0 as TypeId }),
      type: 0 as TypeId,
    };
    this.emitAssign({ local: counterLocal, projections: [] }, incrRvalue);
    this.emitGoto(condBlock);
    this.finishBlock();
    this.currentBlockId = exitBlock;
    return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
  }

  /**
   * Lower a `Block` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand` (the last expression in the block).
   */
  private lowerBlockExpr(expr: BlockExpr): Operand {
    return this.lowerBlockStmts(expr.stmts);
  }

  /**
   * Lower a sequence of statements as a block: returns the value of the
   * last expression statement.
   *
   * @param stmts - The statements.
   * @returns The resulting `Operand`.
   */
  private lowerBlockStmts(stmts: readonly Stmt[]): Operand {
    let last: Operand = this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
    for (const stmt of stmts) {
      if (stmt.kind === "Expr") {
        last = this.lowerExpr(stmt.expr);
      } else {
        this.lowerStmt(stmt);
      }
      if (this.isTerminated(this.currentInstrs)) {
        break;
      }
    }
    return last;
  }

  /**
   * Lower a `Tuple` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerTupleExpr(expr: TupleExpr): Operand {
    return this.lowerAggregate(expr.elems);
  }

  /**
   * Lower an `Array` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerArrayExpr(expr: ArrayExpr): Operand {
    return this.lowerAggregate(expr.elems);
  }

  /**
   * Lower a sequence of expressions as an `Aggregate` rvalue.
   *
   * @param elems - The element expressions.
   * @returns The resulting `Operand`.
   */
  private lowerAggregate(elems: readonly Expr[]): Operand {
    const fieldOperands: Operand[] = elems.map((e: Expr): Operand => this.lowerExpr(e));
    const dest: LocalId = this.allocLocal();
    const rvalue: Rvalue = {
      kind: "Aggregate",
      ty: 0 as TypeId,
      fields: fieldOperands,
    };
    this.emitAssign({ local: dest, projections: [] }, rvalue);
    return { kind: "Use", place: { local: dest, projections: [] } };
  }

  /**
   * Lower a `StructExpr` (`Path { field: value, ... }`).
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerStructExpr(expr: StructExpr): Operand {
    // Lower as an aggregate of the field values in declaration order.
    // For the shorthand form (`name` rather than `name: expr`), the value
    // is null and we substitute a Unit placeholder.
    const fieldOperands: Operand[] = expr.fields.map((f: FieldInit): Operand => {
      if (f.value === null) {
        return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
      }
      return this.lowerExpr(f.value);
    });
    const dest: LocalId = this.allocLocal();
    const rvalue: Rvalue = {
      kind: "Aggregate",
      ty: 0 as TypeId,
      fields: fieldOperands,
    };
    this.emitAssign({ local: dest, projections: [] }, rvalue);
    return { kind: "Use", place: { local: dest, projections: [] } };
  }

  /**
   * Lower an `AnonStruct` expression (`{ field: value, ... }`).
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerAnonStructExpr(expr: AnonStructExpr): Operand {
    // Lower as an aggregate of the field values in declaration order.
    const fieldOperands: Operand[] = expr.fields.map((f: FieldInit): Operand => {
      if (f.value === null) {
        return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
      }
      return this.lowerExpr(f.value);
    });
    const dest: LocalId = this.allocLocal();
    const rvalue: Rvalue = {
      kind: "Aggregate",
      ty: 0 as TypeId,
      fields: fieldOperands,
    };
    this.emitAssign({ local: dest, projections: [] }, rvalue);
    return { kind: "Use", place: { local: dest, projections: [] } };
  }

  /**
   * Lower a `Range` expression.
   *
   * For CTFE, a Range is represented as a 2-element aggregate
   * `[start, finish]`.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerRangeExpr(expr: RangeExpr): Operand {
    return this.lowerAggregate([expr.start, expr.finish]);
  }

  /**
   * Lower a `Match` expression (entry-level — equality and range patterns).
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerMatchExpr(expr: MatchExpr): Operand {
    const scrutOperand: Operand = this.lowerExpr(expr.scrutinee);
    const dest: LocalId = this.allocLocal();
    // Allocate the exit block upfront; each case falls through to it.
    const exitBlock: number = this.allocBlockId();
    // For each case, allocate a block: compare scrutinee to pattern, branch.
    const caseBlocks: number[] = expr.cases.map((): number => this.allocBlockId());
    // The "no case matched" fall-through block.
    const noMatchBlock: number = this.allocBlockId();
    // Forward-chain comparison blocks: cmpBlock[i] compares case i and
    // either branches to caseBlocks[i] or falls through to cmpBlock[i+1]
    // (or noMatchBlock if i is the last case).
    const cmpBlocks: number[] = expr.cases.map((): number => this.allocBlockId());
    // The current block (entry) jumps to the first comparison block.
    this.emitGoto(cmpBlocks[0] ?? noMatchBlock);
    this.finishBlock();
    // Emit each comparison block.
    for (let i: number = 0; i < expr.cases.length; i++) {
      this.currentBlockId = cmpBlocks[i]!;
      const elseTarget: number = i + 1 < cmpBlocks.length ? cmpBlocks[i + 1]! : noMatchBlock;
      this.emitCaseComparison(scrutOperand, expr.cases[i]!, caseBlocks[i]!, elseTarget);
    }
    // Each case block: lower the body, store result into dest, goto exit.
    for (let i: number = 0; i < expr.cases.length; i++) {
      this.currentBlockId = caseBlocks[i]!;
      const caseResult: Operand = this.lowerBlockStmts(expr.cases[i]!.body);
      this.emitAssign({ local: dest, projections: [] }, { kind: "Use", operand: caseResult });
      this.emitGoto(exitBlock);
      this.finishBlock();
    }
    // No-match block: lower elseBody or return Unit.
    this.currentBlockId = noMatchBlock;
    if (expr.elseBody !== null) {
      const elseResult: Operand = this.lowerBlockStmts(expr.elseBody);
      this.emitAssign({ local: dest, projections: [] }, { kind: "Use", operand: elseResult });
    } else {
      this.emitAssign(
        { local: dest, projections: [] },
        { kind: "Use", operand: this.makeConstOperand({ kind: "Null", type: 0 as TypeId }) },
      );
    }
    this.emitGoto(exitBlock);
    this.finishBlock();
    // Exit-block: continue here.
    this.currentBlockId = exitBlock;
    return { kind: "Use", place: { local: dest, projections: [] } };
  }

  /**
   * Emit a single case comparison for a `match` expression.
   *
   * @param scrutOperand - The scrutinee operand.
   * @param matchCase    - The match case.
   * @param caseBlock    - The block to jump to on match.
   * @param elseBlock    - The block to jump to on no match.
   * @returns The block id where the comparison was emitted.
   */
  private emitCaseComparison(
    scrutOperand: Operand,
    matchCase: MatchCase,
    caseBlock: number,
    elseBlock: number,
  ): number {
    const cmpLocal: LocalId = this.allocLocal();
    const patternOperand: Operand = this.lowerMatchPattern(matchCase.pattern);
    // Enum patterns compare discriminants (MetaVm stores unit-like
    // variants as Int discriminants from Phase 8 MIR).
    const lhsOperand: Operand =
      matchCase.pattern.kind === "Enum"
        ? (() => {
            const discLocal: LocalId = this.allocLocal();
            this.emitAssign(
              { local: discLocal, projections: [] },
              { kind: "Discriminant", operand: scrutOperand },
            );
            return {
              kind: "Use" as const,
              place: { local: discLocal, projections: [] },
            };
          })()
        : scrutOperand;
    const cmpRvalue: Rvalue = {
      kind: "BinOp",
      op: "Eq",
      lhs: lhsOperand,
      rhs: patternOperand,
      type: 0 as TypeId,
    };
    this.emitAssign({ local: cmpLocal, projections: [] }, cmpRvalue);
    this.currentInstrs.push({
      kind: "Branch",
      cond: { kind: "Use", place: { local: cmpLocal, projections: [] } },
      then: makeBlockId(caseBlock),
      else: makeBlockId(elseBlock),
    });
    this.finishBlock();
    // Allocate a new current block for the next comparison.
    const newBlock: number = this.allocBlockId();
    this.currentBlockId = newBlock;
    return newBlock;
  }

  /**
   * Lower a match pattern to a comparison operand.
   *
   * @param pattern - The pattern.
   * @returns The operand to compare the scrutinee against.
   */
  private lowerMatchPattern(pattern: Pattern): Operand {
    switch (pattern.kind) {
      case "Literal":
        return this.lowerExpr(pattern.value);
      case "Range":
        // For range patterns, we use the start as the comparison operand.
        // The MetaVm's evalBinOp with Eq will return false for non-equal
        // values; a proper range check would use >= and <=. For the
        // minimal CTFE, we accept this limitation.
        return this.lowerExpr(pattern.start);
      case "Wildcard":
        return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
      case "Ident":
        // An ident pattern matches anything; the comparison is always true.
        return this.makeConstOperand({ kind: "Bool", value: true });
      case "Enum": {
        // `case Alignment.Left` / `case Maybe.none` — compare against the
        // variant discriminant (declaration order). Prefer
        // `EnumName::Variant` then unique bare `Variant`.
        const segs = pattern.path.segments;
        const variantName: string = segs.length > 0 ? segs[segs.length - 1]!.name : "_";
        const enumName: string = segs.length >= 2 ? segs[segs.length - 2]!.name : "";
        let disc: number | null = null;
        if (this.enumVariantIndexResolver !== null) {
          if (enumName.length > 0) {
            disc = this.enumVariantIndexResolver(`${enumName}::${variantName}`);
          }
          if (disc === null) {
            disc = this.enumVariantIndexResolver(variantName);
          }
        }
        return this.makeConstOperand({
          kind: "Int",
          value: BigInt(disc ?? 0),
          type: 0 as TypeId,
        });
      }
      case "Tuple":
      case "Struct":
      case "Unquote":
      case "ErrorPattern":
        // Complex patterns: not supported in the minimal lowering.
        return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
      default: {
        const _exhaustive: never = pattern;
        void _exhaustive;
        return this.makeConstOperand({ kind: "Null", type: 0 as TypeId });
      }
    }
  }

  /**
   * Lower a `Pipeline` expression (`lhs |> rhs`).
   *
   * Desugars to `rhs(lhs)`.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerPipelineExpr(expr: PipelineExpr): Operand {
    // rhs must be a Path or a Call; in either case, we treat it as a call
    // with lhs as the first argument.
    if (expr.rhs.kind === "Call") {
      // Construct a synthetic Call expr with lhs prepended as the first arg.
      const newArgs: Arg[] = [{ name: null, expr: expr.lhs, span: expr.span }, ...expr.rhs.args];
      const newCall: CallExpr = {
        kind: "Call",
        callee: expr.rhs.callee,
        args: newArgs,
        span: expr.span,
      };
      return this.lowerCallExpr(newCall);
    }
    // rhs is a Path: treat as a call with lhs as the sole argument.
    const newCall: CallExpr = {
      kind: "Call",
      callee: expr.rhs,
      args: [{ name: null, expr: expr.lhs, span: expr.span }],
      span: expr.span,
    };
    return this.lowerCallExpr(newCall);
  }

  /**
   * Lower a `With` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerWithExpr(expr: WithExpr): Operand {
    return this.lowerBlockStmts(expr.body);
  }

  /**
   * Lower an `ArrayComprehension` expression.
   *
   * Spec §7.3.2: Range iterables with static integer endpoints
   * (`[body for _ in 0..N]`) are lowered to a pre-sized `Repeat` array
   * filled by an index loop — the same shape Phase 8 uses for
   * `parse_format` / `print` statement buffers. Non-static ranges fall
   * back to an empty Aggregate (MetaVm grows it on Index store).
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerArrayComprehensionExpr(expr: ArrayComprehensionExpr): Operand {
    if (expr.iterable.kind === "Range") {
      const rangeLowered: Operand | null = this.tryLowerArrayComprehensionOverRange(expr);
      if (rangeLowered !== null) {
        return rangeLowered;
      }
    }
    // Fallback: empty Aggregate; MetaVm Index stores grow the array.
    const resultLocal: LocalId = this.allocLocal();
    this.emitAssign(
      { local: resultLocal, projections: [] },
      { kind: "Aggregate", ty: 0 as TypeId, fields: [] },
    );
    this.lowerForExpr({
      kind: "For",
      label: null,
      iterMode: expr.iterMode,
      pattern: expr.pattern,
      iterable: expr.iterable,
      body: [{ kind: "Expr", expr: expr.body, attributes: [], span: expr.span }],
      elseBody: null,
      span: expr.span,
    });
    return { kind: "Use", place: { local: resultLocal, projections: [] } };
  }

  /**
   * Lower `[body for pat in start..finish]` when both endpoints are
   * integer literals (canonical form used by std Formatter macros).
   *
   * @param expr - Array comprehension whose iterable is a `Range`.
   * @returns Result operand, or `null` when endpoints are not static.
   */
  private tryLowerArrayComprehensionOverRange(expr: ArrayComprehensionExpr): Operand | null {
    if (expr.iterable.kind !== "Range") {
      const absent: Operand | null = null;
      return absent;
    }
    const startLit: bigint | null =
      expr.iterable.start.kind === "IntLit" ? expr.iterable.start.value : null;
    const finishLit: bigint | null =
      expr.iterable.finish.kind === "IntLit" ? expr.iterable.finish.value : null;
    if (startLit === null || finishLit === null) {
      const absent: Operand | null = null;
      return absent;
    }
    let length: bigint = finishLit - startLit;
    if (expr.iterable.inclusive) {
      length = length + 1n;
    }
    if (length < 0n) {
      length = 0n;
    }
    const resultLocal: LocalId = this.allocLocal();
    // Pre-size with Unit so subsequent Index stores stay in-bounds even
    // before MetaVm grow-on-write; mirrors `[T; N]` zero-init under CTFE.
    this.emitAssign(
      { local: resultLocal, projections: [] },
      {
        kind: "Repeat",
        operand: this.makeConstOperand({ kind: "Null", type: 0 as TypeId }),
        count: length,
        type: 0 as TypeId,
      },
    );
    const writeIdxLocal: LocalId = this.allocLocal();
    const valueLocal: LocalId = this.allocLocal();
    const endLocal: LocalId = this.allocLocal();
    this.emitAssign(
      { local: writeIdxLocal, projections: [] },
      {
        kind: "Use",
        operand: this.makeConstOperand({ kind: "Int", value: 0n, type: 0 as TypeId }),
      },
    );
    this.emitAssign(
      { local: valueLocal, projections: [] },
      {
        kind: "Use",
        operand: this.makeConstOperand({ kind: "Int", value: startLit, type: 0 as TypeId }),
      },
    );
    this.emitAssign(
      { local: endLocal, projections: [] },
      {
        kind: "Use",
        operand: this.makeConstOperand({ kind: "Int", value: length, type: 0 as TypeId }),
      },
    );
    if (expr.pattern.kind === "Ident") {
      this.symbols.set(expr.pattern.name, valueLocal);
    }
    const condBlock: number = this.allocBlockId();
    const bodyBlock: number = this.allocBlockId();
    const exitBlock: number = this.allocBlockId();
    this.emitGoto(condBlock);
    this.finishBlock();
    this.currentBlockId = condBlock;
    const condLocal: LocalId = this.allocLocal();
    this.emitAssign(
      { local: condLocal, projections: [] },
      {
        kind: "BinOp",
        op: "Lt",
        lhs: { kind: "Use", place: { local: writeIdxLocal, projections: [] } },
        rhs: { kind: "Use", place: { local: endLocal, projections: [] } },
        type: 0 as TypeId,
      },
    );
    this.currentInstrs.push({
      kind: "Branch",
      cond: { kind: "Use", place: { local: condLocal, projections: [] } },
      then: makeBlockId(bodyBlock),
      else: makeBlockId(exitBlock),
    });
    this.finishBlock();
    this.currentBlockId = bodyBlock;
    const bodyOperand: Operand = this.lowerExpr(expr.body);
    this.emitAssign(
      {
        local: resultLocal,
        projections: [
          {
            kind: "Index",
            offset: { kind: "Use", place: { local: writeIdxLocal, projections: [] } },
          },
        ],
      },
      { kind: "Use", operand: bodyOperand },
    );
    this.emitAssign(
      { local: writeIdxLocal, projections: [] },
      {
        kind: "BinOp",
        op: "Add",
        lhs: { kind: "Use", place: { local: writeIdxLocal, projections: [] } },
        rhs: this.makeConstOperand({ kind: "Int", value: 1n, type: 0 as TypeId }),
        type: 0 as TypeId,
      },
    );
    this.emitAssign(
      { local: valueLocal, projections: [] },
      {
        kind: "BinOp",
        op: "Add",
        lhs: { kind: "Use", place: { local: valueLocal, projections: [] } },
        rhs: this.makeConstOperand({ kind: "Int", value: 1n, type: 0 as TypeId }),
        type: 0 as TypeId,
      },
    );
    this.emitGoto(condBlock);
    this.finishBlock();
    this.currentBlockId = exitBlock;
    return { kind: "Use", place: { local: resultLocal, projections: [] } };
  }

  /**
   * Lower a `Condition` (which may be a pattern-binding like `let Some(x) = e`).
   *
   * @param cond - The condition.
   * @returns The resulting `Operand` (truthy/falsy value).
   */
  private lowerCondition(cond: Condition): Operand {
    if (cond.kind === "Expr") {
      return this.lowerExpr(cond.expr);
    }
    // `let pattern = expr` condition: lower the init expr and return true
    // (the pattern match check is not modeled in the minimal CTFE).
    this.lowerExpr(cond.init);
    return this.makeConstOperand({ kind: "Bool", value: true });
  }

  /**
   * Emit an `Assign` instruction into the current block.
   *
   * @param place  - The destination place.
   * @param rvalue - The right-hand-side rvalue.
   */
  private emitAssign(place: Place, rvalue: Rvalue): void {
    this.currentInstrs.push({ kind: "Assign", place, rvalue });
  }

  /**
   * Emit a `Goto` terminator into the current block.
   *
   * @param target - The target block id.
   */
  private emitGoto(target: number): void {
    this.currentInstrs.push({ kind: "Goto", target: makeBlockId(target) });
  }

  /**
   * Emit a `Return` terminator into the current block.
   *
   * @param value - The return value operand.
   */
  private emitReturn(value: Operand): void {
    this.currentInstrs.push({ kind: "Return", value });
  }

  /**
   * Finish the current block: write its instructions into the blocks array.
   */
  private finishBlock(): void {
    const block: BasicBlock | undefined = this.blocks[this.currentBlockId];
    if (block !== undefined) {
      // Replace the placeholder block with the real one.
      this.blocks[this.currentBlockId] = {
        id: makeBlockId(this.currentBlockId),
        instructions: this.currentInstrs,
      };
    }
    this.currentInstrs = [];
  }

  /**
   * Determine whether the given instruction list ends with a terminator.
   *
   * @param instrs - The instructions.
   * @returns `true` if the last instruction is a terminator.
   */
  private isTerminated(instrs: readonly MirInstr[]): boolean {
    if (instrs.length === 0) {
      return false;
    }
    const last: MirInstr = instrs[instrs.length - 1]!;
    return (
      last.kind === "Goto" ||
      last.kind === "Branch" ||
      last.kind === "Return" ||
      last.kind === "Suspend"
    );
  }

  /**
   * Construct a `Const` operand from a `Constant`.
   *
   * @param value - The constant value.
   * @returns A `Const` operand.
   */
  private makeConstOperand(value: Constant): Operand {
    return { kind: "Const", value };
  }

  /**
   * Extract the `LocalId` from an `Operand` (for building places).
   *
   * @param operand - The operand.
   * @returns The local id, or local 0 if not a Use.
   */
  private operandLocal(operand: Operand): LocalId {
    if (operand.kind === "Use") {
      return operand.place.local;
    }
    // For a Const operand, allocate a temp local and store the constant.
    const tempLocal: LocalId = this.allocLocal();
    this.emitAssign({ local: tempLocal, projections: [] }, { kind: "Use", operand });
    return tempLocal;
  }

  /**
   * Extract the callee's DefId from a callee expression.
   *
   * @param callee - The callee expression.
   * @returns The DefId, or `null` if not statically resolvable.
   */
  private extractCalleeDefId(callee: Expr): DefId | null {
    if (callee.kind !== "Path") {
      const absent: DefId | null = null;
      return absent;
    }
    const segs = callee.path.segments;
    if (segs.length === 0) {
      const absent: DefId | null = null;
      return absent;
    }
    // Path-recognized AST constructors used heavily by core.ops.impls /
    // core.meta.ast before extend-method DefIds are in the CTFE name map.
    if (segs.length >= 2) {
      const a: string = segs[segs.length - 2]!.name;
      const b: string = segs[segs.length - 1]!.name;
      if (a === "Ident" && b === "new") {
        return AST_IDENT_NEW_DEFID;
      }
      if (a === "Expr" && b === "from_text") {
        return EXPR_FROM_TEXT_DEFID;
      }
      if (a === "Expr" && b === "from_usize") {
        return EXPR_FROM_USIZE_DEFID;
      }
      if (a === "Expr" && b === "from_byte") {
        return EXPR_FROM_BYTE_DEFID;
      }
      if (a === "Expr" && b === "from_bool") {
        return EXPR_FROM_BOOL_DEFID;
      }
    }
    const name: string = segs[0]!.name;
    const local: LocalId | undefined = this.symbols.get(name);
    if (local !== undefined) {
      const absent: LocalId | null = null;
      void local;
      void absent;
      const missing: DefId | null = null;
      return missing;
    }
    const joined: string = segs.map((s) => s.name).join("::");
    const byJoined: DefId | null = globalDefIdResolver(joined);
    if (byJoined !== null) {
      return byJoined;
    }
    const byLast: DefId | null = globalDefIdResolver(segs[segs.length - 1]!.name);
    if (byLast !== null) {
      return byLast;
    }
    return globalDefIdResolver(name);
  }

  /**
   * Finalize the `MirFunction`: write the last block, return the function.
   *
   * @returns The lowered `MirFunction`.
   */
  private finalize(): MirFunction {
    if (this.currentInstrs.length > 0 || this.blocks[this.currentBlockId] === undefined) {
      this.finishBlock();
    }
    const body: MirBody = {
      locals: this.locals,
      argCount: this.argCount,
      blocks: this.blocks,
    };
    return {
      defId: this.defId,
      signatureType: 0 as TypeId,
      body,
    };
  }

  /**
   * Look up a DefId by name using the global resolver. Used internally
   * by the MirBuilder.
   *
   * @param name - The source-level name.
   * @returns The DefId, or `null` if not found.
   */
  public resolveDefIdByName(name: string): DefId | null {
    return globalDefIdResolver(name);
  }
}

/**
 * Wire the process-global name→DefId resolver used by the MirBuilder when
 * lowering const fun calls. This is a process-global callback because the
 * MirBuilder is constructed without holding a reference to the caller's
 * name→DefId map.
 *
 * @param resolver - The resolver callback.
 */
export function setGlobalDefIdResolver(resolver: (name: string) => DefId | null): void {
  globalDefIdResolver = resolver;
}

/**
 * Look up a builtin by name from the global BUILTINS_BY_NAME table.
 *
 * @param name - The builtin name.
 * @returns The builtin's DefId, or `null` if not found.
 */
function builtinByName(name: string): { readonly defId: DefId } | null {
  const entry: { readonly defId: DefId } | undefined = BUILTINS_BY_NAME.get(name);
  if (entry === undefined) {
    const absent: { readonly defId: DefId } | null = null;
    return absent;
  }
  return entry;
}
