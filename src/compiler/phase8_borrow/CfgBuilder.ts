/**
 * @file CfgBuilder.ts
 * @module asterc.phase8_borrow.cfg_builder
 *
 * Phase 8 CFG construction: lowers a fully typechecked AST function body
 * into flat MIR control-flow blocks (Master Plan §14.1).
 *
 * ## The Great Lowering (§14.1)
 *
 * When the `mir_of(DefId)` query executes, it demands
 * `typecheck_body(DefId)` (Phase 7) and then performs The Great Lowering:
 * the AST is completely converted into flat MIR control-flow blocks. The
 * hierarchical AST is discarded; all subsequent queries
 * (Monomorphization, AMU emission, C Codegen) strictly consume this MIR.
 *
 * ## Output
 *
 * The CfgBuilder produces a {@link MirBody} consisting of:
 *
 *  - `locals`: a flat array of {@link LocalDecl}s (local 0 is the return
 *    slot; locals `1..argCount` are parameters; the rest are
 *    temporaries introduced during lowering).
 *  - `argCount`: the number of parameter locals.
 *  - `blocks`: a flat array of {@link BasicBlock}s, each containing a
 *    sequence of {@link MirInstr}s ending in a single terminator
 *    (`Goto`, `Branch`, `Return`, `Suspend`, or `Call`).
 *
 * ## Scope Tracking
 *
 * The CfgBuilder maintains a stack of lexical scopes, each mapping
 * source-level names to `LocalId`s. When a scope is popped (end of a
 * block, end of a loop body, end of a match arm), the builder emits
 * `Drop` instructions for each local that goes out of scope.
 *
 * ## Control-Flow Lowering
 *
 * All loop structures (`for`, `while`, `loop`), `match` branches, and
 * nested expressions are flattened into explicit jumps and
 * SSA-style temporary assignments:
 *
 *  - `if cond then A else B` lowers to:
 *    ```
 *    Branch cond -> thenBlock, elseBlock
 *    thenBlock: <lower A>; Goto joinBlock
 *    elseBlock: <lower B>; Goto joinBlock
 *    joinBlock: <result phi or void>
 *    ```
 *  - `while cond do body end` lowers to:
 *    ```
 *    Goto condBlock
 *    condBlock: <lower cond>; Branch cond -> bodyBlock, exitBlock
 *    bodyBlock: <lower body>; Goto condBlock
 *    exitBlock: <result phi or void>
 *    ```
 *
 * ## Borrow Lowering
 *
 * `ref x` lowers to a `Borrow` instruction with `mode: "Shared"`.
 * `mut x` lowers to a `Borrow` instruction with `mode: "Unique"`.
 * `move x` lowers to a `Move` instruction.
 * `*x` (deref) is implicit in `Place` projections (`Deref`).
 */

import type {
  Decl,
  DeclIdent,
  FunDecl,
  FunBody,
  Stmt,
  Expr,
  Param,
  Pattern,
  TypeNode,
  Path,
  PathSegment,
  GenericArgs,
  Arg,
  MatchCase,
  ElseIf,
  Condition,
  BinOp as AstBinOp,
  UnaryOp as AstUnaryOp,
  GenericArg,
  AssignOp,
  WhereClause,
} from "../phase3_parser/AstNodes";
import type { SourceSpan } from "../common/Span";
import { SYNTHETIC_SPAN } from "../common/Span";
import type { DefId } from "../common/Symbol";
import type { SymbolEntry } from "../common/Symbol";
import { isCanonical } from "../common/Symbol";
import { builtinDefIdByName } from "../common/Builtins";
import type { TypeId, TypeRepr, PrimitiveType, InterfaceInstance } from "../common/Types";
import {
  TypeInterner,
  errorType,
  voidType,
  neverType,
  primType,
  makeTypeId,
} from "../common/Types";
import { ok, err, type Result, type NotFound, type LookupResult, notFound } from "../common/Result";
import {
  signatureHasDeriveRuntimeInfo,
  witnessQueryHost,
  type LayoutInfo,
} from "../phase5_signature_type/SignatureCheck";
import type {
  SignatureChecker,
  Signature,
  ParamInfo,
  FieldInfo,
} from "../phase5_signature_type/SignatureCheck";
import type { Namespace, Scope, ScopeBinding, DefTable } from "../phase4_resolve/DefTable";
import { lookupInScopeChain } from "../phase4_resolve/DefTable";
import {
  AST_ARENA_CONSTRUCT_DEFID,
  BUILTINS_BY_NAME,
  builtinDefIdForPrim,
  isBuiltinDefId,
  type BuiltinEntry,
} from "../common/Builtins";
import type {
  AmuClosureRecord,
  MirInstr,
  MirBody,
  BasicBlock,
  LocalDecl,
  LocalId,
  BlockId,
  Place,
  Operand,
  Constant,
  Rvalue,
  BinaryOp,
  UnaryOp,
  Projection,
  DeferSite,
} from "../mir/MirNodes";
import { makeBlockId, makeLocalId, place } from "../mir/MirNodes";
import type { LoanDiagnostic } from "./LoanTracker";
import { E0704_USE_OF_MOVED_VALUE } from "./LoanTracker";
import type { MoveAnalysisTypeProviders } from "./RegionGraph";
import { DropElaborator } from "./DropElaboration";
import {
  astBinOpToMir,
  astUnaryOpToMir,
  compoundAssignOpToBinOp,
  mirBinOpMethodName,
} from "./OperatorMapping";
import type { TypedBody, QuoteCategory } from "../phase7_body_type/BodyChecker";
import {
  QuoteExpander,
  resolveQuoteCategory,
  type QuoteMirEmitter,
  type QuoteCategoryCodeValue,
} from "../phase6_meta_ctfe/QuoteExpander";
import type { AstHandleId } from "../phase6_meta_ctfe/MetaVm";
import { UNTAGGED_HYGIENE_ID } from "../phase6_meta_ctfe/HygieneContext";

/**
 * A callback used by the CfgBuilder to resolve cross-module
 * static-method calls of the form `PackageName.TypeName.method`
 * (e.g. `core.MutBypass.new(false)`).
 *
 * The callback is constructed by the driver (main.ts) using the
 * workspace's `CrossModuleResolver` (for resolving `PackageName.TypeName`
 * to its type DefId) and the per-module `extendStaticMethods` maps
 * (for resolving `TypeName.method` to its method DefId).
 *
 * @param packageName - The package name (path segment 0, e.g. `"core"`).
 * @param typeName    - The type name (path segment 1, e.g. `"MutBypass"`).
 * @param methodName  - The method name (path segment 2, e.g. `"new"`).
 * @returns The method's DefId, or `null` if not resolvable.
 */
export type CrossModuleStaticMethodResolver = (
  packageName: string,
  typeName: string,
  methodName: string,
) => DefId | null;

/**
 * Resolves the enclosing module {@link Scope} for a DefId (the module
 * that registered the declaration with the BorrowChecker). Used to
 * apply declaration-site name resolution when lowering AST spliced from
 * an `@implicit_unquote` meta fun (Spec §11.7 / Master Plan §12.2.2).
 *
 * @param defId - A function / meta-fun DefId.
 * @returns That declaration's module scope, or `undefined` if unknown.
 */
export type ModuleScopeOfDef = (defId: DefId) => Scope | undefined;

/**
 * Callback that resolves a free name against a specific origin module's
 * scope (Spec §11.7 / §12.3.1). When a `PathSegment` carries
 * `originModuleId` (set by {@link QuoteExpander} during CTFE expansion),
 * and the name cannot be resolved in the current module's scope, this
 * resolver consults the origin module's scope instead.
 *
 * This mirrors the `originModuleNameResolver` in
 * {@link BodyChecker} (Phase 7) and is the Phase 8 (CfgBuilder) analogue
 * that ensures MIR lowering resolves quote-synthesized callees (e.g.
 * `stdout`, `Formatter.new` from `std`) that are not imported in the
 * consuming module.
 *
 * @param originModuleId - The `originModuleId` from the `PathSegment`.
 * @param name          - The identifier to resolve.
 * @param namespace     - The namespace to search (`"value"` or `"type"`).
 * @returns The resolved `DefId`, or `null` if not found.
 */
export type OriginModuleCalleeResolver = (
  originModuleId: number,
  name: string,
  namespace: "value" | "type",
) => DefId | null;

/**
 * The reason a projection-type computation was skipped.
 *
 * Used by {@link CfgBuilder.projectTypeOfPlace} and
 * {@link CfgBuilder.projectOneType} as the `Err` payload of a
 * `Result<TypeId, ProjectionReason>`. Each variant names a specific
 * failure mode so callers can distinguish "the projection chain
 * cannot be resolved" from "the projection kind is not supported".
 */
export type ProjectionReason =
  | "BaseLocalMissing"
  | "IndexOutOfRange"
  | "FieldMissing"
  | "NotComposite"
  | "NotRefOrPtr"
  | "UnsupportedProjection";

/**
 * A trivial `CrossModuleStaticMethodResolver` that always returns `null`.
 * Used as the default when cross-module static-method resolution is not
 * configured (e.g. tests that bypass main.ts).
 *
 * @returns `null`.
 */
function nullCrossModuleStaticMethodResolverImpl(): DefId | null {
  const value: DefId | null = null;
  return value;
}

/**
 * Construct a {@link CrossModuleStaticMethodResolver} that always
 * returns `null`.
 *
 * @returns A no-op resolver.
 */
export function nullCrossModuleStaticMethodResolver(): CrossModuleStaticMethodResolver {
  return nullCrossModuleStaticMethodResolverImpl;
}

/**
 * A trivial {@link OriginModuleCalleeResolver} that always returns `null`.
 * Used as the default when origin-module callee resolution is not
 * configured (e.g. single-module compilations or tests that bypass the
 * full driver).
 *
 * @returns `null`.
 */
function nullOriginModuleCalleeResolverImpl(
  _originModuleId: number,
  _name: string,
  _namespace: "value" | "type",
): DefId | null {
  void _originModuleId;
  void _name;
  void _namespace;
  const value: DefId | null = null;
  return value;
}

/**
 * Construct an {@link OriginModuleCalleeResolver} that always returns
 * `null`.
 *
 * @returns A no-op resolver.
 */
export function nullOriginModuleCalleeResolver(): OriginModuleCalleeResolver {
  return nullOriginModuleCalleeResolverImpl;
}

/**
 * A lexical scope frame: a name-to-LocalId map plus the list of locals
 * declared in this scope (for `Drop` emission at scope exit).
 */
interface CfgScope {
  /** The enclosing scope, or `null` for the function-body root scope. */
  readonly parent: CfgScope | null;
  /** The name-to-LocalId map (value namespace only). */
  readonly bindings: Map<string, LocalId>;
  /**
   * Flow-typing overrides for anonymous-sum locals: maps a storage
   * LocalId to its currently narrowed TypeId (a smaller Sum or a
   * concrete arm). The LocalId itself is unchanged so Discriminant
   * tags stay valid; only the set of still-possible arms shrinks.
   */
  readonly flowTypes: Map<LocalId, TypeId>;
  /** The locals declared in this scope, in declaration order. */
  readonly declaredLocals: LocalId[];
  /**
   * Deferred expressions registered by `defer` in this scope (Spec
   * §7.4), in source order. Every scope-exit path lowers them inline,
   * immediately before the scope's `Drop` chain, in LIFO order.
   */
  readonly deferredExprs: Expr[];
  /** Loop-context: the continue-target block ID (or `null` if not in a loop). */
  readonly continueTarget: BlockId | null;
  /** Loop-context: the break-target block ID (or `null` if not in a loop). */
  readonly breakTarget: BlockId | null;
  /** Loop-context: the label name (or `null` if anonymous). */
  readonly label: string | null;
  /**
   * Loop-context: local that receives `break value` (Spec §7.3).
   * `null` when the loop is not an expression that yields a value.
   */
  readonly breakValueLocal: LocalId | null;
  /**
   * Nested value declarations (`const` / `static` Declaration
   * statements inside a function body, Spec §6.3 / §18 `Statement ::=
   * Declaration | …`) bound in this scope, keyed by source name.
   * References to these names inline the declaration's initializer at
   * every usage site (Spec §6.3: "const has no runtime storage … it
   * behaves as if it is inlined at every usage site").
   */
  readonly valueDecls: Map<string, Decl>;
}

/**
 * Construct a `CfgScope`.
 *
 * @param parent         - The enclosing scope, or `null` for the root.
 * @param continueTarget - The continue-target block ID (or `null`).
 * @param breakTarget    - The break-target block ID (or `null`).
 * @param label          - The loop label, or `null`.
 * @param breakValueLocal - Local that receives `break value`, or `null`.
 * @returns A new `CfgScope`.
 */
function makeCfgScope(
  parent: CfgScope | null,
  continueTarget: BlockId | null,
  breakTarget: BlockId | null,
  label: string | null,
  breakValueLocal: LocalId | null = null,
): CfgScope {
  return {
    parent,
    bindings: new Map(),
    flowTypes: new Map(),
    declaredLocals: [],
    deferredExprs: [],
    continueTarget,
    breakTarget,
    label,
    breakValueLocal,
    valueDecls: new Map(),
  };
}

/**
 * A borrow-site record: where in the CFG a `Borrow` instruction was
 * emitted, used by the {@link BorrowChecker} to issue loans with proper
 * source spans.
 */
export interface BorrowSite {
  /** The block where the borrow was issued. */
  readonly blockId: BlockId;
  /** The instruction index within the block. */
  readonly instrIdx: number;
  /** The borrowed place. */
  readonly place: Place;
  /** The loan mode (`"Shared"` for `ref`, `"Unique"` for `mut`). */
  readonly mode: "Shared" | "Unique";
  /** The source span of the borrowing expression. */
  readonly span: SourceSpan;
  /**
   * The destination local of the `Borrow` instruction — i.e. the
   * reference local that carries the issued loan. When this local is
   * dropped or moved, the loan is killed. Pass `null` only for
   * compiler-synthesized loans with no originating `Borrow` dest.
   */
  readonly holdingLocal: LocalId | null;
  /**
   * `true` when this borrow creates (or reborrows through) the loop's
   * iteration-yield reference — the `for ref`/`for mut` binding's loan
   * into the iterable (Spec §7.3.3 streaming-iterator region boundary).
   * Ordinary borrows of owned locals inside a loop body are NOT
   * iteration-scoped: their escape discipline is the same as anywhere
   * else (call-boundary trust, return/escape checks).
   */
  readonly loopScoped: boolean;
}

/**
 * A single captured variable recorded for a closure site
 * (Master Plan §17.7).
 *
 * Per the spec, `ref`/`mut` captures store a pointer to the captured
 * value in the env struct (byReference = `true`); `move fun` captures
 * store the value directly (byReference = `false`).
 */
export interface ClosureCaptureMetadata {
  /** The captured variable's source name. */
  readonly name: string;
  /**
   * The enclosing-function local holding the capture's borrow temp.
   *
   * For `ref`/`mut` captures this is a `Ref<T>` local created by an
   * emitted `Borrow` instruction; for `move fun` captures this is a
   * `T` local holding the moved value. The C codegen lowers this
   * local's `Place` to the env-struct field initializer expression
   * (e.g. `&_l_outer_counter` for a ref capture or `_l_outer_value`
   * for a move capture).
   */
  readonly captureLocalId: LocalId;
  /** The captured variable's `TypeId`. */
  readonly typeId: TypeId;
  /**
   * Whether the env struct stores a pointer to the captured value
   * (`true` for `ref`/`mut` captures per §17.7) or the captured
   * value itself (`true` for `move fun` captures).
   */
  readonly byReference: boolean;
  /**
   * The capture's borrow mode (Spec §9.7.6): `"Unique"` when the
   * variable is written inside the closure/async body (assignment
   * targets), `"Shared"` for read-only captures. For `byReference:
   * false` (move) captures the mode records the same classification
   * but no borrow is emitted. Async-borrow checking (§12.6) consults
   * this mode: a task-internal unique loan over a `Shared`-captured
   * place held across a suspension races the parent's concurrent
   * execution, while a `Unique`-captured place is exclusively locked
   * away from the parent for the task's lifetime.
   */
  readonly mode: "Shared" | "Unique";
}

/**
 * A single closure site recorded by the CfgBuilder for downstream C
 * codegen (Master Plan §17.7).
 *
 * The CfgBuilder accumulates one of these per `lowerClosureExpr`
 * invocation. The C codegen consults the function's closure sites to
 * synthesize the env struct typedef + exec function definition for
 * each closure.
 */
export interface ClosureSiteMetadata {
  /** The per-function closure index (unique within the enclosing function). */
  readonly closureIndex: number;
  /**
   * The enclosing-function local that holds the closure value (the
   * placeholder `Const Null` Assign's destination). The C codegen
   * replaces the placeholder with the proper closure struct literal
   * at this local's Assign site.
   */
  readonly closureLocalId: LocalId;
  /** The captured variables, in declaration order. */
  readonly captures: readonly ClosureCaptureMetadata[];
  /** The closure's parameter `TypeId`s, in declaration order. */
  readonly paramTypeIds: readonly TypeId[];
  /** The closure's declared return `TypeId`. */
  readonly returnTypeId: TypeId;
  /**
   * The closure's declared `raises` `TypeId`s (empty for non-raising
   * closures). When non-empty, the exec function's effective return
   * type is the Result struct `Result<T, E>` (not the bare `T`), and
   * the closure body's `Return` instruction yields the `._ok` field
   * of the Result.
   */
  readonly raisesTypeIds: readonly TypeId[];
  /** Whether the closure uses `move fun` capture semantics. */
  readonly moveCapture: boolean;
  /** The source span of the `Closure` expression. */
  readonly span: SourceSpan;
  /**
   * The lowered MIR body for the closure's exec function.
   *
   * The closure body's locals include one synthetic env-mapped local
   * per capture (typed `T` and bound to `_c->_cap_<name>`) plus one
   * local per closure parameter (typed as declared, named after the
   * parameter). The C codegen lowers this MirBody to the body of the
   * static exec function, prefixed with the env-pointer cast
   * `_closure_env_<index>_t* _c = (_closure_env_<index>_t*)_env;`.
   */
  readonly bodyMir: MirBody;
  /**
   * The nested builder's §5.2 analysis provider bundle: the
   * borrow check's nested RegionGraph walk answers drop-glue and
   * place-type queries against THIS body's locals through these.
   */
  readonly analysisProviders: MoveAnalysisTypeProviders;
  /**
   * The nested body's borrow sites (Master Plan §14.2): every `Borrow`
   * the nested CfgBuilder emitted while lowering the closure body.
   * The borrow checker issues loans for these and runs the RegionGraph
   * dataflow over {@link bodyMir} so conflicts inside nested bodies are
   * enforced (§9.7.6 closure capture loans), not just the enclosing
   * frame's.
   */
  readonly borrowSites: readonly BorrowSite[];
  /** Closure sites recorded while lowering this closure's body (recursion). */
  readonly nestedClosureSites: readonly ClosureSiteMetadata[];
  /** Async-block sites recorded while lowering this closure's body (recursion). */
  readonly nestedAsyncBlockSites: readonly AsyncBlockSiteMetadata[];
  /** Spawn sites recorded while lowering this closure's body (recursion). */
  readonly nestedSpawnCaptureSites: readonly SpawnCaptureSiteMetadata[];
  /** Diagnostics the nested CfgBuilder emitted while lowering the body. */
  readonly diagnostics: readonly LoanDiagnostic[];
}

/**
 * Analysis callbacks for a closure restored from an AMU.
 *
 * Borrow checking already ran when the AMU was written. Codegen does
 * not call these.
 */
const AMU_CLOSURE_ANALYSIS: MoveAnalysisTypeProviders = {
  typeOfOperand: (): undefined => undefined,
  isCopyType: (): boolean => false,
  placeIsUnmanaged: (): boolean => false,
};

/**
 * Closure sites in the Section 5 trailer shape.
 *
 * TypeIds are still session ids; the AMU writer remaps them into the
 * function's type table.
 *
 * @param sites - Sites recorded by the CfgBuilder.
 * @returns Records ready to attach to a {@link MirFunction}.
 */
export function amuRecordsFromClosureSites(
  sites: readonly ClosureSiteMetadata[],
): AmuClosureRecord[] {
  return sites.map((site: ClosureSiteMetadata): AmuClosureRecord => ({
    closureIndex: site.closureIndex,
    closureLocalId: site.closureLocalId,
    moveCapture: site.moveCapture,
    paramTypeIds: site.paramTypeIds.map((tid: TypeId): number => tid),
    returnTypeId: site.returnTypeId,
    raisesTypeIds: site.raisesTypeIds.map((tid: TypeId): number => tid),
    captures: site.captures.map((cap: ClosureCaptureMetadata) => ({
      name: cap.name,
      captureLocalId: cap.captureLocalId,
      typeId: cap.typeId,
      byReference: cap.byReference,
      mode: cap.mode === "Unique" ? 1 : 0,
    })),
    body: site.bodyMir,
    nested: amuRecordsFromClosureSites(site.nestedClosureSites),
  }));
}

/**
 * Rebuild codegen closure metadata from a Section 5 trailer.
 *
 * @param records - Decoded closure records whose TypeIds are session ids.
 * @returns Sites the C codegen can substitute for placeholder nulls.
 */
export function closureSitesFromAmuRecords(
  records: readonly AmuClosureRecord[],
): ClosureSiteMetadata[] {
  return records.map((record: AmuClosureRecord): ClosureSiteMetadata => ({
    closureIndex: record.closureIndex,
    closureLocalId: makeLocalId(record.closureLocalId),
    captures: record.captures.map((cap) => ({
      name: cap.name,
      captureLocalId: makeLocalId(cap.captureLocalId),
      typeId: makeTypeId(cap.typeId),
      byReference: cap.byReference,
      mode: cap.mode === 1 ? "Unique" : "Shared",
    })),
    paramTypeIds: record.paramTypeIds.map((tid: number): TypeId => makeTypeId(tid)),
    returnTypeId: makeTypeId(record.returnTypeId),
    raisesTypeIds: record.raisesTypeIds.map((tid: number): TypeId => makeTypeId(tid)),
    moveCapture: record.moveCapture,
    span: SYNTHETIC_SPAN,
    bodyMir: record.body,
    analysisProviders: AMU_CLOSURE_ANALYSIS,
    borrowSites: [],
    nestedClosureSites: closureSitesFromAmuRecords(record.nested),
    nestedAsyncBlockSites: [],
    nestedSpawnCaptureSites: [],
    diagnostics: [],
  }));
}

/**
 * A single `async do` block recorded by the CfgBuilder for C codegen
 * (Master Plan §17.13).
 *
 * Analogous to {@link ClosureSiteMetadata}: the enclosing function
 * holds a placeholder `Assign Const Null` of the `Task[T]` type at
 * `taskLocalId`, and the nested {@link bodyMir} is the state-machine
 * body. Captures become constructor parameters of the generated
 * `_SM_<N>_t_construct` function.
 */
export interface AsyncBlockSiteMetadata {
  /** The per-function async-block index. */
  readonly asyncIndex: number;
  /**
   * Enclosing-function local that holds the placeholder `Const Null`
   * Assign. C codegen replaces it with a constructor call returning
   * `Task[T]`.
   */
  readonly taskLocalId: LocalId;
  /** Captured variables, in declaration order. */
  readonly captures: readonly ClosureCaptureMetadata[];
  /** Payload type `T` of the produced `Task[T]`. */
  readonly resultTypeId: TypeId;
  /** Interned `Task[T]` type of {@link taskLocalId}. */
  readonly taskTypeId: TypeId;
  /** Whether the block is `move async do`. */
  readonly moveCapture: boolean;
  /** Source span of the `async do` expression. */
  readonly span: SourceSpan;
  /** Nested MIR of the async block body. */
  readonly bodyMir: MirBody;
  /**
   * The nested builder's §5.2 analysis provider bundle, as
   * in {@link ClosureSiteMetadata.analysisProviders}.
   */
  readonly analysisProviders: MoveAnalysisTypeProviders;
  /**
   * The nested body's borrow sites (Master Plan §14.2/§14.8): every
   * `Borrow` the nested CfgBuilder emitted while lowering the async
   * body. The borrow checker issues loans for these, runs the
   * RegionGraph dataflow over {@link bodyMir}, and runs the async
   * yield check (§12.6 E0710) against the capture env locals.
   */
  readonly borrowSites: readonly BorrowSite[];
  /** Closure sites recorded while lowering this async body (recursion). */
  readonly nestedClosureSites: readonly ClosureSiteMetadata[];
  /** Async-block sites recorded while lowering this async body (recursion). */
  readonly nestedAsyncBlockSites: readonly AsyncBlockSiteMetadata[];
  /** Spawn sites recorded while lowering this async body (recursion). */
  readonly nestedSpawnCaptureSites: readonly SpawnCaptureSiteMetadata[];
  /**
   * Per capture, the nested body's env-mapped local id (the local the
   * async body's instructions use to access the captured variable),
   * parallel to {@link captures}. The async-borrow check treats these
   * locals as the parent-context places for the §12.6 E0710 yield
   * check when the capture is by-reference with `Shared` mode.
   */
  readonly captureEnvLocals: readonly LocalId[];
  /** Diagnostics the nested CfgBuilder emitted while lowering the body. */
  readonly diagnostics: readonly LoanDiagnostic[];
}

/**
 * One by-reference capture crossing a `spawn` boundary (Spec §12.2):
 * the borrowed parent place, the borrow mode, and the reference type
 * of the borrow temp that flows into the spawned task's environment
 * (Master Plan §14.8 item 4 consumes the mode + reference type for the
 * Share thread-safety gate).
 */
export interface SpawnCaptureRecord {
  /** The borrowed parent place. */
  readonly place: import("../mir/MirNodes").Place;
  /** The capture-borrow mode ("Shared" | "Unique"). */
  readonly mode: "Shared" | "Unique";
  /** The `Ref[T]`/`Ptr[T]` type of the borrow temp crossing the boundary. */
  readonly refTypeId: import("../common/Types").TypeId;
}

/**
 * A single `spawn` expression's capture record (Spec §12.2 / Master
 * Plan §14.8 item 2).
 *
 * While lowering a `spawn` operand, every `Borrow` emitted (the async
 * call's receiver/reference-argument borrows, an `async do` block's
 * capture borrows) captures parent-frame storage into the spawned
 * task. The borrow checker issues one spawn-pinned boundary loan per
 * captured place, held by the `Task[T]` join-handle local, so the
 * task's `depends` constraint is materialized in the parent's Region
 * Graph: the captured variables cannot be overwritten, moved, or
 * dropped while the task is live (Spec §12.2 lexical containment,
 * §12.6 #3).
 */
export interface SpawnCaptureSiteMetadata {
  /** The enclosing-function local holding the `Task[T]` handle. */
  readonly taskLocalId: LocalId;
  /** The block/instruction index of the spawn intrinsic `Call`. */
  readonly callBlockId: number;
  readonly callInstrIdx: number;
  /** Each captured place with its capture-borrow mode + reference type. */
  readonly captures: readonly SpawnCaptureRecord[];
  /**
   * Owned (by-value) capture types crossing the boundary: the linked
   * async-block/closure site's `byReference: false` captures when the
   * spawn operand is that site's value (move spawns). Empty when every
   * capture crosses by reference (the borrow records above) or when the
   * operand is an async call whose frame receives its parameters
   * through the constructor call's own argument lowering.
   */
  readonly transferredOwnedTypeIds: readonly TypeId[];
  /** Source span of the `spawn` expression. */
  readonly span: SourceSpan;
}

/**
 * The result of lowering a nested body (closure exec function or async
 * block poll body) via a nested {@link CfgBuilder}: the nested MIR
 * itself plus the borrow-analysis inputs the borrow checker needs to
 * run the loan machinery over the nested body (Master Plan §14.2,
 * §14.8) — the nested borrow sites, any recursively nested sites, and
 * (async blocks) the per-capture env-mapped locals.
 */
export interface NestedBodyLowering {
  /** The nested body's MIR. */
  readonly bodyMir: MirBody;
  /** The nested body's §5.2 analysis provider bundle. */
  readonly analysisProviders: MoveAnalysisTypeProviders;
  /** The nested body's borrow sites. */
  readonly borrowSites: readonly BorrowSite[];
  /** Closure sites recorded inside the nested body. */
  readonly closureSites: readonly ClosureSiteMetadata[];
  /** Async-block sites recorded inside the nested body. */
  readonly asyncBlockSites: readonly AsyncBlockSiteMetadata[];
  /** Spawn sites recorded inside the nested body (§12.2 / §14.8 item 4). */
  readonly spawnCaptureSites: readonly SpawnCaptureSiteMetadata[];
  /** Per-capture env-mapped locals (async bodies; empty for closures). */
  readonly captureEnvLocals: readonly LocalId[];
  /** Diagnostics the nested builder emitted while lowering. */
  readonly diagnostics: readonly LoanDiagnostic[];
}

/**
 * Sanitize an arbitrary string into a valid C identifier suffix.
 *
 * Used to mangle capture names into env-struct field names
 * (`_cap_<sanitized>`). Mirrors the C codegen's `sanitizeCIdent`
 * helper; duplicated here to avoid the phase-8 → phase-10
 * cross-module dependency.
 *
 * @param name - The raw name (e.g. a captured variable's source name).
 * @returns A non-empty string that is a valid C identifier suffix
 *          (alphanumeric + underscore, leading non-digit).
 */
function sanitizeCaptureIdent(name: string): string {
  if (name.length === 0) {
    return "_";
  }
  let out: string = "";
  for (let i: number = 0; i < name.length; i += 1) {
    const c: string = name.charAt(i);
    if ((c >= "A" && c <= "Z") || (c >= "a" && c <= "z") || (c >= "0" && c <= "9") || c === "_") {
      out += c;
    } else {
      out += "_";
    }
  }
  const first: string = out.charAt(0);
  if (!((first >= "A" && first <= "Z") || (first >= "a" && first <= "z") || first === "_")) {
    out = `_${out}`;
  }
  return out;
}

/**
 * Re-export the {@link sanitizeCaptureIdent} helper so the C codegen
 * can mangle capture names identically when emitting env-struct field
 * names.
 */
export const ClosureCaptureSanitizer: (name: string) => string = sanitizeCaptureIdent;

/**
 * UTF-8 encode a `Text` literal's characters for structural pattern
 * comparison (Spec §3: string literals are UTF-8 encoded; Spec §7.9:
 * `Text` compares via structural value equality).
 */
const patternTextEncoder: TextEncoder = new TextEncoder();

/**
 * UTF-8 encode a string literal into the byte sequence its `Text`
 * value holds at runtime.
 *
 * @param value - The literal's characters.
 * @returns The UTF-8 bytes of the literal.
 */
function patternUtf8Encode(value: string): Uint8Array {
  return patternTextEncoder.encode(value);
}

/**
 * Determine whether an `Opaque` TypeRepr is one of the two built-in
 * fat-pointer types (`Text` / `Bytes`), which share the `Span[U8]`
 * layout (`{ data_ptr, len }`) per Spec §4.1.
 *
 * Mirrors the C codegen's `lookupFieldNameByIndex` Text/Bytes special
 * case so MIR lowering and C emission agree on the projection shape.
 *
 * @param repr      - The TypeRepr to inspect (must be `Opaque`).
 * @param defTable  - The definition table for DefId → name lookup.
 * @returns `true` when the repr is the `Text` or `Bytes` builtin.
 */
function isTextOrBytesOpaqueRepr(
  repr: TypeRepr & { readonly kind: "Opaque" },
  defTable: DefTable,
): boolean {
  const entry: SymbolEntry | undefined = defTable.lookup(repr.defId);
  return entry !== undefined && (entry.name === "Text" || entry.name === "Bytes");
}

/**
 * The CfgBuilder: lowers a typechecked AST function body into MIR.
 *
 * Constructed once per function. The {@link build} method performs the
 * lowering and returns a {@link MirBody}.
 */
export class CfgBuilder {
  /** The function declaration (or `null` if building an expression). */
  private readonly decl: FunDecl | null;
  /** The type interner. */
  private readonly interner: TypeInterner;
  /** The signature checker (for resolving callee types). */
  private readonly signatureChecker: SignatureChecker;
  /** The reserved DefId of the `await` intrinsic (resolved once at construction). */
  private readonly awaitIntrinsicDefId: DefId | null;
  /** The reserved DefId of the `spawn` intrinsic (resolved once at construction). */
  private readonly spawnIntrinsicDefId: DefId | null;
  /** The enclosing module scope (for resolving paths to DefIds). */
  private readonly moduleScope: Scope;
  /**
   * The enclosing module's `extendStaticMethods` map. Used by
   * `extractCalleeDefId` to resolve qualified static-method calls of
   * the form `TypeName.method()` (e.g. `FormatOptions.default()`).
   */
  private readonly extendStaticMethods: ReadonlyMap<string, DefId>;
  /**
   * The enclosing module's `extendInstanceMethods` map. Used by
   * `lowerMethodCallExpr` to resolve Tier 1 inherent-method calls of
   * the form `recv.method(args...)` (Spec §8.4 Tier 1) where the
   * method is declared in an
   * `extend Type do view fun method(self, ...) end` block (Spec §8.5)
   * or a `conform Type to I do fun method(self, ...) end` block
   * (Spec §6.10). Keyed by `${typeDefId}::${methodName}` to allow
   * multiple types to each define an instance method of the same
   * name. Defaults to an empty map when not provided (e.g. for
   * tests that bypass main.ts).
   */
  private readonly extendInstanceMethods: ReadonlyMap<string, DefId>;
  /**
   * Global ConformanceEnv witnesses for Spec §8.4 Tier 1.5 resolution
   * (`extend Iface` methods available on types that conform to `Iface`).
   */
  private readonly conformanceWitnesses: readonly import("../phase4_resolve/ConformanceEnv").WitnessEntry[];
  /**
   * A resolver for cross-module static-method calls of the form
   * `PackageName.TypeName.method` (e.g. `core.MutBypass.new(false)`).
   * Used by `extractCalleeDefId` when the path has 3+ segments and
   * the leading segment is a package name (not a local type).
   */
  private readonly crossModuleStaticMethodResolver: CrossModuleStaticMethodResolver;
  /**
   * Quote-to-MIR compiler. CfgBuilder's `Quote` arm
   * delegates here with no quote-specific side-table state.
   */
  private readonly quoteExpander: QuoteExpander;
  /**
   * Phase 7 typed-body facts (expression TypeIds, expected types, resolved
   * callees). Consumed instead of re-guessing semantics from raw AST
   *.
   */
  private readonly typedBody: TypedBody | null;
  /**
   * While non-null, module-level Path lookups also consult this scope
   * (macro expansion origin module) after the caller's {@link moduleScope}.
   * Spec §11.7 declaration-site resolution for quote-synthesized
   * identifiers; set when TypedBody carries expansion provenance (Phase 6).
   */
  private expansionOriginScope: Scope | null;
  /**
   * Per-`PathSegment.originModuleId` callee resolver (Spec §11.7 / §12.3.1).
   * When a path segment carries `originModuleId` and the name cannot be
   * resolved in the current module's scope, this callback resolves the
   * name against the origin module's scope. This is the Phase 8 analogue
   * of `BodyChecker.originModuleNameResolver` and ensures MIR lowering
   * resolves quote-synthesized callees (e.g. `stdout` from `std`) that
   * are not imported in the consuming module.
   */
  private readonly originModuleCalleeResolver: OriginModuleCalleeResolver;
  /**
   * Side-map recording every `Type::info()` call site resolved by
   * {@link extractCalleeDefId} as a synthesized TypeInfo accessor
   * (Spec §17.3). The key is the MIR Call instruction's callee DefId
   * (which is the TYPE's DefId, not a function DefId); the value is
   * the type's DefId (identical to the key, but stored explicitly so
   * downstream phases — the CExprLowering codegen in particular — can
   * distinguish a synthesized TypeInfo accessor call from a regular
   * function call without re-deriving the detection logic).
   *
   * The codegen consults this map in `lowerCall` to emit a call to the
   * synthesized `<mangled>__type_info()` function instead of trying to
   * resolve a function-symbol name (which doesn't exist for the type's
   * DefId).
   */
  private readonly typeInfoAccessorCalls: Set<DefId>;
  /** The current unwind block ID (for handle expression lowering). */
  private currentUnwindBlockId: number | null = null;
  /** The function's DefId. */
  private readonly defId: DefId | null;
  /** The expected return type of the function if resolved. */
  private expectedReturnTypeId: TypeId | undefined;
  /** The local declarations. */
  private readonly locals: LocalDecl[];
  /** The per-block instruction accumulators (indexed by block id). */
  private readonly blockInstrs: MirInstr[][];
  /** The finalized control-flow blocks (set by `finalize`). */
  private finalizedBlocks: BasicBlock[];
  /**
   * `defer` side blocks recorded for the body being lowered (Master
   * Plan §17.9 + §17.14). Populated by {@link lowerDefer} — async
   * sites (§17.14) and sync sites with completion-flag locals (§17.9);
   * stamped onto the finalized `MirBody.deferSites` so the C emitter
   * can register the deferred statements with the panic-unwind
   * machinery and execute them on the DONE / CANCEL exits and, for
   * sync bodies, in the §17.9 cleanup block.
   */
  private readonly deferSites: DeferSite[] = [];
  /**
   * Completion-flag local per synchronous `defer` statement, keyed by
   * the deferred expression object identity (Master Plan §17.9). Used
   * by {@link emitDeferredExprsForScope} to mark each inline execution
   * complete so the §17.9 cleanup block never re-runs a defer that a
   * normal exit path already executed.
   */
  private readonly deferFlagByExpr: Map<Expr, LocalId> = new Map();
  /** The current block's id. */
  private currentBlockId: number;
  /** The instructions accumulated in the current block. */
  private currentInstrs: MirInstr[];
  /** The current scope frame. */
  private currentScope: CfgScope;
  /** The next local id to allocate. */
  private nextLocalId: number;
  /** The next block id to allocate. */
  private nextBlockId: number;
  /** The parameter count (excludes the return slot). */
  private readonly argCount: number;
  /** The borrow sites recorded during lowering. */
  private readonly borrowSites: BorrowSite[] = [];
  /** Diagnostics accumulated during MIR construction (e.g. fatal unexpanded quote/unquote nodes). */
  private readonly diagnostics: LoanDiagnostic[] = [];
  /** The number of `Drop` instructions emitted. */
  private dropCount: number;
  /** The number of `Suspend` instructions emitted (await points). */
  private suspendCount: number;
  /** The nesting depth of active `with cancel_shield()` blocks (Spec §12.3). */
  private cancelShieldDepth: number;
  /** The number of `Move` instructions emitted. */
  private moveCount: number;
  /** The number of `Copy` instructions emitted. */
  private copyInstrEmittedCount: number;
  /** The number of `Call` instructions emitted. */
  private callCount: number;
  /** The number of `Branch` instructions emitted. */
  private branchCount: number;
  /** The source span of the AST statement/expression currently being lowered. */
  private currentSpan: SourceSpan;
  /**
   * Side-channel set by {@link extractCalleeDefId} when a multi-segment
   * path call resolves to a Tier 1 inherent / interface instance method
   * (Spec §8.4 Tier 1–2, §8.5) — e.g. `msg.as_slice()` or
   * `self.writer.write(buf)`. When non-null, {@link lowerCallExpr}
   * prepends a borrow of this place to the argument list so the C
   * function receives `self` as its first parameter.
   *
   * The place may carry field/deref projections (so `self.writer.write`
   * borrows the `writer` field, not the bare `self` local).
   *
   * Reset to `null` at the start of every `lowerCallExpr` invocation
   * to prevent state leakage between calls.
   */
  private pendingInstanceReceiver: Place | null;
  /**
   * Side-channel flag set by {@link extractCalleeDefId} when a 3-segment
   * path call resolves to an instance method on an enum variant value
   * (e.g. `MemoryOrder.acquire.to_i32()`). When non-null,
   * {@link lowerCallExpr} synthesizes a receiver operand by lowering
   * the path's first two segments (the enum variant constructor) and
   * prepends it to the argument list.
   *
   * The stored `Path` contains the first two segments of the original
   * callee path (e.g. `MemoryOrder.acquire`), which the receiver-
   * lowering logic treats as a value expression.
   *
   * Reset to `null` at the start of every `lowerCallExpr` invocation
   * to prevent state leakage between calls.
   */
  private pendingEnumVariantReceiverPath: Path | null;
  /**
   * Memoized synthetic locals aliasing top-level `var static` globals
   * (Spec §17.18), keyed by `"__static_alias_${defId}"`. Each entry
   * maps a `static`'s DefId to the single alias local created for it
   * in the current function, so repeated assignments to the same
   * `static` reuse one local (and the C codegen emits one symbol
   * reference, not one per assignment site). The alias local carries
   * {@link LocalDecl.globalDefId} so the C codegen lowers it to the
   * raw mangled global symbol.
   */
  private readonly staticAliasCache: Map<string, LocalId> = new Map();

  /**
   * Per-function closure-site metadata accumulated by
   * {@link lowerClosureExpr} (Master Plan §17.7).
   *
   * Each entry records the closure's enclosing-function local that
   * holds the placeholder `Const Null` Assign, plus the captures /
   * parameter types / return type / body AST needed by the C
   * codegen to synthesize the env struct and exec function.
   */
  private readonly closureSites: ClosureSiteMetadata[] = [];

  /**
   * The next per-function closure index. Incremented for each
   * `lowerClosureExpr` invocation so that each closure in a function
   * receives a unique index (used to mangle env struct / exec function
   * / closure struct names).
   */
  private nextClosureIndex: number = 0;

  /**
   * Per-function `async do` sites accumulated by
   * {@link lowerAsyncBlockExpr} (Master Plan §17.13).
   */
  private readonly asyncBlockSites: AsyncBlockSiteMetadata[] = [];
  /** Spawn-capture sites (Spec §12.2): one per `spawn` expression. */
  private readonly spawnCaptureSites: SpawnCaptureSiteMetadata[] = [];
  /**
   * While non-null, every `emitBorrow` records the borrowed place here
   * (the spawn-operand capture collector). `lowerSpawnExpr` arms and
   * disarms it around the operand lowering; save/restore nesting keeps
   * a nested `spawn`'s captures out of the outer task's depends set.
   */
  private spawnCaptureCollector:
    | {
        place: import("../mir/MirNodes").Place;
        mode: "Shared" | "Unique";
        refTypeId: import("../common/Types").TypeId;
      }[]
    | null = null;

  /**
   * Armed only while lowering the `for ref`/`for mut` iteration-yield
   * binding's `Borrow` (Spec §7.3.3): that single loan is the
   * loop-iteration region boundary the borrow checker enforces
   * (`loopScoped`). Borrows of ordinary owned locals inside a loop
   * body — auto-refs for Display receivers, user `ref` expressions —
   * are not iteration-scoped and lower with this flag clear.
   */
  private loweringIterationYieldBorrow: boolean = false;

  /**
   * The next per-function async-block index.
   */
  private nextAsyncBlockIndex: number = 0;

  /**
   * Construct a `CfgBuilder`.
   *
   * @param decl                  - The function declaration.
   * @param interner              - The type interner.
   * @param signatureChecker               - The signature checker.
   * @param moduleScope                    - The enclosing module's top-level scope.
   * @param extendStaticMethods            - The enclosing module's
   *                                         `extendStaticMethods` map for resolving
   *                                         qualified static-method calls of the
   *                                         form `TypeName.method()`.
   * @param crossModuleStaticMethodResolver - Resolves `pkg.Type.method`
   *                                         calls (e.g. `core.MutBypass.new`)
   *                                         to their method DefId. Defaults to
   *                                         {@link nullCrossModuleStaticMethodResolver}
   *                                         when not needed.
   * @param extendInstanceMethods           - The enclosing module's
   *                                         `extendInstanceMethods` map for
   *                                         resolving Tier 1 inherent-method
   *                                         calls of the form
   *                                         `recv.method(args...)` (Spec §8.4
   *                                         Tier 1, §8.5). Defaults to an
   *                                         empty map when not provided.
   * @param defId                           - Enclosing function DefId.
   * @param conformanceWitnesses            - Global conformance witnesses.
   * @param typedBody                       - Phase 7 typed-body facts.
   */
  public constructor(
    decl: FunDecl | null,
    interner: TypeInterner,
    signatureChecker: SignatureChecker,
    moduleScope: Scope,
    extendStaticMethods: ReadonlyMap<string, DefId>,
    crossModuleStaticMethodResolver: CrossModuleStaticMethodResolver = nullCrossModuleStaticMethodResolver(),
    extendInstanceMethods: ReadonlyMap<string, DefId> = new Map<string, DefId>(),
    defId: DefId | null = null,
    conformanceWitnesses: readonly import("../phase4_resolve/ConformanceEnv").WitnessEntry[] = [],
    typedBody: TypedBody | null = null,
    originModuleCalleeResolver: OriginModuleCalleeResolver = nullOriginModuleCalleeResolver(),
  ) {
    this.decl = decl;
    this.interner = interner;
    this.signatureChecker = signatureChecker;
    this.awaitIntrinsicDefId = builtinDefIdByName("await");
    this.spawnIntrinsicDefId = builtinDefIdByName("spawn");
    this.moduleScope = moduleScope;
    this.extendStaticMethods = extendStaticMethods;
    this.crossModuleStaticMethodResolver = crossModuleStaticMethodResolver;
    this.extendInstanceMethods = extendInstanceMethods;
    this.defId = defId;
    this.conformanceWitnesses = conformanceWitnesses;
    this.typedBody = typedBody;
    // Arena callbacks are unused during MIR emission; MetaVm owns real
    // arena allocation when executing constructor MIR (Phase 5).
    this.quoteExpander = new QuoteExpander(
      (
        _payload: unknown,
        _hygieneId: typeof UNTAGGED_HYGIENE_ID,
        _origin: unknown,
      ): AstHandleId => {
        void _payload;
        void _hygieneId;
        void _origin;
        return 0 as AstHandleId;
      },
      (_id: AstHandleId) => {
        void _id;
        return notFound<{ readonly payload: unknown }>();
      },
    );
    this.expansionOriginScope = null;
    this.originModuleCalleeResolver = originModuleCalleeResolver;
    this.expectedReturnTypeId = undefined;
    if (defId !== null) {
      const sig = this.signatureChecker.signatureOf(defId);
      if (sig.returnType !== null) {
        this.expectedReturnTypeId = this.interner.intern(sig.returnType);
      }
    }
    this.typeInfoAccessorCalls = new Set<DefId>();
    this.locals = [];
    this.blockInstrs = [];
    this.finalizedBlocks = [];
    this.currentBlockId = 0;
    this.currentInstrs = [];
    this.currentScope = makeCfgScope(null, null, null, null);
    this.nextLocalId = 0;
    this.nextBlockId = 0;
    this.dropCount = 0;
    this.suspendCount = 0;
    this.cancelShieldDepth = 0;
    this.moveCount = 0;
    this.copyInstrEmittedCount = 0;
    this.callCount = 0;
    this.branchCount = 0;
    this.currentSpan = SYNTHETIC_SPAN;
    this.pendingInstanceReceiver = null;
    this.pendingEnumVariantReceiverPath = null;
    // Local 0 is the return slot.  It must carry the declared result
    // type: downstream MIR consumers use this declaration when a return
    // value is materialized through the slot.
    const returnLocal: LocalDecl = {
      id: makeLocalId(0),
      type: this.expectedReturnTypeId ?? this.interner.intern(voidType()),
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
        const paramType: TypeId = this.resolveParamType(param, i);
        this.locals.push({
          id: localId,
          type: paramType,
          mutable: param.kind === "Regular" ? !param.const : false,
          span: param.span,
        });
        // Bind the parameter's name to its local id.
        if (param.kind === "Regular" && param.name.kind === "Name") {
          this.currentScope.bindings.set(param.name.name, localId);
          this.currentScope.declaredLocals.push(localId);
        }
        // Spec §11 / §12.3.1: `type T` parameters (TypeParam) are passed
        // as TypeHandle MetaValues at ctfe_eval call sites. Bind the
        // parameter's name in the value scope so that quote-body unquotes
        // like `#{T}` (which lower via `lowerExpr`) can reference the
        // local holding the TypeHandle. Without this binding,
        // `lowerExpr(Path("T"))` fails to resolve and `#{T}` in
        // `conform #{T} to Display` silently produces ErrorType, causing
        // meta-generated conform declarations (e.g. from
        // `impl_display_primitive`) to be registered with `targetDefId =
        // null` and dropped from codegen entirely.
        if (param.kind === "TypeParam" && param.name.kind === "Name") {
          this.currentScope.bindings.set(param.name.name, localId);
          this.currentScope.declaredLocals.push(localId);
        }
      }
    } else {
      this.argCount = 0;
    }
    // Allocate the entry block.
    this.currentBlockId = this.allocBlockId();
  }

  /**
   * Resolve a parameter's AST type to a canonical `TypeId`.
   *
   * When the enclosing function's {@link defId} is known, prefer the
   * Phase 5 signature's already-resolved parameter type. That path
   * correctly substitutes path generics such as `Span[Byte]` →
   * `Span[U8]`. Falling back to {@link resolveTypeNode} alone used to
   * drop path generics, typing `buf: mut Span[Byte]` as
   * `Ref[Span[TypeVar]]`, which C laid out as `void** data_ptr` and made
   * `buf[i]` read pointer-sized words instead of bytes — so a byte-buffer
   * parameter would read garbage and every downstream parse of the
   * buffer would see corrupted element values.
   *
   * @param param - The parameter.
   * @param paramIndex - The 0-based index of this parameter in the
   *                     function's parameter list.
   * @returns The parameter's `TypeId` (or `Error` if unresolvable).
   */
  private resolveParamType(param: Param, paramIndex: number): TypeId {
    if (param.kind !== "Regular") {
      return this.interner.intern(voidType());
    }
    if (this.defId !== null) {
      const sig: Signature = this.signatureChecker.signatureOf(this.defId);
      if (paramIndex >= 0 && paramIndex < sig.params.length) {
        return this.interner.intern(sig.params[paramIndex]!.ty);
      }
    }
    return this.resolveTypeNode(param.ty);
  }

  /**
   * Resolve a `TypeNode` AST to a canonical `TypeId` via the signature
   * checker's lookup tables. Falls back to `Error` if the type cannot
   * be resolved.
   * NOTE: This is the CfgBuilder-local resolver. It handles `Path`
   * (single-segment, no generic args), empty `Tuple`,
   * and `Array`. A more complete delegation to
   * {@link resolveTypeNodeWithScope} was attempted but exposed many
   * latent codegen bugs (struct-to-pointer casts, Range-as-Index
   * issues, etc.) that were masked by the void* fallback. The
   * delegation is deferred until those codegen issues are resolved.
   * @param node - The type-node AST.
   * @returns The resolved `TypeId`.
   */
  private resolveTypeNode(node: TypeNode): TypeId {
    // Use the signature checker's signatureOf to resolve type names
    // against the module scope. This delegates to the same resolution
    // logic Phase 5 uses for signatures.
    if (node.kind === "Path") {
      const lastSegment: PathSegment =
        node.path.segments.length > 0
          ? node.path.segments[node.path.segments.length - 1]!
          : { name: "_", generics: [], span: node.span };
      const name: string = lastSegment.name;
      // Resolve explicit path generic args (e.g. the `Byte` in
      // `Span[Byte]`). Mirrors SignatureCheck.resolvePathTypeRepr.
      const typeArgs: TypeId[] = [];
      for (const g of lastSegment.generics) {
        if (g.kind === "Type") {
          typeArgs.push(this.resolveTypeNode(g.ty));
        } else {
          typeArgs.push(this.interner.intern(errorType()));
        }
      }
      // Check if it's `Self` — Spec §6.9: implementing type. For
      // `extend Iface` default methods, Phase 5 binds `Self` as a
      // TypeVar generic param (`where Self: Iface`) so Phase 9 can
      // `monomorphize(DefId, Substs)` (Master Plan §15.4). Prefer that
      // TypeVar over forcing the interface Opaque. For extend on
      // concrete types, resolve to the target's selfType as before.
      if (name === "Self") {
        if (this.defId !== null) {
          const funSig: Signature = this.signatureChecker.signatureOf(this.defId);
          for (const gp of funSig.genericParams) {
            const gpEntry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(gp);
            if (gpEntry !== undefined && gpEntry.name === "Self") {
              return this.interner.intern({ kind: "TypeVar", id: gp });
            }
          }
          const targetDefId: DefId | undefined = this.signatureChecker.extendMethodToTypeMap.get(
            this.defId,
          );
          if (targetDefId !== undefined) {
            const sig: Signature = this.signatureChecker.signatureOf(targetDefId);
            if (sig.kind !== "interface") {
              return this.interner.intern(sig.selfType);
            }
          }
        }
        const declName: string | null =
          this.decl !== null && this.decl.name.kind === "Name" ? this.decl.name.name : null;
        if (declName !== null) {
          const nameBinding = this.lookupModuleScope("value", declName);
          if (nameBinding.ok) {
            const targetDefId: DefId | undefined = this.signatureChecker.extendMethodToTypeMap.get(
              nameBinding.value.defId,
            );
            if (targetDefId !== undefined) {
              const sig: Signature = this.signatureChecker.signatureOf(targetDefId);
              if (sig.kind !== "interface") {
                return this.interner.intern(sig.selfType);
              }
            }
          }
        }
      }
      // Generic type parameters of the enclosing function (e.g. `T` in
      // `sum_range[T]`). These intern as `TypeVar` so Phase 9
      // `monomorphize` can instantiate them (Master Plan §15.4). An
      // `Error` here is copied into specialized MIR and reaches C as
      // `F0906`.
      if (this.defId !== null) {
        const funSig: Signature = this.signatureChecker.signatureOf(this.defId);
        for (const gp of funSig.genericParams) {
          const gpEntry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(gp);
          if (gpEntry !== undefined && gpEntry.name === name) {
            return this.interner.intern({ kind: "TypeVar", id: gp });
          }
        }
      }
      // Builtin intrinsics that require generic substitution / aliases
      // (Spec §4.1). Must run before the bare `signatureOf(builtin)`
      // path, which returns an unsubstituted `Span[TypeVar]` placeholder.
      if (name === "Byte") {
        return this.interner.intern(primType("U8"));
      }
      if (name === "Text" || name === "Bytes") {
        return this.interner.intern({
          kind: "Span",
          elem: this.interner.intern(primType("U8")),
        });
      }
      if (name === "Span") {
        const elem: TypeId = typeArgs.length > 0 ? typeArgs[0]! : this.interner.intern(errorType());
        return this.interner.intern({ kind: "Span", elem });
      }
      if (name === "Maybe") {
        const inner: TypeId =
          typeArgs.length > 0 ? typeArgs[0]! : this.interner.intern(errorType());
        return this.interner.intern({ kind: "Maybe", inner });
      }
      if (name === "Task") {
        const result: TypeId =
          typeArgs.length > 0 ? typeArgs[0]! : this.interner.intern(errorType());
        return this.makeTaskType(result);
      }
      if (name === "MutBypass") {
        const inner: TypeId =
          typeArgs.length > 0 ? typeArgs[0]! : this.interner.intern(errorType());
        return this.interner.intern({ kind: "MutBypass", inner });
      }
      const binding = this.lookupModuleScope("type", name);
      if (binding.ok) {
        const sig: Signature = this.signatureChecker.signatureOf(binding.value.defId);
        if (typeArgs.length > 0 && sig.genericParams.length > 0) {
          const substSelf: TypeRepr = this.signatureChecker.substituteTypeVars(
            sig.selfType,
            sig.genericParams,
            typeArgs,
          );
          return this.interner.intern(substSelf);
        }
        return this.interner.intern(sig.selfType);
      }
      // Check if it's a builtin primitive.
      const builtin = BUILTINS_BY_NAME.get(name);
      if (builtin !== undefined) {
        const sig: Signature = this.signatureChecker.signatureOf(builtin.defId);
        return this.interner.intern(sig.selfType);
      }
    }
    if (node.kind === "Tuple") {
      if (node.elems.length === 0) {
        return this.interner.intern(voidType());
      }
      const elemTypeIds: TypeId[] = node.elems.map((e: TypeNode): TypeId =>
        this.resolveTypeNode(e),
      );
      return this.interner.intern({
        kind: "Tuple",
        elems: elemTypeIds,
      });
    }
    // Array type `[T; N]`. Resolve the element type recursively and
    // extract the length from the AST's `length` expression (which
    // must be a compile-time integer literal for fixed-size arrays).
    // This is critical for `lowerForExpr`'s primitive-iterable
    // detection: without the correct Array type, the for-loop
    // lowering falls back to the synthetic const-true condition,
    // causing infinite loops at runtime.
    if (node.kind === "Array") {
      const elemTypeId: TypeId = this.resolveTypeNode(node.elem);
      // Extract the length. Per Spec §3.4, array lengths must be
      // compile-time integer literals. The parser represents them
      // as `IntLit` expressions.
      let length: bigint = 0n;
      if (node.length.kind === "IntLit") {
        length = node.length.value;
      }
      return this.interner.intern({
        kind: "Array",
        elem: elemTypeId,
        length,
      });
    }
    // Reference type `ref T` or `mut T` (the latter being shorthand
    // for `ref mut T`, per Spec §18 `PrefixType ::= ("ref" | "mut" |
    // "ptr" | "any") PrefixType`). Without this branch, `let r: mut
    // Node = ...` would fall through to `Error`, causing the local
    // to be allocated as `void*` in C and breaking all subsequent
    // field accesses on `r` (e.g. `r.value`, `r.left`) — the field
    // projections would lower to `NULL` instead of a Field
    // projection on a `Node_t*` base.
    if (node.kind === "Ref") {
      const innerTypeId: TypeId = this.resolveTypeNode(node.inner);
      return this.interner.intern({
        kind: "Ref",
        inner: innerTypeId,
        mutable: node.mutable,
      });
    }
    // Raw pointer type `ptr T` (Spec §18 `PrefixType ::= "ptr"
    // PrefixType`). Mirrors the `Ref` branch but produces a `Ptr`
    // type-repr, which the C codegen lowers to `T*` (an unchecked
    // raw pointer).
    if (node.kind === "Ptr") {
      const innerTypeId: TypeId = this.resolveTypeNode(node.inner);
      return this.interner.intern({
        kind: "Ptr",
        inner: innerTypeId,
      });
    }
    // Function type `(T, T, ...) -> T raises (E, E, ...)`. Resolves
    // each parameter type, the return type, and the raises types
    // recursively, then constructs a `Fn` TypeRepr. This is critical
    // for indirect-call parameter locals: without it, a parameter
    // like `action: ref (ptr Byte) -> R` resolves its inner `Fn` to
    // `Error`, causing the local to be laid out as `void**` instead
    // of `aster_fn_<sig>_t*`. The C codegen's indirect-call lowering
    // ({@link CExprLowering.lowerCall}) checks for `Ref<Fn>` and
    // emits `(*local)(args...)`; without the correct `Fn` type, it
    // falls through to the `unknown callee` placeholder.
    if (node.kind === "Fn") {
      const paramTypeIds: TypeId[] = node.params.map((p: TypeNode): TypeId =>
        this.resolveTypeNode(p),
      );
      const retTypeId: TypeId = this.resolveTypeNode(node.ret);
      const raisesTypeIds: TypeId[] = node.raises.map((r: TypeNode): TypeId =>
        this.resolveTypeNode(r),
      );
      return this.interner.intern({
        kind: "Fn",
        params: paramTypeIds,
        ret: retTypeId,
        raises: raisesTypeIds,
      });
    }
    if (node.kind === "StructRecord") {
      const fields: Map<string, TypeId> = new Map();
      for (const f of node.fields) {
        if (f.name.kind === "Name") {
          fields.set(f.name.name, this.resolveTypeNode(f.ty));
        }
      }
      return this.interner.intern({
        kind: "StructRecord",
        fields,
        open: node.open,
      });
    }
    if (node.kind === "Sum") {
      // Anonymous sums are first-class tagged values. Preserve the
      // normalized arm list so annotations such as `var value: Text | U32`
      // keep the declared Sum type through MIR lowering.
      const arms: TypeId[] = node.arms.map((arm: TypeNode): TypeId => this.resolveTypeNode(arm));
      const normalizedArms: TypeId[] = [...new Set<TypeId>(arms)].sort(
        (left: TypeId, right: TypeId): number => (left as number) - (right as number),
      );
      return this.interner.intern({ kind: "Sum", arms: normalizedArms });
    }
    // Existential type `any T` / `any (A & B & …)` (Spec §6.9.1).
    // Without this branch the annotation resolved to Error and the
    // bound local silently inherited the INITIALIZER's type (a
    // concrete `mut T` reference instead of the declared existential
    // fat pointer). The declared type is what every downstream
    // coercion (Master Plan §17.8: call arguments, returns,
    // assignments, slicing) keys on, so a local whose annotation was
    // dropped by the old Error fall-through routed the wrong coercion
    // or skipped coercion entirely.
    if (node.kind === "Any") {
      const interfaces: InterfaceInstance[] = this.collectInterfaceInstancesFromNode(node.inner);
      return this.interner.intern({ kind: "Any", interfaces, assocBounds: [] });
    }
    // Intersection type `A & B & C` inside `any (…)`: the interface
    // set of an existential object (mirrors the body typechecker's
    // TypeNodeResolver semantics).
    if (node.kind === "Intersection") {
      const interfaces: InterfaceInstance[] = [];
      for (const arm of node.arms) {
        for (const iface of this.collectInterfaceInstancesFromNode(arm)) {
          interfaces.push(iface);
        }
      }
      return this.interner.intern({ kind: "Any", interfaces, assocBounds: [] });
    }
    return this.interner.intern(errorType());
  }

  /**
   * Collect the `InterfaceInstance`s a type node denotes, for
   * existential annotation resolution (`any I`, `any (A & B)`).
   *
   * Mirrors the body typechecker's `collectInterfaceInstances`: an
   * interface (resolved to its Opaque repr) contributes one instance;
   * a nested existential contributes its own interface list; anything
   * else contributes nothing (a non-interface arm inside `any (…)` is
   * a type-system violation the body typechecker reports).
   *
   * @param node - The type node (one intersection arm or the `any`
   *               form's inner node).
   * @returns The interface instances (possibly empty).
   */
  private collectInterfaceInstancesFromNode(node: TypeNode): InterfaceInstance[] {
    const reprId: TypeId = this.resolveTypeNode(node);
    const repr: TypeRepr = this.interner.resolve(reprId);
    if (repr.kind === "Opaque") {
      const sig: Signature = this.signatureChecker.signatureOf(repr.defId);
      if (sig.kind === "interface") {
        return [{ defId: repr.defId, args: repr.args }];
      }
      return [];
    }
    if (repr.kind === "Any") {
      return [...repr.interfaces];
    }
    return [];
  }

  /**
   * The total number of borrow sites recorded during lowering.
   */
  public get borrowSiteCount(): number {
    return this.borrowSites.length;
  }

  /**
   * All borrow sites recorded during lowering (used by the BorrowChecker
   * to issue loans with proper source spans).
   */
  public get borrowSitesRef(): readonly BorrowSite[] {
    return this.borrowSites;
  }

  /**
   * All diagnostics emitted during MIR construction (e.g. fatal unexpanded quote/unquote nodes).
   */
  public get diagnosticsRef(): readonly LoanDiagnostic[] {
    return this.diagnostics;
  }

  /**
   * All closure sites recorded during lowering (Master Plan §17.7).
   *
   * The BorrowChecker threads this list into the {@link MirOfResult}
   * so the C codegen can synthesize env-struct typedefs and exec
   * functions for each closure encountered in the function body.
   */
  public get closureSitesRef(): readonly ClosureSiteMetadata[] {
    return this.closureSites;
  }

  /**
   * All `async do` sites recorded during lowering (Master Plan §17.13).
   *
   * The BorrowChecker threads this list into {@link MirOfResult} so C
   * codegen can emit a poll state machine and constructor per block.
   */
  public get asyncBlockSitesRef(): readonly AsyncBlockSiteMetadata[] {
    return this.asyncBlockSites;
  }

  /**
   * All `spawn` capture sites recorded for this function (Spec §12.2).
   * The borrow checker issues one spawn-pinned boundary loan per
   * captured place, held by the task join-handle local.
   */
  public get spawnCaptureSitesRef(): readonly SpawnCaptureSiteMetadata[] {
    return this.spawnCaptureSites;
  }

  /**
   * The total number of `Drop` instructions emitted.
   */
  public get dropInstrCount(): number {
    return this.dropCount;
  }

  /**
   * The total number of `Suspend` instructions emitted (await points).
   */
  public get suspendInstrCount(): number {
    return this.suspendCount;
  }

  /**
   * The total number of `Move` instructions emitted.
   */
  public get moveInstrCount(): number {
    return this.moveCount;
  }

  /**
   * The total number of `Branch` instructions emitted.
   */
  public get branchInstrCount(): number {
    return this.branchCount;
  }

  /**
   * The total number of `Call` instructions emitted.
   */
  public get callInstrCount(): number {
    return this.callCount;
  }

  /**
   * The total number of `Copy` instructions emitted.
   *
   * A `Copy` instruction is emitted for place-to-place transfers of
   * Copy types (Phase 3): when a `let`/`var` binding or plain
   * assignment copies a `Use` operand whose type implements Copy
   * (`@derive(Copy)`, primitives, Ref, Ptr, Span, or structural
   * aggregates where every element/field is Copy), a `Copy` MIR
   * instruction is emitted instead of `Assign { rvalue: Use(...) }`.
   * Non-Copy types and explicit `move` continue to use `Move` or
   * `Assign`.
   */
  public get copyInstrCount(): number {
    return this.copyInstrEmittedCount;
  }

  /**
   * The set of callee DefIds that were resolved as synthesized
   * `Type::info()` accessor calls (Spec §17.3). Each entry is a
   * struct/enum/union DefId whose signature carries the
   * `@derive(RuntimeInfo)` attribute.
   *
   * The C codegen consults this set in `lowerCall` to emit a call to
   * the synthesized `<mangled>__type_info()` function instead of the
   * normal function-symbol resolution path (which would fail because
   * the callee DefId refers to a type, not a function).
   */
  public get typeInfoAccessorCallees(): ReadonlySet<DefId> {
    return this.typeInfoAccessorCalls;
  }

  /**
   * Build the `MirBody` from the `FunDecl`.
   *
   * Per Spec §5.3 (Function Bodies): a function body in `do ...
   * end` block form supports a trailing expression whose value
   * becomes the function's implicit return value (when the function
   * declares a non-`Void` return type and the trailing expression
   * is not itself a control-flow keyword such as `return`, `break`,
   * `continue`, `raise`, or `panic`). This mirrors the semantics of
   * expression-block bodies in many modern languages (Rust, Swift,
   * Ruby, etc.) and is what makes constructs like `fun f(x: U32) ->
   * U32 do x + 1 end` work without an explicit `return` keyword.
   *
   * @returns The lowered `MirBody`.
   */
  public build(): MirBody {
    if (this.decl === null) {
      this.emitReturn(
        this.makeConstOperand({ kind: "Null", type: this.interner.intern(voidType()) }),
      );
      this.finishBlock();
      return this.finalize();
    }
    const body: FunBody | null = this.decl.body;
    if (body === null) {
      this.emitReturn(
        this.makeConstOperand({ kind: "Null", type: this.interner.intern(voidType()) }),
      );
      this.finishBlock();
      return this.finalize();
    }
    if (body.kind === "Expr") {
      const operand: Operand = this.lowerExpr(body.expr, this.expectedReturnTypeId);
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
              // If a preceding statement already terminated the block
              // (e.g. an unconditional `return`), the trailing
              // expression is unreachable. Bail out — the implicit
              // return is dead code.
              return this.finalize();
            }
          }
          // Lower the trailing expression and emit the implicit return.
          const operand: Operand = this.lowerExpr(lastExpr, this.expectedReturnTypeId);
          if (!this.isTerminated(this.currentInstrs)) {
            this.emitReturn(operand, lastExpr.span);
            this.finishBlock();
          }
          return this.finalize();
        }
      }
    }
    // No trailing expression (or the trailing statement is a
    // control-flow keyword). Lower all statements in sequence.
    this.lowerStmts(stmts);
    // If we reach the end of the block without a Return, emit an
    // implicit return of Unit.
    if (!this.isTerminated(this.currentInstrs)) {
      this.emitReturn(
        this.makeConstOperand({ kind: "Null", type: this.interner.intern(voidType()) }),
      );
      this.finishBlock();
    }
    return this.finalize();
  }

  /**
   * Lower a standalone expression body to MIR using the same lowering
   * implementation as {@link build}. Used
   * for query-local ephemeral initializer / unquote expression bodies.
   *
   * @param expr           - The expression to lower as the function body.
   * @param expectedReturn - Optional expected result type.
   * @returns The lowered `MirBody`.
   */
  public buildExpressionBody(expr: Expr, expectedReturn?: TypeId): MirBody {
    const expected: TypeId | undefined = expectedReturn ?? this.expectedReturnTypeId;
    const operand: Operand = this.lowerExpr(expr, expected);
    if (!this.isTerminated(this.currentInstrs)) {
      this.emitReturn(operand, expr.span);
      this.finishBlock();
    }
    return this.finalize();
  }

  /**
   * Allocate a fresh block id and push a placeholder instruction array.
   *
   * @returns The new block's ID.
   */
  private allocBlockId(): number {
    const id: number = this.nextBlockId;
    this.nextBlockId += 1;
    this.blockInstrs.push([]);
    return id;
  }

  /**
   * Allocate a fresh local id and register it for scope-exit `Drop`
   * emission (Spec §5.5). Expression temporaries that hold
   * `Finalizer` values (e.g. the result of `String.new()` before it
   * is moved into a named binding) must be finalized when the
   * enclosing scope ends; registering here covers both named
   * bindings and anonymous temporaries.
   *
   * @param typeId - Optional type for the local.
   * @param span   - Optional source span.
   * @returns The new `LocalId`.
   */
  private allocLocal(typeId?: TypeId, span?: SourceSpan, globalDefId?: DefId): LocalId {
    const id: LocalId = makeLocalId(this.nextLocalId);
    this.nextLocalId += 1;
    this.locals.push({
      id,
      type: typeId ?? this.interner.intern(voidType()),
      mutable: true,
      ...(span !== undefined ? { span } : {}),
      ...(globalDefId !== undefined ? { globalDefId } : {}),
    });
    this.currentScope.declaredLocals.push(id);
    return id;
  }

  /**
   * Allocate the completion-flag local for a synchronous `defer`
   * (Master Plan §17.9): a mutable Bool local that arbitrates between
   * the inline normal-path executions and the §17.9 cleanup-block
   * execution of the deferred statements.
   *
   * The local is registered in the body's local table (so the C
   * emitter declares it) but deliberately NOT in any scope's
   * `declaredLocals`: it is compiler bookkeeping, not user state, and
   * must not take part in the scope-exit `Drop` chains.
   *
   * The C emitter zero-initializes the declaration (`= {0}`), which is
   * the not-yet-active base state: a panic before the `defer` statement
   * executes leaves the flag false and the cleanup block correctly
   * skips the defer.
   *
   * @returns The new flag `LocalId`.
   */
  private allocDeferFlagLocal(): LocalId {
    const id: LocalId = makeLocalId(this.nextLocalId);
    this.nextLocalId += 1;
    this.locals.push({
      id,
      type: this.interner.intern({ kind: "Primitive", prim: "Bool" }),
      mutable: true,
    });
    return id;
  }

  /**
   * Allocate a fresh local id with a closure-environment field mapping
   * (Master Plan §17.7). Used by the closure body's nested
   * {@link CfgBuilder} to bind a captured variable name to a
   * synthetic local whose `Place` lowers to `_c->_cap_<fieldName>`
   * rather than a normal `_l{N}` storage location.
   *
   * The local's type is the captured variable's type (NOT an extra
   * `Ref` wrapped around it). When `byReference` is `true`, the env
   * field stores a pointer to the captured value and C lowering
   * emits `(*_c->_cap_<name>)`. The MIR place itself is not given
   * a `Deref` projection for that pointer.
   *
   * @param typeId     - The captured variable's type.
   * @param envVarName - The env-pointer variable name (e.g. `_c`).
   * @param fieldName  - The env struct field name (e.g. `_cap_counter`).
   * @param byReference - Whether the env field stores a pointer.
   * @returns The new `LocalId`.
   */
  private allocEnvMappedLocal(
    typeId: TypeId,
    envVarName: string,
    fieldName: string,
    byReference: boolean,
  ): LocalId {
    const id: LocalId = makeLocalId(this.nextLocalId);
    this.nextLocalId += 1;
    this.locals.push({
      id,
      type: typeId,
      mutable: true,
      envMapping: { envVarName, fieldName, byReference },
    });
    return id;
  }

  /**
   * Finish the current block: the accumulated instructions are flushed
   * to the per-block array at `currentBlockId`.
   */
  private finishBlock(): void {
    const idx: number = this.currentBlockId;
    const arr: MirInstr[] | undefined = this.blockInstrs[idx];
    if (arr !== undefined) {
      for (const instr of this.currentInstrs) {
        arr.push(instr);
      }
    }
    this.currentInstrs = [];
  }

  /**
   * Determine whether a sequence of instructions ends in a terminator.
   *
   * @param instrs - The instructions.
   * @returns `true` iff the last instruction is a terminator.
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
      last.kind === "Suspend" ||
      last.kind === "Call"
    );
  }

  /**
   * Finalize the `MirBody`: collect the locals and blocks into a single
   * `MirBody` record. The blocks are constructed from the per-block
   * instruction accumulators.
   *
   * @returns The finalized `MirBody`.
   */
  private finalize(): MirBody {
    const blocks: BasicBlock[] = [];
    for (let i: number = 0; i < this.blockInstrs.length; i++) {
      const instrs: MirInstr[] = this.blockInstrs[i] ?? [];
      blocks.push({
        id: makeBlockId(i),
        instructions: instrs,
      });
    }
    this.finalizedBlocks = blocks;
    // Refine the lexical drop placement with the
    // §5.2 move-state facts before anything downstream (borrow check,
    // AMU write, C codegen) consumes the body. Drops of places moved
    // on every path are deleted; asymmetric moves stay for E0704.
    // Runs on the assembled body.
    const dropIndexMaps: Map<number, readonly number[]> = DropElaborator.run(
      { locals: this.locals, argCount: this.argCount, blocks },
      {
        typeOfOperand: (operand: Operand): TypeId => this.operandTypeIdForAnalysis(operand),
        typeOfPlace: (p: Place): TypeId | undefined => {
          const res: Result<TypeId, ProjectionReason> = this.projectTypeOfPlace(p);
          return res.ok ? res.value : undefined;
        },
        isCopyType: (typeId: TypeId): boolean => this.isCopyType(typeId),
        placeIsUnmanaged: (place: Place): boolean => this.placeIsUnmanaged(place),
        hasDropGlue: (typeId: TypeId): boolean => this.typeHasDropGlue(typeId, 0),
        reportDropOfPartial: (dropped: Place, moved: Place): void =>
          this.reportDropOfPartial(dropped, moved),
      },
    );
    // The elaboration inserted flag instructions, shifting instruction
    // indices. Remap every recorded site index through the per-block
    // original→new map so the borrow check's loan-site bookkeeping lands
    // on the same instructions it was recorded against.
    for (const site of this.borrowSites) {
      const siteMap: readonly number[] | undefined = dropIndexMaps.get(site.blockId);
      const newIdx: number | undefined = siteMap?.[site.instrIdx];
      if (newIdx !== undefined) {
        (site as unknown as { instrIdx: number }).instrIdx = newIdx;
      }
    }
    for (const site of this.spawnCaptureSites) {
      const siteMap: readonly number[] | undefined = dropIndexMaps.get(site.callBlockId);
      const newIdx: number | undefined = siteMap?.[site.callInstrIdx];
      if (newIdx !== undefined) {
        (site as unknown as { callInstrIdx: number }).callInstrIdx = newIdx;
      }
    }
    if (this.deferSites.length > 0) {
      return {
        locals: this.locals,
        argCount: this.argCount,
        blocks: this.finalizedBlocks,
        deferSites: this.deferSites,
      };
    }
    return {
      locals: this.locals,
      argCount: this.argCount,
      blocks: this.finalizedBlocks,
    };
  }

  // ---------------------------------------------------------------------
  // Statement lowering
  // ---------------------------------------------------------------------

  /**
   * Lower a sequence of statements into the current block.
   *
   * @param stmts - The statements.
   */
  private lowerStmts(stmts: readonly Stmt[]): void {
    for (const stmt of stmts) {
      this.lowerStmt(stmt);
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
    const prevSpan = this.currentSpan;
    this.currentSpan = stmt.span;
    try {
      this.lowerStmtInternal(stmt);
    } finally {
      this.currentSpan = prevSpan;
    }
  }

  private lowerStmtInternal(stmt: Stmt): void {
    switch (stmt.kind) {
      case "Let":
        this.lowerLetStmt(stmt);
        break;
      case "Var":
        this.lowerVarStmt(stmt);
        break;
      case "Expr": {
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
          this.lowerAssignExpr(e);
        } else {
          this.lowerExpr(e);
        }
        break;
      }
      case "Defer":
        // Defer cleanup: register the expression for execution at scope
        // exit. The actual drop-chain emission is the responsibility of
        // Phase 10's CPanicUnwind. For Phase 8's CFG, we record the
        // expression by lowering it into a side block that the
        // drop-chain will invoke.
        this.lowerDefer(stmt.expr);
        break;
      case "Decl":
        // Nested declarations inside a function body. Type/Fun/etc.
        // declarations do not contribute to the function's MIR (they
        // are processed by the name binder / signature checker as
        // separate items). Nested `const` / `static` value declarations
        // ARE referenced from expressions, so bind them into the
        // current scope's `valueDecls` map — references inline their
        // initializer per Spec §6.3 ("behaves as if it is inlined at
        // every usage site").
        this.bindNestedValueDecl(stmt.decl);
        break;
      case "ErrorStmt":
        this.emitReturn(
          this.makeConstOperand({ kind: "Null", type: this.interner.intern(voidType()) }),
        );
        this.finishBlock();
        break;
    }
  }

  /**
   * Lower a `let` statement (immutable binding).
   *
   * @param stmt - The `let` statement.
   */
  private lowerLetStmt(stmt: {
    readonly pattern: Pattern;
    readonly init: Expr;
    readonly typeAnn: TypeNode | null;
    readonly moveMode: boolean;
  }): void {
    // When the `let` has an explicit type annotation (e.g.
    // `let nums: [U8; 5] = [1, 2, 3, 4, 5]`), use the annotation's
    // resolved type for the local. This is critical for downstream
    // MIR consumers: the C codegen needs the correct Array type to
    // emit the right C typedef, and `lowerForExpr`'s primitive-
    // iterable detection needs the correct Array type to lower the
    // loop as a bounds-checked index loop instead of falling back
    // to the synthetic const-true condition (which causes infinite
    // loops at runtime).
    //
    // When there is no annotation, fall back to inferring the type
    // from the initializer expression.
    const initType: TypeId =
      stmt.typeAnn !== null ? this.resolveTypeNode(stmt.typeAnn) : this.inferExprType(stmt.init);
    const initOperandRaw: Operand = this.lowerExpr(stmt.init, initType);
    // Auto-borrow (Spec §6.6 implicit reference coercion): when the
    // local's declared type is `ref T` / `mut T` (a `Ref<T>` type)
    // but the initializer is a non-reference value (e.g. `*root` for
    // `let r: mut Node = mut *root`), implicitly take the address of
    // the initializer's place. Without this, the C codegen would emit
    // an invalid cast from a struct value to a pointer
    // (`(Node_t*)(*_l1)`), which gcc rejects. The auto-borrow emits
    // a `Borrow` instruction on the init's place, producing a
    // `Ref<T>` that can be assigned to the local.
    const initOperand: Operand = this.autoBorrowIfNeeded(initOperandRaw, initType, stmt.init.span);
    // Refine the local's type based on the lowered init operand.
    // `inferExprType` returns Error for several expression kinds
    // (MethodCall, FieldAccess, Call, BinOp, etc.). When the
    // lowered operand is a `Use` of a projected place, the
    // projected type is often more precise than the inferred Error
    // type. This is critical for chains like
    // `let fields = AdvancedDataNode::info().fields()` — the init
    // is a MethodCall that the zero-arg method-call sugar lowers to
    // a field projection on the TypeInfo StructRecord. Without this
    // refinement, the `fields` local would be typed as Error, and
    // the downstream `fields.len` access (a 2-segment Path) would
    // fail to recognize the Span intrinsic field, silently lowering
    // to `0` instead of `_lN.len`.
    const effectiveType: TypeId = this.refineLocalType(initOperand, initType);
    const localId: LocalId = this.allocLocal(effectiveType, stmt.init.span);
    // Mark the local as immutable for `let`.
    const localDecl: LocalDecl | undefined = this.locals[localId];
    if (localDecl !== undefined) {
      (localDecl as { mutable: boolean }).mutable = false;
    }
    // Emit the init. When `moveMode` is true (Spec §7.2 `let move` /
    // `var move`), the initializer's place is MOVED into the local
    // rather than copied. This emits a `Move` MIR instruction, which
    // the RegionGraph's `validateMove` checks against live loans —
    // moving a place that has an active borrow emits `E0701` (move
    // whilst borrowed). Without this, `let move stolen = val` (where
    // `val` is already borrowed by `ref val`) would silently lower to
    // a Copy, and the borrow checker would miss the violation.
    //
    // When the init operand is not a place (e.g. a literal or a
    // computed rvalue), `move` has no observable effect — a move of
    // a temporary is equivalent to a copy — so we fall through to the
    // regular Assign(Use).
    if (stmt.moveMode && initOperand.kind === "Use") {
      this.moveCount += 1;
      this.pushInstr({
        kind: "Move",
        dest: place(localId),
        src: initOperand.place,
        span: stmt.init.span,
      });
      this.removeLocalFromCurrentScopeDrops(initOperand);
    } else {
      // Emit the init assign BEFORE bindPattern. When the pattern is a
      // destructuring binding (e.g. `let MyText(t) = *self`), the
      // sub-locals are filled by reading Field projections from the
      // dest local. If bindPattern ran first, the Field projections
      // would read from the dest local BEFORE it is initialized,
      // producing garbage values at runtime. Emitting the init assign
      // first ensures the dest local holds the initialized value when
      // the destructuring Field projections read from it.
      //
      // Phase 3: When the init operand is a `Use` of a Copy type,
      // emit a `Copy` instruction instead of `Assign { Use }` so the
      // borrow checker and drop analysis know the source remains live.
      // A non-Copy `Use` init is a §5.2 move (`emitCopyOrAssign` emits
      // the real `Move` instruction).
      this.emitCopyOrAssign(place(localId), initOperand, stmt.init.span);
      // Non-Copy values are moved into the binding (Spec §5.5 —
      // Duplicate is never implicit). Suppress Drop of the init
      // temporary so Finalizer types are not finalized twice.
      this.removeLocalFromCurrentScopeDrops(initOperand);
    }
    this.bindPattern(stmt.pattern, localId, effectiveType);
  }

  /**
   * Implicitly borrow an initializer's place when the local's
   * declared type is a `Ref<T>` but the initializer's lowered operand
   * is a non-reference value (Spec §6.6 implicit reference coercion).
   *
   * This handles the common Aster pattern
   * `let r: mut Node = mut *root` (where `root: ptr Node`):
   *  - The local's declared type is `ref mut Node` (a `Ref<Node>`
   *    with `mutable: true`), parsed from the `mut Node` type
   *    annotation (Spec §18 `PrefixType ::= "mut" PrefixType`,
   *    shorthand for `ref mut T`).
   *  - The initializer `mut *root` lowers to `Use{place: root[Deref]}`
   *    (type `Node`, a struct value).
   *  - Without auto-borrow, the C codegen would emit
   *    `(Node_t*)(*_l1)` — an invalid cast from a struct to a
   *    pointer.
   *  - With auto-borrow, a `Borrow` instruction is emitted on
   *    `root[Deref]`, producing a `Ref<Node>` that can be assigned
   *    to the local. The C codegen emits `&_l1` (or `&(*_l1)`),
   *    which is a valid pointer-to-struct.
   *
   * The borrow mode (`Shared` vs `Mut`) is selected based on the
   * declared `Ref<T>`'s `mutable` flag.
   *
   * @param operand        - The lowered initializer operand.
   * @param declaredTypeId - The local's declared `TypeId`.
   * @returns The original operand (no borrow needed), or a new
   *          operand backed by a `Borrow` instruction.
   */
  private autoBorrowIfNeeded(
    operand: Operand,
    declaredTypeId: TypeId,
    span: SourceSpan = SYNTHETIC_SPAN,
  ): Operand {
    // Only `Use` operands with a place can be borrowed. Constants
    // and computed rvalues are not lvalues and cannot be borrowed.
    if (operand.kind !== "Use") {
      return operand;
    }
    const declaredRepr: TypeRepr = this.interner.resolve(declaredTypeId);
    if (declaredRepr.kind !== "Ref") {
      // The local is not a reference type — no auto-borrow needed.
      return operand;
    }
    // The local is a `Ref<T>`. Check whether the init operand is
    // already a reference (in which case no borrow is needed) or a
    // value (in which case we must borrow).
    const operandTypeResult: Result<TypeId, ProjectionReason> = this.projectTypeOfPlace(
      operand.place,
    );
    if (!operandTypeResult.ok) {
      return operand;
    }
    const operandType: TypeId = operandTypeResult.value;
    const operandRepr: TypeRepr = this.interner.resolve(operandType);
    if (operandRepr.kind === "Ref" || operandRepr.kind === "Ptr") {
      // The operand is already a reference/pointer — no borrow
      // needed. The C codegen will emit the operand as-is.
      return operand;
    }
    // The operand is a value of type `T`, and the local is `Ref<T>`.
    // Emit a Borrow instruction on the operand's place.
    // The borrow mode is `Unique` for `mut T` (mutable reference)
    // and `Shared` for `ref T` (immutable reference), per the
    // `emitBorrow` mode convention.
    const borrowMode: "Shared" | "Unique" = declaredRepr.mutable ? "Unique" : "Shared";
    const refTypeId: TypeId = this.interner.intern({
      kind: "Ref",
      inner: operandType,
      mutable: declaredRepr.mutable,
    });
    const refLocal: LocalId = this.allocLocal(refTypeId);
    this.emitBorrow(place(refLocal), operand.place, borrowMode, span);
    return { kind: "Use", place: place(refLocal) };
  }

  /**
   * Lower a `var` statement (mutable binding).
   *
   * @param stmt - The `var` statement.
   */
  private lowerVarStmt(stmt: {
    readonly pattern: Pattern;
    readonly init: Expr;
    readonly typeAnn: TypeNode | null;
    readonly moveMode: boolean;
  }): void {
    // Prefer the explicit type annotation when available (same
    // rationale as `lowerLetStmt`).
    const initType: TypeId =
      stmt.typeAnn !== null ? this.resolveTypeNode(stmt.typeAnn) : this.inferExprType(stmt.init);
    const initOperandRaw: Operand = this.lowerExpr(stmt.init, initType);
    // Auto-borrow when the local's declared type is `Ref<T>` but the
    // initializer is a non-reference value (same rationale as
    // `lowerLetStmt` — see {@link autoBorrowIfNeeded}).
    const initOperand: Operand = this.autoBorrowIfNeeded(initOperandRaw, initType, stmt.init.span);
    // Refine the local's type based on the lowered init operand
    // (same rationale as `lowerLetStmt`).
    const effectiveType: TypeId = this.refineLocalType(initOperand, initType);
    const localId: LocalId = this.allocLocal(effectiveType, stmt.init.span);
    // Emit the init. When `moveMode` is true, emit a `Move` instruction
    // (same rationale as `lowerLetStmt` — see the comment there for
    // details on `let move` / `var move` and E0701 detection).
    if (stmt.moveMode && initOperand.kind === "Use") {
      this.moveCount += 1;
      this.pushInstr({
        kind: "Move",
        dest: place(localId),
        src: initOperand.place,
        span: stmt.init.span,
      });
      this.removeLocalFromCurrentScopeDrops(initOperand);
    } else {
      // Emit the init assign BEFORE bindPattern (same rationale as
      // `lowerLetStmt` — see the comment there for details).
      // Phase 3: emit Copy for Copy-typed Use operands; a non-Copy
      // `Use` init is a §5.2 move (real `Move` instruction).
      this.emitCopyOrAssign(place(localId), initOperand, stmt.init.span);
      this.removeLocalFromCurrentScopeDrops(initOperand);
    }
    this.bindPattern(stmt.pattern, localId, effectiveType);
  }

  /**
   * Bind a pattern's names to a destination local.
   *
   * For `Ident` patterns, the name is bound to the local directly. For
   * tuple / struct patterns, the binding allocates sub-locals for each
   * field and emits field-access `Assign`s.
   *
   * @param pat  - The pattern.
   * @param dest - The destination local holding the initialized value.
   * @param type - The type of the initialized value.
   */
  private bindPattern(pat: Pattern, dest: LocalId, type: TypeId): void {
    switch (pat.kind) {
      case "Wildcard":
        // No binding; the value is dropped immediately.
        break;
      case "Ident":
        // Bind under the pattern's §11.7 hygiene key so the
        // Phase 8 local map matches the Phase 7 binding (see lookupLocal).
        this.currentScope.bindings.set(
          pat.hygieneId !== undefined && pat.hygieneId !== 0
            ? `${pat.name}#h${pat.hygieneId}`
            : pat.name,
          dest,
        );
        // `dest` was already registered for Drop by {@link allocLocal}
        // (or by the parameter-binding path for function args).
        break;
      case "Tuple": {
        // Tuple destructuring: allocate a sub-local for each element
        // pattern, emit a Field projection from the dest local, and
        // recursively bind each sub-pattern. The tuple's TypeRepr
        // carries its element TypeIds in order; Phase 5 records the
        // tuple's `fields` array positionally (no synthetic names
        // because tuples have no field names).
        let resolvedType = type;
        let tupleRepr: TypeRepr = this.interner.resolve(resolvedType);
        while (tupleRepr.kind === "Ref" || tupleRepr.kind === "Ptr") {
          resolvedType = tupleRepr.inner;
          tupleRepr = this.interner.resolve(resolvedType);
        }
        if (tupleRepr.kind === "Tuple") {
          for (let i: number = 0; i < pat.elems.length; i++) {
            const elemTypeId: TypeId = tupleRepr.elems[i] ?? this.interner.intern(errorType());
            const subLocal: LocalId = this.allocLocal(elemTypeId);
            this.emitAssign(place(subLocal), {
              kind: "Use",
              operand: { kind: "Use", place: place(dest, [{ kind: "Field", index: i }]) },
            });
            this.bindPattern(pat.elems[i]!, subLocal, elemTypeId);
          }
        }
        break;
      }
      case "Struct": {
        // Named-field struct destructuring: allocate a sub-local for
        // each named field pattern, emit a Field projection from the
        // dest local, and recursively bind each sub-pattern. Phase 5
        // records struct fields in the signature's `fields` array
        // (positional index = field order). For each named field in
        // the pattern, resolve its index via the signature's
        // `fields[i].name` lookup.
        let resolvedType = type;
        let structRepr: TypeRepr = this.interner.resolve(resolvedType);
        const derefProjections: Projection[] = [];
        while (structRepr.kind === "Ref" || structRepr.kind === "Ptr") {
          derefProjections.push({ kind: "Deref" });
          resolvedType = structRepr.inner;
          structRepr = this.interner.resolve(resolvedType);
        }
        // Variant destructuring: `case Shape.circle { radius }` parses
        // as a Struct pattern WITH A PATH. Against an enum scrutinee the
        // path's last segment names the VARIANT: project the payload via
        // Downcast and bind each named field (canonical alphabetical
        // member order, matching CTypeLayout's variant struct emission).
        if (structRepr.kind === "Enum" && pat.path !== null && pat.path.segments.length > 0) {
          const variantName: string = pat.path.segments[pat.path.segments.length - 1]!.name;
          const enumSig: Signature = this.signatureChecker.signatureOf(structRepr.defId);
          const variantIdx: number = enumSig.fields.findIndex((fi) => fi.name === variantName);
          if (variantIdx < 0) {
            return;
          }
          let payloadTy: TypeRepr = enumSig.fields[variantIdx]!.ty;
          if (structRepr.args.length > 0 && enumSig.genericParams.length > 0) {
            payloadTy = this.signatureChecker.substituteTypeVars(
              payloadTy,
              enumSig.genericParams,
              structRepr.args,
            );
          }
          if (payloadTy.kind !== "StructRecord") {
            return;
          }
          const payloadTypeId: TypeId = this.interner.intern(payloadTy);
          const downcastProjections: Projection[] = [
            ...derefProjections,
            { kind: "Downcast", variantIndex: variantIdx },
          ];
          const payloadLocal: LocalId = this.allocLocal(payloadTypeId);
          this.emitAssign(place(payloadLocal), {
            kind: "Use",
            operand: { kind: "Use", place: place(dest, downcastProjections) },
          });
          const fieldNames: string[] = this.sortedStructRecordFieldNames(payloadTy.fields);
          for (const pf of pat.fields) {
            const fieldName: string = pf.name.kind === "Name" ? pf.name.name : "_";
            const sortedIndex: number = fieldNames.indexOf(fieldName);
            if (sortedIndex < 0) {
              continue;
            }
            const fieldTypeId: TypeId | undefined = payloadTy.fields.get(fieldName);
            if (fieldTypeId === undefined) {
              continue;
            }
            const subLocal: LocalId = this.allocLocal(fieldTypeId);
            this.emitAssign(place(subLocal), {
              kind: "Use",
              operand: {
                kind: "Use",
                place: place(payloadLocal, [{ kind: "Field", index: sortedIndex }]),
              },
            });
            if (pf.pattern !== null) {
              this.bindPattern(pf.pattern, subLocal, fieldTypeId);
            } else {
              this.currentScope.bindings.set(fieldName, subLocal);
            }
          }
          break;
        }
        if (
          structRepr.kind === "Struct" ||
          structRepr.kind === "Enum" ||
          structRepr.kind === "Union" ||
          structRepr.kind === "Opaque"
        ) {
          const sig: Signature = this.signatureChecker.signatureOf(structRepr.defId);
          for (const pf of pat.fields) {
            const fieldName: string = pf.name.kind === "Name" ? pf.name.name : "_";
            const fieldIdx: number = sig.fields.findIndex((fi) => fi.name === fieldName);
            if (fieldIdx < 0) {
              continue;
            }
            const fieldTypeTid: TypeId = this.interner.intern(sig.fields[fieldIdx]!.ty);
            const subLocal: LocalId = this.allocLocal(fieldTypeTid);
            this.emitAssign(place(subLocal), {
              kind: "Use",
              operand: { kind: "Use", place: place(dest, [{ kind: "Field", index: fieldIdx }]) },
            });
            if (pf.pattern !== null) {
              this.bindPattern(pf.pattern, subLocal, fieldTypeTid);
            } else {
              this.currentScope.bindings.set(fieldName, subLocal);
            }
          }
        }
        break;
      }
      case "Enum": {
        // The parser produces an `Enum` pattern AST node for any
        // `Path(p1, p2, ...)` syntax. When the resolved scrutinee
        // type is a `Struct` (rather than an `Enum` or `Maybe`), the
        // pattern is actually a tuple-struct destructuring binding
        // (e.g. `let MyText(t) = *self` destructures the tuple struct
        // `MyText(Text)` into the local `t`).
        //
        // Per Phase 5's `resolveStructSignature`, tuple-struct fields
        // are recorded in the signature's `fields` list with synthetic
        // positional names `_0`, `_1`, ... (one per declared
        // `TypeNode` in `tupleFields`). For each payload sub-pattern,
        // allocate a sub-local with the field's type, emit a Field
        // projection from the dest local, and recursively bind the
        // sub-pattern to the sub-local.
        let resolvedType = type;
        let enumRepr: TypeRepr = this.interner.resolve(resolvedType);
        while (enumRepr.kind === "Ref" || enumRepr.kind === "Ptr") {
          resolvedType = enumRepr.inner;
          enumRepr = this.interner.resolve(resolvedType);
        }
        if (enumRepr.kind === "Struct") {
          const structSig: Signature = this.signatureChecker.signatureOf(enumRepr.defId);
          for (let i: number = 0; i < pat.payload.length; i++) {
            const fieldName: string = `_${i}`;
            const fieldIdx: number = structSig.fields.findIndex((fi) => fi.name === fieldName);
            if (fieldIdx < 0) {
              // No matching positional field; bind against Error so
              // subsequent lowering can recover.
              const errTypeId: TypeId = this.interner.intern(errorType());
              const subLocal: LocalId = this.allocLocal(errTypeId);
              this.bindPattern(pat.payload[i]!, subLocal, errTypeId);
              continue;
            }
            const fieldTypeTid: TypeId = this.interner.intern(structSig.fields[fieldIdx]!.ty);
            const subLocal: LocalId = this.allocLocal(fieldTypeTid);
            this.emitAssign(place(subLocal), {
              kind: "Use",
              operand: { kind: "Use", place: place(dest, [{ kind: "Field", index: fieldIdx }]) },
            });
            this.bindPattern(pat.payload[i]!, subLocal, fieldTypeTid);
          }
          break;
        }
        // Genuine enum / Maybe variant patterns (`Maybe.some(payload)`,
        // `Result.ok(v)`, …). Bind payload fields from the tagged
        // layout when the scrutinee is a Maybe (field 1 = `_data` for
        // non-niche payloads; field 0 = `_ptr` for pointer niches).
        if (enumRepr.kind === "Maybe" && pat.payload.length > 0) {
          const payloadPat: Pattern = pat.payload[0]!;
          // Wildcard payloads (`some(_)`) need no binding.
          if (payloadPat.kind === "Wildcard") {
            break;
          }
          const innerType: TypeId = enumRepr.inner;
          const payloadRepr: TypeRepr = this.interner.resolve(innerType);
          // Niche detection must cover TypeVar/Error (codegen lays them
          // out as `void*`, which triggers Maybe niche optimization).
          const niche: boolean =
            payloadRepr.kind === "Ptr" ||
            payloadRepr.kind === "Ref" ||
            payloadRepr.kind === "Error" ||
            payloadRepr.kind === "TypeVar";
          const payloadFieldIndex: number = niche ? 0 : 1;
          const projections: Projection[] = [];
          // Auto-deref when the scrutinee local is still `ref`/`ptr`
          // (e.g. `is_some(self: ref Maybe[T])`).
          let walkType: TypeId = type;
          let walkRepr: TypeRepr = this.interner.resolve(walkType);
          while (walkRepr.kind === "Ref" || walkRepr.kind === "Ptr") {
            projections.push({ kind: "Deref" });
            walkType = walkRepr.inner;
            walkRepr = this.interner.resolve(walkType);
          }
          projections.push({ kind: "Field", index: payloadFieldIndex });
          const subLocal: LocalId = this.allocLocal(innerType);
          this.emitAssign(place(subLocal), {
            kind: "Use",
            operand: {
              kind: "Use",
              place: { local: dest, projections },
            },
          });
          this.bindPattern(payloadPat, subLocal, innerType);
          break;
        }
        // User enum variant payloads (`Slot.some(v)`, `Result.ok(x)`).
        // Spec §7.2: the payload is a Downcast
        // projection of the variant tag, not an unbound Path that
        // becomes Const Null (F0903 when the arm type is a primitive).
        if (enumRepr.kind === "Enum") {
          this.bindEnumVariantPayload(pat, dest, type, enumRepr);
        }
        break;
      }
      case "Literal":
      case "Range":
      case "Unquote":
      case "ErrorPattern":
        // Destination was registered for Drop by {@link allocLocal}.
        break;
    }
    void type;
  }

  /**
   * Bind payload sub-patterns of a user-enum variant match arm.
   *
   * `case Slot.some(v) => v` must rebind `v` to a Downcast of the
   * scrutinee (Spec §7.2). Leaving the name
   * unbound makes the arm Path lower as Const Null and codegen
   * reports F0903 when the arm type is a primitive.
   *
   * @param pat      - The enum pattern (`Path` + payload patterns).
   * @param dest     - Scrutinee local.
   * @param type     - Scrutinee TypeId (may be `Ref`/`Ptr` of the enum).
   * @param enumRepr - Resolved `Enum` TypeRepr.
   */
  private bindEnumVariantPayload(
    pat: Extract<Pattern, { readonly kind: "Enum" }>,
    dest: LocalId,
    type: TypeId,
    enumRepr: Extract<TypeRepr, { readonly kind: "Enum" }>,
  ): void {
    if (pat.payload.length === 0) {
      return;
    }
    const variantName: string =
      pat.path.segments.length > 0 ? pat.path.segments[pat.path.segments.length - 1]!.name : "";
    const sig: Signature = this.signatureChecker.signatureOf(enumRepr.defId);
    const variantIdx: number = sig.fields.findIndex((fi) => fi.name === variantName);
    if (variantIdx < 0) {
      return;
    }
    let payloadTy: TypeRepr = sig.fields[variantIdx]!.ty;
    if (enumRepr.args.length > 0 && sig.genericParams.length > 0) {
      payloadTy = this.signatureChecker.substituteTypeVars(
        payloadTy,
        sig.genericParams,
        enumRepr.args,
      );
    }
    if (payloadTy.kind === "Void") {
      return;
    }
    const projections: Projection[] = [];
    let walkType: TypeId = type;
    let walkRepr: TypeRepr = this.interner.resolve(walkType);
    while (walkRepr.kind === "Ref" || walkRepr.kind === "Ptr") {
      projections.push({ kind: "Deref" });
      walkType = walkRepr.inner;
      walkRepr = this.interner.resolve(walkType);
    }
    projections.push({ kind: "Downcast", variantIndex: variantIdx });
    const payloadTypeId: TypeId = this.interner.intern(payloadTy);
    if (payloadTy.kind === "Tuple") {
      const tupleLocal: LocalId = this.allocLocal(payloadTypeId);
      this.emitAssign(place(tupleLocal), {
        kind: "Use",
        operand: { kind: "Use", place: { local: dest, projections } },
      });
      this.bindPattern(
        { kind: "Tuple", elems: pat.payload, span: pat.span },
        tupleLocal,
        payloadTypeId,
      );
      return;
    }
    if (pat.payload.length === 1 && payloadTy.kind !== "StructRecord") {
      const payloadPat: Pattern = pat.payload[0]!;
      if (payloadPat.kind === "Wildcard") {
        return;
      }
      const subLocal: LocalId = this.allocLocal(payloadTypeId);
      this.emitAssign(place(subLocal), {
        kind: "Use",
        operand: { kind: "Use", place: { local: dest, projections } },
      });
      this.bindPattern(payloadPat, subLocal, payloadTypeId);
      return;
    }
    if (payloadTy.kind !== "StructRecord") {
      return;
    }
    // Named (StructRecord) payload. Members are projected in CANONICAL
    // ALPHABETICAL order — the same order CTypeLayout emits the variant
    // struct's members (variantPayloadMembers) and the aggregate
    // constructor uses. The sub-pattern is either ONE struct-style
    // pattern (`case Shape.circle { radius }` / `radius: r`) or
    // positional sub-patterns (rejected by Phase 7 as E0630 — this
    // loop then binds nothing meaningful for them).
    const fieldNames: string[] = this.sortedStructRecordFieldNames(payloadTy.fields);
    const payloadLocal: LocalId = this.allocLocal(payloadTypeId);
    this.emitAssign(place(payloadLocal), {
      kind: "Use",
      operand: { kind: "Use", place: { local: dest, projections } },
    });
    if (pat.payload.length === 1 && pat.payload[0]!.kind === "Struct") {
      const structPat = pat.payload[0]!;
      for (const pf of structPat.fields) {
        const fieldName: string = pf.name.kind === "Name" ? pf.name.name : "_";
        const sortedIndex: number = fieldNames.indexOf(fieldName);
        if (sortedIndex < 0) {
          continue;
        }
        const fieldTypeId: TypeId | undefined = payloadTy.fields.get(fieldName);
        if (fieldTypeId === undefined) {
          continue;
        }
        const subLocal: LocalId = this.allocLocal(fieldTypeId);
        this.emitAssign(place(subLocal), {
          kind: "Use",
          operand: {
            kind: "Use",
            place: place(payloadLocal, [{ kind: "Field", index: sortedIndex }]),
          },
        });
        if (pf.pattern !== null) {
          this.bindPattern(pf.pattern, subLocal, fieldTypeId);
        } else {
          this.currentScope.bindings.set(fieldName, subLocal);
        }
      }
      return;
    }
    const bindCount: number = Math.min(pat.payload.length, fieldNames.length);
    for (let i: number = 0; i < bindCount; i += 1) {
      const fieldTypeId: TypeId | undefined = payloadTy.fields.get(fieldNames[i]!);
      if (fieldTypeId === undefined) {
        continue;
      }
      const subLocal: LocalId = this.allocLocal(fieldTypeId);
      this.emitAssign(place(subLocal), {
        kind: "Use",
        operand: {
          kind: "Use",
          place: place(payloadLocal, [{ kind: "Field", index: i }]),
        },
      });
      this.bindPattern(pat.payload[i]!, subLocal, fieldTypeId);
    }
  }

  /**
   * Lower a `defer` expression (Spec §7.4): register it for execution
   * at scope exit, LIFO per scope.
   *
   * Both strategies also lower the deferred expression into a side block
   * recorded on the `MirBody` as a {@link DeferSite} so the C-emitter can
   * register the deferred statements with the §17.9 panic-unwind cleanup
   * block — Spec §7.4: "defer runs on `return`, `break`, `raise`, **and
   * `panic` unwinding**".
   *
   * - **Synchronous bodies** — the deferred expression is additionally
   *   queued on the current scope ({@link CfgScope.deferredExprs}). Every
   *   MIR scope-exit path ({@link popScope}, return cleanup via
   *   {@link emitCleanupDropsThroughRoot}, break / continue cleanup via
   *   {@link emitCleanupDropsThroughScope}) lowers the queued expressions
   *   inline, immediately before the scope's `Drop` chain — that covers
   *   `return` / `break` / `raise`. The panic-unwind half is covered by
   *   the side block: its registered text is re-emitted in the cleanup
   *   block, guarded by a completion-flag local (see below) so each
   *   defer runs exactly once.
   *
   *   The completion flag is a dedicated Bool local per defer: the
   *   `defer` statement's own execution emits `flag = false` (re-arming
   *   it when an enclosing loop re-enters its scope), each inline
   *   execution emits `flag = true` afterwards, and the §17.9 cleanup
   *   block runs the registered text only when the flag is still false.
   *   A panic before the `defer` statement executes leaves the flag at
   *   its zero-initialized default, so the not-yet-active defer is
   *   correctly skipped.
   *
   * - **Async bodies** — the deferred expression is lowered ONLY into the
   *   side block (no inline queue). Per Master Plan §17.14, the
   *   C-emitter registers the block's statements with the panic-unwind
   *   machinery and executes them immediately prior to the `DONE` state
   *   and on the `CANCEL` branch — the cancellation jump is a C-level
   *   `goto`, not a MIR exit path, so inline scope-exit lowering cannot
   *   cover it. No flag is needed: poll exits re-run all defers by
   *   construction and there is no inline copy to conflict with.
   *
   * @param expr - The deferred body expression of the `defer`.
   */
  private lowerDefer(expr: Expr): void {
    // Allocate a side block for the defer body (both strategies).
    const deferBlockId: number = this.allocBlockId();
    const prevBlockId: number = this.currentBlockId;
    const prevInstrs: MirInstr[] = this.currentInstrs;
    this.currentBlockId = deferBlockId;
    this.currentInstrs = [];
    // Lower the deferred expression (the body of the `defer`).
    this.lowerExpr(expr);
    // The defer block falls through to nothing — it will be invoked
    // by the drop chain. Emit an implicit Goto to a fresh
    // "resume" block that subsequent statements will use.
    const resumeBlockId: number = this.allocBlockId();
    this.emitGoto(makeBlockId(resumeBlockId));
    this.finishBlock();
    // Connect the previous block to the resume block so control
    // flows past the defer registration into subsequent statements.
    // Without this, the previous block has no terminator, making it
    // unreachable from the entry in the C codegen's reachability
    // analysis (which starts at block 0 and follows terminators).
    //
    // Two cases for the previous block's pending instructions:
    // 1. No prior finishBlock() was called — instructions are only in
    //    prevInstrs (the old currentInstrs). Flush them to blockInstrs.
    // 2. A prior finishBlock() was called — instructions are already
    //    in blockInstrs[prevBlockId] and prevInstrs is empty. Just add Goto.
    if (prevInstrs.length > 0) {
      const arr: MirInstr[] | undefined = this.blockInstrs[prevBlockId];
      if (arr !== undefined) {
        for (const instr of prevInstrs) {
          arr.push(instr);
        }
      }
    }
    this.blockInstrs[prevBlockId]!.push({
      kind: "Goto",
      target: makeBlockId(resumeBlockId),
    });
    // Resume lowering in the resume block.
    this.currentBlockId = resumeBlockId;
    this.currentInstrs = [];
    if (this.currentFunctionIsAsync()) {
      // Async defer (§17.14): side block only, no flag.
      this.deferSites.push({ blockId: makeBlockId(deferBlockId), span: expr.span });
      return;
    }
    // Synchronous defer (§17.9): the side block backs the panic-unwind
    // cleanup, and a completion-flag local arbitrates between the inline
    // normal-path executions and the cleanup-block execution.
    const flagLocal: LocalId = this.allocDeferFlagLocal();
    // `defer` statement execution (re)arms the flag: false here covers
    // both first activation and loop re-entry.
    this.pushInstr({
      kind: "Assign",
      place: place(flagLocal),
      rvalue: { kind: "Use", operand: { kind: "Const", value: { kind: "Bool", value: false } } },
      span: expr.span,
    });
    this.deferSites.push({
      blockId: makeBlockId(deferBlockId),
      span: expr.span,
      flagLocal,
    });
    this.deferFlagByExpr.set(expr, flagLocal);
    // Synchronous body: queue on the current scope for inline lowering
    // at every exit path.
    this.currentScope.deferredExprs.push(expr);
  }

  // ---------------------------------------------------------------------
  // Expression lowering
  // ---------------------------------------------------------------------

  /**
   * Lower an expression to an `Operand`.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerExpr(expr: Expr, expectedType?: TypeId): Operand {
    const prevSpan = this.currentSpan;
    this.currentSpan = expr.span;
    const typing = this.typedBody?.exprTyping.get(expr);
    const effectiveExpected: TypeId | undefined =
      expectedType ??
      (typing?.expectedTypeId !== null && typing?.expectedTypeId !== undefined
        ? typing.expectedTypeId
        : undefined);
    try {
      return this.lowerExprInternal(expr, effectiveExpected);
    } finally {
      this.currentSpan = prevSpan;
    }
  }

  private lowerExprInternal(expr: Expr, expectedType?: TypeId): Operand {
    switch (expr.kind) {
      case "IntLit": {
        let ty: TypeId = this.inferIntLitType(expr);
        if (expectedType !== undefined) {
          const expectedRepr = this.interner.resolve(expectedType);
          if (expectedRepr.kind === "Primitive") {
            ty = expectedType;
          }
        }
        return this.makeConstOperand({ kind: "Int", value: expr.value, type: ty });
      }
      case "FloatLit": {
        const n: number = Number.parseFloat(expr.value);
        let ty: TypeId = this.inferFloatLitType(expr);
        if (expectedType !== undefined) {
          const expectedRepr = this.interner.resolve(expectedType);
          if (expectedRepr.kind === "Primitive") {
            ty = expectedType;
          }
        }
        return this.makeConstOperand({ kind: "Float", value: n, type: ty });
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
        return this.lowerPathExpr(
          expr.path,
          expr.span,
          this.typedBody?.exprTyping.get(expr)?.typeId,
        );
      case "BinOp":
        return this.lowerBinOpExpr(expr, expectedType);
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
      case "Assign":
        return this.lowerAssignExpr(expr);
      case "If":
        return this.lowerIfExpr(expr);
      case "While":
        return this.lowerWhileExpr(expr);
      case "For":
        return this.lowerForExpr(expr);
      case "Loop":
        return this.lowerLoopExpr(expr, expectedType);
      case "Match":
        return this.lowerMatchExpr(expr);
      case "Block":
        return this.lowerBlockExpr(expr);
      case "Return":
        return this.lowerReturnExpr(expr);
      case "Break":
        return this.lowerBreakExpr(expr);
      case "Continue":
        return this.lowerContinueExpr(expr);
      case "Raise":
        return this.lowerRaiseExpr(expr);
      case "Panic":
        return this.lowerPanicExpr(expr);
      case "Try":
        return this.lowerTryExpr(expr);
      case "Handle":
        return this.lowerHandleExpr(expr);
      case "Unsafe":
        return this.lowerUnsafeExpr(expr);
      case "Await":
        return this.lowerAwaitExpr(expr);
      case "Spawn":
        return this.lowerSpawnExpr(expr);
      case "Closure":
        return this.lowerClosureExpr(expr);
      case "AsyncBlock":
        return this.lowerAsyncBlockExpr(expr);
      case "With":
        return this.lowerWithExpr(expr);
      case "Tuple":
        return this.lowerTupleExpr(expr, expectedType);
      case "Array":
        return this.lowerArrayExpr(expr, expectedType);
      case "ArrayComprehension":
        return this.lowerArrayComprehensionExpr(expr, expectedType);
      case "AnonStruct":
        return this.lowerAnonStructExpr(expr, expectedType);
      case "StructExpr":
        return this.lowerStructExpr(expr);
      case "Range":
        return this.lowerRangeExpr(expr);
      case "Cast":
        return this.lowerCastExpr(expr);
      case "TypeCheck":
        return this.lowerTypeCheckExpr(expr);
      case "Pipeline":
        return this.lowerPipelineExpr(expr);
      case "Ref":
        return this.lowerRefExpr(expr);
      case "Deref":
        return this.lowerDerefExpr(expr);
      case "Move":
        return this.lowerMoveExpr(expr);
      case "Quote":
        return this.lowerQuoteExpr(expr);
      case "Unquote":
        // Phase 3 item 6 / gate: ordinary Unquote outside Quote is an
        // internal compiler error and a tainted query result — not an
        // expansion mechanism and not a Null placeholder.
        this.diagnostics.push({
          code: "E0400",
          message: `internal compiler error: Unquote reached MIR lowering outside Quote; expand via ctfe_eval during typecheck_body`,
          span: expr.span,
          trace: `Fatal MIR lowering error: residual Unquote outside QuoteExpander delegation`,
        });
        return this.makeConstOperand({
          kind: "Null",
          type: this.interner.intern(errorType()),
        });
      case "ErrorExpr":
        return this.makeConstOperand({ kind: "Null", type: this.interner.intern(errorType()) });
    }
  }

  /**
   * Lower `quote do … end` by delegating to {@link QuoteExpander.compileQuote}
   *. No quote-specific state is retained on
   * CfgBuilder beyond constructing the {@link QuoteMirEmitter} adapter.
   *
   * @param expr - The quote expression.
   * @returns Operand holding the final typed handle / AstList local.
   */
  private lowerQuoteExpr(expr: Extract<Expr, { kind: "Quote" }>): Operand {
    const category = resolveQuoteCategory(
      this.typedBody?.exprTyping.get(expr)?.quoteCategory ?? null,
    );
    return this.quoteExpander.compileQuote(expr, category, this.makeQuoteMirEmitter(category));
  }

  /**
   * Build the typed MIR-emission adapter used by {@link QuoteExpander}
   * item 12).
   *
   * Quote expressions have the corresponding `core.meta.ast` opaque
   * type (`Expr`, `Decl`, `TypeNode`, …). Typing those temps as
   * `{ kind: "Error" }` poisons every meta fun's MIR, so CTFE of any
   * `quote` cannot be a well-typed `mir_of` result (Master Plan §12).
   *
   * @param category - Quote category from Phase 7.
   * @returns Quote MIR emitter bound to this CfgBuilder.
   */
  private makeQuoteMirEmitter(category: QuoteCategory): QuoteMirEmitter {
    const handleTypeId: TypeId = this.astOpaqueHandleTypeId(category);
    const voidTid: TypeId = this.interner.intern(voidType());
    return {
      allocTemp: (typeId: TypeId): LocalId => this.allocLocal(typeId),
      emitAssign: (dest: LocalId, rvalue: Rvalue): void => {
        this.emitAssign(place(dest), rvalue);
      },
      emitArenaConstruct: (
        category: QuoteCategoryCodeValue,
        variant: string,
        fields: readonly Operand[],
        dest: LocalId,
        span: SourceSpan,
      ): void => {
        const nextBlock: number = this.allocBlockId();
        this.callCount += 1;
        this.pushInstr({
          kind: "Call",
          dest: place(dest),
          func: this.makeGlobalRefOperand(AST_ARENA_CONSTRUCT_DEFID, voidTid),
          args: [
            this.makeConstOperand({
              kind: "Int",
              value: BigInt(category),
              type: voidTid,
            }),
            this.makeConstOperand({ kind: "Str", value: variant }),
            ...fields,
          ],
          next: makeBlockId(nextBlock),
          unwind:
            this.currentUnwindBlockId !== null ? makeBlockId(this.currentUnwindBlockId) : null,
          span,
        });
        this.finishBlock();
        this.currentBlockId = nextBlock;
        this.currentInstrs = [];
      },
      lowerUnquoteExpr: (inner: Expr): Operand => this.lowerExpr(inner),
      constInt: (value: bigint, typeId: TypeId): Operand =>
        this.makeConstOperand({ kind: "Int", value, type: typeId }),
      constStr: (value: string): Operand => this.makeConstOperand({ kind: "Str", value }),
      constBool: (value: boolean): Operand => this.makeConstOperand({ kind: "Bool", value }),
      constNull: (typeId: TypeId): Operand => this.makeConstOperand({ kind: "Null", type: typeId }),
      constBytes: (value: Uint8Array): Operand => this.makeConstOperand({ kind: "Bytes", value }),
      reportDiagnostic: (code: string, message: string, span: SourceSpan): void => {
        this.diagnostics.push({
          code,
          message,
          span,
          trace: `QuoteExpander MIR emission diagnostic`,
        });
      },
      handleTypeId,
      voidTypeId: voidTid,
      arenaConstructDefId: AST_ARENA_CONSTRUCT_DEFID,
    };
  }

  /**
   * Intern the `core.meta.ast` opaque type for a quote category
   * (Spec §11.6). Look up in the meta fun's module, then `core.meta.ast`.
   *
   * @param category - Quote category.
   * @returns TypeId of the matching opaque type.
   */
  private astOpaqueHandleTypeId(category: QuoteCategory): TypeId {
    const typeName: string =
      category === "DeclIdent" ? "Ident" : category === "AstList" ? "AstList" : category;
    const local: LookupResult<ScopeBinding> = this.lookupModuleScope("type", typeName);
    if (local.ok) {
      return this.internAstOpaque(local.value.defId, category);
    }
    const namespaces: readonly string[] = ["core.meta.ast", "core.meta", "core"];
    for (const ns of namespaces) {
      const scope = this.signatureChecker.defTableRef.lookupModuleNamespace(ns);
      if (scope === undefined) {
        continue;
      }
      const binding = scope.lookupLocal("type", typeName);
      if (binding !== null) {
        return this.internAstOpaque(binding.defId, category);
      }
    }
    this.diagnostics.push({
      code: "E0400",
      message: `quote lowering: core.meta.ast opaque type '${typeName}' is not in scope`,
      span: SYNTHETIC_SPAN,
      trace: `astOpaqueHandleTypeId(${category})`,
    });
    return this.interner.intern(errorType());
  }

  /**
   * Intern an AST-handle Opaque TypeRepr, with `AstList[Expr]` when
   * the category is a list.
   *
   * @param defId    - Opaque type DefId.
   * @param category - Quote category.
   * @returns Interned TypeId.
   */
  private internAstOpaque(defId: DefId, category: QuoteCategory): TypeId {
    if (category !== "AstList") {
      return this.interner.intern({ kind: "Opaque", defId, args: [] });
    }
    const exprTid: TypeId = this.astOpaqueHandleTypeId("Expr");
    return this.interner.intern({ kind: "Opaque", defId, args: [exprTid] });
  }

  /**
   * Infer the `TypeId` of an integer literal based on its suffix.
   *
   * @param expr - The integer literal.
   * @returns The inferred `TypeId`.
   */
  private inferIntLitType(expr: {
    readonly value: bigint;
    readonly suffix: string | null;
  }): TypeId {
    if (expr.suffix !== null) {
      const suffixMap: ReadonlyMap<string, TypeRepr> = new Map([
        ["i8", { kind: "Primitive", prim: "I8" }],
        ["i16", { kind: "Primitive", prim: "I16" }],
        ["i32", { kind: "Primitive", prim: "I32" }],
        ["i64", { kind: "Primitive", prim: "I64" }],
        ["i128", { kind: "Primitive", prim: "I128" }],
        ["u8", { kind: "Primitive", prim: "U8" }],
        ["u16", { kind: "Primitive", prim: "U16" }],
        ["u32", { kind: "Primitive", prim: "U32" }],
        ["u64", { kind: "Primitive", prim: "U64" }],
        ["u128", { kind: "Primitive", prim: "U128" }],
        ["isize", { kind: "Primitive", prim: "Isize" }],
        ["usize", { kind: "Primitive", prim: "Usize" }],
        ["nat", { kind: "Opaque", defId: BUILTINS_BY_NAME.get("Nat")!.defId, args: [] }],
      ]);
      const t: TypeRepr | undefined = suffixMap.get(expr.suffix.toLowerCase());
      if (t !== undefined) {
        return this.interner.intern(t);
      }
    }
    return this.interner.intern({ kind: "Primitive", prim: "I64" });
  }

  /**
   * Infer the `TypeId` of a float literal based on its suffix.
   *
   * @param expr - The float literal.
   * @returns The inferred `TypeId`.
   */
  private inferFloatLitType(expr: { readonly suffix: string | null }): TypeId {
    if (expr.suffix !== null && expr.suffix.toLowerCase() === "f32") {
      return this.interner.intern({ kind: "Primitive", prim: "F32" });
    }
    return this.interner.intern({ kind: "Primitive", prim: "F64" });
  }

  /**
   * Infer the `TypeId` of an expression. Used to allocate correctly-typed
   * temporaries without a full bidirectional typechecker pass.
   *
   * @param expr - The expression.
   * @returns The inferred `TypeId` (or `Error` if unresolvable).
   */
  private inferExprType(expr: Expr): TypeId {
    // Prefer Phase 7 typed facts when available.
    const typed: TypeId | undefined = this.typedBody?.exprTyping.get(expr)?.typeId;
    if (typed !== undefined) {
      return typed;
    }
    switch (expr.kind) {
      case "IntLit":
        return this.inferIntLitType(expr);
      case "FloatLit":
        return this.inferFloatLitType(expr);
      case "StringLit":
        return this.interner.intern({ kind: "Primitive", prim: "U8" });
      case "ByteLit":
        return this.interner.intern({ kind: "Primitive", prim: "U8" });
      case "CharLit":
        return this.interner.intern({ kind: "Primitive", prim: "Char" });
      case "BoolLit":
        return this.interner.intern({ kind: "Primitive", prim: "Bool" });
      case "Path":
        return this.inferPathType(expr.path);
      case "Ref":
        return this.interner.intern({
          kind: "Ref",
          inner: this.inferExprType(expr.expr),
          mutable: expr.mutable,
        });
      case "Cast":
        // `expr as TargetType`: the cast's result type is the explicitly
        // specified target type. Resolve it via `resolveTypeNode`.
        return this.resolveTypeNode(expr.targetType);
      case "StructExpr":
        // `TypeName { field: value, ... }`: the struct literal's type
        // is the named struct type. Resolve it via `resolvePathTypeId`
        // (mirrors `lowerStructExpr`'s allocation logic).
        return this.resolvePathTypeId(expr.path);
      case "Deref": {
        const innerType: TypeId = this.inferExprType(expr.expr);
        const innerRepr: TypeRepr = this.interner.resolve(innerType);
        if (innerRepr.kind === "Ref" || innerRepr.kind === "Ptr") {
          return innerRepr.inner;
        }
        if (innerRepr.kind === "Fn") {
          return innerType;
        }
        return this.interner.intern(errorType());
      }
      case "Move":
      case "TypeCheck":
      case "Pipeline":
        return this.interner.intern(errorType());
      case "Range": {
        // Spec §7.8: `a..b` → `Range`, `a..=b` → `RangeInclusive`.
        const rangeName: string = expr.inclusive ? "RangeInclusive" : "Range";
        return this.resolveNamedTypeId(rangeName);
      }
      case "Array": {
        // Array literal `[e1, e2, ...]`. Infer the element type from
        // the first element (Aster arrays are homogeneous) and the
        // length from `elems.length`. This is critical for
        // `lowerForExpr`'s primitive-iterable detection: without
        // the correct Array type, the for-loop lowering falls back
        // to the synthetic const-true condition, causing infinite
        // loops at runtime.
        const elems: readonly Expr[] = expr.elems;
        if (elems.length === 0) {
          // Empty array: element type unknown. Return Error.
          return this.interner.intern(errorType());
        }
        const elemType: TypeId = this.inferExprType(elems[0]!);
        return this.interner.intern({
          kind: "Array",
          elem: elemType,
          length: BigInt(elems.length),
        });
      }
      case "FieldAccess":
        return this.inferFieldAccessType(expr);
      case "Call":
        return this.inferCallType(expr);
      case "MethodCall":
        return this.inferMethodCallType(expr);
      case "Try":
        // `try expr` (Spec §7.4 error propagation) has the same
        // surface type as `expr` — the `try` operator affects only
        // control flow (raising on error), not the value's type.
        // Delegate to the inner expression's type inference.
        return this.inferExprType(expr.expr);
      case "BinOp": {
        // Arithmetic / bitwise BinOps have the same surface type as
        // their left operand (Spec §7.7 primitive ops; overloaded ops
        // are rewritten to Calls before this path). Comparisons and
        // logical ops yield `Bool`. Returning `Error` here previously
        // forced `let diff = opts.width - text_len` (and similar) to
        // allocate Error-typed locals that codegen then "recovered" as
        // the field-access *base* type (`FormatOptions*`) instead of
        // the projected field type (`Usize`), producing invalid C such
        // as pointer division in `Formatter.write_padded`.
        const mirOp: BinaryOp = astBinOpToMir(expr.op);
        const isComparison: boolean =
          mirOp === "Eq" ||
          mirOp === "Ne" ||
          mirOp === "Lt" ||
          mirOp === "Le" ||
          mirOp === "Gt" ||
          mirOp === "Ge";
        const isLogical: boolean = mirOp === "And" || mirOp === "Or";
        if (isComparison || isLogical) {
          return this.interner.intern(primType("Bool"));
        }
        return this.inferExprType(expr.lhs);
      }
      case "UnaryOp": {
        if (expr.op === "*") {
          const innerType: TypeId = this.inferExprType(expr.operand);
          const innerRepr: TypeRepr = this.interner.resolve(innerType);
          if (innerRepr.kind === "Ref" || innerRepr.kind === "Ptr") {
            return innerRepr.inner;
          }
          if (innerRepr.kind === "Fn") {
            return innerType;
          }
        }
        // Spec §18: prefix `ref` / `mut` yield reference types.
        if (expr.op === "ref" || expr.op === "mut") {
          return this.interner.intern({
            kind: "Ref",
            inner: this.inferExprType(expr.operand),
            mutable: expr.op === "mut",
          });
        }
        // Parser emits dedicated `Spawn` / `Await` nodes; keep UnaryOp
        // forms typed the same way if they appear (Spec §12.1 / §12.2).
        if (expr.op === "spawn") {
          return this.inferSpawnType(this.inferExprType(expr.operand), expr.span);
        }
        if (expr.op === "await") {
          return this.inferAwaitType(this.inferExprType(expr.operand));
        }
        return this.interner.intern(errorType());
      }
      case "Await":
        return this.inferAwaitType(this.inferExprType(expr.expr));
      case "Spawn":
        return this.inferSpawnType(this.inferExprType(expr.expr), expr.span);
      case "Index":
      case "Assign":
      case "If":
      case "While":
      case "For":
      case "Loop":
      case "Match":
      case "Unsafe":
      case "Return":
      case "Break":
      case "Continue":
      case "Raise":
      case "Panic":
      case "Handle":
      case "Closure":
      case "With":
      case "ArrayComprehension":
      case "AnonStruct":
      case "Quote":
      case "Unquote":
      case "ErrorExpr":
        return this.interner.intern(errorType());
      case "AsyncBlock": {
        const payload: TypeId = this.trailingBlockExprType(expr.body);
        return this.makeTaskType(payload);
      }
      case "Block":
        return this.trailingBlockExprType(expr.stmts);
      case "Tuple": {
        const elemTypes: TypeId[] = expr.elems.map((e: Expr): TypeId => this.inferExprType(e));
        return this.interner.intern({
          kind: "Tuple",
          elems: elemTypes,
        });
      }
    }
  }

  /**
   * Infer the `TypeId` of a path expression.
   *
   * @param path - The path.
   * @returns The inferred `TypeId`.
   */
  private inferPathType(path: Path): TypeId {
    if (path.segments.length === 1) {
      const name: string = path.segments[0]!.name;
      const local: LocalId | undefined = this.lookupLocal(name, path.segments[0]!.hygieneId);
      if (local !== undefined) {
        const decl: LocalDecl | undefined = this.locals[local];
        if (decl !== undefined) {
          let currentType: TypeId = decl.type;
          const generics: readonly GenericArg[] = path.segments[0]!.generics;
          if (generics.length > 0) {
            for (const ga of generics) {
              let indexExpr: Expr;
              if (ga.kind === "Type") {
                indexExpr = {
                  kind: "Path",
                  path: ga.ty.kind === "Path" ? ga.ty.path : { segments: [], span: ga.ty.span },
                  span: ga.ty.span,
                };
              } else if (ga.kind === "Expr") {
                indexExpr = ga.expr;
              } else {
                continue;
              }
              const isRange: boolean = indexExpr.kind === "Range";
              let repr: TypeRepr = this.interner.resolve(currentType);
              let wasPtr = false;
              while (repr.kind === "Ref" || repr.kind === "Ptr" || repr.kind === "MutBypass") {
                if (repr.kind === "Ptr") {
                  wasPtr = true;
                }
                repr = this.interner.resolve(repr.inner);
              }
              const resolvedRepr = repr;
              let elemType: TypeId;
              if (wasPtr) {
                elemType = this.interner.intern(resolvedRepr);
              } else if (resolvedRepr.kind === "Array") {
                elemType = resolvedRepr.elem;
              } else if (resolvedRepr.kind === "Span") {
                elemType = resolvedRepr.elem;
              } else {
                elemType = this.interner.intern(errorType());
              }

              if (isRange) {
                currentType = this.interner.intern({
                  kind: "Span",
                  elem: elemType,
                });
              } else {
                currentType = elemType;
              }
            }
          }
          return currentType;
        }
      }
      // Top-level const/static (and other value bindings). Must match
      // {@link lowerPathExpr}: without this, `ref T` for a module
      // `const T: Usize` infers `Ref(Error)`, so Tier-2 `Display::fmt`
      // cannot resolve `Usize::fmt` after `@implicit_unquote` expansion.
      // Nested `const`/`static` declarations (Spec §6.3) must also match
      // {@link lowerPathExpr}'s inline rule: the reference's type is the
      // declaration's annotated type.
      const nestedDeclRes: LookupResult<Decl> = this.lookupNestedValueDecl(name);
      if (nestedDeclRes.ok) {
        const nested: Decl = nestedDeclRes.value;
        if (nested.kind === "Const" || nested.kind === "Static") {
          return this.resolveTypeNode(nested.ty);
        }
      }
      const valueBinding = this.lookupModuleScope("value", name);
      if (valueBinding.ok) {
        const sig: Signature = this.signatureChecker.signatureOf(valueBinding.value.defId);
        if (sig.kind === "const" || sig.kind === "static") {
          return this.interner.intern(sig.selfType);
        }
      }
    }
    // 2-segment path: `local.field`. Handle both builtin intrinsic
    // field access on Span/Bytes (e.g. `bytes.len` → `Usize`) and
    // user-defined aggregate field access (e.g. `self.cap` → `Usize`
    // for `String.cap`). Per Spec §4.1, `Span[T]` is a fat-pointer
    // view `{ data_ptr, len }` and `Bytes` is structurally
    // `Span[U8]`. The `len` field yields `Usize`. This mirrors the
    // typechecker's `tryBuiltinIntrinsicField` helper. For struct/
    // enum/union fields, the field's declared type is recovered via
    // the signature checker (mirrors `checkFieldAccess` in
    // ExprChecker.ts and `inferFieldAccessType` above).
    if (path.segments.length === 2) {
      const firstName: string = path.segments[0]!.name;
      const fieldName: string = path.segments[1]!.name;
      // The root may be a module-level (or body-nested)
      // `const`/`static` — Phase 7 resolves `P.a` against the const's
      // declared type, so this inference mirror must too. Must match
      // {@link lowerPathExpr}'s global-root rule.
      const local: LocalId | undefined = this.lookupLocal(firstName, path.segments[0]!.hygieneId);
      let rootType: TypeId | undefined = local !== undefined ? this.locals[local]?.type : undefined;
      if (rootType === undefined) {
        const globalRootRes: LookupResult<TypeId> = this.lowerGlobalFieldPathRootType(firstName);
        if (globalRootRes.ok) {
          rootType = globalRootRes.value;
        }
      }
      if (rootType !== undefined) {
        {
          let baseRepr: TypeRepr = this.interner.resolve(rootType);
          // Strip Ref / Ptr / MutBypass to access the underlying
          // type's fields (Spec §6.6 auto-deref).
          while (
            baseRepr.kind === "Ref" ||
            baseRepr.kind === "Ptr" ||
            baseRepr.kind === "MutBypass"
          ) {
            baseRepr = this.interner.resolve(baseRepr.inner);
          }
          // Span[T] intrinsic field access.
          if (baseRepr.kind === "Span") {
            if (fieldName === "len") {
              return this.interner.intern(primType("Usize"));
            }
            if (fieldName === "ptr" || fieldName === "data_ptr") {
              return this.interner.intern({ kind: "Ptr", inner: baseRepr.elem });
            }
            return this.interner.intern(errorType());
          }
          // User-defined aggregate field access: Struct / Enum /
          // Union / Opaque. Look up the field via the signature
          // checker and substitute generic type arguments.
          if (
            baseRepr.kind === "Struct" ||
            baseRepr.kind === "Enum" ||
            baseRepr.kind === "Union" ||
            baseRepr.kind === "Opaque"
          ) {
            const sig: Signature = this.signatureChecker.signatureOf(baseRepr.defId);
            const fieldInfo = sig.fields.find((fi) => fi.name === fieldName);
            if (fieldInfo !== undefined) {
              if (baseRepr.args.length > 0 && sig.genericParams.length > 0) {
                const substRepr: TypeRepr = this.signatureChecker.substituteTypeVars(
                  fieldInfo.ty,
                  sig.genericParams,
                  baseRepr.args,
                );
                return this.interner.intern(substRepr);
              }
              return this.interner.intern(fieldInfo.ty);
            }
          }
          // StructRecord field access.
          if (baseRepr.kind === "StructRecord") {
            const fieldTy: TypeId | undefined = baseRepr.fields.get(fieldName);
            if (fieldTy !== undefined) {
              return fieldTy;
            }
          }
        }
      }
    }
    // 2-segment path where the first segment is a TYPE name (not a
    // local). This covers:
    //  - Enum variant constructor: `EnumName.variantName` — the
    //    variant injects to the parent enum type (Spec §8.5 line 696).
    //  - Static method / associated constant: `TypeName.methodName` —
    //    looked up via the enclosing module's `extendStaticMethods`
    //    map (populated during Phase 4) keyed by
    //    `${typeDefId}::${methodName}`.
    // Without this, `MemoryOrder.acquire.to_i32()` would fail at the
    // `MemoryOrder.acquire` step (returning Error), causing the
    // `to_i32` method resolution to fail and the C codegen to emit
    // `/* unknown callee */ 0`.
    if (path.segments.length === 2) {
      const typeName: string = path.segments[0]!.name;
      const valueName: string = path.segments[1]!.name;
      const typeDefRes: LookupResult<DefId> = this.resolveNamedTypeDefId(
        typeName,
        path.segments[0]!.originModuleId ?? path.segments[1]!.originModuleId,
      );
      if (typeDefRes.ok) {
        const sig: Signature = this.signatureChecker.signatureOf(typeDefRes.value);
        if (sig.kind === "enum") {
          // Enum variant constructor: variant injection applies, so
          // the value's type is the parent enum type.
          void valueName;
          return this.interner.intern(sig.selfType);
        }
        // Static method / associated constant on a struct / union.
        // Look up via the `extendStaticMethods` map.
        const key: string = `${typeDefRes.value as number}::${valueName}`;
        const staticMethodDefId: DefId | undefined = this.extendStaticMethods.get(key);
        if (staticMethodDefId !== undefined) {
          const methodSig: Signature = this.signatureChecker.signatureOf(staticMethodDefId);
          if (methodSig.returnType !== null) {
            return this.interner.intern(methodSig.returnType);
          }
        }
      }
    }
    return this.interner.intern(errorType());
  }

  /**
   * Infer the type of a `FieldAccess` expression (`expr.field`) for
   * the purpose of typing BinOp/UnaryOp/let/var result locals.
   *
   * This mirrors the body typechecker's `checkFieldAccess`
   * (ExprChecker.ts) but operates on the MIR builder's local scope
   * (via {@link inferExprType} for the base expression) rather than
   * the body typechecker's binding scope.
   *
   * The inferred type is used by {@link lowerBinOpExpr} (for
   * arithmetic/bitwise/shift operator result types) and by
   * {@link lowerLetStmt}/{@link lowerVarStmt} (for local type
   * inference when no explicit type annotation is present). Without
   * this, FieldAccess expressions would fall through to `Error`, which
   * the C codegen now fails closed on (F0903 — the former
   * operand-type guessing recovery was removed),
   * so a legal `self.cap * 2` would ICE instead of compiling.
   *
   * Handles the same set of composite types as `checkFieldAccess`:
   *  - `Struct`/`Enum`/`Union`/`Opaque`: looks up the field via the
   *    signature checker and substitutes generic type arguments.
   *  - `Span[T]`: returns `Usize` for `.len`/`.ptr`/`.data_ptr`.
   *  - `StructRecord`: looks up the field in the inline field map.
   *  - `Tuple`: returns the element at the numeric index.
   *
   * Strips `Ref`/`Ptr`/`MutBypass` wrappers from the base type
   * before resolving the field, mirroring the auto-deref semantics
   * of Spec §6.6.
   *
   * @param expr - The FieldAccess expression.
   * @returns The field's type, or `Error` if the base type is not a
   *          composite or the field doesn't exist.
   */
  private inferFieldAccessType(expr: Extract<Expr, { kind: "FieldAccess" }>): TypeId {
    const baseTypeId: TypeId = this.inferExprType(expr.base);
    let baseRepr: TypeRepr = this.interner.resolve(baseTypeId);
    if (baseRepr.kind === "Error") {
      return baseTypeId;
    }
    // Strip Ref / Ptr / MutBypass to reach the underlying composite.
    // Per Spec §6.6, field access auto-dereferences through references
    // and mutable bindings.
    while (baseRepr.kind === "Ref" || baseRepr.kind === "Ptr" || baseRepr.kind === "MutBypass") {
      baseRepr = this.interner.resolve(baseRepr.inner);
    }
    const fieldName: string = expr.field.kind === "Name" ? expr.field.name : "_";
    // Span[T] intrinsic field access (mirrors `tryBuiltinIntrinsicField`
    // in ExprChecker.ts and `inferPathType`'s Span handling above).
    if (baseRepr.kind === "Span") {
      if (fieldName === "len") {
        return this.interner.intern(primType("Usize"));
      }
      if (fieldName === "ptr" || fieldName === "data_ptr") {
        // The data pointer has type `T*` (pointer to the element type).
        return this.interner.intern({ kind: "Ptr", inner: baseRepr.elem });
      }
      return this.interner.intern(errorType());
    }
    if (
      baseRepr.kind === "Struct" ||
      baseRepr.kind === "Enum" ||
      baseRepr.kind === "Union" ||
      baseRepr.kind === "Opaque"
    ) {
      const sig: Signature = this.signatureChecker.signatureOf(baseRepr.defId);
      const fieldInfo = sig.fields.find((fi) => fi.name === fieldName);
      if (fieldInfo === undefined) {
        return this.interner.intern(errorType());
      }
      // Substitute generic type arguments into the field's declared
      // type (mirrors `checkFieldAccess`'s substitution path).
      if (baseRepr.args.length > 0 && sig.genericParams.length > 0) {
        const substRepr: TypeRepr = this.signatureChecker.substituteTypeVars(
          fieldInfo.ty,
          sig.genericParams,
          baseRepr.args,
        );
        return this.interner.intern(substRepr);
      }
      return this.interner.intern(fieldInfo.ty);
    }
    if (baseRepr.kind === "StructRecord") {
      const fieldTy: TypeId | undefined = baseRepr.fields.get(fieldName);
      if (fieldTy !== undefined) {
        return fieldTy;
      }
      return this.interner.intern(errorType());
    }
    if (baseRepr.kind === "Tuple") {
      const idx: number = parseInt(fieldName, 10);
      if (!Number.isNaN(idx) && idx >= 0 && idx < baseRepr.elems.length) {
        return baseRepr.elems[idx]!;
      }
    }
    return this.interner.intern(errorType());
  }

  /**
   * Extract explicit generic type arguments from a Call expression's
   * callee path (e.g. the `[I32]` in `with_c_path[I32](path, closure)`).
   *
   * Per Spec §18 `PathSegment ::= (Identifier | "Self") GenericArgs?`,
   * a path segment may carry explicit generic arguments. When the
   * callee is a `Path` whose last segment has `Type`-kind generic
   * args, those args are resolved to `TypeId`s via
   * {@link resolveTypeNode}.
   *
   * `Expr`-kind generic args (const generics, e.g. the `4` in
   * `Matrix[F32, 4, 4]`) are resolved by extracting the
   * expression's type via {@link inferExprType}. The concrete
   * const value is embedded in the monomorphized TypeRepr (e.g.
   * `Array { elem: F32, length: 4 }`); the CfgBuilder only needs
   * the type for its local inference fallback path.
   *
   * @param callee - The Call's callee expression.
   * @returns An array of explicit `TypeId`s (empty when the callee is
   *          not a Path or the last segment has no generics).
   */
  private extractExplicitCallTypeArgs(callee: Expr): TypeId[] {
    if (callee.kind !== "Path") {
      return [];
    }
    const path: Path = callee.path;
    if (path.segments.length === 0) {
      return [];
    }
    const lastSegment: PathSegment = path.segments[path.segments.length - 1]!;
    if (lastSegment.generics.length === 0) {
      return [];
    }
    const typeArgs: TypeId[] = [];
    for (const g of lastSegment.generics) {
      if (g.kind === "Type") {
        typeArgs.push(this.resolveTypeNode(g.ty));
      } else if (g.kind === "Expr") {
        // Const generic argument: extract the expression's type for
        // the inference fallback path. The concrete value is handled
        // by the monomorphizer (Phase 9). For side-effect-free
        // expressions (literals, paths), inferExprType is safe.
        typeArgs.push(this.inferExprType(g.expr));
      } else {
        typeArgs.push(this.interner.intern(errorType()));
      }
    }
    return typeArgs;
  }

  /**
   * Encode explicit generic arguments on a Call's callee `GlobalRef`
   * type so Phase 9 can recover const-generic values from MIR `Call`
   * (Master Plan §14.1 Call has no extra field; §12.5 requires const
   * substitution).
   *
   * Type arguments intern as themselves. Integer const arguments intern
   * as `Array` types whose `length` is the literal value.
   *
   * @param calleeDefId - Resolved callee.
   * @param callee      - Call callee expression (Path with generics).
   * @returns Encoded TypeId, or Void when there are no explicit args.
   */
  private calleeInstantiationFnType(calleeDefId: DefId, callee: Expr): TypeId {
    const voidTid: TypeId = this.interner.intern(voidType());
    if (callee.kind !== "Path") {
      return voidTid;
    }
    const path: Path = callee.path;
    if (path.segments.length === 0) {
      return voidTid;
    }
    const lastSegment: PathSegment = path.segments[path.segments.length - 1]!;
    if (lastSegment.generics.length === 0) {
      return voidTid;
    }
    const sig: Signature = this.signatureChecker.signatureOf(calleeDefId);
    if (sig.genericParams.length === 0) {
      return voidTid;
    }
    const encoded: TypeId[] = [];
    const n: number = Math.min(sig.genericParams.length, lastSegment.generics.length);
    for (let i: number = 0; i < n; i += 1) {
      const g = lastSegment.generics[i]!;
      if (g.kind === "Type") {
        encoded.push(this.resolveTypeNode(g.ty));
      } else if (g.kind === "Expr" && g.expr.kind === "IntLit") {
        encoded.push(
          this.interner.intern({
            kind: "Array",
            elem: this.inferExprType(g.expr),
            length: g.expr.value,
          }),
        );
      } else if (g.kind === "Expr" && g.expr.kind === "BoolLit") {
        encoded.push(
          this.interner.intern({
            kind: "Array",
            elem: this.interner.intern(primType("Bool")),
            length: g.expr.value ? 1n : 0n,
          }),
        );
      } else {
        encoded.push(voidTid);
      }
    }
    if (encoded.length === 0) {
      return voidTid;
    }
    if (encoded.length === 1) {
      return encoded[0]!;
    }
    return this.interner.intern({ kind: "Tuple", elems: encoded });
  }

  /**
   * Look up an enclosing `const` generic parameter by source name.
   *
   * @param name - Identifier (`N` in `const N: Usize`).
   * @returns The param DefId and its declared TypeId, or `NotFound`.
   */
  private enclosingConstGeneric(
    name: string,
  ): LookupResult<{ readonly defId: DefId; readonly typeId: TypeId }> {
    if (this.decl === null || this.decl.generics === null || this.defId === null) {
      return notFound<{ readonly defId: DefId; readonly typeId: TypeId }>();
    }
    let constTy: TypeNode | null = null;
    for (const p of this.decl.generics.params) {
      if (p.kind !== "Const" || p.name.kind !== "Name" || p.name.name !== name) {
        continue;
      }
      constTy = p.ty;
      break;
    }
    if (constTy === null) {
      return notFound<{ readonly defId: DefId; readonly typeId: TypeId }>();
    }
    const funSig: Signature = this.signatureChecker.signatureOf(this.defId);
    for (const gp of funSig.genericParams) {
      const gpEntry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(gp);
      if (gpEntry !== undefined && gpEntry.name === name) {
        return ok({ defId: gp, typeId: this.resolveTypeNode(constTy) });
      }
    }
    return notFound<{ readonly defId: DefId; readonly typeId: TypeId }>();
  }

  /**
   * Resolve the explicit generic type arguments of a `MethodCall`
   * expression (e.g. the `[I32]` in `recv.method[I32](args)`).
   *
   * Per Spec §18, method calls may carry explicit generic arguments
   * via the `MethodCall.generics` field. When present, the `Type`-
   * kind args bind positionally to the method's generic params and
   * override positional inference from argument types.
   *
   * @param generics - The MethodCall's `GenericArgs | null`.
   * @returns An array of explicit `TypeId`s (empty when `generics`
   *          is null or contains no args).
   */
  private extractExplicitMethodCallTypeArgs(generics: GenericArgs | null): TypeId[] {
    if (generics === null) {
      return [];
    }
    if (generics.args.length === 0) {
      return [];
    }
    const typeArgs: TypeId[] = [];
    for (const g of generics.args) {
      if (g.kind === "Type") {
        typeArgs.push(this.resolveTypeNode(g.ty));
      } else if (g.kind === "Expr") {
        // Const generic argument: extract the expression's type.
        // The concrete value is handled by the monomorphizer (Phase 9).
        typeArgs.push(this.inferExprType(g.expr));
      } else {
        typeArgs.push(this.interner.intern(errorType()));
      }
    }
    return typeArgs;
  }

  /**
   * Compute the instantiated generic type arguments for a generic
   * callee, combining explicit type args (from the path's generics
   * or the MethodCall's `generics` field) with positional inference
   * from argument types.
   *
   * Explicit args override inferred bindings positionally: when
   * `explicitArgs[i]` is present and not `Error`, it is used in
   * place of `inferredArgs[i]`. This implements the Spec §6.6
   * bidirectional inference rule: explicit type annotations take
   * precedence over inferred types.
   *
   * @param calleeSig    - The generic function's signature.
   * @param argTypeIds   - The inferred TypeIds of the call's arguments
   *                       (parallel to `calleeSig.params`).
   * @param explicitArgs - Explicit TypeIds from the path's generics
   *                       (may be shorter than `calleeSig.genericParams`).
   * @returns An array of TypeIds parallel to `calleeSig.genericParams`.
   */
  private computeGenericTypeArgs(
    calleeSig: Signature,
    argTypeIds: readonly TypeId[],
    explicitArgs: readonly TypeId[],
  ): TypeId[] {
    const inferredArgs: TypeId[] = this.inferTypeArgs(calleeSig, argTypeIds);
    if (explicitArgs.length === 0) {
      return inferredArgs;
    }
    // Override inferred bindings with explicit ones positionally.
    // Only override when the explicit arg is a real (non-Error) type;
    // Error explicit args (e.g. from unparseable const generics)
    // defer to the inferred binding.
    const combined: TypeId[] = inferredArgs.map((tid: TypeId, idx: number): TypeId => {
      if (idx < explicitArgs.length) {
        const explicit: TypeId = explicitArgs[idx]!;
        const explicitRepr: TypeRepr = this.interner.resolve(explicit);
        if (explicitRepr.kind !== "Error") {
          return explicit;
        }
      }
      return tid;
    });
    return combined;
  }

  /**
   * Infer the result type of a `Call` expression for the purpose of
   * typing BinOp/let/var result locals.
   *
   * This mirrors the result-type computation in {@link lowerCallExpr}
   * but without the side-effectful lowering (no `pendingInstanceReceiver`
   * mutation, no Call instruction emission). It resolves the callee's
   * DefId via {@link extractCalleeDefId} (when the callee is a direct
   * path call) and queries the signature checker for the declared
   * return type.
   *
   * When the callee is generic, infers the type arguments from the
   * call's argument types and substitutes them into the declared
   * return type (mirrors `lowerCallExpr`'s substitution path).
   *
   * When the callee is a `@derive(RuntimeInfo)` synthesized
   * `Type::info()` accessor, returns the synthesized
   * `StructRecord { fields: Span[U8] }` type.
   *
   * @param expr - The Call expression.
   * @returns The call's result type, or `Error` if the callee cannot
   *          be statically resolved.
   */
  private inferCallType(expr: Extract<Expr, { kind: "Call" }>): TypeId {
    const typedInfo = this.typedBody?.exprTyping.get(expr);
    if (typedInfo !== undefined) {
      return typedInfo.typeId;
    }
    const savedPending: Place | null = this.pendingInstanceReceiver;
    const savedEnumPath: Path | null = this.pendingEnumVariantReceiverPath;
    this.pendingInstanceReceiver = null;
    this.pendingEnumVariantReceiverPath = null;
    const calleeDefIdRes = this.extractCalleeDefId(expr.callee);
    this.pendingInstanceReceiver = savedPending;
    this.pendingEnumVariantReceiverPath = savedEnumPath;
    if (!calleeDefIdRes.ok) {
      return this.interner.intern(errorType());
    }
    const calleeDefId: DefId = calleeDefIdRes.value;
    if (this.typeInfoAccessorCalls.has(calleeDefId)) {
      const u8Type: TypeRepr = primType("U8");
      const spanOfU8: TypeRepr = { kind: "Span", elem: this.interner.intern(u8Type) };
      const fieldsMap: Map<string, TypeId> = new Map();
      fieldsMap.set("fields", this.interner.intern(spanOfU8));
      return this.interner.intern({ kind: "StructRecord", fields: fieldsMap, open: false });
    }
    const sig: Signature = this.signatureChecker.signatureOf(calleeDefId);
    if (sig.returnType === null) {
      return this.interner.intern(errorType());
    }
    let returnType: TypeRepr = sig.returnType;
    if (sig.genericParams.length > 0) {
      const argTypeIds: TypeId[] = expr.args.map((arg: Arg): TypeId =>
        this.inferExprType(arg.expr),
      );
      // Combine positional inference with explicit type args from
      // the callee path's generics (e.g. `with_c_path[I32](...)`).
      // Explicit args override inferred bindings positionally,
      // implementing the Spec §6.6 bidirectional inference rule.
      const explicitArgs: TypeId[] = this.extractExplicitCallTypeArgs(expr.callee);
      const inferredArgs: TypeId[] = this.computeGenericTypeArgs(sig, argTypeIds, explicitArgs);
      if (inferredArgs.length > 0) {
        returnType = this.signatureChecker.substituteTypeVars(
          sig.returnType,
          sig.genericParams,
          inferredArgs,
        );
      }
    }
    return this.interner.intern(returnType);
  }

  /**
   * Infer the result type of a `MethodCall` expression for the
   * purpose of typing BinOp/let/var result locals.
   *
   * This mirrors the result-type computation in
   * {@link lowerMethodCallExpr} but without the side-effectful
   * lowering. It resolves the method's DefId via the same Tier 1
   * hierarchy (inherent instance method → local value-namespace
   * binding → cross-module static-method resolver) and queries the
   * signature checker for the declared return type.
   *
   * @param expr - The MethodCall expression.
   * @returns The method call's result type, or `Error` if the method
   *          cannot be statically resolved.
   */
  private inferMethodCallType(expr: Extract<Expr, { kind: "MethodCall" }>): TypeId {
    const methodName: string = expr.method.kind === "Name" ? expr.method.name : "_";
    // (a) Inherent instance method (Spec §8.4 Tier 1, §8.5).
    const calleeDefIdRes = this.resolveInherentInstanceMethod(expr.receiver, methodName);
    const calleeDefId: DefId | null = calleeDefIdRes.ok ? calleeDefIdRes.value : null;
    // (b) Local value-namespace binding (top-level function or
    // extend-block static method).
    const localBinding: DefId | null =
      calleeDefId !== null
        ? calleeDefId
        : (() => {
            const binding = this.lookupModuleScope("value", methodName);
            return binding.ok ? binding.value.defId : null;
          })();
    // (c) Cross-module static-method resolver.
    const resolvedDefId: DefId | null =
      localBinding !== null
        ? localBinding
        : this.crossModuleStaticMethodResolver("", "", methodName);
    if (resolvedDefId === null) {
      return this.interner.intern(errorType());
    }
    const sig: Signature = this.signatureChecker.signatureOf(resolvedDefId);
    if (sig.returnType === null) {
      return this.interner.intern(errorType());
    }
    let returnType: TypeRepr = sig.returnType;
    if (sig.genericParams.length > 0) {
      const argTypeIds: TypeId[] = expr.args.map((arg: Arg): TypeId =>
        this.inferExprType(arg.expr),
      );
      // Prepend the receiver's type as the first argument type (the
      // method's `self` parameter), mirroring `lowerMethodCallExpr`'s
      // argument list construction.
      const receiverType: TypeId = this.inferExprType(expr.receiver);
      argTypeIds.unshift(receiverType);
      // Combine positional inference with explicit type args from
      // the MethodCall's `generics` field (e.g.
      // `recv.method[I32](args)`). Explicit args override inferred
      // bindings positionally (Spec §6.6 bidirectional inference).
      const explicitArgs: TypeId[] = this.extractExplicitMethodCallTypeArgs(expr.generics);
      const inferredArgs: TypeId[] = this.computeGenericTypeArgs(sig, argTypeIds, explicitArgs);
      if (inferredArgs.length > 0) {
        returnType = this.signatureChecker.substituteTypeVars(
          sig.returnType,
          sig.genericParams,
          inferredArgs,
        );
      }
    }
    return this.interner.intern(returnType);
  }

  /**
   * Infer the generic type arguments for a generic function call by
   * unifying each parameter's declared type (which may contain
   * TypeVars) with the corresponding argument's inferred type.
   *
   * This implements positional type inference: for each
   * (paramType, argType) pair, walk both type representations in
   * parallel. When the parameter type has a TypeVar at a position
   * where the argument type has a concrete type, bind that TypeVar
   * to the concrete type.
   *
   * Used by {@link lowerCallExpr} to compute the instantiated return
   * type of a generic call (e.g. `core.MutBypass.new(false)` returns
   * `MutBypass[Bool]`, not the uninstantiated `MutBypass[T]`).
   *
   * @param calleeSig   - The generic function's signature.
   * @param argTypeIds  - The inferred TypeIds of the call's arguments
   *                      (parallel to `calleeSig.params`).
   * @returns An array of inferred TypeIds, parallel to
   *          `calleeSig.genericParams`. Entries that could not be
   *          inferred default to the `Error` type.
   */
  private inferTypeArgs(calleeSig: Signature, argTypeIds: readonly TypeId[]): TypeId[] {
    const genericParams: readonly DefId[] = calleeSig.genericParams;
    // The binding map: TypeVar id → inferred TypeId.
    const bindings: Map<number, TypeId> = new Map();
    const params: readonly ParamInfo[] = calleeSig.params;
    const argCount: number = Math.min(params.length, argTypeIds.length);
    for (let i: number = 0; i < argCount; i++) {
      const paramRepr: TypeRepr = params[i]!.ty;
      const argTypeId: TypeId = argTypeIds[i]!;
      this.unifyForInference(paramRepr, argTypeId, genericParams, bindings);
    }
    // Unbound params stay TypeVars so explicit generics / return-type
    // unification can fill them. Defaulting to `{ kind: "Error" }`
    // poisons MIR locals and reaches codegen as `F0906` (Master Plan
    // §6.3) — e.g. `sum_range[T](n: Usize) -> T` where `T`
    // does not appear in any parameter.
    const result: TypeId[] = genericParams.map((paramDefId: DefId): TypeId => {
      const bound: TypeId | undefined = bindings.get(paramDefId);
      if (bound !== undefined) {
        return bound;
      }
      return this.interner.intern({ kind: "TypeVar", id: paramDefId });
    });
    return result;
  }

  /**
   * Recursively unify a parameter's declared TypeRepr with the
   * argument's TypeId, binding any TypeVars encountered in the
   * parameter type to the corresponding sub-type of the argument.
   *
   * @param paramRepr     - The parameter's declared TypeRepr (may
   *                        contain TypeVars).
   * @param argTypeId     - The argument's inferred TypeId.
   * @param genericParams - The function's generic parameter DefIds
   *                        (used to identify which TypeVars are
   *                        inferable).
   * @param bindings      - The accumulator: TypeVar id → TypeId.
   */
  private unifyForInference(
    paramRepr: TypeRepr,
    argTypeId: TypeId,
    genericParams: readonly DefId[],
    bindings: Map<number, TypeId>,
  ): void {
    // If the parameter type is a TypeVar that references one of the
    // function's generic params, bind it to the argument's type.
    if (paramRepr.kind === "TypeVar") {
      const varId: number = paramRepr.id;
      const isGenericParam: boolean = genericParams.some((p: DefId) => (p as number) === varId);
      if (isGenericParam) {
        // Don't overwrite an existing binding (first binding wins).
        if (!bindings.has(varId)) {
          bindings.set(varId, argTypeId);
        }
      }
      return;
    }
    // For composite types, recurse into the sub-types.
    const argRepr: TypeRepr = this.interner.resolve(argTypeId);
    if (paramRepr.kind === "Ref" && argRepr.kind === "Ref") {
      this.unifyForInference(
        this.interner.resolve(paramRepr.inner),
        argRepr.inner,
        genericParams,
        bindings,
      );
      return;
    }
    if (paramRepr.kind === "Ptr" && argRepr.kind === "Ptr") {
      this.unifyForInference(
        this.interner.resolve(paramRepr.inner),
        argRepr.inner,
        genericParams,
        bindings,
      );
      return;
    }
    if (paramRepr.kind === "MutBypass" && argRepr.kind === "MutBypass") {
      this.unifyForInference(
        this.interner.resolve(paramRepr.inner),
        argRepr.inner,
        genericParams,
        bindings,
      );
      return;
    }
    if (paramRepr.kind === "Maybe" && argRepr.kind === "Maybe") {
      this.unifyForInference(
        this.interner.resolve(paramRepr.inner),
        argRepr.inner,
        genericParams,
        bindings,
      );
      return;
    }
    if (paramRepr.kind === "Task" && argRepr.kind === "Task") {
      this.unifyForInference(
        this.interner.resolve(paramRepr.result),
        argRepr.result,
        genericParams,
        bindings,
      );
      return;
    }
    if (paramRepr.kind === "Tuple" && argRepr.kind === "Tuple") {
      const count: number = Math.min(paramRepr.elems.length, argRepr.elems.length);
      for (let i: number = 0; i < count; i++) {
        this.unifyForInference(
          this.interner.resolve(paramRepr.elems[i]!),
          argRepr.elems[i]!,
          genericParams,
          bindings,
        );
      }
      return;
    }
    if (paramRepr.kind === "Array" && argRepr.kind === "Array") {
      this.unifyForInference(
        this.interner.resolve(paramRepr.elem),
        argRepr.elem,
        genericParams,
        bindings,
      );
      return;
    }
    if (paramRepr.kind === "Span" && argRepr.kind === "Span") {
      this.unifyForInference(
        this.interner.resolve(paramRepr.elem),
        argRepr.elem,
        genericParams,
        bindings,
      );
      return;
    }
    // For Struct/Enum/Union/Opaque with generic args, recurse into
    // the args if the defIds match.
    if (
      (paramRepr.kind === "Struct" ||
        paramRepr.kind === "Enum" ||
        paramRepr.kind === "Union" ||
        paramRepr.kind === "Opaque") &&
      (argRepr.kind === "Struct" ||
        argRepr.kind === "Enum" ||
        argRepr.kind === "Union" ||
        argRepr.kind === "Opaque")
    ) {
      if ((paramRepr.defId as number) === (argRepr.defId as number)) {
        const count: number = Math.min(paramRepr.args.length, argRepr.args.length);
        for (let i: number = 0; i < count; i++) {
          this.unifyForInference(
            this.interner.resolve(paramRepr.args[i]!),
            argRepr.args[i]!,
            genericParams,
            bindings,
          );
        }
      }
      return;
    }
    // Primitive types and mismatched composite kinds: nothing to
    // unify. The TypeVars in the parameter type remain unbound.
  }

  /**
   * Lower a `Path` expression to an operand.
   *
   * If the path resolves to a local variable, returns a `Use` operand.
   * Otherwise, treats it as a function reference (the `Call` lowering
   * will resolve the callee's DefId from the path).
   *
   * @param path          - The path.
   * @param span          - The source span (for diagnostics).
   * @param checkedTypeId - Phase 7's checked type for the surrounding
   *                        Path expression, when available. For a
   *                        unit-variant constructor path this is the
   *                        concrete variant type, whose args the minted
   *                        Aggregate must carry (see
   *                        {@link enumVariantArgsFromCheckedType}).
   * @returns The resulting `Operand`.
   */
  private lowerPathExpr(path: Path, span: SourceSpan, checkedTypeId?: TypeId): Operand {
    if (path.segments.length === 1) {
      const name: string = path.segments[0]!.name;
      const local: LocalId | undefined = this.lookupLocal(name, path.segments[0]!.hygieneId);
      if (local !== undefined) {
        // The parser greedily consumes `[...]` after a path segment
        // name as generic args (Spec §18 `PathSegment ::= Ident
        // GenericArgs?`), even in value-position where `[` should be
        // the index operator (Spec §3.5 `PostfixExpr ::= PrimaryExpr
        // ("[" Expr "]")*`). When the segment name is a local
        // variable (NOT a type), the generic args are semantically
        // index expressions — `bytes[i]` (where `bytes` is a local)
        // is an index, not a generic instantiation. Lower each
        // generic arg as an Index projection on the local's place.
        //
        // Without this, `bytes[i]` would be lowered to just `bytes`
        // (ignoring the generic args), losing the index operation
        // and producing incorrect C (e.g. casting the span pointer
        // to an integer instead of indexing into the span's data).
        //
        // The generic arg's `ty` field holds the parsed type-node
        // AST; for `bytes[i]`, the parser produces
        // `GenericArg { kind: "Type", ty: PathType("i") }`. We
        // synthesize a Path expression from the type-node's path and
        // lower it as the index expression.
        const generics: readonly GenericArg[] = path.segments[0]!.generics;
        if (generics.length > 0) {
          // Auto-deref through Ref/Ptr bases (Spec §6.6): when the
          // local's type is `ref Span[T]` or `ref [T; N]`, indexing
          // implicitly dereferences the pointer first.
          let currentPlace: Place = place(local);
          for (const ga of generics) {
            // The parser produces two GenericArg kinds for `name[...]`
            // in value position:
            //  - `kind: "Type"` for single-identifier indices like
            //    `bytes[i]` (the parser tries to parse `[i]` as a
            //    type list and succeeds because `i` is a valid
            //    PathType).
            //  - `kind: "Expr"` for complex indices like
            //    `bytes[i+1]` (the parser falls back to expression
            //    parsing when the content is not a valid type).
            // Both kinds represent an index expression in this
            // context; extract the index expression from either.
            let indexExpr: Expr;
            if (ga.kind === "Type") {
              // Synthesize a Path expression from the type-node's
              // path so we can lower it as a value expression.
              indexExpr = {
                kind: "Path",
                path: ga.ty.kind === "Path" ? ga.ty.path : { segments: [], span: ga.ty.span },
                span: ga.ty.span,
              };
            } else if (ga.kind === "Expr") {
              indexExpr = ga.expr;
            } else {
              continue;
            }
            // Distinguish index from slice: when the index expression
            // is a Range (`a..b` or `a..=b`), emit a `Subslice`
            // projection (Spec §7.8 `Subscript[Range]` yields
            // `Span[T]`). Otherwise emit an `Index` projection
            // (Spec §7.8 `Subscript[Usize]` yields `T`).
            // `inferPathType` / `projectOneType` return `Span[T]` for
            // Subslice results so downstream Cast/codegen stay sound.
            const isRange: boolean = indexExpr.kind === "Range";
            if (isRange && indexExpr.kind === "Range") {
              const fromOperand: Operand = this.lowerExpr(indexExpr.start);
              const toOperand: Operand = this.lowerRangeExclusiveEnd(
                indexExpr.finish,
                indexExpr.inclusive,
              );
              const projections: Projection[] = this.withAutoDeref(currentPlace);
              projections.push({ kind: "Subslice", from: fromOperand, to: toOperand });
              currentPlace = {
                local: currentPlace.local,
                projections,
              };
            } else {
              const indexOperand: Operand = this.lowerExpr(indexExpr);
              const projections: Projection[] = this.withAutoDeref(currentPlace);
              projections.push({ kind: "Index", offset: indexOperand });
              currentPlace = {
                local: currentPlace.local,
                projections,
              };
            }
          }
          return { kind: "Use", place: currentPlace };
        }
        return { kind: "Use", place: this.placeOfLocal(local) };
      }
      // Const generic parameter of the enclosing function (`N` in
      // `gated[const N: Usize]`). The template carries an Int whose
      // type is `TypeVar(N)` so AMU Section 5 does not treat `N` as a
      // Canonical ID (E0902). Phase 9 replaces the Int with the
      // call-site constant (Master Plan §12.5).
      const constGeneric = this.enclosingConstGeneric(name);
      if (constGeneric.ok) {
        return this.makeConstOperand({
          kind: "Int",
          value: 0n,
          type: this.interner.intern({ kind: "TypeVar", id: constGeneric.value.defId }),
        });
      }
      // Spec §6.3: a nested `const` / `static` declaration inside a
      // function body is a compile-time constant with no runtime
      // storage — "it behaves as if it is inlined at every usage
      // site". The name binder allocates a DefId for nested decls but
      // never inserts them into the module scope, so without this
      // branch the reference would fall through to the Null-constant
      // fallback below (producing `Const(Null)` operands and an F0903
      // ICE at C codegen). Lower the declaration's initializer inline
      // at the usage site instead.
      const nestedDeclRes: LookupResult<Decl> = this.lookupNestedValueDecl(name);
      if (nestedDeclRes.ok) {
        const nested: Decl = nestedDeclRes.value;
        if (nested.kind === "Const" || nested.kind === "Static") {
          return this.lowerExpr(nested.init);
        }
      }
      // Not a local: check if it's a top-level const/static. If so,
      // emit a GlobalRef constant so the C codegen can reference the
      // mangled C symbol directly (e.g. `_aster_pkg__T`). This preserves
      // the runtime value of const references in expressions like
      // `use_value(T)` or `let x = S + 2`.
      const valueBinding = this.lookupModuleScope("value", name);
      if (valueBinding.ok) {
        const sig: Signature = this.signatureChecker.signatureOf(valueBinding.value.defId);
        if (sig.kind === "const" || sig.kind === "static") {
          const constTypeId: TypeId = this.interner.intern(sig.selfType);
          return this.makeConstOperand({
            kind: "GlobalRef",
            defId: valueBinding.value.defId,
            type: constTypeId,
          });
        }
        // Spec §8.2: function items are first-class values. A path
        // naming a function in value position is a GlobalRef of that
        // function's Fn type (C function pointer at codegen).
        if (sig.kind === "function") {
          return this.makeGlobalRefOperand(
            valueBinding.value.defId,
            this.interner.intern(sig.selfType),
          );
        }
      }
      // Spec §11.5 / §11.8: a bare TYPE name in value position (`type T`
      // meta-call arguments, `size_of(CompactStruct)`) carries the type's
      // IDENTITY as its value. Emit a GlobalRef to the type's DefId so
      // the MetaVm synthesizes a TypeHandle for the callee frame (CTFE)
      // and the C codegen references the mangled typedef name. Without
      // this, the path falls through to the Null-constant fallback and
      // the type argument is lost — the callee's `type T` parameter
      // binds `Unit`, so `size_of(T)` inside the meta function can only
      // evaluate to 0 and every downstream layout query is wrong.
      const typeBinding = this.lookupModuleScope("type", name);
      if (typeBinding.ok) {
        const typeSig: Signature = this.signatureChecker.signatureOf(typeBinding.value.defId);
        return this.makeConstOperand({
          kind: "GlobalRef",
          defId: typeBinding.value.defId,
          type: this.interner.intern(typeSig.selfType),
        });
      }
    }
    // 3+-segment value-rooted path: `local.field.field...`. The parser
    // produces a multi-segment Path for chained field access in the
    // same positions where it produces a 2-segment Path for a single
    // field access, so the chain must lower through the same
    // projection machinery. Synthesize the equivalent nested
    // `FieldAccess` expression and delegate to
    // {@link lowerFieldAccessExpr}, which recurses over the chain and
    // handles auto-deref through `Ref`/`Ptr` bases (Spec §6.6),
    // enum-variant Downcast payloads, and builtin Span fields —
    // identically to an explicitly written chain.
    //
    // Without this leg, a value-rooted 3+-segment path fell through to
    // the Null-constant fallback below (producing `NULL` at runtime or
    // a downstream F0903), even though the body typechecker now types
    // the chain correctly.
    if (path.segments.length >= 3) {
      const firstName: string = path.segments[0]!.name;
      const rootIsLocal: boolean =
        this.lookupLocal(firstName, path.segments[0]!.hygieneId) !== undefined;
      // Root rule extended to chained reads:
      // the root may also be a module-level or body-nested `const`/
      // `static` — Phase 7 accepted the chain against the root's declared
      // type, so the same root rule the 2-segment handler applies must
      // apply here. A module-level root lowers via the plain base path
      // (GlobalRef) and the FieldAccess machinery materializes it before
      // projecting; a root that binds neither a local nor a global value
      // falls through to the existing (loud) fallbacks.
      let rootIsGlobalValue: boolean = false;
      if (!rootIsLocal) {
        const globalRootTypeRes: LookupResult<TypeId> =
          this.lowerGlobalFieldPathRootType(firstName);
        rootIsGlobalValue = globalRootTypeRes.ok;
      }
      if (rootIsLocal || rootIsGlobalValue) {
        const rootSeg: PathSegment = path.segments[0]!;
        let chain: Expr = {
          kind: "Path",
          path: { segments: [rootSeg], span: rootSeg.span },
          span: rootSeg.span,
        };
        for (let i: number = 1; i < path.segments.length; i++) {
          const seg: PathSegment = path.segments[i]!;
          chain = {
            kind: "FieldAccess",
            base: chain,
            field: { kind: "Name", name: seg.name, span: seg.span },
            span: seg.span,
          };
        }
        return this.lowerFieldAccessExpr(chain as Extract<Expr, { kind: "FieldAccess" }>);
      }
    }
    // 2-segment path: `local.field`. The parser produces a 2-segment
    // Path for `local.field` access in some positions (rather than a
    // `FieldAccess` AST node), so this handler must cover both builtin
    // intrinsic fields (Span/Bytes) and user-defined struct/enum/union
    // fields. Without this, `r.left` (where `r: Node`) would fall
    // through to the Null constant fallback below, producing `NULL` at
    // runtime — a silent memory-safety hazard.
    //
    // Per Spec §6.6, field access auto-dereferences `Ref<T>` and
    // `Ptr<T>` bases. The Deref projection is emitted before the
    // Field projection so the C codegen lowers `r.left` (where
    // `r: ref Node`) to `(*_lN).left` (or equivalently `_lN->left`).
    if (path.segments.length === 2) {
      const firstName: string = path.segments[0]!.name;
      const fieldName: string = path.segments[1]!.name;
      // The field path's root is EITHER a local variable OR a
      // `const`/`static` global (module-level, or nested in the
      // enclosing body). Phase 7 resolves the projection against the
      // root's declared type (`tryResolveFieldOnValue` reads
      // `signatureOf(defId).selfType`), so a typechecker-accepted
      // `P.a` used to fall through to the Null-constant fallback below
      // and die at C codegen (F0903 "Cast of unresolved/NULL operand")
      // — legal programs were rejected. The global root lowers through
      // {@link lowerGlobalFieldPathRoot} (alias local for module-level
      // globals; inlined initializer for body-nested ones, Spec §6.3).
      let local: LocalId | undefined = this.lookupLocal(firstName, path.segments[0]!.hygieneId);
      let rootType: TypeId | undefined = local !== undefined ? this.locals[local]?.type : undefined;
      if (rootType === undefined) {
        const globalRootRes: LookupResult<{ local: LocalId; type: TypeId }> =
          this.lowerGlobalFieldPathRoot(firstName);
        if (globalRootRes.ok) {
          local = globalRootRes.value.local;
          rootType = globalRootRes.value.type;
        }
      }
      if (local !== undefined && rootType !== undefined) {
        if (rootType !== undefined) {
          let baseRepr: TypeRepr = this.interner.resolve(rootType);
          // Strip Ref/Ptr to access the underlying type's fields.
          // Track whether an auto-deref projection is required so the
          // Field projection can be prefixed with a Deref projection
          // when the base local is a reference or pointer (Spec §6.6).
          let needsDeref: boolean = false;
          while (baseRepr.kind === "Ref" || baseRepr.kind === "Ptr") {
            needsDeref = true;
            baseRepr = this.interner.resolve(baseRepr.inner);
          }
          if (baseRepr.kind === "Span" && fieldName === "len") {
            // Per Spec §4.1, `Span[T]` is a fat-pointer
            // `{ data_ptr, len }` and `Bytes` is structurally
            // `Span[U8]`. The `len` field is lowered to a MIR `Len`
            // rvalue, which the C codegen lowers via
            // {@link CExprLowering.lowerLen}. `lowerLen` already
            // auto-derefs `Ref<Span<T>>` / `Ptr<Span<T>>` bases by
            // emitting `(${expr}->len)` (arrow access) instead of the
            // invalid `(${expr}.len)` (dot access on a pointer).
            // Therefore we must NOT add a `Deref` projection to the
            // operand place here — doing so would cause `lowerLen` to
            // see the post-Deref type (`Span<T>`, a struct) and emit
            // `((*_lN).len)` while the operand expression would be
            // `(*_lN)`, producing the invalid `((*_lN)->len)` (arrow
            // access on a struct).
            //
            // The auto-deref tracking above is still needed for the
            // user-defined aggregate Field-projection branch below.
            const usizeTypeId: TypeId = this.interner.intern(primType("Usize"));
            const dest: LocalId = this.allocLocal(usizeTypeId);
            this.emitAssign(place(dest), {
              kind: "Len",
              operand: { kind: "Use", place: place(local) },
            });
            return { kind: "Use", place: place(dest) };
          }
          if (baseRepr.kind === "Span" && (fieldName === "ptr" || fieldName === "data_ptr")) {
            // `Span[T].data_ptr` (and the
            // `.ptr` alias) is the fat-pointer's raw data pointer (C field
            // index 0 per CTypeLayout.layoutSpan). The 2-segment
            // field-path lowering handled `.len` (above) but fell through
            // past this point for `.data_ptr`/`.ptr`, landing in the
            // Error-typed Null-constant fallback at the tail — a
            // checker-accepted expression silently lowered to NULL
            // (silent wrong-data class). Emit the same Deref-if-needed +
            // Field(0) projection form the user-defined aggregate branch
            // below uses; projectOneType already steps Span Field(0) to
            // `Ptr[T]`.
            const fieldIdent: import("../phase3_parser/AstNodes").DeclIdent = {
              kind: "Name",
              name: fieldName,
              span: path.segments[1]!.span,
            };
            const ptrProjections: Projection[] = [];
            if (needsDeref) {
              ptrProjections.push({ kind: "Deref" });
            }
            ptrProjections.push(
              this.makeFieldProjection(this.interner.intern(baseRepr), fieldIdent),
            );
            const ptrProjectedPlace: Place = {
              local,
              projections: ptrProjections,
            };
            return { kind: "Use", place: ptrProjectedPlace };
          }
          if (baseRepr.kind === "EnumVariant") {
            // Field access on an enum variant's payload (e.g.
            // `level.code` where `level: ref LogLevel.error`).
            // The EnumVariant type carries the parent enum's
            // DefId and variant name. Look up the enum's
            // signature to find the variant's payload type,
            // then resolve the field index within that type.
            const evRepr: TypeRepr = baseRepr;
            const enumDefId: DefId = evRepr.enumDefId;
            const variantName: string = evRepr.variantName;
            const enumSig: Signature = this.signatureChecker.signatureOf(enumDefId);
            if (enumSig.kind === "enum") {
              const variantIdx: number = enumSig.fields.findIndex((fi) => fi.name === variantName);
              if (variantIdx >= 0) {
                const variantField = enumSig.fields[variantIdx]!;
                // The variant's payload type. For struct-like
                // variants (e.g. `error(code: I32, msg: Text)`),
                // this is a Struct/StructRecord TypeRepr whose fields
                // can be resolved via resolveFieldIndex. For unit
                // variants, this is Void/Never and has no fields.
                const payloadRepr: TypeRepr = this.interner.resolve(
                  this.interner.intern(variantField.ty),
                );
                if (
                  payloadRepr.kind === "Struct" ||
                  payloadRepr.kind === "StructRecord" ||
                  payloadRepr.kind === "Opaque" ||
                  payloadRepr.kind === "Tuple" ||
                  payloadRepr.kind === "Primitive"
                ) {
                  const fieldIdent: import("../phase3_parser/AstNodes").DeclIdent = {
                    kind: "Name",
                    name: fieldName,
                    span: path.segments[1]!.span,
                  };
                  const projections: Projection[] = [];
                  if (needsDeref) {
                    projections.push({ kind: "Deref" });
                  }
                  // Spec §7.2.1 / Master Plan §13.3: payload access on a
                  // refined enum variant is a discriminant Downcast plus
                  // the named field inside that payload. A bare primitive
                  // payload is the Downcast result itself.
                  projections.push({ kind: "Downcast", variantIndex: variantIdx });
                  if (payloadRepr.kind !== "Primitive") {
                    const fieldIndex: number = this.resolveFieldIndex(
                      this.interner.intern(payloadRepr),
                      fieldIdent,
                    );
                    projections.push({ kind: "Field", index: fieldIndex });
                  }
                  const projectedPlace: Place = {
                    local,
                    projections,
                  };
                  return { kind: "Use", place: projectedPlace };
                }
              }
            }
          }
          if (
            baseRepr.kind === "Struct" ||
            baseRepr.kind === "Enum" ||
            baseRepr.kind === "Union" ||
            baseRepr.kind === "Opaque" ||
            baseRepr.kind === "StructRecord" ||
            // Spec §4.5: a TypeVar base bounded by an open structural
            // record (the anonymous-generic desugaring) projects fields
            // through the bound; the projection is deferred so
            // monomorphization recomputes the concrete index.
            (baseRepr.kind === "TypeVar" &&
              fieldName !== "_" &&
              this.openRecordBoundFieldType(baseRepr.id, fieldName).ok)
          ) {
            // User-defined aggregate field access (including
            // open/structural records): emit a Field projection on
            // the local's place. When the base local is a `Ref<T>`
            // or `Ptr<T>` to the aggregate, prefix the projection
            // chain with a Deref projection so the C codegen emits
            // `(*_lN).field` (or `_lN->field`).
            //
            // The field index is resolved via {@link resolveFieldIndex},
            // which consults the signature checker's `fields` array.
            // The synthesized DeclIdent mirrors the parser's
            // `FieldAccess` AST node so the existing resolution path
            // works unchanged.
            const fieldIdent: import("../phase3_parser/AstNodes").DeclIdent = {
              kind: "Name",
              name: fieldName,
              span: path.segments[1]!.span,
            };
            const projections: Projection[] = [];
            if (needsDeref) {
              projections.push({ kind: "Deref" });
            }
            projections.push(this.makeFieldProjection(this.interner.intern(baseRepr), fieldIdent));
            const projectedPlace: Place = {
              local,
              projections,
            };
            return { kind: "Use", place: projectedPlace };
          }
        }
      }
      // Enum variant constructor: `EnumName.variantName` (Spec §8.5).
      // Emit an Aggregate typed as EnumVariant so C codegen can stamp
      // the parent enum's `_tag` (Master Plan §17.4). The args come
      // from Phase 7's checked variant type when available — concrete
      // for generic enums (Spec §6.6); the template fallback is
      // identical for non-generic enums and fail-closed for generic
      // ones (the codegen generic-template gates reject it).
      const typeBinding = this.lookupModuleScope("type", firstName);
      if (typeBinding.ok) {
        const typeSig: Signature = this.signatureChecker.signatureOf(typeBinding.value.defId);
        if (typeSig.kind === "enum") {
          const variantIdx: number = typeSig.fields.findIndex((fi) => fi.name === fieldName);
          if (variantIdx >= 0) {
            const variantField = typeSig.fields[variantIdx]!;
            const enumArgs: TypeId[] = this.enumVariantArgsFromCheckedType(
              checkedTypeId,
              typeBinding.value.defId,
              typeSig,
            );
            const variantTypeId: TypeId = this.interner.intern({
              kind: "EnumVariant",
              enumDefId: typeBinding.value.defId,
              variantName: fieldName,
              args: enumArgs,
            });
            // Unit / ZST payloads: empty Aggregate. Non-ZST construction
            // goes through Call/StructExpr paths that supply operands.
            void variantField;
            const dest: LocalId = this.allocLocal(variantTypeId);
            this.emitAssign(place(dest), {
              kind: "Aggregate",
              ty: variantTypeId,
              fields: [],
            });
            return { kind: "Use", place: place(dest) };
          }
        }
      }
      // Builtin `Maybe.none` / `Maybe.some` as bare paths (Spec §6.5).
      // Payload-bearing `Maybe.some(x)` is a Call and is handled by
      // {@link tryLowerConstructorCall}; unit `Maybe.none` often appears
      // as a Path.
      if (firstName === "Maybe" && (fieldName === "none" || fieldName === "some")) {
        let innerType: TypeId = this.interner.intern(errorType());
        const generics: readonly GenericArg[] = path.segments[0]!.generics;
        if (generics.length >= 1 && generics[0]!.kind === "Type") {
          innerType = this.resolveTypeNode(generics[0]!.ty);
        }
        const innerRepr0: TypeRepr = this.interner.resolve(innerType);
        if (
          (innerRepr0.kind === "Error" ||
            innerRepr0.kind === "Void" ||
            innerRepr0.kind === "Never") &&
          this.expectedReturnTypeId !== undefined
        ) {
          const retRepr: TypeRepr = this.interner.resolve(this.expectedReturnTypeId);
          if (retRepr.kind === "Maybe") {
            innerType = retRepr.inner;
          } else if (
            (retRepr.kind === "Struct" || retRepr.kind === "Opaque") &&
            retRepr.args.length > 0
          ) {
            const retEntry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(
              retRepr.defId,
            );
            if (retEntry !== undefined && retEntry.name === "Maybe") {
              innerType = retRepr.args[0]!;
            }
          }
        }
        const maybeType: TypeId = this.interner.intern({ kind: "Maybe", inner: innerType });
        const dest: LocalId = this.allocLocal(maybeType);
        this.emitAssign(place(dest), {
          kind: "Aggregate",
          ty: maybeType,
          fields: [],
        });
        return { kind: "Use", place: place(dest) };
      }
      // `EnumName.variant` unit constructor (Spec §8.5), including
      // origin-tagged quote splices such as `Alignment.#{align_ident}`
      // rewritten to a 2-segment Path. Without this, the Path falls
      // through to an Error-typed Null constant (F0906 in `println`).
      const enumDefRes: LookupResult<DefId> = this.resolveNamedTypeDefId(
        firstName,
        path.segments[0]!.originModuleId ?? path.segments[1]!.originModuleId,
      );
      if (enumDefRes.ok) {
        const typeSig: Signature = this.signatureChecker.signatureOf(enumDefRes.value);
        if (typeSig.kind === "enum") {
          const variantIdx: number = typeSig.fields.findIndex((fi) => fi.name === fieldName);
          if (variantIdx >= 0) {
            return this.lowerEnumVariantConstructorCall(
              enumDefRes.value,
              typeSig,
              fieldName,
              variantIdx,
              [],
              span,
              checkedTypeId,
            );
          }
        }
      }
    }
    // Not a local, not a const/static: return a null constant. The
    // Call lowering will resolve the callee's DefId from the path
    // directly.
    return this.makeConstOperand({ kind: "Null", type: this.interner.intern(errorType()) });
  }

  /**
   * Resolve the ROOT of a value-rooted field path
   * (`P.field` / `S.field`) when the first segment does not name a
   * local variable — a module-level `const` or `static`, or a
   * `const`/`static` nested in the enclosing body (Spec §6.3).
   *
   * Phase 7 accepts the projection against the root's declared type
   * (`tryResolveFieldOnValue` reads `signatureOf(defId).selfType`), so
   * this side must produce a place for the same root. The root lowers
   * as:
   *
   *  - Module-level `const`/`static`: the memoized global-alias local
   *    (Master Plan §17.18 — the same alias
   *    {@link tryLowerStaticGlobalPlace} mints for static stores; the
   *    C emitter renders it as the raw mangled global symbol). `P.a`
   *    therefore reads the const's `static const` definition object
   *    DIRECTLY (no per-use copy; the C compiler folds the load) and
   *    `S.f` observes the ONE runtime storage slot.
   *  - Body-nested `const`/`static`: the initializer is lowered inline
   *    at the usage site and materialized to a fresh temp — Spec §6.3
   *    "it behaves as if it is inlined at every usage site", the same
   *    rule the single-segment nested leg applies.
   *
   * @param firstName - The field path's first segment name.
   * @returns The root's alias/temp local and its declared type, or
   *          `NotFound` when the name binds neither a global value nor
   *          a nested const/static (the caller falls through to the
   *          type-namespace constructor legs and existing fallbacks).
   */
  private lowerGlobalFieldPathRoot(
    firstName: string,
  ): LookupResult<{ local: LocalId; type: TypeId }> {
    const binding = this.lookupModuleScope("value", firstName);
    if (binding.ok) {
      const sig: Signature = this.signatureChecker.signatureOf(binding.value.defId);
      if (sig.kind === "const" || sig.kind === "static") {
        const typeId: TypeId = this.interner.intern(sig.selfType);
        const aliasLocal: LocalId = this.globalAliasLocal(binding.value.defId, typeId);
        return ok<{ local: LocalId; type: TypeId }, NotFound>({ local: aliasLocal, type: typeId });
      }
    }
    const nestedDeclRes: LookupResult<Decl> = this.lookupNestedValueDecl(firstName);
    if (nestedDeclRes.ok) {
      const nested: Decl = nestedDeclRes.value;
      if (nested.kind === "Const" || nested.kind === "Static") {
        const declaredType: TypeId = this.resolveTypeNode(nested.ty);
        const initOperand: Operand = this.lowerExpr(nested.init);
        const tempLocal: LocalId = this.allocLocal(declaredType);
        this.emitAssign(place(tempLocal), { kind: "Use", operand: initOperand });
        return ok<{ local: LocalId; type: TypeId }, NotFound>({
          local: tempLocal,
          type: declaredType,
        });
      }
    }
    return notFound<{ local: LocalId; type: TypeId }>();
  }

  /**
   * Type-only mirror of {@link lowerGlobalFieldPathRoot} for
   * {@link inferPathType}: the declared type of a field path's
   * non-local root. Module-level `const`/`static` contribute their
   * `signatureOf(defId).selfType`; body-nested declarations contribute
   * their annotated type (Spec §6.3), matching
   * {@link lowerPathExpr}'s inline rule.
   *
   * @param firstName - The field path's first segment name.
   * @returns The root's type, or `NotFound` when the name binds
   *          neither a global value nor a nested const/static.
   */
  private lowerGlobalFieldPathRootType(firstName: string): LookupResult<TypeId> {
    const binding = this.lookupModuleScope("value", firstName);
    if (binding.ok) {
      const sig: Signature = this.signatureChecker.signatureOf(binding.value.defId);
      if (sig.kind === "const" || sig.kind === "static") {
        return ok<TypeId, NotFound>(this.interner.intern(sig.selfType));
      }
    }
    const nestedDeclRes: LookupResult<Decl> = this.lookupNestedValueDecl(firstName);
    if (nestedDeclRes.ok) {
      const nested: Decl = nestedDeclRes.value;
      if (nested.kind === "Const" || nested.kind === "Static") {
        return ok<TypeId, NotFound>(this.resolveTypeNode(nested.ty));
      }
    }
    return notFound<TypeId>();
  }

  /**
   * Mint (or reuse) the global-alias local for a top-level `const` or
   * `static` (Master Plan §17.18). The C emitter renders an alias
   * local as the raw mangled global symbol instead of a frame slot, so
   * every projection rooted at it reads/writes the global's ONE
   * storage object directly. Alias locals are deliberately REMOVED
   * from the current scope's drop list: the global's storage is not
   * owned by this frame, and a `Drop` on the alias would finalize the
   * global once per function that touched it (double-finalize across
   * frames — the pre-existing static-alias behavior is hardened here
   * in the same stroke).
   *
   * @param globalDefId - The const/static's DefId.
   * @param typeId      - The global's declared type.
   * @returns The memoized alias local.
   */
  private globalAliasLocal(globalDefId: DefId, typeId: TypeId): LocalId {
    const cacheKey: string = `__global_alias_${globalDefId as number}`;
    const cached: LocalId | undefined = this.staticAliasCache.get(cacheKey);
    if (cached !== undefined) {
      return cached;
    }
    const aliasLocal: LocalId = this.allocLocal(typeId, undefined, globalDefId);
    // The alias is compiler bookkeeping, not user state: exclude it
    // from every scope-exit drop chain (same rationale as the defer
    // flag local's omission from `declaredLocals`).
    const declared: LocalId[] = this.currentScope.declaredLocals;
    const idx: number = declared.lastIndexOf(aliasLocal);
    if (idx >= 0) {
      declared.splice(idx, 1);
    }
    this.staticAliasCache.set(cacheKey, aliasLocal);
    return aliasLocal;
  }

  /**
   * Look up a local variable by name in the current scope chain.
   *
   * Hygiene-aware per §11.7 / Phase 6 item 8. A tagged use
   * (`name#hN` — quote-synthesized reference) prefers its exact binding
   * and falls back to a bare binding in the SAME scope; an untagged use
   * sees only bare bindings. This mirrors `Scope.lookupLocalHygienic`
   * so Phase 8 resolution agrees with the Phase 7 binding keys — the
   * expansion's `var f#hN` and a user's bare `f` are distinct locals.
   *
   * @param name - The local's name.
   * @param hygieneId - The use-site hygiene id (undefined/0 = untagged).
   * @returns The `LocalId`, or `undefined` if not found.
   */
  private lookupLocal(name: string, hygieneId?: number): LocalId | undefined {
    const useH: number = hygieneId ?? 0;
    let curr: CfgScope | null = this.currentScope;
    while (curr !== null) {
      if (useH !== 0) {
        const exact: LocalId | undefined = curr.bindings.get(`${name}#h${useH}`);
        if (exact !== undefined) {
          return exact;
        }
      }
      const local: LocalId | undefined = curr.bindings.get(name);
      if (local !== undefined) {
        return local;
      }
      curr = curr.parent;
    }
    const absent: LocalId | undefined = undefined;
    return absent;
  }

  /**
   * Bind a nested `const` / `static` declaration (a Declaration
   * statement inside a function body) into the current scope's
   * `valueDecls` map (Spec §6.3 / §18 `Statement ::= Declaration | …`).
   *
   * Per Spec §6.3, a nested `const`/`static` value declaration has no
   * runtime storage of its own: every reference to the name is lowered
   * by inlining the declaration's initializer at the usage site (see
   * {@link lookupNestedValueDecl} consumers). Only `const` / `static`
   * declarations participate in MIR lowering. `fun` / `struct` / `enum`
   * and other nested items are processed by the name binder and the
   * signature checker as separate items and contribute no MIR here.
   * `Unquote`-named declarations only become resolvable once the owning
   * macro expansion has completed, so they are not bound here either.
   *
   * @param decl - The nested declaration statement's declaration node.
   */
  private bindNestedValueDecl(decl: Decl): void {
    if (decl.kind !== "Const" && decl.kind !== "Static") {
      return;
    }
    const nameIdent: DeclIdent = decl.name;
    if (nameIdent.kind !== "Name") {
      return;
    }
    if (this.currentScope === null) {
      return;
    }
    this.currentScope.valueDecls.set(nameIdent.name, decl);
  }

  /**
   * Look up a nested `const` / `static` declaration by name in the
   * current scope chain (Spec §6.3).
   *
   * @param name - The declaration's source name.
   * @returns `LookupResult<Decl>` — the declaration, or `NotFound`.
   */
  private lookupNestedValueDecl(name: string): LookupResult<Decl> {
    let curr: CfgScope | null = this.currentScope;
    while (curr !== null) {
      const decl: Decl | undefined = curr.valueDecls.get(name);
      if (decl !== undefined) {
        return ok<Decl, NotFound>(decl);
      }
      curr = curr.parent;
    }
    return notFound<Decl>();
  }

  /**
   * Build the {@link Place} for a base local.
   *
   * By-reference closure captures are not given a `Deref` projection
   * here. The env field is already a pointer (`T* _cap_<name>`), and
   * {@link CExprLowering.lowerPlace} emits one dereference when it
   * rewrites the local to that field. A second `Deref` in the place
   * would read through a captured `ref T` and pass `T` where the
   * callee expects `ref T`.
   *
   * @param localId - The base local id.
   * @returns A `Place` for the local.
   */
  private placeOfLocal(localId: LocalId): Place {
    return place(localId);
  }

  /**
   * The element type of a `Span` after stripping `Ref` / `MutBypass`,
   * or `null` when `typeId` is not a slice.
   *
   * `Text` and `Bytes` are `Span[U8]` (Spec §4.1).
   *
   * @param typeId - Operand type.
   * @returns The element type, or `null`.
   */
  private structuralSpanElem(typeId: TypeId): TypeId | null {
    let repr: TypeRepr = this.interner.resolve(typeId);
    while (repr.kind === "Ref" || repr.kind === "MutBypass") {
      repr = this.interner.resolve(repr.inner);
    }
    if (repr.kind !== "Span") {
      const missing: TypeId | null = null;
      return missing;
    }
    return repr.elem;
  }

  /**
   * Lower `==` / `!=` of two slices to a length gate plus an element
   * loop (Spec §7.9, Master Plan §17.24). `Span[U8]` (and therefore
   * `Text` and `Bytes`) compares bytes. Any other element uses that
   * element's own equality.
   *
   * @param expr   - The source comparison.
   * @param negate - `true` for `!=`.
   * @returns The Bool result operand.
   */
  private lowerStructuralSpanEq(
    expr: {
      readonly lhs: Expr;
      readonly rhs: Expr;
      readonly span: SourceSpan;
    },
    negate: boolean,
  ): Operand {
    const lhsOp: Operand = this.lowerExpr(expr.lhs);
    const rhsOp: Operand = this.lowerExpr(expr.rhs);
    const elem: TypeId | null = this.structuralSpanElem(this.typeOfOperand(lhsOp));
    return this.lowerStructuralSpanEqFromOperands(
      lhsOp,
      rhsOp,
      elem ?? this.interner.intern(primType("U8")),
      negate,
      expr.span,
    );
  }

  /**
   * Structural slice compare of two already-lowered operands.
   *
   * @param lhsOp  - Left slice.
   * @param rhsOp  - Right slice.
   * @param elem   - Element type.
   * @param negate - `true` for `!=`.
   * @param span   - Source span.
   * @returns The Bool result operand.
   */
  private lowerStructuralSpanEqFromOperands(
    lhsOp: Operand,
    rhsOp: Operand,
    elem: TypeId,
    negate: boolean,
    span: SourceSpan,
  ): Operand {
    const boolType: TypeId = this.interner.intern(primType("Bool"));
    const usizeType: TypeId = this.interner.intern(primType("Usize"));
    const lhsPlace: Place = this.materializePatternBase(lhsOp, this.typeOfOperand(lhsOp), span);
    const rhsPlace: Place = this.materializePatternBase(rhsOp, this.typeOfOperand(rhsOp), span);
    const result: LocalId = this.allocLocal(boolType, span);
    const index: LocalId = this.allocLocal(usizeType, span);
    this.emitAssign(place(index), {
      kind: "Use",
      operand: this.makeConstOperand({ kind: "Int", value: 0n, type: usizeType }),
    });
    const lhsLen: LocalId = this.allocLocal(usizeType, span);
    const rhsLen: LocalId = this.allocLocal(usizeType, span);
    this.emitAssign(place(lhsLen), {
      kind: "Use",
      operand: {
        kind: "Use",
        place: {
          local: lhsPlace.local,
          projections: [...lhsPlace.projections, { kind: "Field", index: 1 }],
        },
      },
    });
    this.emitAssign(place(rhsLen), {
      kind: "Use",
      operand: {
        kind: "Use",
        place: {
          local: rhsPlace.local,
          projections: [...rhsPlace.projections, { kind: "Field", index: 1 }],
        },
      },
    });
    const lenEq: LocalId = this.emitBoolBinOp(
      "Eq",
      { kind: "Use", place: place(lhsLen) },
      { kind: "Use", place: place(rhsLen) },
      span,
    );
    const loopHead: number = this.allocBlockId();
    const setFalse: number = this.allocBlockId();
    this.branchCount += 1;
    this.pushInstr({
      kind: "Branch",
      cond: { kind: "Use", place: place(lenEq) },
      then: makeBlockId(loopHead),
      else: makeBlockId(setFalse),
      span,
    });
    this.finishBlock();

    this.currentBlockId = loopHead;
    this.currentInstrs = [];
    const atEnd: LocalId = this.emitBoolBinOp(
      "Eq",
      { kind: "Use", place: place(index) },
      { kind: "Use", place: place(lhsLen) },
      span,
    );
    const setTrue: number = this.allocBlockId();
    const body: number = this.allocBlockId();
    this.branchCount += 1;
    this.pushInstr({
      kind: "Branch",
      cond: { kind: "Use", place: place(atEnd) },
      then: makeBlockId(setTrue),
      else: makeBlockId(body),
      span,
    });
    this.finishBlock();

    this.currentBlockId = body;
    this.currentInstrs = [];
    const lhsElem: Operand = this.readSpanElement(lhsPlace, index, elem, span);
    const rhsElem: Operand = this.readSpanElement(rhsPlace, index, elem, span);
    const elemEq: LocalId = this.emitElementEquality(lhsElem, rhsElem, elem, span);
    const step: number = this.allocBlockId();
    this.branchCount += 1;
    this.pushInstr({
      kind: "Branch",
      cond: { kind: "Use", place: place(elemEq) },
      then: makeBlockId(step),
      else: makeBlockId(setFalse),
      span,
    });
    this.finishBlock();

    this.currentBlockId = step;
    this.currentInstrs = [];
    const next: LocalId = this.allocLocal(usizeType, span);
    this.emitAssign(place(next), {
      kind: "BinOp",
      op: "Add",
      lhs: { kind: "Use", place: place(index) },
      rhs: this.makeConstOperand({ kind: "Int", value: 1n, type: usizeType }),
      type: usizeType,
    });
    this.emitAssign(place(index), { kind: "Use", operand: { kind: "Use", place: place(next) } });
    this.emitGoto(makeBlockId(loopHead));
    this.finishBlock();

    const join: number = this.allocBlockId();
    this.currentBlockId = setTrue;
    this.currentInstrs = [];
    this.emitAssign(place(result), {
      kind: "Use",
      operand: this.makeConstOperand({ kind: "Bool", value: !negate }),
    });
    this.emitGoto(makeBlockId(join));
    this.finishBlock();

    this.currentBlockId = setFalse;
    this.currentInstrs = [];
    this.emitAssign(place(result), {
      kind: "Use",
      operand: this.makeConstOperand({ kind: "Bool", value: negate }),
    });
    this.emitGoto(makeBlockId(join));
    this.finishBlock();

    this.currentBlockId = join;
    this.currentInstrs = [];
    return { kind: "Use", place: place(result) };
  }

  /**
   * Read `base.data_ptr[index]` into a fresh local of `elem`.
   *
   * @param base  - The slice place (`data_ptr` is field 0).
   * @param index - The `Usize` index local.
   * @param elem  - Element type.
   * @param span  - Source span.
   * @returns The element operand.
   */
  private readSpanElement(base: Place, index: LocalId, elem: TypeId, span: SourceSpan): Operand {
    const elemPlace: Place = {
      local: base.local,
      projections: [
        ...base.projections,
        { kind: "Field", index: 0 },
        { kind: "Index", offset: { kind: "Use", place: place(index) } },
      ],
    };
    const local: LocalId = this.allocLocal(elem, span);
    this.emitAssign(place(local), { kind: "Use", operand: { kind: "Use", place: elemPlace } });
    return { kind: "Use", place: place(local) };
  }

  /**
   * Equality of one slice element: primitive and pointer `==`, nested
   * slice structural equality, or an `eq` method (Spec §7.9).
   *
   * @param lhs  - Left element.
   * @param rhs  - Right element.
   * @param elem - Element type.
   * @param span - Source span.
   * @returns The Bool local.
   */
  private emitElementEquality(lhs: Operand, rhs: Operand, elem: TypeId, span: SourceSpan): LocalId {
    let repr: TypeRepr = this.interner.resolve(elem);
    while (repr.kind === "Ref" || repr.kind === "MutBypass") {
      repr = this.interner.resolve(repr.inner);
    }
    if (repr.kind === "Primitive" || repr.kind === "Ptr") {
      return this.emitBoolBinOp("Eq", lhs, rhs, span);
    }
    if (repr.kind === "Span") {
      const nested: Operand = this.lowerStructuralSpanEqFromOperands(
        lhs,
        rhs,
        repr.elem,
        false,
        span,
      );
      if (nested.kind === "Use") {
        return nested.place.local;
      }
    }
    const method = this.resolveInherentInstanceMethodByType(elem, "eq");
    if (method.ok) {
      return this.emitEqMethodCall(method.value, lhs, rhs, elem, span);
    }
    this.diagnostics.push({
      code: "E0642",
      message: `operator "==" is not defined for span element (Spec §7.9)`,
      span,
      trace: "Structural slice equality requires element equality",
    });
    const boolType: TypeId = this.interner.intern(primType("Bool"));
    const local: LocalId = this.allocLocal(boolType, span);
    this.emitAssign(place(local), {
      kind: "Use",
      operand: this.makeConstOperand({ kind: "Bool", value: false }),
    });
    return local;
  }

  /**
   * Call `eq(self: ref T, other: ref T)` on two element operands.
   *
   * @param callee - The `eq` DefId.
   * @param lhs    - Left element.
   * @param rhs    - Right element.
   * @param elem   - Element type.
   * @param span   - Source span.
   * @returns The Bool local holding the call result.
   */
  private emitEqMethodCall(
    callee: DefId,
    lhs: Operand,
    rhs: Operand,
    elem: TypeId,
    span: SourceSpan,
  ): LocalId {
    const lhsPlace: Place = this.materializePatternBase(lhs, elem, span);
    const rhsPlace: Place = this.materializePatternBase(rhs, elem, span);
    const refType: TypeId = this.interner.intern({ kind: "Ref", inner: elem, mutable: false });
    const lhsRef: LocalId = this.allocLocal(refType, span);
    const rhsRef: LocalId = this.allocLocal(refType, span);
    this.emitBorrow(place(lhsRef), lhsPlace, "Shared", span);
    this.emitBorrow(place(rhsRef), rhsPlace, "Shared", span);
    const boolType: TypeId = this.interner.intern(primType("Bool"));
    const dest: LocalId = this.allocLocal(boolType, span);
    const nextBlock: number = this.allocBlockId();
    this.callCount += 1;
    this.pushInstr({
      kind: "Call",
      dest: place(dest),
      func: this.makeGlobalRefOperand(callee, this.interner.intern(voidType())),
      args: [
        { kind: "Use", place: place(lhsRef) },
        { kind: "Use", place: place(rhsRef) },
      ],
      next: makeBlockId(nextBlock),
      unwind: this.currentUnwindBlockId !== null ? makeBlockId(this.currentUnwindBlockId) : null,
      span,
    });
    this.finishBlock();
    this.currentBlockId = nextBlock;
    this.currentInstrs = [];
    return dest;
  }

  /**
   * Lower a `BinOp` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerBinOpExpr(
    expr: {
      readonly op: AstBinOp;
      readonly lhs: Expr;
      readonly rhs: Expr;
      readonly span: SourceSpan;
    },
    expectedType?: TypeId,
  ): Operand {
    const mirOp: BinaryOp = astBinOpToMir(expr.op);
    const isComparison: boolean =
      mirOp === "Eq" ||
      mirOp === "Ne" ||
      mirOp === "Lt" ||
      mirOp === "Le" ||
      mirOp === "Gt" ||
      mirOp === "Ge";
    const isLogical: boolean = mirOp === "And" || mirOp === "Or";

    // Spec §7.9 / Master Plan §17.24: `Text`, `Bytes`, and `Span[T]`
    // (including `ref`/`mut` slices, which auto-deref to `Span`) compare
    // by length and then by element. This runs before any
    // `@intrinsic("==")` callee so a user conformance cannot become a
    // C struct compare of the fat pointer.
    if (mirOp === "Eq" || mirOp === "Ne") {
      const lhsElem: TypeId | null = this.structuralSpanElem(this.inferExprType(expr.lhs));
      const rhsElem: TypeId | null = this.structuralSpanElem(this.inferExprType(expr.rhs));
      if (lhsElem !== null && rhsElem !== null && lhsElem === rhsElem) {
        return this.lowerStructuralSpanEq(expr, mirOp === "Ne");
      }
    }

    // Master Plan §13.3 / Spec §7.7: if Phase 7 accepted this operator
    // as an interface method, MIR is a `Call` to that DefId. Never fall
    // back to a primitive `BinOp` for a typed overload.
    const typedCalleeRaw: DefId | null =
      this.typedBody?.exprTyping.get(expr as Expr)?.resolvedCalleeDefId ?? null;
    const typedCallee: DefId | null =
      typedCalleeRaw !== null && isCanonical(typedCalleeRaw) ? typedCalleeRaw : null;
    if (typedCallee !== null) {
      return this.emitOverloadedBinOpCall(typedCallee, expr, mirOp);
    }
    if (!isComparison && !isLogical) {
      const overloaded = this.tryLowerOverloadedBinOp(expr, mirOp);
      if (overloaded.ok) {
        return overloaded.value;
      }
    }

    // Spec §7.7 / Master Plan §17.5: logical `and` / `or` must be
    // short-circuit. Lowering them as a single MIR `BinOp` would
    // eagerly evaluate both operands into temporaries before the C
    // `&&`/`||` is emitted, defeating short-circuit semantics and
    // allowing RHS side-effects (checked-arithmetic overflow on
    // `buf[len-1]` at EOF, effectful calls, indexing) to execute even
    // when the LHS already determines the result. Instead, lower
    // logical operators to explicit MIR control flow: evaluate LHS in
    // the fall-through block, branch on it, and only lower/evaluate RHS
    // in the block where its value is actually needed. The result is
    // materialized in a Bool local that both control-flow edges write
    // before joining. This mirrors the canonical `if`-expression
    // lowering (then/else/join) and is fully understood by the borrow
    // checker and C code generator.
    if (isLogical) {
      const boolType: TypeId = this.interner.intern(primType("Bool"));
      const resultLocal: LocalId = this.allocLocal(boolType, expr.span);
      const joinBlockId: number = this.allocBlockId();
      const rhsBlockId: number = this.allocBlockId();
      // Lower LHS in the current (fall-through) block and seed the
      // result with the LHS value (covers the short-circuited edge).
      const lhsOperand: Operand = this.lowerExpr(expr.lhs, undefined);
      this.emitAssign(place(resultLocal), { kind: "Use", operand: lhsOperand });
      this.branchCount += 1;
      if (mirOp === "And") {
        // `L && R`: when L is false the result is already false; only
        // evaluate R when L is true.
        this.pushInstr({
          kind: "Branch",
          cond: lhsOperand,
          then: makeBlockId(rhsBlockId),
          else: makeBlockId(joinBlockId),
        });
      } else {
        // `L || R`: when L is true the result is already true; only
        // evaluate R when L is false.
        this.pushInstr({
          kind: "Branch",
          cond: lhsOperand,
          then: makeBlockId(joinBlockId),
          else: makeBlockId(rhsBlockId),
        });
      }
      this.finishBlock();
      // RHS block: evaluate RHS and store into the result local so the
      // join sees the final Bool from whichever edge was taken.
      this.currentBlockId = rhsBlockId;
      this.currentInstrs = [];
      const rhsOperand: Operand = this.lowerExpr(expr.rhs, undefined);
      this.emitAssign(place(resultLocal), { kind: "Use", operand: rhsOperand });
      if (!this.isTerminated(this.currentInstrs)) {
        this.emitGoto(makeBlockId(joinBlockId));
      }
      this.finishBlock();
      // Join block: resultLocal holds the short-circuited Bool.
      this.currentBlockId = joinBlockId;
      this.currentInstrs = [];
      return { kind: "Use", place: place(resultLocal) };
    }

    let resultType: TypeId =
      expectedType !== undefined && !isComparison && !isLogical
        ? expectedType
        : isComparison || isLogical
          ? this.interner.intern(primType("Bool"))
          : this.inferExprType(expr.lhs);

    // Only pass a concrete expected type down to the operands. Passing
    // `Error` as expectedType previously poisoned nested lowering
    // without improving the BinOp result type.
    const resultReprForExpect: TypeRepr = this.interner.resolve(resultType);
    const operandExpectedType: TypeId | undefined =
      !isComparison && !isLogical && resultReprForExpect.kind !== "Error" ? resultType : undefined;
    const lhs: Operand = this.lowerExpr(expr.lhs, operandExpectedType);
    const rhs: Operand = this.lowerExpr(expr.rhs, operandExpectedType);

    // When AST-side inference still yields `Error`, or yields a
    // non-primitive type while the lowered left operand projects to a
    // primitive (e.g. `opts.width` → `Usize` while inference returned
    // the base `ref FormatOptions`), adopt the projected operand type.
    // Without this, `let diff = opts.width - text_len` allocates a
    // `FormatOptions*` local and codegen emits pointer arithmetic /
    // division in `Formatter.write_padded`.
    if (!isComparison && !isLogical) {
      const lhsTy: TypeId = this.typeOfOperand(lhs);
      const lhsRepr: TypeRepr = this.interner.resolve(lhsTy);
      const resultRepr: TypeRepr = this.interner.resolve(resultType);
      if (lhsRepr.kind === "Primitive") {
        if (resultRepr.kind === "Error" || resultRepr.kind !== "Primitive") {
          resultType = lhsTy;
        }
      } else if (resultRepr.kind === "Error") {
        const rhsTy: TypeId = this.typeOfOperand(rhs);
        const rhsRepr: TypeRepr = this.interner.resolve(rhsTy);
        if (rhsRepr.kind !== "Error") {
          resultType = rhsTy;
        }
      }
    }

    const dest: LocalId = this.allocLocal(resultType);
    const rvalue: Rvalue = {
      kind: "BinOp",
      op: mirOp,
      lhs,
      rhs,
      type: resultType,
    };
    this.emitAssign(place(dest), rvalue);
    return { kind: "Use", place: place(dest) };
  }

  /**
   * Attempt to lower a binary operator on non-primitive operands to a
   * conformance method Call (Master Plan §13.3 / Spec §7.7).
   *
   * @param expr  - The AST BinOp expression.
   * @param mirOp - The MIR binary operator kind.
   * @returns The Call result operand, or `null` when the operands are
   *          primitive (or no overload method is resolvable).
   */
  private tryLowerOverloadedBinOp(
    expr: {
      readonly op: AstBinOp;
      readonly lhs: Expr;
      readonly rhs: Expr;
      readonly span: SourceSpan;
    },
    mirOp: BinaryOp,
  ): LookupResult<Operand> {
    const methodNameRes = mirBinOpMethodName(mirOp);
    if (!methodNameRes.ok) {
      return notFound<Operand>();
    }
    const methodName: string = methodNameRes.value;
    const lhsType: TypeId = this.inferExprType(expr.lhs);
    let lhsRepr: TypeRepr = this.interner.resolve(lhsType);
    // Strip Ref / MutBypass for the numeric-primitive check only;
    // operands themselves are lowered without stripping so
    // `conform ref T to Add[ref T]` receives borrowed arguments.
    while (lhsRepr.kind === "Ref" || lhsRepr.kind === "MutBypass") {
      lhsRepr = this.interner.resolve(lhsRepr.inner);
    }
    if (lhsRepr.kind === "Primitive") {
      return notFound<Operand>();
    }
    const calleeDefIdRes = this.resolveInherentInstanceMethod(expr.lhs, methodName);
    if (!calleeDefIdRes.ok) {
      return notFound<Operand>();
    }
    return ok<Operand, NotFound>(this.emitOverloadedBinOpCall(calleeDefIdRes.value, expr, mirOp));
  }

  /**
   * Emit a MIR `Call` for an overloaded binary operator whose method
   * DefId is already known (Master Plan §13.3 / Spec §7.7).
   *
   * `!=` is `Equatable::eq` followed by a boolean `Not`.
   *
   * @param calleeDefId - The resolved operator method.
   * @param expr        - The source BinOp expression.
   * @param mirOp       - The MIR operator (used to detect `Ne`).
   * @returns The result operand of the call (or the negated eq).
   */
  private emitOverloadedBinOpCall(
    calleeDefId: DefId,
    expr: {
      readonly op: AstBinOp;
      readonly lhs: Expr;
      readonly rhs: Expr;
      readonly span: SourceSpan;
    },
    mirOp: BinaryOp,
  ): Operand {
    const lhsOperand: Operand = this.lowerExpr(expr.lhs);
    const rhsOperand: Operand = this.lowerExpr(expr.rhs);
    const funcOperand: Operand = this.makeGlobalRefOperand(
      calleeDefId,
      this.interner.intern(voidType()),
    );
    // The call destination's type. The method's RAW declared
    // return may be an interface's associated type (`fun add(...) ->
    // Output` = `Opaque(Output, [])`) — that repr is a PROJECTION, not
    // a concrete layout, and letting it reach a MIR local, an async
    // state-machine frame, or C layout was F0907. Precedence:
    //   1. Phase 7's recorded EXPRESSION type — the checker computed
    //      the witness-aware result (concrete receivers) or the
    //      template-level type (generic receivers) for THIS expression;
    //   2. the witness-aware projection of the declared return against
    //      the lowered receiver (recovers the same answer when no
    //      recorded type exists);
    //   3. the raw declared return, only when the receiver is generic
    //      and no recorded type exists — monomorphization re-projects
    //      with the substituted receiver and FAILS LOUDLY if a raw
    //      associated-type position survives specialization.
    let resultType: TypeRepr = errorType();
    const recorded: TypeId | undefined = this.typedBody?.exprTyping.get(expr as Expr)?.typeId;
    if (recorded !== undefined) {
      const recordedRepr: TypeRepr = this.interner.resolve(recorded);
      if (recordedRepr.kind !== "Error") {
        resultType = recordedRepr;
      }
    }
    if (resultType.kind === "Error") {
      const sig: Signature = this.signatureChecker.signatureOf(calleeDefId);
      if (sig.returnType !== null) {
        resultType = sig.returnType;
      }
      // Project with the lowered receiver's type where it is concrete.
      if (this.conformanceWitnesses.length > 0) {
        const recvTypeId: TypeId = this.typeOfOperand(lhsOperand);
        let recvRepr: TypeRepr = this.interner.resolve(recvTypeId);
        while (recvRepr.kind === "Ref" || recvRepr.kind === "MutBypass") {
          recvRepr = this.interner.resolve(recvRepr.inner);
        }
        if (recvRepr.kind !== "TypeVar" && recvRepr.kind !== "Error") {
          const projected = this.signatureChecker.projectAssociatedTypeOpaques(
            resultType,
            recvRepr,
            witnessQueryHost(this.conformanceWitnesses),
            expr.span,
            `overloaded operator "${expr.op}"`,
            (code: string, message: string): void => {
              this.diagnostics.push({
                code,
                message,
                span: expr.span,
                trace:
                  "Fatal MIR lowering error: unresolved associated-type projection in operator desugar",
              });
            },
          );
          resultType = projected.repr;
        }
      }
    }
    const dest: LocalId = this.allocLocal(this.interner.intern(resultType));
    const nextBlock: number = this.allocBlockId();
    this.callCount += 1;
    this.pushInstr({
      kind: "Call",
      dest: place(dest),
      func: funcOperand,
      args: [lhsOperand, rhsOperand],
      next: makeBlockId(nextBlock),
      unwind: this.currentUnwindBlockId !== null ? makeBlockId(this.currentUnwindBlockId) : null,
      span: expr.span,
    });
    this.finishBlock();
    this.currentBlockId = nextBlock;
    this.currentInstrs = [];
    const callResult: Operand = { kind: "Use", place: place(dest) };
    if (mirOp !== "Ne") {
      return callResult;
    }
    const boolType: TypeId = this.interner.intern(primType("Bool"));
    const notLocal: LocalId = this.allocLocal(boolType, expr.span);
    this.emitAssign(place(notLocal), {
      kind: "UnaryOp",
      op: "Not",
      operand: callResult,
      type: boolType,
    });
    return { kind: "Use", place: place(notLocal) };
  }

  /**
   * Lower a `UnaryOp` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerUnaryOpExpr(expr: {
    readonly op: AstUnaryOp;
    readonly operand: Expr;
    readonly span: SourceSpan;
  }): Operand {
    // `await` and `spawn` are in UNARY_OPS (Precedence.ts), so they're
    // ALWAYS parsed as UnaryOp expressions, never as Await/Spawn Expr
    // kinds. Route them to their dedicated lowering methods:
    // - `await expr` emits a `Suspend` MIR instruction (the await point)
    // - `spawn expr` allocates a Task[T] local
    if (expr.op === "await") {
      return this.lowerAwaitExpr({ expr: expr.operand, span: expr.span });
    }
    if (expr.op === "spawn") {
      return this.lowerSpawnExpr({ expr: expr.operand, span: expr.span });
    }
    const operand: Operand = this.lowerExpr(expr.operand);
    if (expr.op === "move" || expr.op === "try") {
      // These are handled by their dedicated Expr variants (Move, Try).
      // The UnaryOp form only reaches here when the parser couldn't
      // disambiguate; pass through the operand.
      return operand;
    }
    if (expr.op === "mut") {
      const innerType: TypeId = this.inferExprType(expr.operand);
      // Range slicing (e.g. `buffer[0..128]`) produces a `Ref(Span(T))`.
      // When `mut` is applied to such an operand, we must NOT wrap it
      // in another `Ref` — that would produce `Ref(Ref(Span(T)))`,
      // which CTypeLayout renders as a double pointer (`T**`). The
      // operand is already a reference; `mut` is a pass-through.
      const innerRepr: TypeRepr = this.interner.resolve(innerType);
      if (innerRepr.kind === "Ref") {
        return operand;
      }
      const refType: TypeId = this.interner.intern({
        kind: "Ref",
        inner: innerType,
        mutable: true,
      });
      if (operand.kind === "Use") {
        const refLocal: LocalId = this.allocLocal(refType);
        this.emitBorrow(place(refLocal), operand.place, "Unique", expr.span);
        return { kind: "Use", place: place(refLocal) };
      }
      const tempLocal: LocalId = this.allocLocal(innerType);
      this.emitAssign(place(tempLocal), { kind: "Use", operand });
      const refLocal: LocalId = this.allocLocal(refType);
      this.emitBorrow(place(refLocal), place(tempLocal), "Unique", expr.span);
      return { kind: "Use", place: place(refLocal) };
    }
    if (expr.op === "ref") {
      // The parser produces `UnaryOp(op="ref")` for prefix `ref expr`
      // (Spec §18 `UnaryExpr ::= "ref" UnaryExpr | "mut" UnaryExpr`).
      // Lower it as a Borrow of the operand's place, mirroring
      // {@link lowerRefExpr} (which handles the `Ref` Expr variant
      // produced for `&expr` syntax). When the operand is a `Use` of
      // a place, emit a `Borrow` instruction directly on that place.
      // When the operand is not a place, lower it to a temporary and
      // borrow that.
      const innerType: TypeId = this.inferExprType(expr.operand);
      const refType: TypeId = this.interner.intern({
        kind: "Ref",
        inner: innerType,
        mutable: false,
      });
      if (operand.kind === "Use") {
        const refLocal: LocalId = this.allocLocal(refType);
        this.emitBorrow(place(refLocal), operand.place, "Shared", expr.span);
        return { kind: "Use", place: place(refLocal) };
      }
      const tempLocal: LocalId = this.allocLocal(innerType);
      this.emitAssign(place(tempLocal), { kind: "Use", operand });
      const refLocal: LocalId = this.allocLocal(refType);
      this.emitBorrow(place(refLocal), place(tempLocal), "Shared", expr.span);
      return { kind: "Use", place: place(refLocal) };
    }
    if (expr.op === "*") {
      // Deref: the parser produces `UnaryOp(op="*")` for prefix `*expr`
      // (Spec §18 `UnaryExpr ::= "*" UnaryExpr`). Lower it as a Deref
      // projection on the operand's place. When the operand is a `Use`
      // of a place, append a `Deref` projection to the place's
      // projection chain. When the operand is not a place (e.g. a
      // constant or a computed value), fall back to the operand
      // itself — the C codegen will treat it as a pass-through.
      //
      // This is the canonical path for prefix `*` in Aster. The
      // separate `Deref` Expr variant exists for surface-syntax
      // forms the parser disambiguates as deref (e.g. inside
      // patterns); for value-position `*expr`, the parser produces
      // `UnaryOp(op="*")` instead.
      if (operand.kind === "Use") {
        const projectedPlace: Place = {
          local: operand.place.local,
          projections: [...operand.place.projections, { kind: "Deref" }],
        };
        return { kind: "Use", place: projectedPlace };
      }
      return operand;
    }
    // Neg / Not / BitNot produce real UnaryOp rvalues.
    const mirOp: UnaryOp = astUnaryOpToMir(expr.op);
    const resultType: TypeId = this.inferExprType(expr.operand);
    const dest: LocalId = this.allocLocal(resultType);
    const rvalue: Rvalue = {
      kind: "UnaryOp",
      op: mirOp,
      operand,
      type: resultType,
    };
    this.emitAssign(place(dest), rvalue);
    return { kind: "Use", place: place(dest) };
  }

  /**
   * Try to fold a `size_of(x)` / `align_of(x)` call whose argument is a
   * value expression with a statically-known concrete type (Master Plan
   * §16.3.1 / Spec §2.1 line 52).
   *
   * Returns `NotFound` when the call must keep the normal `Call`
   * lowering: the callee is not a layout intrinsic, the arity is wrong,
   * the argument's type is `Error` / a `type T` parameter (an AST-handle
   * `Opaque` TypeNode with no value storage), the struct's layout still
   * has pending type-level unquotes, or phase 5 could not compute a
   * static layout (`layoutOfTypeId` returned `null`).
   *
   * @param expr - The call expression.
   * @returns `ok` with the folded `Usize` constant operand, or `NotFound`.
   */
  private tryFoldLayoutIntrinsicCall(expr: {
    readonly callee: Expr;
    readonly args: readonly Arg[];
    readonly span: SourceSpan;
  }): LookupResult<Operand> {
    if (expr.args.length !== 1) {
      return notFound<Operand>();
    }
    if (expr.callee.kind !== "Path" || expr.callee.path.segments.length !== 1) {
      return notFound<Operand>();
    }
    const intrinsicName: string = expr.callee.path.segments[0]!.name;
    if (intrinsicName !== "size_of" && intrinsicName !== "align_of") {
      return notFound<Operand>();
    }
    // The intrinsic keywords are compiler-reserved (`NameBinder` maps
    // them to builtin DefIds at startup), so a single-segment path named
    // `size_of` / `align_of` always denotes the builtin.
    const argTypeId: TypeId = this.inferExprType(expr.args[0]!.expr);
    const argRepr: TypeRepr = this.interner.resolve(argTypeId);
    if (
      argRepr.kind === "Error" ||
      argRepr.kind === "TypeVar" ||
      argRepr.kind === "Opaque" ||
      argRepr.kind === "Void"
    ) {
      // `Opaque` covers the AST-handle types (`TypeNode` — i.e. a `type
      // T` parameter — plus `Decl` / `Expr` / …). `Void` is the typing
      // the body typechecker leaves on a bare `type T` parameter used
      // in expression position. Neither has value storage to measure:
      // `size_of(T)` over a type parameter must be resolved
      // per-instantiation (MetaVm reflection provider for CTFE,
      // `Type::info()` for codegen), never folded to a static 0.
      return notFound<Operand>();
    }
    if (argRepr.kind === "Struct" || argRepr.kind === "Enum" || argRepr.kind === "Union") {
      // Type-level unquote fields (Spec §11.9 — e.g. `field:
      // #{select_type_by_size(...)}`) leave the base signature's cached
      // `layout` computed from pre-substitution placeholder field types.
      // Folding here would bake that stale layout into the MIR as a
      // constant. Do NOT fold: the MetaVm layout provider (CTFE) and the
      // C codegen's `sizeof(...)` lowering both go through Phase 10
      // CTypeLayout, which lays the struct out from the specialized
      // post-unquote fields.
      if (this.signatureChecker.defHasPendingTypeUnquotes(argRepr.defId)) {
        return notFound<Operand>();
      }
    }
    const layout: LayoutInfo | null = this.signatureChecker.layoutOfTypeId(argTypeId);
    if (layout === null) {
      return notFound<Operand>();
    }
    const value: bigint = BigInt(intrinsicName === "size_of" ? layout.size : layout.align);
    return ok<Operand, NotFound>(
      this.makeConstOperand({
        kind: "Int",
        value,
        type: this.interner.intern(primType("Usize")),
      }),
    );
  }

  /**
   * Type argument of `size_of(T)` / `align_of(T)` when `T` is not a
   * concrete value (Master Plan §16.3.1).
   *
   * Generic parameters resolve to `TypeVar` so monomorphization can
   * instantiate the Null operand's type. Concrete types are folded by
   * {@link tryFoldLayoutIntrinsicCall} and return `NotFound` here.
   *
   * @param expr - The call expression.
   * @returns The type to attach to the placeholder argument, or `NotFound`.
   */
  private layoutIntrinsicTypeArgument(expr: {
    readonly callee: Expr;
    readonly args: readonly Arg[];
  }): LookupResult<TypeId> {
    if (expr.args.length !== 1 || expr.callee.kind !== "Path") {
      return notFound<TypeId>();
    }
    if (expr.callee.path.segments.length !== 1) {
      return notFound<TypeId>();
    }
    const intrinsicName: string = expr.callee.path.segments[0]!.name;
    if (intrinsicName !== "size_of" && intrinsicName !== "align_of") {
      return notFound<TypeId>();
    }
    const argExpr: Expr = expr.args[0]!.expr;
    if (argExpr.kind !== "Path") {
      return notFound<TypeId>();
    }
    const typeId: TypeId = this.resolveTypeNode({
      kind: "Path",
      path: argExpr.path,
      span: argExpr.span,
    });
    const repr: TypeRepr = this.interner.resolve(typeId);
    if (repr.kind !== "TypeVar") {
      return notFound<TypeId>();
    }
    return ok<TypeId, NotFound>(typeId);
  }

  /**
   * Lower a `Call` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerCallExpr(
    expr: {
      readonly callee: Expr;
      readonly args: readonly Arg[];
      readonly span: SourceSpan;
    },
    asTask: boolean = false,
  ): Operand {
    // Macro / `@implicit_unquote` expansion is completed during
    // `typecheck_body` via `ctfe_eval` (Phase 3). Phase 8 never expands.
    this.pendingInstanceReceiver = null;
    this.pendingEnumVariantReceiverPath = null;
    // Spec §6.5 / §8.5: path-shaped calls that construct values —
    // `Maybe.some(x)`, `Enum.Variant(payload)`, `TupleStruct(args)` —
    // are Aggregates, not function Calls. Lower them before DefId
    // extraction so they cannot become poison `Const(Null)` callees.
    const constructorOperandRes = this.tryLowerConstructorCall(expr);
    if (constructorOperandRes.ok) {
      return constructorOperandRes.value;
    }
    // C-like layout intrinsics with a VALUE argument (Master Plan
    // §16.3.1 / Spec §2.1 line 52): `size_of(x)` / `align_of(x)` yield
    // the static layout of `x`'s type. When that type is concrete, the
    // layout is a compile-time fact (phase 5 `Signature.layout`), so
    // the call folds to a `Usize` constant operand. The fold MUST
    // happen here — before the argument operands are lowered and
    // before the generic `Call` emission — because (a) the MetaVm CTFE
    // interpreter consumes MIR directly and a `Call` to the layout
    // builtin with a value operand has no type information left to
    // compute the layout from (a `MetaValue` aggregate is layout-blind),
    // and (b) the C codegen's `sizeof(...)` lowering requires the
    // argument's C expression, which a folded constant makes moot
    // (C `sizeof` of a known type is itself a constant expression, so
    // the fold is semantically transparent at runtime). Calls whose
    // argument is a `type T` parameter (a TypeNode with no static
    // layout) do not fold here: they keep the normal `Call` lowering
    // and the MetaVm resolves them via the reflection provider
    // (Phase 9 items 5–6).
    const layoutFoldRes: LookupResult<Operand> = this.tryFoldLayoutIntrinsicCall(expr);
    if (layoutFoldRes.ok) {
      return layoutFoldRes.value;
    }
    // `size_of(T)` / `align_of(T)` where `T` is a generic parameter has
    // no value to lower. A value lowering of `T` is an Error-typed Null,
    // which monomorphization preserves and codegen rejects (F0906). Carry
    // the TypeVar on a Null operand so substitution instantiates it and
    // the size_of intrinsic emits `sizeof(<concrete>)`.
    const layoutTypeArg: LookupResult<TypeId> = this.layoutIntrinsicTypeArgument(expr);
    const argOperands: Operand[] = layoutTypeArg.ok
      ? [this.makeConstOperand({ kind: "Null", type: layoutTypeArg.value })]
      : expr.args.map((arg: Arg): Operand => this.lowerExpr(arg.expr));
    // Resolve the callee's DefId (if it's a direct path call).
    // `extractCalleeDefId` may set `pendingInstanceReceiver` as a
    // side effect when the call resolves to an instance method.
    this.pendingInstanceReceiver = null;
    this.pendingEnumVariantReceiverPath = null;
    // Phase 7 may record ephemeral local DefIds for function-pointer /
    // closure parameters (e.g. `action` in `with_c_path`). Those must
    // lower as indirect calls through the local, never as GlobalRef —
    // ephemeral IDs are not serializable / linkable symbols.
    const typedCalleeRaw: DefId | null =
      this.typedBody?.exprTyping.get(expr as Expr)?.resolvedCalleeDefId ?? null;
    const typedCallee: DefId | null =
      typedCalleeRaw !== null && isCanonical(typedCalleeRaw) ? typedCalleeRaw : null;
    // Always run path extraction so instance-method receivers
    // (`sin.read_line()`) set `pendingInstanceReceiver` even when
    // Phase 7 already recorded the callee DefId (Spec §8.4).
    const extracted: LookupResult<DefId> = this.extractCalleeDefId(expr.callee);
    let calleeDefId: DefId | null = typedCallee;
    if (calleeDefId === null) {
      calleeDefId = extracted.ok ? extracted.value : null;
    }
    // Spec §8.4 Tier 2 concrete-method resolution: when the callee is a
    // 2-segment `Interface::method(receiver, …)` call, attempt to resolve
    // the concrete conformance method via the receiver's type (e.g.
    // `Usize::fmt` for `Display::fmt(ref Usize, …)`). The body checker
    // may have resolved the callee to the interface method's own DefId
    // (a stub); without this resolution, the Call emits a GlobalRef to
    // the stub, which produces no output (Master Plan §15.4 / Spec §11.7).
    if (
      calleeDefId !== null &&
      expr.callee.kind === "Path" &&
      expr.callee.path.segments.length === 2 &&
      argOperands.length > 0
    ) {
      const methodName: string = expr.callee.path.segments[1]!.name;
      const recvTypeId: TypeId = this.typeOfOperand(argOperands[0]!);
      const concreteMethodRes = this.resolveInherentInstanceMethodByType(recvTypeId, methodName);
      if (concreteMethodRes.ok && concreteMethodRes.value !== calleeDefId) {
        calleeDefId = concreteMethodRes.value;
      }
    }
    // Spec §8.4 Tier 2 qualified form: `Interface::method(recv, args…)`
    // and `Package.Interface::method(recv, args…)`. Resolve the concrete
    // conformance witness via the first argument's type and the global
    // `extendInstanceMethods` map (e.g. `std::Display::fmt(ref T, …)` →
    // `U32::fmt` for `T: U32`).
    if (
      calleeDefId === null &&
      expr.callee.kind === "Path" &&
      (expr.callee.path.segments.length === 2 || expr.callee.path.segments.length === 3) &&
      argOperands.length > 0
    ) {
      const segs = expr.callee.path.segments;
      const methodName: string = segs[segs.length - 1]!.name;
      let isInterfaceMethod: boolean = false;
      // Track the origin-resolved interface DefId so the fallback below
      // can use it without re-resolving.
      let originIfaceDefId: DefId | null = null;
      if (segs.length === 2) {
        const ifaceName: string = segs[0]!.name;
        let ifaceBinding = this.lookupModuleScope("type", ifaceName);
        // Spec §11.7 / §12.3.1: origin-module fallback. When the
        // interface name is not imported in the caller's module
        // (e.g. `Display` from `std` in a `Display::fmt(...)` call
        // produced by `@implicit_unquote` expansion), resolve it via
        // the path segment's `originModuleId`.
        if (!ifaceBinding.ok) {
          const originId: number | undefined = segs[0]!.originModuleId ?? segs[1]!.originModuleId;
          if (originId !== undefined) {
            const originDef: DefId | null = this.originModuleCalleeResolver(
              originId,
              ifaceName,
              "type",
            );
            if (originDef !== null) {
              originIfaceDefId = originDef;
              ifaceBinding = ok<ScopeBinding, NotFound>({
                defId: originDef,
                name: ifaceName,
                span: segs[0]!.span,
              });
            }
          }
        }
        if (ifaceBinding.ok) {
          const ifaceSig: Signature = this.signatureChecker.signatureOf(ifaceBinding.value.defId);
          isInterfaceMethod = ifaceSig.kind === "interface";
        }
      } else {
        // Cross-module `pkg.Interface.method` — treat as Tier 2 when the
        // static-method resolver did not already bind a concrete method.
        // The receiver-type lookup below selects the conformance body.
        isInterfaceMethod = true;
      }
      if (isInterfaceMethod) {
        const recvTypeId: TypeId = this.typeOfOperand(argOperands[0]!);
        const methodRes = this.resolveInherentInstanceMethodByType(recvTypeId, methodName);
        calleeDefId = methodRes.ok ? methodRes.value : null;
        // Spec §8.4 Tier 2/3: when the receiver is a TypeVar (or otherwise
        // has no concrete conformance body yet), bind the interface
        // method's own DefId so MIR does not emit a Const(Null) callee.
        // Phase 9 monomorphization / witness stamping rewrites these to
        // concrete conform methods when substs are known.
        if (calleeDefId === null && segs.length === 2) {
          // Use origin-resolved interface DefId when available (set by
          // the origin-module fallback above).
          let ifaceDefId: DefId | null = originIfaceDefId;
          if (ifaceDefId === null) {
            const tempBinding = this.lookupModuleScope("type", segs[0]!.name);
            ifaceDefId = tempBinding.ok ? tempBinding.value.defId : null;
          }
          if (ifaceDefId !== null) {
            const methodLookup = this.signatureChecker.lookupInterfaceMethod(
              ifaceDefId,
              methodName,
            );
            if (methodLookup.ok) {
              calleeDefId = methodLookup.value.defId;
            }
          }
        } else if (calleeDefId === null && segs.length === 3) {
          // `pkg.Interface.method` (e.g. `std::Display::fmt`): Interface is
          // often absent from the caller's local scope. Resolve via the
          // package-qualified cross-module path (static, instance, or
          // interface method — see makeCrossModuleStaticMethodResolver).
          const pkgName: string = segs[0]!.name;
          const ifaceName: string = segs[1]!.name;
          const ifaceBinding = this.lookupModuleScope("type", ifaceName);
          if (ifaceBinding.ok) {
            const methodLookup = this.signatureChecker.lookupInterfaceMethod(
              ifaceBinding.value.defId,
              methodName,
            );
            if (methodLookup.ok) {
              calleeDefId = methodLookup.value.defId;
            }
          }
          if (calleeDefId === null) {
            const crossHit: DefId | null = this.crossModuleStaticMethodResolver(
              pkgName,
              ifaceName,
              methodName,
            );
            if (crossHit !== null) {
              calleeDefId = crossHit;
            }
          }
        }
      }
    }
    if (calleeDefId !== null && this.pendingInstanceReceiver !== null) {
      // Prepend the receiver as the method's `self` argument. The
      // coercion is driven by the callee's self parameter kind (Spec
      // §8.4): a `ref`/`mut`/`ptr` self receives a pointer, a by-value
      // self receives the VALUE.
      //  - self is ref/ptr, receiver place is ref/ptr (e.g. the
      //    `writer: mut any Writer` field in `self.writer.write(...)`):
      //    pass it directly — an extra Borrow would produce a
      //    pointer-to-pointer.
      //  - self is ref/ptr, receiver is a bare value (e.g. `msg` in
      //    `msg.as_slice()`): emit a Borrow so the C callee receives a
      //    pointer.
      //  - self is by-value, receiver is ref/ptr (e.g. `f.load()` with
      //    `f: ref Flag` and `load(self: Flag)`): materialize the
      //    dereferenced value into a temporary and pass it — passing
      //    the bare reference ICEd codegen (F0903 scalar-arg/
      //    composite-param) because the callee expects the composite.
      //  - self is by-value, receiver is a bare value: pass the value
      //    place directly (a Borrow here would pass a pointer where the
      //    composite self is expected).
      const receiverPlace: Place = this.pendingInstanceReceiver;
      const projected: Result<TypeId, ProjectionReason> = this.projectTypeOfPlace(receiverPlace);
      const receiverType: TypeId = projected.ok
        ? projected.value
        : this.interner.intern(errorType());
      const receiverRepr: TypeRepr = this.interner.resolve(receiverType);
      const receiverIsPointer: boolean = receiverRepr.kind === "Ref" || receiverRepr.kind === "Ptr";
      let selfParamIsValue: boolean = false;
      const selfSig: Signature = this.signatureChecker.signatureOf(calleeDefId);
      if (selfSig.params.length > 0) {
        const selfParam: TypeRepr = selfSig.params[0]!.ty;
        selfParamIsValue = selfParam.kind !== "Ref" && selfParam.kind !== "Ptr";
      }
      if (selfParamIsValue) {
        if (receiverIsPointer) {
          // Materialize the dereferenced receiver value (the payload is
          // Copy here — Phase 7 validated the by-value self call). The
          // temp carries the REFERENT's type, not the reference's.
          const payloadType: TypeId =
            receiverRepr.kind === "Ref" || receiverRepr.kind === "Ptr"
              ? receiverRepr.inner
              : receiverType;
          const valueLocal: LocalId = this.allocLocal(payloadType);
          this.pushInstr({
            kind: "Copy",
            dest: place(valueLocal),
            src: {
              local: receiverPlace.local,
              projections: [{ kind: "Deref" }, ...receiverPlace.projections],
            },
            span: expr.span,
          });
          argOperands.unshift({ kind: "Use", place: place(valueLocal) });
        } else {
          argOperands.unshift({ kind: "Use", place: receiverPlace });
        }
      } else if (receiverIsPointer) {
        argOperands.unshift({ kind: "Use", place: receiverPlace });
      } else {
        let borrowMode: "Shared" | "Unique" = "Shared";
        if (selfSig.params.length > 0) {
          const selfParam: TypeRepr = selfSig.params[0]!.ty;
          if (selfParam.kind === "Ref" && selfParam.mutable) {
            borrowMode = "Unique";
          }
        }
        const refType: TypeId = this.interner.intern({
          kind: "Ref",
          inner: receiverType,
          mutable: borrowMode === "Unique",
        });
        const refLocal: LocalId = this.allocLocal(refType);
        this.emitBorrow(place(refLocal), receiverPlace, borrowMode, expr.span);
        argOperands.unshift({ kind: "Use", place: place(refLocal) });
      }
    } else if (calleeDefId !== null && this.pendingEnumVariantReceiverPath !== null) {
      // 3-segment instance-method call on an enum variant value
      // (e.g. `MemoryOrder.acquire.to_i32()`). The receiver is the
      // enum variant constructor (a constant value), NOT a local.
      // Lower the receiver path as a value expression and prepend
      // it to the argument list. The method's `self` parameter
      // takes the enum by value (variant injection), so no Borrow
      // is needed.
      const receiverPath: Path = this.pendingEnumVariantReceiverPath;
      const receiverOperand: Operand = this.lowerPathExpr(receiverPath, expr.span);
      argOperands.unshift(receiverOperand);
    }
    // Spec §4.7 / §8.5: View coercion at call arguments.
    // When the typechecker validated an implicit view coercion
    // (e.g. `my_text |> hash_bytes()` where `MyText` has
    // `view fun as_slice -> ref Span[Byte]`), Phase 7 accepted the
    // argument but Phase 8 must emit the actual view-function call.
    // We detect the mismatch here and insert a Borrow + Call to the
    // view function before the main call.
    if (calleeDefId !== null) {
      const calleeSig: Signature = this.signatureChecker.signatureOf(calleeDefId);
      const paramCount: number = calleeSig.params.length;
      for (let ai: number = 0; ai < argOperands.length && ai < paramCount; ai++) {
        const argOp: Operand = argOperands[ai]!;
        const argType: TypeId = this.typeOfOperand(argOp);
        const paramRepr: TypeRepr = calleeSig.params[ai]!.ty;
        const paramType: TypeId = this.interner.intern(paramRepr);
        if (argType === paramType) {
          continue;
        }
        const viewResult = this.findSingleStepView(argType, paramType);
        if (!viewResult.ok) {
          continue;
        }
        const viewOperand: Operand = this.emitViewCoercionCall(
          argOp,
          argType,
          viewResult.value,
          expr.span,
        );
        argOperands[ai] = viewOperand;
      }
      this.coerceCallArgsForSumInjection(calleeDefId, argOperands);
    }
    // Closure / local callable without a Fn TypeRepr yet: avoid emitting
    // a Call whose func operand is Const(Null) — fail closed.
    // Full closure env+call bundles are Phase 10 CClosureLowering; until
    // locals are Fn-typed, materialize a zero-valued result.
    if (
      calleeDefId === null &&
      expr.callee.kind === "Path" &&
      expr.callee.path.segments.length === 1
    ) {
      const localName: string = expr.callee.path.segments[0]!.name;
      const localId: LocalId | undefined = this.lookupLocal(
        localName,
        expr.callee.path.segments[0]!.hygieneId,
      );
      if (localId !== undefined) {
        const localDecl: LocalDecl | undefined = this.locals[localId];
        let isFnLocal: boolean = false;
        if (localDecl !== undefined) {
          let localRepr: TypeRepr = this.interner.resolve(localDecl.type);
          while (localRepr.kind === "Ref" || localRepr.kind === "Ptr") {
            localRepr = this.interner.resolve(localRepr.inner);
          }
          isFnLocal = localRepr.kind === "Fn";
        }
        if (!isFnLocal) {
          const resultTypeId: TypeId = this.inferExprType({
            kind: "Call",
            callee: expr.callee,
            args: expr.args,
            span: expr.span,
          });
          const dest: LocalId = this.allocLocal(resultTypeId);
          const resultRepr: TypeRepr = this.interner.resolve(resultTypeId);
          if (resultRepr.kind === "Void" || resultRepr.kind === "Never") {
            // Side-effect-only closure call: no value to materialize.
            return this.makeConstOperand({
              kind: "Null",
              type: this.interner.intern(voidType()),
            });
          }
          this.emitAssign(place(dest), {
            kind: "Null",
            type: resultTypeId,
          });
          return { kind: "Use", place: place(dest) };
        }
      }
    }
    const funcOperand: Operand = ((): Operand => {
      if (calleeDefId !== null) {
        return this.makeGlobalRefOperand(
          calleeDefId,
          this.calleeInstantiationFnType(calleeDefId, expr.callee),
        );
      }
      // Instance-method path calls (`receiver.method`) parse as
      // `Call(Path(receiver, method), args)`. The first segment is the
      // receiver local, not a function value. Using `lowerExpr(callee)`
      // here would emit `Call(Use(receiver))` or a bogus Field
      // projection when method resolution failed, which MetaVm cannot
      // (and must not) treat as a callee DefId.
      //
      // Function-pointer field calls (`(self.wake_fn)(self)`) parse
      // identically, but the Path is a Fn-typed value (Spec §6.6 /
      // §8.5). Those must lower as indirect calls — Const(Null) here
      // produces E0901 in C codegen for `Waker.wake`.
      if (
        expr.callee.kind === "Path" &&
        expr.callee.path.segments.length >= 2 &&
        this.lookupLocal(
          expr.callee.path.segments[0]!.name,
          expr.callee.path.segments[0]!.hygieneId,
        ) !== undefined
      ) {
        const calleeTypeId: TypeId = this.inferExprType(expr.callee);
        let calleeRepr: TypeRepr = this.interner.resolve(calleeTypeId);
        while (calleeRepr.kind === "Ref" || calleeRepr.kind === "Ptr") {
          calleeRepr = this.interner.resolve(calleeRepr.inner);
        }
        if (calleeRepr.kind === "Fn") {
          return this.lowerExpr(expr.callee);
        }
        return this.makeConstOperand({
          kind: "Null",
          type: this.interner.intern(errorType()),
        });
      }
      return this.lowerExpr(expr.callee);
    })();
    // Allocate a destination local for the call's result. The local's
    // type is the callee's declared return type, looked up via the
    // signature checker. This prevents `Error` (poison) from
    // propagating when the callee is a statically-resolvable function
    // (the common case). Falls back to `Error` if the callee is
    // dynamically-typed (e.g. a function pointer or method call).
    let resultType: TypeRepr = errorType();
    // Prefer Phase 7's instantiated call type (Master Plan §13.3) so
    // generic `async fun` payloads such as `sum_range[U64]` are `U64`
    // rather than an unsubstituted TypeVar / Error that would become
    // `Task[Error]` under `asTask` (F0906).
    const typedCallTid: TypeId | undefined = this.typedBody?.exprTyping.get(expr as Expr)?.typeId;
    if (typedCallTid !== undefined) {
      const typedCallRepr: TypeRepr = this.interner.resolve(typedCallTid);
      if (typedCallRepr.kind !== "Error") {
        resultType = typedCallRepr;
      }
    }
    if (resultType.kind === "Error" && calleeDefId !== null) {
      // @derive(RuntimeInfo) synthesis (Spec §17.3): when the callee
      // DefId is the type's DefId (not a function's), and the type's
      // signature carries `@derive(RuntimeInfo)`, the call is a
      // synthesized `Type::info()` accessor. The synthesized return
      // type is a `StructRecord { fields: Span[U8] }` matching the
      // body typechecker's synthesis in `ExprChecker.checkCall` —
      // this is the surface type the C codegen lays out as
      // `aster_TypeInfo_t` (which is exactly `{ aster_bytes_t fields; }`).
      if (this.typeInfoAccessorCalls.has(calleeDefId)) {
        const u8Type: TypeRepr = primType("U8");
        const spanOfU8: TypeRepr = { kind: "Span", elem: this.interner.intern(u8Type) };
        const fieldsMap: Map<string, TypeId> = new Map();
        fieldsMap.set("fields", this.interner.intern(spanOfU8));
        resultType = { kind: "StructRecord", fields: fieldsMap, open: false };
      } else {
        // C-like intrinsics with known semantics (Master Plan §16.3.1).
        // The `addr` builtin takes a place expression of type `T` and
        // produces `Ptr<T>` (Spec §2.1 line 53). The typechecker
        // ({@link ExprChecker.typeIntrinsicAddr}) computes this
        // correctly, but the builtin's synthetic signature (returned
        // by {@link SignatureCheck.signatureOfBuiltin}) has
        // `returnType: voidType()` — a generic placeholder that
        // does not reflect the actual return type. We override the
        // return type here by inferring the argument's type and
        // wrapping it in `Ptr`, mirroring the typechecker's logic.
        const entry: BuiltinEntry | undefined = BUILTINS_BY_NAME.get("addr");
        const isAddr: boolean = entry !== undefined && entry.defId === calleeDefId;
        if (isAddr && expr.args.length === 1) {
          const argTypeId: TypeId = this.inferExprType(expr.args[0]!.expr);
          resultType = { kind: "Ptr", inner: argTypeId };
        } else {
          // C-like intrinsics with Usize results (Master Plan §16.3.1):
          // `size_of` / `align_of` / `offset_of` / `array_len` /
          // `span_len` all produce `Usize`. The builtin synthetic
          // signature (`signatureOfBuiltin`) has `returnType:
          // voidType()` — a placeholder — so when Phase 7's recorded
          // call type is unavailable (e.g. the call sits inside a
          // nested `const` initializer that Phase 7 binds but does not
          // re-typecheck), the dest local would be Void-typed and any
          // arithmetic on it would ICE at C codegen. Override with the
          // hardwired Usize result type.
          const isUsizeIntrinsic: boolean = (
            ["size_of", "align_of", "offset_of", "array_len", "span_len"] as const
          ).some((intrName: string): boolean => {
            const intrEntry: BuiltinEntry | undefined = BUILTINS_BY_NAME.get(intrName);
            return intrEntry !== undefined && intrEntry.defId === calleeDefId;
          });
          if (isUsizeIntrinsic) {
            resultType = primType("Usize");
          } else {
            const sig: Signature = this.signatureChecker.signatureOf(calleeDefId);
            if (sig.returnType !== null) {
              // If the callee is generic, infer the type arguments from the
              // call's argument types and substitute them into the declared
              // return type. This produces the correct instantiated return
              // type (e.g. `MutBypass[Bool]` for `core.MutBypass.new(false)`
              // instead of the uninstantiated `MutBypass[T]`). Explicit
              // type args from the path's generics (e.g.
              // `with_c_path[I32](...)`) override inferred bindings
              // positionally (Spec §6.6 bidirectional inference).
              let returnType: TypeRepr = sig.returnType;
              if (sig.genericParams.length > 0) {
                const argTypeIds: TypeId[] = expr.args.map((arg: Arg): TypeId =>
                  this.inferExprType(arg.expr),
                );
                const explicitArgs: TypeId[] = this.extractExplicitCallTypeArgs(expr.callee);
                const inferredArgs: TypeId[] = this.computeGenericTypeArgs(
                  sig,
                  argTypeIds,
                  explicitArgs,
                );
                if (inferredArgs.length > 0) {
                  returnType = this.signatureChecker.substituteTypeVars(
                    sig.returnType,
                    sig.genericParams,
                    inferredArgs,
                  );
                }
              }
              resultType = returnType;
            }
          }
        }
      }
    } else if (calleeDefId === null) {
      // Indirect call through a function-pointer value. The callee
      // expression's type is a `Fn` TypeRepr (or `Ref<Fn>` for a
      // `ref (ptr Byte) -> R` parameter). Recover the return type
      // from the Fn TypeRepr so the dest local is typed correctly
      // (e.g. `uint32_t` for `apply_twice(f: ref (U32) -> U32, x)`
      // rather than `void*`). Without this, the call result would
      // be stored in a `void*` local, and passing it as an argument
      // to a subsequent call expecting `uint32_t` would fail with
      // `-Wint-conversion` at C compile time.
      const calleeTypeId: TypeId = this.inferExprType(expr.callee);
      const calleeRepr: TypeRepr = this.interner.resolve(calleeTypeId);
      let fnRepr: TypeRepr | null = null;
      if (calleeRepr.kind === "Fn") {
        fnRepr = calleeRepr;
      } else if (calleeRepr.kind === "Ref" || calleeRepr.kind === "Ptr") {
        const innerRepr: TypeRepr = this.interner.resolve(calleeRepr.inner);
        if (innerRepr.kind === "Fn") {
          fnRepr = innerRepr;
        }
      }
      if (fnRepr !== null && fnRepr.kind === "Fn") {
        const retRepr: TypeRepr = this.interner.resolve(fnRepr.ret);
        if (retRepr.kind !== "Error") {
          resultType = retRepr;
        }
      }
    }
    const payloadTypeId: TypeId = this.interner.intern(resultType);
    const destTypeId: TypeId = ((): TypeId => {
      // Spec §12.1: a call to an `async fun` ALWAYS produces `Task[T]`
      // (the dormant state-machine handle) — not only under an explicit
      // `spawn`/`await` context. The asTask flag covers the spawn/await
      // sites; the callee-side check covers bare async calls, whose dest
      // must agree with Phase 7's Task-typed call result.
      const calleeIsAsync: boolean =
        calleeDefId !== null && this.signatureChecker.isAsyncFunction(calleeDefId);
      if (!asTask && !calleeIsAsync) {
        return payloadTypeId;
      }
      const existingPayload: LookupResult<TypeId> = this.unwrapTaskPayload(payloadTypeId);
      if (existingPayload.ok) {
        return this.makeTaskType(existingPayload.value);
      }
      if (this.interner.resolve(payloadTypeId).kind === "Error") {
        return payloadTypeId;
      }
      return this.makeTaskType(payloadTypeId);
    })();
    const dest: LocalId = this.allocLocal(destTypeId);
    // The Call instruction's `next` field points to a fresh block that
    // becomes the new current block after the call returns.
    const nextBlock: number = this.allocBlockId();
    // Spec §5.2 Move Rules: passing a non-Copy value into a by-value
    // parameter is a MOVE — the source binding is invalidated and any
    // subsequent access to it is a hard E0704. Materialize each such
    // argument through a real `Move` instruction so the move-state
    // dataflow (and the E0701 move-while-borrowed rule) sees it.
    // Borrow-convention parameters (`ref`/`ptr` params, method
    // receivers, the `addr` builtin) do NOT move — see the helper.
    this.materializeByValueArgMoves(argOperands, calleeDefId, expr.span);
    this.callCount += 1;
    this.pushInstr({
      kind: "Call",
      dest: place(dest),
      func: funcOperand,
      args: argOperands,
      next: makeBlockId(nextBlock),
      unwind: this.currentUnwindBlockId !== null ? makeBlockId(this.currentUnwindBlockId) : null,
      span: expr.span,
    });
    // Spec §12.1 (Task[T] linearity): a `Task[T]` argument passed BY
    // VALUE transfers ownership into the callee, so the source local in
    // the caller's frame must not be finalized at scope exit. Its
    // `consumed` / `coro_ptr` state is owned by the callee (or the
    // executor, for detached tasks) after the transfer — finalizing the
    // stale caller-side copy would trip the Finalizer's linearity
    // panic on an unconsumed task. Reference-typed parameters
    // (`ref` / `mut` receivers like `Task.cancel`) do not move.
    this.markTaskArgsMovedOut(argOperands, calleeDefId);
    this.finishBlock();
    this.currentBlockId = nextBlock;
    this.currentInstrs = [];
    return { kind: "Use", place: place(dest) };
  }

  /**
   * Spec §5.2 Move Rules: materialize by-value non-Copy arguments
   * through real `Move` instructions.
   *
   * For each argument whose operand is a `Use` of a non-Copy place and
   * whose parameter binds BY VALUE (the parameter's type is not a
   * `ref`/`ptr` borrow), a fresh temporary is allocated and the
   * argument's value is MOVED into it: the `Move` instruction records
   * the invalidation for the RegionGraph's §5.2 move-state dataflow
   * (any subsequent use of the source binding is a hard E0704) and subjects
   * the transfer to the loan checker's move-while-borrowed rule
   * (E0701). The source local's scope-exit drop is elided — ownership
   * transferred — matching the `let`/`var`/assignment move discipline.
   *
   * Borrow-convention transfers are excluded: a `ref`/`ptr` parameter
   * (including every `self: ref Self` / `self: mut Self` receiver —
   * the receiver lowering passes a Borrow temp whose type is a Ref)
   * borrows rather than consumes, and the `addr` builtin takes the
   * ADDRESS of its operand without consuming it.
   *
   * @param argOperands - The call's argument operands (mutated in place
   *   so moved arguments reference their materialized temporaries).
   * @param calleeDefId - The resolved callee (null = indirect call, no
   *   parameter conventions known — nothing is materialized).
   * @param span        - Source span of the call.
   */
  private materializeByValueArgMoves(
    argOperands: Operand[],
    calleeDefId: DefId | null,
    span: SourceSpan,
  ): void {
    if (calleeDefId === null) {
      return;
    }
    const addrEntry: BuiltinEntry | undefined = BUILTINS_BY_NAME.get("addr");
    if (addrEntry !== undefined && addrEntry.defId === calleeDefId) {
      return;
    }
    const sig: Signature = this.signatureChecker.signatureOf(calleeDefId);
    for (let i: number = 0; i < argOperands.length; i++) {
      const op: Operand | undefined = argOperands[i];
      if (op === undefined || op.kind !== "Use") {
        continue;
      }
      const param: ParamInfo | undefined = sig.params[i];
      if (param !== undefined) {
        if (param.ty.kind === "Ref" || param.ty.kind === "Ptr") {
          continue;
        }
      }
      const argTypeId: TypeId = this.typeOfOperand(op);
      // An unresolvable operand type is MIR poison (typeOfOperand's
      // Error fallback): it is not a provable non-Copy transfer, and
      // materializing it would allocate an Error-typed local that
      // ICEs codegen (F0906 dependent-typedef demand). Leave the
      // poisoned operand on the ordinary Assign path — a poisoned body
      // fails loudly elsewhere before emission.
      if (this.interner.resolve(argTypeId).kind === "Error") {
        continue;
      }
      if (this.isCopyType(argTypeId)) {
        continue;
      }
      const temp: LocalId = this.allocLocal(argTypeId, span);
      this.moveCount += 1;
      this.pushInstr({ kind: "Move", dest: place(temp), src: op.place, span });
      argOperands[i] = { kind: "Use", place: place(temp) };
      this.removeLocalFromCurrentScopeDrops(op);
      // The TEMP's ownership leaves at the consuming call (the callee
      // finalizes the by-value parameter) — probe p66d caught the
      // enrolled temp being finalized a SECOND time at the caller's
      // scope exit ("77" double-finalize). Splice it from the drop
      // list; a panic between the Move and the Call leaks (never
      // double-finalizes).
      this.removeLocalFromScopeDropsByLocal(temp);
    }
  }

  /**
   * Splice one local out of the current scope's declared-drop list by
   * raw LocalId (the temp-ownership form of
   * {@link removeLocalFromCurrentScopeDrops}, whose operand form only
   * accepts whole-local Use operands).
   *
   * @param localId - The local to stop scope-dropping.
   */
  private removeLocalFromScopeDropsByLocal(localId: LocalId): void {
    const declared: LocalId[] = this.currentScope.declaredLocals;
    const idx: number = declared.lastIndexOf(localId);
    if (idx >= 0) {
      declared.splice(idx, 1);
    }
  }

  /**
   * Public place-management query for the §5.2 move-state analysis: a
   * place is UNMANAGED — not a binding whose move-state the Spec's
   * Move Rules govern — when (a) its projection chain dereferences a
   * RAW POINTER (`ptr T`): the pointee's freshness is established
   * outside this body (executor result slots, `unsafe` rebind idioms,
   * vtable calls), or (b) it reaches through a dynamic
   * Index/Subslice: a runtime index does not statically name one
   * element, so per-element move state is not expressible — the
   * iteration protocol (e.g. `for move x in span`) re-establishes
   * element freshness each step. Field projections remain fully
   * tracked (§5.2 Partial Moves).
   *
   * @param p - The place to classify.
   * @returns `true` when the place is unmanaged storage.
   */
  public placeIsUnmanaged(p: Place): boolean {
    const baseDecl: LocalDecl | undefined = this.locals[p.local];
    if (baseDecl === undefined) {
      return false;
    }
    let currentType: TypeId = baseDecl.type;
    for (const proj of p.projections) {
      if (proj.kind === "Deref" && this.interner.resolve(currentType).kind === "Ptr") {
        return true;
      }
      if (proj.kind === "Index" || proj.kind === "Subslice") {
        return true;
      }
      const nextResult: Result<TypeId, ProjectionReason> = this.projectOneType(currentType, proj);
      if (!nextResult.ok) {
        return false;
      }
      currentType = nextResult.value;
    }
    return false;
  }

  /**
   * Public raw-pointer-local query for the §5.2 move-state analysis:
   * the RegionGraph exempts places reached through a deref of a local
   * whose type is a raw `ptr T` — the pointee is unmanaged storage,
   * not a binding (see {@link RegionGraph.placeIsUntracked}).
   *
   * @param local - The place's base local.
   * @returns `true` when the local's declared type is a raw pointer.
   */
  public localIsRawPointer(local: LocalId): boolean {
    const decl: LocalDecl | undefined = this.locals[local];
    if (decl === undefined) {
      return false;
    }
    return this.interner.resolve(decl.type).kind === "Ptr";
  }

  /**
   * Lower a `MethodCall` expression (`receiver.method(args)`).
   *
   * Desugars to a direct call on the resolved method's DefId. The
   * receiver becomes the first argument.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerMethodCallExpr(expr: {
    readonly receiver: Expr;
    readonly method: import("../phase3_parser/AstNodes").DeclIdent;
    readonly args: readonly Arg[];
    readonly span: SourceSpan;
  }): Operand {
    const receiverOperand: Operand = this.lowerExpr(expr.receiver);
    // Zero-arg method-call sugar on a synthesized StructRecord: per
    // Spec §8.5, structural records are pure structural shapes with
    // no inherent methods. A zero-argument method call
    // `record.field()` on a StructRecord-typed receiver is therefore
    // unambiguously a field read — the only operations a structural
    // record supports are field accesses, so a parenthesized zero-arg
    // invocation desugars to `record.field`. This handles the
    // `.fields()` chain on `Type::info()` results (Spec §17.3): the
    // body typechecker synthesizes a `StructRecord { fields: Span[U8] }`
    // return type for `Type::info()`, and the downstream `.fields()`
    // call is the field-read sugar.
    if (
      expr.args.length === 0 &&
      expr.method.kind === "Name" &&
      receiverOperand.kind === "Use" &&
      receiverOperand.place.projections.length === 0
    ) {
      const receiverLocalId: LocalId = receiverOperand.place.local;
      const receiverDecl: LocalDecl | undefined = this.locals[receiverLocalId];
      if (receiverDecl !== undefined) {
        const receiverRepr: TypeRepr = this.interner.resolve(receiverDecl.type);
        if (receiverRepr.kind === "StructRecord" && receiverRepr.fields.has(expr.method.name)) {
          // Lower as a field access on the receiver.
          const fieldIndex: number = this.resolveFieldIndexByStructRecord(
            receiverDecl.type,
            expr.method.name,
          );
          if (fieldIndex >= 0) {
            const projectedPlace: Place = {
              local: receiverLocalId,
              projections: [
                ...receiverOperand.place.projections,
                { kind: "Field", index: fieldIndex },
              ],
            };
            return { kind: "Use", place: projectedPlace };
          }
        }
      }
    }
    const argOperands: Operand[] = expr.args.map((arg: Arg): Operand => this.lowerExpr(arg.expr));
    // Resolve the method's DefId. The resolution strategy follows
    // the body typechecker's Tier 1 hierarchy (Spec §8.4):
    //
    //   (a) Inherent instance method (Spec §8.4 Tier 1, §8.5):
    //       Consult `extendInstanceMethods` keyed by
    //       `${receiverTypeDefId}::${methodName}`. This is the
    //       canonical resolution path for `recv.method()` calls
    //       where the method is declared in an
    //       `extend Type do view fun method(self, ...) end` block
    //       or a `conform Type to I do fun method(self, ...) end`
    //       block. Only view-fun instance methods are registered
    //       with the BorrowChecker (see NameBinder.ts's
    //       `collectExtendInstanceMethods`), so this path only
    //       resolves calls to view funs — non-view instance methods
    //       fall through to (b) and (c).
    //   (b) Local value-namespace binding (top-level function,
    //       extend-block static method, or local closure capture):
    //       `this.lookupModuleScope( "value", methodName)`.
    //   (c) Cross-module static-method resolver: iterates every
    //       resolved module's `extendStaticMethods` map and returns
    //       the first method with the matching name.
    //
    // If none of (a)/(b)/(c) match, `calleeDefId` remains `null`
    // and the codegen emits `/* unknown callee */ 0`.
    const methodName: string = expr.method.kind === "Name" ? expr.method.name : "_";
    let calleeDefId: DefId | null = ((): DefId | null => {
      const typedRaw: DefId | null =
        this.typedBody?.exprTyping.get(expr as Expr)?.resolvedCalleeDefId ?? null;
      if (typedRaw !== null && isCanonical(typedRaw)) {
        return typedRaw;
      }
      const r = this.resolveInherentInstanceMethod(expr.receiver, methodName);
      return r.ok ? r.value : null;
    })();
    if (calleeDefId === null) {
      const binding = this.lookupModuleScope("value", methodName);
      calleeDefId = binding.ok ? binding.value.defId : null;
    }
    if (calleeDefId === null) {
      // Cross-module static-method resolution. Per Spec §6.6 / §6.10,
      // `extend Type do fun method(...) end` blocks define static
      // methods that are visible across module boundaries. When the
      // current module's value namespace doesn't contain the method
      // (e.g. `core.MutBypass.new(false)` where `new` is defined in
      // `core`'s `extend MutBypass[T]` block), fall back to the
      // cross-module resolver. The resolver iterates every resolved
      // module's `extendStaticMethods` map and returns the first
      // method with the matching name. This is imprecise (multiple
      // types could define methods with the same name) but matches
      // the body checker's behavior of emitting a warning rather
      // than rejecting the call.
      //
      // NOTE: The cross-module resolver does NOT consult
      // `extendInstanceMethods` — non-view instance methods' bodies
      // are not emitted to C, so resolving a call to one would
      // produce a link error. View-fun instance methods are resolved
      // by the local `extendInstanceMethods` map (path (a) above);
      // the cross-module fallback is only for static methods.
      calleeDefId = this.crossModuleStaticMethodResolver("", "", methodName);
    }
    // Spec §11.7 / §12.3.1: origin-module fallback for method calls.
    // When the method identifier carries `originModuleId` (set by
    // QuoteExpander during CTFE expansion), and the method cannot be
    // resolved by any of the above strategies, resolve it against the
    // origin module's scope (e.g. `write_str` from `std` in an
    // @implicit_unquote expansion site).
    if (
      calleeDefId === null &&
      expr.method.kind === "Name" &&
      expr.method.originModuleId !== undefined
    ) {
      const originId: number = expr.method.originModuleId;
      const originMethodDefId: DefId | null = this.originModuleCalleeResolver(
        originId,
        methodName,
        "value",
      );
      if (originMethodDefId !== null) {
        calleeDefId = originMethodDefId;
      }
    }
    // Spec §8.4 Tier 3: method call on a TypeVar receiver with
    // `where T: Iface…` bounds (e.g. `device.log(...)` where
    // `device: mut T` and `T: Logger & Flusher`).
    if (calleeDefId === null) {
      const recvTypeId: TypeId = this.typeOfOperand(receiverOperand);
      const methodRes = this.resolveInherentInstanceMethodByType(recvTypeId, methodName);
      calleeDefId = methodRes.ok ? methodRes.value : null;
    }
    const funcOperand: Operand =
      calleeDefId !== null
        ? this.makeGlobalRefOperand(calleeDefId, this.interner.intern(voidType()))
        : this.makeConstOperand({ kind: "Null", type: this.interner.intern(errorType()) });
    // Allocate a destination local for the method call's result.
    // The local's type is the callee's declared return type when
    // statically resolvable.
    let resultType: TypeRepr = errorType();
    if (calleeDefId !== null) {
      const sig: Signature = this.signatureChecker.signatureOf(calleeDefId);
      if (sig.returnType !== null) {
        resultType = sig.returnType;
      }
    }
    const dest: LocalId = this.allocLocal(this.interner.intern(resultType));
    // Coerce the receiver to the callee's self parameter kind (Spec
    // §8.4): a by-value `self` receives the dereferenced VALUE (not the
    // reference — passing it raw ICEd codegen with F0903
    // scalar-arg/composite-param), a `ref`/`mut` self borrows a bare
    // value receiver, and a reference receiver passes through.
    const coercedReceiver: Operand =
      calleeDefId !== null
        ? this.coerceReceiverForSelf(calleeDefId, receiverOperand, expr.span)
        : receiverOperand;
    const callArgs: Operand[] = [coercedReceiver, ...argOperands];
    if (calleeDefId !== null) {
      this.coerceCallArgsForSumInjection(calleeDefId, callArgs);
    }
    const nextBlock: number = this.allocBlockId();
    // Spec §5.2 Move Rules (same discipline as the direct-call path):
    // by-value non-Copy arguments — including a by-value `self` — are
    // materialized through real `Move` instructions; `ref`/`mut`
    // receivers and `ptr` params borrow and are left untouched.
    this.materializeByValueArgMoves(callArgs, calleeDefId, expr.span);
    this.callCount += 1;
    this.pushInstr({
      kind: "Call",
      dest: place(dest),
      func: funcOperand,
      args: callArgs,
      next: makeBlockId(nextBlock),
      unwind: this.currentUnwindBlockId !== null ? makeBlockId(this.currentUnwindBlockId) : null,
      span: expr.span,
    });
    this.finishBlock();
    this.currentBlockId = nextBlock;
    this.currentInstrs = [];
    return { kind: "Use", place: place(dest) };
  }

  /**
   * Coerce a method-call receiver operand to the callee's self
   * parameter kind (Spec §8.4).
   *
   *  - self is `ref`/`mut`/`ptr`, receiver is already a reference →
   *    pass through (an extra Borrow would be a pointer-to-pointer).
   *  - self is `ref`/`mut`/`ptr`, receiver is a bare value → emit a
   *    Borrow (mode per the self param's mut-ness).
   *  - self is by-value, receiver is a reference → materialize the
   *    dereferenced value into a temporary and pass it (the callee
   *    expects the composite; passing the raw reference produced an
   *    F0903 codegen ICE on legal programs like `f.load()` with
   *    `f: ref Flag` and `load(self: Flag)`).
   *  - self is by-value, receiver is a bare value → pass through.
   *
   * @param calleeDefId     - The resolved method's DefId.
   * @param receiverOperand - The lowered receiver operand.
   * @param span            - The call's source span.
   * @returns The coerced receiver operand.
   */
  private coerceReceiverForSelf(
    calleeDefId: DefId,
    receiverOperand: Operand,
    span: SourceSpan,
  ): Operand {
    if (receiverOperand.kind !== "Use") {
      return receiverOperand;
    }
    const sig: Signature = this.signatureChecker.signatureOf(calleeDefId);
    if (sig.params.length === 0) {
      return receiverOperand;
    }
    const selfParam: TypeRepr = sig.params[0]!.ty;
    const selfIsRef: boolean = selfParam.kind === "Ref" || selfParam.kind === "Ptr";
    const recvType: TypeId = this.typeOfOperand(receiverOperand);
    const recvRepr: TypeRepr = this.interner.resolve(recvType);
    const recvIsRef: boolean = recvRepr.kind === "Ref" || recvRepr.kind === "Ptr";
    if (selfIsRef) {
      if (recvIsRef) {
        return receiverOperand;
      }
      const borrowMode: "Shared" | "Unique" =
        selfParam.kind === "Ref" && selfParam.mutable ? "Unique" : "Shared";
      const refType: TypeId = this.interner.intern({
        kind: "Ref",
        inner: recvType,
        mutable: borrowMode === "Unique",
      });
      const refLocal: LocalId = this.allocLocal(refType);
      this.emitBorrow(place(refLocal), receiverOperand.place, borrowMode, span);
      return { kind: "Use", place: place(refLocal) };
    }
    if (recvRepr.kind !== "Ref" && recvRepr.kind !== "Ptr") {
      return receiverOperand;
    }
    // By-value self through a reference receiver: materialize the
    // dereferenced value (the payload is Copy — Phase 7 validated the
    // by-value self call). The temp carries the REFERENT's type, not
    // the reference's.
    const payloadType: TypeId = recvRepr.inner;
    const valueLocal: LocalId = this.allocLocal(payloadType);
    this.pushInstr({
      kind: "Copy",
      dest: place(valueLocal),
      src: {
        local: receiverOperand.place.local,
        projections: [{ kind: "Deref" }, ...receiverOperand.place.projections],
      },
      span,
    });
    return { kind: "Use", place: place(valueLocal) };
  }

  /**
   * Resolve `${typeDefId}::${methodName}` when the receiver's interned
   * DefId does not match the AMU-primed type-export DefId, by comparing
   * source type names (Spec §8.4 Tier 1).
   *
   * @param targetTypeDefId - Receiver type DefId from the interned TypeRepr.
   * @param methodName - Inherent method name.
   * @returns The method DefId when exactly one same-named owner matches.
   */
  private lookupInstanceMethodByTypeName(
    targetTypeDefId: DefId,
    methodName: string,
  ): LookupResult<DefId> {
    const typeSym = this.signatureChecker.defTableRef.lookup(targetTypeDefId);
    if (typeSym === undefined || typeSym.name.length === 0) {
      return notFound<DefId>();
    }
    return this.lookupMethodByOwnerTypeName(this.extendInstanceMethods, typeSym.name, methodName);
  }

  /**
   * Find `${ownerDefId}::${methodName}` whose owner type's source name
   * matches {@link typeName} (AMU-primed vs source-imported DefId split).
   *
   * @param methods - Static or instance method map.
   * @param typeName - Owner type source name (e.g. `Ident`, `Expr`).
   * @param methodName - Method name (`new`, `is_tuple`, …).
   * @returns The method DefId when exactly one owner name matches.
   */
  private lookupMethodByOwnerTypeName(
    methods: ReadonlyMap<string, DefId>,
    typeName: string,
    methodName: string,
  ): LookupResult<DefId> {
    const suffix: string = `::${methodName}`;
    let found: DefId | null = null;
    for (const [key, methodDefId] of methods) {
      if (!key.endsWith(suffix)) {
        continue;
      }
      const ownerRaw: number = Number(key.slice(0, key.length - suffix.length));
      if (!Number.isInteger(ownerRaw)) {
        continue;
      }
      const ownerSym = this.signatureChecker.defTableRef.lookup(ownerRaw as DefId);
      if (ownerSym === undefined || ownerSym.name !== typeName) {
        continue;
      }
      if (found !== null && found !== methodDefId) {
        return notFound<DefId>();
      }
      found = methodDefId;
    }
    if (found === null) {
      return notFound<DefId>();
    }
    return ok<DefId, NotFound>(found);
  }

  /**
   * Resolve `Interface::method` to the method DefId allocated by
   * {@link SignatureChecker.lookupInterfaceMethod}.
   *
   * Works for source-present `InterfaceDecl` members and for AMU-primed
   * contracts (`primeInterfaceMethod` / Fn-typed Section 3 fields). The
   * returned DefId's signature carries `raises`, which `handle` uses
   * instead of poison `Error`.
   *
   * @param typeDefId - Candidate interface DefId.
   * @param methodName - Method name (`fmt`, `write`, …).
   * @returns The method DefId, or `NotFound` when `typeDefId` is not
   *          an interface or has no such method.
   */
  private lookupInterfaceMethodCallee(typeDefId: DefId, methodName: string): LookupResult<DefId> {
    const sig: Signature = this.signatureChecker.signatureOf(typeDefId);
    if (sig.kind !== "interface") {
      return notFound<DefId>();
    }
    const methodLookup: Result<Signature, string> = this.signatureChecker.lookupInterfaceMethod(
      typeDefId,
      methodName,
    );
    if (!methodLookup.ok) {
      return notFound<DefId>();
    }
    return ok<DefId, NotFound>(methodLookup.value.defId);
  }

  /**
   * Resolve a Tier 1 inherent instance-method call of the form
   * `recv.method(args...)` (Spec §8.4 Tier 1, §8.5) by looking up
   * the method in the enclosing module's `extendInstanceMethods` map,
   * keyed by `${receiverTypeDefId}::${methodName}`.
   *
   * The receiver's type is inferred via {@link inferExprType}. Ref and
   * MutBypass wrappers are stripped to access the underlying aggregate's
   * DefId (Spec §6.6: method resolution auto-dereferences through
   * references). The aggregate is then mapped to its typeDefId via
   * {@link typeDefIdOfRepr}.
   *
   * Only view-fun instance methods are registered with the
   * BorrowChecker (see `NameBinder.collectExtendInstanceMethods`), so
   * this method only resolves calls to view funs. Non-view instance
   * methods are not emitted to C and must fall through to other
   * resolution paths.
   *
   * @param receiverExpr - The method-call receiver expression.
   * @param methodName   - The method's source-level name.
   * @returns The method's DefId, or `null` if no inherent instance
   *          method matches.
   */
  private resolveInherentInstanceMethod(
    receiverExpr: Expr,
    methodName: string,
  ): LookupResult<DefId> {
    const recvTypeId: TypeId = this.inferExprType(receiverExpr);
    return this.resolveInherentInstanceMethodByType(recvTypeId, methodName);
  }

  /**
   * Resolve a Tier 1 inherent instance-method call by the receiver's
   * `TypeId` (Spec §8.4 Tier 1, §8.5). This is the type-based core of
   * {@link resolveInherentInstanceMethod}, exposed separately so that
   * callers that already have the receiver's TypeId (e.g. when
   * resolving a 2-segment `local.method()` path call where the local
   * is known) can avoid the round-trip through `inferExprType`.
   *
   * @param recvTypeId - The receiver's TypeId.
   * @param methodName - The method's source-level name.
   * @returns The method's DefId, or `null` if no inherent instance
   *          method matches.
   */
  private resolveInherentInstanceMethodByType(
    recvTypeId: TypeId,
    methodName: string,
  ): LookupResult<DefId> {
    let recvRepr: TypeRepr = this.interner.resolve(recvTypeId);
    // `extend ptr T` / `extend ref T` / `extend mut T` / `extend [T; N]`
    // methods are keyed by the constructor (Spec §4.2 / §6.10). Resolve
    // those before peeling wrappers. Raw `ptr` is not auto-dereferenced.
    const constructorMethod: LookupResult<DefId> = this.constructorInstanceMethod(
      recvRepr,
      methodName,
    );
    if (constructorMethod.ok) {
      return constructorMethod;
    }
    // Peel `ref` / `mut` and `MutBypass` so methods on the referent
    // remain reachable. One step for a borrow; repeat only while the
    // wrapper is still a borrow or MutBypass (not a raw pointer).
    while (recvRepr.kind === "Ref" || recvRepr.kind === "MutBypass") {
      recvRepr = this.interner.resolve(recvRepr.inner);
      const peeled: LookupResult<DefId> = this.constructorInstanceMethod(recvRepr, methodName);
      if (peeled.ok) {
        return peeled;
      }
    }
    if (recvRepr.kind === "Any") {
      for (const iface of recvRepr.interfaces) {
        const methodSigResult = this.signatureChecker.lookupInterfaceMethod(
          iface.defId,
          methodName,
        );
        if (methodSigResult.ok) {
          return ok<DefId, NotFound>(methodSigResult.value.defId);
        }
      }
    }
    // Spec §8.4 Tier 3: TypeVar receiver with `where T: Iface` bounds.
    // Prefer bound-interface methods over the enclosing conform/extend
    // type's same-named method (which would incorrectly recurse for
    // `Display::fmt(self.get())` inside `Counted.fmt`).
    if (recvRepr.kind === "TypeVar") {
      const tier3 = this.resolveTier3BoundMethod(recvRepr.id, methodName);
      if (tier3.ok) {
        return tier3;
      }
    }
    let targetTypeDefId: DefId | null = ((): DefId | null => {
      const r = this.typeDefIdOfRepr(recvRepr);
      return r.ok ? r.value : null;
    })();
    // When a user/core `struct Task[T]` (or similar) shadows a builtin
    // intrinsic, `extend Task` methods are keyed under the struct's
    // DefId while spawn/await may still produce the intrinsic TypeRepr.
    // Prefer the concrete (non-builtin) DefId so `task.cancel()` resolves
    // (Spec §8.4 Tier 1 / Master Plan §15.4).
    if (recvRepr.kind === "Task" || recvRepr.kind === "Maybe" || recvRepr.kind === "Span") {
      const shadowName: string =
        recvRepr.kind === "Task" ? "Task" : recvRepr.kind === "Maybe" ? "Maybe" : "Span";
      const concreteDefIdRes = this.resolveConcreteShadowTypeDefId(shadowName);
      if (concreteDefIdRes.ok) {
        targetTypeDefId = concreteDefIdRes.value;
      }
    }
    if (targetTypeDefId === null && recvRepr.kind === "TypeVar") {
      if (this.defId !== null) {
        targetTypeDefId = this.signatureChecker.extendMethodToTypeMap.get(this.defId) ?? null;
      }
      if (targetTypeDefId === null && this.decl !== null) {
        const declName: string | null = this.decl.name.kind === "Name" ? this.decl.name.name : null;
        if (declName !== null) {
          const nameBinding = this.lookupModuleScope("value", declName);
          if (nameBinding.ok) {
            targetTypeDefId =
              this.signatureChecker.extendMethodToTypeMap.get(nameBinding.value.defId) ?? null;
          }
        }
      }
    }
    if (targetTypeDefId === null) {
      // Erased generic receiver (Error/Void) or TypeVar whose exact id
      // failed to match a Bound LHS: still resolve via where-bounds.
      if (recvRepr.kind === "Error" || recvRepr.kind === "Void" || recvRepr.kind === "TypeVar") {
        const tier3Erased = this.resolveTier3BoundMethod(-1, methodName);
        if (tier3Erased.ok) {
          return tier3Erased;
        }
      }
      return notFound<DefId>();
    }
    const key: string = `${targetTypeDefId as number}::${methodName}`;
    const methodDefId: DefId | undefined = this.extendInstanceMethods.get(key);
    if (methodDefId !== undefined) {
      return ok<DefId, NotFound>(methodDefId);
    }
    // AMU-primed inherent methods are keyed by the Sec3 type-export
    // DefId. Source-imported uses of the same type (e.g. `Expr` on
    // `print`'s `args_expr`) may intern a distinct Opaque DefId. When
    // the exact-key lookup misses, match `${owner}::${methodName}`
    // whose owner type has the same source name (Spec §8.4 Tier 1).
    const byName: LookupResult<DefId> = this.lookupInstanceMethodByTypeName(
      targetTypeDefId,
      methodName,
    );
    if (byName.ok) {
      return byName;
    }
    // Inside `extend Iface` template MIR (Self may still be the
    // interface Opaque before/without TypeVar binding), resolve
    // `self.read` to the interface method DefId — never the FFI value
    // namespace `read`. Phase 9 rewrites these to the concrete conform
    // body once Self is substituted (Master Plan §15.4).
    const targetSig: Signature = this.signatureChecker.signatureOf(targetTypeDefId);
    if (targetSig.kind === "interface") {
      const ifaceMethod = this.signatureChecker.lookupInterfaceMethod(targetTypeDefId, methodName);
      if (ifaceMethod.ok) {
        return ok<DefId, NotFound>(ifaceMethod.value.defId);
      }
    }
    // Spec §8.4 Tier 1.5: inherent via conformance — walk Σ for every
    // interface the receiver's type conforms to and look up
    // `<interfaceDefId>::${methodName}` in `extendInstanceMethods`.
    // Handles `sin.read_line()` where `sin: Stdin`, `read_line` lives in
    // `extend Reader`, and `Stdin` conforms to `Reader` (mirrors
    // ExprChecker method resolution).
    for (const witness of this.conformanceWitnesses) {
      if (witness.targetType !== targetTypeDefId) {
        continue;
      }
      const ifaceKey: string = `${witness.interfaceType as number}::${methodName}`;
      const ifaceInstanceDefId: DefId | undefined = this.extendInstanceMethods.get(ifaceKey);
      if (ifaceInstanceDefId !== undefined) {
        return ok<DefId, NotFound>(ifaceInstanceDefId);
      }
    }
    // Structural-alias fallback (Spec §4.1, §8.5): the receiver's
    // type may have been canonicalized at signature resolution time,
    // losing the original source-level type identity. The most
    // prominent case is `Text`, which per Spec §4.1 is structurally
    // `Span[U8]` — `SignatureCheck.resolveBuiltinType("Text")`
    // returns `{ kind: "Span", elem: U8 }`, so any value of type
    // `Text` has its TypeRepr canonicalized to `Span<U8>`. But
    // `extend Text do view fun as_slice(self: ref Text) ... end` is
    // keyed in `extendInstanceMethods` under the **Text** builtin's
    // DefId (because `NameBinder.resolveTypeToDefId` looks up "Text"
    // in `BUILTINS_BY_NAME` and returns the Text builtin's DefId,
    // NOT Span's). Without this fallback, `msg.as_slice()` (where
    // `msg: Text`) would fail to resolve because the receiver's
    // typeDefId is Span's, not Text's.
    //
    // When the receiver is structurally `Span<U8>` and the primary
    // lookup failed, retry with the Text builtin's DefId. This is
    // the canonical structural alias in Aster; no other builtin has
    // an analogous relationship (Byte→U8 is a primitive alias, not
    // a structural one, and has no associated extend-block methods).
    if (recvRepr.kind === "Span") {
      const elemRepr: TypeRepr = this.interner.resolve(recvRepr.elem);
      if (elemRepr.kind === "Primitive" && elemRepr.prim === "U8") {
        const textEntry: BuiltinEntry | undefined = BUILTINS_BY_NAME.get("Text");
        if (textEntry !== undefined) {
          const textKey: string = `${textEntry.defId as number}::${methodName}`;
          const textMethodDefId: DefId | undefined = this.extendInstanceMethods.get(textKey);
          if (textMethodDefId !== undefined) {
            return ok<DefId, NotFound>(textMethodDefId);
          }
        }
      }
    }
    return notFound<DefId>();
  }

  /**
   * Spec §8.4 Tier 3: resolve `methodName` via `where T: Iface…` bounds
   * on the enclosing function (mirrors ExprChecker.tryTier3GenericBounds).
   *
   * @param tvId       - TypeVar id (generic param DefId).
   * @param methodName - Method to resolve.
   * @returns Interface-method DefId, or `null`.
   */
  private resolveTier3BoundMethod(tvId: number, methodName: string): LookupResult<DefId> {
    const clauses: readonly WhereClause[] = this.collectEnclosingWhereClauses();
    for (const clause of clauses) {
      if (clause.kind !== "Bound") {
        continue;
      }
      const lhs: TypeNode = clause.lhs;
      if (lhs.kind !== "Path" || lhs.path.segments.length !== 1) {
        continue;
      }
      const lhsName: string = lhs.path.segments[0]!.name;
      if (!this.whereLhsMatchesTypeVar(lhsName, tvId)) {
        continue;
      }
      const found = this.lookupMethodOnBoundRhs(clause.rhs, methodName);
      if (found.ok) {
        return found;
      }
    }
    return notFound<DefId>();
  }

  /**
   * Whether a where-clause LHS name refers to the TypeVar `tvId`.
   * Pass `tvId < 0` to match any generic param of the enclosing function
   * (erased-receiver fallback).
   *
   * @param lhsName - Bound clause LHS identifier.
   * @param tvId    - TypeVar id, or negative for "any generic param".
   * @returns `true` when the clause applies.
   */
  private whereLhsMatchesTypeVar(lhsName: string, tvId: number): boolean {
    const lhsBinding = this.lookupModuleScope("type", lhsName);
    if (lhsBinding.ok) {
      if (tvId < 0 || (lhsBinding.value.defId as number) === tvId) {
        return true;
      }
    }
    if (this.defId === null) {
      return false;
    }
    const sig: Signature = this.signatureChecker.signatureOf(this.defId);
    for (const gp of sig.genericParams) {
      const gpEntry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(gp);
      if (gpEntry === undefined || gpEntry.name !== lhsName) {
        continue;
      }
      if (tvId < 0 || (gp as number) === tvId) {
        return true;
      }
    }
    return false;
  }

  /**
   * Look up `methodName` on a where-clause RHS (single interface or
   * intersection of interfaces).
   *
   * @param rhs        - Bound clause RHS type node.
   * @param methodName - Method to find.
   * @returns Interface-method DefId, or `null`.
   */
  private lookupMethodOnBoundRhs(rhs: TypeNode, methodName: string): LookupResult<DefId> {
    const rhsCandidates: TypeNode[] = [];
    if (rhs.kind === "Path") {
      rhsCandidates.push(rhs);
    } else if (rhs.kind === "Intersection") {
      for (const arm of rhs.arms) {
        rhsCandidates.push(arm);
      }
    } else {
      return notFound<DefId>();
    }
    for (const candidate of rhsCandidates) {
      if (candidate.kind !== "Path" || candidate.path.segments.length !== 1) {
        continue;
      }
      const ifaceName: string = candidate.path.segments[0]!.name;
      const ifaceBinding = this.lookupModuleScope("type", ifaceName);
      if (!ifaceBinding.ok) {
        continue;
      }
      const ifaceSig: Signature = this.signatureChecker.signatureOf(ifaceBinding.value.defId);
      if (ifaceSig.kind !== "interface") {
        continue;
      }
      const methodLookup = this.signatureChecker.lookupInterfaceMethod(
        ifaceBinding.value.defId,
        methodName,
      );
      if (methodLookup.ok) {
        return ok<DefId, NotFound>(methodLookup.value.defId);
      }
    }
    return notFound<DefId>();
  }

  /**
   * Where-clauses visible while lowering the current function: the
   * FunDecl's own clauses, plus those on the signature (which may
   * inherit conform/extend bounds).
   *
   * @returns Combined where-clause list (may be empty).
   */
  private collectEnclosingWhereClauses(): readonly WhereClause[] {
    const out: WhereClause[] = [];
    if (this.decl !== null) {
      for (const c of this.decl.whereClauses) {
        out.push(c);
      }
    }
    if (this.defId !== null) {
      const sig: Signature = this.signatureChecker.signatureOf(this.defId);
      for (const c of sig.whereClauses) {
        out.push(c);
      }
    }
    return out;
  }

  /**
   * Map a `TypeRepr` to its corresponding type `DefId` for Tier 1
   * inherent-method resolution (Spec §8.4).
   *
   * For user-defined aggregates (Struct/Enum/Union/Opaque), the DefId
   * is stored directly on the TypeRepr. For builtin intrinsic types
   * represented with dedicated TypeRepr variants (Maybe, Span, Task,
   * MutBypass), the DefId is the builtin's reserved DefId (looked up
   * by name from `BUILTINS_BY_NAME`). This is what makes
   * `Maybe[T].is_some()` resolve to the
   * `extend Maybe do pub fun is_some(self: ref Maybe[T]) -> Bool`
   * block's `is_some` method (Spec §6.5).
   *
   * Mirrors `ExprChecker.typeDefIdOfRepr` in `phase7_body_type`.
   *
   * @param repr - The resolved TypeRepr (after stripping Ref/MutBypass).
   * @returns The type's DefId, or `null` if the TypeRepr has no
   *          associated DefId (e.g. primitives, tuples, arrays, Fn).
   */
  private typeDefIdOfRepr(repr: TypeRepr): LookupResult<DefId> {
    if (
      repr.kind === "Struct" ||
      repr.kind === "Enum" ||
      repr.kind === "Union" ||
      repr.kind === "Opaque"
    ) {
      return ok<DefId, NotFound>(repr.defId);
    }
    if (repr.kind === "Maybe") {
      const entry: BuiltinEntry | undefined = BUILTINS_BY_NAME.get("Maybe");
      return entry !== undefined ? ok<DefId, NotFound>(entry.defId) : notFound<DefId>();
    }
    if (repr.kind === "Span") {
      const entry: BuiltinEntry | undefined = BUILTINS_BY_NAME.get("Span");
      return entry !== undefined ? ok<DefId, NotFound>(entry.defId) : notFound<DefId>();
    }
    if (repr.kind === "Task") {
      const entry: BuiltinEntry | undefined = BUILTINS_BY_NAME.get("Task");
      return entry !== undefined ? ok<DefId, NotFound>(entry.defId) : notFound<DefId>();
    }
    if (repr.kind === "MutBypass") {
      const entry: BuiltinEntry | undefined = BUILTINS_BY_NAME.get("MutBypass");
      return entry !== undefined ? ok<DefId, NotFound>(entry.defId) : notFound<DefId>();
    }
    // Primitive builtins (Usize, Bool, …) use reserved DefIds so
    // `conform Usize to Display` / `Display::fmt(ref Usize, …)` resolve
    // via `extendInstanceMethods` keys `${builtinDefId}::fmt`.
    if (repr.kind === "Primitive") {
      const primDefId: DefId | null = builtinDefIdForPrim(repr.prim);
      return primDefId !== null ? ok<DefId, NotFound>(primDefId) : notFound<DefId>();
    }
    // Spec §4.2 / §6.10 constructor extend keys.
    if (repr.kind === "Ptr") {
      const entry: BuiltinEntry | undefined = BUILTINS_BY_NAME.get("ptr");
      return entry !== undefined ? ok<DefId, NotFound>(entry.defId) : notFound<DefId>();
    }
    if (repr.kind === "Ref") {
      const entry: BuiltinEntry | undefined = BUILTINS_BY_NAME.get(repr.mutable ? "mut" : "ref");
      return entry !== undefined ? ok<DefId, NotFound>(entry.defId) : notFound<DefId>();
    }
    if (repr.kind === "Array") {
      const entry: BuiltinEntry | undefined = BUILTINS_BY_NAME.get("array");
      return entry !== undefined ? ok<DefId, NotFound>(entry.defId) : notFound<DefId>();
    }
    return notFound<DefId>();
  }

  /**
   * Inherent method registered on a built-in constructor receiver.
   *
   * @param repr       - Receiver type before auto-deref.
   * @param methodName - Method name.
   * @returns The method DefId, or `NotFound` when this receiver is not
   *   a constructor with that method.
   */
  private constructorInstanceMethod(repr: TypeRepr, methodName: string): LookupResult<DefId> {
    if (repr.kind !== "Ptr" && repr.kind !== "Ref" && repr.kind !== "Array") {
      return notFound<DefId>();
    }
    const idRes: LookupResult<DefId> = this.typeDefIdOfRepr(repr);
    if (!idRes.ok) {
      return notFound<DefId>();
    }
    const key: string = `${idRes.value as number}::${methodName}`;
    const method: DefId | undefined = this.extendInstanceMethods.get(key);
    if (method === undefined) {
      return notFound<DefId>();
    }
    return ok<DefId, NotFound>(method);
  }

  /**
   * Module-level name lookup that honours Spec §11.7 declaration-site
   * hygiene during `@implicit_unquote` expansion: consult the caller's
   * {@link moduleScope} first (unquoted splices / imports), then the
   * meta fun's origin module scope (quote-synthesized identifiers).
   *
   * @param ns   - Namespace to search.
   * @param name - Identifier to look up.
   * @returns The binding, or `null`.
   */
  private lookupModuleScope(ns: Namespace, name: string): LookupResult<ScopeBinding> {
    const primary: ScopeBinding | null = lookupInScopeChain(this.moduleScope, ns, name);
    if (primary !== null) {
      return ok<ScopeBinding, NotFound>(primary);
    }
    if (this.expansionOriginScope !== null) {
      const expansion: ScopeBinding | null = lookupInScopeChain(
        this.expansionOriginScope,
        ns,
        name,
      );
      if (expansion !== null) {
        return ok<ScopeBinding, NotFound>(expansion);
      }
    }
    return notFound<ScopeBinding>();
  }

  /**
   * Resolve a type name in the current module, then the quote origin
   * module (Master Plan §12.3.1 / Spec §11.7). Used for
   * `EnumName.variant` and `Interface::method` paths that expansion
   * splices into a consumer that did not import the type.
   *
   * Works source-present (origin module is in `resolvedModules`) and
   * source-free (origin module scope is primed from AMU Sections 3–4).
   *
   * @param typeName - Unqualified type name (`Alignment`, `Display`).
   * @param originId - `PathSegment.originModuleId` when present.
   * @returns `LookupResult<DefId>` — the type DefId, or `NotFound`.
   */
  private resolveNamedTypeDefId(
    typeName: string,
    originId: number | undefined,
  ): LookupResult<DefId> {
    const typeBinding = this.lookupModuleScope("type", typeName);
    if (typeBinding.ok) {
      return ok<DefId, NotFound>(typeBinding.value.defId);
    }
    if (originId !== undefined) {
      const originDefId: DefId | null = this.originModuleCalleeResolver(originId, typeName, "type");
      if (originDefId !== null) {
        return ok<DefId, NotFound>(originDefId);
      }
    }
    return notFound<DefId>();
  }

  /**
   * Lower path-shaped value constructors that the parser emits as
   * {@link Call} expressions (Spec §6.5 / §8.5):
   *
   * - `Maybe.some(payload)` / `Maybe.none()` / `Maybe[T].some(...)`
   * - `EnumName.variant(payload…)` / `EnumName.variant(field: expr)`
   * - Tuple-struct construction `StructName(args…)` (e.g. `MyText(t)`)
   *
   * These are MIR Aggregates, not Calls. Returning `null` leaves the
   * call on the ordinary function/method resolution path.
   *
   * @param expr - The call expression.
   * @returns The constructor Aggregate operand, or `null` when the
   *          callee is not a recognized value constructor.
   */
  private tryLowerConstructorCall(expr: {
    readonly callee: Expr;
    readonly args: readonly Arg[];
    readonly span: SourceSpan;
  }): LookupResult<Operand> {
    if (expr.callee.kind !== "Path") {
      return notFound<Operand>();
    }
    const path: Path = expr.callee.path;
    // Builtin `Maybe` sum-type constructors (Spec §4.1 / §6.5).
    if (path.segments.length === 2 && path.segments[0]!.name === "Maybe") {
      const variantName: string = path.segments[1]!.name;
      if (variantName === "some" || variantName === "none") {
        return ok<Operand, NotFound>(
          this.lowerMaybeConstructorCall(path, variantName, expr.args, expr.span),
        );
      }
    }
    // User enum variant constructor: `Enum.Variant(args…)`.
    if (path.segments.length === 2) {
      const enumName: string = path.segments[0]!.name;
      const variantName: string = path.segments[1]!.name;
      const enumDefRes: LookupResult<DefId> = this.resolveNamedTypeDefId(
        enumName,
        path.segments[0]!.originModuleId ?? path.segments[1]!.originModuleId,
      );
      if (enumDefRes.ok) {
        const typeSig: Signature = this.signatureChecker.signatureOf(enumDefRes.value);
        if (typeSig.kind === "enum") {
          const variantIdx: number = typeSig.fields.findIndex((fi) => fi.name === variantName);
          if (variantIdx >= 0) {
            const staticKey: string = `${enumDefRes.value as number}::${variantName}`;
            if (!this.extendStaticMethods.has(staticKey)) {
              return ok<Operand, NotFound>(
                this.lowerEnumVariantConstructorCall(
                  enumDefRes.value,
                  typeSig,
                  variantName,
                  variantIdx,
                  expr.args,
                  expr.span,
                  this.typedBody?.exprTyping.get(expr as Expr)?.typeId,
                ),
              );
            }
          }
        }
      }
    }
    // Tuple-struct constructor: `StructName(args…)` (Spec §6.6).
    // Only 1-segment paths; named-field structs use `Struct { … }`
    // StructExpr form instead.
    if (path.segments.length === 1) {
      const typeName: string = path.segments[0]!.name;
      // A value-namespace function of the same name wins over type
      // construction (call the function, do not build the type).
      const valueBinding = this.lookupModuleScope("value", typeName);
      if (valueBinding.ok) {
        const valueSig: Signature = this.signatureChecker.signatureOf(valueBinding.value.defId);
        if (
          valueSig.kind === "function" ||
          valueSig.kind === "const" ||
          valueSig.kind === "static"
        ) {
          return notFound<Operand>();
        }
      }
      const typeBinding = this.lookupModuleScope("type", typeName);
      if (typeBinding.ok) {
        const typeSig: Signature = this.signatureChecker.signatureOf(typeBinding.value.defId);
        if (typeSig.kind === "struct" && typeSig.fields.length > 0) {
          // Tuple structs use `_0`, `_1`, … field names. Named-field
          // structs are constructed via StructExpr, not Call — reject
          // those so `Point(1, 2)` cannot silently mis-lower.
          const isTupleStruct: boolean = typeSig.fields.every(
            (fi, i: number) => fi.name === `_${i}`,
          );
          if (isTupleStruct && expr.args.length === typeSig.fields.length) {
            return ok<Operand, NotFound>(
              this.lowerTupleStructConstructorCall(
                typeBinding.value.defId,
                typeSig,
                expr.args,
                expr.span,
              ),
            );
          }
        }
      }
    }
    return notFound<Operand>();
  }

  /**
   * Lower `Maybe.some(payload)` / `Maybe.none()` as a Maybe Aggregate.
   *
   * @param path        - Callee path (may carry `Maybe[T]` generics).
   * @param variantName - `"some"` or `"none"`.
   * @param args        - Call arguments.
   * @param span        - Source span.
   * @returns Aggregate operand typed as `Maybe[T]`.
   */
  private lowerMaybeConstructorCall(
    path: Path,
    variantName: string,
    args: readonly Arg[],
    span: SourceSpan,
  ): Operand {
    void span;
    let payloadOperand: Operand | null = null;
    let innerType: TypeId = this.interner.intern(errorType());
    const generics: readonly GenericArg[] = path.segments[0]!.generics;
    if (generics.length >= 1 && generics[0]!.kind === "Type") {
      innerType = this.resolveTypeNode(generics[0]!.ty);
    }
    if (variantName === "some" && args.length >= 1) {
      payloadOperand = this.lowerExpr(args[0]!.expr);
      if (generics.length === 0) {
        innerType = this.typeOfOperand(payloadOperand);
      }
    }
    // Bare `Maybe.none` / untyped `Maybe.some` in a function returning
    // `Maybe[T]` must inherit `T` from the expected return type
    // (Spec §6.5 / Master Plan body lowering).
    const innerRepr: TypeRepr = this.interner.resolve(innerType);
    if (
      (innerRepr.kind === "Error" || innerRepr.kind === "Void" || innerRepr.kind === "Never") &&
      this.expectedReturnTypeId !== undefined
    ) {
      const retRepr: TypeRepr = this.interner.resolve(this.expectedReturnTypeId);
      if (retRepr.kind === "Maybe") {
        innerType = retRepr.inner;
      } else if (
        (retRepr.kind === "Struct" || retRepr.kind === "Opaque") &&
        retRepr.args.length > 0
      ) {
        const retEntry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(
          retRepr.defId,
        );
        if (retEntry !== undefined && retEntry.name === "Maybe") {
          innerType = retRepr.args[0]!;
        }
      }
    }
    const maybeType: TypeId = this.interner.intern({ kind: "Maybe", inner: innerType });
    const dest: LocalId = this.allocLocal(maybeType);
    const fields: Operand[] = payloadOperand !== null ? [payloadOperand] : [];
    // Materialize the non-Copy consumption Moves BEFORE the aggregate
    // Assign: the payload embeds the temps' values, so the temps must be
    // filled first (the reverse order reads uninitialized C locals —
    // -Werror=uninitialized caught it on the corpus).
    this.markAggregateFieldSourcesMoved(fields);
    this.emitAssign(place(dest), {
      kind: "Aggregate",
      ty: maybeType,
      fields,
    });
    return { kind: "Use", place: place(dest) };
  }

  /**
   * The enum's type arguments for a variant-constructor Aggregate.
   *
   * Taken from Phase 7's CHECKED type for the constructor expression
   * when it names this enum (the checker returns the concrete variant
   * type per Spec §6.6 — bidirectional push-down + payload pull make
   * the args fully concrete or the program is E0644). Falls back to
   * the signature's template selfType args, which is identical for
   * non-generic enums; a generic enum whose constructor never reached
   * the checker with a concrete type is rejected downstream by the
   * codegen generic-template gates (fail-closed), never mis-lowered.
   *
   * @param checkedTypeId - Phase 7's checked type, or undefined.
   * @param enumDefId     - The parent enum's DefId.
   * @param typeSig       - The parent enum's signature.
   * @returns The type arguments for the minted EnumVariant repr.
   */
  private enumVariantArgsFromCheckedType(
    checkedTypeId: TypeId | undefined,
    enumDefId: DefId,
    typeSig: Signature,
  ): TypeId[] {
    if (checkedTypeId !== undefined) {
      const repr: TypeRepr = this.interner.resolve(checkedTypeId);
      if (repr.kind === "EnumVariant" && repr.enumDefId === enumDefId) {
        return [...repr.args];
      }
      if (repr.kind === "Enum" && repr.defId === enumDefId) {
        return [...repr.args];
      }
    }
    return typeSig.selfType.kind === "Enum" ? [...typeSig.selfType.args] : [];
  }

  /**
   * Lower `Enum.Variant(args…)` as an EnumVariant Aggregate.
   *
   * @param enumDefId     - Parent enum DefId.
   * @param typeSig       - Enum signature.
   * @param variantName   - Variant name.
   * @param variantIdx    - Index into `typeSig.fields`.
   * @param args          - Call arguments (positional or named).
   * @param span          - Source span.
   * @param checkedTypeId - Phase 7's checked type for the constructor
   *                        expression (the concrete variant type), when
   *                        available.
   * @returns Aggregate operand typed as the isolated EnumVariant.
   */
  private lowerEnumVariantConstructorCall(
    enumDefId: DefId,
    typeSig: Signature,
    variantName: string,
    variantIdx: number,
    args: readonly Arg[],
    span: SourceSpan,
    checkedTypeId?: TypeId,
  ): Operand {
    void span;
    const variantField = typeSig.fields[variantIdx]!;
    const enumArgs: TypeId[] = this.enumVariantArgsFromCheckedType(
      checkedTypeId,
      enumDefId,
      typeSig,
    );
    const variantTypeId: TypeId = this.interner.intern({
      kind: "EnumVariant",
      enumDefId,
      variantName,
      args: enumArgs,
    });
    const payloadTy: TypeRepr = variantField.ty;
    const fieldOperands: Operand[] = this.lowerVariantPayloadArgs(payloadTy, args);
    const dest: LocalId = this.allocLocal(variantTypeId);
    // Materialize the consumption Moves first (see the Maybe path).
    this.markAggregateFieldSourcesMoved(fieldOperands);
    this.emitAssign(place(dest), {
      kind: "Aggregate",
      ty: variantTypeId,
      fields: fieldOperands,
    });
    return { kind: "Use", place: place(dest) };
  }

  /**
   * Lower `TupleStruct(args…)` as a Struct Aggregate.
   *
   * @param structDefId - Struct DefId.
   * @param typeSig     - Struct signature.
   * @param args        - Positional field arguments.
   * @param span        - Source span.
   * @returns Aggregate operand typed as the struct.
   */
  private lowerTupleStructConstructorCall(
    structDefId: DefId,
    typeSig: Signature,
    args: readonly Arg[],
    span: SourceSpan,
  ): Operand {
    void span;
    void structDefId;
    const fieldOperands: Operand[] = args.map((arg: Arg): Operand => this.lowerExpr(arg.expr));
    const structType: TypeId = this.interner.intern(typeSig.selfType);
    const dest: LocalId = this.allocLocal(structType);
    // Materialize the consumption Moves first (see the Maybe path).
    this.markAggregateFieldSourcesMoved(fieldOperands);
    this.emitAssign(place(dest), {
      kind: "Aggregate",
      ty: structType,
      fields: fieldOperands,
    });
    return { kind: "Use", place: place(dest) };
  }

  /**
   * Lower enum-variant constructor arguments into Aggregate field
   * operands matching the variant's payload TypeRepr.
   *
   * @param payloadTy - Variant payload type (Void / scalar / Tuple /
   *                    StructRecord).
   * @param args      - Call arguments.
   * @returns Ordered payload operands (empty for unit / Void).
   */
  private lowerVariantPayloadArgs(payloadTy: TypeRepr, args: readonly Arg[]): Operand[] {
    if (payloadTy.kind === "Void" || args.length === 0) {
      return [];
    }
    if (payloadTy.kind === "StructRecord") {
      // Named payload: match args by field name when supplied; then
      // emit Aggregate fields in canonical alphabetical order so the
      // operand positions agree with the C layout (Phase 1).
      const fieldNames: string[] = this.sortedStructRecordFieldNames(payloadTy.fields);
      const byName: Map<string, Operand> = new Map();
      for (const arg of args) {
        if (arg.name !== null && arg.name.kind === "Name") {
          byName.set(arg.name.name, this.lowerExpr(arg.expr));
        }
      }
      if (byName.size === args.length && byName.size === fieldNames.length) {
        return fieldNames.map((name: string): Operand => {
          const op: Operand | undefined = byName.get(name);
          return op !== undefined ? op : this.reportMissingVariantPayloadField(name, payloadTy);
        });
      }
      // Partial named + positional: lower remaining positional args
      // and merge, then reorder into canonical alphabetical order.
      const merged: Map<string, Operand> = new Map(byName);
      let positionalIdx = 0;
      for (const arg of args) {
        if (arg.name === null || arg.name.kind !== "Name") {
          if (positionalIdx < fieldNames.length) {
            merged.set(fieldNames[positionalIdx]!, this.lowerExpr(arg.expr));
          }
          positionalIdx += 1;
        }
      }
      return fieldNames.map((name: string): Operand => {
        const op: Operand | undefined = merged.get(name);
        return op !== undefined ? op : this.reportMissingVariantPayloadField(name, payloadTy);
      });
    }
    if (payloadTy.kind === "Tuple") {
      return args.map((arg: Arg): Operand => this.lowerExpr(arg.expr));
    }
    // Single anonymous payload (tuple-of-one stored as bare type).
    return args.length > 0 ? [this.lowerExpr(args[0]!.expr)] : [];
  }

  /**
   * Fail closed on a variant-payload field with no supplied argument.
   * The previous fill inserted `Const Null` of the poison
   * Error type into the aggregate slot — indeterminate data reaching
   * codegen with no diagnostic. Phase 7 rejects incomplete variant
   * constructions, so accepted programs never reach this.
   *
   * @param name      - The missing field's name.
   * @param payloadTy - The payload type (for the diagnostic text).
   * @returns A Null-of-Error operand (dead value — the fatal E0400
   *   aborts the compilation before emission).
   */
  private reportMissingVariantPayloadField(name: string, payloadTy: TypeRepr): Operand {
    this.diagnostics.push({
      code: "E0400",
      message: `internal compiler error: variant payload field '${name}' has no supplied argument (${payloadTy.kind} payload); the previous lowering filled the slot with Null-of-Error indeterminate data`,
      span: this.decl?.span ?? SYNTHETIC_SPAN,
      trace: "Fatal MIR lowering error: VariantPayloadField missing",
    });
    return this.makeConstOperand({ kind: "Null", type: this.interner.intern(errorType()) });
  }

  /**
   * Whether the function currently being lowered is `async fun` or a
   * nested `async do` body (synthetic FunDecl with an `Async` modifier).
   *
   * @returns `true` iff poll-style `Suspend` lowering applies.
   */
  private currentFunctionIsAsync(): boolean {
    if (this.decl !== null) {
      for (const m of this.decl.modifiers) {
        if (m.kind === "Async") {
          return true;
        }
      }
    }
    if (this.defId !== null) {
      return this.signatureChecker.isAsyncFunction(this.defId);
    }
    return false;
  }

  /**
   * Whether a `Call` expression's callee is an `async fun` (Spec §12.1).
   *
   * Used by `spawn` / `await` lowering so the Call dest is `Task[T]`
   * (constructor) rather than the declared payload `T`.
   *
   * @param expr - The call expression.
   * @returns `true` iff the resolved callee was declared `async fun`.
   */
  private callExprIsAsync(expr: {
    readonly callee: Expr;
    readonly args: readonly Arg[];
    readonly span: SourceSpan;
  }): boolean {
    const typedCalleeRaw: DefId | null =
      this.typedBody?.exprTyping.get(expr as Expr)?.resolvedCalleeDefId ?? null;
    let calleeDefId: DefId | null =
      typedCalleeRaw !== null && isCanonical(typedCalleeRaw) ? typedCalleeRaw : null;
    if (calleeDefId === null) {
      const resolved: LookupResult<DefId> = this.extractCalleeDefId(expr.callee);
      calleeDefId = resolved.ok ? resolved.value : null;
    }
    if (calleeDefId === null) {
      return false;
    }
    return this.signatureChecker.isAsyncFunction(calleeDefId);
  }

  /**
   * Extract a callee's DefId from a path-shaped callee expression.
   *
   * @param callee - The callee expression.
   * @returns The DefId, or `null` if the callee is not a statically-resolvable path.
   */
  private extractCalleeDefId(callee: Expr): LookupResult<DefId> {
    if (callee.kind !== "Path") {
      return notFound<DefId>();
    }
    const path: Path = callee.path;
    if (path.segments.length === 1) {
      const name: string = path.segments[0]!.name;
      // Check the local scope first (closures capture by name).
      const local: LocalId | undefined = this.lookupLocal(name, path.segments[0]!.hygieneId);
      if (local !== undefined) {
        return notFound<DefId>();
      }
      // Check the module scope.
      const binding = this.lookupModuleScope("value", name);
      if (binding.ok) {
        return ok<DefId, NotFound>(binding.value.defId);
      }
      // Check the builtins table.
      const builtin = BUILTINS_BY_NAME.get(name);
      if (builtin !== undefined) {
        return ok<DefId, NotFound>(builtin.defId);
      }
      // Spec §11.7 / §12.3.1: origin-module fallback. When the path
      // segment carries `originModuleId` (set by QuoteExpander during
      // CTFE expansion), and the name cannot be resolved in the
      // current module's scope, resolve it against the origin module's
      // scope (e.g. `stdout` from `std` in an @implicit_unquote
      // expansion site).
      const originId: number | undefined = path.segments[0]!.originModuleId;
      if (originId !== undefined) {
        const originDefId: DefId | null = this.originModuleCalleeResolver(originId, name, "value");
        if (originDefId !== null) {
          return ok<DefId, NotFound>(originDefId);
        }
      }
    }
    // Multi-segment path: try `TypeName.method_name` (static method
    // on a struct/enum/union, e.g. `FormatOptions.default`). Look up
    // the second segment via the enclosing module's
    // `extendStaticMethods` map, keyed by
    // `${typeDefId}::${methodName}`. This is the canonical way to
    // resolve qualified static-method calls (Spec §6.6, §6.10).
    // Falls back to the value-namespace lookup for top-level
    // functions and constants. Also handles `local.method()` syntax
    // (instance-method call) by delegating to
    // {@link resolveInherentInstanceMethod} when the first segment
    // is a local variable rather than a type name (Spec §8.4 Tier 1,
    // §8.5).
    if (path.segments.length === 2) {
      const typeName: string = path.segments[0]!.name;
      const methodName: string = path.segments[1]!.name;
      // Instance-method call via path syntax: `local.method(args)`.
      // The parser produces `Call(Path("local.method"), args)` for
      // this, NOT `MethodCall(receiver=Path("local"), method=...)`.
      // When the first segment is a local variable (not a type
      // name), the call is an instance-method invocation; resolve
      // it via the Tier 1 inherent-method lookup. This handles
      // `msg.as_slice()` (where `msg: Text`) and the recursive
      // `t.as_slice()` call inside `MyText.as_slice`'s body.
      const localRecv: LocalId | undefined = this.lookupLocal(
        typeName,
        path.segments[0]!.hygieneId,
      );
      if (localRecv !== undefined) {
        const localDecl: LocalDecl | undefined = this.locals[localRecv];
        if (localDecl !== undefined) {
          const instanceDefIdRes = this.resolveInherentInstanceMethodByType(
            localDecl.type,
            methodName,
          );
          if (instanceDefIdRes.ok) {
            // Record the receiver LocalId so {@link lowerCallExpr}
            // can prepend the receiver operand to the argument
            // list (Aster's `self` parameter convention).
            this.pendingInstanceReceiver = place(localRecv);
            return instanceDefIdRes;
          }
        }
      }
      const typeBinding = this.lookupModuleScope("type", typeName);
      if (typeBinding.ok) {
        // @derive(RuntimeInfo) synthesis (Spec §17.3): when a struct /
        // enum / union is annotated `@derive(RuntimeInfo)`, the
        // compiler synthesizes a `Type::info()` static method that
        // returns the type's reflective metadata vtable. The C codegen
        // emits the actual `<mangled>__type_info()` accessor function
        // (and the underlying static `aster_TypeInfo_t` global) during
        // workspace emission. Here we record the type's DefId in
        // {@link typeInfoAccessorCalls} so the codegen's `lowerCall`
        // can recognize the synthesized call site and emit a call to
        // the synthesized function instead of trying to resolve a
        // function-symbol name (which doesn't exist for the type's
        // DefId).
        if (methodName === "info") {
          const typeSig: Signature = this.signatureChecker.signatureOf(typeBinding.value.defId);
          if (
            (typeSig.kind === "struct" || typeSig.kind === "enum" || typeSig.kind === "union") &&
            signatureHasDeriveRuntimeInfo(typeSig)
          ) {
            this.typeInfoAccessorCalls.add(typeBinding.value.defId);
            return ok<DefId, NotFound>(typeBinding.value.defId);
          }
        }
        const ifaceMethod: LookupResult<DefId> = this.lookupInterfaceMethodCallee(
          typeBinding.value.defId,
          methodName,
        );
        if (ifaceMethod.ok) {
          return ifaceMethod;
        }
        const key: string = `${typeBinding.value.defId as number}::${methodName}`;
        const staticMethodDefId: DefId | undefined = this.extendStaticMethods.get(key);
        if (staticMethodDefId !== undefined) {
          return ok<DefId, NotFound>(staticMethodDefId);
        }
        const byOwnerName: LookupResult<DefId> = this.lookupMethodByOwnerTypeName(
          this.extendStaticMethods,
          typeName,
          methodName,
        );
        if (byOwnerName.ok) {
          return byOwnerName;
        }
      } else {
        const byOwnerName: LookupResult<DefId> = this.lookupMethodByOwnerTypeName(
          this.extendStaticMethods,
          typeName,
          methodName,
        );
        if (byOwnerName.ok) {
          return byOwnerName;
        }
      }
      // Interface methods invoked as `Display::fmt(...)` (UFCS / quote
      // expansions). These live in `extendInstanceMethods`, not the
      // static-method map.
      const instanceByName: LookupResult<DefId> = this.lookupMethodByOwnerTypeName(
        this.extendInstanceMethods,
        typeName,
        methodName,
      );
      if (instanceByName.ok) {
        return instanceByName;
      }
      // Fallback: try the value namespace (top-level functions /
      // constants / statics).
      const valueBinding = this.lookupModuleScope("value", methodName);
      if (valueBinding.ok) {
        return ok<DefId, NotFound>(valueBinding.value.defId);
      }
      // Cross-module function call: `pkg.function(...)` where the
      // first segment is a package name (e.g. `std.stdout()`,
      // `std.stdin()`). Per Spec §6.2 "Redundant Core Prelude Imports",
      // the `std` and `core` packages are always implicitly available
      // without an explicit `use` statement. Resolve via the
      // cross-module static-method resolver by passing an empty typeName
      // (which the resolver interprets as "top-level function in the
      // package, not a static method on a type").
      const crossFnDefId: DefId | null = this.crossModuleStaticMethodResolver(
        typeName,
        "",
        methodName,
      );
      if (crossFnDefId !== null) {
        return ok<DefId, NotFound>(crossFnDefId);
      }
      // Spec §11.7 / §12.3.1: origin-module fallback for 2-segment
      // paths. When segments carry `originModuleId` (set by
      // QuoteExpander during CTFE expansion), resolve type names and
      // method names against their respective origin modules.
      const seg0Origin: number | undefined = path.segments[0]!.originModuleId;
      const seg1Origin: number | undefined = path.segments[1]!.originModuleId;
      // Try resolving the type name via the first segment's origin.
      if (!typeBinding.ok && seg0Origin !== undefined) {
        const originTypeDefId: DefId | null = this.originModuleCalleeResolver(
          seg0Origin,
          typeName,
          "type",
        );
        if (originTypeDefId !== null) {
          const ifaceMethod: LookupResult<DefId> = this.lookupInterfaceMethodCallee(
            originTypeDefId,
            methodName,
          );
          if (ifaceMethod.ok) {
            return ifaceMethod;
          }
          const key: string = `${originTypeDefId as number}::${methodName}`;
          const staticMethodDefId: DefId | undefined = this.extendStaticMethods.get(key);
          if (staticMethodDefId !== undefined) {
            return ok<DefId, NotFound>(staticMethodDefId);
          }
          // Try the origin module for the method name too.
          const segOrigin: number | undefined = seg1Origin ?? seg0Origin;
          const originMethodDefId: DefId | null = this.originModuleCalleeResolver(
            segOrigin,
            methodName,
            "value",
          );
          if (originMethodDefId !== null) {
            return ok<DefId, NotFound>(originMethodDefId);
          }
        }
      }
      // Try resolving the method name via the second segment's origin.
      if (seg1Origin !== undefined) {
        const originMethodDefId: DefId | null = this.originModuleCalleeResolver(
          seg1Origin,
          methodName,
          "value",
        );
        if (originMethodDefId !== null) {
          return ok<DefId, NotFound>(originMethodDefId);
        }
      }
    }
    // Three-or-more-segment path. Three cases:
    //  (a) `EnumName.variantName.methodName` — a method call on an
    //      enum variant value (e.g. `MemoryOrder.acquire.to_i32()`).
    //      The first segment names an enum type; the second segment
    //      names a variant of that enum; the third segment names an
    //      inherent instance method on the enum type (variant
    //      injection: the variant's value type is the parent enum).
    //  (b) `PackageName.TypeName.methodName` — a cross-module static-
    //      method call (e.g. `core.MutBypass.new(false)`).
    //  (c) `local.field….method` — an instance-method call whose
    //      receiver is a field projection chain on a local (e.g.
    //      `self.writer.write(buf)`). The parser greedily builds a
    //      Path for `self.writer.write` before seeing `(`, so this
    //      arrives as `Call(Path, args)` rather than `MethodCall`.
    if (path.segments.length >= 3) {
      // Case (c): local.field….method — try before (a)/(b) so that a
      // local named like a package (unlikely) still resolves as a
      // receiver first when it is in scope.
      const firstSegName: string = path.segments[0]!.name;
      const localRecv: LocalId | undefined = this.lookupLocal(
        firstSegName,
        path.segments[0]!.hygieneId,
      );
      if (localRecv !== undefined) {
        const localDecl: LocalDecl | undefined = this.locals[localRecv];
        if (localDecl !== undefined) {
          const methodName: string = path.segments[path.segments.length - 1]!.name;
          // Walk middle segments as field projections to recover the
          // receiver's type and MIR place.
          const projections: Projection[] = [];
          let currentTypeId: TypeId = localDecl.type;
          let walkOk: boolean = true;
          for (let i: number = 1; i < path.segments.length - 1; i++) {
            let curRepr: TypeRepr = this.interner.resolve(currentTypeId);
            // Auto-deref through Ref/Ptr before each field access
            // (Spec §6.6), matching lowerFieldAccessExpr.
            while (curRepr.kind === "Ref" || curRepr.kind === "Ptr") {
              projections.push({ kind: "Deref" });
              currentTypeId = curRepr.inner;
              curRepr = this.interner.resolve(currentTypeId);
            }
            const fieldName: string = path.segments[i]!.name;
            // Confirm the field exists before projecting — resolveFieldIndex
            // returns 0 for missing fields, which would silently project
            // the wrong field and break method resolution.
            let probeRepr: TypeRepr = this.interner.resolve(currentTypeId);
            while (probeRepr.kind === "Ref" || probeRepr.kind === "Ptr") {
              probeRepr = this.interner.resolve(probeRepr.inner);
            }
            let fieldExists: boolean = false;
            if (
              probeRepr.kind === "Struct" ||
              probeRepr.kind === "Enum" ||
              probeRepr.kind === "Union" ||
              probeRepr.kind === "Opaque"
            ) {
              const fieldSig: Signature = this.signatureChecker.signatureOf(probeRepr.defId);
              fieldExists = fieldSig.fields.some((fi) => fi.name === fieldName);
            } else if (probeRepr.kind === "StructRecord") {
              fieldExists = probeRepr.fields.has(fieldName);
            } else if (probeRepr.kind === "TypeVar") {
              // Spec §4.5: fields of an open-record generic bound.
              fieldExists = this.openRecordBoundFieldType(probeRepr.id, fieldName).ok;
            }
            if (!fieldExists) {
              walkOk = false;
              break;
            }
            const fieldProj: Projection = this.makeFieldProjection(currentTypeId, {
              kind: "Name",
              name: fieldName,
              span: path.segments[i]!.span,
            });
            projections.push(fieldProj);
            const stepped: Result<TypeId, ProjectionReason> = this.projectOneType(
              currentTypeId,
              fieldProj,
            );
            if (!stepped.ok) {
              walkOk = false;
              break;
            }
            currentTypeId = stepped.value;
          }
          if (walkOk) {
            const instanceDefIdRes = this.resolveInherentInstanceMethodByType(
              currentTypeId,
              methodName,
            );
            if (instanceDefIdRes.ok) {
              this.pendingInstanceReceiver = { local: localRecv, projections };
              return instanceDefIdRes;
            }
          }
        }
      }
      // Case (a): check if the first segment is a type name (enum)
      // and the second segment is a variant of that enum.
      const enumName: string = path.segments[0]!.name;
      const methodName: string = path.segments[path.segments.length - 1]!.name;
      const typeBinding = this.lookupModuleScope("type", enumName);
      if (typeBinding.ok) {
        const typeSig: Signature = this.signatureChecker.signatureOf(typeBinding.value.defId);
        if (typeSig.kind === "enum") {
          // Variant injection: the receiver's type is the parent
          // enum. Resolve the method via the Tier 1 inherent-method
          // lookup. The receiver is a synthesized Path expression
          // for the first two segments; we resolve the method by
          // the enum type's DefId directly.
          const enumTypeId: TypeId = this.interner.intern(typeSig.selfType);
          const instanceDefIdRes = this.resolveInherentInstanceMethodByType(enumTypeId, methodName);
          if (instanceDefIdRes.ok) {
            // Record the receiver path (the first two segments) so
            // `lowerCallExpr` can synthesize a receiver operand by
            // lowering the enum variant constructor expression and
            // prepending it to the argument list. The method's `self`
            // parameter takes the enum by value (variant injection),
            // so no Borrow is needed — the variant value is passed
            // directly.
            this.pendingEnumVariantReceiverPath = {
              segments: [path.segments[0]!, path.segments[1]!],
              span: path.span,
            };
            return instanceDefIdRes;
          }
        }
      }
      // Case (b): cross-module static-method call.
      const packageName: string = path.segments[0]!.name;
      const typeName: string = path.segments[1]!.name;
      const crossId: DefId | null = this.crossModuleStaticMethodResolver(
        packageName,
        typeName,
        methodName,
      );
      if (crossId !== null) {
        return ok<DefId, NotFound>(crossId);
      }
    }
    return notFound<DefId>();
  }

  /**
   * Lower a `FieldAccess` expression (`base.field`).
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerFieldAccessExpr(expr: {
    readonly base: Expr;
    readonly field: import("../phase3_parser/AstNodes").DeclIdent;
    readonly span: SourceSpan;
  }): Operand {
    // Spec §8.5 variant injection: `EnumName.Variant` may be parsed as
    // `FieldAccess(Path(EnumName), Variant)` (e.g. quote splice
    // `Alignment.#{align_ident}`). Lower as the 2-segment path form.
    if (expr.base.kind === "Path" && expr.field.kind === "Name") {
      const segs: readonly PathSegment[] = expr.base.path.segments;
      const typeName: string = segs[segs.length - 1]!.name;
      const typeDefRes: LookupResult<DefId> = this.resolveNamedTypeDefId(
        typeName,
        segs[segs.length - 1]!.originModuleId ?? segs[0]!.originModuleId,
      );
      if (typeDefRes.ok) {
        const typeSig: Signature = this.signatureChecker.signatureOf(typeDefRes.value);
        if (typeSig.kind === "enum") {
          const variantPath: Path = {
            segments: [
              ...expr.base.path.segments,
              { name: expr.field.name, generics: [], span: expr.field.span },
            ],
            span: expr.span,
          };
          return this.lowerPathExpr(variantPath, expr.span);
        }
      }
    }
    const baseOperand: Operand = this.lowerExpr(expr.base);
    // Phase 2.5: Materialize non-Use operands (e.g. GlobalRef
    // constants) to a temp local so field projection works. A field
    // access on a Const value is valid when the typechecker accepted
    // it (e.g. `MY_CONST.field` where MY_CONST is a const struct).
    let materializedBase: Operand = baseOperand;
    if (baseOperand.kind !== "Use") {
      // Materialize the constant to a temp local so we can project fields.
      const constType: TypeId = this.typeOfOperand(baseOperand);
      const tempLocal: LocalId = this.allocLocal(constType);
      this.emitAssign(place(tempLocal), { kind: "Use", operand: baseOperand });
      materializedBase = { kind: "Use", place: place(tempLocal) };
    }
    // Phase 2.5: If Phase 7 typed this FieldAccess successfully,
    // the base MUST lower to a place (possibly after materialization).
    // A non-place base for a typed field access is an ICE.
    if (materializedBase.kind !== "Use") {
      const typedTypeId: TypeId | undefined = this.typedBody?.exprTyping.get(expr as Expr)?.typeId;
      if (typedTypeId !== undefined && this.interner.resolve(typedTypeId).kind !== "Error") {
        this.diagnostics.push({
          code: "E0400",
          message: `internal compiler error: FieldAccess base did not lower to a place (Use operand) for a typechecker-accepted expression; base kind=${materializedBase.kind}`,
          span: expr.span,
          trace: `Fatal MIR lowering error: FieldAccess on non-Use base after successful typecheck`,
        });
      }
      return this.makeConstOperand({ kind: "Null", type: this.interner.intern(errorType()) });
    }
    // Auto-deref (Spec §6.6): when the base local's type is a `Ref`
    // or `Ptr` to a composite, field access implicitly dereferences
    // the pointer first. Without this, the C codegen would emit
    // `_l4.len` (where `_l4` is a `Span<U8>*`), which gcc rejects
    // with `is a pointer; did you mean to use '->'?`. The MIR
    // projection chain `Deref → Field` lowers to `(*_l4).len` (or
    // equivalently `_l4->len`) in C, which is the correct form.
    const baseLocal: LocalId = materializedBase.place.local;
    const baseDecl: LocalDecl | undefined = this.locals[baseLocal];
    const projections: Projection[] = [...materializedBase.place.projections];
    let currentTypeId: TypeId | undefined = baseDecl?.type;
    if (baseDecl !== undefined) {
      let baseRepr: TypeRepr = this.interner.resolve(baseDecl.type);
      // Walk through existing projections to compute the current
      // base type at this point in the chain.
      for (const proj of projections) {
        const stepped: Result<TypeId, ProjectionReason> = this.projectOneType(
          this.interner.intern(baseRepr),
          proj,
        );
        if (!stepped.ok) {
          break;
        }
        currentTypeId = stepped.value;
        baseRepr = this.interner.resolve(stepped.value);
      }
      if (baseRepr.kind === "Ref" || baseRepr.kind === "Ptr") {
        projections.push({ kind: "Deref" });
        currentTypeId = baseRepr.inner;
      }
    }
    // Spec §7.2.1: field access on a refined enum variant
    // (`level.code` where `level: ref LogLevel.error`) is a Downcast
    // to the payload plus the named field inside that payload.
    if (currentTypeId !== undefined) {
      let evRepr: TypeRepr = this.interner.resolve(currentTypeId);
      while (evRepr.kind === "Ref" || evRepr.kind === "Ptr") {
        projections.push({ kind: "Deref" });
        currentTypeId = evRepr.inner;
        evRepr = this.interner.resolve(currentTypeId);
      }
      if (evRepr.kind === "EnumVariant") {
        const enumSig: Signature = this.signatureChecker.signatureOf(evRepr.enumDefId);
        const variantIdx: number = enumSig.fields.findIndex((fi) => fi.name === evRepr.variantName);
        if (variantIdx >= 0) {
          const payloadRepr: TypeRepr = this.interner.resolve(
            this.interner.intern(enumSig.fields[variantIdx]!.ty),
          );
          projections.push({ kind: "Downcast", variantIndex: variantIdx });
          if (payloadRepr.kind !== "Primitive" && payloadRepr.kind !== "Void") {
            const fieldIndex: number = this.resolveFieldIndex(
              this.interner.intern(payloadRepr),
              expr.field,
            );
            projections.push({ kind: "Field", index: fieldIndex });
          }
          return {
            kind: "Use",
            place: { local: materializedBase.place.local, projections },
          };
        }
      }
    }
    // Resolve the field index by consulting the signature checker.
    // Look up the base type, then find the field by
    // name in the type's signature. Strip Ref/Ptr to get to the
    // underlying struct/enum/union type.
    const fieldProj: Projection =
      currentTypeId !== undefined
        ? this.makeFieldProjection(currentTypeId, expr.field)
        : { kind: "Field", index: 0 };
    const projectedPlace: Place = {
      local: materializedBase.place.local,
      projections: [...projections, fieldProj],
    };
    return { kind: "Use", place: projectedPlace };
  }

  /**
   * Return the field names of a `StructRecord` in canonical order
   * (alphabetical by field name, UTF-16 code unit order).
   *
   * This is the single authoritative ordering for StructRecord field
   * indices across MIR construction, C layout, and Aggregate emission.
   * Every site that needs the canonical field order must use this
   * helper rather than computing the sort independently.
   *
   * @param fields - The StructRecord's field map (name → TypeId).
   * @returns Field names sorted alphabetically.
   */
  private sortedStructRecordFieldNames(fields: ReadonlyMap<string, TypeId>): string[] {
    return Array.from(fields.keys()).sort();
  }

  /**
   * Determine whether a type is Copy (bitwise-copyable without
   * invoking a Finalizer or invalidating borrows).
   *
   * Mirrors the logic in
   * `MirCleanup.isCopySafeType` (phase10_codegen_c) but without
   * the CTypeLayout dependency — the CfgBuilder does not have a
   * layout instance. ZST detection is approximate (Void, empty
   * StructRecord); non-trivial ZSTs may be reported as non-Copy, but
   * that is safe — it merely means a Copy instruction is not emitted
   * where one could be.
   *
   * Public: the BorrowChecker's §9.7.4 boundary-loan derivation walk
   * needs the same Copy-ness facts to distinguish a whole-value read of
   * a reference that REBORROWS the referent (non-Copy payload — moving
   * it out is impossible, so the binding aliases the source's storage)
   * from one that independently copies it (Copy payload — the binding
   * is frame storage).
   *
   * @param typeId - The type to check.
   * @returns `true` if the type is Copy-safe.
   */
  /**
   * Memoized nominal-Finalizer DefIds (drop-glue oracle): the
   * set of nominal type DefIds that carry a `finalize` instance method
   * or a `conform … to Finalizer` witness — the SAME source the C
   * codegen's finalizer-method map is built from (extendInstanceMethods
   * plus the Finalizer witnesses), so Phase 8's drop elaboration decides
   * guard/error placement against exactly the types whose `Drop` emits
   * a real finalizer call downstream.
   */
  private nominalFinalizerDefIdsMemo: ReadonlySet<number> | null = null;

  /**
   * The nominal-finalizer DefId set (lazily built, see the memo field).
   * A `::finalize` method key alone qualifies: the C map accepts an
   * inherent `finalize` too (an unspecified conformance qualifier), and
   * a false positive here only means a guarded trivial drop (a dead
   * flag) — the false negative would skip a real finalizer's guard.
   *
   * @returns The immutable nominal-finalizer DefId set (as raw numbers).
   */
  private nominalFinalizerDefIds(): ReadonlySet<number> {
    if (this.nominalFinalizerDefIdsMemo === null) {
      const set: Set<number> = new Set<number>();
      for (const key of this.extendInstanceMethods.keys()) {
        if (key.endsWith("::finalize")) {
          const typeDefIdNum: number = Number(key.slice(0, key.length - "::finalize".length));
          if (Number.isFinite(typeDefIdNum)) {
            set.add(typeDefIdNum);
          }
        }
      }
      for (const witness of this.conformanceWitnesses) {
        const ifaceEntry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(
          witness.interfaceType,
        );
        if (ifaceEntry !== undefined && ifaceEntry.name === "Finalizer") {
          set.add(witness.targetType);
        }
      }
      this.nominalFinalizerDefIdsMemo = set;
    }
    return this.nominalFinalizerDefIdsMemo;
  }

  /**
   * Whether a value of `typeId` owns drop glue — itself or through any
   * field, recursively (drop elaboration). Mirrors the C
   * lowering's `typeHasFinalizer` recursion exactly (nominal Finalizer
   * map, structural field recursion, `Ref`/`Ptr` own nothing, `Span`
   * is a fat pointer) with ONE deliberate divergence: `TypeVar` is
   * conservative-`true` here because the elaborator runs on GENERIC
   * bodies — an uninstantiated parameter may monomorphize to a
   * finalizer-owning type, and a skipped guard cannot be re-added
   * post-mono (the clone preserves the elaborated shape).
   *
   * @param typeId - The type to inspect.
   * @param depth  - Recursion depth (guards pathological nests).
   * @returns `true` when the type has (or may have, pre-mono) drop glue.
   */
  private typeHasDropGlue(typeId: TypeId, depth: number): boolean {
    if (depth > 64) {
      return false;
    }
    const repr: TypeRepr = this.interner.resolve(typeId);
    if (repr.kind === "TypeVar") {
      // The ONE deliberate divergence from the C lowering's
      // typeHasFinalizer (which answers `false`): the elaborator runs on
      // GENERIC bodies — an uninstantiated parameter may monomorphize to
      // a finalizer-owning type, and a skipped guard cannot be re-added
      // post-mono (the clone preserves the elaborated shape).
      return true;
    }
    if (repr.kind === "Ref" || repr.kind === "Ptr") {
      // The pointee is not owned.
      return false;
    }
    if (
      repr.kind === "Error" ||
      repr.kind === "Never" ||
      repr.kind === "Void" ||
      repr.kind === "Primitive" ||
      repr.kind === "Fn"
    ) {
      return false;
    }
    // Nominal shapes (incl. the builtin Task/Maybe/MutBypass reprs):
    // check the Finalizer set first, then recurse into fields.
    const nominalRes: LookupResult<DefId> = this.nominalDefIdOf(repr);
    if (nominalRes.ok && this.nominalFinalizerDefIds().has(nominalRes.value)) {
      return true;
    }
    const fieldTypeIdRes: LookupResult<Iterable<TypeId>> = this.structuralFieldTypesOf(repr);
    if (!fieldTypeIdRes.ok) {
      // `Span` and every remaining shape: fat pointers / builtins
      // without finalizers (parity with the C lowering's fall-through).
      return false;
    }
    for (const fieldTypeId of fieldTypeIdRes.value) {
      if (this.typeHasDropGlue(fieldTypeId, depth + 1)) {
        return true;
      }
    }
    return false;
  }

  /**
   * The structural field types a drop would recurse into (the C
   * lowering's recursion shapes); failure for shapes whose drop is
   * trivial (`Span`, sums, anonymous existentials — parity with the C
   * lowering's fall-through).
   *
   * @param repr - The resolved type representation.
   * @returns The field type ids, or failure when the shape owns no
   *          recursed structure.
   */
  private structuralFieldTypesOf(repr: TypeRepr): LookupResult<Iterable<TypeId>> {
    if (repr.kind === "Struct" || repr.kind === "Enum" || repr.kind === "Union") {
      const sig: Signature = this.signatureChecker.signatureOf(repr.defId);
      return ok<Iterable<TypeId>, NotFound>(
        sig.fields.map((field: FieldInfo): TypeId => this.interner.intern(field.ty)),
      );
    }
    if (repr.kind === "EnumVariant") {
      const sig: Signature = this.signatureChecker.signatureOf(repr.enumDefId);
      return ok<Iterable<TypeId>, NotFound>(
        sig.fields.map((field: FieldInfo): TypeId => this.interner.intern(field.ty)),
      );
    }
    if (repr.kind === "StructRecord") {
      return ok<Iterable<TypeId>, NotFound>(repr.fields.values());
    }
    if (repr.kind === "Tuple") {
      return ok<Iterable<TypeId>, NotFound>(repr.elems);
    }
    if (repr.kind === "Array") {
      return ok<Iterable<TypeId>, NotFound>([repr.elem]);
    }
    if (repr.kind === "Task") {
      return ok<Iterable<TypeId>, NotFound>([repr.result]);
    }
    if (repr.kind === "Maybe" || repr.kind === "MutBypass") {
      return ok<Iterable<TypeId>, NotFound>([repr.inner]);
    }
    // `Opaque` (layout hidden — the nominal set above already decided),
    // `Span`, `Sum`, `Any`, everything else: no recursed structure.
    return notFound<Iterable<TypeId>>();
  }

  /**
   * The nominal DefId behind a TypeRepr (the C lowering's
   * {@link CStmtLowering.nominalDefIdOf} mirror): Structural/Opaque
   * defIds, plus the builtin Task/Maybe/MutBypass shapes whose
   * conformances live on the builtin declarations.
   *
   * @param repr - The resolved type representation.
   * @returns The nominal DefId, or failure for non-nominal shapes.
   */
  private nominalDefIdOf(repr: TypeRepr): LookupResult<DefId> {
    if (
      repr.kind === "Struct" ||
      repr.kind === "Enum" ||
      repr.kind === "Union" ||
      repr.kind === "Opaque"
    ) {
      return ok<DefId, NotFound>(repr.defId);
    }
    if (repr.kind === "Task") {
      const defId: DefId | null = builtinDefIdByName("Task");
      return defId !== null ? ok<DefId, NotFound>(defId) : notFound<DefId>();
    }
    if (repr.kind === "Maybe") {
      const defId: DefId | null = builtinDefIdByName("Maybe");
      return defId !== null ? ok<DefId, NotFound>(defId) : notFound<DefId>();
    }
    if (repr.kind === "MutBypass") {
      const defId: DefId | null = builtinDefIdByName("MutBypass");
      return defId !== null ? ok<DefId, NotFound>(defId) : notFound<DefId>();
    }
    return notFound<DefId>();
  }

  /**
   * Report the Spec §9.7.5 partial-drop hard error (drop
   * elaboration): a `Drop` of a place whose sub-place was moved out —
   * destructors take `mut Self` and require fully initialized memory.
   * The previous coarse guard silently SKIPPED the whole drop (the
   * unmoved siblings leaked); the spec mandates a loud error instead.
   * Anchored at the dropped local's declaration span (the drops are
   * compiler-generated and span-less).
   *
   * @param dropped - The place being dropped.
   * @param moved   - The moved sub-place fact covering it.
   */
  private reportDropOfPartial(dropped: Place, moved: Place): void {
    const decl: LocalDecl | undefined = this.locals[dropped.local];
    this.diagnostics.push({
      code: E0704_USE_OF_MOVED_VALUE,
      message: `cannot drop a partially moved local: a sub-place was moved out and the type owns a finalizer — destructors take \`mut Self\` and require fully initialized memory (Spec §9.7.5); re-initialize the moved field(s) or consume the whole value`,
      span: decl?.span ?? SYNTHETIC_SPAN,
      trace: `Spec §9.7.5 drop-time partial-move error: drop of local ${dropped.local as number} overlaps moved sub-place at key depth ${moved.projections.length}`,
    });
  }

  /**
   * Emit the drop-of-old-value instruction at a reassignment coordinate
   * (Plan line 2081): `x = v` with a non-Copy old value
   * must finalize the old value BEFORE the overwrite. The instruction
   * is span-less compiler bookkeeping. Spec §5.2 still rejects it when
   * `dest` was moved on only some paths to the write (an asymmetric
   * move). When `dest` was moved on every path, elaboration deletes
   * the drop. `guardInitialized`, when present, records whether the
   * destination already held the value being replaced — that flag is
   * outside the asymmetric-move rule. The loan walk's overwrite-lookahead
   * routes any §9.7.5 conflict to the following write's own check.
   *
   * Declaring initializations (`let`/`var` — including loop-carried
   * re-declarations) do NOT route through here: their storage is fresh
   * or already finalized by the scope-exit drop of the previous
   * iteration, and every Aster binding requires an initializer, so a
   * reassignment is always dominated by an initializing declaration.
   *
   * @param dest - The reassignment target place.
   */
  private emitDropOfOldAtReassignment(dest: Place): void {
    const typeRes: Result<TypeId, ProjectionReason> = this.projectTypeOfPlace(dest);
    if (!typeRes.ok) {
      return;
    }
    if (this.isCopyType(typeRes.value)) {
      // Copy-typed destinations carry no finalizer.
      return;
    }
    if (this.placeIsUnmanaged(dest)) {
      // Raw-pointer pointees and dynamic storage have no finalizer
      // semantics (the §5.2 unmanaged-place model).
      return;
    }
    this.dropCount += 1;
    // Explicit SYNTHETIC_SPAN: pushInstr stamps `currentSpan` onto
    // span-less instructions, which would disguise this compiler-
    // generated drop as a user-level access and trip the §5.2
    // move-state validation at the enclosing statement's span (the
    // refinement contract: compiler drops are exempt from
    // the §5.2 walk and refined by the drop elaborator's guards).
    this.pushInstr({ kind: "Drop", place: dest, span: SYNTHETIC_SPAN });
  }

  public isCopyType(typeId: TypeId): boolean {
    const repr: TypeRepr = this.interner.resolve(typeId);
    switch (repr.kind) {
      case "Primitive":
      case "Void":
      case "Never":
      case "Ref":
      case "Ptr":
        return true;
      case "Span":
        // Span is a {ptr, len} fat-pointer pair — bit-copyable.
        return true;
      case "Error":
      case "TypeVar":
        return false;
      case "Struct":
      case "Enum":
      case "Union":
      case "Opaque": {
        const sig: Signature = this.signatureChecker.signatureOf(repr.defId);
        for (const attr of sig.attributes) {
          if (attr.name !== "derive") {
            continue;
          }
          for (const arg of attr.args) {
            if (arg.kind === "Path" && arg.path.segments[0]?.name === "Copy") {
              return true;
            }
          }
        }
        return false;
      }
      case "EnumVariant": {
        const sig: Signature = this.signatureChecker.signatureOf(repr.enumDefId);
        for (const attr of sig.attributes) {
          if (attr.name !== "derive") {
            continue;
          }
          for (const arg of attr.args) {
            if (arg.kind === "Path" && arg.path.segments[0]?.name === "Copy") {
              return true;
            }
          }
        }
        return false;
      }
      case "Tuple":
        return repr.elems.every((e: TypeId): boolean => this.isCopyType(e));
      case "Array":
        return this.isCopyType(repr.elem);
      case "Maybe":
        return this.isCopyType(repr.inner);
      case "StructRecord": {
        // Structural records are Copy when all field types are Copy.
        for (const fieldTypeId of repr.fields.values()) {
          if (!this.isCopyType(fieldTypeId)) {
            return false;
          }
        }
        return true;
      }
      case "Fn":
      case "Sum":
      case "Task":
      case "MutBypass":
      case "Any":
        // Fn, Sum, Any, Task, MutBypass — not Copy.
        return false;
      default: {
        const _exhaustive: never = repr;
        void _exhaustive;
        return false;
      }
    }
  }

  /**
   * Public operand-type accessor for the §5.2 move-state analysis: the
   * BorrowChecker wires {@link RegionGraph.setMoveTypeProviders} to
   * this method plus {@link isCopyType} so the move dataflow can
   * classify by-value `Call`/`Return` transfers without duplicating
   * the operand-type recovery logic.
   *
   * @param operand - The operand to type.
   * @returns The operand's TypeId (the recovery falls back to the
   *   interned Void type for unrecoverable shapes, exactly as MIR
   *   lowering does).
   */
  public operandTypeIdForAnalysis(operand: Operand): TypeId {
    return this.typeOfOperand(operand);
  }

  /**
   * The §5.2 place-type query for the borrow-check walks:
   * the place's own type — locals plus field/index/deref projections —
   * or `undefined` when the projection chain is unresolvable (the
   * callers fail closed).
   *
   * @param p - The place to type.
   * @returns The place's TypeId, or `undefined`.
   */
  public typeOfPlaceForAnalysis(p: Place): TypeId | undefined {
    const res: Result<TypeId, ProjectionReason> = this.projectTypeOfPlace(p);
    return res.ok ? res.value : undefined;
  }

  /**
   * The drop-glue query for the borrow-check walks (§9.7.5):
   * whether the type owns a finalizer (itself or through any field,
   * recursively) — gates the drop-time implicit-loan conflict check.
   *
   * @param typeId - The type to inspect.
   * @returns `true` when the type owns drop glue.
   */
  public hasDropGlueForAnalysis(typeId: TypeId): boolean {
    return this.typeHasDropGlue(typeId, 0);
  }

  /**
   * The §5.2 move/drop analysis provider bundle bound to THIS builder —
   * the exact type predicates the borrow-check walks need,
   * captured into nested closure/async site metadata so the nested
   * bodies' RegionGraph walks answer drop-glue and place-type queries
   * against the same body the instructions belong to.
   *
   * @returns The provider bundle for this builder's body.
   */
  public moveAnalysisProviders(): MoveAnalysisTypeProviders {
    return {
      typeOfOperand: (operand: Operand): TypeId | undefined =>
        this.operandTypeIdForAnalysis(operand),
      typeOfPlace: (p: Place): TypeId | undefined => this.typeOfPlaceForAnalysis(p),
      isCopyType: (typeId: TypeId): boolean => this.isCopyType(typeId),
      placeIsUnmanaged: (p: Place): boolean => this.placeIsUnmanaged(p),
      hasDropGlue: (typeId: TypeId): boolean => this.typeHasDropGlue(typeId, 0),
    };
  }

  /**
   * Emit a `Copy` instruction (Phase 3) when the source operand is
   * a `Use` of a Copy type, otherwise emit a `Move`.
   *
   * A `Copy` MIR instruction semantically duplicates the source
   * place into the destination without invalidating the source.
   * The borrow checker and drop analysis treat `Copy` differently
   * from `Move`: the source remains live and no drop is suppressed.
   *
   * Spec §5.2 Move Rules: "Aster uses move semantics by default for
   * non-copy types. Moving a value inherently invalidates the source
   * binding." A non-Copy `Use` transfer therefore emits a real `Move`
   * instruction — not a silent bitwise `Assign{Use}` — so the
   * RegionGraph's §5.2 move-state dataflow records the invalidation
   * and any subsequent access to the source binding is a hard compile
   * error (E0704), and the loan checker's move-while-borrowed rule
   * (E0701) covers implicit moves too. Call sites pair this with
   * {@link removeLocalFromCurrentScopeDrops} so the moved-from local's
   * scope-exit drop is elided (ownership transferred; no double
   * finalize).
   *
   * @param dest    - The destination place.
   * @param operand - The source operand.
   * @param span    - Source span of the assignment (for the `Move`
   *   instruction's diagnostic attribution).
   */
  private emitCopyOrAssign(dest: Place, operand: Operand, span?: SourceSpan): void {
    if (operand.kind === "Use") {
      const srcType: TypeId = this.typeOfOperand(operand);
      if (this.isCopyType(srcType)) {
        this.copyInstrEmittedCount += 1;
        this.pushInstr({
          kind: "Copy",
          dest,
          src: operand.place,
        });
        return;
      }
      this.moveCount += 1;
      if (span !== undefined) {
        this.pushInstr({
          kind: "Move",
          dest,
          src: operand.place,
          span,
        });
      } else {
        this.pushInstr({
          kind: "Move",
          dest,
          src: operand.place,
        });
      }
      return;
    }
    this.emitAssign(dest, { kind: "Use", operand });
  }

  /**
   * Resolve a field's index within its enclosing struct/enum/union,
   * or — for `Span[T]` — within the synthesized C fat-pointer record.
   *
   * Strips any Ref/Ptr indirection, then:
   *  - For `Span[T]`: dispatches to {@link resolveBuiltinSpanFieldIndex},
   *    which mirrors the body typechecker's `tryBuiltinIntrinsicField`
   *    helper (ExprChecker.ts). The C layout (CTypeLayout.layoutSpan)
   *    emits `{ T* data_ptr; size_t len; }`, so `data_ptr` is index 0
   *    and `len` is index 1.
   *  - For `StructRecord`: uses {@link sortedStructRecordFieldNames}
   *    to compute the canonical alphabetical field order and returns
   *    the index within that order.
   *  - For `Struct`/`Enum`/`Union`/`Opaque`: queries the signature
   *    checker for the type's `fields` array and returns the index of
   *    the field whose name matches.
   *
   * Every unresolvable miss pushes a fatal E0400: the previous
   * `return 0` fallback silently projected the FIRST field for Error
   * bases, missing fields, and non-aggregate receivers — a wrong-data
   * class, never a legitimate result. Phase 7 rejects unknown fields, so
   * accepted programs never reach a miss; the diagnostic is the
   * defense-in-depth contract violation.
   *
   * @param typeId - The target composite's TypeId.
   * @param field  - The field's DeclIdent.
   * @returns The field's index in the type's `fields` array (0 after a
   *   fatal diagnostic — the compilation aborts before emission).
   */
  private resolveFieldIndex(
    typeId: TypeId,
    field: import("../phase3_parser/AstNodes").DeclIdent,
  ): number {
    const fieldName: string = field.kind === "Name" ? field.name : "_";
    const reportUnresolved: (detail: string) => number = (detail: string): number => {
      this.diagnostics.push({
        code: "E0400",
        message: `internal compiler error: field projection '${fieldName}' unresolvable at MIR lowering (${detail}); the previous lowering silently projected index 0`,
        span: field.span,
        trace: "Fatal MIR lowering error: FieldIndex unresolved",
      });
      return 0;
    };
    let repr: TypeRepr = this.interner.resolve(typeId);
    // Strip Ref/Ptr to get to the underlying struct/enum/union type.
    while (repr.kind === "Ref" || repr.kind === "Ptr") {
      repr = this.interner.resolve(repr.inner);
    }
    if (repr.kind === "Span") {
      return this.resolveBuiltinSpanFieldIndex(fieldName);
    }
    if (repr.kind === "StructRecord") {
      const sortedNames: string[] = this.sortedStructRecordFieldNames(repr.fields);
      const idx = sortedNames.indexOf(fieldName);
      return idx !== -1
        ? idx
        : reportUnresolved(`no field '${fieldName}' on the structural record`);
    }
    // Spec §4.5: a TypeVar receiver bounded by an open structural record
    // (the anonymous-generic desugaring) resolves its field index against
    // the BOUND RECORD's canonical (alphabetical) order. The index is a
    // template-time placeholder — the projection carries `deferredName`
    // (see {@link makeFieldProjection}) so monomorphization recomputes
    // the concrete receiver type's index after substitution.
    if (repr.kind === "TypeVar") {
      const boundIndex: LookupResult<number> = this.openRecordBoundFieldIndex(repr.id, fieldName);
      if (boundIndex.ok) {
        return boundIndex.value;
      }
      // The deferredName mechanism recomputes the index AFTER
      // monomorphization; a miss here means the open-record bound does
      // not name the field at all (checker contract violation).
      return reportUnresolved(
        `generic receiver's open-record bound does not name the field (deferred projection would silently misresolve)`,
      );
    }
    if (
      repr.kind !== "Struct" &&
      repr.kind !== "Enum" &&
      repr.kind !== "Union" &&
      repr.kind !== "Opaque"
    ) {
      return reportUnresolved(`receiver type is ${repr.kind}, not a field-bearing composite`);
    }
    const sig: Signature = this.signatureChecker.signatureOf(repr.defId);
    for (let i: number = 0; i < sig.fields.length; i++) {
      if (sig.fields[i]!.name === fieldName) {
        return i;
      }
    }
    return reportUnresolved(`no field '${fieldName}' on ${repr.kind} DefId ${repr.defId}`);
  }

  /**
   * Look up a field on the enclosing function's open-structural-record
   * bound for a generic parameter (Spec §4.5).
   *
   * The enclosing function's RESOLVED `where` clauses (captured at
   * signature resolution, Master Plan §11.1) are scanned for a `Bound`
   * clause whose LHS is exactly the given TypeVar and whose RHS resolves
   * to a `StructRecord`. The record's canonical (alphabetical) field
   * order — the same order {@link sortedStructRecordFieldNames} imposes
   * on record layouts — provides the index.
   *
   * @param typeVarId - The TypeVar's id (the generic parameter's DefId value).
   * @param fieldName - The accessed field's source name.
   * @returns The field's canonical index within the bound record, or
   *          `null` when no open-record bound declares the field.
   */
  private openRecordBoundFieldIndex(typeVarId: number, fieldName: string): LookupResult<number> {
    if (this.defId === null) {
      return notFound<number>();
    }
    const sig: Signature = this.signatureChecker.signatureOf(this.defId);
    for (const clause of sig.resolvedWhereClauses ?? []) {
      if (clause.kind !== "Bound") {
        continue;
      }
      const lhsRepr: TypeRepr = this.interner.resolve(clause.lhs);
      if (lhsRepr.kind !== "TypeVar" || lhsRepr.id !== typeVarId) {
        continue;
      }
      const rhsRepr: TypeRepr = this.interner.resolve(clause.rhs);
      if (rhsRepr.kind !== "StructRecord") {
        continue;
      }
      const sortedNames: string[] = this.sortedStructRecordFieldNames(rhsRepr.fields);
      const idx: number = sortedNames.indexOf(fieldName);
      if (idx >= 0) {
        return ok<number, NotFound>(idx);
      }
    }
    return notFound<number>();
  }

  /**
   * The TYPE of a field declared on the enclosing function's
   * open-structural-record bound for a generic parameter (Spec §4.5).
   * Used by {@link projectOneType} to step a place-walk through a
   * deferred field projection.
   *
   * @param typeVarId - The TypeVar's id (the generic parameter's DefId value).
   * @param fieldName - The accessed field's source name.
   * @returns The field's interned type, or `null` when no bound declares it.
   */
  private openRecordBoundFieldType(typeVarId: number, fieldName: string): LookupResult<TypeId> {
    if (this.defId === null) {
      return notFound<TypeId>();
    }
    const sig: Signature = this.signatureChecker.signatureOf(this.defId);
    for (const clause of sig.resolvedWhereClauses ?? []) {
      if (clause.kind !== "Bound") {
        continue;
      }
      const lhsRepr: TypeRepr = this.interner.resolve(clause.lhs);
      if (lhsRepr.kind !== "TypeVar" || lhsRepr.id !== typeVarId) {
        continue;
      }
      const rhsRepr: TypeRepr = this.interner.resolve(clause.rhs);
      if (rhsRepr.kind !== "StructRecord") {
        continue;
      }
      const fieldTy: TypeId | undefined = rhsRepr.fields.get(fieldName);
      if (fieldTy !== undefined) {
        return ok<TypeId, NotFound>(fieldTy);
      }
    }
    return notFound<TypeId>();
  }

  /**
   * Construct a `Field` projection for an aggregate field access.
   *
   * When the (reference-stripped) base type is a TypeVar bounded by an
   * open structural record (Spec §4.5 desugaring), the projection carries
   * `deferredName` so monomorphization can recompute the CONCRETE field
   * index (nominal structs lay fields out in declaration order, not the
   * record's canonical alphabetical order) after the TypeVar is
   * substituted.
   *
   * @param typeId - The base type (pre-projection).
   * @param field  - The accessed field's identifier.
   * @returns The Field projection.
   */
  private makeFieldProjection(
    typeId: TypeId,
    field: import("../phase3_parser/AstNodes").DeclIdent,
  ): Projection {
    const index: number = this.resolveFieldIndex(typeId, field);
    let repr: TypeRepr = this.interner.resolve(typeId);
    while (repr.kind === "Ref" || repr.kind === "Ptr") {
      repr = this.interner.resolve(repr.inner);
    }
    if (
      repr.kind === "TypeVar" &&
      field.kind === "Name" &&
      this.openRecordBoundFieldType(repr.id, field.name).ok
    ) {
      return { kind: "Field", index, deferredName: field.name };
    }
    return { kind: "Field", index };
  }

  /**
   * Resolve a builtin intrinsic field's index within a `Span[T]`
   * fat-pointer record (Spec §4.1, §17.16).
   *
   * The C layout (CTypeLayout.layoutSpan) emits
   * `struct { T* data_ptr; size_t len; }`, so:
   *  - `data_ptr` / `ptr` → index 0 (the raw data pointer)
   *  - `len`              → index 1 (the runtime length)
   *
   * This mirrors the body typechecker's `tryBuiltinIntrinsicField`
   * helper (ExprChecker.ts) — both Aster spellings (`.ptr` and
   * `.data_ptr`) map to the same underlying field. The body
   * typechecker accepts both names; the MIR/C codegen must agree on
   * the same field index for whichever name appeared in source.
   *
   * @param fieldName - The source-level field name (`.ptr`, `.data_ptr`,
   *                    or `.len`).
   * @returns The 0-based field index in the C struct layout, or `0`
   *          as a recovery fallback if the name is unrecognized.
   */
  private resolveBuiltinSpanFieldIndex(fieldName: string): number {
    if (fieldName === "len") {
      return 1;
    }
    if (fieldName === "ptr" || fieldName === "data_ptr") {
      return 0;
    }
    return 0;
  }

  /**
   * Refine a local's declared type based on its initializing
   * operand.
   *
   * {@link inferExprType} returns `Error` for several expression
   * kinds (MethodCall, FieldAccess, Call, BinOp, etc.). When the
   * lowered operand is a `Use` of a projected place, the projected
   * type is often more precise than the inferred `Error` type. This
   * helper walks the operand's projections to compute the projected
   * type, falling back to the inferred type when refinement isn't
   * possible or doesn't improve on the inferred type.
   *
   * This is critical for chains like
   * `let fields = AdvancedDataNode::info().fields()` — the init is a
   * MethodCall that the zero-arg method-call sugar lowers to a field
   * projection on the TypeInfo StructRecord. Without this refinement,
   * the `fields` local would be typed as `Error`, and the downstream
   * `fields.len` access (a 2-segment Path) would fail to recognize
   * the Span intrinsic field, silently lowering to `0` instead of
   * `_lN.len`.
   *
   * @param operand      - The lowered init operand.
   * @param inferredType - The type inferred by {@link inferExprType}.
   * @returns The refined `TypeId` (or `inferredType` if no refinement
   *          is possible or the inferred type is already more precise).
   */
  private refineLocalType(operand: Operand, inferredType: TypeId): TypeId {
    if (operand.kind !== "Use") {
      return inferredType;
    }
    // Only refine when the inferred type is Error. If `inferExprType`
    // returned a concrete type, trust it — the projected type might
    // be a recovery fallback that loses generic substitution.
    const inferredRepr: TypeRepr = this.interner.resolve(inferredType);
    if (inferredRepr.kind !== "Error") {
      return inferredType;
    }
    // Bare local (no projections): when the inferred type is Error,
    // recover the concrete type from the operand's local. This handles
    // `let bytes = path.as_slice()` where `inferExprType(MethodCall)`
    // returns Error but `lowerMethodCallExpr` allocated the result
    // local with the callee's declared return type (e.g. `Span<U8>`).
    // Without this recovery, the `bytes` local would be typed as Error,
    // and downstream `bytes.len` would fail to project the Span's `len`
    // field.
    if (operand.place.projections.length === 0) {
      const operandLocal: LocalDecl | undefined = this.locals[operand.place.local];
      if (operandLocal !== undefined) {
        const localRepr: TypeRepr = this.interner.resolve(operandLocal.type);
        if (localRepr.kind !== "Error") {
          return operandLocal.type;
        }
      }
      return inferredType;
    }
    const projectedResult: Result<TypeId, ProjectionReason> = this.projectTypeOfPlace(
      operand.place,
    );
    if (!projectedResult.ok) {
      return inferredType;
    }
    const projectedRepr: TypeRepr = this.interner.resolve(projectedResult.value);
    if (projectedRepr.kind === "Error") {
      return inferredType;
    }
    return projectedResult.value;
  }

  /**
   * Compute the projected type of a place by walking its projections.
   *
   * Starts from the base local's declared type and applies each
   * projection in order, computing the resulting type at each step.
   * Used by {@link refineLocalType} to recover a concrete type from
   * a projected place when the inferred type was `Error`.
   *
   * @param p - The place to project.
   * @returns `Ok` with the projected `TypeId`, or `Err` with the
   *          projection-skip reason.
   */
  private projectTypeOfPlace(p: Place): Result<TypeId, ProjectionReason> {
    const baseDecl: LocalDecl | undefined = this.locals[p.local];
    if (baseDecl === undefined) {
      return err("BaseLocalMissing");
    }
    let currentType: TypeId = baseDecl.type;
    for (const proj of p.projections) {
      const nextResult: Result<TypeId, ProjectionReason> = this.projectOneType(currentType, proj);
      if (!nextResult.ok) {
        return nextResult;
      }
      currentType = nextResult.value;
    }
    return ok(currentType);
  }

  /**
   * Determine the type of an operand (Use or Constant).
   */
  private typeOfOperand(operand: Operand): TypeId {
    if (operand.kind === "Use") {
      const res = this.projectTypeOfPlace(operand.place);
      return res.ok ? res.value : this.interner.intern(errorType());
    }
    const c = operand.value;
    switch (c.kind) {
      case "Int":
      case "Float":
      case "Null":
      case "GlobalRef":
        return c.type;
      case "Bool":
        return this.interner.intern({ kind: "Primitive", prim: "Bool" });
      case "Char":
        return this.interner.intern({ kind: "Primitive", prim: "Char" });
      case "Str":
      case "Bytes":
        return this.interner.intern({
          kind: "Span",
          elem: this.interner.intern({ kind: "Primitive", prim: "U8" }),
        });
      default: {
        const _exhaustive: never = c;
        void _exhaustive;
        return this.interner.intern(errorType());
      }
    }
  }

  /**
   * Apply a single projection to a type and return the projected
   * type. Companion to {@link projectTypeOfPlace}.
   *
   * Handles the same set of composite types as
   * {@link resolveFieldIndex} (Struct/Enum/Union/Opaque via the
   * signature checker, StructRecord via the inline fields map, and
   * Span via the synthesized C fat-pointer layout) plus `Ref`/`Ptr`
   * stripping for the `Deref` projection and anonymous-sum / enum
   * payload extraction for the `Downcast` projection (Spec §7.2).
   *
   * @param typeId - The current type (before the projection).
   * @param proj   - The projection to apply.
   * @returns `Ok` with the projected `TypeId`, or `Err` with the
   *          projection-skip reason.
   */
  private projectOneType(typeId: TypeId, proj: Projection): Result<TypeId, ProjectionReason> {
    const repr: TypeRepr = this.interner.resolve(typeId);
    // Strip Ref/Ptr to reach the underlying composite type for
    // Field projections (mirroring `resolveFieldIndex`).
    let innerRepr: TypeRepr = repr;
    while (innerRepr.kind === "Ref" || innerRepr.kind === "Ptr") {
      innerRepr = this.interner.resolve(innerRepr.inner);
    }
    switch (proj.kind) {
      case "Field": {
        // Spec §4.1: `Text` / `Bytes` share the `Span[U8]` fat-pointer
        // layout (`{ data_ptr, len }`). Mirror the C codegen's
        // `lookupFieldNameByIndex` so MIR projections on these types
        // step the same way in every phase.
        if (
          innerRepr.kind === "Opaque" &&
          isTextOrBytesOpaqueRepr(innerRepr, this.signatureChecker.defTableRef)
        ) {
          if (proj.index === 0) {
            return ok(
              this.interner.intern({
                kind: "Ptr",
                inner: this.interner.intern(primType("U8")),
              }),
            );
          }
          if (proj.index === 1) {
            return ok(this.interner.intern(primType("Usize")));
          }
          return err("IndexOutOfRange");
        }
        if (innerRepr.kind === "StructRecord") {
          const sortedNames: string[] = this.sortedStructRecordFieldNames(innerRepr.fields);
          if (proj.index < 0 || proj.index >= sortedNames.length) {
            return err("IndexOutOfRange");
          }
          const fieldName: string = sortedNames[proj.index]!;
          const fieldType: TypeId | undefined = innerRepr.fields.get(fieldName);
          if (fieldType === undefined) {
            return err("FieldMissing");
          }
          return ok(fieldType);
        }
        // Spec §4.5: a TypeVar receiver bounded by an open structural
        // record steps to the DECLARED field's type from the bound.
        if (innerRepr.kind === "TypeVar") {
          if (proj.deferredName === undefined) {
            return err("FieldMissing");
          }
          const boundFieldType: LookupResult<TypeId> = this.openRecordBoundFieldType(
            innerRepr.id,
            proj.deferredName,
          );
          if (!boundFieldType.ok) {
            return err("FieldMissing");
          }
          return ok(boundFieldType.value);
        }
        if (innerRepr.kind === "Maybe") {
          const payloadRepr: TypeRepr = this.interner.resolve(innerRepr.inner);
          const niche: boolean = payloadRepr.kind === "Ptr" || payloadRepr.kind === "Ref";
          if (niche) {
            if (proj.index === 0) {
              return ok(innerRepr.inner);
            }
            return err("IndexOutOfRange");
          }
          if (proj.index === 0) {
            return ok(this.interner.intern(primType("U8")));
          }
          if (proj.index === 1) {
            return ok(innerRepr.inner);
          }
          return err("IndexOutOfRange");
        }
        if (innerRepr.kind === "Span") {
          // C layout: `struct { T* data_ptr; size_t len; }` (§17.16).
          if (proj.index === 0) {
            return ok(this.interner.intern({ kind: "Ptr", inner: innerRepr.elem }));
          }
          if (proj.index === 1) {
            return ok(this.interner.intern(primType("Usize")));
          }
          return err("IndexOutOfRange");
        }
        if (
          innerRepr.kind === "Struct" ||
          innerRepr.kind === "Enum" ||
          innerRepr.kind === "Union" ||
          innerRepr.kind === "Opaque"
        ) {
          const sig: Signature = this.signatureChecker.signatureOf(innerRepr.defId);
          if (proj.index < 0 || proj.index >= sig.fields.length) {
            return err("IndexOutOfRange");
          }
          const fieldTy: TypeRepr = sig.fields[proj.index]!.ty;
          // Substitute the aggregate's concrete type / const args into
          // the field type (e.g. `Matrix[F32,4,4].data` → `[F32; 16]`,
          // not `[T; Rows*Cols]`). Mirrors `inferFieldAccessType`.
          if (innerRepr.args.length > 0 && sig.genericParams.length > 0) {
            const substRepr: TypeRepr = this.signatureChecker.substituteTypeVars(
              fieldTy,
              sig.genericParams,
              innerRepr.args,
            );
            return ok(this.interner.intern(substRepr));
          }
          return ok(this.interner.intern(fieldTy));
        }
        return err("NotComposite");
      }
      case "Deref": {
        if (repr.kind === "Ref" || repr.kind === "Ptr") {
          return ok(repr.inner);
        }
        return err("NotRefOrPtr");
      }
      case "Index": {
        if (innerRepr.kind === "Array") {
          return ok(innerRepr.elem);
        }
        if (innerRepr.kind === "Span") {
          return ok(innerRepr.elem);
        }
        return err("UnsupportedProjection");
      }
      case "Subslice": {
        if (innerRepr.kind === "Array") {
          return ok(this.interner.intern({ kind: "Span", elem: innerRepr.elem }));
        }
        if (innerRepr.kind === "Span") {
          return ok(this.interner.intern({ kind: "Span", elem: innerRepr.elem }));
        }
        return err("UnsupportedProjection");
      }
      case "Downcast": {
        if (innerRepr.kind === "Sum") {
          const armType: TypeId | undefined = innerRepr.arms[proj.variantIndex];
          if (armType !== undefined) {
            return ok(armType);
          }
          return err("IndexOutOfRange");
        }
        if (innerRepr.kind === "Enum") {
          const sig: Signature = this.signatureChecker.signatureOf(innerRepr.defId);
          if (proj.variantIndex < 0 || proj.variantIndex >= sig.fields.length) {
            return err("IndexOutOfRange");
          }
          let payloadTy: TypeRepr = sig.fields[proj.variantIndex]!.ty;
          if (innerRepr.args.length > 0 && sig.genericParams.length > 0) {
            payloadTy = this.signatureChecker.substituteTypeVars(
              payloadTy,
              sig.genericParams,
              innerRepr.args,
            );
          }
          return ok(this.interner.intern(payloadTy));
        }
        return err("UnsupportedProjection");
      }
    }
  }

  /**
   * Resolve a field's index within a synthesized `StructRecord` type
   * by field name. Companion to {@link resolveFieldIndex}, but for
   * the synthesized StructRecord type (which has no signature — its
   * fields are stored inline in the TypeRepr, not in the
   * signatureChecker's `Signature.fields` array).
   *
   * Uses {@link sortedStructRecordFieldNames} for the canonical
   * alphabetical field order, ensuring consistency with
   * {@link resolveFieldIndex}, {@link projectOneType}, and
   * `CTypeLayout.layoutStructRecord`.
   *
   * Used by {@link lowerMethodCallExpr} to lower the zero-arg
   * method-call sugar `record.field()` as a field access when the
   * receiver's type is a synthesized StructRecord (e.g. the
   * `StructRecord { fields: Span[U8] }` return type of `Type::info()`
   * per Spec §17.3).
   *
   * @param typeId    - The StructRecord's TypeId.
   * @param fieldName - The field name to look up.
   * @returns The 0-based field index, or `-1` if the field is not
   *          found or the type is not a StructRecord.
   */
  private resolveFieldIndexByStructRecord(typeId: TypeId, fieldName: string): number {
    const repr: TypeRepr = this.interner.resolve(typeId);
    if (repr.kind !== "StructRecord") {
      return -1;
    }
    const sortedFieldNames: string[] = this.sortedStructRecordFieldNames(repr.fields);
    for (let i: number = 0; i < sortedFieldNames.length; i++) {
      if (sortedFieldNames[i] === fieldName) {
        return i;
      }
    }
    return -1;
  }

  /**
   * Lower an `Index` expression (`base[index]`).
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  /**
   * Lower an `Index` expression (`base[idx]` or failable `base[?idx]`).
   *
   * Non-failable indexing yields a place projection (`Index` /
   * `Subslice`). Failable indexing (Spec §7.8 / Master Plan §17.12)
   * yields `Maybe[ref T]` / `Maybe[mut T]`: a bounds check branches to
   * a `Maybe.some(&elem)` aggregate or `Maybe.none`.
   *
   * @param expr - The index expression (includes `failable`).
   * @returns The resulting `Operand`.
   */
  private lowerIndexExpr(expr: {
    readonly base: Expr;
    readonly index: Expr;
    readonly failable: boolean;
    readonly span: SourceSpan;
  }): Operand {
    const baseOperand: Operand = this.lowerExpr(expr.base);
    // Materialize non-Use bases (e.g. a const's `GlobalRef` operand) to
    // a temp local so the index projects against a real place — the
    // same rule as FieldAccess. Indexing a const array/span
    // (`const ARR: [I64; 2] = [7, 8]` then `ARR[0]`, including inside
    // const initializers under CTFE) is a typechecker-accepted shape:
    // silently lowering it to `Const(Null)` folded every such read to
    // Null/0 with no diagnostic.
    let materializedBase: Operand = baseOperand;
    if (baseOperand.kind !== "Use") {
      const baseType: TypeId = this.typeOfOperand(baseOperand);
      const tempLocal: LocalId = this.allocLocal(baseType);
      this.emitAssign(place(tempLocal), { kind: "Use", operand: baseOperand });
      materializedBase = { kind: "Use", place: place(tempLocal) };
    }
    if (materializedBase.kind !== "Use") {
      return this.makeConstOperand({ kind: "Null", type: this.interner.intern(errorType()) });
    }
    // Auto-deref (Spec §6.6): when the base local's type is a `Ref`
    // or `Ptr` to a composite, index/slice access implicitly
    // dereferences the pointer first.
    const projections: Projection[] = this.withAutoDeref(materializedBase.place);
    if (expr.index.kind === "Range") {
      // Spec §7.8: range indexing yields a Subslice → Span[T].
      const fromOperand: Operand = this.lowerExpr(expr.index.start);
      const toOperand: Operand = this.lowerRangeExclusiveEnd(
        expr.index.finish,
        expr.index.inclusive,
      );
      projections.push({ kind: "Subslice", from: fromOperand, to: toOperand });
      const projectedPlace: Place = {
        local: materializedBase.place.local,
        projections,
      };
      return { kind: "Use", place: projectedPlace };
    }
    const indexOperand: Operand = this.lowerExpr(expr.index);
    if (!expr.failable) {
      projections.push({ kind: "Index", offset: indexOperand });
      const projectedPlace: Place = {
        local: materializedBase.place.local,
        projections,
      };
      return { kind: "Use", place: projectedPlace };
    }
    // Failable `base[?idx]` → Maybe[ref T] / Maybe[mut T] (Spec §7.8).
    return this.lowerFailableIndex(
      { local: materializedBase.place.local, projections },
      indexOperand,
      expr.span,
    );
  }

  /**
   * Lower failable indexing `base[?idx]` to a bounds-checked
   * `Maybe[ref T]` / `Maybe[mut T]` value (Master Plan §17.12).
   *
   * @param basePlace - Auto-deref'd place of the array/span value.
   * @param indexOperand - The index operand.
   * @param span - Source span.
   * @returns Operand of type `Maybe[ref/mut T]`.
   */
  private lowerFailableIndex(basePlace: Place, indexOperand: Operand, span: SourceSpan): Operand {
    const projected: Result<TypeId, ProjectionReason> = this.projectTypeOfPlace(basePlace);
    let collTypeId: TypeId = projected.ok ? projected.value : this.interner.intern(errorType());
    let collRepr: TypeRepr = this.interner.resolve(collTypeId);
    let mutable: boolean = false;
    // Strip one more Ref/Ptr if projectTypeOfPlace left it (value base).
    while (collRepr.kind === "Ref" || collRepr.kind === "Ptr") {
      if (collRepr.kind === "Ref") {
        mutable = collRepr.mutable;
      }
      collTypeId = collRepr.inner;
      collRepr = this.interner.resolve(collTypeId);
    }
    let elemTypeId: TypeId;
    let lenOperand: Operand;
    if (collRepr.kind === "Array") {
      elemTypeId = collRepr.elem;
      lenOperand = this.makeConstOperand({
        kind: "Int",
        value: BigInt(collRepr.length),
        type: this.interner.intern(primType("Usize")),
      });
    } else if (collRepr.kind === "Span") {
      elemTypeId = collRepr.elem;
      const lenLocal: LocalId = this.allocLocal(this.interner.intern(primType("Usize")));
      this.emitAssign(place(lenLocal), {
        kind: "Use",
        operand: {
          kind: "Use",
          place: {
            local: basePlace.local,
            projections: [...basePlace.projections, { kind: "Field", index: 1 }],
          },
        },
      });
      lenOperand = { kind: "Use", place: place(lenLocal) };
    } else {
      // Unsupported failable base — poison.
      return this.makeConstOperand({ kind: "Null", type: this.interner.intern(errorType()) });
    }
    const refTypeId: TypeId = this.interner.intern({
      kind: "Ref",
      inner: elemTypeId,
      mutable,
    });
    const maybeTypeId: TypeId = this.interner.intern({ kind: "Maybe", inner: refTypeId });
    const resultLocal: LocalId = this.allocLocal(maybeTypeId);
    // Compare index < len.
    const cmpLocal: LocalId = this.allocLocal(this.interner.intern(primType("Bool")));
    this.emitAssign(place(cmpLocal), {
      kind: "BinOp",
      op: "Lt",
      lhs: indexOperand,
      rhs: lenOperand,
      type: this.interner.intern(primType("Bool")),
    });
    const someBlock: number = this.allocBlockId();
    const noneBlock: number = this.allocBlockId();
    const joinBlock: number = this.allocBlockId();
    this.pushInstr({
      kind: "Branch",
      cond: { kind: "Use", place: place(cmpLocal) },
      then: makeBlockId(someBlock),
      else: makeBlockId(noneBlock),
      span,
    });
    this.finishBlock();
    // some: Maybe.some(&base[idx])
    this.currentBlockId = someBlock;
    this.currentInstrs = [];
    const elemPlace: Place = {
      local: basePlace.local,
      projections: [...basePlace.projections, { kind: "Index", offset: indexOperand }],
    };
    const refLocal: LocalId = this.allocLocal(refTypeId);
    this.emitBorrow(place(refLocal), elemPlace, mutable ? "Unique" : "Shared", span);
    this.emitAssign(place(resultLocal), {
      kind: "Aggregate",
      ty: maybeTypeId,
      fields: [{ kind: "Use", place: place(refLocal) }],
    });
    this.pushInstr({ kind: "Goto", target: makeBlockId(joinBlock), span });
    this.finishBlock();
    // none: Maybe.none
    this.currentBlockId = noneBlock;
    this.currentInstrs = [];
    this.emitAssign(place(resultLocal), {
      kind: "Aggregate",
      ty: maybeTypeId,
      fields: [],
    });
    this.pushInstr({ kind: "Goto", target: makeBlockId(joinBlock), span });
    this.finishBlock();
    this.currentBlockId = joinBlock;
    this.currentInstrs = [];
    return { kind: "Use", place: place(resultLocal) };
  }

  /**
   * Compute the projection prefix needed to auto-dereference a place
   * whose base local's type (after walking existing projections) is a
   * `Ref<T>` or `Ptr<T>`.
   *
   * Per Spec §6.6, method resolution and field/index access
   * auto-dereference through references. The MIR `Deref` projection
   * lowers to `(*expr)` in C, which is the correct form for accessing
   * a member through a pointer.
   *
   * Returns a new array of projections (a copy of the place's existing
   * projections, plus a trailing `Deref` if the base type is a
   * reference or pointer). Callers should push their own projection
   * (e.g. `Field` or `Index`) onto the returned array.
   *
   * @param p - The place to inspect.
   * @returns A new projections array with an optional trailing `Deref`.
   */
  private withAutoDeref(p: Place): Projection[] {
    const projections: Projection[] = [...p.projections];
    const baseDecl: LocalDecl | undefined = this.locals[p.local];
    if (baseDecl === undefined) {
      return projections;
    }
    let baseRepr: TypeRepr = this.interner.resolve(baseDecl.type);
    // Walk through existing projections to compute the current base
    // type at this point in the chain.
    for (const proj of p.projections) {
      const stepped: Result<TypeId, ProjectionReason> = this.projectOneType(
        this.interner.intern(baseRepr),
        proj,
      );
      if (!stepped.ok) {
        break;
      }
      baseRepr = this.interner.resolve(stepped.value);
    }
    if (baseRepr.kind === "Ref" || baseRepr.kind === "Ptr") {
      projections.push({ kind: "Deref" });
    }
    return projections;
  }

  /**
   * Lower an `Assign` expression (`x = expr`, `x += expr`, etc.).
   *
   * @param expr - The expression.
   * @returns The resulting `Operand` (always a null placeholder — assignments produce no value).
   */
  private lowerAssignExpr(expr: {
    readonly target: Expr;
    readonly op: AssignOp;
    readonly value: Expr;
    readonly span: SourceSpan;
  }): Operand {
    let targetPlace: Place | null = ((): Place | null => {
      const r = this.lowerPlace(expr.target);
      return r.ok ? r.value : null;
    })();
    // Spec §17.18 / §6.6: assignment to a top-level `var static`
    // global. `lowerPlace` only resolves locals (MIR Places are
    // local-indexed); a `static` is not a local, so it returns null
    // and the assignment would be silently dropped — losing the store
    // to the module-level `static`. When the target is
    // a single-segment path bound to a `static` in the module's value
    // namespace, create a synthetic global-alias local (Master Plan
    // §17.18) and assign through it. The C codegen lowers such a
    // local to the raw mangled global symbol, producing a direct
    // store (`_aster_pkg__NAME = value;`).
    if (targetPlace === null) {
      const globalPlace: Place | null = this.tryLowerStaticGlobalPlace(expr.target);
      if (globalPlace !== null) {
        targetPlace = globalPlace;
      }
    }
    if (targetPlace === null) {
      // The typechecker accepted
      // this assignment but Phase 8 cannot lower the target to a MIR
      // Place. The previous behavior returned a Null constant and the
      // store was SILENTLY DROPPED — a silent wrong result. A store
      // that reaches here is an internal inconsistency between the
      // phases (every legal Aster assignment target is a Path rooted
      // at a local or a `var static`, a FieldAccess/Index chain over
      // one, or a dereference), so fail closed with the loud ICE the
      // Master Plan mandates — never a missing store.
      this.diagnostics.push({
        code: "E0400",
        message: `internal compiler error: assignment target did not lower to a MIR place (kind=${expr.target.kind}); the store would be silently dropped`,
        span: expr.span,
        trace: `Fatal MIR lowering error: assignment target kind=${expr.target.kind} has no place lowering`,
      });
      return this.makeConstOperand({ kind: "Null", type: this.interner.intern(voidType()) });
    }
    const typeRes = this.projectTypeOfPlace(targetPlace);
    const targetType: TypeId | undefined = typeRes.ok ? typeRes.value : undefined;
    const valueOperand: Operand = this.lowerExpr(expr.value, targetType);
    if (expr.op === "=") {
      // A reassignment with a non-Copy old value finalizes
      // the old value BEFORE the overwrite (Plan line 2081 drop
      // coordinates). Declaring inits do not route through here.
      this.emitDropOfOldAtReassignment(targetPlace);
      // Phase 3: emit Copy for Copy-typed Use operands; a non-Copy
      // `Use` value transfer is a §5.2 move (real `Move` instruction).
      this.emitCopyOrAssign(targetPlace, valueOperand, expr.span);
      // The move vacates the source binding — elide its scope-exit
      // drop exactly as the `let`/`var` init paths do, so the moved
      // value is not finalized twice (it now lives in the destination).
      this.removeLocalFromCurrentScopeDrops(valueOperand);
      return this.makeConstOperand({ kind: "Null", type: this.interner.intern(voidType()) });
    }
    // Compound assignment: desugar to `target = target OP value`.
    const opRes: LookupResult<AstBinOp> = compoundAssignOpToBinOp(expr.op);
    if (!opRes.ok) {
      return this.makeConstOperand({ kind: "Null", type: this.interner.intern(voidType()) });
    }
    const op: AstBinOp = opRes.value;
    const mirOp: BinaryOp = astBinOpToMir(op);
    const targetOperand: Operand = { kind: "Use", place: targetPlace };
    const resultType: TypeId = this.inferExprType(expr.target);
    // Master Plan §13.3 / Spec §7.7: when Phase 7
    // recorded the operator-method callee for this compound assignment
    // (the target type carries the conformance), the desugar is a CALL
    // to that witness method — `target = Type::add(target, value)` —
    // exactly like the binary form. A primitive `BinOp` on composite
    // operands has no C lowering and iced F0903 at emission; never fall
    // back to it for a typed overload.
    const typedCalleeRaw: DefId | null =
      this.typedBody?.exprTyping.get(expr as Expr)?.resolvedCalleeDefId ?? null;
    const typedCallee: DefId | null =
      typedCalleeRaw !== null && isCanonical(typedCalleeRaw) ? typedCalleeRaw : null;
    if (typedCallee !== null) {
      const funcOperand: Operand = this.makeGlobalRefOperand(
        typedCallee,
        this.interner.intern(voidType()),
      );
      const callDest: LocalId = this.allocLocal(resultType);
      const nextBlock: number = this.allocBlockId();
      this.callCount += 1;
      this.pushInstr({
        kind: "Call",
        dest: place(callDest),
        func: funcOperand,
        args: [targetOperand, valueOperand],
        next: makeBlockId(nextBlock),
        unwind: this.currentUnwindBlockId !== null ? makeBlockId(this.currentUnwindBlockId) : null,
        span: expr.span,
      });
      this.finishBlock();
      this.currentBlockId = nextBlock;
      this.currentInstrs = [];
      const callResult: Operand = { kind: "Use", place: place(callDest) };
      this.emitAssign(targetPlace, { kind: "Use", operand: callResult });
      return this.makeConstOperand({ kind: "Null", type: this.interner.intern(voidType()) });
    }
    const rvalue: Rvalue = {
      kind: "BinOp",
      op: mirOp,
      lhs: targetOperand,
      rhs: valueOperand,
      type: resultType,
    };
    this.emitAssign(targetPlace, rvalue);
    return this.makeConstOperand({ kind: "Null", type: this.interner.intern(voidType()) });
  }

  /**
   * Attempt to lower an assignment target as a top-level `var static`
   * global place (Spec §17.18 / §6.6).
   *
   * The MIR `Place` type is local-indexed; `static` globals are not
   * locals. Without this path, `StaticGlobal = value` would be
   * silently dropped by {@link lowerAssignExpr} (the store never
   * reaches the global).
   * This helper creates (and memoizes) a synthetic local that aliases
   * the `static`'s DefId; the C codegen lowers such a local to the
   * raw mangled global symbol, producing a direct store.
   *
   * Only single-segment paths bound to a `static` in the module's
   * value namespace are recognized. `const` globals are immutable and
   * cannot be assignment targets (the typechecker rejects this earlier).
   *
   * @param target - The assignment-target expression.
   * @returns A `Place` aliasing the `static` global, or `null` if the
   *          target is not a `var static`.
   */
  private tryLowerStaticGlobalPlace(target: Expr): Place | null {
    if (target.kind !== "Path" || target.path.segments.length !== 1) {
      const notPath: Place | null = null;
      return notPath;
    }
    const name: string = target.path.segments[0]!.name;
    const binding = this.lookupModuleScope("value", name);
    if (!binding.ok) {
      const notFound: Place | null = null;
      return notFound;
    }
    const sig: Signature = this.signatureChecker.signatureOf(binding.value.defId);
    if (sig.kind !== "static") {
      const notStatic: Place | null = null;
      return notStatic;
    }
    // Memoize: reuse the same alias local across all assignments to
    // this `static` within the function, so the C codegen emits a
    // single declaration per global (not one per assignment site).
    // The alias is minted by the shared {@link globalAliasLocal}
    // helper (also used for const/static field-path roots), which
    // excludes it from the scope-exit drop chains — the global's
    // storage is not owned by this frame.
    const staticTypeId: TypeId = this.interner.intern(sig.selfType);
    const aliasLocal: LocalId = this.globalAliasLocal(binding.value.defId, staticTypeId);
    return place(aliasLocal);
  }

  /**
   * Resolve an assignment target's first segment
   * as a top-level `var static` global root (Spec §17.18 / §6.6).
   *
   * The segment-based counterpart of {@link tryLowerStaticGlobalPlace}
   * used by {@link lowerPlace} — it roots the target place at the
   * memoized global-alias local so the projection loops (field /
   * index chains) run unchanged and the store reaches the global's
   * ONE storage object. Only `static` bindings qualify: a `const` is
   * immutable and the typechecker rejects stores into it (E0633).
   *
   * @param seg - The target path's first segment.
   * @returns The alias-rooted place, or `NotFound` when the segment
   *          does not name a top-level static.
   */
  private tryLowerStaticRootPlace(seg: PathSegment): LookupResult<Place> {
    const binding = this.lookupModuleScope("value", seg.name);
    if (!binding.ok) {
      return notFound<Place>();
    }
    const sig: Signature = this.signatureChecker.signatureOf(binding.value.defId);
    if (sig.kind !== "static") {
      return notFound<Place>();
    }
    const staticTypeId: TypeId = this.interner.intern(sig.selfType);
    return ok<Place, NotFound>(place(this.globalAliasLocal(binding.value.defId, staticTypeId)));
  }

  /**
   * Build a `Deref` projection place for `*inner` (Spec §18 prefix `*`).
   *
   * When `inner` is already a place (`p`, `self.field`, …), append
   * `Deref` to that place. When `inner` is a pointer rvalue (`addr(x)`,
   * a Call/Cast), materialize it and deref the temporary so stores
   * such as `*p = …` reach MIR (Master Plan §14.1).
   *
   * @param inner - The pointer / reference expression under `*`.
   * @returns The dereferenced place, or `notFound` if `inner` has no
   *          usable pointer operand.
   */
  private lowerDerefAsPlace(inner: Expr): LookupResult<Place> {
    const baseRes: LookupResult<Place> = this.lowerPlace(inner);
    if (baseRes.ok) {
      const base: Place = baseRes.value;
      return ok<Place, NotFound>({
        local: base.local,
        projections: [...base.projections, { kind: "Deref" }],
      });
    }
    const innerOp: Operand = this.lowerExpr(inner);
    if (innerOp.kind === "Use") {
      return ok<Place, NotFound>({
        local: innerOp.place.local,
        projections: [...innerOp.place.projections, { kind: "Deref" }],
      });
    }
    const ptrType: TypeId = this.inferExprType(inner);
    const tmp: LocalId = this.allocLocal(ptrType, inner.span);
    this.emitAssign(place(tmp), { kind: "Use", operand: innerOp });
    return ok<Place, NotFound>(place(tmp, [{ kind: "Deref" }]));
  }

  /**
   * Lower a place-valued expression (Path, FieldAccess, Index, Deref,
   * prefix `*` UnaryOp).
   *
   * @param expr - The expression.
   * @returns The `Place`, or `notFound` if the expression is not a place.
   */
  private lowerPlace(expr: Expr): LookupResult<Place> {
    switch (expr.kind) {
      case "Path": {
        const segments: readonly PathSegment[] = expr.path.segments;
        if (segments.length === 0) {
          return notFound<Place>();
        }
        const name: string = segments[0]!.name;
        const local: LocalId | undefined = this.lookupLocal(name, segments[0]!.hygieneId);
        // An assignment TARGET may be rooted at a
        // top-level `var static` global (`S.field = x`, `S[i] = x`).
        // MIR Places are local-indexed, so the root lowers through the
        // memoized §17.18 alias local and the projection loops below
        // run unchanged — the store reaches the global's ONE storage
        // object. Without this leg lowerPlace returned NotFound and
        // {@link lowerAssignExpr} SILENTLY DROPPED the entire store
        // (pre-existing surface: the typechecker accepts the
        // assignment because a static IS a mutable place).
        // Module-level `const` roots are NOT assignment targets (the
        // typechecker rejects stores into immutable bindings, E0633),
        // so only statics are aliased here.
        if (local === undefined) {
          const staticRootRes: LookupResult<Place> = this.tryLowerStaticRootPlace(segments[0]!);
          if (!staticRootRes.ok) {
            return notFound<Place>();
          }
          // Continue the generics/segment walking on the alias root.
          const generics0: readonly GenericArg[] = segments[0]!.generics;
          let currentPlace0: Place = staticRootRes.value;
          for (const ga of generics0) {
            let indexExpr0: Expr;
            if (ga.kind === "Type") {
              indexExpr0 = {
                kind: "Path",
                path: ga.ty.kind === "Path" ? ga.ty.path : { segments: [], span: ga.ty.span },
                span: ga.ty.span,
              };
            } else if (ga.kind === "Expr") {
              indexExpr0 = ga.expr;
            } else {
              continue;
            }
            const isRange0: boolean = indexExpr0.kind === "Range";
            if (isRange0 && indexExpr0.kind === "Range") {
              const fromOperand0: Operand = this.lowerExpr(indexExpr0.start);
              const toOperand0: Operand = this.lowerRangeExclusiveEnd(
                indexExpr0.finish,
                indexExpr0.inclusive,
              );
              const projections0: Projection[] = this.withAutoDeref(currentPlace0);
              projections0.push({ kind: "Subslice", from: fromOperand0, to: toOperand0 });
              currentPlace0 = {
                local: currentPlace0.local,
                projections: projections0,
              };
            } else {
              const indexOperand0: Operand = this.lowerExpr(indexExpr0);
              const projections0: Projection[] = this.withAutoDeref(currentPlace0);
              projections0.push({ kind: "Index", offset: indexOperand0 });
              currentPlace0 = {
                local: currentPlace0.local,
                projections: projections0,
              };
            }
          }
          for (let segIdx: number = 1; segIdx < segments.length; segIdx += 1) {
            const seg: PathSegment = segments[segIdx]!;
            const autoDerefProjs0: Projection[] = this.withAutoDeref(currentPlace0);
            if (autoDerefProjs0.length > currentPlace0.projections.length) {
              currentPlace0 = {
                local: currentPlace0.local,
                projections: autoDerefProjs0,
              };
            }
            const baseDecl0: LocalDecl | undefined = this.locals[currentPlace0.local];
            let baseTypeId0: TypeId | undefined = baseDecl0?.type;
            if (baseTypeId0 !== undefined) {
              let baseRepr0: TypeRepr = this.interner.resolve(baseTypeId0);
              for (const proj of currentPlace0.projections) {
                const stepped0 = this.projectOneType(this.interner.intern(baseRepr0), proj);
                if (!stepped0.ok) {
                  baseTypeId0 = undefined;
                  break;
                }
                baseRepr0 = this.interner.resolve(stepped0.value);
                baseTypeId0 = stepped0.value;
              }
            }
            const fieldIndex0: number =
              baseTypeId0 !== undefined
                ? this.resolveFieldIndex(baseTypeId0, {
                    kind: "Name",
                    name: seg.name,
                    span: seg.span,
                  })
                : 0;
            currentPlace0 = {
              local: currentPlace0.local,
              projections: [...currentPlace0.projections, { kind: "Field", index: fieldIndex0 }],
            };
          }
          return ok<Place, NotFound>(currentPlace0);
        }
        const generics: readonly GenericArg[] = segments[0]!.generics;
        let currentPlace: Place = this.placeOfLocal(local);
        // Handle generic args on the first segment (indexing / subslicing).
        for (const ga of generics) {
          let indexExpr: Expr;
          if (ga.kind === "Type") {
            indexExpr = {
              kind: "Path",
              path: ga.ty.kind === "Path" ? ga.ty.path : { segments: [], span: ga.ty.span },
              span: ga.ty.span,
            };
          } else if (ga.kind === "Expr") {
            indexExpr = ga.expr;
          } else {
            continue;
          }
          const isRange: boolean = indexExpr.kind === "Range";
          if (isRange && indexExpr.kind === "Range") {
            const fromOperand: Operand = this.lowerExpr(indexExpr.start);
            const toOperand: Operand = this.lowerRangeExclusiveEnd(
              indexExpr.finish,
              indexExpr.inclusive,
            );
            const projections: Projection[] = this.withAutoDeref(currentPlace);
            projections.push({ kind: "Subslice", from: fromOperand, to: toOperand });
            currentPlace = {
              local: currentPlace.local,
              projections,
            };
          } else {
            const indexOperand: Operand = this.lowerExpr(indexExpr);
            const projections: Projection[] = this.withAutoDeref(currentPlace);
            projections.push({ kind: "Index", offset: indexOperand });
            currentPlace = {
              local: currentPlace.local,
              projections,
            };
          }
        }
        // Handle subsequent path segments as field accesses. A
        // multi-segment path like `self.value` is parsed as a Path (not a
        // FieldAccess), so without this loop `lowerPlace` would return
        // null for any path with more than one segment — silently
        // dropping assignments like `self.value += 1`. Each segment after
        // the first adds a Field projection, with auto-deref when the
        // current base type is a `Ref` or `Ptr` (e.g. `self: mut Counter`
        // is a reference parameter, so `self.value` needs a Deref before
        // the Field projection).
        for (let segIdx: number = 1; segIdx < segments.length; segIdx += 1) {
          const seg: PathSegment = segments[segIdx]!;
          // Auto-deref: if the current type is a Ref/Ptr, add a Deref
          // projection and step through it before resolving the field.
          const autoDerefProjs: Projection[] = this.withAutoDeref(currentPlace);
          if (autoDerefProjs.length > currentPlace.projections.length) {
            currentPlace = {
              local: currentPlace.local,
              projections: autoDerefProjs,
            };
          }
          // Resolve the current base type for field-index lookup.
          const baseDecl: LocalDecl | undefined = this.locals[currentPlace.local];
          let baseTypeId: TypeId | undefined = baseDecl?.type;
          if (baseTypeId !== undefined) {
            let baseRepr: TypeRepr = this.interner.resolve(baseTypeId);
            for (const proj of currentPlace.projections) {
              const stepped = this.projectOneType(this.interner.intern(baseRepr), proj);
              if (!stepped.ok) {
                baseTypeId = undefined;
                break;
              }
              baseRepr = this.interner.resolve(stepped.value);
              baseTypeId = stepped.value;
            }
          }
          const fieldIndex: number =
            baseTypeId !== undefined
              ? this.resolveFieldIndex(baseTypeId, { kind: "Name", name: seg.name, span: seg.span })
              : 0;
          currentPlace = {
            local: currentPlace.local,
            projections: [...currentPlace.projections, { kind: "Field", index: fieldIndex }],
          };
        }
        return ok<Place, NotFound>(currentPlace);
      }
      case "FieldAccess": {
        const baseRes = this.lowerPlace(expr.base);
        if (!baseRes.ok) {
          return notFound<Place>();
        }
        const base: Place = baseRes.value;
        let baseTypeId: TypeId | undefined = this.locals[base.local]?.type;
        let baseRepr: TypeRepr | undefined;
        if (baseTypeId !== undefined) {
          baseRepr = this.interner.resolve(baseTypeId);
          for (const proj of base.projections) {
            const stepped = this.projectOneType(this.interner.intern(baseRepr), proj);
            if (!stepped.ok) {
              baseRepr = undefined;
              break;
            }
            baseRepr = this.interner.resolve(stepped.value);
            baseTypeId = stepped.value;
          }
        }
        // Auto-deref: when the base (after existing projections) is a
        // `Ref` or `Ptr`, insert a `Deref` projection before the field
        // access. Without this, `self.field` on a `mut self: ref T`
        // parameter produces `Place { local, projections: [Field(i)] }`
        // (missing Deref), and the C codegen cannot store through the
        // pointer — silently dropping `self.field += 1` and similar
        // compound assignments. This mirrors the `withAutoDeref` logic
        // already used by the `Index` and `Path`-with-generics cases.
        const projections: Projection[] = [...base.projections];
        if (baseRepr !== undefined && (baseRepr.kind === "Ref" || baseRepr.kind === "Ptr")) {
          projections.push({ kind: "Deref" });
          const derefStepped = this.projectOneType(this.interner.intern(baseRepr), {
            kind: "Deref",
          });
          if (derefStepped.ok) {
            baseTypeId = derefStepped.value;
          }
        }
        const fieldIndex: number =
          baseTypeId !== undefined ? this.resolveFieldIndex(baseTypeId, expr.field) : 0;
        return ok<Place, NotFound>({
          local: base.local,
          projections: [...projections, { kind: "Field", index: fieldIndex }],
        });
      }
      case "Index": {
        const baseRes = this.lowerPlace(expr.base);
        if (!baseRes.ok) {
          return notFound<Place>();
        }
        const base: Place = baseRes.value;
        if (expr.index.kind === "Range") {
          const fromOperand: Operand = this.lowerExpr(expr.index.start);
          const toOperand: Operand = this.lowerRangeExclusiveEnd(
            expr.index.finish,
            expr.index.inclusive,
          );
          return ok<Place, NotFound>({
            local: base.local,
            projections: [
              ...this.withAutoDeref(base),
              { kind: "Subslice", from: fromOperand, to: toOperand },
            ],
          });
        }
        const indexOperand: Operand = this.lowerExpr(expr.index);
        return ok<Place, NotFound>({
          local: base.local,
          projections: [...this.withAutoDeref(base), { kind: "Index", offset: indexOperand }],
        });
      }
      case "Deref":
        return this.lowerDerefAsPlace(expr.expr);
      case "UnaryOp": {
        // Spec §18: `parseUnaryExpr` emits `UnaryOp(op="*")` for prefix
        // `*p`. That node is the assignment-target form of deref; the
        // store is dropped unless it is a MIR Place (Master Plan §14.1).
        if (expr.op === "*") {
          return this.lowerDerefAsPlace(expr.operand);
        }
        return notFound<Place>();
      }
      case "IntLit":
      case "FloatLit":
      case "StringLit":
      case "ByteLit":
      case "CharLit":
      case "BoolLit":
      case "Tuple":
      case "Array":
      case "ArrayComprehension":
      case "AnonStruct":
      case "StructExpr":
      case "BinOp":
      case "Call":
      case "MethodCall":
      case "Cast":
      case "TypeCheck":
      case "Pipeline":
      case "Range":
      case "If":
      case "Match":
      case "While":
      case "For":
      case "Loop":
      case "Block":
      case "Return":
      case "Break":
      case "Continue":
      case "Raise":
      case "Panic":
      case "Try":
      case "Handle":
      case "Unsafe":
      case "Await":
      case "Spawn":
      case "Closure":
      case "AsyncBlock":
      case "With":
      case "Assign":
      case "Ref":
      case "Move":
      case "Quote":
      case "Unquote":
      case "ErrorExpr": {
        return notFound<Place>();
      }
    }
  }

  /**
   * Lower an `if` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand` (the join-block's result local).
   */
  private lowerIfExpr(expr: Extract<Expr, { kind: "If" }>): Operand {
    // Infer the if-expression result type. Prefer the Phase 7 unified
    // branch type recorded for this exact If node: it is Never-aware
    // (Spec §7.1 — a diverging `raise` / `panic` / `return` arm yields
    // `Never`, so `if c then raise E else value end` is the surviving
    // arm's type) and matches the typechecker's coercion decision.
    // Falling back to the then-branch tail alone previously typed the
    // result local `Void` whenever the then-arm ended in a diverging
    // control-flow expression, discarding the else-arm's value and
    // breaking every consumer of the if-expression's result (including
    // the async state-machine result plumbing for raising `async fun`).
    // Using Void here also previously discarded Ordering (and other)
    // values from compare-style if-expressions.
    const resultType: TypeId = this.ifExprResultType(expr);
    const resultLocal: LocalId = this.allocLocal(resultType);
    const joinBlockId: number = this.allocBlockId();
    // Lower the condition.
    const condOperand: Operand = this.lowerCondition(expr.condition);
    // then-block.
    const thenBlockId: number = this.allocBlockId();
    // else-block (or else-if chain).
    const elseBlockId: number = this.allocBlockId();
    this.branchCount += 1;
    this.pushInstr({
      kind: "Branch",
      cond: condOperand,
      then: makeBlockId(thenBlockId),
      else: makeBlockId(elseBlockId),
    });
    this.finishBlock();
    // Lower the then-body in thenBlock, capturing the trailing
    // expression's value into resultLocal (Aster if-expression
    // semantics: the if's value is the taken branch's trailing
    // expression value).
    this.currentBlockId = thenBlockId;
    this.currentInstrs = [];
    this.pushScope(null, null, null);
    this.bindTypeCheckNarrowing(expr.condition);
    this.lowerBlockTailIntoLocal(expr.thenBody, resultLocal);
    this.popScope();
    if (!this.isTerminated(this.currentInstrs)) {
      this.emitGoto(makeBlockId(joinBlockId));
    }
    this.finishBlock();
    // Lower else-if chain / else-body in elseBlock.
    this.currentBlockId = elseBlockId;
    this.currentInstrs = [];
    if (expr.elseIfs.length > 0) {
      const firstElseIf: ElseIf = expr.elseIfs[0]!;
      const nestedIf: Expr = {
        kind: "If",
        condition: firstElseIf.condition,
        thenBody: firstElseIf.thenBody,
        elseIfs: expr.elseIfs.slice(1),
        elseBody: expr.elseBody,
        span: firstElseIf.span,
      };
      // The false edge of an `is` check excludes its tested arm.  Keep
      // that narrowed sum binding while lowering an else-if chain so a
      // subsequent check sees only the remaining arms.
      this.pushScope(null, null, null);
      this.bindTypeCheckComplement(expr.condition);
      // The nested if-expression yields its own result local; assign it
      // into this if's resultLocal so the value propagates to the join.
      const nestedOperand: Operand = this.lowerExpr(nestedIf);
      this.hoistOperandToParentScope(nestedOperand);
      this.popScope();
      if (!this.isTerminated(this.currentInstrs)) {
        this.emitAssign(place(resultLocal), { kind: "Use", operand: nestedOperand });
        this.emitGoto(makeBlockId(joinBlockId));
      }
    } else if (expr.elseBody !== null) {
      this.pushScope(null, null, null);
      this.bindTypeCheckComplement(expr.condition);
      this.lowerBlockTailIntoLocal(expr.elseBody, resultLocal);
      this.popScope();
      if (!this.isTerminated(this.currentInstrs)) {
        this.emitGoto(makeBlockId(joinBlockId));
      }
    } else {
      // No else: the else-branch falls through to the join block with
      // a Void value.
      this.emitAssign(place(resultLocal), {
        kind: "Use",
        operand: this.makeConstOperand({ kind: "Null", type: this.interner.intern(voidType()) }),
      });
      this.emitGoto(makeBlockId(joinBlockId));
    }
    this.finishBlock();
    // Resume in the join block.
    this.currentBlockId = joinBlockId;
    this.currentInstrs = [];
    return { kind: "Use", place: place(resultLocal) };
  }

  /**
   * Infer the result type of an if-expression's result local.
   *
   * Prefers the Phase 7 typing facts recorded for the exact If node
   * (`TypedBody.exprTyping`), which unify Never-typed diverging arms
   * with the surviving arm's type (Spec §7.1). When no Phase 7 fact is
   * available (e.g. lowering of synthesized syntax outside a checked
   * body), falls back to the then-branch tail inference.
   *
   * @param expr - The If expression node.
   * @returns The result-local `TypeId`.
   */
  private ifExprResultType(expr: Extract<Expr, { kind: "If" }>): TypeId {
    const typed: TypeId | undefined = this.typedBody?.exprTyping.get(expr)?.typeId;
    if (typed !== undefined && this.interner.resolve(typed).kind !== "Error") {
      return typed;
    }
    return this.trailingBlockExprType(expr.thenBody);
  }

  /**
   * Infer the type of a block's trailing expression (or Void when the
   * block has no value-yielding tail).
   *
   * @param stmts - The block statements.
   * @returns The trailing expression's TypeId.
   */
  private trailingBlockExprType(stmts: readonly Stmt[]): TypeId {
    if (stmts.length === 0) {
      return this.interner.intern(voidType());
    }
    const last: Stmt = stmts[stmts.length - 1]!;
    if (last.kind === "Expr") {
      const lastExpr: Expr = last.expr;
      if (
        lastExpr.kind === "Return" ||
        lastExpr.kind === "Break" ||
        lastExpr.kind === "Continue" ||
        lastExpr.kind === "Raise" ||
        lastExpr.kind === "Panic"
      ) {
        return this.interner.intern(voidType());
      }
      return this.inferExprType(lastExpr);
    }
    return this.interner.intern(voidType());
  }

  /**
   * Lower a block's trailing expression into a destination local.
   *
   * Mirrors the function-body trailing-expression logic (§7.4): all
   * statements except the last are lowered in source order; the last
   * statement, when it is a bare non-control-flow expression, is lowered
   * as an expression and its operand is assigned to `resultLocal`. When
   * the block has no trailing expression (or the trailing statement is a
   * control-flow keyword), a `Null` (Void) value is assigned.
   *
   * Used by {@link lowerIfExpr} (and other expression-position block
   * constructs) to capture the branch's value into the if-expression's
   * result local, which is required for correct const-eval of
   * if-expressions whose value is consumed (e.g. `compute_fib`).
   *
   * @param stmts       - The block's statements.
   * @param resultLocal - The destination local for the trailing value.
   */
  private lowerBlockTailIntoLocal(stmts: readonly Stmt[], resultLocal: LocalId): void {
    const lastIdx: number = stmts.length - 1;
    for (let i: number = 0; i < stmts.length; i += 1) {
      const stmt: Stmt = stmts[i]!;
      const isLast: boolean = i === lastIdx;
      if (isLast && stmt.kind === "Expr") {
        const lastExpr: Expr = stmt.expr;
        const isControlFlow: boolean =
          lastExpr.kind === "Return" ||
          lastExpr.kind === "Break" ||
          lastExpr.kind === "Continue" ||
          lastExpr.kind === "Raise" ||
          lastExpr.kind === "Panic";
        if (!isControlFlow) {
          // Trailing non-control-flow expression: lower it and capture
          // its value into resultLocal (Aster block-tail semantics).
          const operand: Operand = this.lowerExpr(lastExpr);
          if (!this.isTerminated(this.currentInstrs)) {
            this.emitAssign(place(resultLocal), { kind: "Use", operand });
            // Ownership moved into resultLocal (outer scope); do not
            // Drop the trailing temporary when the block scope pops.
            this.removeLocalFromCurrentScopeDrops(operand);
          }
          return;
        }
        // Control-flow trailing expression (return/break/continue/raise/
        // panic): fall through to lower it as a statement for its
        // side effects (terminator emission). Do not assign to
        // resultLocal — control flow does not yield a value.
      }
      this.lowerStmt(stmt);
      if (this.isTerminated(this.currentInstrs)) {
        // The block is terminated (e.g. by a `break`/`return`); no
        // trailing value to capture.
        return;
      }
    }
    // No trailing expression was captured (empty block, or the last
    // statement is a non-expression): assign a Void value so resultLocal
    // is well-defined at the join.
    if (!this.isTerminated(this.currentInstrs)) {
      this.emitAssign(place(resultLocal), {
        kind: "Use",
        operand: this.makeConstOperand({ kind: "Null", type: this.interner.intern(voidType()) }),
      });
    }
  }

  /**
   * Lower a `Condition` (either an `Expr` or a `let`/`var` binding).
   *
   * Spec §7.1 / §18: `if let Pat = e then …` is a *pattern-match*
   * condition. The Branch must be driven by a Bool match-test (e.g.
   * `Maybe.is_some()`), never by the scrutinee value itself — a
   * `Maybe[T]` / enum / struct is not a C scalar and cannot appear in
   * `if (…)` (Master Plan §17.24).
   *
   * @param cond - The condition.
   * @returns The condition's Bool `Operand`.
   */
  private lowerCondition(cond: Condition): Operand {
    switch (cond.kind) {
      case "Expr":
        return this.lowerExpr(cond.expr);
      case "Let": {
        // Lower the scrutinee once into a local, bind the pattern
        // (payload names for the then-branch), then return a Bool
        // match predicate.
        const initType: TypeId =
          cond.typeAnn !== null
            ? this.resolveTypeNode(cond.typeAnn)
            : this.inferExprType(cond.init);
        const initOperandRaw: Operand = this.lowerExpr(cond.init, initType);
        const initOperand: Operand = this.autoBorrowIfNeeded(
          initOperandRaw,
          initType,
          cond.init.span,
        );
        const effectiveType: TypeId = this.refineLocalType(initOperand, initType);
        const scrutLocal: LocalId = this.allocLocal(effectiveType, cond.init.span);
        const localDecl: LocalDecl | undefined = this.locals[scrutLocal];
        if (localDecl !== undefined) {
          (localDecl as { mutable: boolean }).mutable = false;
        }
        if (cond.moveMode && initOperand.kind === "Use") {
          this.moveCount += 1;
          this.pushInstr({
            kind: "Move",
            dest: place(scrutLocal),
            src: initOperand.place,
          });
          this.removeLocalFromCurrentScopeDrops(initOperand);
        } else {
          this.emitAssign(place(scrutLocal), { kind: "Use", operand: initOperand });
          this.removeLocalFromCurrentScopeDrops(initOperand);
        }
        this.bindPattern(cond.pattern, scrutLocal, effectiveType);
        return this.lowerPatternMatchPredicate(cond.pattern, scrutLocal, effectiveType, cond.span);
      }
    }
  }

  /**
   * Build a Bool operand that is true iff {@link pattern} matches the
   * value in {@link scrutLocal}.
   *
   * This is the Operand-returning entry point used by `let`-pattern
   * conditions (Spec §7.1 / §18 `Condition`). It lowers the complete
   * pattern test via {@link lowerPatternTest} into fresh match / fail
   * blocks, materializes each outcome into a shared Bool local, and
   * joins. Every refutable pattern form is tested for real (Master
   * Plan §17.24: "Pattern matching is completely lowered to MIR
   * conditional branches and tag checks") — literal, range, tuple,
   * struct, enum-variant, and `Maybe` patterns all produce value-
   * driven tests; only irrefutable patterns (`_`, bindings) skip the
   * test entirely.
   *
   * @param pattern    - The pattern being tested.
   * @param scrutLocal - Local holding the scrutinee.
   * @param scrutType  - Type of the scrutinee.
   * @param span       - Diagnostic / synthetic span.
   * @returns A Bool-typed operand suitable for `Branch`.
   */
  private lowerPatternMatchPredicate(
    pattern: Pattern,
    scrutLocal: LocalId,
    scrutType: TypeId,
    span: SourceSpan,
  ): Operand {
    const boolType: TypeId = this.interner.intern(primType("Bool"));
    const resultLocal: LocalId = this.allocLocal(boolType, span);
    if (this.patternIsIrrefutable(pattern)) {
      this.emitAssign(place(resultLocal), {
        kind: "Use",
        operand: this.makeConstOperand({ kind: "Bool", value: true }),
      });
      return { kind: "Use", place: place(resultLocal) };
    }
    const matchBlockId: number = this.allocBlockId();
    const failBlockId: number = this.allocBlockId();
    const joinBlockId: number = this.allocBlockId();
    this.lowerPatternTest(
      pattern,
      { kind: "Use", place: place(scrutLocal) },
      scrutType,
      makeBlockId(matchBlockId),
      makeBlockId(failBlockId),
      span,
    );
    // {@link lowerPatternTest} landed in the match continuation with
    // the block unterminated — store the `true` outcome and join.
    this.emitAssign(place(resultLocal), {
      kind: "Use",
      operand: this.makeConstOperand({ kind: "Bool", value: true }),
    });
    this.emitGoto(makeBlockId(joinBlockId));
    this.finishBlock();
    // Fail continuation: store `false` and join.
    this.currentBlockId = failBlockId;
    this.currentInstrs = [];
    this.emitAssign(place(resultLocal), {
      kind: "Use",
      operand: this.makeConstOperand({ kind: "Bool", value: false }),
    });
    this.emitGoto(makeBlockId(joinBlockId));
    this.finishBlock();
    this.currentBlockId = joinBlockId;
    this.currentInstrs = [];
    return { kind: "Use", place: place(resultLocal) };
  }

  /**
   * Determine whether a pattern can ever fail to match.
   *
   * Irrefutable patterns (`_` wildcards and identifier bindings, plus
   * the parser's `ErrorPattern` recovery form — the build has already
   * failed with a diagnostic when one reaches lowering) match every
   * value of the scrutinee type and need no test. Composite patterns
   * are irrefutable only when every refutable leaf is irrefutable.
   *
   * @param pat - The pattern to inspect.
   * @returns `true` when the pattern matches every value.
   */
  private patternIsIrrefutable(pat: Pattern): boolean {
    switch (pat.kind) {
      case "Wildcard":
      case "Ident":
      case "ErrorPattern":
        return true;
      case "Tuple":
        return pat.elems.every((e) => this.patternIsIrrefutable(e));
      case "Struct":
        return pat.fields.every((f) => f.pattern === null || this.patternIsIrrefutable(f.pattern));
      case "Enum":
        // The variant tag itself is a test: an enum pattern is always
        // refutable regardless of its payload patterns.
        return false;
      case "Literal":
      case "Range":
      case "Unquote":
        return false;
    }
  }

  /**
   * Emit the complete MIR test for {@link pat} against the value at
   * {@link baseOperand}, branching to {@link onMatch} / {@link onFail}.
   *
   * Master Plan §17.24 requires pattern matching to be *completely*
   * lowered to MIR conditional branches and tag checks — every
   * refutable pattern form must drive control flow by comparing real
   * values, never by assuming a match. Supported pattern forms:
   *
   * - `Wildcard` / `Ident` — irrefutable; no test (control simply
   *   continues toward the match continuation).
   * - `Literal` — scalar literals compare via `BinOp Eq`;
   *   `Text` / `Bytes` literals compare structurally (Spec §7.9 /
   *   Master Plan §17.24 memcmp semantics): the length must equal and
   *   every byte must equal, evaluated only after the length gate so
   *   the per-byte reads are always in bounds.
   * - `Range` — `start <= scrut` AND `scrut (<| <=) finish`.
   * - `Tuple` — element-wise sub-tests chained so each is evaluated
   *   only when the previous element matched.
   * - `Struct` — named-field sub-tests chained likewise; when the
   *   scrutinee is an enum, the variant tag gates the payload field
   *   tests.
   * - `Enum` — `Discriminant` tag equality (Master Plan §17.24),
   *   followed by payload sub-tests on the `Downcast` payload when
   *   refutable (`Maybe` niche/tag layouts follow the codegen layout
   *   exactly).
   * - `Unquote` — an unexpanded pattern unquote is an internal
   *   compiler error (Phase 6 must have expanded it); a fatal
   *   diagnostic is recorded and the arm fails.
   *
   * Contract: the current block always ends terminated, and
   * {@link onMatch} becomes the current block with a fresh instruction
   * list ("landing"). Irrefutable patterns emit a plain `Goto` to the
   * match continuation (folded by the emitter when redundant).
   *
   * @param pat        - The pattern to test.
   * @param baseOperand - Operand holding the value being matched.
   * @param baseType   - Type of that value.
   * @param onMatch    - Block to branch to when the pattern matches.
   * @param onFail     - Block to branch to when it does not.
   * @param span       - Diagnostic / synthetic span.
   */
  private lowerPatternTest(
    pat: Pattern,
    baseOperand: Operand,
    baseType: TypeId,
    onMatch: BlockId,
    onFail: BlockId,
    span: SourceSpan,
  ): void {
    if (this.patternIsIrrefutable(pat)) {
      this.emitGoto(onMatch);
      this.finishBlock();
      this.currentBlockId = onMatch;
      this.currentInstrs = [];
      return;
    }
    switch (pat.kind) {
      case "Wildcard":
      case "Ident":
      case "ErrorPattern":
        // Irrefutable (handled above); kept for switch exhaustiveness.
        this.emitGoto(onMatch);
        this.finishBlock();
        this.currentBlockId = onMatch;
        this.currentInstrs = [];
        return;
      case "Literal":
        this.lowerLiteralPatternTest(pat, baseOperand, baseType, onMatch, onFail, span);
        return;
      case "Range":
        this.lowerRangePatternTest(pat, baseOperand, baseType, onMatch, onFail, span);
        return;
      case "Tuple":
        this.lowerTuplePatternTest(pat, baseOperand, baseType, onMatch, onFail, span);
        return;
      case "Struct":
        this.lowerStructPatternTest(pat, baseOperand, baseType, onMatch, onFail, span);
        return;
      case "Enum":
        this.lowerEnumPatternTest(pat, baseOperand, baseType, onMatch, onFail, span);
        return;
      case "Unquote":
        // An unexpanded `#{…}` pattern unquote must never reach MIR
        // lowering: Phase 6 quote expansion replaces it inside quoted
        // bodies, and ordinary code cannot contain one (Spec §12.4).
        this.diagnostics.push({
          code: "E0400",
          message:
            "internal compiler error: unexpanded Unquote pattern reached MIR lowering (Phase 6 expansion invariant violated)",
          span,
          trace: "Fatal MIR lowering error: Unquote pattern in match position after Phase 6",
        });
        this.branchCount += 1;
        this.pushInstr({
          kind: "Branch",
          cond: this.makeConstOperand({ kind: "Bool", value: false }),
          then: onMatch,
          else: onFail,
          span,
        });
        this.finishBlock();
        this.currentBlockId = onMatch;
        this.currentInstrs = [];
        return;
    }
  }

  /**
   * Emit a scalar BinOp comparison into a fresh Bool local.
   *
   * @param op      - The comparison / logical operator.
   * @param lhs     - Left operand.
   * @param rhs     - Right operand.
   * @param span    - Diagnostic / synthetic span.
   * @returns The Bool local holding the result.
   */
  private emitBoolBinOp(op: BinaryOp, lhs: Operand, rhs: Operand, span: SourceSpan): LocalId {
    const boolType: TypeId = this.interner.intern(primType("Bool"));
    const resultLocal: LocalId = this.allocLocal(boolType, span);
    this.emitAssign(place(resultLocal), {
      kind: "BinOp",
      op,
      lhs,
      rhs,
      type: boolType,
    });
    return resultLocal;
  }

  /**
   * Materialize a non-place operand into a fresh local so projection
   * chains (field / index) can be built on top of it.
   *
   * @param operand - The operand to materialize.
   * @param typeId  - The operand's type.
   * @param span    - Diagnostic / synthetic span.
   * @returns A `Place` that evaluates to the operand's value.
   */
  private materializePatternBase(operand: Operand, typeId: TypeId, span: SourceSpan): Place {
    if (operand.kind === "Use") {
      return operand.place;
    }
    const tempLocal: LocalId = this.allocLocal(typeId, span);
    this.emitAssign(place(tempLocal), { kind: "Use", operand });
    return place(tempLocal);
  }

  /**
   * Strip `Ref` / `Ptr` layers from a TypeRepr, collecting the `Deref`
   * projections needed to reach the underlying composite value.
   *
   * @param typeId      - The type to strip.
   * @param projections - The projection list to prepend `Deref`s to.
   * @returns The stripped inner TypeRepr.
   */
  private stripRefsForPattern(typeId: TypeId, projections: Projection[]): TypeRepr {
    let repr: TypeRepr = this.interner.resolve(typeId);
    while (repr.kind === "Ref" || repr.kind === "Ptr") {
      projections.push({ kind: "Deref" });
      repr = this.interner.resolve(repr.inner);
    }
    return repr;
  }

  /**
   * Test a `Literal` pattern (Spec §7.2 / Master Plan §17.24).
   *
   * `Text` / `Bytes` literals use the Spec §7.9 structural value
   * equality: length equality followed by per-byte equality. The
   * per-byte reads are gated behind the length check so they are
   * always within the scrutinee's storage. All other literals compare
   * as scalars via `BinOp Eq`.
   *
   * @param pat        - The literal pattern.
   * @param baseOperand - Operand holding the scrutinee value.
   * @param baseType   - Scrutinee type.
   * @param onMatch    - Match continuation block.
   * @param onFail     - Fail continuation block.
   * @param span       - Diagnostic / synthetic span.
   */
  private lowerLiteralPatternTest(
    pat: Extract<Pattern, { readonly kind: "Literal" }>,
    baseOperand: Operand,
    baseType: TypeId,
    onMatch: BlockId,
    onFail: BlockId,
    span: SourceSpan,
  ): void {
    // Fat-pointer literal patterns: `Text` (`"…"`) and `Bytes`
    // (`b"…"`) compare structurally per Spec §7.9 / §4.1.
    if (pat.value.kind === "StringLit" || pat.value.kind === "ByteLit") {
      const bytes: Uint8Array =
        pat.value.kind === "StringLit" ? patternUtf8Encode(pat.value.value) : pat.value.value;
      const baseRepr = this.stripRefsForPattern(baseType, []);
      const isFatPointer =
        baseRepr.kind === "Span" ||
        (baseRepr.kind === "Opaque" &&
          isTextOrBytesOpaqueRepr(baseRepr, this.signatureChecker.defTableRef));
      if (!isFatPointer) {
        // The typechecker accepted a string/bytes literal pattern only
        // against a fat-pointer scrutinee; anything else is an
        // upstream invariant violation.
        this.diagnostics.push({
          code: "E0400",
          message: `internal compiler error: ${pat.value.kind === "StringLit" ? "string" : "bytes"} literal pattern against non fat-pointer scrutinee type`,
          span,
          trace: "Fatal MIR lowering error: literal pattern scrutinee is not Text/Bytes/Span",
        });
        this.branchCount += 1;
        this.pushInstr({
          kind: "Branch",
          cond: this.makeConstOperand({ kind: "Bool", value: false }),
          then: onMatch,
          else: onFail,
          span,
        });
        this.finishBlock();
        this.currentBlockId = onMatch;
        this.currentInstrs = [];
        return;
      }
      const basePlace: Place = this.materializePatternBase(baseOperand, baseType, span);
      const usizeType: TypeId = this.interner.intern(primType("Usize"));
      // Gate 1: scrutinee length must equal the literal's byte length.
      const scrutLenLocal: LocalId = this.allocLocal(usizeType, span);
      this.emitAssign(place(scrutLenLocal), {
        kind: "Use",
        operand: {
          kind: "Use",
          place: {
            local: basePlace.local,
            projections: [...basePlace.projections, { kind: "Field", index: 1 }],
          },
        },
      });
      const lenEqLocal: LocalId = this.emitBoolBinOp(
        "Eq",
        { kind: "Use", place: place(scrutLenLocal) },
        this.makeConstOperand({ kind: "Int", value: BigInt(bytes.length), type: usizeType }),
        span,
      );
      const bytesBlockId: number = this.allocBlockId();
      this.branchCount += 1;
      this.pushInstr({
        kind: "Branch",
        cond: { kind: "Use", place: place(lenEqLocal) },
        then: makeBlockId(bytesBlockId),
        else: onFail,
        span,
      });
      this.finishBlock();
      // Gate 2 (only reachable when lengths match): every byte equal.
      this.currentBlockId = bytesBlockId;
      this.currentInstrs = [];
      const u8Type: TypeId = this.interner.intern(primType("U8"));
      let accLocal: LocalId | null = bytes.length === 0 ? lenEqLocal : null;
      for (let i: number = 0; i < bytes.length; i++) {
        const bytePlace: Place = {
          local: basePlace.local,
          projections: [
            ...basePlace.projections,
            { kind: "Field", index: 0 },
            {
              kind: "Index",
              offset: this.makeConstOperand({
                kind: "Int",
                value: BigInt(i),
                type: usizeType,
              }),
            },
          ],
        };
        const byteLocal: LocalId = this.allocLocal(u8Type, span);
        this.emitAssign(place(byteLocal), {
          kind: "Use",
          operand: { kind: "Use", place: bytePlace },
        });
        const eqLocal: LocalId = this.emitBoolBinOp(
          "Eq",
          { kind: "Use", place: place(byteLocal) },
          this.makeConstOperand({ kind: "Int", value: BigInt(bytes[i]!), type: u8Type }),
          span,
        );
        if (accLocal === null) {
          accLocal = eqLocal;
        } else {
          accLocal = this.emitBoolBinOp(
            "And",
            { kind: "Use", place: place(accLocal) },
            { kind: "Use", place: place(eqLocal) },
            span,
          );
        }
      }
      // When the literal is the empty string, the length gate is the
      // entire test — branch on it directly (no byte comparisons).
      const finalCond: Operand = accLocal
        ? { kind: "Use", place: place(accLocal) }
        : { kind: "Use", place: place(lenEqLocal) };
      this.branchCount += 1;
      this.pushInstr({
        kind: "Branch",
        cond: finalCond,
        then: onMatch,
        else: onFail,
        span,
      });
      this.finishBlock();
      this.currentBlockId = onMatch;
      this.currentInstrs = [];
      return;
    }
    // Scalar literal patterns: compare the scrutinee against the
    // lowered literal with `BinOp Eq` (the expected type steers
    // integer/float literal typing to the scrutinee's type).
    const litOperand: Operand = this.lowerExpr(pat.value, baseType);
    const eqLocal: LocalId = this.emitBoolBinOp("Eq", baseOperand, litOperand, span);
    this.branchCount += 1;
    this.pushInstr({
      kind: "Branch",
      cond: { kind: "Use", place: place(eqLocal) },
      then: onMatch,
      else: onFail,
      span,
    });
    this.finishBlock();
    this.currentBlockId = onMatch;
    this.currentInstrs = [];
  }

  /**
   * Test a `Range` pattern: `start <= scrut` and
   * `scrut (<| <=) finish` (Spec §7.2 range coverage).
   *
   * @param pat        - The range pattern.
   * @param baseOperand - Operand holding the scrutinee value.
   * @param baseType   - Scrutinee type (steers endpoint typing).
   * @param onMatch    - Match continuation block.
   * @param onFail     - Fail continuation block.
   * @param span       - Diagnostic / synthetic span.
   */
  private lowerRangePatternTest(
    pat: Extract<Pattern, { readonly kind: "Range" }>,
    baseOperand: Operand,
    baseType: TypeId,
    onMatch: BlockId,
    onFail: BlockId,
    span: SourceSpan,
  ): void {
    const startOperand: Operand = this.lowerExpr(pat.start, baseType);
    const finishOperand: Operand = this.lowerExpr(pat.finish, baseType);
    const geLocal: LocalId = this.emitBoolBinOp("Ge", baseOperand, startOperand, span);
    const boundLocal: LocalId = this.emitBoolBinOp(
      pat.inclusive ? "Le" : "Lt",
      baseOperand,
      finishOperand,
      span,
    );
    const condLocal: LocalId = this.emitBoolBinOp(
      "And",
      { kind: "Use", place: place(geLocal) },
      { kind: "Use", place: place(boundLocal) },
      span,
    );
    this.branchCount += 1;
    this.pushInstr({
      kind: "Branch",
      cond: { kind: "Use", place: place(condLocal) },
      then: onMatch,
      else: onFail,
      span,
    });
    this.finishBlock();
    this.currentBlockId = onMatch;
    this.currentInstrs = [];
  }

  /**
   * Test a `Tuple` pattern element-by-element (Spec §7.2 structural
   * destructuring). Refutable element sub-tests are chained so each
   * evaluates only when all previous elements matched; irrefutable
   * elements contribute no test.
   *
   * @param pat        - The tuple pattern.
   * @param baseOperand - Operand holding the scrutinee value.
   * @param baseType   - Scrutinee type.
   * @param onMatch    - Match continuation block.
   * @param onFail     - Fail continuation block.
   * @param span       - Diagnostic / synthetic span.
   */
  private lowerTuplePatternTest(
    pat: Extract<Pattern, { readonly kind: "Tuple" }>,
    baseOperand: Operand,
    baseType: TypeId,
    onMatch: BlockId,
    onFail: BlockId,
    span: SourceSpan,
  ): void {
    const projections: Projection[] = [];
    const repr: TypeRepr = this.stripRefsForPattern(baseType, projections);
    if (repr.kind !== "Tuple") {
      // The typechecker only accepts tuple patterns against tuple
      // scrutinees; anything else is an upstream invariant violation.
      this.pushPatternShapeIce("tuple pattern against non-tuple scrutinee", span, onMatch, onFail);
      return;
    }
    const basePlace: Place = this.materializePatternBase(baseOperand, baseType, span);
    // Chain refutable elements: element i's match continuation is the
    // block that tests the next refutable element (or {@link onMatch}).
    const refutableIdxs: number[] = [];
    for (let i: number = 0; i < pat.elems.length; i++) {
      if (!this.patternIsIrrefutable(pat.elems[i]!)) {
        refutableIdxs.push(i);
      }
    }
    const chain: { readonly blockId: number; readonly elemIdx: number }[] = [];
    for (let k: number = refutableIdxs.length - 1; k >= 0; k--) {
      const blockId: number = this.allocBlockId();
      chain.unshift({ blockId, elemIdx: refutableIdxs[k]! });
    }
    if (chain.length === 0) {
      // Unreachable when called through {@link lowerPatternTest} (the
      // top-level irrefutability check subsumes it); kept contract-safe.
      this.emitGoto(onMatch);
      this.finishBlock();
      this.currentBlockId = onMatch;
      this.currentInstrs = [];
      return;
    }
    this.emitGoto(makeBlockId(chain[0]!.blockId));
    this.finishBlock();
    for (let c: number = 0; c < chain.length; c++) {
      const entry = chain[c]!;
      this.currentBlockId = entry.blockId;
      this.currentInstrs = [];
      const elemIdx: number = entry.elemIdx;
      const elemType: TypeId = repr.elems[elemIdx] ?? this.interner.intern(errorType());
      const elemPlace: Place = {
        local: basePlace.local,
        projections: [...basePlace.projections, { kind: "Field", index: elemIdx }],
      };
      const elemOperand: Operand = { kind: "Use", place: elemPlace };
      this.lowerPatternTest(
        pat.elems[elemIdx]!,
        elemOperand,
        elemType,
        c + 1 < chain.length ? makeBlockId(chain[c + 1]!.blockId) : onMatch,
        onFail,
        span,
      );
    }
  }

  /**
   * Test a `Struct` pattern (Spec §7.2 `case Point { x, .. }`).
   *
   * Named-field sub-tests are chained so each evaluates only when the
   * previous fields matched. When the scrutinee is an enum, the
   * variant named by the pattern path gates the payload field tests,
   * which resolve against the variant payload's own field list.
   *
   * @param pat        - The struct pattern.
   * @param baseOperand - Operand holding the scrutinee value.
   * @param baseType   - Scrutinee type.
   * @param onMatch    - Match continuation block.
   * @param onFail     - Fail continuation block.
   * @param span       - Diagnostic / synthetic span.
   */
  private lowerStructPatternTest(
    pat: Extract<Pattern, { readonly kind: "Struct" }>,
    baseOperand: Operand,
    baseType: TypeId,
    onMatch: BlockId,
    onFail: BlockId,
    span: SourceSpan,
  ): void {
    const projections: Projection[] = [];
    const repr: TypeRepr = this.stripRefsForPattern(baseType, projections);
    // Enum scrutinee: `Variant { field, .. }` — tag test first, then
    // payload field tests on the Downcast payload.
    if (repr.kind === "Enum") {
      const variantName: string =
        pat.path !== null && pat.path.segments.length > 0
          ? pat.path.segments[pat.path.segments.length - 1]!.name
          : "";
      const sig: Signature = this.signatureChecker.signatureOf(repr.defId);
      const variantIdx: number = sig.fields.findIndex((fi) => fi.name === variantName);
      if (variantIdx < 0) {
        this.pushPatternShapeIce(
          `struct pattern names unknown variant "${variantName}"`,
          span,
          onMatch,
          onFail,
        );
        return;
      }
      // When no named field carries a refutable sub-pattern, the tag
      // test branches directly to the continuation (no empty
      // intermediate block).
      const hasRefutableField: boolean = pat.fields.some(
        (pf) => pf.pattern !== null && !this.patternIsIrrefutable(pf.pattern),
      );
      if (!hasRefutableField) {
        this.emitEnumTagTest(baseOperand, baseType, variantIdx, onMatch, onFail, span);
        return;
      }
      const tagMatchBlockId: number = this.allocBlockId();
      this.emitEnumTagTest(
        baseOperand,
        baseType,
        variantIdx,
        makeBlockId(tagMatchBlockId),
        onFail,
        span,
      );
      // Landed in tagMatchBlockId: materialize the variant payload and
      // chain the named-field sub-tests against it.
      let payloadTy: TypeRepr = sig.fields[variantIdx]!.ty;
      if (repr.args.length > 0 && sig.genericParams.length > 0) {
        payloadTy = this.signatureChecker.substituteTypeVars(
          payloadTy,
          sig.genericParams,
          repr.args,
        );
      }
      const basePlace: Place = this.materializePatternBase(baseOperand, baseType, span);
      const downcastProjections: Projection[] = [...basePlace.projections, ...projections];
      downcastProjections.push({ kind: "Downcast", variantIndex: variantIdx });
      const payloadOperand: Operand = {
        kind: "Use",
        place: { local: basePlace.local, projections: downcastProjections },
      };
      this.lowerStructPatternFields(pat, payloadOperand, payloadTy, onMatch, onFail, span);
      return;
    }
    const basePlace: Place = this.materializePatternBase(baseOperand, baseType, span);
    const payloadOperand: Operand = { kind: "Use", place: basePlace };
    this.lowerStructPatternFields(pat, payloadOperand, repr, onMatch, onFail, span);
  }

  /**
   * Emit the named-field sub-tests of a `Struct` pattern against a
   * value of composite type {@link repr}, chaining refutable fields.
   *
   * @param pat        - The struct pattern.
   * @param payloadOperand - Operand holding the composite value.
   * @param repr       - The composite value's TypeRepr.
   * @param onMatch    - Match continuation block.
   * @param onFail     - Fail continuation block.
   * @param span       - Diagnostic / synthetic span.
   */
  private lowerStructPatternFields(
    pat: Extract<Pattern, { readonly kind: "Struct" }>,
    payloadOperand: Operand,
    repr: TypeRepr,
    onMatch: BlockId,
    onFail: BlockId,
    span: SourceSpan,
  ): void {
    // Resolve (fieldName → {index, type}) for the composite value.
    const fieldIndexByName: Map<string, { readonly index: number; readonly ty: TypeId }> =
      new Map();
    if (repr.kind === "StructRecord") {
      const sortedNames: string[] = this.sortedStructRecordFieldNames(repr.fields);
      for (let i: number = 0; i < sortedNames.length; i++) {
        const name: string = sortedNames[i]!;
        const ty: TypeId | undefined = repr.fields.get(name);
        if (ty !== undefined) {
          fieldIndexByName.set(name, { index: i, ty });
        }
      }
    } else if (
      repr.kind === "Struct" ||
      repr.kind === "Union" ||
      (repr.kind === "Opaque" && !isTextOrBytesOpaqueRepr(repr, this.signatureChecker.defTableRef))
    ) {
      const sig: Signature = this.signatureChecker.signatureOf(repr.defId);
      for (let i: number = 0; i < sig.fields.length; i++) {
        fieldIndexByName.set(sig.fields[i]!.name, {
          index: i,
          ty: this.interner.intern(sig.fields[i]!.ty),
        });
      }
    } else {
      this.pushPatternShapeIce(
        "struct pattern against non-struct scrutinee",
        span,
        onMatch,
        onFail,
      );
      return;
    }
    const refutableFields: { readonly name: string; readonly pattern: Pattern }[] = [];
    for (const pf of pat.fields) {
      if (pf.pattern === null || this.patternIsIrrefutable(pf.pattern)) {
        continue;
      }
      const fieldName: string = pf.name.kind === "Name" ? pf.name.name : "_";
      refutableFields.push({ name: fieldName, pattern: pf.pattern });
    }
    if (refutableFields.length === 0) {
      // Unreachable when called through {@link lowerPatternTest} (the
      // callers pre-check for refutable fields); kept contract-safe.
      this.emitGoto(onMatch);
      this.finishBlock();
      this.currentBlockId = onMatch;
      this.currentInstrs = [];
      return;
    }
    const chain: {
      readonly blockId: number;
      readonly index: number;
      readonly ty: TypeId;
      readonly pattern: Pattern;
    }[] = [];
    for (let k: number = refutableFields.length - 1; k >= 0; k--) {
      const field = refutableFields[k]!;
      const fieldInfo = fieldIndexByName.get(field.name);
      if (fieldInfo === undefined) {
        this.pushPatternShapeIce(
          `struct pattern names unknown field "${field.name}"`,
          span,
          onMatch,
          onFail,
        );
        return;
      }
      const blockId: number = this.allocBlockId();
      chain.unshift({
        blockId,
        index: fieldInfo.index,
        ty: fieldInfo.ty,
        pattern: field.pattern,
      });
    }
    // The value being projected: materialize non-place operands.
    const basePlace: Place = this.materializePatternBase(
      payloadOperand,
      this.interner.intern(repr),
      span,
    );
    this.emitGoto(makeBlockId(chain[0]!.blockId));
    this.finishBlock();
    for (let c: number = 0; c < chain.length; c++) {
      const entry = chain[c]!;
      this.currentBlockId = entry.blockId;
      this.currentInstrs = [];
      const fieldPlace: Place = {
        local: basePlace.local,
        projections: [...basePlace.projections, { kind: "Field", index: entry.index }],
      };
      this.lowerPatternTest(
        entry.pattern,
        { kind: "Use", place: fieldPlace },
        entry.ty,
        c + 1 < chain.length ? makeBlockId(chain[c + 1]!.blockId) : onMatch,
        onFail,
        span,
      );
    }
  }

  /**
   * Test an `Enum` / `Maybe` variant pattern (Master Plan §17.24).
   *
   * The variant tag is tested via `Discriminant`; refutable payload
   * sub-patterns are then tested against the `Downcast` payload (or
   * the `Maybe` payload field, niche-aware), chained so each payload
   * test evaluates only when the tag and prior payload tests matched.
   *
   * @param pat        - The enum pattern.
   * @param baseOperand - Operand holding the scrutinee value.
   * @param baseType   - Scrutinee type.
   * @param onMatch    - Match continuation block.
   * @param onFail     - Fail continuation block.
   * @param span       - Diagnostic / synthetic span.
   */
  private lowerEnumPatternTest(
    pat: Extract<Pattern, { readonly kind: "Enum" }>,
    baseOperand: Operand,
    baseType: TypeId,
    onMatch: BlockId,
    onFail: BlockId,
    span: SourceSpan,
  ): void {
    const projections: Projection[] = [];
    const repr: TypeRepr = this.stripRefsForPattern(baseType, projections);
    const variantName: string =
      pat.path.segments.length > 0 ? pat.path.segments[pat.path.segments.length - 1]!.name : "";
    if (repr.kind === "Maybe") {
      // Always use Discriminant (Master Plan §17.24). Codegen lowers
      // niche Maybe layouts to `(_ptr != NULL)` and tagged layouts to
      // `._tag`, so MIR must not recurse through `is_some()`.
      const expectedTag: number = variantName === "none" ? 0 : 1;
      // Test the payload sub-pattern only when it is refutable; when it
      // is not, the tag test branches directly to the continuation so
      // no empty intermediate block is created.
      const payloadNeedsTest: boolean =
        pat.payload.length > 0 && !this.patternIsIrrefutable(pat.payload[0]!);
      if (!payloadNeedsTest) {
        this.emitEnumTagTest(baseOperand, baseType, expectedTag, onMatch, onFail, span);
        return;
      }
      const tagMatchBlockId: number = this.allocBlockId();
      this.emitEnumTagTest(
        baseOperand,
        baseType,
        expectedTag,
        makeBlockId(tagMatchBlockId),
        onFail,
        span,
      );
      // Landed in tagMatchBlockId. Test the payload sub-pattern
      // against the Maybe payload field (field 1 = `_data` for
      // non-niche payloads; field 0 = `_ptr` for pointer niches).
      const innerType: TypeId = repr.inner;
      const payloadRepr: TypeRepr = this.interner.resolve(innerType);
      // Niche detection must cover TypeVar/Error (codegen lays them
      // out as `void*`, which triggers Maybe niche optimization).
      const niche: boolean =
        payloadRepr.kind === "Ptr" ||
        payloadRepr.kind === "Ref" ||
        payloadRepr.kind === "Error" ||
        payloadRepr.kind === "TypeVar";
      const payloadFieldIndex: number = niche ? 0 : 1;
      const basePlace: Place = this.materializePatternBase(baseOperand, baseType, span);
      const payloadOperand: Operand = {
        kind: "Use",
        place: {
          local: basePlace.local,
          projections: [
            ...basePlace.projections,
            ...projections,
            { kind: "Field", index: payloadFieldIndex },
          ],
        },
      };
      this.lowerPatternTest(pat.payload[0]!, payloadOperand, innerType, onMatch, onFail, span);
      return;
    }
    if (repr.kind !== "Enum") {
      this.pushPatternShapeIce(
        "enum variant pattern against non-enum scrutinee",
        span,
        onMatch,
        onFail,
      );
      return;
    }
    const sig: Signature = this.signatureChecker.signatureOf(repr.defId);
    const variantIdx: number = sig.fields.findIndex((fi) => fi.name === variantName);
    if (variantIdx < 0) {
      this.pushPatternShapeIce(
        `enum pattern names unknown variant "${variantName}"`,
        span,
        onMatch,
        onFail,
      );
      return;
    }
    // Chain refutable payload sub-tests on the Downcast payload,
    // mirroring bindEnumVariantPayload's shapes. When every payload
    // pattern is irrefutable, the tag test branches directly to the
    // continuation so no empty intermediate block is created.
    const refutablePayload: number[] = [];
    for (let i: number = 0; i < pat.payload.length; i++) {
      if (!this.patternIsIrrefutable(pat.payload[i]!)) {
        refutablePayload.push(i);
      }
    }
    if (refutablePayload.length === 0) {
      this.emitEnumTagTest(baseOperand, baseType, variantIdx, onMatch, onFail, span);
      return;
    }
    const tagMatchBlockId: number = this.allocBlockId();
    this.emitEnumTagTest(
      baseOperand,
      baseType,
      variantIdx,
      makeBlockId(tagMatchBlockId),
      onFail,
      span,
    );
    // Landed in tagMatchBlockId.
    let payloadTy: TypeRepr = sig.fields[variantIdx]!.ty;
    if (repr.args.length > 0 && sig.genericParams.length > 0) {
      payloadTy = this.signatureChecker.substituteTypeVars(payloadTy, sig.genericParams, repr.args);
    }
    if (payloadTy.kind === "Void") {
      this.pushPatternShapeIce(
        "enum pattern has payload patterns for a Void variant payload",
        span,
        onMatch,
        onFail,
      );
      return;
    }
    const basePlace: Place = this.materializePatternBase(baseOperand, baseType, span);
    const downcastProjections: Projection[] = [...basePlace.projections, ...projections];
    downcastProjections.push({ kind: "Downcast", variantIndex: variantIdx });
    const payloadOperand: Operand = {
      kind: "Use",
      place: { local: basePlace.local, projections: downcastProjections },
    };
    if (payloadTy.kind === "Tuple") {
      // Multi-payload variant: each payload pattern projects one tuple
      // element of the Downcast payload.
      const tupleTypeId: TypeId = this.interner.intern(payloadTy);
      const tuplePlace: Place = this.materializePatternBase(payloadOperand, tupleTypeId, span);
      const chain: { readonly blockId: number; readonly payloadIdx: number }[] = [];
      for (let k: number = refutablePayload.length - 1; k >= 0; k--) {
        const blockId: number = this.allocBlockId();
        chain.unshift({ blockId, payloadIdx: refutablePayload[k]! });
      }
      this.emitGoto(makeBlockId(chain[0]!.blockId));
      this.finishBlock();
      for (let c: number = 0; c < chain.length; c++) {
        const entry = chain[c]!;
        this.currentBlockId = entry.blockId;
        this.currentInstrs = [];
        const elemType: TypeId =
          payloadTy.elems[entry.payloadIdx] ?? this.interner.intern(errorType());
        const elemPlace: Place = {
          local: tuplePlace.local,
          projections: [...tuplePlace.projections, { kind: "Field", index: entry.payloadIdx }],
        };
        this.lowerPatternTest(
          pat.payload[entry.payloadIdx]!,
          { kind: "Use", place: elemPlace },
          elemType,
          c + 1 < chain.length ? makeBlockId(chain[c + 1]!.blockId) : onMatch,
          onFail,
          span,
        );
      }
      return;
    }
    // Single-payload variant (or StructRecord payloads projected
    // positionally, mirroring bindEnumVariantPayload).
    const payloadTypeId: TypeId = this.interner.intern(payloadTy);
    if (payloadTy.kind === "StructRecord" && pat.payload.length > 1) {
      // Positional projection over sorted field names (mirrors
      // bindEnumVariantPayload's field-name ordering).
      const fieldNames: string[] = this.sortedStructRecordFieldNames(payloadTy.fields);
      const payloadPlace: Place = this.materializePatternBase(payloadOperand, payloadTypeId, span);
      const chain: { readonly blockId: number; readonly payloadIdx: number }[] = [];
      for (let k: number = refutablePayload.length - 1; k >= 0; k--) {
        const payloadIdx: number = refutablePayload[k]!;
        if (payloadIdx >= fieldNames.length) {
          this.pushPatternShapeIce(
            "enum pattern payload index exceeds the variant's StructRecord payload",
            span,
            onMatch,
            onFail,
          );
          return;
        }
        const blockId: number = this.allocBlockId();
        chain.unshift({ blockId, payloadIdx });
      }
      this.emitGoto(makeBlockId(chain[0]!.blockId));
      this.finishBlock();
      for (let c: number = 0; c < chain.length; c++) {
        const entry = chain[c]!;
        this.currentBlockId = entry.blockId;
        this.currentInstrs = [];
        const fieldName: string = fieldNames[entry.payloadIdx]!;
        const fieldType: TypeId | undefined = payloadTy.fields.get(fieldName);
        const fieldPlace: Place = {
          local: payloadPlace.local,
          projections: [...payloadPlace.projections, { kind: "Field", index: entry.payloadIdx }],
        };
        this.lowerPatternTest(
          pat.payload[entry.payloadIdx]!,
          { kind: "Use", place: fieldPlace },
          fieldType ?? this.interner.intern(errorType()),
          c + 1 < chain.length ? makeBlockId(chain[c + 1]!.blockId) : onMatch,
          onFail,
          span,
        );
      }
      return;
    }
    if (pat.payload.length === 1) {
      this.lowerPatternTest(pat.payload[0]!, payloadOperand, payloadTypeId, onMatch, onFail, span);
      return;
    }
    this.pushPatternShapeIce(
      "enum pattern payload count does not fit any known variant payload shape",
      span,
      onMatch,
      onFail,
    );
  }

  /**
   * Emit a `Discriminant`-based variant tag test (Master Plan
   * §17.24): `Discriminant(scrut) == expectedTag` branches to
   * {@link onMatch} / {@link onFail}.
   *
   * @param baseOperand - Operand holding the scrutinee value.
   * @param baseType    - Scrutinee type.
   * @param expectedTag - The variant tag index to compare against.
   * @param onMatch     - Match continuation block.
   * @param onFail      - Fail continuation block.
   * @param span        - Diagnostic / synthetic span.
   */
  private emitEnumTagTest(
    baseOperand: Operand,
    baseType: TypeId,
    expectedTag: number,
    onMatch: BlockId,
    onFail: BlockId,
    span: SourceSpan,
  ): void {
    const boolType: TypeId = this.interner.intern(primType("Bool"));
    const tagType: TypeId = this.interner.intern(primType("U8"));
    const scrutPlace: Place = this.materializePatternBase(baseOperand, baseType, span);
    const discLocal: LocalId = this.allocLocal(tagType, span);
    this.emitAssign(place(discLocal), {
      kind: "Discriminant",
      operand: { kind: "Use", place: scrutPlace },
    });
    const condLocal: LocalId = this.allocLocal(boolType, span);
    this.emitAssign(place(condLocal), {
      kind: "BinOp",
      op: "Eq",
      lhs: { kind: "Use", place: place(discLocal) },
      rhs: this.makeConstOperand({
        kind: "Int",
        value: BigInt(expectedTag),
        type: tagType,
      }),
      type: boolType,
    });
    this.branchCount += 1;
    this.pushInstr({
      kind: "Branch",
      cond: { kind: "Use", place: place(condLocal) },
      then: onMatch,
      else: onFail,
      span,
    });
    this.finishBlock();
    this.currentBlockId = onMatch;
    this.currentInstrs = [];
  }

  /**
   * Record a fatal pattern-shape internal compiler error and emit a
   * fail-closed test (the arm never matches). Used when a pattern's
   * shape contradicts the scrutinee type — an upstream invariant
   * violation that must not silently mis-lower.
   *
   * @param message - The ICE detail message.
   * @param span    - Diagnostic / synthetic span.
   * @param onMatch - Match continuation block (unreachable).
   * @param onFail  - Fail continuation block.
   */
  private pushPatternShapeIce(
    message: string,
    span: SourceSpan,
    onMatch: BlockId,
    onFail: BlockId,
  ): void {
    this.diagnostics.push({
      code: "E0400",
      message: `internal compiler error: ${message}`,
      span,
      trace: "Fatal MIR lowering error: pattern shape contradicts the scrutinee type",
    });
    this.branchCount += 1;
    this.pushInstr({
      kind: "Branch",
      cond: this.makeConstOperand({ kind: "Bool", value: false }),
      then: onMatch,
      else: onFail,
    });
    this.finishBlock();
    this.currentBlockId = onMatch;
    this.currentInstrs = [];
  }

  /**
   * Lower a `while` loop.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand` (always void).
   */
  private lowerWhileExpr(expr: {
    readonly label: string | null;
    readonly condition: Condition;
    readonly body: readonly Stmt[];
    readonly elseBody: readonly Stmt[] | null;
    readonly span: SourceSpan;
  }): Operand {
    const condBlockId: number = this.allocBlockId();
    const bodyBlockId: number = this.allocBlockId();
    const exitBlockId: number = this.allocBlockId();
    if (!this.isTerminated(this.currentInstrs)) {
      this.emitGoto(makeBlockId(condBlockId));
    }
    this.finishBlock();
    // condBlock: lower the condition and branch.
    this.currentBlockId = condBlockId;
    this.currentInstrs = [];
    const condOperand: Operand = this.lowerCondition(expr.condition);
    this.branchCount += 1;
    this.pushInstr({
      kind: "Branch",
      cond: condOperand,
      then: makeBlockId(bodyBlockId),
      else: makeBlockId(exitBlockId),
    });
    this.finishBlock();
    // bodyBlock: lower the body and loop back to condBlock.
    this.currentBlockId = bodyBlockId;
    this.currentInstrs = [];
    this.pushScope(makeBlockId(condBlockId), makeBlockId(exitBlockId), expr.label);
    this.lowerStmts(expr.body);
    this.popScope();
    if (!this.isTerminated(this.currentInstrs)) {
      this.emitGoto(makeBlockId(condBlockId));
    }
    this.finishBlock();
    // exitBlock: continue lowering here.
    this.currentBlockId = exitBlockId;
    this.currentInstrs = [];
    // Lower the else-body if present.
    if (expr.elseBody !== null) {
      this.pushScope(null, null, null);
      this.lowerStmts(expr.elseBody);
      this.popScope();
    }
    return this.makeConstOperand({ kind: "Null", type: this.interner.intern(voidType()) });
  }

  /**
   * Lower a `for` loop.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand` (always void).
   */
  private lowerForExpr(expr: {
    readonly label: string | null;
    readonly iterMode: import("../phase3_parser/AstNodes").IterMode;
    readonly pattern: Pattern;
    readonly iterable: Expr;
    readonly body: readonly Stmt[];
    readonly elseBody: readonly Stmt[] | null;
    readonly span: SourceSpan;
  }): Operand {
    // Per Spec §7.3.2 (Primitive Lowering), `for` loops over core
    // primitive contiguous types (`[T; N]`, `Span[T]`, and `Range`)
    // are intrinsically intercepted by the compiler and lowered
    // directly into a primitive, bounds-checked index loop —
    // COMPLETELY BYPASSING the `Iterable` and `Sequence` interfaces.
    //
    // This is critical for correctness: the previous implementation
    // emitted `Branch(cond: Const(Bool(true)))` as the loop
    // condition with the comment "the actual iterator-has-next check
    // is the responsibility of Phase 10's codegen", but Phase 10 has
    // no such logic. This caused infinite loops at runtime (the loop
    // condition was always true and the iterator state was never
    // advanced).
    //
    // The fix: lower `for ref/mut/move item in collection do ... end`
    // as the spec-mandated primitive index loop:
    //
    //   var _idx: Usize = 0
    //   let _len: Usize = collection.len   // or constant N for arrays
    //   while _idx < _len do
    //       let item = collection[_idx]
    //       // loop body
    //       _idx = _idx + 1
    //   else
    //       // else body (executed if loop exhausts naturally)
    //   end
    //
    // The iterable's type is queried via `inferExprType`. When the
    // type is `Array` or `Span`, the primitive lowering is used.
    // For other types (struct/enum conforming to Iterable), the
    // `lowerForIterableInterface` path desugars via the Iterable
    // interface (`iterate()`, `next()`, `is_some()`, `unwrap()`).
    // Spec §7.3.2 (Primitive Lowering): structural range objects `a..b`
    // (`Range`) and `a..=b` (`RangeInclusive`) are core primitive
    // contiguous iterables that the compiler **intrinsically intercepts**,
    // completely bypassing the `Iterable` and `Sequence` interfaces. The
    // compiler lowers `for x in a..b do body end` directly into a
    // primitive, bounds-checked index loop:
    //
    //   var _idx = a
    //   let _end = b       // (or b + 1 for inclusive)
    //   while _idx < _end do
    //       let x = _idx
    //       // body
    //       _idx = _idx + 1
    //   end
    //
    // Detect this case BEFORE consulting `inferExprType`, because
    // `inferExprType` does not have a `Range` TypeRepr variant (Range is
    // a library-level struct in `core.aster`, not a builtin primitive
    // type), and falling through to `lowerForIterableInterface` would
    // emit a synthetic `Const(Bool(true))` loop condition with an unknown
    // callee for the iterator's `next` method — producing infinite loops
    // at runtime and `/* unknown callee */ 0` placeholders in the C
    // output.
    if (expr.iterable.kind === "Range") {
      return this.lowerForRangeExpr(expr);
    }
    const iterableTypeRaw: TypeId = this.inferExprType(expr.iterable);
    let iterableType: TypeId = iterableTypeRaw;
    let iterableRepr: TypeRepr = this.interner.resolve(iterableType);
    // Auto-deref `ref`/`mut`/`ptr` wrappers so `for ref item in data`
    // works when `data: ref Span[T]` / `ref [T; N]` (Spec §7.3.2).
    while (iterableRepr.kind === "Ref" || iterableRepr.kind === "Ptr") {
      iterableType = iterableRepr.inner;
      iterableRepr = this.interner.resolve(iterableType);
    }
    if (iterableRepr.kind === "Array" || iterableRepr.kind === "Span") {
      return this.lowerForPrimitiveIterable(expr, iterableType, iterableRepr);
    }
    // Spec §7.3.2: variables bound to `Range` / `RangeInclusive` are
    // also intrinsically lowered to counter loops (not Iterable).
    if (iterableRepr.kind === "Struct" && this.isRangeStructDefId(iterableRepr.defId)) {
      return this.lowerForRangeStructExpr(expr, iterableType, iterableRepr.defId);
    }
    return this.lowerForIterableInterface(expr);
  }

  /**
   * Lower a `for` loop over a structural `Range` (`a..b`) or
   * `RangeInclusive` (`a..=b`) iterable per Spec §7.3.2.
   *
   * Emits the canonical index-based loop:
   *
   *   var _idx = start
   *   let _end = finish           // (or finish + 1 for inclusive)
   *   while _idx < _end do
   *       bind(pattern, _idx)
   *       // body
   *       _idx = _idx + 1
   *   else
   *       // else body
   *   end
   *
   * The index local's type is `Usize` (the canonical Aster index type
   * per Spec §4.1 / §7.3.2: `var _idx: Usize = 0`). Range endpoints
   * are also `Usize` per `core::Range`'s field declarations
   * (`pub start: Usize; pub finish: Usize`). When the range endpoints
   * are integer literals, they are coerced to `Usize` via the standard
   * integer-literal inference path.
   *
   * @param expr - The for-loop expression. `expr.iterable` MUST be a
   *               `Range` expression.
   * @returns The resulting `Operand` (the loop's value, always Void).
   */
  private lowerForRangeExpr(expr: {
    readonly label: string | null;
    readonly iterMode: import("../phase3_parser/AstNodes").IterMode;
    readonly pattern: Pattern;
    readonly iterable: Expr;
    readonly body: readonly Stmt[];
    readonly elseBody: readonly Stmt[] | null;
    readonly span: SourceSpan;
  }): Operand {
    // Narrow the iterable to a Range expression. The caller
    // (`lowerForExpr`) has already verified `expr.iterable.kind === "Range"`,
    // but TypeScript can't propagate that narrowing into this helper.
    if (expr.iterable.kind !== "Range") {
      // Defensive fallback: should never happen. Treat as a degenerate
      // zero-iteration loop to preserve soundness.
      return this.makeConstOperand({ kind: "Null", type: this.interner.intern(voidType()) });
    }
    const rangeExpr: {
      readonly start: Expr;
      readonly finish: Expr;
      readonly inclusive: boolean;
      readonly span: SourceSpan;
    } = expr.iterable;
    const usizeType: TypeRepr = { kind: "Primitive", prim: "Usize" };
    const usizeTypeId: TypeId = this.interner.intern(usizeType);
    const condBlockId: number = this.allocBlockId();
    const bodyBlockId: number = this.allocBlockId();
    const exitBlockId: number = this.allocBlockId();
    // The latch block owns the index increment. The loop scope's
    // continue target MUST be this block (not the condition block) so
    // that `continue` inside the body still executes `_idx = _idx + 1`
    // — otherwise a `continue` would re-enter the condition with an
    // unadvanced index and loop forever on the same element (Spec
    // §7.3.2 index-loop lowering contract).
    const latchBlockId: number = this.allocBlockId();
    // Lower `start` and `finish` to operands. Both are integer-typed
    // expressions (typically IntLits or paths to Usize locals). The
    // lowered operand is then stored in a Usize-typed local so the C
    // codegen emits `size_t` for the index counter.
    const startOperand: Operand = this.lowerExpr(rangeExpr.start);
    const idxLocal: LocalId = this.allocLocal(usizeTypeId);
    this.emitAssign(place(idxLocal), { kind: "Cast", operand: startOperand, type: usizeTypeId });
    const finishOperand: Operand = this.lowerExpr(rangeExpr.finish);
    const endLocal: LocalId = this.allocLocal(usizeTypeId);
    this.emitAssign(place(endLocal), { kind: "Cast", operand: finishOperand, type: usizeTypeId });
    // For inclusive ranges (`a..=b`), the upper bound is `b + 1` so
    // the `< _end` comparison covers index `b` as well.
    if (rangeExpr.inclusive) {
      const oneOperand: Operand = this.makeConstOperand({
        kind: "Int",
        value: 1n,
        type: usizeTypeId,
      });
      const incrEndLocal: LocalId = this.allocLocal(usizeTypeId);
      this.emitAssign(place(incrEndLocal), {
        kind: "BinOp",
        op: "Add",
        lhs: { kind: "Use", place: place(endLocal) },
        rhs: oneOperand,
        type: usizeTypeId,
      });
      this.emitAssign(place(endLocal), {
        kind: "Use",
        operand: { kind: "Use", place: place(incrEndLocal) },
      });
    }
    if (!this.isTerminated(this.currentInstrs)) {
      this.emitGoto(makeBlockId(condBlockId));
    }
    this.finishBlock();
    // condBlock: `if _idx < _end goto body else exit`.
    this.currentBlockId = condBlockId;
    this.currentInstrs = [];
    const condLocal: LocalId = this.allocLocal(
      this.interner.intern({ kind: "Primitive", prim: "Bool" }),
    );
    this.emitAssign(place(condLocal), {
      kind: "BinOp",
      op: "Lt",
      lhs: { kind: "Use", place: place(idxLocal) },
      rhs: { kind: "Use", place: place(endLocal) },
      type: this.interner.intern({ kind: "Primitive", prim: "Bool" }),
    });
    this.branchCount += 1;
    this.pushInstr({
      kind: "Branch",
      cond: { kind: "Use", place: place(condLocal) },
      then: makeBlockId(bodyBlockId),
      else: makeBlockId(exitBlockId),
    });
    this.finishBlock();
    // bodyBlock: bind the pattern to the current index, lower the body,
    // then fall through to the latch block (which increments the index
    // and loops back to the condBlock).
    this.currentBlockId = bodyBlockId;
    this.currentInstrs = [];
    this.pushScope(makeBlockId(latchBlockId), makeBlockId(exitBlockId), expr.label);
    // The "element" produced by a Range iteration is the index value
    // itself (Spec §7.3.2: `var byte = unsafe_intrinsic_index_mut(...)`
    // — for ranges the "element" IS the index). Bind the pattern to
    // `idxLocal` so the body can reference it.
    this.bindPattern(expr.pattern, idxLocal, usizeTypeId);
    this.lowerStmts(expr.body);
    this.popScope();
    // Fall through to the latch block, which owns the increment.
    if (!this.isTerminated(this.currentInstrs)) {
      this.emitGoto(makeBlockId(latchBlockId));
    }
    this.finishBlock();
    // latchBlock: `_idx = _idx + 1`, then re-evaluate the condition.
    // Reached both from the body's natural fall-through and from every
    // `continue` in the body (the scope's continue target).
    this.currentBlockId = latchBlockId;
    this.currentInstrs = [];
    const oneOperand: Operand = this.makeConstOperand({
      kind: "Int",
      value: 1n,
      type: usizeTypeId,
    });
    const incrLocal: LocalId = this.allocLocal(usizeTypeId);
    this.emitAssign(place(incrLocal), {
      kind: "BinOp",
      op: "Add",
      lhs: { kind: "Use", place: place(idxLocal) },
      rhs: oneOperand,
      type: usizeTypeId,
    });
    this.emitAssign(place(idxLocal), {
      kind: "Use",
      operand: { kind: "Use", place: place(incrLocal) },
    });
    this.emitGoto(makeBlockId(condBlockId));
    this.finishBlock();
    // exitBlock: lower the else body (if any) and continue.
    this.currentBlockId = exitBlockId;
    this.currentInstrs = [];
    if (expr.elseBody !== null) {
      this.pushScope(null, null, null);
      this.lowerStmts(expr.elseBody);
      this.popScope();
    }
    return this.makeConstOperand({ kind: "Null", type: this.interner.intern(voidType()) });
  }

  /**
   * Lower a `for` loop over a primitive contiguous type (`[T; N]` or
   * `Span[T]`) per Spec §7.3.2.
   *
   * Emits the canonical index-based loop:
   *
   *   var _idx = 0
   *   let _len = <iterable>.len
   *   while _idx < _len do
   *       let _elem = <iterable>[_idx]
   *       // loop body, with pattern bound to _elem
   *       _idx = _idx + 1
   *   else
   *       // else body
   *   end
   *
   * @param expr           - The for-loop expression.
   * @param iterableType   - The TypeId of the iterable.
   * @param iterableRepr   - The TypeRepr of the iterable (Array or Span).
   * @returns The resulting `Operand` (the loop's value, always Void).
   */
  private lowerForPrimitiveIterable(
    expr: {
      readonly label: string | null;
      readonly iterMode: import("../phase3_parser/AstNodes").IterMode;
      readonly pattern: Pattern;
      readonly iterable: Expr;
      readonly body: readonly Stmt[];
      readonly elseBody: readonly Stmt[] | null;
      readonly span: SourceSpan;
    },
    iterableType: TypeId,
    iterableRepr:
      | { readonly kind: "Array"; readonly elem: TypeId; readonly length: bigint }
      | { readonly kind: "Span"; readonly elem: TypeId },
  ): Operand {
    const usizeType: TypeRepr = { kind: "Primitive", prim: "Usize" };
    const usizeTypeId: TypeId = this.interner.intern(usizeType);
    // Block layout:
    //   bb0: lower iterable, allocate idx/len locals, goto cond
    //   bbCond: if idx < len goto bbBody else bbExit
    //   bbBody: load elem = iterable[idx], bind pattern, lower body, goto latch
    //   bbLatch: idx++, goto cond (continue target — `continue` must
    //            re-run the increment)
    //   bbExit: lower else body (if any), continue
    const condBlockId: number = this.allocBlockId();
    const bodyBlockId: number = this.allocBlockId();
    const exitBlockId: number = this.allocBlockId();
    // The latch block owns the index increment. The loop scope's
    // continue target MUST be this block (not the condition block) so
    // that `continue` inside the body still executes `_idx = _idx + 1`
    // — otherwise a `continue` would re-enter the condition with an
    // unadvanced index and loop forever on the same element (Spec
    // §7.3.2 index-loop lowering contract).
    const latchBlockId: number = this.allocBlockId();
    // Lower the iterable and store it in a local typed as the
    // contiguous iterable's actual type (Array/Span), not a Ref wrapper.
    // When the source expression is `ref Span[T]`, project through Deref
    // so Index borrows target the span payload (Spec §7.3.2).
    const iterOperandRaw: Operand = this.lowerExpr(expr.iterable);
    let iterOperand: Operand = iterOperandRaw;
    const rawRepr: TypeRepr = this.interner.resolve(this.inferExprType(expr.iterable));
    if ((rawRepr.kind === "Ref" || rawRepr.kind === "Ptr") && iterOperandRaw.kind === "Use") {
      iterOperand = {
        kind: "Use",
        place: {
          local: iterOperandRaw.place.local,
          projections: [...iterOperandRaw.place.projections, { kind: "Deref" }],
        },
      };
    }
    const iterLocal: LocalId = this.allocLocal(iterableType);
    this.emitAssign(place(iterLocal), { kind: "Use", operand: iterOperand });
    // Allocate the index counter (`var _idx: Usize = 0`).
    const idxLocal: LocalId = this.allocLocal(usizeTypeId);
    const zeroOperand: Operand = this.makeConstOperand({
      kind: "Int",
      value: 0n,
      type: usizeTypeId,
    });
    this.emitAssign(place(idxLocal), { kind: "Use", operand: zeroOperand });
    // Allocate the length local (`let _len: Usize = ...`).
    // For arrays, the length is a compile-time constant.
    // For spans, the length is the runtime `.len` field.
    const lenLocal: LocalId = this.allocLocal(usizeTypeId);
    if (iterableRepr.kind === "Array") {
      const lenOperand: Operand = this.makeConstOperand({
        kind: "Int",
        value: iterableRepr.length,
        type: usizeTypeId,
      });
      this.emitAssign(place(lenLocal), { kind: "Use", operand: lenOperand });
    } else {
      // Span: emit `Len` rvalue that the C codegen lowers to
      // `_iter.len`.
      this.emitAssign(place(lenLocal), {
        kind: "Len",
        operand: { kind: "Use", place: place(iterLocal) },
      });
    }
    if (!this.isTerminated(this.currentInstrs)) {
      this.emitGoto(makeBlockId(condBlockId));
    }
    this.finishBlock();
    // condBlock: `if _idx < _len goto body else exit`.
    this.currentBlockId = condBlockId;
    this.currentInstrs = [];
    const condLocal: LocalId = this.allocLocal(
      this.interner.intern({ kind: "Primitive", prim: "Bool" }),
    );
    this.emitAssign(place(condLocal), {
      kind: "BinOp",
      op: "Lt",
      lhs: { kind: "Use", place: place(idxLocal) },
      rhs: { kind: "Use", place: place(lenLocal) },
      type: this.interner.intern({ kind: "Primitive", prim: "Bool" }),
    });
    this.branchCount += 1;
    this.pushInstr({
      kind: "Branch",
      cond: { kind: "Use", place: place(condLocal) },
      then: makeBlockId(bodyBlockId),
      else: makeBlockId(exitBlockId),
    });
    this.finishBlock();
    // bodyBlock: load element, bind pattern, lower body, increment idx.
    this.currentBlockId = bodyBlockId;
    this.currentInstrs = [];
    this.pushScope(makeBlockId(latchBlockId), makeBlockId(exitBlockId), expr.label);
    // Allocate the element local. For `ref`/`mut` iter modes the
    // element is a reference into the iterable (Spec §7.3.3), so we
    // emit a `Borrow` of the indexed place — that loan is marked
    // loop-scoped and must not escape the iteration. For `move`, the
    // element is the value itself via an Index projection load.
    const elemType: TypeId = iterableRepr.elem;
    const indexedPlace: Place = {
      local: iterLocal,
      projections: [{ kind: "Index", offset: { kind: "Use", place: place(idxLocal) } }],
    };
    if (expr.iterMode === "ref" || expr.iterMode === "mut") {
      const refType: TypeId = this.interner.intern({
        kind: "Ref",
        inner: elemType,
        mutable: expr.iterMode === "mut",
      });
      const refLocal: LocalId = this.allocLocal(refType);
      // Spec §7.3.3: the binding's loan into the iterable IS the
      // loop-iteration region boundary. Arm the yield marker so exactly
      // this borrow lowers with `loopScoped` set.
      this.loweringIterationYieldBorrow = true;
      this.emitBorrow(
        place(refLocal),
        indexedPlace,
        expr.iterMode === "mut" ? "Unique" : "Shared",
        expr.span,
      );
      this.loweringIterationYieldBorrow = false;
      this.bindPattern(expr.pattern, refLocal, refType);
    } else {
      const elemLocal: LocalId = this.allocLocal(elemType);
      this.bindPattern(expr.pattern, elemLocal, elemType);
      this.emitAssign(place(elemLocal), {
        kind: "Use",
        operand: { kind: "Use", place: indexedPlace },
      });
    }
    // Lower the loop body.
    this.lowerStmts(expr.body);
    this.popScope();
    // Fall through to the latch block, which owns the increment.
    if (!this.isTerminated(this.currentInstrs)) {
      this.emitGoto(makeBlockId(latchBlockId));
    }
    this.finishBlock();
    // latchBlock: `_idx = _idx + 1`, then re-evaluate the condition.
    // Reached both from the body's natural fall-through and from every
    // `continue` in the body (the scope's continue target).
    this.currentBlockId = latchBlockId;
    this.currentInstrs = [];
    const oneOperand: Operand = this.makeConstOperand({
      kind: "Int",
      value: 1n,
      type: usizeTypeId,
    });
    const incrLocal: LocalId = this.allocLocal(usizeTypeId);
    this.emitAssign(place(incrLocal), {
      kind: "BinOp",
      op: "Add",
      lhs: { kind: "Use", place: place(idxLocal) },
      rhs: oneOperand,
      type: usizeTypeId,
    });
    this.emitAssign(place(idxLocal), {
      kind: "Use",
      operand: { kind: "Use", place: place(incrLocal) },
    });
    this.emitGoto(makeBlockId(condBlockId));
    this.finishBlock();
    // exitBlock: lower the else body (if any) and continue.
    this.currentBlockId = exitBlockId;
    this.currentInstrs = [];
    if (expr.elseBody !== null) {
      this.pushScope(null, null, null);
      this.lowerStmts(expr.elseBody);
      this.popScope();
    }
    return this.makeConstOperand({ kind: "Null", type: this.interner.intern(voidType()) });
  }

  /**
   * Whether {@link defId} is the `core.Range` or `core.RangeInclusive`
   * struct (Spec §7.3.2 / §7.8).
   *
   * @param defId - Candidate struct DefId.
   * @returns `true` if the DefId is a structural range type.
   */
  private isRangeStructDefId(defId: DefId): boolean {
    for (const name of ["Range", "RangeInclusive"] as const) {
      const binding = this.lookupModuleScope("type", name);
      if (binding.ok && binding.value.defId === defId) {
        return true;
      }
    }
    return false;
  }

  /**
   * Lower `for x in rangeVar` where `rangeVar` has type `Range` or
   * `RangeInclusive` (Spec §7.3.2 primitive lowering for structural
   * range objects).
   *
   * @param expr          - The for-loop expression.
   * @param rangeType     - The Range / RangeInclusive TypeId.
   * @param rangeDefId    - The struct's DefId (to distinguish inclusive).
   * @returns Void operand.
   */
  private lowerForRangeStructExpr(
    expr: {
      readonly label: string | null;
      readonly iterMode: import("../phase3_parser/AstNodes").IterMode;
      readonly pattern: Pattern;
      readonly iterable: Expr;
      readonly body: readonly Stmt[];
      readonly elseBody: readonly Stmt[] | null;
      readonly span: SourceSpan;
    },
    rangeType: TypeId,
    rangeDefId: DefId,
  ): Operand {
    const usizeTypeId: TypeId = this.interner.intern(primType("Usize"));
    const rangeOperand: Operand = this.lowerExpr(expr.iterable);
    const rangeLocal: LocalId = this.allocLocal(rangeType);
    this.emitAssign(place(rangeLocal), { kind: "Use", operand: rangeOperand });
    // Field 0 = start; field 1 = finish / finish_inclusive.
    const startLocal: LocalId = this.allocLocal(usizeTypeId);
    this.emitAssign(place(startLocal), {
      kind: "Use",
      operand: {
        kind: "Use",
        place: {
          local: rangeLocal,
          projections: [{ kind: "Field", index: 0 }],
        },
      },
    });
    const finishLocal: LocalId = this.allocLocal(usizeTypeId);
    this.emitAssign(place(finishLocal), {
      kind: "Use",
      operand: {
        kind: "Use",
        place: {
          local: rangeLocal,
          projections: [{ kind: "Field", index: 1 }],
        },
      },
    });
    const inclBinding = this.lookupModuleScope("type", "RangeInclusive");
    const isInclusive: boolean = inclBinding.ok && inclBinding.value.defId === rangeDefId;
    if (isInclusive) {
      const oneOperand: Operand = this.makeConstOperand({
        kind: "Int",
        value: 1n,
        type: usizeTypeId,
      });
      const incrLocal: LocalId = this.allocLocal(usizeTypeId);
      this.emitAssign(place(incrLocal), {
        kind: "BinOp",
        op: "Add",
        lhs: { kind: "Use", place: place(finishLocal) },
        rhs: oneOperand,
        type: usizeTypeId,
      });
      this.emitAssign(place(finishLocal), {
        kind: "Use",
        operand: { kind: "Use", place: place(incrLocal) },
      });
    }
    // Reuse the same CFG shape as lowerForRangeExpr via a synthetic
    // AST Range whose endpoints are Paths to the locals we just filled.
    // Binding names are ephemeral and unique per loop.
    const startName: string = `__range_start_${startLocal}`;
    const finishName: string = `__range_end_${finishLocal}`;
    this.currentScope.bindings.set(startName, startLocal);
    this.currentScope.bindings.set(finishName, finishLocal);
    const synSpan: SourceSpan = expr.span;
    return this.lowerForRangeExpr({
      ...expr,
      iterable: {
        kind: "Range",
        start: {
          kind: "Path",
          path: { segments: [{ name: startName, generics: [], span: synSpan }], span: synSpan },
          span: synSpan,
        },
        finish: {
          kind: "Path",
          path: { segments: [{ name: finishName, generics: [], span: synSpan }], span: synSpan },
          span: synSpan,
        },
        // Exclusive end already adjusted for inclusive structs above.
        inclusive: false,
        span: synSpan,
      },
    });
  }

  /**
   * Lower a `for` loop over a custom `Iterable` collection
   * (Spec §7.3.1):
   *
   * ```
   * var _iter = collection.iterate()
   * while true do
   *   let _m = _iter.next()
   *   if discriminant(_m) == none then break end
   *   bind pattern to _m payload
   *   body
   * end
   * ```
   *
   * @param expr - The for-loop expression.
   * @returns The resulting `Operand`.
   */
  private lowerForIterableInterface(expr: {
    readonly label: string | null;
    readonly iterMode: import("../phase3_parser/AstNodes").IterMode;
    readonly pattern: Pattern;
    readonly iterable: Expr;
    readonly body: readonly Stmt[];
    readonly elseBody: readonly Stmt[] | null;
    readonly span: SourceSpan;
  }): Operand {
    const synSpan: SourceSpan = expr.span;
    const condBlockId: number = this.allocBlockId();
    const bodyBlockId: number = this.allocBlockId();
    const exitBlockId: number = this.allocBlockId();

    // Spec §7.3.1: binding mode selects the receiver borrow before
    // `iterate()` — `for ref` / `for mut` wrap the collection; `for
    // move` passes it by value.
    let iterateReceiver: Expr = expr.iterable;
    if (expr.iterMode === "ref") {
      iterateReceiver = {
        kind: "Ref",
        expr: expr.iterable,
        mutable: false,
        span: synSpan,
      };
    } else if (expr.iterMode === "mut") {
      iterateReceiver = {
        kind: "Ref",
        expr: expr.iterable,
        mutable: true,
        span: synSpan,
      };
    }
    const iterateOperand: Operand = this.lowerMethodCallExpr({
      receiver: iterateReceiver,
      method: { kind: "Name", name: "iterate", span: synSpan },
      args: [],
      span: synSpan,
    });
    const iterType: TypeId =
      iterateOperand.kind === "Use"
        ? (this.locals[iterateOperand.place.local]?.type ?? this.interner.intern(errorType()))
        : this.interner.intern(errorType());
    const iterLocal: LocalId = this.allocLocal(iterType);
    this.emitAssign(place(iterLocal), { kind: "Use", operand: iterateOperand });
    const iterName: string = `__iter_${iterLocal}`;
    this.currentScope.bindings.set(iterName, iterLocal);

    if (!this.isTerminated(this.currentInstrs)) {
      this.emitGoto(makeBlockId(condBlockId));
    }
    this.finishBlock();

    // condBlock: `_m = _iter.next(); if tag == none goto exit`
    this.currentBlockId = condBlockId;
    this.currentInstrs = [];
    const nextOperand: Operand = this.lowerMethodCallExpr({
      receiver: {
        kind: "Ref",
        expr: {
          kind: "Path",
          path: { segments: [{ name: iterName, generics: [], span: synSpan }], span: synSpan },
          span: synSpan,
        },
        mutable: true,
        span: synSpan,
      },
      method: { kind: "Name", name: "next", span: synSpan },
      args: [],
      span: synSpan,
    });
    const maybeType: TypeId =
      nextOperand.kind === "Use"
        ? (this.locals[nextOperand.place.local]?.type ?? this.interner.intern(errorType()))
        : this.interner.intern(errorType());
    const maybeLocal: LocalId = this.allocLocal(maybeType);
    this.emitAssign(place(maybeLocal), { kind: "Use", operand: nextOperand });

    const boolType: TypeId = this.interner.intern(primType("Bool"));
    // Prefer `is_some()` (works for both tagged and niche Maybe layouts)
    // over a raw Discriminant read.
    const maybeName: string = `__maybe_${maybeLocal}`;
    this.currentScope.bindings.set(maybeName, maybeLocal);
    const isSomeOperand: Operand = this.lowerMethodCallExpr({
      receiver: {
        kind: "Ref",
        expr: {
          kind: "Path",
          path: { segments: [{ name: maybeName, generics: [], span: synSpan }], span: synSpan },
          span: synSpan,
        },
        mutable: false,
        span: synSpan,
      },
      method: { kind: "Name", name: "is_some", span: synSpan },
      args: [],
      span: synSpan,
    });
    const condLocal: LocalId = this.allocLocal(boolType);
    this.emitAssign(place(condLocal), { kind: "Use", operand: isSomeOperand });
    this.branchCount += 1;
    this.pushInstr({
      kind: "Branch",
      cond: { kind: "Use", place: place(condLocal) },
      then: makeBlockId(bodyBlockId),
      else: makeBlockId(exitBlockId),
    });
    this.finishBlock();

    // bodyBlock: bind payload (`_data` / niche `_ptr` field index 1 or 0)
    this.currentBlockId = bodyBlockId;
    this.currentInstrs = [];
    this.pushScope(makeBlockId(condBlockId), makeBlockId(exitBlockId), expr.label);
    let elemType: TypeId = this.interner.intern(errorType());
    let payloadFieldIndex: number = 1;
    const maybeRepr: TypeRepr = this.interner.resolve(maybeType);
    if (maybeRepr.kind === "Maybe") {
      elemType = maybeRepr.inner;
      const payloadRepr: TypeRepr = this.interner.resolve(maybeRepr.inner);
      if (payloadRepr.kind === "Ptr" || payloadRepr.kind === "Ref") {
        payloadFieldIndex = 0;
      }
    }
    const elemLocal: LocalId = this.allocLocal(elemType);
    this.emitAssign(place(elemLocal), {
      kind: "Use",
      operand: {
        kind: "Use",
        place: {
          local: maybeLocal,
          projections: [{ kind: "Field", index: payloadFieldIndex }],
        },
      },
    });
    this.bindPattern(expr.pattern, elemLocal, elemType);
    this.lowerStmts(expr.body);
    this.popScope();
    if (!this.isTerminated(this.currentInstrs)) {
      this.emitGoto(makeBlockId(condBlockId));
    }
    this.finishBlock();

    this.currentBlockId = exitBlockId;
    this.currentInstrs = [];
    if (expr.elseBody !== null) {
      this.pushScope(null, null, null);
      this.lowerStmts(expr.elseBody);
      this.popScope();
    }
    return this.makeConstOperand({ kind: "Null", type: this.interner.intern(voidType()) });
  }

  /**
   * Lower a `loop` expression (infinite loop, exited via `break`).
   *
   * @param expr - The expression.
   * @returns The resulting `Operand` (the break-value local).
   */
  private lowerLoopExpr(
    expr: {
      readonly label: string | null;
      readonly body: readonly Stmt[];
      readonly span: SourceSpan;
    },
    expectedType?: TypeId,
  ): Operand {
    const bodyBlockId: number = this.allocBlockId();
    const exitBlockId: number = this.allocBlockId();
    // Spec §7.3: `loop` yields via `break value`. Prefer the Phase 7
    // recorded type, then the expected type from a trailing-expression
    // function body (`fun f() -> U32 do 'outer loop do break 'outer x end end`).
    const typedLoop: TypeId | undefined = this.typedBody?.exprTyping.get(expr as Expr)?.typeId;
    const loopType: TypeId = typedLoop ?? expectedType ?? this.interner.intern(voidType());
    const resultLocal: LocalId = this.allocLocal(loopType);
    if (!this.isTerminated(this.currentInstrs)) {
      this.emitGoto(makeBlockId(bodyBlockId));
    }
    this.finishBlock();
    // bodyBlock.
    this.currentBlockId = bodyBlockId;
    this.currentInstrs = [];
    this.pushScope(makeBlockId(bodyBlockId), makeBlockId(exitBlockId), expr.label, resultLocal);
    this.lowerStmts(expr.body);
    this.popScope();
    if (!this.isTerminated(this.currentInstrs)) {
      this.emitGoto(makeBlockId(bodyBlockId));
    }
    this.finishBlock();
    // exitBlock: the loop's value is whatever `break` stored.
    this.currentBlockId = exitBlockId;
    this.currentInstrs = [];
    return { kind: "Use", place: place(resultLocal) };
  }

  /**
   * Lower a match/handle arm `when` guard into a Bool `Operand`.
   *
   * Phase 7 checks every guard against `Bool` (Spec §7.2); a non-Bool
   * guard reaching MIR lowering is an upstream invariant violation, so
   * a fatal diagnostic is recorded and the guard is treated as failed
   * (the MIR stays well-formed; the build fails with the diagnostic).
   *
   * @param guard - The guard expression.
   * @returns The Bool-typed guard operand.
   */
  private lowerGuardCondition(guard: Expr): Operand {
    const guardOperand: Operand = this.lowerExpr(guard);
    const guardRepr: TypeRepr = this.interner.resolve(this.typeOfOperand(guardOperand));
    if (guardRepr.kind === "Primitive" && guardRepr.prim === "Bool") {
      return guardOperand;
    }
    this.diagnostics.push({
      code: "E0400",
      message: `internal compiler error: match guard lowered to a non-Bool type ("${guardRepr.kind}") where Bool was required`,
      span: guard.span,
      trace: "Fatal MIR lowering error: non-Bool match guard after Phase 7 checking",
    });
    return this.makeConstOperand({ kind: "Bool", value: false });
  }

  /**
   * Lower a `match` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand` (the result local).
   */
  private lowerMatchExpr(expr: {
    readonly scrutinee: Expr;
    readonly cases: readonly MatchCase[];
    readonly elseBody: readonly Stmt[] | null;
    readonly span: SourceSpan;
  }): Operand {
    const scrutineeOperand: Operand = this.lowerExpr(expr.scrutinee);
    const scrutType: TypeId = this.typeOfOperand(scrutineeOperand);
    const scrutLocal: LocalId = this.allocLocal(scrutType);
    this.emitAssign(place(scrutLocal), { kind: "Use", operand: scrutineeOperand });
    // Match is an expression: the trailing value of each arm must be
    // written into a shared result local (same pattern as `if`).
    // The result type is taken from the first arm's trailing
    // expression; every arm assigns into that local so consumers such
    // as `let (a, b) = match …` receive the arm value rather than Void.
    const resultType: TypeId =
      expr.cases.length > 0
        ? this.trailingBlockExprType(expr.cases[0]!.body)
        : expr.elseBody !== null
          ? this.trailingBlockExprType(expr.elseBody)
          : this.interner.intern(voidType());
    const resultLocal: LocalId = this.allocLocal(resultType);
    const joinBlockId: number = this.allocBlockId();
    const caseBodyBlocks: number[] = [];
    for (let i: number = 0; i < expr.cases.length; i++) {
      caseBodyBlocks.push(this.allocBlockId());
    }
    const elseBlockId: number = expr.elseBody !== null ? this.allocBlockId() : this.allocBlockId();
    // Chain of test blocks: each evaluates the arm's *complete* pattern
    // test (Master Plan §17.24 / Spec §7.2 — "Pattern matching is
    // completely lowered to MIR conditional branches and tag checks")
    // and — when the arm carries a `when` guard — the guard result
    // (Spec §7.2: a failed guard means the arm did not match, and
    // matching continues with the next case; guards never satisfy
    // exhaustiveness, Master Plan §13.3).
    for (let i: number = 0; i < expr.cases.length; i++) {
      const c: MatchCase = expr.cases[i]!;
      const isLast: boolean = i + 1 >= expr.cases.length;
      let nextElse: BlockId;
      let nextTestBlockId: number | null = null;
      if (isLast) {
        nextElse =
          expr.elseBody !== null ? makeBlockId(elseBlockId) : makeBlockId(caseBodyBlocks[i]!);
      } else {
        nextTestBlockId = this.allocBlockId();
        nextElse = makeBlockId(nextTestBlockId);
      }
      // For the final arm without `else`, the pattern test is still
      // emitted for real; its fail edge leads to an explicit
      // unreachable-panic block. Exhaustiveness (checked in Phase 7)
      // makes that edge dead for correct programs; a non-matching
      // scrutinee must trap at runtime, never silently fall into an
      // unrelated arm body.
      let failTarget: BlockId = nextElse;
      let unreachableBlockId: number | null = null;
      if (isLast && expr.elseBody === null) {
        unreachableBlockId = this.allocBlockId();
        failTarget = makeBlockId(unreachableBlockId);
      }
      // Guarded arms evaluate the guard (with the pattern bindings in
      // scope) in a dedicated block reached only when the pattern
      // matched; the guard result drives the branch to the body.
      const guardBlockId: number | null = c.guard !== null ? this.allocBlockId() : null;
      const entryBlockId: number = guardBlockId ?? caseBodyBlocks[i]!;
      this.lowerPatternTest(
        c.pattern,
        { kind: "Use", place: place(scrutLocal) },
        scrutType,
        makeBlockId(entryBlockId),
        failTarget,
        c.pattern.span,
      );
      // {@link lowerPatternTest} terminated the current block and
      // landed in the entry block (contract). Emit the
      // unreachable-panic block for a final arm without `else` before
      // the arm body.
      if (unreachableBlockId !== null) {
        const savedBlockId: number = this.currentBlockId;
        const savedInstrs: MirInstr[] = this.currentInstrs;
        this.currentBlockId = unreachableBlockId;
        this.currentInstrs = [];
        this.emitReturn(
          this.makeConstOperand({ kind: "Null", type: this.interner.intern(neverType()) }),
        );
        this.finishBlock();
        this.currentBlockId = savedBlockId;
        this.currentInstrs = savedInstrs;
      }
      // Lower the guard, if any, with the pattern bindings in scope.
      if (guardBlockId !== null && c.guard !== null) {
        // (When the pattern was irrefutable the current block is the
        // test block itself and control flows straight into the guard
        // evaluation; when it was refutable we already landed in the
        // guard block.)
        this.pushScope(null, null, null);
        const declaredBefore: number = this.currentScope.declaredLocals.length;
        this.bindPattern(c.pattern, scrutLocal, scrutType);
        const guardCond: Operand = this.lowerGuardCondition(c.guard);
        this.branchCount += 1;
        // Guard-fail edge: the pattern-bound locals created in the
        // guard scope are dead — they are dropped in a dedicated fail
        // block before continuing to the next arm (Spec §5.5 / §7.4
        // scope-exit drop discipline).
        const boundLocals: readonly LocalId[] =
          this.currentScope.declaredLocals.slice(declaredBefore);
        const guardFailBlockId: number = this.allocBlockId();
        this.pushInstr({
          kind: "Branch",
          cond: guardCond,
          then: makeBlockId(caseBodyBlocks[i]!),
          else: makeBlockId(guardFailBlockId),
        });
        this.finishBlock();
        this.currentBlockId = guardFailBlockId;
        this.currentInstrs = [];
        this.emitDropsForDeclaredLocals(boundLocals, null);
        this.emitGoto(failTarget);
        this.finishBlock();
        // The arm body continues in the still-open guard scope (the
        // bindings are live and are dropped by the popScope below).
        this.currentBlockId = caseBodyBlocks[i]!;
        this.currentInstrs = [];
      } else {
        this.currentBlockId = caseBodyBlocks[i]!;
        this.currentInstrs = [];
        this.pushScope(null, null, null);
        this.bindPattern(c.pattern, scrutLocal, scrutType);
      }
      this.lowerBlockTailIntoLocal(c.body, resultLocal);
      this.popScope();
      if (!this.isTerminated(this.currentInstrs)) {
        this.emitGoto(makeBlockId(joinBlockId));
      }
      this.finishBlock();
      // Continue the test chain in the else-target block (unless this
      // was the last arm, whose else is the else-body or itself).
      if (nextTestBlockId !== null) {
        this.currentBlockId = nextTestBlockId;
        this.currentInstrs = [];
      }
    }
    if (expr.elseBody !== null) {
      this.currentBlockId = elseBlockId;
      this.currentInstrs = [];
      this.pushScope(null, null, null);
      this.lowerBlockTailIntoLocal(expr.elseBody, resultLocal);
      this.popScope();
      if (!this.isTerminated(this.currentInstrs)) {
        this.emitGoto(makeBlockId(joinBlockId));
      }
      this.finishBlock();
    }
    this.currentBlockId = joinBlockId;
    this.currentInstrs = [];
    return { kind: "Use", place: place(resultLocal) };
  }

  /**
   * Lower a `Block` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand` (the value of the trailing expression, or void).
   */
  private lowerBlockExpr(expr: {
    readonly stmts: readonly Stmt[];
    readonly span: SourceSpan;
  }): Operand {
    this.pushScope(null, null, null);
    let result: Operand = this.makeConstOperand({
      kind: "Null",
      type: this.interner.intern(voidType()),
    });
    for (let i: number = 0; i < expr.stmts.length; i++) {
      const stmt: Stmt = expr.stmts[i]!;
      if (i === expr.stmts.length - 1 && stmt.kind === "Expr") {
        // Trailing expression: lower it and use its operand as the block's value.
        result = this.lowerExpr(stmt.expr);
      } else {
        this.lowerStmt(stmt);
      }
      if (this.isTerminated(this.currentInstrs)) {
        break;
      }
    }
    // Move the block's result local into the parent scope before
    // popScope runs. Otherwise a trailing `Finalizer` value (e.g.
    // `Heap[T] { ... }` as the last expression of `unsafe do ... end`)
    // would be finalized by popScope and then returned dangling
    // (Spec §5.5 — ownership transfers out of the block).
    this.hoistOperandToParentScope(result);
    this.popScope();
    return result;
  }

  /**
   * Transfer ownership of a bare local operand from the current scope
   * to its parent so {@link popScope} will not `Drop` it. Used when a
   * block/unsafe expression yields a local that the caller will keep
   * live (and eventually return or bind).
   *
   * @param operand - The block's result operand.
   */
  private hoistOperandToParentScope(operand: Operand): void {
    if (!this.removeLocalFromCurrentScopeDrops(operand)) {
      return;
    }
    if (operand.kind !== "Use") {
      return;
    }
    const parent: CfgScope | null = this.currentScope.parent;
    if (parent !== null) {
      parent.declaredLocals.push(operand.place.local);
    }
  }

  /**
   * Remove a bare local operand from the current scope's drop list,
   * marking it as moved out (into a parent local, return value, etc.).
   *
   * @param operand - The operand whose local should not be finalized here.
   * @returns `true` if a local was removed from the drop list.
   */
  private removeLocalFromCurrentScopeDrops(operand: Operand): boolean {
    if (operand.kind !== "Use" || operand.place.projections.length !== 0) {
      return false;
    }
    const localId: LocalId = operand.place.local;
    // Deliberately CURRENT-SCOPE-ONLY: this splice elides the
    // source's drop for straight-line same-scope transfers (`let b = a`,
    // aggregate construction in the declaring scope) where the move is
    // UNCONDITIONAL and no subsequent path reaches the binding again. A
    // binding in an OUTER scope (loop body moved inside a nested `if`,
    // probe p66c) KEEPS its scope drop: the move is conditional or
    // loop-carried, so the drop placement is refined by the drop
    // elaborator's §5.2 moved-guard (run on unmoved paths, skipped on
    // the moved path, revived by re-initialization). Splicing across
    // scopes removes the drop for the non-move paths too, so their
    // values escape finalization; the guard refines instead.
    const declared: LocalId[] = this.currentScope.declaredLocals;
    const idx: number = declared.lastIndexOf(localId);
    if (idx < 0) {
      return false;
    }
    declared.splice(idx, 1);
    return true;
  }

  /**
   * Mark Aggregate field sources as consumed (moved into the aggregate's
   * payload). Aggregate lowering embeds each field operand's VALUE into
   * the destination (the C compound literal copies the bytes), which
   * transfers ownership of the source — the previous behaviour left each
   * bare-local source in its scope's drop list, so a temporary moved into
   * an enum-variant / struct / Maybe payload was finalized a SECOND time
   * at scope exit (double finalize on the same storage; probe-verified
   * with Finalizer-printing payloads). The let-binding, let-condition,
   * block-tail-capture, and Task-argument paths already apply this
   * elision via {@link removeLocalFromCurrentScopeDrops}; this extends
   * the same invariant to aggregate construction (Spec §5.5 moves,
   * §8.5 variant construction).
   *
   * @param fields - The aggregate's field operands, in construction order.
   */
  private markAggregateFieldSourcesMoved(fields: Operand[]): void {
    for (let i: number = 0; i < fields.length; i++) {
      const field: Operand = fields[i]!;
      if (field.kind !== "Use" || field.place.projections.length !== 0) {
        continue;
      }
      // §5.2 visibility: an aggregate construction
      // CONSUMES a non-Copy whole-local operand — the payload embeds the
      // value's bytes and the source's scope drop (or the §5.2 model)
      // must observe a real transfer. Materialize it as an explicit
      // `Move` into a fresh temp exactly like the by-value call-arg
      // path (`materializeByValueArgMoves`): the §5.2 walk records the
      // moved fact (use-after-move is E0704), the drop elaborator
      // guards the source's scope drop, and the splice elides the
      // same-scope straight-line drop. Copy-typed operands keep the
      // direct embedding (zero churn for the plain-record corpus).
      const fieldTypeId: TypeId | undefined = this.typeOfOperand(field);
      if (
        fieldTypeId !== undefined &&
        !this.isCopyType(fieldTypeId) &&
        this.interner.resolve(fieldTypeId).kind !== "Error"
      ) {
        const temp: LocalId = this.allocLocal(fieldTypeId);
        this.moveCount += 1;
        this.pushInstr({ kind: "Move", dest: place(temp), src: field.place });
        fields[i] = { kind: "Use", place: place(temp) };
        // The temp's ownership transfers into the payload at the
        // aggregate Assign that immediately follows — splice it from
        // the scope drops (same straight-line discipline as the
        // call-arg temps above; the payload's owner finalizes).
        this.removeLocalFromScopeDropsByLocal(temp);
      }
      this.removeLocalFromCurrentScopeDrops(field);
    }
  }

  /**
   * Mark by-value `Task[T]` call arguments as moved out of the
   * enclosing frame (Spec §12.1: `Task[T]` is a linear type whose
   * ownership is explicitly transferred by `await`, `cancel`, or
   * detach-style consumption).
   *
   * When a call argument is a bare local of `Task[T]` type and the
   * callee's corresponding parameter is a by-value parameter (not a
   * `ref` / `mut` / pointer), ownership moves into the callee: the
   * caller's stale copy is excluded from scope-exit finalization, which
   * would otherwise observe an unconsumed task and trip the
   * `Finalizer::finalize` linearity panic at runtime.
   *
   * @param args        - The lowered call arguments, in parameter order.
   * @param calleeDefId - The resolved callee, or `null` when indirect.
   */
  private markTaskArgsMovedOut(args: readonly Operand[], calleeDefId: DefId | null): void {
    if (calleeDefId === null) {
      return;
    }
    const sig: Signature = this.signatureChecker.signatureOf(calleeDefId);
    const count: number = Math.min(args.length, sig.params.length);
    for (let i: number = 0; i < count; i += 1) {
      const paramRepr: TypeRepr = sig.params[i]!.ty;
      if (paramRepr.kind === "Ref" || paramRepr.kind === "Ptr") {
        continue;
      }
      const arg: Operand = args[i]!;
      if (arg.kind !== "Use" || arg.place.projections.length !== 0) {
        continue;
      }
      if (!this.unwrapTaskPayload(this.typeOfOperand(arg)).ok) {
        continue;
      }
      this.removeLocalFromCurrentScopeDrops(arg);
    }
  }

  /**
   * Lower a `Return` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand` (always a null placeholder).
   */
  private lowerReturnExpr(expr: {
    readonly value: Expr | null;
    readonly span: SourceSpan;
  }): Operand {
    const valueOperand: Operand =
      expr.value !== null
        ? this.lowerExpr(expr.value, this.expectedReturnTypeId)
        : this.makeConstOperand({ kind: "Null", type: this.interner.intern(voidType()) });
    this.emitReturn(valueOperand, expr.span);
    this.finishBlock();
    // After a Return, allocate a fresh unreachable block to continue
    // lowering (any subsequent statements are dead code but still
    // need a block to live in).
    this.currentBlockId = this.allocBlockId();
    this.currentInstrs = [];
    return this.makeConstOperand({ kind: "Null", type: this.interner.intern(voidType()) });
  }

  /**
   * Lower a `Break` expression.
   *
   * Spec §7.3: `break value` writes into the enclosing loop's result
   * local, then jumps to that loop's exit block.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand` (`Never`).
   */
  private lowerBreakExpr(expr: {
    readonly label: string | null;
    readonly value: Expr | null;
    readonly span: SourceSpan;
  }): Operand {
    const loopScopeRes = this.findScopeWithBreakTarget(expr.label);
    if (loopScopeRes.ok) {
      const target: CfgScope = loopScopeRes.value;
      const breakTarget: BlockId | null = target.breakTarget;
      if (breakTarget !== null) {
        if (expr.value !== null && target.breakValueLocal !== null) {
          // The break-value local was allocated with the loop's result
          // type (the Phase 7 recorded break type, else the contextual
          // expected type). Threading it as the value's expected type
          // lets expected-type-directed lowerings (e.g. the §4.5
          // positional record-literal fill) resolve identically to the
          // Phase 7 check.
          const breakValueTy: TypeId | undefined = this.locals[target.breakValueLocal]?.type;
          const valueOperand: Operand = this.lowerExpr(expr.value, breakValueTy);
          this.emitAssign(place(target.breakValueLocal), { kind: "Use", operand: valueOperand });
        }
        // Finalize loop-body locals before leaving the loop (Spec §5.5).
        // Exclude the loop result local so the break value is not dropped.
        this.emitCleanupDropsThroughScope(target, target.breakValueLocal);
        this.emitGoto(breakTarget);
        this.finishBlock();
      }
    }
    this.currentBlockId = this.allocBlockId();
    this.currentInstrs = [];
    return this.makeConstOperand({ kind: "Null", type: this.interner.intern(neverType()) });
  }

  /**
   * Lower a `Continue` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerContinueExpr(expr: {
    readonly label: string | null;
    readonly span: SourceSpan;
  }): Operand {
    const loopScopeRes = this.findScopeWithContinueTarget(expr.label);
    if (loopScopeRes.ok && loopScopeRes.value.continueTarget !== null) {
      // Finalize this iteration's locals before the next (Spec §5.5).
      this.emitCleanupDropsThroughScope(loopScopeRes.value, null);
      this.emitGoto(loopScopeRes.value.continueTarget);
      this.finishBlock();
    }
    this.currentBlockId = this.allocBlockId();
    this.currentInstrs = [];
    return this.makeConstOperand({ kind: "Null", type: this.interner.intern(voidType()) });
  }

  /**
   * Find the loop scope that owns the break target for `label`.
   *
   * @param label - Loop label, or `null` for the innermost loop.
   * @returns The matching scope, or `null`.
   */
  private findScopeWithBreakTarget(label: string | null): LookupResult<CfgScope> {
    let curr: CfgScope | null = this.currentScope;
    while (curr !== null) {
      if (curr.breakTarget !== null) {
        if (label === null || curr.label === label) {
          return ok<CfgScope, NotFound>(curr);
        }
      }
      curr = curr.parent;
    }
    return notFound<CfgScope>();
  }

  /**
   * Find the loop scope that owns the continue target for `label`.
   *
   * @param label - Loop label, or `null` for the innermost loop.
   * @returns The matching scope, or `null`.
   */
  private findScopeWithContinueTarget(label: string | null): LookupResult<CfgScope> {
    let curr: CfgScope | null = this.currentScope;
    while (curr !== null) {
      if (curr.continueTarget !== null) {
        if (label === null || curr.label === label) {
          return ok<CfgScope, NotFound>(curr);
        }
      }
      curr = curr.parent;
    }
    return notFound<CfgScope>();
  }

  /**
   * Propagate a raised error: `Return` the payload when this function
   * declares `raises`, otherwise `Return` `Never` so C lowering emits
   * `aster_panic` (Spec §7.4 / Master Plan §17.9). Unhandled `handle`
   * arms use the same rule.
   *
   * @param errorOperand - The raised error value.
   */
  private emitRaisePropagation(errorOperand: Operand): void {
    if (this.defId !== null) {
      const sig: Signature = this.signatureChecker.signatureOf(this.defId);
      if (sig.raises.length > 0) {
        this.emitReturn(errorOperand);
        return;
      }
    }
    this.emitReturn(
      this.makeConstOperand({ kind: "Null", type: this.interner.intern(neverType()) }),
    );
  }

  /**
   * Lower a `Raise` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerRaiseExpr(expr: { readonly value: Expr; readonly span: SourceSpan }): Operand {
    const valueOperand: Operand = this.lowerExpr(expr.value);
    this.emitRaisePropagation(valueOperand);
    this.finishBlock();
    this.currentBlockId = this.allocBlockId();
    this.currentInstrs = [];
    return this.makeConstOperand({ kind: "Null", type: this.interner.intern(neverType()) });
  }

  /**
   * Lower a `Panic` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand` (Never-typed).
   */
  private lowerPanicExpr(expr: {
    readonly value: Expr | null;
    readonly span: SourceSpan;
  }): Operand {
    // A string-literal panic message rides to codegen on the
    // Never-typed Return operand as a `Str` const — the panic emission
    // sites in CStmtLowering read it and emit `aster_panic("<message>")`
    // verbatim. The previous form (lower the message for side effects,
    // discard it, return Null-of-Never) compiled every `panic "…"` to the
    // generic `"panic"` message. Non-literal messages keep the generic
    // form: the shared panic landing is a bare `goto` target that cannot
    // carry a runtime value.
    if (expr.value !== null && expr.value.kind === "StringLit") {
      const messageOperand: Operand = this.makeConstOperand({
        kind: "Str",
        value: expr.value.value,
        type: this.interner.intern(neverType()),
      });
      this.emitReturn(messageOperand);
      this.finishBlock();
      this.currentBlockId = this.allocBlockId();
      this.currentInstrs = [];
      return this.makeConstOperand({ kind: "Null", type: this.interner.intern(neverType()) });
    }
    if (expr.value !== null) {
      this.lowerExpr(expr.value);
    }
    // Emit a Return of null (the runtime panic handler aborts).
    this.emitReturn(
      this.makeConstOperand({ kind: "Null", type: this.interner.intern(neverType()) }),
    );
    this.finishBlock();
    this.currentBlockId = this.allocBlockId();
    this.currentInstrs = [];
    return this.makeConstOperand({ kind: "Null", type: this.interner.intern(neverType()) });
  }

  /**
   * Lower a `Try` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerTryExpr(expr: { readonly expr: Expr; readonly span: SourceSpan }): Operand {
    // `try expr`: lower the expression and propagate any raised error
    // as the result. The MIR representation is the same as a direct
    // call (the unwinder is invoked via the `unwind` field of `Call`).
    return this.lowerExpr(expr.expr);
  }

  /**
   * The `raises` payload type of an expression wrapped by `handle`
   * (Spec §7.6).
   *
   * Walks Phase 7 callee facts, then block tails, so `handle do
   * writer.write(...) end` resolves `IOError` instead of poison
   * `Error`.
   *
   * @param inner - The handled expression.
   * @returns The error payload TypeId.
   */
  private inferHandleErrorType(inner: Expr): TypeId {
    const fromCallee: LookupResult<TypeId> = this.raisesTypeOfExpr(inner);
    if (fromCallee.ok) {
      return fromCallee.value;
    }
    if (inner.kind === "Handle" || inner.kind === "Try") {
      return this.inferHandleErrorType(inner.expr);
    }
    // Spec §12.4 ("async and raises" / "handle across await"): the
    // `raises` effect of an `async fun ... raises E` is suspended inside
    // the task state machine and *yielded at the `await` site*, where it
    // must be intercepted via `handle`, mapped via `try`, or propagated
    // naturally. A `handle` / `try` wrapped around `await expr` therefore
    // resolves its error payload from the awaited expression (typically a
    // direct call to a raising `async fun`).
    //
    // The parser produces the dedicated `Await` node for keyword-position
    // `await` and the `UnaryOp { op: "await" }` form for operator-position
    // `await` (e.g. directly after `handle`); both lower identically (see
    // `inferExprType`'s UnaryOp / Await arms), so both must see through to
    // the awaited operand here. Skipping this leaves the unwind local
    // typed as the poison `Error` TypeRepr, which trips the F0906
    // poison-at-codegen ICE on any well-typed
    // `handle await async_call() ...` body. The `UnaryOp { op: "try" }`
    // form mirrors the dedicated `Try` node above (Spec §7.6: `try`
    // propagates its operand's error).
    if (inner.kind === "Await") {
      return this.inferHandleErrorType(inner.expr);
    }
    if (inner.kind === "UnaryOp" && (inner.op === "await" || inner.op === "try")) {
      return this.inferHandleErrorType(inner.operand);
    }
    if (inner.kind === "Block") {
      for (const stmt of inner.stmts) {
        if (stmt.kind === "Expr") {
          const nested: TypeId = this.inferHandleErrorType(stmt.expr);
          if (this.interner.resolve(nested).kind !== "Error") {
            return nested;
          }
        } else if (stmt.kind === "Let" || stmt.kind === "Var") {
          const nested: TypeId = this.inferHandleErrorType(stmt.init);
          if (this.interner.resolve(nested).kind !== "Error") {
            return nested;
          }
        }
      }
    }
    if (inner.kind === "Array") {
      for (const elem of inner.elems) {
        const nested: TypeId = this.inferHandleErrorType(elem);
        if (this.interner.resolve(nested).kind !== "Error") {
          return nested;
        }
      }
    }
    return this.interner.intern(errorType());
  }

  /**
   * `raises` payload of a Call / MethodCall from Phase 7 facts or the
   * callee signature.
   *
   * @param expr - Expression that may raise.
   * @returns The payload TypeId, or `NotFound` when the expression
   *          is not a resolved raising call.
   */
  private raisesTypeOfExpr(expr: Expr): LookupResult<TypeId> {
    const typing = this.typedBody?.exprTyping.get(expr);
    let calleeDefId: DefId | null = typing?.resolvedCalleeDefId ?? null;
    if (calleeDefId === null && expr.kind === "Call") {
      const savedPending: Place | null = this.pendingInstanceReceiver;
      const savedEnumPath: Path | null = this.pendingEnumVariantReceiverPath;
      this.pendingInstanceReceiver = null;
      this.pendingEnumVariantReceiverPath = null;
      const calleeRes = this.extractCalleeDefId(expr.callee);
      this.pendingInstanceReceiver = savedPending;
      this.pendingEnumVariantReceiverPath = savedEnumPath;
      calleeDefId = calleeRes.ok ? calleeRes.value : null;
    }
    if (calleeDefId === null && expr.kind === "MethodCall") {
      const methodName: string = expr.method.kind === "Name" ? expr.method.name : "_";
      const inherent = this.resolveInherentInstanceMethod(expr.receiver, methodName);
      if (inherent.ok) {
        calleeDefId = inherent.value;
      } else {
        const localBinding = this.lookupModuleScope("value", methodName);
        calleeDefId = localBinding.ok
          ? localBinding.value.defId
          : this.crossModuleStaticMethodResolver("", "", methodName);
      }
    }
    if (calleeDefId === null) {
      return notFound<TypeId>();
    }
    const sig: Signature = this.signatureChecker.signatureOf(calleeDefId);
    if (sig.raises.length === 0) {
      return notFound<TypeId>();
    }
    return ok<TypeId, NotFound>(this.interner.intern(sig.raises[0]!));
  }

  /**
   * Lower a `Handle` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerHandleExpr(expr: {
    readonly expr: Expr;
    readonly cases: readonly MatchCase[];
    readonly span: SourceSpan;
  }): Operand {
    const errTypeId: TypeId = this.inferHandleErrorType(expr.expr);
    const joinBlockId = this.allocBlockId();
    const unwindBlockId = this.allocBlockId();

    // Allocate the local where the unwinder places the raised error.
    // The type is the inner expression's `raises` payload (Spec §7.6),
    // not the poison `Error` TypeRepr.
    const errLocal = this.allocLocal(errTypeId);

    // Register the association in SignatureChecker so that CStmtLowering can find it
    if (this.defId !== null) {
      this.signatureChecker.unwindScrutinees.set(`${this.defId}::${unwindBlockId}`, errLocal);
    }

    // Push the unwind block to our state stack
    const prevUnwind = this.currentUnwindBlockId;
    this.currentUnwindBlockId = unwindBlockId;

    // Lower the success path, then type the result local from the
    // lowered operand (Phase 7 facts + callee return type). Allocating
    // this local as poison `Error` leaked F0906 into well-typed bodies.
    const innerOperand = this.lowerExpr(expr.expr);
    const resultTypeId: TypeId = this.refineLocalType(innerOperand, this.inferExprType(expr.expr));
    const resultLocal: LocalId = this.allocLocal(resultTypeId);

    // If the success path completes, store its result in resultLocal and jump to join
    this.emitAssign(place(resultLocal), { kind: "Use", operand: innerOperand });
    this.branchCount += 1;
    this.pushInstr({
      kind: "Branch",
      cond: this.makeConstOperand({ kind: "Bool", value: true }),
      then: makeBlockId(joinBlockId),
      else: makeBlockId(joinBlockId),
    });
    this.finishBlock();

    // Pop the unwind block (since we are out of the try/handle scope)
    this.currentUnwindBlockId = prevUnwind;

    // Now, lower the unwind block
    this.currentBlockId = unwindBlockId;
    this.currentInstrs = [];

    // Build the pattern matching chain on errLocal. Every arm's
    // pattern is tested for real (Master Plan §17.24 / Spec §7.6:
    // handle arms dispatch on the raised error's variant, and
    // uncovered arms are implicitly re-raised) — the first *matching*
    // arm runs, not the first arm.
    if (expr.cases.length > 0) {
      const caseBodyBlocks: number[] = [];
      for (let i = 0; i < expr.cases.length; i++) {
        caseBodyBlocks.push(this.allocBlockId());
      }

      const unhandledBlockId = this.allocBlockId();

      for (let i = 0; i < expr.cases.length; i++) {
        const c = expr.cases[i]!;
        let nextElse: BlockId;
        let nextTestBlockId: number | null = null;
        if (i + 1 < expr.cases.length) {
          nextTestBlockId = this.allocBlockId();
          nextElse = makeBlockId(nextTestBlockId);
        } else {
          nextElse = makeBlockId(unhandledBlockId);
        }
        // Guarded arms evaluate the guard (with the arm's pattern
        // bindings in scope) in a dedicated block reached only when
        // the variant matched; the guard result drives the branch to
        // the body (Spec §7.2 guard semantics).
        const guardBlockId: number | null = c.guard !== null ? this.allocBlockId() : null;
        const entryBlockId: number = guardBlockId ?? caseBodyBlocks[i]!;
        this.lowerPatternTest(
          c.pattern,
          { kind: "Use", place: place(errLocal) },
          errTypeId,
          makeBlockId(entryBlockId),
          nextElse,
          c.pattern.span,
        );
        if (guardBlockId !== null && c.guard !== null) {
          this.pushScope(null, null, null);
          const declaredBefore: number = this.currentScope.declaredLocals.length;
          this.bindPattern(c.pattern, errLocal, errTypeId);
          const guardCond: Operand = this.lowerGuardCondition(c.guard);
          this.branchCount += 1;
          // Guard-fail edge: drop the arm's pattern-bound locals
          // before continuing to the next arm (Spec §5.5 / §7.4).
          const boundLocals: readonly LocalId[] =
            this.currentScope.declaredLocals.slice(declaredBefore);
          const guardFailBlockId: number = this.allocBlockId();
          this.pushInstr({
            kind: "Branch",
            cond: guardCond,
            then: makeBlockId(caseBodyBlocks[i]!),
            else: makeBlockId(guardFailBlockId),
          });
          this.finishBlock();
          this.currentBlockId = guardFailBlockId;
          this.currentInstrs = [];
          this.emitDropsForDeclaredLocals(boundLocals, null);
          this.emitGoto(nextElse);
          this.finishBlock();
          // The arm body continues in the still-open guard scope.
          this.currentBlockId = caseBodyBlocks[i]!;
          this.currentInstrs = [];
        } else {
          this.currentBlockId = caseBodyBlocks[i]!;
          this.currentInstrs = [];
          this.pushScope(null, null, null);
          this.bindPattern(c.pattern, errLocal, errTypeId);
        }

        let bodyOperand: Operand = this.makeConstOperand({
          kind: "Null",
          type: this.interner.intern(voidType()),
        });
        for (let idx = 0; idx < c.body.length; idx++) {
          const stmt = c.body[idx]!;
          if (idx === c.body.length - 1 && stmt.kind === "Expr") {
            bodyOperand = this.lowerExpr(stmt.expr);
          } else {
            this.lowerStmt(stmt);
          }
        }

        this.emitAssign(place(resultLocal), { kind: "Use", operand: bodyOperand });
        this.removeLocalFromCurrentScopeDrops(bodyOperand);
        this.popScope();

        if (!this.isTerminated(this.currentInstrs)) {
          this.branchCount += 1;
          this.pushInstr({
            kind: "Branch",
            cond: this.makeConstOperand({ kind: "Bool", value: true }),
            then: makeBlockId(joinBlockId),
            else: makeBlockId(joinBlockId),
          });
          this.finishBlock();
        }
        // Continue the dispatch chain in the next arm's test block.
        if (nextTestBlockId !== null) {
          this.currentBlockId = nextTestBlockId;
          this.currentInstrs = [];
        }
      }

      // Unhandled variants: re-raise when the function declares `raises`,
      // otherwise abort (Spec §7.4 / Master Plan §17.9). Returning the
      // error enum from a non-raising `-> I32` function is F0903.
      this.currentBlockId = unhandledBlockId;
      this.currentInstrs = [];
      this.emitRaisePropagation({ kind: "Use", place: place(errLocal) });
      this.finishBlock();
    } else {
      this.emitRaisePropagation({ kind: "Use", place: place(errLocal) });
      this.finishBlock();
    }

    // Resume compilation from the join block
    this.currentBlockId = joinBlockId;
    this.currentInstrs = [];

    return { kind: "Use", place: place(resultLocal) };
  }

  /**
   * Lower an `Unsafe` block.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand` (the value of the trailing expression, or void).
   */
  private lowerUnsafeExpr(expr: {
    readonly body: readonly Stmt[];
    readonly span: SourceSpan;
  }): Operand {
    return this.lowerBlockExpr({ stmts: expr.body, span: expr.span });
  }

  /**
   * Lower an `Await` expression.
   *
   * Emits a `Suspend` instruction (the async runtime will resume at
   * `resumeBlock` when the awaited task completes).
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerAwaitExpr(expr: { readonly expr: Expr; readonly span: SourceSpan }): Operand {
    // `await async_call(...)` : Spec §12.1 — calling an `async fun`
    // returns `Task[T]`. Lower the call as a constructor dest, then
    // suspend. Without this, the Call dest is `T` and await is a
    // no-op (straight-line evaluation of the poll body).
    let innerOperand: Operand;
    if (expr.expr.kind === "Call" && this.callExprIsAsync(expr.expr)) {
      innerOperand = this.lowerCallExpr(expr.expr, true);
    } else {
      innerOperand = this.lowerExpr(expr.expr);
    }
    // Master Plan §12.1: `await expr` of `Task[T]` / async call yields `T`.
    const innerTypeId: TypeId = this.typeOfOperand(innerOperand);
    const awaitPayload: LookupResult<TypeId> = this.unwrapTaskPayload(innerTypeId);
    if (!awaitPayload.ok) {
      // `await` of a non-Task value is a lowering-contract
      // violation — the previous fallback silently returned the inner
      // operand (await as a no-op), masking the violation. The case the
      // old comment rationalized (Task.cancel/Task.poll internals
      // awaiting poll results) no longer exists: the sole `await` in
      // core/std awaits the cancellation task, whose operand IS a Task
      // (battery-verified 321/321 with this gate live).
      this.diagnostics.push({
        code: "E0400",
        message: `internal compiler error: await of a non-Task operand (${this.interner.resolve(innerTypeId).kind}); the previous lowering silently evaluated it as a no-op`,
        span: expr.span,
        trace: "Fatal MIR lowering error: Await of non-Task operand",
      });
      return innerOperand;
    }
    const resultTypeId: TypeId = awaitPayload.value;
    // Store the task in a local that survives across the Suspend yield.
    const taskLocal: LocalId = this.allocLocal(innerTypeId);
    this.emitAssign(place(taskLocal), { kind: "Use", operand: innerOperand });
    const resultLocal: LocalId = this.allocLocal(resultTypeId);
    // Master Plan §17.13 lowers each `async fun` / `async do` to a poll
    // machine, so `Suspend` is only for those. `await` in a synchronous
    // function (including `main`, which Spec §14.7.1 keeps strictly
    // synchronous) is the blocking join of Spec §14.7.1/§12.7.2 — no
    // resume state, no `F0905`.
    if (this.currentFunctionIsAsync()) {
      const resumeBlock: number = this.allocBlockId();
      this.suspendCount += 1;
      this.pushInstr({
        kind: "Suspend",
        resumeBlock: makeBlockId(resumeBlock),
        shielded: this.cancelShieldDepth > 0,
        span: expr.span,
      });
      this.finishBlock();
      this.currentBlockId = resumeBlock;
      this.currentInstrs = [];
    }
    if (this.awaitIntrinsicDefId !== null) {
      const nextBlock: number = this.allocBlockId();
      this.callCount += 1;
      this.pushInstr({
        kind: "Call",
        dest: place(resultLocal),
        func: {
          kind: "Const",
          value: { kind: "GlobalRef", defId: this.awaitIntrinsicDefId, type: innerTypeId },
        },
        args: [{ kind: "Use", place: place(taskLocal) }],
        next: makeBlockId(nextBlock),
        unwind: this.currentUnwindBlockId !== null ? makeBlockId(this.currentUnwindBlockId) : null,
        span: expr.span,
      });
      this.finishBlock();
      this.currentBlockId = nextBlock;
      this.currentInstrs = [];
    } else {
      this.emitAssign(place(resultLocal), {
        kind: "Use",
        operand: { kind: "Use", place: place(taskLocal) },
      });
    }
    return { kind: "Use", place: place(resultLocal) };
  }

  /**
   * Lower a `Spawn` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand` (a `Task[T]` local).
   */
  private lowerSpawnExpr(expr: { readonly expr: Expr; readonly span: SourceSpan }): Operand {
    // Master Plan §17.13: `spawn` of an async call is a constructor
    // plus executor registration, not eager evaluation of the poll
    // body. `spawn async do` is the same for the nested state machine.
    // Spec §12.2: while the operand lowers, every Borrow it emits
    // (receiver / reference args / async-block captures) captures
    // parent-frame storage into the spawned task — collect them for
    // the §12.2 depends boundary loans.
    const savedCollector = this.spawnCaptureCollector;
    const collector: { place: Place; mode: "Shared" | "Unique"; refTypeId: TypeId }[] = [];
    this.spawnCaptureCollector = collector;
    let innerOperand: Operand;
    try {
      if (expr.expr.kind === "Call" && this.callExprIsAsync(expr.expr)) {
        innerOperand = this.lowerCallExpr(expr.expr, true);
      } else {
        innerOperand = this.lowerExpr(expr.expr);
      }
    } finally {
      this.spawnCaptureCollector = savedCollector;
    }
    // Master Plan §14.8 item 4: owned (by-value) captures crossing the
    // thread boundary — the linked async-block/closure site's
    // `byReference: false` captures when the operand is that site's
    // value (move spawns record no capture borrows, so this is their
    // only crossing record).
    const transferredOwnedTypeIds: readonly TypeId[] =
      this.ownedCaptureTypesForSpawnOperand(innerOperand);
    // Master Plan §12.1 / Spec §12.1: `spawn expr` produces `Task[T]`.
    // Prefer the module-scope `struct Task[T]` when it shadows the
    // builtin intrinsic so `extend Task` methods (`cancel`, `poll`, …)
    // resolve and monomorphize against the same DefId.
    const innerTypeId: TypeId = this.typeOfOperand(innerOperand);
    const taskTypeId: TypeId = this.inferSpawnType(innerTypeId, expr.span);
    const taskLocal: LocalId = this.allocLocal(taskTypeId);
    // Emit a Call to the `spawn` intrinsic. The C codegen recognizes this
    // intrinsic and emits the proper task-construction + executor-
    // registration sequence: it allocates a ready-task frame, copies the
    // inner value into it, and calls `aster_spawn_task` to register the
    // task with the executor's join registry and worker queue (Master
    // Plan §17.13 / Spec §12.2). The resulting `Task[T]` fat pointer is
    // stored in taskLocal.
    if (this.spawnIntrinsicDefId !== null) {
      // Store the inner value in a local so it can be passed as a Call arg.
      const innerLocal: LocalId = this.allocLocal(innerTypeId);
      this.emitAssign(place(innerLocal), { kind: "Use", operand: innerOperand });
      const nextBlock: number = this.allocBlockId();
      this.callCount += 1;
      const callInstrIdx: number = this.currentInstrs.length;
      const callBlockId: number = this.currentBlockId;
      this.pushInstr({
        kind: "Call",
        dest: place(taskLocal),
        func: {
          kind: "Const",
          value: { kind: "GlobalRef", defId: this.spawnIntrinsicDefId, type: taskTypeId },
        },
        args: [{ kind: "Use", place: place(innerLocal) }],
        next: makeBlockId(nextBlock),
        unwind: this.currentUnwindBlockId !== null ? makeBlockId(this.currentUnwindBlockId) : null,
        span: expr.span,
      });
      // Record the spawn's depends constraint: one spawn-pinned
      // boundary loan per captured place, held by taskLocal (the
      // borrow checker consumes this site list), plus the §14.8 item 4
      // thread-safety crossing records (owned transfer types).
      if (collector.length > 0 || transferredOwnedTypeIds.length > 0) {
        this.spawnCaptureSites.push({
          taskLocalId: taskLocal,
          callBlockId,
          callInstrIdx,
          captures: collector,
          transferredOwnedTypeIds,
          span: expr.span,
        });
      }
      this.finishBlock();
      this.currentBlockId = nextBlock;
      this.currentInstrs = [];
    } else {
      // Fallback: if the spawn intrinsic DefId is not registered (e.g. in
      // unit tests that bypass Builtins), assign the inner value directly.
      this.emitAssign(place(taskLocal), { kind: "Use", operand: innerOperand });
    }
    return { kind: "Use", place: place(taskLocal) };
  }

  /**
   * Determine the owned (by-value) capture types crossing a `spawn`
   * boundary, by linking the spawn operand to its recorded async-block
   * or closure site (Master Plan §14.8 item 4).
   *
   * A spawn operand is (per Plan §13.3's form gate) an async do block,
   * an async-fun call, or a closure — each lowering records a site
   * whose value local the operand `Use` reads. When that site's
   * captures are by-value (`byReference: false`, move spawns — which
   * record no capture borrows), their types are the values transferred
   * into the task frame and the §14.8 item 4 Send gate must verify
   * them. By-reference captures ride the §12.2 borrow records instead,
   * and async-call operands receive their parameters through the
   * constructor call's own argument lowering (no owned captures here).
   *
   * @param innerOperand - The lowered spawn operand.
   * @returns The owned capture types crossing the boundary (empty when
   *          every capture crosses by reference or the operand is an
   *          async call).
   */
  private ownedCaptureTypesForSpawnOperand(innerOperand: Operand): readonly TypeId[] {
    if (innerOperand.kind !== "Use" || innerOperand.place.projections.length > 0) {
      return [];
    }
    const operandLocal: LocalId = innerOperand.place.local;
    for (const site of this.asyncBlockSites) {
      if (site.taskLocalId === operandLocal) {
        return this.expandOwnedCaptureTypes(site.captures, new Set<LocalId>());
      }
    }
    for (const site of this.closureSites) {
      if (site.closureLocalId === operandLocal) {
        return this.expandOwnedCaptureTypes(site.captures, new Set<LocalId>());
      }
    }
    return [];
  }

  /**
   * Owned types that actually cross a spawn boundary.
   *
   * A closure value's type is `Fn`, which does not carry the captures
   * (Master Plan §13.5.1.1). When a by-value capture is itself a
   * closure local recorded in {@link closureSites}, the types that
   * cross are that closure's own by-value captures.
   *
   * @param captures - Capture records of the spawned closure or async block.
   * @param seen     - Closure locals already expanded (cycle guard).
   * @returns The type ids the Send walk must inspect.
   */
  private expandOwnedCaptureTypes(
    captures: readonly ClosureCaptureMetadata[],
    seen: Set<LocalId>,
  ): TypeId[] {
    const out: TypeId[] = [];
    for (const cap of captures) {
      if (cap.byReference) {
        continue;
      }
      out.push(...this.expandOwnedLocal(cap.captureLocalId, cap.typeId, seen));
    }
    return out;
  }

  /**
   * Replace a closure local with the types stored in its environment.
   *
   * @param local  - Local that may be a closure value.
   * @param typeId - The local's type when it is not a recorded closure.
   * @param seen   - Closure locals already expanded.
   * @returns One or more type ids for the Send walk.
   */
  private expandOwnedLocal(local: LocalId, typeId: TypeId, seen: Set<LocalId>): TypeId[] {
    if (seen.has(local)) {
      return [];
    }
    for (const site of this.closureSites) {
      if (site.closureLocalId !== local) {
        continue;
      }
      seen.add(local);
      return this.expandOwnedCaptureTypes(site.captures, seen);
    }
    return [typeId];
  }

  /**
   * Build a `Task[T]` TypeId, preferring the concrete `struct Task`
   * (module-scope or `core`) so inherent methods share one DefId with
   * `extend Task`.
   *
   * @param resultTypeId - The task's result type `T`.
   * @returns Interned Task type.
   */
  private makeTaskType(resultTypeId: TypeId): TypeId {
    const concreteTaskRes = this.resolveConcreteShadowTypeDefId("Task");
    if (concreteTaskRes.ok) {
      const concreteTask: DefId = concreteTaskRes.value;
      const entry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(concreteTask);
      if (
        entry !== undefined &&
        (entry.kind === "struct" ||
          entry.kind === "opaqueType" ||
          entry.kind === "enum" ||
          entry.kind === "union")
      ) {
        return this.interner.intern({
          kind: "Struct",
          defId: concreteTask,
          args: [resultTypeId],
        });
      }
    }
    return this.interner.intern({ kind: "Task", result: resultTypeId });
  }

  /**
   * Payload `T` of `Task[T]`, whether encoded as `{ kind: "Task" }` or
   * the concrete `struct Task` (Master Plan §15.4).
   *
   * @param typeId - Candidate Task type.
   * @returns `ok(payload)` when `typeId` is a Task; `notFound` otherwise.
   */
  private unwrapTaskPayload(typeId: TypeId): LookupResult<TypeId> {
    const repr: TypeRepr = this.interner.resolve(typeId);
    if (repr.kind === "Task") {
      return ok<TypeId, NotFound>(repr.result);
    }
    if ((repr.kind === "Struct" || repr.kind === "Opaque") && repr.args.length > 0) {
      const entry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(repr.defId);
      if (entry !== undefined && entry.name === "Task") {
        return ok<TypeId, NotFound>(repr.args[0]!);
      }
    }
    return notFound<TypeId>();
  }

  /**
   * Surface type of `spawn expr` (Spec §12.2): `Task[T]`, without
   * wrapping an operand that is already a Task.
   *
   * @param innerTypeId - Type of the spawned expression.
   * @returns Interned `Task[T]`.
   */
  private inferSpawnType(innerTypeId: TypeId, span: SourceSpan): TypeId {
    const payload: LookupResult<TypeId> = this.unwrapTaskPayload(innerTypeId);
    if (payload.ok) {
      return this.makeTaskType(payload.value);
    }
    // Phase 7's Plan §13.3 form gate (E0643) guarantees every Spawn that
    // reaches Phase 8 has an `async do` block or async-fun-call operand,
    // and both produce `Task[T]` (Spec §12.1 call-site wrap / §12.2). A
    // non-Task, non-Error operand here means that gate or the wrap broke.
    // The previous behaviour silently wrapped ANY operand into Task[T] —
    // fail closed instead.
    const innerRepr: TypeRepr = this.interner.resolve(innerTypeId);
    if (innerRepr.kind === "Error") {
      return innerTypeId;
    }
    this.diagnostics.push({
      code: "E0400",
      message: `internal compiler error: spawn operand has non-Task type kind=${innerRepr.kind} — Phase 7's async-form gate should have rejected it (Plan §13.3)`,
      span,
      trace: "Fatal MIR lowering error: spawn operand violates the async-form invariant",
    });
    return this.makeTaskType(innerTypeId);
  }

  /**
   * Surface type of `await expr` (Spec §12.1): `T` from `Task[T]`, or
   * the operand type when it is not a Task.
   *
   * @param innerTypeId - Type of the awaited expression.
   * @returns Payload `T`, or `innerTypeId` when not a Task.
   */
  private inferAwaitType(innerTypeId: TypeId): TypeId {
    const payload: LookupResult<TypeId> = this.unwrapTaskPayload(innerTypeId);
    return payload.ok ? payload.value : innerTypeId;
  }

  /**
   * Resolve a prelude-shadowing core type (`Task`, `MutBypass`, …) to its
   * concrete non-builtin DefId. Checks the local module scope first, then
   * `core`'s registered namespace (Spec §6.2 / Master Plan §15.4).
   *
   * @param name - The type name.
   * @returns The concrete DefId, or `null` if only the builtin exists.
   */
  private resolveConcreteShadowTypeDefId(name: string): LookupResult<DefId> {
    const localBinding = this.lookupModuleScope("type", name);
    if (localBinding.ok && !isBuiltinDefId(localBinding.value.defId)) {
      return ok<DefId, NotFound>(localBinding.value.defId);
    }
    const coreScope = this.signatureChecker.defTableRef.lookupModuleNamespace("core");
    if (coreScope !== undefined) {
      const coreBinding = coreScope.lookupLocal("type", name);
      if (coreBinding !== null && !isBuiltinDefId(coreBinding.defId)) {
        return ok<DefId, NotFound>(coreBinding.defId);
      }
    }
    return notFound<DefId>();
  }

  /**
   * Lower a `Closure` expression.
   *
   * Per Master Plan §17.7, every `Closure` AST node compiles to a
   * closure struct typedef instance + an env struct + an exec
   * function. The CfgBuilder's role is to:
   *
   *  1. Resolve the closure's `Fn` type from Phase 7 typed-body facts.
   *  2. Collect ALL captures (reads AND writes). Writes are captured
   *     by Unique borrow; reads are captured by Shared borrow.
   *  3. Emit `Borrow` instructions into per-capture temp locals in
   *     the enclosing function's MIR.
   *  4. Allocate the closure local with the resolved Fn type.
   *  5. Lower the closure body AST to MIR via a nested CfgBuilder
   *     (the body's locals include one env-mapped local per capture).
   *  6. Emit a placeholder `Assign Const Null` of the Fn type to the
   *     closure local. The C codegen replaces this with the proper
   *     closure struct literal at the placeholder site.
   *  7. Record a {@link ClosureSiteMetadata} in the per-function
   *     closure sites accumulator so the C codegen can synthesize the
   *     env struct typedef + exec function definition.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand` — a `Use` of the closure local.
   */
  private lowerClosureExpr(expr: {
    readonly moveCapture: boolean;
    readonly params: import("../phase3_parser/AstNodes").ParamList;
    readonly retType: TypeNode | null;
    readonly body: import("../phase3_parser/AstNodes").ClosureBody;
    readonly span: SourceSpan;
  }): Operand {
    // 1. Build the set of closure parameter names so capture-collection
    //    can exclude them (parameters are NOT captures).
    const paramNames: Set<string> = new Set();
    for (const p of expr.params.params) {
      if (p.kind === "Regular" && p.name.kind === "Name") {
        paramNames.add(p.name.name);
      }
    }

    // 2. Collect captures. Writes (Assign targets that name outer
    //    locals) are Unique-captured; reads-only are Shared-captured.
    const uniqueCaptureNames: string[] = this.collectClosureUniqueCaptures(expr.body, paramNames);
    const uniqueCaptureSet: Set<string> = new Set(uniqueCaptureNames);
    const readCaptureNames: string[] = this.collectClosureReadCaptures(
      expr.body,
      paramNames,
      uniqueCaptureSet,
    );

    // 3. Resolve the closure's Fn type from Phase 7 typed-body facts.
    //    The Fn type carries the parameter TypeIds and return TypeId
    //    needed to declare the env struct fields and the exec function
    //    signature.
    const closureExprAsExpr = expr as unknown as Expr;
    const fnTypeId: TypeId = this.inferExprType(closureExprAsExpr);
    const fnRepr: TypeRepr = this.interner.resolve(fnTypeId);
    const paramTypeIds: TypeId[] = fnRepr.kind === "Fn" ? [...fnRepr.params] : [];
    const returnTypeId: TypeId =
      fnRepr.kind === "Fn" ? fnRepr.ret : this.interner.intern(voidType());
    const raisesTypeIds: TypeId[] = fnRepr.kind === "Fn" ? [...fnRepr.raises] : [];

    // 4. Emit capture borrows into enclosing-function capture temps.
    //    Each temp is a Ref<T> (a pointer to the captured variable).
    const captures: ClosureCaptureMetadata[] = [];
    for (const captureName of uniqueCaptureNames) {
      const capturedLocal: LocalId | undefined = this.lookupLocal(captureName);
      if (capturedLocal === undefined) {
        continue;
      }
      const capturedDecl: LocalDecl | undefined = this.locals[capturedLocal];
      const capturedType: TypeId =
        capturedDecl !== undefined ? capturedDecl.type : this.interner.intern(errorType());
      // Unique-captures emit a Unique borrow so the LoanTracker sees
      // the simultaneous write capture (Spec §9.7.6).
      const refTypeId: TypeId = this.interner.intern({
        kind: "Ref",
        inner: capturedType,
        mutable: false,
      });
      const captureTemp: LocalId = this.allocLocal(refTypeId, expr.span);
      this.emitBorrow(place(captureTemp), place(capturedLocal), "Unique", expr.span);
      captures.push({
        name: captureName,
        captureLocalId: captureTemp,
        typeId: capturedType,
        byReference: true,
        mode: "Unique",
      });
    }
    for (const captureName of readCaptureNames) {
      if (uniqueCaptureSet.has(captureName)) {
        continue;
      }
      const capturedLocal: LocalId | undefined = this.lookupLocal(captureName);
      if (capturedLocal === undefined) {
        continue;
      }
      const capturedDecl: LocalDecl | undefined = this.locals[capturedLocal];
      const capturedType: TypeId =
        capturedDecl !== undefined ? capturedDecl.type : this.interner.intern(errorType());
      // Shared-captures emit a Shared borrow so multiple closures can
      // simultaneously read the same outer variable.
      const refTypeId: TypeId = this.interner.intern({
        kind: "Ref",
        inner: capturedType,
        mutable: false,
      });
      const captureTemp: LocalId = this.allocLocal(refTypeId, expr.span);
      this.emitBorrow(place(captureTemp), place(capturedLocal), "Shared", expr.span);
      captures.push({
        name: captureName,
        captureLocalId: captureTemp,
        typeId: capturedType,
        byReference: true,
        mode: "Shared",
      });
    }

    // 5. Allocate the closure local with the Fn type. The C codegen
    //    emits this as the closure struct typedef.
    const closureLocal: LocalId = this.allocLocal(fnTypeId, expr.span);

    // 6. Lower the closure body AST to MIR via a nested CfgBuilder.
    //    The nested builder sets up env-mapped locals for each
    //    capture and parameter locals for each declared parameter.
    const closureIndex: number = this.nextClosureIndex;
    this.nextClosureIndex += 1;
    const nested: NestedBodyLowering = this.lowerClosureBody(
      expr,
      captures,
      paramTypeIds,
      returnTypeId,
    );

    // 7. Record the closure site metadata for the C codegen (plus the
    //    nested borrow-analysis inputs the borrow checker consumes).
    this.closureSites.push({
      closureIndex,
      closureLocalId: closureLocal,
      captures,
      paramTypeIds,
      returnTypeId,
      raisesTypeIds,
      moveCapture: expr.moveCapture,
      span: expr.span,
      bodyMir: nested.bodyMir,
      analysisProviders: nested.analysisProviders,
      borrowSites: nested.borrowSites,
      nestedClosureSites: nested.closureSites,
      nestedAsyncBlockSites: nested.asyncBlockSites,
      nestedSpawnCaptureSites: nested.spawnCaptureSites,
      diagnostics: nested.diagnostics,
    });

    // 8. Emit the placeholder Assign of Const Null. The C codegen
    //    detects this pattern (Fn-typed local assigned Const Null)
    //    and replaces it with the proper closure struct literal.
    this.emitAssign(place(closureLocal), {
      kind: "Null",
      type: fnTypeId,
    });

    return { kind: "Use", place: place(closureLocal) };
  }

  /**
   * Lower the closure body AST to MIR via a nested {@link CfgBuilder}.
   *
   * The nested builder:
   *  - Allocates one env-mapped local per capture (typed `T`, bound
   *    to `_c->_cap_<name>` via `envMapping`).
   *  - Allocates one parameter local per declared closure parameter
   *    (typed as declared, named after the parameter).
   *  - Lowers the closure body AST as the function body.
   *
   * The resulting MirBody is stored in the {@link ClosureSiteMetadata}
   * so the C codegen can lower it to the body of the static exec
   * function.
   *
   * @param expr           - The closure expression.
   * @param captures       - The capture metadata (already lowered
   *                          into enclosing-function temp locals).
   * @param paramTypeIds   - The closure's parameter TypeIds.
   * @param returnTypeId    - The closure's return TypeId.
   * @returns The nested body lowering result (MIR + borrow-analysis
   *          inputs for the borrow checker).
   */
  private lowerClosureBody(
    expr: {
      readonly moveCapture: boolean;
      readonly params: import("../phase3_parser/AstNodes").ParamList;
      readonly retType: TypeNode | null;
      readonly body: import("../phase3_parser/AstNodes").ClosureBody;
      readonly span: SourceSpan;
    },
    captures: readonly ClosureCaptureMetadata[],
    paramTypeIds: readonly TypeId[],
    returnTypeId: TypeId,
  ): NestedBodyLowering {
    // Construct a synthetic FunDecl for the nested CfgBuilder. The
    // FunDecl carries the closure's parameter list and return type so
    // the standard `build()` path can lower the body uniformly.
    const paramList: import("../phase3_parser/AstNodes").ParamList = expr.params;
    const retTypeNode: TypeNode | null = expr.retType;
    const syntheticDecl: FunDecl = {
      kind: "Fun",
      modifiers: [],
      name: { kind: "Name", name: `_closure_body`, span: expr.span },
      generics: null,
      params: paramList,
      givenParams: null,
      raises: [],
      retType: retTypeNode,
      whereClauses: [],
      attributes: [],
      body: expr.body,
      span: expr.span,
    };

    const nestedBuilder: CfgBuilder = new CfgBuilder(
      syntheticDecl,
      this.interner,
      this.signatureChecker,
      this.moduleScope,
      this.extendStaticMethods,
      this.crossModuleStaticMethodResolver,
      this.extendInstanceMethods,
      this.defId,
      this.conformanceWitnesses,
      this.typedBody,
      this.originModuleCalleeResolver,
    );

    // Override the return-slot type with the closure's declared
    // return type so the closure body's `Return` instruction produces
    // the correct type. (The synthetic FunDecl's `retType` carries
    // the AST form; interning it via the signature checker would
    // duplicate Phase 7's work and might re-resolve generics
    // incorrectly. We already have the canonical TypeId from the
    // closure's Fn type.)
    const returnLocal: LocalDecl = nestedBuilder.locals[0]!;
    if (returnLocal !== undefined) {
      // Replace the return slot's type with the closure's return type.
      // The locals array is `readonly`, so we rebuild the array.
      const newReturnLocal: LocalDecl = {
        id: returnLocal.id,
        type: returnTypeId,
        mutable: false,
      };
      nestedBuilder.locals[0] = newReturnLocal;
    }
    // Phase 7 closure isolation: the nested builder inherited the
    // ENCLOSING function's `expectedReturnTypeId` (and raises/Result
    // context) because it was constructed with the enclosing
    // function's `defId`. This caused the closure body's trailing
    // expression to be lowered with the enclosing function's return
    // type (e.g. `Result[File, IOError]` for `File.open`), producing a
    // Result-wrapped return value even when the closure declared a
    // plain `-> I32`. Override it here with the closure's own return
    // type so the body's implicit return produces the correct value
    // (e.g. a bare `int32_t`, not a `Result` struct literal).
    nestedBuilder.setExpectedReturnTypeForClosure(returnTypeId);

    // Patch the parameter locals' types with the canonical TypeIds
    // from the closure's Fn type. Phase 7's typed-body facts don't
    // apply to the synthetic FunDecl, so we patch the locals directly.
    for (let i = 0; i < paramTypeIds.length; i += 1) {
      const paramIdx = i + 1; // local 0 is the return slot
      const paramLocal: LocalDecl | undefined = nestedBuilder.locals[paramIdx];
      if (paramLocal !== undefined) {
        nestedBuilder.locals[paramIdx] = {
          id: paramLocal.id,
          type: paramTypeIds[i]!,
          mutable: paramLocal.mutable,
          ...(paramLocal.span !== undefined ? { span: paramLocal.span } : {}),
        };
      }
    }

    // Inject env-mapped capture locals. These locals don't appear in
    // the synthetic FunDecl's parameter list; we add them as additional
    // locals AFTER the parameter locals. They bind the capture name to
    // `_c->_cap_<name>` so the closure body's references to the
    // captured variable resolve to env-field accesses.
    //
    // To do this, we directly manipulate the nested builder's locals
    // array and current scope (both are private, but we're inside the
    // same class so we can access them).
    for (const cap of captures) {
      // The env field name is mangled with `sanitizeCIdent`-style
      // normalization (the C codegen mirrors this on the env-struct
      // typedef side). We use a stable identifier derived from the
      // capture name; the same identifier appears in the env struct
      // field name (`_cap_<sanitized>`) emitted by CClosureLowering.
      const fieldName: string = `_cap_${sanitizeCaptureIdent(cap.name)}`;
      // Allocate the env-mapped local inside the nested builder. We
      // use the builder's own allocEnvMappedLocal via reflection since
      // the method is private.
      const envLocalId: LocalId = nestedBuilder.allocEnvMappedLocalInternal(
        cap.typeId,
        "_c",
        fieldName,
        cap.byReference,
      );
      // Bind the capture name to the env-mapped local in the nested
      // builder's root scope.
      nestedBuilder.bindCaptureNameInternal(cap.name, envLocalId);
    }

    // Lower the body using the nested builder.
    const bodyMir: MirBody = nestedBuilder.buildInternal();
    return {
      bodyMir,
      analysisProviders: nestedBuilder.moveAnalysisProviders(),
      borrowSites: nestedBuilder.borrowSitesRef,
      closureSites: nestedBuilder.closureSitesRef,
      asyncBlockSites: nestedBuilder.asyncBlockSitesRef,
      spawnCaptureSites: nestedBuilder.spawnCaptureSitesRef,
      captureEnvLocals: [],
      diagnostics: nestedBuilder.diagnosticsRef,
    };
  }

  /**
   * Internal helper exposed for the enclosing-function builder's
   * `lowerClosureBody` to inject env-mapped locals into the nested
   * builder's locals array. The method is `private` at the source
   * level but accessible across CfgBuilder instances (TypeScript
   * `private` is a type-system check, not a runtime isolation).
   */
  private allocEnvMappedLocalInternal(
    typeId: TypeId,
    envVarName: string,
    fieldName: string,
    byReference: boolean,
  ): LocalId {
    return this.allocEnvMappedLocal(typeId, envVarName, fieldName, byReference);
  }

  /**
   * Internal helper exposed for the enclosing-function builder's
   * `lowerClosureBody` to bind a capture name in the nested builder's
   * current (root) scope.
   */
  private bindCaptureNameInternal(name: string, localId: LocalId): void {
    this.currentScope.bindings.set(name, localId);
    this.currentScope.declaredLocals.push(localId);
  }

  /**
   * Internal helper exposed for `lowerClosureBody` so the nested
   * builder can drive the standard `build()` path while still being
   * able to inject env-mapped locals before lowering starts.
   */
  private buildInternal(): MirBody {
    return this.build();
  }

  /**
   * Internal helper exposed for `lowerClosureBody` to override the
   * nested builder's `expectedReturnTypeId` with the closure's own
   * declared return type (Phase 7 closure isolation).
   *
   * The nested builder is constructed with the enclosing function's
   * `defId`, so its `expectedReturnTypeId` defaults to the enclosing
   * function's return type (which may carry `raises` / `Result`
   * wrapping). This override ensures the closure body's trailing
   * expression is lowered against the closure's own return type, so
   * the implicit return produces the correct value (e.g. a bare
   * `int32_t` for `-> I32`, not a `Result[File, IOError]` struct
   * literal inherited from the enclosing `File.open` function).
   *
   * @param returnTypeId - The closure's canonical return `TypeId`.
   */
  private setExpectedReturnTypeForClosure(returnTypeId: TypeId): void {
    this.expectedReturnTypeId = returnTypeId;
  }

  /**
   * Collect free variable names uniquely (mutably) captured by a
   * closure body — Assign targets that are not closure parameters
   * (Spec §9.7.6).
   *
   * @param body       - The closure body.
   * @param paramNames - Closure parameter names (not captures).
   * @returns Ordered unique capture names.
   */
  private collectClosureUniqueCaptures(
    body: import("../phase3_parser/AstNodes").ClosureBody,
    paramNames: ReadonlySet<string>,
  ): string[] {
    const captures: string[] = [];
    const seen: Set<string> = new Set();
    const localBound: Set<string> = new Set(paramNames);
    const considerAssign = (target: Expr): void => {
      if (target.kind === "Path" && target.path.segments.length >= 1) {
        const name: string = target.path.segments[0]!.name;
        if (!localBound.has(name) && !seen.has(name)) {
          seen.add(name);
          captures.push(name);
        }
      }
    };
    const walkExpr = (e: Expr): void => {
      if (e.kind === "Assign") {
        considerAssign(e.target);
        walkExpr(e.value);
        return;
      }
      if (e.kind === "Block") {
        for (const s of e.stmts) {
          walkStmt(s);
        }
        return;
      }
      if (e.kind === "BinOp") {
        walkExpr(e.lhs);
        walkExpr(e.rhs);
        return;
      }
      if (e.kind === "UnaryOp") {
        walkExpr(e.operand);
        return;
      }
      if (e.kind === "Call") {
        walkExpr(e.callee);
        for (const a of e.args) {
          walkExpr(a.expr);
        }
        return;
      }
      if (e.kind === "MethodCall") {
        walkExpr(e.receiver);
        for (const a of e.args) {
          walkExpr(a.expr);
        }
        return;
      }
      if (e.kind === "If") {
        if (e.condition.kind === "Expr") {
          walkExpr(e.condition.expr);
        } else {
          walkExpr(e.condition.init);
        }
        for (const s of e.thenBody) {
          walkStmt(s);
        }
        for (const elif of e.elseIfs) {
          if (elif.condition.kind === "Expr") {
            walkExpr(elif.condition.expr);
          } else {
            walkExpr(elif.condition.init);
          }
          for (const s of elif.thenBody) {
            walkStmt(s);
          }
        }
        if (e.elseBody !== null) {
          for (const s of e.elseBody) {
            walkStmt(s);
          }
        }
        return;
      }
      if (e.kind === "Match") {
        walkExpr(e.scrutinee);
        for (const c of e.cases) {
          if (c.guard !== null) {
            walkExpr(c.guard);
          }
          for (const s of c.body) {
            walkStmt(s);
          }
        }
        return;
      }
      if (e.kind === "While") {
        if (e.condition.kind === "Expr") {
          walkExpr(e.condition.expr);
        } else {
          walkExpr(e.condition.init);
        }
        for (const s of e.body) {
          walkStmt(s);
        }
        return;
      }
      if (e.kind === "Loop") {
        for (const s of e.body) {
          walkStmt(s);
        }
        return;
      }
      if (e.kind === "For") {
        walkExpr(e.iterable);
        for (const s of e.body) {
          walkStmt(s);
        }
        return;
      }
      if (e.kind === "Return") {
        if (e.value !== null) {
          walkExpr(e.value);
        }
        return;
      }
      if (e.kind === "Break") {
        if (e.value !== null) {
          walkExpr(e.value);
        }
        return;
      }
      if (e.kind === "FieldAccess") {
        walkExpr(e.base);
        return;
      }
      if (e.kind === "Index") {
        walkExpr(e.base);
        walkExpr(e.index);
        return;
      }
      if (e.kind === "Deref") {
        walkExpr(e.expr);
        return;
      }
      if (e.kind === "Tuple") {
        for (const el of e.elems) {
          walkExpr(el);
        }
        return;
      }
      if (e.kind === "StructExpr" || e.kind === "AnonStruct") {
        for (const f of e.fields) {
          if (f.value !== null) {
            walkExpr(f.value);
          }
        }
        return;
      }
      if (e.kind === "Array") {
        for (const el of e.elems) {
          walkExpr(el);
        }
        return;
      }
      if (e.kind === "Cast") {
        walkExpr(e.expr);
        return;
      }
      if (e.kind === "Pipeline") {
        walkExpr(e.lhs);
        walkExpr(e.rhs);
        return;
      }
      if (e.kind === "Range") {
        walkExpr(e.start);
        walkExpr(e.finish);
        return;
      }
      if (e.kind === "Unsafe") {
        for (const s of e.body) {
          walkStmt(s);
        }
        return;
      }
      if (e.kind === "Panic") {
        if (e.value !== null) {
          walkExpr(e.value);
        }
        return;
      }
      if (e.kind === "Closure") {
        // Nested closures within closures are not currently supported.
        // Walk the body to collect any reads from outer-outer scope.
        for (const p of e.params.params) {
          if (p.kind === "Regular" && p.name.kind === "Name") {
            localBound.add(p.name.name);
          }
        }
        if (e.body.kind === "Expr") {
          walkExpr(e.body.expr);
        } else {
          for (const s of e.body.stmts) {
            walkStmt(s);
          }
        }
        return;
      }
      // Path, Int, Float, Bool, Char, Str, Bytes, Null, Grouped,
      // Ctor, MacroInvocation — no recursive walk needed.
    };
    const walkStmt = (s: Stmt): void => {
      if (s.kind === "Let" || s.kind === "Var") {
        if (s.pattern.kind === "Ident") {
          localBound.add(s.pattern.name);
        }
        walkExpr(s.init);
      } else if (s.kind === "Expr" || s.kind === "Defer") {
        walkExpr(s.expr);
      }
      // While, Loop, For, If, Return, Break, Unsafe, Match are Expr kinds,
      // reachable via the "Expr" stmt kind above — no Stmt-level handling needed.
    };
    if (body.kind === "Expr") {
      walkExpr(body.expr);
    } else {
      for (const s of body.stmts) {
        walkStmt(s);
      }
    }
    return captures;
  }

  /**
   * Collect free variable names that are READ (but not written) by a
   * closure body — `Path` reads that name outer locals not declared
   * in the closure body and not closure parameters.
   *
   * Read-only captures use `Shared` borrow so multiple closures can
   * simultaneously read the same outer variable (Master Plan §17.7 /
   * Spec §9.7.6). Variables already in the `uniqueCaptures` set are
   * excluded (their writes already issued a Unique borrow that
   * covers the read as well).
   *
   * @param body             - The closure body.
   * @param paramNames       - Closure parameter names (not captures).
   * @param uniqueCaptures   - Names already captured by Unique borrow
   *                            (collected by {@link collectClosureUniqueCaptures}).
   * @returns Ordered unique read-capture names (excluding uniqueCaptures).
   */
  private collectClosureReadCaptures(
    body: import("../phase3_parser/AstNodes").ClosureBody,
    paramNames: ReadonlySet<string>,
    uniqueCaptures: ReadonlySet<string>,
  ): string[] {
    const captures: string[] = [];
    const seen: Set<string> = new Set();
    const localBound: Set<string> = new Set(paramNames);
    const considerPath = (e: Expr): void => {
      // `rx.recv()` parses as `Call(Path(rx, recv), [])`, not MethodCall.
      // The first segment is the receiver local and must be captured
      // (Spec §8.4 / Master Plan §17.7 / §17.13).
      if (e.kind === "Path" && e.path.segments.length >= 1) {
        const name: string = e.path.segments[0]!.name;
        // Skip closure parameters and locals declared inside the body.
        // Skip variables already captured by Unique borrow (those are
        // covered by the write capture's loan).
        if (!localBound.has(name) && !seen.has(name) && !uniqueCaptures.has(name)) {
          seen.add(name);
          captures.push(name);
        }
      }
    };
    const walkExpr = (e: Expr): void => {
      // Path reads (variables used as values).
      considerPath(e);
      if (e.kind === "Assign") {
        walkExpr(e.value);
        return;
      }
      if (e.kind === "Block") {
        for (const s of e.stmts) {
          walkStmt(s);
        }
        return;
      }
      if (e.kind === "BinOp") {
        walkExpr(e.lhs);
        walkExpr(e.rhs);
        return;
      }
      if (e.kind === "UnaryOp") {
        walkExpr(e.operand);
        return;
      }
      if (e.kind === "Call") {
        walkExpr(e.callee);
        for (const a of e.args) {
          walkExpr(a.expr);
        }
        return;
      }
      if (e.kind === "MethodCall") {
        walkExpr(e.receiver);
        for (const a of e.args) {
          walkExpr(a.expr);
        }
        return;
      }
      if (e.kind === "If") {
        if (e.condition.kind === "Expr") {
          walkExpr(e.condition.expr);
        } else {
          walkExpr(e.condition.init);
        }
        for (const s of e.thenBody) {
          walkStmt(s);
        }
        for (const elif of e.elseIfs) {
          if (elif.condition.kind === "Expr") {
            walkExpr(elif.condition.expr);
          } else {
            walkExpr(elif.condition.init);
          }
          for (const s of elif.thenBody) {
            walkStmt(s);
          }
        }
        if (e.elseBody !== null) {
          for (const s of e.elseBody) {
            walkStmt(s);
          }
        }
        return;
      }
      if (e.kind === "Match") {
        walkExpr(e.scrutinee);
        for (const c of e.cases) {
          if (c.guard !== null) {
            walkExpr(c.guard);
          }
          for (const s of c.body) {
            walkStmt(s);
          }
        }
        return;
      }
      if (e.kind === "While") {
        if (e.condition.kind === "Expr") {
          walkExpr(e.condition.expr);
        } else {
          walkExpr(e.condition.init);
        }
        for (const s of e.body) {
          walkStmt(s);
        }
        return;
      }
      if (e.kind === "Loop") {
        for (const s of e.body) {
          walkStmt(s);
        }
        return;
      }
      if (e.kind === "For") {
        walkExpr(e.iterable);
        for (const s of e.body) {
          walkStmt(s);
        }
        return;
      }
      if (e.kind === "Return") {
        if (e.value !== null) {
          walkExpr(e.value);
        }
        return;
      }
      if (e.kind === "Break") {
        if (e.value !== null) {
          walkExpr(e.value);
        }
        return;
      }
      if (e.kind === "FieldAccess") {
        walkExpr(e.base);
        return;
      }
      if (e.kind === "Index") {
        walkExpr(e.base);
        walkExpr(e.index);
        return;
      }
      if (e.kind === "Deref") {
        walkExpr(e.expr);
        return;
      }
      if (e.kind === "Tuple") {
        for (const el of e.elems) {
          walkExpr(el);
        }
        return;
      }
      if (e.kind === "StructExpr" || e.kind === "AnonStruct") {
        for (const f of e.fields) {
          if (f.value !== null) {
            walkExpr(f.value);
          }
        }
        return;
      }
      if (e.kind === "Array") {
        for (const el of e.elems) {
          walkExpr(el);
        }
        return;
      }
      if (e.kind === "Cast") {
        walkExpr(e.expr);
        return;
      }
      if (e.kind === "Pipeline") {
        walkExpr(e.lhs);
        walkExpr(e.rhs);
        return;
      }
      if (e.kind === "Range") {
        walkExpr(e.start);
        walkExpr(e.finish);
        return;
      }
      if (e.kind === "Unsafe") {
        for (const s of e.body) {
          walkStmt(s);
        }
        return;
      }
      if (e.kind === "Panic") {
        if (e.value !== null) {
          walkExpr(e.value);
        }
        return;
      }
      if (e.kind === "Closure") {
        for (const p of e.params.params) {
          if (p.kind === "Regular" && p.name.kind === "Name") {
            localBound.add(p.name.name);
          }
        }
        if (e.body.kind === "Expr") {
          walkExpr(e.body.expr);
        } else {
          for (const s of e.body.stmts) {
            walkStmt(s);
          }
        }
        return;
      }
      // Path, Int, Float, Bool, Char, Str, Bytes, Null, Grouped,
      // Ctor, MacroInvocation — no recursive walk needed.
    };
    const walkStmt = (s: Stmt): void => {
      if (s.kind === "Let" || s.kind === "Var") {
        if (s.pattern.kind === "Ident") {
          localBound.add(s.pattern.name);
        }
        walkExpr(s.init);
      } else if (s.kind === "Expr" || s.kind === "Defer") {
        walkExpr(s.expr);
      }
      // While, Loop, For, If, Return, Break, Unsafe, Match are Expr kinds,
      // reachable via the "Expr" stmt kind above — no Stmt-level handling needed.
    };
    if (body.kind === "Expr") {
      walkExpr(body.expr);
    } else {
      for (const s of body.stmts) {
        walkStmt(s);
      }
    }
    return captures;
  }

  /**
   * Lower an `AsyncBlock` expression (`async do ... end`).
   *
   * Master Plan §17.13: an `async do` is an anonymous state machine.
   * The enclosing function receives a `Task[T]` handle; the body is
   * lowered via a nested {@link CfgBuilder} (captures become
   * constructor parameters, analogous to closures in §17.7). The
   * placeholder `Assign Const Null` of the Task type is replaced by
   * C codegen with a call to the generated constructor.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand` — a `Use` of the Task local.
   */
  private lowerAsyncBlockExpr(expr: {
    readonly moveCapture: boolean;
    readonly body: readonly Stmt[];
    readonly span: SourceSpan;
  }): Operand {
    const closureBody: import("../phase3_parser/AstNodes").ClosureBody = {
      kind: "Block",
      stmts: expr.body,
      span: expr.span,
    };
    const paramNames: Set<string> = new Set();
    const uniqueCaptureNames: string[] = expr.moveCapture
      ? this.collectClosureUniqueCaptures(closureBody, paramNames)
      : [];
    const uniqueCaptureSet: Set<string> = new Set(uniqueCaptureNames);
    const readCaptureNames: string[] = this.collectClosureReadCaptures(
      closureBody,
      paramNames,
      uniqueCaptureSet,
    );
    const captures: ClosureCaptureMetadata[] = [];
    const captureNames: string[] = expr.moveCapture
      ? [...uniqueCaptureNames, ...readCaptureNames.filter((n) => !uniqueCaptureSet.has(n))]
      : [...readCaptureNames];
    for (const captureName of captureNames) {
      const capturedLocal: LocalId | undefined = this.lookupLocal(captureName);
      if (capturedLocal === undefined) {
        continue;
      }
      const capturedDecl: LocalDecl | undefined = this.locals[capturedLocal];
      const capturedType: TypeId =
        capturedDecl !== undefined ? capturedDecl.type : this.interner.intern(errorType());
      const byReference: boolean = !expr.moveCapture;
      const captureMode: "Shared" | "Unique" = uniqueCaptureSet.has(captureName)
        ? "Unique"
        : "Shared";
      const storedType: TypeId = byReference
        ? this.interner.intern({ kind: "Ref", inner: capturedType, mutable: false })
        : capturedType;
      const captureTemp: LocalId = this.allocLocal(storedType, expr.span);
      if (byReference) {
        this.emitBorrow(place(captureTemp), place(capturedLocal), captureMode, expr.span);
      } else {
        this.emitAssign(place(captureTemp), {
          kind: "Use",
          operand: { kind: "Use", place: place(capturedLocal) },
        });
      }
      captures.push({
        name: captureName,
        captureLocalId: captureTemp,
        typeId: capturedType,
        byReference,
        mode: captureMode,
      });
    }
    const exprAsExpr = expr as unknown as Expr;
    let taskTypeId: TypeId = this.inferExprType(exprAsExpr);
    let resultTypeId: TypeId = this.trailingBlockExprType(expr.body);
    const taskRepr: TypeRepr = this.interner.resolve(taskTypeId);
    if (taskRepr.kind === "Task") {
      resultTypeId = taskRepr.result;
    } else if (
      (taskRepr.kind === "Struct" || taskRepr.kind === "Opaque") &&
      taskRepr.args.length > 0
    ) {
      const entry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(
        taskRepr.defId,
      );
      if (entry !== undefined && entry.name === "Task") {
        resultTypeId = taskRepr.args[0]!;
      } else {
        taskTypeId = this.makeTaskType(resultTypeId);
      }
    } else {
      taskTypeId = this.makeTaskType(resultTypeId);
    }
    const taskLocal: LocalId = this.allocLocal(taskTypeId, expr.span);
    const asyncIndex: number = this.nextAsyncBlockIndex;
    this.nextAsyncBlockIndex += 1;
    const nested: NestedBodyLowering = this.lowerAsyncBlockBody(expr, captures, resultTypeId);
    this.asyncBlockSites.push({
      asyncIndex,
      taskLocalId: taskLocal,
      captures,
      resultTypeId,
      taskTypeId,
      moveCapture: expr.moveCapture,
      span: expr.span,
      bodyMir: nested.bodyMir,
      analysisProviders: nested.analysisProviders,
      borrowSites: nested.borrowSites,
      nestedClosureSites: nested.closureSites,
      nestedAsyncBlockSites: nested.asyncBlockSites,
      nestedSpawnCaptureSites: nested.spawnCaptureSites,
      captureEnvLocals: nested.captureEnvLocals,
      diagnostics: nested.diagnostics,
    });
    this.emitAssign(place(taskLocal), {
      kind: "Null",
      type: taskTypeId,
    });
    return { kind: "Use", place: place(taskLocal) };
  }

  /**
   * Lower an `async do` body to MIR via a nested {@link CfgBuilder}.
   *
   * Capture locals are env-mapped to `_f->_cap_<name>` so poll-mode
   * C codegen reads them from the coroutine frame.
   *
   * @param expr         - The async block expression.
   * @param captures     - Capture metadata (already lowered in the parent).
   * @param returnTypeId - Payload type `T` of `Task[T]`.
   * @returns Nested body lowering result (MIR + borrow-analysis
   *          inputs, including the per-capture env-mapped locals).
   */
  private lowerAsyncBlockBody(
    expr: {
      readonly moveCapture: boolean;
      readonly body: readonly Stmt[];
      readonly span: SourceSpan;
    },
    captures: readonly ClosureCaptureMetadata[],
    returnTypeId: TypeId,
  ): NestedBodyLowering {
    const emptyParams: import("../phase3_parser/AstNodes").ParamList = {
      params: [],
      span: expr.span,
    };
    const syntheticDecl: FunDecl = {
      kind: "Fun",
      modifiers: [{ kind: "Async", span: expr.span }],
      name: { kind: "Name", name: "_async_block_body", span: expr.span },
      generics: null,
      params: emptyParams,
      givenParams: null,
      raises: [],
      retType: null,
      whereClauses: [],
      attributes: [],
      body: { kind: "Block", stmts: expr.body, span: expr.span },
      span: expr.span,
    };
    const nestedBuilder: CfgBuilder = new CfgBuilder(
      syntheticDecl,
      this.interner,
      this.signatureChecker,
      this.moduleScope,
      this.extendStaticMethods,
      this.crossModuleStaticMethodResolver,
      this.extendInstanceMethods,
      this.defId,
      this.conformanceWitnesses,
      this.typedBody,
      this.originModuleCalleeResolver,
    );
    const returnLocal: LocalDecl = nestedBuilder.locals[0]!;
    if (returnLocal !== undefined) {
      nestedBuilder.locals[0] = {
        id: returnLocal.id,
        type: returnTypeId,
        mutable: false,
      };
    }
    nestedBuilder.setExpectedReturnTypeForClosure(returnTypeId);
    const captureEnvLocals: LocalId[] = [];
    for (const cap of captures) {
      const fieldName: string = `_cap_${sanitizeCaptureIdent(cap.name)}`;
      const envLocalId: LocalId = nestedBuilder.allocEnvMappedLocalInternal(
        cap.typeId,
        "_f",
        fieldName,
        cap.byReference,
      );
      nestedBuilder.bindCaptureNameInternal(cap.name, envLocalId);
      captureEnvLocals.push(envLocalId);
    }
    const bodyMir: MirBody = nestedBuilder.buildInternal();
    return {
      bodyMir,
      analysisProviders: nestedBuilder.moveAnalysisProviders(),
      borrowSites: nestedBuilder.borrowSitesRef,
      closureSites: nestedBuilder.closureSitesRef,
      asyncBlockSites: nestedBuilder.asyncBlockSitesRef,
      spawnCaptureSites: nestedBuilder.spawnCaptureSitesRef,
      captureEnvLocals,
      diagnostics: nestedBuilder.diagnosticsRef,
    };
  }

  /**
   * Determine whether an expression in a `with` clause injects `CancelShield` (Spec §12.3).
   *
   * @param expr - The candidate capability expression.
   * @returns `true` iff the expression provides `CancelShield`.
   */
  private isCancelShieldExpr(expr: Expr): boolean {
    if (expr.kind === "Call") {
      const callee: Expr = expr.callee;
      if (callee.kind === "Path") {
        const segs = callee.path.segments;
        if (segs.length > 0 && segs[segs.length - 1]!.name === "cancel_shield") {
          return true;
        }
      }
      const typedCallee: DefId | null =
        this.typedBody?.exprTyping.get(expr)?.resolvedCalleeDefId ?? null;
      if (typedCallee !== null) {
        const sig: Signature = this.signatureChecker.signatureOf(typedCallee);
        const attr = sig.attributes.find((a) => a.name === "intrinsic" && a.args.length > 0);
        if (
          attr !== undefined &&
          attr.args[0]?.kind === "StringLit" &&
          attr.args[0].value === "aster_cancel_shield"
        ) {
          return true;
        }
      }
    }
    const typeId: TypeId = this.inferExprType(expr);
    const repr: TypeRepr = this.interner.resolve(typeId);
    if (repr.kind === "Opaque" || repr.kind === "Struct") {
      const entry = this.signatureChecker.defTableRef.lookup(repr.defId);
      if (entry !== undefined && entry.name === "CancelShield") {
        return true;
      }
    }
    return false;
  }

  /**
   * Lower a `With` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerWithExpr(expr: {
    readonly exprs: readonly Expr[];
    readonly body: readonly Stmt[];
    readonly span: SourceSpan;
  }): Operand {
    let hasCancelShield: boolean = false;
    for (const e of expr.exprs) {
      if (this.isCancelShieldExpr(e)) {
        hasCancelShield = true;
      }
      this.lowerExpr(e);
    }
    if (hasCancelShield) {
      this.cancelShieldDepth += 1;
    }
    try {
      return this.lowerBlockExpr({ stmts: expr.body, span: expr.span });
    } finally {
      if (hasCancelShield) {
        this.cancelShieldDepth -= 1;
      }
    }
  }

  /**
   * Lower a `Tuple` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerTupleExpr(
    expr: { readonly elems: readonly Expr[]; readonly span: SourceSpan },
    expectedType?: TypeId,
  ): Operand {
    const expectedRepr = expectedType ? this.interner.resolve(expectedType) : null;
    const isExpectedTuple = expectedRepr && expectedRepr.kind === "Tuple";

    const fieldOperands: Operand[] = expr.elems.map((e: Expr, i: number): Operand => {
      const expectedElemType =
        isExpectedTuple && expectedRepr.elems[i] ? expectedRepr.elems[i] : undefined;
      return this.lowerExpr(e, expectedElemType);
    });
    const elemTypes: TypeId[] = expr.elems.map((e: Expr, i: number): TypeId => {
      const expectedElemType =
        isExpectedTuple && expectedRepr.elems[i] ? expectedRepr.elems[i] : undefined;
      return expectedElemType !== undefined ? expectedElemType : this.inferExprType(e);
    });
    const tupleType: TypeId =
      isExpectedTuple && expectedType
        ? expectedType
        : this.interner.intern({
            kind: "Tuple",
            elems: elemTypes,
          });
    const dest: LocalId = this.allocLocal(tupleType);
    // Materialize the consumption Moves first (see the Maybe path).
    this.markAggregateFieldSourcesMoved(fieldOperands);
    this.emitAssign(place(dest), {
      kind: "Aggregate",
      ty: tupleType,
      fields: fieldOperands,
    });
    return { kind: "Use", place: place(dest) };
  }

  /**
   * Lower an `Array` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerArrayExpr(
    expr: { readonly elems: readonly Expr[]; readonly span: SourceSpan },
    expectedType?: TypeId,
  ): Operand {
    const expectedRepr = expectedType ? this.interner.resolve(expectedType) : null;
    const isExpectedArray = expectedRepr && expectedRepr.kind === "Array";

    const fieldOperands: Operand[] = expr.elems.map((e: Expr): Operand => {
      const expectedElemType = isExpectedArray && expectedRepr.elem ? expectedRepr.elem : undefined;
      return this.lowerExpr(e, expectedElemType);
    });
    const arrayType: TypeId =
      isExpectedArray && expectedType
        ? expectedType
        : this.inferExprType({ kind: "Array", elems: expr.elems, span: expr.span });
    const dest: LocalId = this.allocLocal(arrayType);
    // Materialize the consumption Moves first (see the Maybe path).
    this.markAggregateFieldSourcesMoved(fieldOperands);
    this.emitAssign(place(dest), {
      kind: "Aggregate",
      ty: arrayType,
      fields: fieldOperands,
    });
    return { kind: "Use", place: place(dest) };
  }

  /**
   * Lower an `ArrayComprehension` expression.
   *
   * An array comprehension `[body for pat in iterable]` constructs an
   * array by evaluating `body` once per element of `iterable` and
   * storing the result at the corresponding index.
   *
   * For Range iterables (`a..b`), the compiler intrinsically intercepts
   * the comprehension per Spec §7.3.2 and lowers it directly into an
   * index-based loop that fills a stack-allocated `[T; N]` array:
   *
   *   let _result: [T; N] = zero-init
   *   var _idx = a
   *   let _end = b       // (or b + 1 for inclusive)
   *   while _idx < _end do
   *       bind(pat, _idx)
   *       _result[_idx] = body
   *       _idx = _idx + 1
   *   end
   *
   * The element type `T` is inferred from the body expression via
   * {@link inferExprType}. The array length `N` is extracted from the
   * Range's `finish` endpoint when `start` is the literal `0` (the
   * canonical form `[body for _ in 0..N]`). When the range endpoints
   * are not statically known integer literals, the comprehension falls
   * back to the legacy empty-Aggregate path (which preserves the
   * previous behavior — the result local is zero-initialized by the
   * downstream `lowerAssign` zero-init-compound-literal path).
   *
   * @param expr - The expression.
   * @returns The resulting `Operand` (a `Use` of the result local).
   */
  private lowerArrayComprehensionExpr(
    expr: {
      readonly body: Expr;
      readonly iterMode: import("../phase3_parser/AstNodes").IterMode;
      readonly pattern: Pattern;
      readonly iterable: Expr;
      readonly span: SourceSpan;
    },
    expectedType?: TypeId,
  ): Operand {
    // Spec §7.3.2: Range iterables are intrinsically intercepted.
    // Detect a Range iterable with statically-known integer endpoints
    // (start=0, finish=N) and lower as a filled `[T; N]` array.
    if (expr.iterable.kind === "Range") {
      const rangeLoweredRes = this.tryLowerArrayComprehensionOverRange(expr, expectedType);
      if (rangeLoweredRes.ok) {
        return rangeLoweredRes.value;
      }
    }
    // Fail closed. The Spec's comprehension form is
    // `[init_expr for move _ in 0..N]` — a fixed `[T; N]` array REQUIRES
    // a compile-time N, so a comprehension whose range endpoints are not
    // statically resolvable has no Spec-defined lowering. The previous
    // fallback allocated an Error-typed empty Aggregate and ran the loop
    // WITHOUT element stores — every element write silently vanished
    // while the body's side effects still executed.
    this.diagnostics.push({
      code: "E0400",
      message: `internal compiler error: array comprehension over a range whose endpoints are not statically known integer literals — a fixed [T; N] array requires a compile-time length, and the previous fallback silently produced an empty aggregate while still executing the loop body`,
      span: expr.span,
      trace: "Fatal MIR lowering error: ArrayComprehension non-static range",
    });
    const resultLocal: LocalId = this.allocLocal(this.interner.intern(errorType()));
    this.emitAssign(place(resultLocal), {
      kind: "Aggregate",
      ty: this.interner.intern(errorType()),
      fields: [],
    });
    return { kind: "Use", place: place(resultLocal) };
  }

  /**
   * Try to lower an array comprehension whose iterable is a structural
   * `Range` (`a..b` or `a..=b`) with statically-known integer endpoints.
   *
   * Returns `null` when the endpoints cannot be statically resolved
   * (e.g. when `start` or `finish` is a non-literal expression); in
   * that case, the caller falls back to the legacy empty-Aggregate
   * path.
   *
   * @param expr - The array comprehension. `expr.iterable` MUST be a
   *               `Range` expression.
   * @returns The result `Operand`, or `null` if the endpoints are not
   *          statically resolvable.
   */
  private tryLowerArrayComprehensionOverRange(
    expr: {
      readonly body: Expr;
      readonly iterMode: import("../phase3_parser/AstNodes").IterMode;
      readonly pattern: Pattern;
      readonly iterable: Expr;
      readonly span: SourceSpan;
    },
    expectedType?: TypeId,
  ): LookupResult<Operand> {
    if (expr.iterable.kind !== "Range") {
      return notFound<Operand>();
    }
    const rangeExpr: {
      readonly start: Expr;
      readonly finish: Expr;
      readonly inclusive: boolean;
      readonly span: SourceSpan;
    } = expr.iterable;
    // Statically extract the start and finish integer values. The
    // canonical form `[body for _ in 0..N]` has `start = IntLit(0)` and
    // `finish = IntLit(N)`. When either endpoint is not an integer
    // literal, the array length cannot be statically computed, so we
    // fall back to the legacy path.
    const startLitRes = this.tryExtractIntLitValue(rangeExpr.start);
    const finishLitRes = this.tryExtractIntLitValue(rangeExpr.finish);
    if (!startLitRes.ok || !finishLitRes.ok) {
      return notFound<Operand>();
    }
    const startLit: bigint = startLitRes.value;
    const finishLit: bigint = finishLitRes.value;
    // Compute the array length. For exclusive `a..b`, length = b - a.
    // For inclusive `a..=b`, length = b - a + 1.
    let length: bigint = finishLit - startLit;
    if (rangeExpr.inclusive) {
      length = length + 1n;
    }
    if (length < 0n) {
      // Degenerate range (e.g. `5..3`): produce an empty array.
      length = 0n;
    }
    // Prefer the expected `[T; N]` annotation (e.g. `var buf: [Byte; 64] =
    // [0 for _ in 0..64]`) so element stores and the result local use `T`
    // rather than the body's default integer type. That keeps the
    // comprehension result type identical to the binding and avoids an
    // array-to-array Cast that would otherwise zero-init the buffer.
    const expectedRepr: TypeRepr | null =
      expectedType !== undefined ? this.interner.resolve(expectedType) : null;
    const usizeType: TypeRepr = { kind: "Primitive", prim: "Usize" };
    const usizeTypeId: TypeId = this.interner.intern(usizeType);
    let elemType: TypeId;
    let arrayTypeId: TypeId;
    if (expectedRepr !== null && expectedRepr.kind === "Array") {
      elemType = expectedRepr.elem;
      arrayTypeId =
        expectedRepr.length === length
          ? expectedType!
          : this.interner.intern({
              kind: "Array",
              elem: elemType,
              length,
            });
    } else {
      // Infer the element type from the body expression. The body is
      // evaluated in a context where the pattern is bound to the current
      // index, so we bind the pattern to a placeholder Usize local before
      // inferring the type.
      this.pushScope(null, null, null);
      const placeholderIdxLocal: LocalId = this.allocLocal(usizeTypeId);
      this.bindPattern(expr.pattern, placeholderIdxLocal, usizeTypeId);
      elemType = this.inferExprType(expr.body);
      this.popScope();
      arrayTypeId = this.interner.intern({
        kind: "Array",
        elem: elemType,
        length,
      });
    }
    const resultLocal: LocalId = this.allocLocal(arrayTypeId);
    // Zero-initialize the result array via an Aggregate with no fields.
    // The C codegen lowers this as `((aster_Array_T_N_t){ 0 })` (a
    // zero-init compound literal), which is the spec-faithful
    // representation of an uninitialized stack array.
    this.emitAssign(place(resultLocal), {
      kind: "Aggregate",
      ty: arrayTypeId,
      fields: [],
    });
    // Emit the index-based fill loop:
    //   var _idx = start
    //   let _end = finish  (or finish + 1 for inclusive)
    //   while _idx < _end do
    //       bind(pat, _idx)
    //       _result[_idx] = body
    //       _idx = _idx + 1
    //   end
    const idxLocal: LocalId = this.allocLocal(usizeTypeId);
    this.emitAssign(place(idxLocal), {
      kind: "Cast",
      operand: this.makeConstOperand({ kind: "Int", value: startLit, type: usizeTypeId }),
      type: usizeTypeId,
    });
    const endLocal: LocalId = this.allocLocal(usizeTypeId);
    this.emitAssign(place(endLocal), {
      kind: "Cast",
      operand: this.makeConstOperand({ kind: "Int", value: finishLit, type: usizeTypeId }),
      type: usizeTypeId,
    });
    if (rangeExpr.inclusive) {
      const oneOperand: Operand = this.makeConstOperand({
        kind: "Int",
        value: 1n,
        type: usizeTypeId,
      });
      const incrEndLocal: LocalId = this.allocLocal(usizeTypeId);
      this.emitAssign(place(incrEndLocal), {
        kind: "BinOp",
        op: "Add",
        lhs: { kind: "Use", place: place(endLocal) },
        rhs: oneOperand,
        type: usizeTypeId,
      });
      this.emitAssign(place(endLocal), {
        kind: "Use",
        operand: { kind: "Use", place: place(incrEndLocal) },
      });
    }
    const condBlockId: number = this.allocBlockId();
    const bodyBlockId: number = this.allocBlockId();
    const exitBlockId: number = this.allocBlockId();
    // The latch block owns the index increment. The comprehension's
    // loop scope continue target MUST be this block (not the condition
    // block) so that a `continue` inside the body expression still
    // executes `_idx = _idx + 1` — otherwise the comprehension would
    // re-enter the condition with an unadvanced index and loop forever
    // on the same element (same index-loop lowering contract as the
    // primitive `for` paths).
    const latchBlockId: number = this.allocBlockId();
    if (!this.isTerminated(this.currentInstrs)) {
      this.emitGoto(makeBlockId(condBlockId));
    }
    this.finishBlock();
    // condBlock: `if _idx < _end goto body else exit`.
    this.currentBlockId = condBlockId;
    this.currentInstrs = [];
    const condLocal: LocalId = this.allocLocal(
      this.interner.intern({ kind: "Primitive", prim: "Bool" }),
    );
    this.emitAssign(place(condLocal), {
      kind: "BinOp",
      op: "Lt",
      lhs: { kind: "Use", place: place(idxLocal) },
      rhs: { kind: "Use", place: place(endLocal) },
      type: this.interner.intern({ kind: "Primitive", prim: "Bool" }),
    });
    this.branchCount += 1;
    this.pushInstr({
      kind: "Branch",
      cond: { kind: "Use", place: place(condLocal) },
      then: makeBlockId(bodyBlockId),
      else: makeBlockId(exitBlockId),
    });
    this.finishBlock();
    // bodyBlock: bind pattern, lower body, store result[_idx] = body, increment.
    this.currentBlockId = bodyBlockId;
    this.currentInstrs = [];
    this.pushScope(makeBlockId(latchBlockId), makeBlockId(exitBlockId), null);
    // Bind the pattern to the current index so the body can reference
    // the iteration variable (e.g. `[i * 2 for i in 0..10]`).
    this.bindPattern(expr.pattern, idxLocal, usizeTypeId);
    // Lower the body expression to an operand, using the array element
    // type as the expected type so integer literals coerce (e.g. `0`
    // → `Byte`/`U8` for `[Byte; N]` comprehensions).
    const bodyOperand: Operand = this.lowerExpr(expr.body, elemType);
    // Store the body's value at `result[_idx]`. The Place is
    // `result[_idx]` (an Index projection on the result local with the
    // idx local as the offset).
    const elemPlace: Place = {
      local: resultLocal,
      projections: [{ kind: "Index", offset: { kind: "Use", place: place(idxLocal) } }],
    };
    this.emitAssign(elemPlace, { kind: "Use", operand: bodyOperand });
    this.popScope();
    // Fall through to the latch block, which owns the increment.
    if (!this.isTerminated(this.currentInstrs)) {
      this.emitGoto(makeBlockId(latchBlockId));
    }
    this.finishBlock();
    // latchBlock: `_idx = _idx + 1`, then re-evaluate the condition.
    // Reached both from the body's natural fall-through and from every
    // `continue` in the body (the scope's continue target).
    this.currentBlockId = latchBlockId;
    this.currentInstrs = [];
    const oneOperand: Operand = this.makeConstOperand({
      kind: "Int",
      value: 1n,
      type: usizeTypeId,
    });
    const incrLocal: LocalId = this.allocLocal(usizeTypeId);
    this.emitAssign(place(incrLocal), {
      kind: "BinOp",
      op: "Add",
      lhs: { kind: "Use", place: place(idxLocal) },
      rhs: oneOperand,
      type: usizeTypeId,
    });
    this.emitAssign(place(idxLocal), {
      kind: "Use",
      operand: { kind: "Use", place: place(incrLocal) },
    });
    this.emitGoto(makeBlockId(condBlockId));
    this.finishBlock();
    // exitBlock: continue lowering here.
    this.currentBlockId = exitBlockId;
    this.currentInstrs = [];
    return ok<Operand, NotFound>({ kind: "Use", place: place(resultLocal) });
  }

  /**
   * Try to extract a static integer value from an integer-literal
   * expression. Used by {@link tryLowerArrayComprehensionOverRange} to
   * statically compute the length of a Range-based array comprehension.
   *
   * Supports `IntLit` expressions directly. Does NOT support arithmetic
   * expressions like `0 + 1` or paths to constant locals — only direct
   * integer literals. When the expression is not an integer literal,
   * returns `null` so the caller can fall back to the legacy path.
   *
   * @param expr - The expression to extract from.
   * @returns The integer value, or `null` if not a static literal.
   */
  private tryExtractIntLitValue(expr: Expr): LookupResult<bigint> {
    if (expr.kind !== "IntLit") {
      return notFound<bigint>();
    }
    return ok<bigint, NotFound>(expr.value);
  }

  /**
   * Lower an `AnonStruct` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerAnonStructExpr(
    expr: {
      readonly fields: readonly import("../phase3_parser/AstNodes").FieldInit[];
      readonly span: SourceSpan;
    },
    expectedType?: TypeId,
  ): Operand {
    // Resolve the expected struct layout, if any, to propagate expected types to fields.
    let expectedFields: ReadonlyMap<string, TypeId> | undefined;
    if (expectedType !== undefined) {
      const repr = this.interner.resolve(expectedType);
      if (repr.kind === "StructRecord") {
        expectedFields = repr.fields;
      }
    }

    // Positional fill (Spec §4.5 Closed Structural Records): when the
    // expected type is a closed structural record and the literal
    // contains bare `DeclIdent` initializers, each bare initializer
    // fills the expected record's next remaining field in canonical
    // (alphabetical) order — named initializers consume their own
    // fields first. This MUST mirror Phase 7's `checkAnonStruct`
    // positional-fill name resolution exactly.
    const hasBareField: boolean = expr.fields.some((f) => f.value === null);
    let positionalRemaining: string[] | null = null;
    if (hasBareField && expectedFields !== undefined) {
      const repr = this.interner.resolve(expectedType!);
      if (repr.kind === "StructRecord" && !repr.open) {
        const namedFields: Set<string> = new Set();
        for (const f of expr.fields) {
          if (f.value !== null && f.name.kind === "Name") {
            namedFields.add(f.name.name);
          }
        }
        positionalRemaining = Array.from(expectedFields.keys())
          .sort()
          .filter((n: string): boolean => !namedFields.has(n));
      }
    }
    let positionalIdx: number = 0;

    const fieldsMap = new Map<string, TypeId>();
    const fieldOperandsByName: Map<string, Operand> = new Map();
    const fieldOperandsSourceOrder: Operand[] = [];
    for (const f of expr.fields) {
      const name = f.name.kind === "Name" ? f.name.name : "_";
      let fieldName: string = name;
      if (f.value === null && positionalRemaining !== null) {
        if (positionalIdx < positionalRemaining.length) {
          fieldName = positionalRemaining[positionalIdx]!;
        }
        positionalIdx += 1;
      }
      const expectedFieldTy = expectedFields?.get(fieldName);
      let fieldOperand: Operand;
      if (f.value !== null) {
        fieldOperand = this.lowerExpr(f.value, expectedFieldTy);
      } else {
        fieldOperand = this.lowerPathExpr(
          {
            segments: [
              {
                name,
                generics: [],
                span: f.span,
              },
            ],
            span: f.span,
          },
          f.span,
          expectedFieldTy,
        );
      }
      const actualFieldTy = this.typeOfOperand(fieldOperand);
      fieldsMap.set(fieldName, actualFieldTy);
      fieldOperandsByName.set(fieldName, fieldOperand);
      fieldOperandsSourceOrder.push(fieldOperand);
    }

    let recordType: TypeId;
    if (expectedType !== undefined) {
      const repr = this.interner.resolve(expectedType);
      if (repr.kind === "StructRecord") {
        recordType = expectedType;
      } else {
        recordType = this.interner.intern({
          kind: "StructRecord",
          fields: fieldsMap,
          open: false,
        });
      }
    } else {
      recordType = this.interner.intern({
        kind: "StructRecord",
        fields: fieldsMap,
        open: false,
      });
    }

    // Phase 1: Emit Aggregate fields in canonical alphabetical order
    // for StructRecord types so operand positions agree with C layout.
    const recordRepr: TypeRepr = this.interner.resolve(recordType);
    let aggregateFields: Operand[];
    if (recordRepr.kind === "StructRecord") {
      const canonicalNames: string[] = this.sortedStructRecordFieldNames(recordRepr.fields);
      aggregateFields = canonicalNames.map((canonicalName: string): Operand => {
        const op: Operand | undefined = fieldOperandsByName.get(canonicalName);
        if (op !== undefined) {
          return op;
        }
        const fieldType: TypeId | undefined = recordRepr.fields.get(canonicalName);
        return this.makeConstOperand({
          kind: "Null",
          type: fieldType !== undefined ? fieldType : this.interner.intern(errorType()),
        });
      });
    } else {
      aggregateFields = fieldOperandsSourceOrder;
    }

    const dest: LocalId = this.allocLocal(recordType);
    this.emitAssign(place(dest), {
      kind: "Aggregate",
      ty: recordType,
      fields: aggregateFields,
    });
    return { kind: "Use", place: place(dest) };
  }

  /**
   * Lower a `StructExpr` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerStructExpr(expr: {
    readonly kind: "StructExpr";
    readonly path: Path;
    readonly fields: readonly import("../phase3_parser/AstNodes").FieldInit[];
    readonly span: SourceSpan;
  }): Operand {
    // Lower all field initializers and build a name→Operand map.
    const fieldOperandsByName: Map<string, Operand> = new Map();
    const fieldOperandsSourceOrder: Operand[] = [];
    for (const f of expr.fields) {
      const op: Operand =
        f.value !== null
          ? this.lowerExpr(f.value)
          : this.lowerPathExpr(
              {
                segments: [
                  {
                    name: f.name.kind === "Name" ? f.name.name : "_",
                    generics: [],
                    span: f.span,
                  },
                ],
                span: f.span,
              },
              f.span,
            );
      const fname: string = f.name.kind === "Name" ? f.name.name : "_";
      fieldOperandsByName.set(fname, op);
      fieldOperandsSourceOrder.push(op);
    }
    // Prefer Phase 7's resolved type when available. Body-local
    // structs (e.g. `@repr(C) struct FatPtr` declared inside an
    // `unsafe do ... end` block within a macro-expanded conform
    // method body — `std.aster`'s `impl_display_primitive`) are
    // resolved by the body checker's scope chain
    // (`lookupInScopeChain(this.bodyContext.currentScope, "type", name)`)
    // but NOT by `lookupModuleScope("type", ...)` (Phase 4 bypasses
    // bodies, so body-local structs are never added to the module
    // TYPE namespace). Without this lookup, the destination local
    // would be allocated with a structural `StructRecord` (anonymous
    // record) type that the C codegen then treats as a different
    // type from the named struct — producing a zero-init `{ 0 }`
    // assignment instead of propagating the field values. This
    // breaks `impl_display_primitive`'s FatPtr/Text-view reconstrual
    // (the `_l22 = (_aster_std__FatPtr_t){ 0 }` FatPtr-zero-init bug
    // documented as a FatPtr struct-literal codegen defect).
    const typedTypeId: TypeId | undefined = this.typedBody?.exprTyping.get(expr)?.typeId;
    let structType: TypeId =
      typedTypeId !== undefined && this.interner.resolve(typedTypeId).kind !== "Error"
        ? typedTypeId
        : this.resolvePathTypeId(expr.path);
    // Local `@repr(C) struct FatPtr` (and similar body-local structs)
    // are not in the module TYPE namespace (Phase 4 bypasses bodies).
    // Fall back to a structural `StructRecord` so Aggregate lowering
    // emits a real compound literal instead of Null/`0` — required by
    // `impl_display_primitive`'s Text-view reconstrual (Spec §4.1).
    // Only when the path is truly unbound — not when a known named
    // struct's `selfType` is temporarily Error (e.g. generic Counted).
    const pathName: string = expr.path.segments.length > 0 ? expr.path.segments[0]!.name : "";
    const typeBound: boolean =
      pathName.length > 0 &&
      (BUILTINS_BY_NAME.has(pathName) || this.lookupModuleScope("type", pathName).ok);
    if (!typeBound && this.interner.resolve(structType).kind === "Error") {
      const fieldsMap: Map<string, TypeId> = new Map();
      for (let i = 0; i < expr.fields.length; i++) {
        const f = expr.fields[i]!;
        const fname: string = f.name.kind === "Name" ? f.name.name : `_${i}`;
        fieldsMap.set(fname, this.typeOfOperand(fieldOperandsSourceOrder[i]!));
      }
      structType = this.interner.intern({
        kind: "StructRecord",
        fields: fieldsMap,
        open: false,
      });
    }
    // Named struct / enum / union aggregates follow declaration order
    // (Spec §4 / §6: field order is declaration order). Source order of
    // a struct literal is not the layout order.
    let aggregateFields: Operand[];
    const structRepr: TypeRepr = this.interner.resolve(structType);
    if (structRepr.kind === "StructRecord") {
      const canonicalNames: string[] = this.sortedStructRecordFieldNames(structRepr.fields);
      aggregateFields = canonicalNames.map((name: string): Operand => {
        const op: Operand | undefined = fieldOperandsByName.get(name);
        // Missing names (should not occur for well-typed code) receive
        // a Null operand of the field's type so length and positions
        // stay aligned with layout.
        if (op !== undefined) {
          return op;
        }
        const fieldType: TypeId | undefined = structRepr.fields.get(name);
        return this.makeConstOperand({
          kind: "Null",
          type: fieldType !== undefined ? fieldType : this.interner.intern(errorType()),
        });
      });
    } else if (
      structRepr.kind === "Struct" ||
      structRepr.kind === "Enum" ||
      structRepr.kind === "Union" ||
      structRepr.kind === "Opaque"
    ) {
      const sig: Signature = this.signatureChecker.signatureOf(structRepr.defId);
      if (sig.fields.length > 0 && sig.fields.length === fieldOperandsByName.size) {
        aggregateFields = sig.fields.map((fi): Operand => {
          const op: Operand | undefined = fieldOperandsByName.get(fi.name);
          if (op !== undefined) {
            return op;
          }
          let fieldTy: TypeRepr = fi.ty;
          if (structRepr.args.length > 0 && sig.genericParams.length > 0) {
            fieldTy = this.signatureChecker.substituteTypeVars(
              fieldTy,
              sig.genericParams,
              structRepr.args,
            );
          }
          return this.makeConstOperand({
            kind: "Null",
            type: this.interner.intern(fieldTy),
          });
        });
      } else {
        aggregateFields = fieldOperandsSourceOrder;
      }
    } else {
      aggregateFields = fieldOperandsSourceOrder;
    }
    const dest: LocalId = this.allocLocal(structType);
    // Materialize the consumption Moves first (see the Maybe path).
    this.markAggregateFieldSourcesMoved(aggregateFields);
    this.emitAssign(place(dest), {
      kind: "Aggregate",
      ty: structType,
      fields: aggregateFields,
    });
    return { kind: "Use", place: place(dest) };
  }

  /**
   * Resolve a `Path` to a `TypeId` by looking up the first segment
   * in the module scope's TYPE namespace.
   *
   * Used by {@link lowerStructExpr} and similar lowering routines to
   * give the destination local a concrete type instead of `Error`.
   * Falls back to `Error` if the path doesn't resolve to a known type.
   *
   * @param path - The path to resolve.
   * @returns The TypeId, or the Error type if not resolvable.
   */
  private resolvePathTypeId(path: Path): TypeId {
    if (path.segments.length === 0) {
      return this.interner.intern(errorType());
    }
    const name: string = path.segments[0]!.name;
    // Check builtins first (primitive types like I32, Usize, Bool, F64).
    const builtin = BUILTINS_BY_NAME.get(name);
    if (builtin !== undefined) {
      const sig: Signature = this.signatureChecker.signatureOf(builtin.defId);
      return this.interner.intern(sig.selfType);
    }
    // Check the module scope's TYPE namespace.
    const binding = this.lookupModuleScope("type", name);
    if (binding.ok) {
      const sig: Signature = this.signatureChecker.signatureOf(binding.value.defId);
      return this.interner.intern(sig.selfType);
    }
    return this.interner.intern(errorType());
  }

  /**
   * Lower a `Range` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerRangeExpr(expr: {
    readonly start: Expr;
    readonly finish: Expr;
    readonly inclusive: boolean;
    readonly span: SourceSpan;
  }): Operand {
    const startOperand: Operand = this.lowerExpr(expr.start);
    const finishOperand: Operand = this.lowerExpr(expr.finish);
    const rangeName: string = expr.inclusive ? "RangeInclusive" : "Range";
    const rangeType: TypeId = this.resolveNamedTypeId(rangeName);
    const dest: LocalId = this.allocLocal(rangeType);
    this.emitAssign(place(dest), {
      kind: "Aggregate",
      ty: rangeType,
      fields: [startOperand, finishOperand],
    });
    return { kind: "Use", place: place(dest) };
  }

  /**
   * Resolve a library type name (`Range`, `RangeInclusive`, …) from
   * the module TYPE namespace (or builtins) to a `TypeId`.
   *
   * @param name - The type name.
   * @returns The TypeId (Error if unbound).
   */
  private resolveNamedTypeId(name: string): TypeId {
    const binding = this.lookupModuleScope("type", name);
    if (binding.ok) {
      const sig: Signature = this.signatureChecker.signatureOf(binding.value.defId);
      return this.interner.intern(sig.selfType);
    }
    return this.interner.intern(errorType());
  }

  /**
   * Lower a range end expression to an exclusive upper bound for
   * Subslice / counter loops. Inclusive `a..=b` becomes `b + 1`.
   *
   * @param finish    - The finish expression.
   * @param inclusive - Whether the range is inclusive.
   * @returns An operand holding the exclusive end.
   */
  private lowerRangeExclusiveEnd(finish: Expr, inclusive: boolean): Operand {
    const finishOperand: Operand = this.lowerExpr(finish);
    if (!inclusive) {
      return finishOperand;
    }
    const usizeTypeId: TypeId = this.interner.intern(primType("Usize"));
    const endLocal: LocalId = this.allocLocal(usizeTypeId);
    this.emitAssign(place(endLocal), {
      kind: "Cast",
      operand: finishOperand,
      type: usizeTypeId,
    });
    const oneOperand: Operand = this.makeConstOperand({
      kind: "Int",
      value: 1n,
      type: usizeTypeId,
    });
    const incrLocal: LocalId = this.allocLocal(usizeTypeId);
    this.emitAssign(place(incrLocal), {
      kind: "BinOp",
      op: "Add",
      lhs: { kind: "Use", place: place(endLocal) },
      rhs: oneOperand,
      type: usizeTypeId,
    });
    return { kind: "Use", place: place(incrLocal) };
  }

  /**
   * Lower a `Cast` expression.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerCastExpr(expr: {
    readonly expr: Expr;
    readonly targetType: TypeNode;
    readonly span: SourceSpan;
  }): Operand {
    const operand: Operand = this.lowerExpr(expr.expr);
    let targetType: TypeId = this.resolveTypeNode(expr.targetType);
    const typedCastTid: TypeId | undefined = this.typedBody?.exprTyping.get(expr as Expr)?.typeId;
    if (typedCastTid !== undefined) {
      const typedCastRepr: TypeRepr = this.interner.resolve(typedCastTid);
      if (typedCastRepr.kind !== "Error") {
        targetType = typedCastTid;
      }
    }
    const dest: LocalId = this.allocLocal(targetType);
    this.emitAssign(place(dest), { kind: "Cast", operand, type: targetType });
    return { kind: "Use", place: place(dest) };
  }

  /**
   * Lower a `TypeCheck` expression (`expr is Type`).
   *
   * @param expr - The expression.
   * @returns The resulting `Operand` (a Bool).
   */
  private lowerTypeCheckExpr(expr: {
    readonly expr: Expr;
    readonly checkType: TypeNode;
    readonly span: SourceSpan;
  }): Operand {
    const operand: Operand = this.lowerExpr(expr.expr);
    const checkedType: TypeId = this.resolveTypeNode(expr.checkType);
    const dest: LocalId = this.allocLocal(
      this.interner.intern({ kind: "Primitive", prim: "Bool" }),
    );
    const operandType: TypeId = this.typeOfOperand(operand);
    let sourceRepr: TypeRepr = this.interner.resolve(operandType);
    while (sourceRepr.kind === "Ref" || sourceRepr.kind === "Ptr") {
      sourceRepr = this.interner.resolve(sourceRepr.inner);
    }
    if (sourceRepr.kind === "Sum") {
      // The tag encoding compared here must be the
      // RUNTIME value's layout — the storage local's DECLARED sum — not
      // the flow-narrowed view. A `flowTypes` narrowed `Sum[remaining]`
      // is a NEW interned type whose canonical §17.5 arm order can
      // renumber tags relative to the original; testing against its
      // numbering compares incompatible encodings. The complement
      // comment on `bindTypeCheckComplement` ("Discriminant tags stay
      // those of the original Sum") is honored by consulting the
      // declared storage type here.
      let runtimeArms: readonly TypeId[] = sourceRepr.arms;
      if (operand.kind === "Use") {
        let declRepr: TypeRepr = this.interner.resolve(this.locals[operand.place.local]!.type);
        while (declRepr.kind === "Ref" || declRepr.kind === "Ptr") {
          declRepr = this.interner.resolve(declRepr.inner);
        }
        if (declRepr.kind === "Sum") {
          runtimeArms = declRepr.arms;
        }
      }
      const armIndex: number = this.findSumArmIndex(runtimeArms, checkedType);
      if (armIndex >= 0) {
        // A type test on an anonymous sum is a tag test.  Reading the
        // discriminant into a scalar MIR local keeps the Branch operand
        // scalar and gives C codegen the information it needs to emit
        // `value._tag`, never a comparison against the sum struct itself.
        const tagType: TypeId = this.interner.intern(primType("U8"));
        const tagLocal: LocalId = this.allocLocal(tagType, expr.span);
        this.emitAssign(place(tagLocal), { kind: "Discriminant", operand });
        this.emitAssign(place(dest), {
          kind: "BinOp",
          op: "Eq",
          lhs: { kind: "Use", place: place(tagLocal) },
          rhs: this.makeConstOperand({
            kind: "Int",
            value: BigInt(armIndex),
            type: tagType,
          }),
          type: this.interner.intern({ kind: "Primitive", prim: "Bool" }),
        });
        return { kind: "Use", place: place(dest) };
      }
      // The checked type is not a member of the runtime sum's arms.
      // §7.2.1 legality is the checker's contract; reaching here means
      // the tested type is not an arm of the value's sum — a silent
      // constant FALSE here produced silently wrong control flow on
      // legal-per-checker programs. Fail closed loudly.
      this.diagnostics.push({
        code: "E0400",
        message: `internal compiler error: type test targets a type that is not an arm of the operand's sum type; the previous lowering emitted a constant false`,
        span: expr.span,
        trace: "Fatal MIR lowering error: TypeCheck against a non-member sum arm",
      });
      this.emitAssign(place(dest), {
        kind: "BinOp",
        op: "Eq",
        lhs: this.makeConstOperand({ kind: "Bool", value: false }),
        rhs: this.makeConstOperand({ kind: "Bool", value: true }),
        type: this.interner.intern({ kind: "Primitive", prim: "Bool" }),
      });
      return { kind: "Use", place: place(dest) };
    }
    // Narrowed single-arm complement re-binding: the operand IS the
    // extracted payload (e.g. `v is Text` where the complement branch
    // re-bound `v` to its Text payload). The test is statically TRUE —
    // the previous fallback emitted a CONSTANT FALSE here, silently
    // inverting legal control flow (`if v is I32 … else if v is Text`
    // never took the Text branch). Same rule for any operand whose
    // (deref'd) type is exactly the tested type.
    if (this.sumArmTypesEqual(operandType, checkedType)) {
      this.emitAssign(place(dest), {
        kind: "BinOp",
        op: "Eq",
        lhs: this.makeConstOperand({ kind: "Bool", value: true }),
        rhs: this.makeConstOperand({ kind: "Bool", value: true }),
        type: this.interner.intern({ kind: "Primitive", prim: "Bool" }),
      });
      return { kind: "Use", place: place(dest) };
    }
    // Non-sum operand tested against an unrelated type: §7.2.1 makes
    // this a checker-contract violation — never a silent constant
    // false (the previous fallback silently inverted control flow).
    this.diagnostics.push({
      code: "E0400",
      message: `internal compiler error: type test on a non-sum operand with an unrelated checked type; the previous lowering emitted a constant false`,
      span: expr.span,
      trace: "Fatal MIR lowering error: TypeCheck on a non-sum operand",
    });
    this.emitAssign(place(dest), {
      kind: "BinOp",
      op: "Eq",
      lhs: this.makeConstOperand({ kind: "Bool", value: false }),
      rhs: this.makeConstOperand({ kind: "Bool", value: true }),
      type: this.interner.intern({ kind: "Primitive", prim: "Bool" }),
    });
    return { kind: "Use", place: place(dest) };
  }

  /**
   * Rebind a `name is Arm` condition's name to the active sum arm inside
   * the true branch. The payload access is a Downcast projection so MIR
   * records an arm read (not an ordinary field read).
   *
   * @param condition - The `if` condition that may contain a type check.
   */
  private bindTypeCheckNarrowing(condition: Condition): void {
    const infoRes = this.typeCheckNarrowingInfo(condition, false);
    if (!infoRes.ok) {
      return;
    }
    const info = infoRes.value;
    const narrowedLocal: LocalId = this.allocLocal(info.arm);
    this.emitAssign(place(narrowedLocal), {
      kind: "Use",
      operand: {
        kind: "Use",
        place: place(info.local, [{ kind: "Downcast", variantIndex: info.armIndex }]),
      },
    });
    const typeCheck = condition.kind === "Expr" ? condition.expr : null;
    if (typeCheck !== null && typeCheck.kind === "TypeCheck" && typeCheck.expr.kind === "Path") {
      this.currentScope.bindings.set(typeCheck.expr.path.segments[0]!.name, narrowedLocal);
    }
  }

  /**
   * Rebind a `name is Arm` condition's name to its remaining sum arms
   * inside the false branch.
   *
   * @param condition - The `if` condition that may contain a type check.
   */
  private bindTypeCheckComplement(condition: Condition): void {
    const infoRes = this.typeCheckNarrowingInfo(condition, true);
    if (!infoRes.ok || infoRes.value.remaining.length === 0) {
      return;
    }
    const info = infoRes.value;
    if (info.remaining.length !== 1) {
      // Multiple arms still possible: record a flow-type override on
      // the same storage local. Discriminant tags stay those of the
      // original Sum; subsequent `is` checks shrink this set further.
      const narrowedSum: TypeId = this.interner.intern({
        kind: "Sum",
        arms: info.remaining,
      });
      this.currentScope.flowTypes.set(info.local, narrowedSum);
      return;
    }
    const complementType: TypeId = info.remaining[0]!;
    const complementLocal: LocalId = this.allocLocal(complementType);
    // One remaining arm: extract the payload via Downcast. Assigning
    // the whole sum into a Bool/U32/Text local leaves a composite in a
    // scalar slot and makes `if item` lower as `if (sum_struct)`.
    let sumRepr: TypeRepr = this.interner.resolve(this.locals[info.local]!.type);
    while (sumRepr.kind === "Ref" || sumRepr.kind === "Ptr") {
      sumRepr = this.interner.resolve(sumRepr.inner);
    }
    const remainIndex: number =
      sumRepr.kind === "Sum" ? this.findSumArmIndex(sumRepr.arms, info.remaining[0]!) : -1;
    const variantIndex: number = remainIndex >= 0 ? remainIndex : info.armIndex;
    this.emitAssign(place(complementLocal), {
      kind: "Use",
      operand: {
        kind: "Use",
        place: place(info.local, [{ kind: "Downcast", variantIndex }]),
      },
    });
    const typeCheck = condition.kind === "Expr" ? condition.expr : null;
    if (typeCheck !== null && typeCheck.kind === "TypeCheck" && typeCheck.expr.kind === "Path") {
      this.currentScope.bindings.set(typeCheck.expr.path.segments[0]!.name, complementLocal);
    }
  }

  /**
   * Effective TypeId of a local under flow typing: the nearest scope
   * `flowTypes` override, otherwise the storage local's declared type.
   *
   * @param local - Storage LocalId.
   * @returns The flow-narrowed or declared TypeId.
   */
  private effectiveLocalType(local: LocalId): TypeId {
    let scope: CfgScope | null = this.currentScope;
    while (scope !== null) {
      const narrowed: TypeId | undefined = scope.flowTypes.get(local);
      if (narrowed !== undefined) {
        return narrowed;
      }
      scope = scope.parent;
    }
    return this.locals[local]!.type;
  }

  /**
   * Extract the local and arm selected by an anonymous-sum type test.
   *
   * @param condition - Candidate `name is Arm` condition.
   * @param includeComplement - Whether to include the arms on the false edge.
   * @returns Narrowing data, or an absent value when no sum narrowing applies.
   */
  private typeCheckNarrowingInfo(
    condition: Condition,
    includeComplement: boolean,
  ): LookupResult<{
    readonly local: LocalId;
    readonly arm: TypeId;
    readonly armIndex: number;
    readonly remaining: TypeId[];
  }> {
    if (condition.kind !== "Expr" || condition.expr.kind !== "TypeCheck") {
      return notFound<{
        readonly local: LocalId;
        readonly arm: TypeId;
        readonly armIndex: number;
        readonly remaining: TypeId[];
      }>();
    }
    const typeCheck = condition.expr;
    if (typeCheck.expr.kind !== "Path" || typeCheck.expr.path.segments.length !== 1) {
      return notFound<{
        readonly local: LocalId;
        readonly arm: TypeId;
        readonly armIndex: number;
        readonly remaining: TypeId[];
      }>();
    }
    const name: string = typeCheck.expr.path.segments[0]!.name;
    const local: LocalId | undefined = this.lookupLocal(
      name,
      typeCheck.expr.path.segments[0]!.hygieneId,
    );
    if (local === undefined) {
      return notFound<{
        readonly local: LocalId;
        readonly arm: TypeId;
        readonly armIndex: number;
        readonly remaining: TypeId[];
      }>();
    }
    const localDecl: LocalDecl | undefined = this.locals[local];
    if (localDecl === undefined) {
      return notFound<{
        readonly local: LocalId;
        readonly arm: TypeId;
        readonly armIndex: number;
        readonly remaining: TypeId[];
      }>();
    }
    // Storage type carries the Discriminant tag space; the effective
    // (flow-narrowed) type carries the still-possible arms.
    let storageRepr: TypeRepr = this.interner.resolve(localDecl.type);
    while (storageRepr.kind === "Ref" || storageRepr.kind === "Ptr") {
      storageRepr = this.interner.resolve(storageRepr.inner);
    }
    if (storageRepr.kind !== "Sum") {
      return notFound<{
        readonly local: LocalId;
        readonly arm: TypeId;
        readonly armIndex: number;
        readonly remaining: TypeId[];
      }>();
    }
    let effectiveRepr: TypeRepr = this.interner.resolve(this.effectiveLocalType(local));
    while (effectiveRepr.kind === "Ref" || effectiveRepr.kind === "Ptr") {
      effectiveRepr = this.interner.resolve(effectiveRepr.inner);
    }
    const activeArms: readonly TypeId[] =
      effectiveRepr.kind === "Sum" ? effectiveRepr.arms : storageRepr.arms;
    const arm: TypeId = this.resolveTypeNode(typeCheck.checkType);
    const armIndex: number = this.findSumArmIndex(storageRepr.arms, arm);
    if (armIndex < 0) {
      return notFound<{
        readonly local: LocalId;
        readonly arm: TypeId;
        readonly armIndex: number;
        readonly remaining: TypeId[];
      }>();
    }
    if (this.findSumArmIndex(activeArms, arm) < 0) {
      return notFound<{
        readonly local: LocalId;
        readonly arm: TypeId;
        readonly armIndex: number;
        readonly remaining: TypeId[];
      }>();
    }
    const remaining: TypeId[] = includeComplement
      ? activeArms.filter((candidate: TypeId): boolean => !this.sumArmTypesEqual(candidate, arm))
      : [];
    return ok<
      {
        readonly local: LocalId;
        readonly arm: TypeId;
        readonly armIndex: number;
        readonly remaining: TypeId[];
      },
      NotFound
    >({ local, arm, armIndex, remaining });
  }

  /**
   * Find the index of `target` in a Sum's arm list.
   *
   * Prefers TypeId identity, then structural equality (so `Text` as
   * `Span[U8]` matches an arm interned through a different path that
   * still represents the same Span).
   *
   * @param arms   - The Sum's arm TypeIds (TypeId-sorted).
   * @param target - The type being tested (`is T`).
   * @returns Arm index, or `-1` when absent.
   */
  private findSumArmIndex(arms: readonly TypeId[], target: TypeId): number {
    const identity: number = arms.findIndex(
      (candidate: TypeId): boolean => (candidate as number) === (target as number),
    );
    if (identity >= 0) {
      return identity;
    }
    for (let i: number = 0; i < arms.length; i += 1) {
      if (this.sumArmTypesEqual(arms[i]!, target)) {
        return i;
      }
    }
    return -1;
  }

  /**
   * Spec §6.4 / §4.7 variant injection: if `operand` is an arm payload
   * of `sumType`, assign it into a Sum-typed local so Call arguments
   * (and other consumers) receive the tagged layout, not a bare scalar.
   *
   * @param operand - Source value.
   * @param sumType - Destination type (must be `Sum` for injection).
   * @returns The injected Sum local, or `NotFound` when injection does not apply.
   */
  private injectOperandIntoSum(operand: Operand, sumType: TypeId): LookupResult<Operand> {
    const sumRepr: TypeRepr = this.interner.resolve(sumType);
    if (sumRepr.kind !== "Sum") {
      return notFound<Operand>();
    }
    const srcType: TypeId = this.typeOfOperand(operand);
    const srcRepr: TypeRepr = this.interner.resolve(srcType);
    if (srcRepr.kind === "Sum") {
      return notFound<Operand>();
    }
    let armIndex: number = this.findSumArmIndex(sumRepr.arms, srcType);
    if (armIndex < 0 && srcRepr.kind === "Primitive") {
      const intArmIndices: number[] = [];
      for (let i: number = 0; i < sumRepr.arms.length; i += 1) {
        const armRepr: TypeRepr = this.interner.resolve(sumRepr.arms[i]!);
        if (armRepr.kind === "Primitive" && this.isIntegerPrimitive(armRepr.prim)) {
          intArmIndices.push(i);
        }
      }
      if (intArmIndices.length === 1 && this.isIntegerPrimitive(srcRepr.prim)) {
        armIndex = intArmIndices[0]!;
      }
    }
    if (armIndex < 0) {
      return notFound<Operand>();
    }
    const dest: LocalId = this.allocLocal(sumType);
    this.emitAssign(place(dest), { kind: "Use", operand });
    return ok({ kind: "Use", place: place(dest) });
  }

  /**
   * Inject Call arguments whose parameters are anonymous sums
   * (Spec §6.4). Mutates `argOperands` in place.
   *
   * @param calleeDefId - Callee whose parameter types drive injection.
   * @param argOperands - Lowered argument operands (including `self`).
   */
  private coerceCallArgsForSumInjection(calleeDefId: DefId, argOperands: Operand[]): void {
    const calleeSig: Signature = this.signatureChecker.signatureOf(calleeDefId);
    const paramCount: number = calleeSig.params.length;
    for (let ai: number = 0; ai < argOperands.length && ai < paramCount; ai += 1) {
      const paramType: TypeId = this.interner.intern(calleeSig.params[ai]!.ty);
      const injected: LookupResult<Operand> = this.injectOperandIntoSum(
        argOperands[ai]!,
        paramType,
      );
      if (injected.ok) {
        argOperands[ai] = injected.value;
      }
    }
  }

  /**
   * Whether a primitive is an integer (signed or unsigned).
   *
   * @param prim - Primitive kind.
   * @returns `true` for integer primitives.
   */
  private isIntegerPrimitive(prim: PrimitiveType): boolean {
    switch (prim) {
      case "I8":
      case "I16":
      case "I32":
      case "I64":
      case "I128":
      case "Isize":
      case "U8":
      case "U16":
      case "U32":
      case "U64":
      case "U128":
      case "Usize":
      case "Char":
        return true;
      case "Bool":
      case "F32":
      case "F64":
        return false;
    }
  }

  /**
   * Structural equality for Sum arm matching (primitives, Span, Ref peel).
   *
   * @param a - First TypeId.
   * @param b - Second TypeId.
   * @returns `true` when the arms should be treated as the same.
   */
  private sumArmTypesEqual(a: TypeId, b: TypeId): boolean {
    if ((a as number) === (b as number)) {
      return true;
    }
    let aRepr: TypeRepr = this.interner.resolve(a);
    let bRepr: TypeRepr = this.interner.resolve(b);
    while (aRepr.kind === "Ref" || aRepr.kind === "Ptr") {
      aRepr = this.interner.resolve(aRepr.inner);
    }
    while (bRepr.kind === "Ref" || bRepr.kind === "Ptr") {
      bRepr = this.interner.resolve(bRepr.inner);
    }
    if (aRepr.kind === "Primitive" && bRepr.kind === "Primitive") {
      return aRepr.prim === bRepr.prim;
    }
    if (aRepr.kind === "Span" && bRepr.kind === "Span") {
      return this.sumArmTypesEqual(aRepr.elem, bRepr.elem);
    }
    if (aRepr.kind === "Maybe" && bRepr.kind === "Maybe") {
      return this.sumArmTypesEqual(aRepr.inner, bRepr.inner);
    }
    if (
      (aRepr.kind === "Struct" ||
        aRepr.kind === "Enum" ||
        aRepr.kind === "Union" ||
        aRepr.kind === "Opaque") &&
      (bRepr.kind === "Struct" ||
        bRepr.kind === "Enum" ||
        bRepr.kind === "Union" ||
        bRepr.kind === "Opaque")
    ) {
      if (aRepr.defId !== bRepr.defId || aRepr.args.length !== bRepr.args.length) {
        return false;
      }
      for (let i: number = 0; i < aRepr.args.length; i += 1) {
        if (!this.sumArmTypesEqual(aRepr.args[i]!, bRepr.args[i]!)) {
          return false;
        }
      }
      return true;
    }
    return false;
  }

  /**
   * Lower a `Pipeline` expression (`lhs |> rhs`).
   *
   * Desugars to `rhs(lhs)`.
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerPipelineExpr(expr: {
    readonly lhs: Expr;
    readonly rhs: Expr;
    readonly span: SourceSpan;
  }): Operand {
    // The rhs must be a callable expression; wrap the lhs as its argument.
    if (expr.rhs.kind === "Call") {
      // `lhs |> f(args)` -> `f(lhs, args)`.
      return this.lowerCallExpr({
        callee: expr.rhs.callee,
        args: [{ name: null, expr: expr.lhs, span: expr.span }, ...expr.rhs.args],
        span: expr.span,
      });
    }
    // `lhs |> f` -> `f(lhs)`.
    return this.lowerCallExpr({
      callee: expr.rhs,
      args: [{ name: null, expr: expr.lhs, span: expr.span }],
      span: expr.span,
    });
  }

  /**
   * Lower a `Ref` expression (`ref x` / `mut x`).
   *
   * Emits a `Borrow` instruction with `mode: "Shared"` (for `ref`) or
   * `mode: "Unique"` (for `mut`).
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerRefExpr(expr: {
    readonly expr: Expr;
    readonly mutable: boolean;
    readonly span: SourceSpan;
  }): Operand {
    // Compute the Ref type for the refLocal so that downstream
    // `autoBorrowIfNeeded` recognizes it as already-a-reference and
    // doesn't re-borrow. Without the correct type, the refLocal is
    // typed as `Error`, and `autoBorrowIfNeeded` re-borrows it into a
    // NEW local, breaking the loan-holdingLocal tracking (the loan's
    // holdingLocal becomes the temporary, not the binding's local,
    // causing move-while-borrowed violations to be missed).
    const innerType: TypeId = this.inferExprType(expr.expr);
    const refType: TypeId = this.interner.intern({
      kind: "Ref",
      inner: innerType,
      mutable: expr.mutable,
    });
    const borrowedPlaceRes = this.lowerPlace(expr.expr);
    const borrowedPlace: Place | null = borrowedPlaceRes.ok ? borrowedPlaceRes.value : null;
    if (borrowedPlace === null) {
      // Not a place: lower the expression to a temporary and borrow that.
      const valueOperand: Operand = this.lowerExpr(expr.expr);
      const tempLocal: LocalId = this.allocLocal(innerType);
      this.emitAssign(place(tempLocal), { kind: "Use", operand: valueOperand });
      const refLocal: LocalId = this.allocLocal(refType);
      this.emitBorrow(
        place(refLocal),
        place(tempLocal),
        expr.mutable ? "Unique" : "Shared",
        expr.span,
      );
      return { kind: "Use", place: place(refLocal) };
    }
    const refLocal: LocalId = this.allocLocal(refType);
    this.emitBorrow(place(refLocal), borrowedPlace, expr.mutable ? "Unique" : "Shared", expr.span);
    return { kind: "Use", place: place(refLocal) };
  }

  /**
   * Lower a `Deref` expression (`*x`).
   *
   * @param expr - The expression.
   * @returns The resulting `Operand` (a place with a `Deref` projection).
   */
  private lowerDerefExpr(expr: { readonly expr: Expr; readonly span: SourceSpan }): Operand {
    const innerOperand: Operand = this.lowerExpr(expr.expr);
    if (innerOperand.kind !== "Use") {
      return this.makeConstOperand({ kind: "Null", type: this.interner.intern(errorType()) });
    }
    const projectedPlace: Place = {
      local: innerOperand.place.local,
      projections: [...innerOperand.place.projections, { kind: "Deref" }],
    };
    return { kind: "Use", place: projectedPlace };
  }

  /**
   * Lower a `Move` expression (`move x`).
   *
   * Emits a `Move` instruction (the source place's value is moved to
   * a fresh destination local).
   *
   * @param expr - The expression.
   * @returns The resulting `Operand`.
   */
  private lowerMoveExpr(expr: { readonly expr: Expr; readonly span: SourceSpan }): Operand {
    const srcPlaceRes = this.lowerPlace(expr.expr);
    if (!srcPlaceRes.ok) {
      // `move` of a non-place is a linear-types contract
      // violation — the previous pass-through lowered the operand as an
      // ordinary COPY (no move semantics, no diagnostic), silently
      // breaking the move guarantee the source text asserts.
      this.diagnostics.push({
        code: "E0400",
        message: `internal compiler error: move of a non-place expression; the previous lowering silently emitted an ordinary copy`,
        span: expr.span,
        trace: "Fatal MIR lowering error: Move of non-place operand",
      });
      return this.lowerExpr(expr.expr);
    }
    const srcPlace: Place = srcPlaceRes.value;
    const dest: LocalId = this.allocLocal(this.interner.intern(errorType()));
    this.moveCount += 1;
    this.pushInstr({
      kind: "Move",
      dest: place(dest),
      src: srcPlace,
    });
    return { kind: "Use", place: place(dest) };
  }

  // ---------------------------------------------------------------------
  // Scope management
  // ---------------------------------------------------------------------

  /**
   * Push a new lexical scope.
   *
   * @param continueTarget - The continue-target block ID (or `null`).
   * @param breakTarget    - The break-target block ID (or `null`).
   * @param label          - The loop label, or `null`.
   * @param breakValueLocal - Local that receives `break value`, or `null`.
   */
  private pushScope(
    continueTarget: BlockId | null,
    breakTarget: BlockId | null,
    label: string | null,
    breakValueLocal: LocalId | null = null,
  ): void {
    this.currentScope = makeCfgScope(
      this.currentScope,
      continueTarget,
      breakTarget,
      label,
      breakValueLocal,
    );
  }

  /**
   * Pop the current lexical scope. Emits `Drop` instructions for each
   * local declared in the scope, in reverse declaration order.
   *
   * When the current block is already terminated (e.g. after an early
   * `return` that ran {@link emitCleanupDropsThroughRoot}), drop
   * emission is skipped so cleanup is not duplicated on the dead
   * continuation block created by {@link lowerReturnExpr}.
   */
  private popScope(): void {
    if (!this.isTerminated(this.currentInstrs)) {
      this.emitDeferredExprsForScope(this.currentScope);
      this.emitDropsForDeclaredLocals(this.currentScope.declaredLocals, null);
    }
    if (this.currentScope.parent !== null) {
      this.currentScope = this.currentScope.parent;
    }
  }

  /**
   * Lower a scope's deferred expressions inline (Spec §7.4), in LIFO
   * order, into the current block. Called immediately before the
   * scope's `Drop` chain so a deferred expression can still reference
   * the scope's locals. No-op when the current block is already
   * terminated (the exit path is dead).
   *
   * @param scope - The scope being exited.
   */
  private emitDeferredExprsForScope(scope: CfgScope): void {
    for (let i: number = scope.deferredExprs.length - 1; i >= 0; i--) {
      if (this.isTerminated(this.currentInstrs)) {
        return;
      }
      const deferred: Expr = scope.deferredExprs[i]!;
      this.lowerExpr(deferred);
      // Master Plan §17.9: mark this inline execution complete so the
      // panic-unwind cleanup block (which re-emits the same defer from
      // its DeferSite side block, guarded by the flag) never runs the
      // defer twice. Appended only when the deferred expression's own
      // lowering terminated the block — a non-local exit from a defer
      // body is forbidden (Spec §7.4: defer bodies run to completion) —
      // in which case the flag stays false and the cleanup block runs
      // the defer text on the unwind path instead.
      const flagLocal: LocalId | undefined = this.deferFlagByExpr.get(deferred);
      if (flagLocal !== undefined && !this.isTerminated(this.currentInstrs)) {
        this.pushInstr({
          kind: "Assign",
          place: place(flagLocal),
          rvalue: { kind: "Use", operand: { kind: "Const", value: { kind: "Bool", value: true } } },
        });
      }
    }
  }

  /**
   * Emit `Drop` for every local in `locals`, in reverse declaration
   * order, skipping `exclude` when set (the local being returned /
   * moved out of the frame).
   *
   * @param locals  - Locals declared in a scope.
   * @param exclude - Local to skip, or `null`.
   */
  private emitDropsForDeclaredLocals(locals: readonly LocalId[], exclude: LocalId | null): void {
    for (let i: number = locals.length - 1; i >= 0; i--) {
      const localId: LocalId = locals[i]!;
      if (exclude !== null && localId === exclude) {
        continue;
      }
      this.dropCount += 1;
      this.pushInstr({
        kind: "Drop",
        place: place(localId),
        // Explicit SYNTHETIC_SPAN (see emitDropOfOldAtReassignment):
        // scope-exit / unwind / break-path drops are compiler-
        // generated bookkeeping — pushInstr's currentSpan stamp would
        // otherwise disguise them as user-level accesses at the
        // enclosing statement's span.
        span: SYNTHETIC_SPAN,
      });
    }
  }

  /**
   * Emit `Drop` for every local still live in the open scope chain,
   * from the innermost scope out to the function root (Master Plan
   * §14.1 / Spec §5.5). Called immediately before a `Return` so
   * `Finalizer::finalize` runs for owned values that are not being
   * moved out as the return value.
   *
   * @param exclude - Local being returned (moved out), or `null`.
   */
  private emitCleanupDropsThroughRoot(exclude: LocalId | null): void {
    let curr: CfgScope | null = this.currentScope;
    const chain: CfgScope[] = [];
    while (curr !== null) {
      chain.push(curr);
      curr = curr.parent;
    }
    for (const scope of chain) {
      if (!this.isTerminated(this.currentInstrs)) {
        this.emitDeferredExprsForScope(scope);
      }
      this.emitDropsForDeclaredLocals(scope.declaredLocals, exclude);
    }
  }

  /**
   * Emit `Drop` for locals in scopes from the current scope inward
   * through `target` (inclusive). Used by `break` / `continue` so
   * loop-body bindings that implement `Finalizer` are finalized
   * before control leaves the loop body (Spec §5.5).
   *
   * @param target  - The loop scope being exited / continued.
   * @param exclude - Optional local to skip.
   */
  private emitCleanupDropsThroughScope(target: CfgScope, exclude: LocalId | null): void {
    let curr: CfgScope | null = this.currentScope;
    while (curr !== null) {
      if (!this.isTerminated(this.currentInstrs)) {
        this.emitDeferredExprsForScope(curr);
      }
      this.emitDropsForDeclaredLocals(curr.declaredLocals, exclude);
      if (curr === target) {
        break;
      }
      curr = curr.parent;
    }
  }

  /**
   * If `value` is a bare local (no projections), that local is being
   * moved out of the frame as the return value and must not be
   * finalized. Projected returns and constants exclude nothing.
   *
   * @param value - The return operand.
   * @returns The local to exclude from cleanup, or `null`.
   */
  private returnedLocalToExclude(value: Operand): LocalId | null {
    if (value.kind === "Use" && value.place.projections.length === 0) {
      return value.place.local;
    }
    const none: LocalId | null = null;
    return none;
  }

  // ---------------------------------------------------------------------
  // Instruction emitters
  // ---------------------------------------------------------------------

  /**
   * Helper to push an instruction to the current block, attaching the current span if none is present.
   */
  private pushInstr(instr: MirInstr): void {
    const span = instr.span ?? this.currentSpan;
    const finalInstr = { ...instr, span } as MirInstr;
    this.currentInstrs.push(finalInstr);
  }

  /**
   * Emit an `Assign` instruction.
   *
   * @param p - The destination place.
   * @param rvalue - The rvalue.
   */
  private emitAssign(p: Place, rvalue: Rvalue): void {
    this.pushInstr({ kind: "Assign", place: p, rvalue });
  }

  /**
   * Emit a `Borrow` instruction and record the borrow site.
   *
   * @param dest  - The destination place (the new reference).
   * @param p     - The borrowed place.
   * @param mode  - The loan mode (`"Shared"` or `"Unique"`).
   * @param span  - The source span of the borrowing expression.
   */
  private emitBorrow(dest: Place, p: Place, mode: "Shared" | "Unique", span: SourceSpan): void {
    const instrIdx: number = this.currentInstrs.length;
    this.pushInstr({ kind: "Borrow", dest, place: p, mode, span });
    if (this.spawnCaptureCollector !== null) {
      // The borrow temp's type is the `Ref[T]`/`Ptr[T]` crossing the
      // spawn boundary (Master Plan §14.8 item 4 Share gate reads its
      // pointee). The dest local was allocated with that type just
      // before this call at every capture-borrow site; a missing
      // declaration is an internal invariant violation (E0400).
      const refDecl: LocalDecl | undefined = this.locals[dest.local];
      if (refDecl === undefined) {
        this.diagnostics.push({
          code: "E0400",
          message: `internal compiler error: capture-borrow destination local has no declaration (emitBorrow invariant violated)`,
          span,
          trace: "Fatal MIR lowering error: borrow destination local is undeclared",
        });
      }
      this.spawnCaptureCollector.push({
        place: p,
        mode,
        refTypeId: refDecl !== undefined ? refDecl.type : this.interner.intern(voidType()),
      });
    }
    this.borrowSites.push({
      blockId: makeBlockId(this.currentBlockId),
      instrIdx,
      place: p,
      mode,
      span,
      holdingLocal: dest.local,
      loopScoped: this.loweringIterationYieldBorrow,
    });
  }

  /**
   * Emit a `Goto` instruction.
   *
   * @param target - The target block ID.
   */
  private emitGoto(target: BlockId): void {
    this.pushInstr({ kind: "Goto", target });
  }

  /**
   * Emit scope-exit `Drop`s for every live local (except the value
   * being returned), then emit a `Return` instruction.
   *
   * Per Spec §5.5 / Master Plan §17.9, owned values that implement
   * `Finalizer` must run `finalize` when they go out of scope. The
   * C codegen lowers each MIR `Drop` to the type's mangled
   * `Finalizer::finalize` call (or recursive field drops).
   *
   * @param value - The return-value operand.
   */
  private emitReturn(value: Operand, span?: SourceSpan): void {
    this.emitCleanupDropsThroughRoot(this.returnedLocalToExclude(value));
    this.pushInstr({
      kind: "Return",
      value,
      span: span ?? this.currentSpan,
    });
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
   * Construct a `GlobalRef` operand for a statically resolved direct callee
   * (Phase 7 item 1). Integer constants must never carry DefIds.
   *
   * @param defId - Session DefId of the callee (or Intrinsic Canonical ID
   *                for compiler primitives such as AST_ARENA_CONSTRUCT).
   * @param type  - Operand type (typically Void for call func slots).
   * @returns A `Const(GlobalRef)` operand.
   */
  private makeGlobalRefOperand(defId: DefId, type: TypeId): Operand {
    return this.makeConstOperand({ kind: "GlobalRef", defId, type });
  }

  /**
   * Find a single-step view function that converts `from` type to a
   * type compatible with `to`.  Mirrors {@link ExprChecker.collectCompatibleViewReturns}
   * but operates on the CfgBuilder's available state.
   *
   * @param from - The argument's TypeId.
   * @param to   - The parameter's TypeId.
   * @returns The view function's DefId, or `null` if none found.
   */
  private findSingleStepView(from: TypeId, to: TypeId): Result<DefId, "NoViewFound"> {
    const typeDefIds: DefId[] = this.viewSourceDefIdsForCfg(from);
    if (typeDefIds.length === 0) {
      return err("NoViewFound");
    }
    let found: DefId | undefined;
    for (const typeDefId of typeDefIds) {
      const prefix: string = `${typeDefId as number}::`;
      for (const [key, methodDefId] of this.extendInstanceMethods) {
        if (!key.startsWith(prefix)) {
          continue;
        }
        if (!this.signatureChecker.isViewFunction(methodDefId)) {
          continue;
        }
        const sig: Signature = this.signatureChecker.signatureOf(methodDefId);
        if (sig.kind !== "function" || sig.returnType === null) {
          continue;
        }
        const retTypeId: TypeId = this.interner.intern(sig.returnType);
        if (this.typesCompatibleInCfg(retTypeId, to)) {
          if (found !== undefined) {
            // Ambiguous — more than one view matches. Bail out.
            return err("NoViewFound");
          }
          found = methodDefId;
        }
      }
    }
    if (found !== undefined) {
      return ok(found);
    }
    return err("NoViewFound");
  }

  /**
   * Resolve the nominal DefId(s) for view-function lookup.
   * Mirrors {@link ExprChecker.viewSourceDefIds}.
   */
  private viewSourceDefIdsForCfg(valueType: TypeId): DefId[] {
    let repr: TypeRepr = this.interner.resolve(valueType);
    while (repr.kind === "Ref" || repr.kind === "MutBypass") {
      repr = this.interner.resolve(repr.inner);
    }
    const ids: DefId[] = [];
    if (
      repr.kind === "Struct" ||
      repr.kind === "Enum" ||
      repr.kind === "Union" ||
      repr.kind === "Opaque"
    ) {
      ids.push(repr.defId);
    }
    return ids;
  }

  /**
   * Minimal type-compatibility check for view coercion.
   * Handles Ref-peeling and structurally-compatible Spans.
   */
  private typesCompatibleInCfg(a: TypeId, b: TypeId): boolean {
    if (a === b) {
      return true;
    }
    const ra: TypeRepr = this.interner.resolve(a);
    const rb: TypeRepr = this.interner.resolve(b);
    // Ref<T> compatible with Ref<U> when T compatible with U.
    if (ra.kind === "Ref" && rb.kind === "Ref") {
      return this.typesCompatibleInCfg(ra.inner, rb.inner);
    }
    // Span<T> compatible with Span<U> when T compatible with U.
    if (ra.kind === "Span" && rb.kind === "Span") {
      return this.typesCompatibleInCfg(ra.elem, rb.elem);
    }
    return false;
  }

  /**
   * Emit a Borrow + Call to a view function, returning the result operand.
   *
   * @param argOp     - The original argument operand.
   * @param argType   - The argument's TypeId.
   * @param viewDefId - The view function's DefId.
   * @param span      - Source span for diagnostics.
   * @returns The view call's result operand.
   */
  private emitViewCoercionCall(
    argOp: Operand,
    argType: TypeId,
    viewDefId: DefId,
    span: SourceSpan,
  ): Operand {
    const viewSig: Signature = this.signatureChecker.signatureOf(viewDefId);
    const retType: TypeId =
      viewSig.returnType !== null
        ? this.interner.intern(viewSig.returnType)
        : this.interner.intern(errorType());
    // The view function takes `self: ref T`. Borrow the argument.
    const refTypeId: TypeId = this.interner.intern({
      kind: "Ref",
      inner: argType,
      mutable: false,
    });
    const refLocal: LocalId = this.allocLocal(refTypeId);
    if (argOp.kind === "Use") {
      this.emitBorrow(place(refLocal), argOp.place, "Shared", span);
    } else {
      // Const operand: assign to a local first, then borrow.
      const valLocal: LocalId = this.allocLocal(argType);
      this.emitAssign(place(valLocal), { kind: "Use", operand: argOp });
      this.emitBorrow(place(refLocal), place(valLocal), "Shared", span);
    }
    // Emit the view call.
    const dest: LocalId = this.allocLocal(retType);
    const nextBlock: number = this.allocBlockId();
    this.callCount += 1;
    this.pushInstr({
      kind: "Call",
      dest: place(dest),
      func: this.makeGlobalRefOperand(viewDefId, this.interner.intern(voidType())),
      args: [{ kind: "Use", place: place(refLocal) }],
      next: makeBlockId(nextBlock),
      unwind: this.currentUnwindBlockId !== null ? makeBlockId(this.currentUnwindBlockId) : null,
      span,
    });
    this.finishBlock();
    this.currentBlockId = nextBlock;
    this.currentInstrs = [];
    return { kind: "Use", place: place(dest) };
  }
}
