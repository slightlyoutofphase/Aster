/**
 * @file BodyChecker.ts
 * @module asterc.phase7_body_type.body_checker
 *
 * Phase 7 body typechecking orchestrator (Master Plan §13).
 *
 * The `BodyChecker` provides the demand-driven `typecheckBody(DefId)`
 * query: given a function's `DefId`, walk its body, typecheck every
 * expression and statement, and produce a {@link TypedBody} value
 * recording the resolved `TypeId` for every sub-expression.
 *
 * ## Demand-Driven Architecture (§5, §10.2)
 *
 * The BodyChecker is memoized: each `DefId` is typechecked at most once
 * per compilation. Recursive calls (a function whose body calls itself)
 * are detected and return a placeholder `Never`-typed signature to
 * break the cycle. The cycle is broken because the function's own
 * *signature* is already resolved by Phase 5 — body typechecking only
 * needs the signature, not the body, of callees.
 *
 * ## LocalNameBinder (§13.1)
 *
 * Because Phase 4 explicitly bypasses function bodies (Spec §10.2
 * "Bypass Bodies Rule"), the BodyChecker must instantiate a localized
 * `LocalNameBinder` as its very first step. This walks the function's
 * block statements, allocating ephemeral `DefId`s for `let`/`var`
 * bindings and resolving expression-level paths against the parent
 * module's `DefTable`.
 *
 * ## Effect Context (§13.4)
 *
 * The BodyChecker initializes the {@link EffectChecker} with the
 * function's declared `raises` set, `async`-ness, and `unsafe`-ness.
 * The ExprChecker and StmtChecker consult the effect checker when they
 * encounter `raise`, `await`, `try`, `unsafe`, and `defer` constructs.
 *
 * ## Bypass Bodies Rule (§10.2, §14.1)
 *
 * The BodyChecker strictly typechecks only the function body assigned
 * to it. It does NOT traverse into nested function definitions'
 * bodies — those are typechecked by separate `typecheckBody` queries
 * when they are demanded.
 */

import type {
  FunDecl,
  FunBody,
  Stmt,
  Expr,
  TypeNode,
  WhereClause,
  Path,
  Param,
} from "../phase3_parser/AstNodes";
import type { SourceSpan } from "../common/Span";
import type { DefId, SymbolKind } from "../common/Symbol";
import type { TypeId, TypeRepr } from "../common/Types";
import { TypeInterner, voidType, neverType } from "../common/Types";
import type { Scope } from "../phase4_resolve/DefTable";
import { Scope as ScopeClass, lookupInScopeChain } from "../phase4_resolve/DefTable";
import { ConformanceEnv } from "../phase4_resolve/ConformanceEnv";
import {
  UsingConformMaskSet,
  type UsingConformDirective,
  type CarriedWitnessExtraction,
} from "../phase4_resolve/UsingConformMasks";
import type {
  SignatureChecker,
  Signature,
  ParamInfo,
} from "../phase5_signature_type/SignatureCheck";
import type { EffectChecker, EffectContext, EffectError } from "./EffectChecker";
import { EffectChecker as EffectCheckerClass } from "./EffectChecker";
import {
  makeFunctionEffectContext,
  enterUnsafe,
  enterAsync,
  enterDefer,
  enterLoop,
  enterHandleArm,
  enterHandle,
} from "./EffectChecker";
import { ExprChecker, type BodyTypeError, formatTypeReprForError } from "./ExprChecker";
import { StmtChecker } from "./StmtChecker";
import { LinearTypeChecker } from "./LinearTypeChecker";
import {
  WhereSolver,
  type WhereCtfeHost,
  type WhereCtfeRequest,
  whereCtfeCacheKey,
} from "./WhereSolver";
import { isBuiltinDefId, BUILTINS_BY_NAME } from "../common/Builtins";
import { type LookupResult, notFound, ok, type NotFound } from "../common/Result";
import type { MetaValue } from "../phase6_meta_ctfe/MetaVm";
import { resolveTypeNodeWithScope } from "./TypeNodeResolver";
import {
  E0502_CONST_VALUE_LEAKS_CTFE_PTR,
  type ExpansionContext,
  type HygieneContext,
} from "../phase6_meta_ctfe/HygieneContext";

/** E0424: `Nat` used as a runtime value type. */
const E0424_NAT_RUNTIME_TYPE: string = "E0424";

/**
 * Whether a TypeRepr is the compile-time-only `Nat` intrinsic.
 *
 * @param repr - The resolved type representation.
 * @returns `true` if `repr` is Opaque(Nat).
 */
function isNatTypeRepr(repr: TypeRepr): boolean {
  if (repr.kind !== "Opaque") {
    return false;
  }
  const nat = BUILTINS_BY_NAME.get("Nat");
  return nat !== undefined && repr.defId === nat.defId;
}

/**
 * Whether a return type is a known heap-owning library type that cannot
 * cross the CTFE→runtime boundary (Spec §6.4.1).
 *
 * @param repr    - The return type representation.
 * @param checker - Signature checker for DefId → name lookup.
 * @returns `true` for String / Heap / Counted.
 */
function isHeapOwningTypeRepr(repr: TypeRepr, checker: SignatureChecker): boolean {
  let defId: DefId | null = null;
  if (repr.kind === "Struct" || repr.kind === "Opaque" || repr.kind === "Enum") {
    defId = repr.defId;
  }
  if (defId === null) {
    return false;
  }
  const name: string | undefined = checker.defTableRef.lookup(defId)?.name;
  return name === "String" || name === "Heap" || name === "Counted";
}

/**
 * A callback used by the body typechecker to resolve cross-module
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
 * A resolver that maps a `(packageName, typeName)` pair to the type's
 * `DefId`. Used by the body typechecker to resolve 3-segment qualified
 * interface method calls of the form
 * `PackageName.InterfaceName::method(receiver, args...)` (e.g.
 * `std.Display::fmt(ref val, mut f, ref opts)`).
 *
 * Backed by the workspace's `CrossModuleResolver` (for resolving
 * `PackageName.TypeName` to its type DefId in the TYPE namespace).
 *
 * @param packageName - The package name (path segment 0, e.g. `"std"`).
 * @param typeName    - The type name (path segment 1, e.g. `"Display"`).
 * @returns The type's DefId, or `null` if not resolvable.
 */
export type CrossModuleTypeResolver = (packageName: string, typeName: string) => DefId | null;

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
 * A trivial `CrossModuleTypeResolver` that always returns `null`. Used
 * as the default when cross-module type resolution is not configured.
 *
 * @returns A no-op resolver.
 */
export function nullCrossModuleTypeResolver(): CrossModuleTypeResolver {
  return nullCrossModuleStaticMethodResolverImpl;
}

/**
 * A typed body: the result of the `typecheckBody(DefId)` query.
 *
 * Records the function's DefId, the count of typechecked expressions,
 * the count of typechecked statements, the accumulated diagnostics,
 * and the count of `defer` expressions registered for cleanup.
 */
/**
 * Per-expression typing facts produced by Phase 7 for consumption by
 * Phase 8 {@link CfgBuilder}. CfgBuilder
 * must not re-guess these semantic facts from raw AST alone.
 */
export interface TypedExprInfo {
  /** Resolved type of the expression. */
  readonly typeId: TypeId;
  /** Expected type pushed inward, or `null` in pull mode. */
  readonly expectedTypeId: TypeId | null;
  /**
   * Resolved callee DefId for `Call` / `MethodCall` expressions, or
   * `null` when the expression is not a resolved call.
   */
  readonly resolvedCalleeDefId: DefId | null;
  /**
   * Quote result category from Phase 7 expected-type selection
   *. `null` when the expression is not a
   * `Quote` or the category could not be determined.
   */
  readonly quoteCategory: QuoteCategory | null;
}

/**
 * Quote result category selected by Phase 7 typed expected types
 * / Master Plan §12.3).
 */
export type QuoteCategory = "Decl" | "Expr" | "TypeNode" | "Pattern" | "DeclIdent" | "AstList";

/**
 * The result of typechecking a function body.
 *
 * Contains summary statistics plus the per-expression typing map that
 * Phase 8 MIR lowering consumes.
 */
export interface TypedBody {
  /** The DefId of the function whose body was typechecked. */
  readonly defId: DefId;
  /** The number of expressions typechecked. */
  readonly exprCount: number;
  /** The number of statements typechecked. */
  readonly stmtCount: number;
  /** The number of `defer` expressions registered. */
  readonly deferCount: number;
  /** Whether the function body diverges on all paths (returns/breaks). */
  readonly diverges: boolean;
  /**
   * Number of diagnostics the Phase 7 checker emitted while checking THIS
   * body (the diagnostics-array delta across this body's check window,
   * including nested demands). Zero with a poisoned body means no
   * diagnostic anywhere explained the poison — the actual
   * poison-leak case.
   */
  readonly bodyDiagnosticCount: number;
  /**
   * Per-expression typing keyed by AST object identity (same `Expr`
   * nodes the MIR lowerer walks).
   */
  readonly exprTyping: ReadonlyMap<Expr, TypedExprInfo>;
}

/**
 * Build an empty {@link TypedBody} (builtins / missing decls / cycles).
 *
 * @param defId - The function DefId.
 * @returns An empty typed-body summary.
 */
function emptyTypedBody(defId: DefId): TypedBody {
  return {
    defId,
    exprCount: 0,
    stmtCount: 0,
    deferCount: 0,
    diverges: false,
    bodyDiagnosticCount: 0,
    exprTyping: new Map(),
  };
}

/**
 * A diagnostic emitted by the Phase 7 body typechecker.
 *
 * Re-exports the {@link BodyTypeError} type from ExprChecker for
 * ergonomic imports by `main.ts` and `test_runner.ts`.
 */
export type { BodyTypeError } from "./ExprChecker";

/**
 * The Phase 7 body typechecker.
 *
 * Constructed once per compilation. Holds a reference to the signature
 * checker (for resolving function signatures and types) and the type
 * interner (for canonicalizing TypeReprs).
 *
 * The `typecheckBody(DefId)` query is the public entry point.
 */
export class BodyChecker {
  /** The type interner. */
  private readonly interner: TypeInterner;
  /** The signature checker. */
  private readonly signatureChecker: SignatureChecker;
  /** The body typecheck cache: DefId -> TypedBody. */
  private readonly cache: Map<number, TypedBody> = new Map();
  /** The set of DefIds currently being typechecked (cycle detection). */
  private readonly inProgress: Set<number> = new Set();
  /** The accumulated body-typecheck diagnostics. */
  private readonly diagnostics: BodyTypeError[] = [];
  /**
   * Plan §20.1 diagnostic exactness: cross-layer spawn thread-safety
   * violation keys registered by Phase 7's ExprChecker, consumed by the
   * Phase-8 AsyncBorrowCheck so a single (code, span, type) violation is
   * reported once. Aggregated across bodies (the ExprChecker is per-body).
   */
  private readonly spawnViolationKeys: Set<string> = new Set();
  /**
   * The cross-layer spawn thread-safety violation keys Phase 7 recorded.
   * Consumed by BorrowChecker when constructing the Phase-8
   * {@link AsyncBorrowCheck}.
   */
  public get spawnViolationKeysRef(): ReadonlySet<string> {
    return this.spawnViolationKeys;
  }
  /**
   * Completed `ctfe_eval` results for `where` predicates, keyed by
   * {@link whereCtfeCacheKey}. Filled by the `typecheck_body` provider
   * after `ctx.demand("ctfe_eval", …)`.
   */
  private readonly whereCtfeResults: Map<string, MetaValue> = new Map();
  /** Pending `ctfe_eval` demands recorded during the last typecheck pass. */
  private pendingWhereCtfe: WhereCtfeRequest[] = [];
  /** Shared `where` CTFE host passed into {@link WhereSolver}. */
  private readonly whereCtfeHost: WhereCtfeHost = {
    lookup: (targetDefId: DefId, args: readonly MetaValue[]): LookupResult<MetaValue> => {
      const key: string = whereCtfeCacheKey(targetDefId, args);
      const hit: MetaValue | undefined = this.whereCtfeResults.get(key);
      if (hit === undefined) {
        return notFound<MetaValue>();
      }
      return ok<MetaValue, NotFound>(hit);
    },
    notePending: (request: WhereCtfeRequest): void => {
      const key: string = whereCtfeCacheKey(request.targetDefId, request.args);
      if (this.whereCtfeResults.has(key)) {
        return;
      }
      if (this.pendingWhereCtfe.some((p) => whereCtfeCacheKey(p.targetDefId, p.args) === key)) {
        return;
      }
      this.pendingWhereCtfe.push(request);
    },
  };
  /** The accumulated effect-validation diagnostics. */
  private readonly effectDiagnostics: EffectError[] = [];
  /** The lookup from DefId -> FunDecl AST node (registered by main.ts). */
  private readonly funDecls: Map<number, FunDecl> = new Map();
  /** The lookup from DefId -> enclosing module scope (for name resolution). */
  private readonly moduleScopes: Map<number, Scope> = new Map();
  /** The lookup from DefId -> enclosing module's ConformanceEnv Σ. */
  private readonly moduleConformanceEnvs: Map<number, ConformanceEnv> = new Map();
  /**
   * The lookup from DefId -> the owning module symbol's DefId. Phase 7
   * body-nested declarations (§10.2: internal names bound here, not by the
   * declaration pass) allocate permanent DefIds anchored to this parent so
   * `packageForDefId` can walk the ownership chain and the AMU Sec-3
   * promotion (Phase 7 item 8) can canonicalize MIR references to them.
   */
  private readonly moduleDefIdByFunDecl: Map<number, DefId> = new Map();
  /**
   * The lookup from DefId -> the scope chain ROOT for the body walk
   * (Spec §6.2 file-scoped imports): the declaring FILE's import scope,
   * whose parent chain reaches the module scope. `null` when the body
   * should root directly at the module scope (synthetic/AMU-primed).
   */
  private readonly chainRootByFunDecl: Map<number, Scope> = new Map();
  /**
   * Module-level `using conform` directives lexically active at each
   * declaration, accumulated across registered modules (Master Plan
   * §15.1 #4 / Spec §11.4.2 #4). `checkFunctionBody` pushes the
   * function's directives onto the body context's mask set before the
   * body walk.
   */
  private readonly moduleUsingConformMasksByDef: Map<DefId, readonly UsingConformDirective[]> =
    new Map();
  /**
   * Global union of every registered module's ConformanceEnv witnesses.
   *
   * Expanded quote bodies (e.g. `std.println` → `Formatter.new(mut out)`)
   * typecheck in the *caller's* module, which may only have imported the
   * meta fun and not the concrete `conform Stdout to Writer` witness.
   * Existential packaging (`mut Stdout` → `mut any Writer`) still needs
   * that witness (Spec §6.9.1). Mirroring the global extend-method maps,
   * this union makes defining-package conformances visible at expansion
   * sites without requiring the caller to re-import every witness type.
   */
  private readonly globalConformanceEnv: ConformanceEnv = new ConformanceEnv();
  /**
   * The lookup from DefId -> enclosing module's `extendStaticMethods`
   * map. Used by Phase 7 path resolution to resolve qualified
   * static-method calls of the form `TypeName.method()`.
   */
  private readonly moduleExtendStaticMethods: Map<number, ReadonlyMap<string, DefId>> = new Map();
  /**
   * The lookup from DefId -> enclosing module's `extendInstanceMethods`
   * map. Used by Phase 7 Tier 1 inherent-method resolution to dispatch
   * `recv.method(args...)` calls where `method` is declared in an
   * `extend Type do fun method(self, ...) end` block.
   */
  private readonly moduleExtendInstanceMethods: Map<number, ReadonlyMap<string, DefId>> = new Map();
  /**
   * The global union of every registered module's `extendInstanceMethods`
   * map. Per Spec §8.4 Tier 1, inherent instance-method resolution is
   * global: a call `recv.method()` resolves the method by the receiver's
   * type DefId and method name, regardless of which module declares the
   * `extend`/`conform` block. This matters for cross-module calls like
   * `input.read(buf)` in `guessing_game` where `input: Stdin` (defined
   * in `std`) and `read` is declared in `conform Stdin to Reader do
   * fun read(self: mut Stdin, ...) end` (also in `std`). Without a
   * global view, the body typechecker would only see the calling
   * module's map and miss the conformance method.
   */
  private readonly globalExtendInstanceMethods: Map<string, DefId> = new Map();
  /**
   * The global union of every registered module's `extendStaticMethods`
   * map. Used by Phase 7 path resolution to resolve qualified static-method
   * calls of any form `TypeName.method()` across any modules.
   */
  private readonly globalExtendStaticMethods: Map<string, DefId> = new Map();
  /**
   * The cross-module static-method resolver. Used by Phase 7 path
   * resolution to resolve 3-segment path calls of the form
   * `PackageName.TypeName.method()` (e.g. `core.MutBypass.new(false)`).
   * Defaults to a no-op resolver; set via the constructor when the
   * driver wires up cross-module resolution.
   */
  private readonly crossModuleStaticMethodResolver: CrossModuleStaticMethodResolver;
  /**
   * The cross-module type resolver. Used by Phase 7 path resolution
   * to resolve `PackageName.TypeName` to its type DefId (e.g.
   * `std.Display` → Display's DefId). Required for 3-segment qualified
   * interface method calls of the form
   * `PackageName.InterfaceName::method(receiver, args...)` (e.g.
   * `std.Display::fmt(ref val, mut f, ref opts)`).
   */
  private readonly crossModuleTypeResolver: CrossModuleTypeResolver;
  /**
   * Cached DefId of `core::unsafe_detach`, discovered lazily from any
   * registered module scope that binds the name in the value namespace
   *.
   */
  private unsafeDetachDefId: DefId | null = null;
  /**
   * Active expansion diagnostic attribution (Phase 6 item 10). When set,
   * body-type diagnostics for generated syntax are rewritten to the
   * macro invocation span with related expansion-chain traces.
   */
  private diagnosticExpansion: {
    readonly invocationSpan: SourceSpan;
    readonly related: ReadonlyArray<{ readonly message: string; readonly span: SourceSpan }>;
  } | null = null;
  /**
   * Origin-module free-name resolver for expanded quote AST (Phase 6 item 8).
   * Wired by the query orchestrator from package scope tables.
   */
  private originModuleNameResolver: (
    originModuleId: number,
    name: string,
    namespace: "value" | "type",
  ) => LookupResult<DefId> = (
    _originModuleId: number,
    _name: string,
    _namespace: "value" | "type",
  ): LookupResult<DefId> => {
    void _originModuleId;
    void _name;
    void _namespace;
    return notFound<DefId>();
  };

  /**
   * Construct a `BodyChecker`.
   *
   * @param interner                       - The type interner.
   * @param signatureChecker               - The signature checker.
   * @param crossModuleStaticMethodResolver - Resolves `pkg.Type.method`
   *                                         calls to their method DefId.
   *                                         Defaults to a no-op resolver
   *                                         when not needed.
   * @param crossModuleTypeResolver        - Resolves `pkg.Type` to its
   *                                         type DefId. Defaults to a
   *                                         no-op resolver when not
   *                                         needed.
   */
  public constructor(
    interner: TypeInterner,
    signatureChecker: SignatureChecker,
    crossModuleStaticMethodResolver: CrossModuleStaticMethodResolver = nullCrossModuleStaticMethodResolver(),
    crossModuleTypeResolver: CrossModuleTypeResolver = nullCrossModuleTypeResolver(),
  ) {
    this.interner = interner;
    this.signatureChecker = signatureChecker;
    this.crossModuleStaticMethodResolver = crossModuleStaticMethodResolver;
    this.crossModuleTypeResolver = crossModuleTypeResolver;
  }

  /**
   * Install the origin-module free-name resolver used when expanded quote
   * paths carry `originModuleId` (Phase 6 item 8 / Spec §12.3.1).
   *
   * @param resolver - Maps `(originModuleId, name, namespace)` →
   *                  `LookupResult<DefId>` (succeeds with the DefId when
   *                  the name resolves in the origin module, fails with
   *                  `NotFound` otherwise).
   */
  public setOriginModuleNameResolver(
    resolver: (
      originModuleId: number,
      name: string,
      namespace: "value" | "type",
    ) => LookupResult<DefId>,
  ): void {
    this.originModuleNameResolver = resolver;
  }

  /**
   * Install Phase 6 item 10 diagnostic attribution from the active
   * expansion context (or clear when `ctx` is null).
   *
   * @param ctx     - Active expansion context, or `notFound` to clear.
   * @param hygiene - Optional HygieneContext for nested related traces.
   */
  public setExpansionDiagnosticContext(
    ctx: LookupResult<ExpansionContext>,
    hygiene: HygieneContext | null = null,
  ): void {
    if (!ctx.ok) {
      this.diagnosticExpansion = null;
      return;
    }
    const ctxValue: ExpansionContext = ctx.value;
    const related =
      hygiene !== null
        ? hygiene.expansionDiagnosticTraces()
        : [
            {
              message: `macro invocation (origin module ${String(ctxValue.originModuleId)})`,
              span: ctxValue.invocationSpan,
            },
          ];
    this.diagnosticExpansion = {
      invocationSpan: ctxValue.invocationSpan,
      related,
    };
  }

  /**
   * Attribute subsequent body diagnostics to `span` (the `#{...}` site)
   * when the MetaVm expansion context has already been popped.
   *
   * @param span - Unquote / invocation source span.
   */
  public setInvocationDiagnosticSpan(span: SourceSpan): void {
    this.diagnosticExpansion = { invocationSpan: span, related: [] };
  }

  /**
   * Attribute a body diagnostic to the active macro invocation when
   * expansion context is installed (Phase 6 item 10).
   *
   * @param d - Original body-type diagnostic.
   * @returns Possibly rewritten diagnostic with related traces.
   */
  private attributeDiagnostic(d: BodyTypeError): BodyTypeError {
    if (this.diagnosticExpansion === null) {
      return d;
    }
    // Already attributed (e.g. from ExprChecker.emitBodyDiag).
    if (d.related !== undefined && d.related.length > 0) {
      return d;
    }
    const related: { readonly message: string; readonly span: SourceSpan }[] = [
      { message: "generated syntax that produced this diagnostic", span: d.span },
      ...this.diagnosticExpansion.related,
    ];
    return {
      code: d.code,
      message: d.message,
      span: this.diagnosticExpansion.invocationSpan,
      related,
    };
  }

  /**
   * Register a function declaration's AST node and enclosing module
   * scope, so the BodyChecker can find the body when `typecheckBody`
   * is subsequently demanded.
   *
   * @param defId      - The function's DefId.
   * @param decl       - The function's AST node.
   * @param moduleScope - The enclosing module's top-level scope.
   */
  /**
   * Register a function's body for demand-driven typechecking.
   *
   * The {@link BodyChecker} needs three pieces of information per function:
   * the AST node, the enclosing module's top-level scope (for name
   * resolution inside the body), and the enclosing module's
   * `ConformanceEnv` Σ (for resolving operator-overloading and
   * method-resolution queries that desugar to interface method calls).
   *
   * @param defId                  - The function's DefId.
   * @param decl                   - The function's AST node.
   * @param moduleScope            - The enclosing module's top-level scope.
   * @param conformanceEnv         - The enclosing module's ConformanceEnv Σ.
   * @param extendStaticMethods    - The enclosing module's
   *                                 `extendStaticMethods` map for
   *                                 resolving qualified static-method
   *                                 calls of the form `TypeName.method()`.
   * @param extendInstanceMethods  - The enclosing module's
   *                                 `extendInstanceMethods` map for
   *                                 resolving Tier 1 inherent-method
   *                                 calls of the form `recv.method()`.
   *                                 Defaults to an empty map when not
   *                                 provided (e.g. for callers that
   *                                 haven't been updated yet).
   */
  /**
   * The scope chain root registered for `defId`'s body (Spec §6.2
   * file-scoped imports), or `null` when the body roots at the module
   * scope directly.
   */
  public chainRootFor(defId: DefId): Scope | null {
    return this.chainRootByFunDecl.get(defId) ?? null;
  }

  public registerFunDecl(
    defId: DefId,
    decl: FunDecl,
    moduleScope: Scope,
    conformanceEnv: ConformanceEnv,
    extendStaticMethods: ReadonlyMap<string, DefId>,
    extendInstanceMethods: ReadonlyMap<string, DefId> = new Map<string, DefId>(),
    moduleDefId: DefId | null = null,
    chainRootScope: Scope | null = null,
  ): void {
    this.funDecls.set(defId, decl);
    this.moduleScopes.set(defId, moduleScope);
    this.moduleConformanceEnvs.set(defId, conformanceEnv);
    if (moduleDefId !== null) {
      this.moduleDefIdByFunDecl.set(defId, moduleDefId);
    }
    if (chainRootScope !== null) {
      this.chainRootByFunDecl.set(defId, chainRootScope);
    }
    // Merge the global union into the per-function map so that
    // cross-module static methods (e.g. Ident::new from an AMU-backed
    // dependency package) are visible to the body typechecker's
    // Tier 1 method resolution without requiring every module to
    // redeclare the dependency's extend blocks.  This is critical for
    // source-free dependency compiles where AMU-primed packages
    // contribute extend methods to the global union via
    // registerFunDecl / mergeExtendStaticMethods, but the body
    // typechecker only receives the per-function map.
    const mergedStatic: Map<string, DefId> = new Map(extendStaticMethods);
    for (const [key, methodDefId] of this.globalExtendStaticMethods) {
      if (!mergedStatic.has(key)) {
        mergedStatic.set(key, methodDefId);
      }
    }
    this.moduleExtendStaticMethods.set(defId, mergedStatic);
    const mergedInstance: Map<string, DefId> = new Map(extendInstanceMethods);
    for (const [key, methodDefId] of this.globalExtendInstanceMethods) {
      if (!mergedInstance.has(key)) {
        mergedInstance.set(key, methodDefId);
      }
    }
    this.moduleExtendInstanceMethods.set(defId, mergedInstance);
    // Macro expansion may rewrite the body before typecheck_body; drop any
    // stale TypedBody so the expanded AST is rechecked.
    this.cache.delete(defId);
    // Merge defining-package witnesses so existential coercion at expansion
    // sites can see `conform Stdout to Writer` and similar (Spec §6.9.1).
    for (const witness of conformanceEnv.all) {
      this.globalConformanceEnv.register(witness);
    }
    // Merge the per-module `extendStaticMethods` map into the global union
    // so that static methods can be resolved cross-module (e.g. TypeName.method()).
    for (const [key, methodDefId] of extendStaticMethods) {
      this.globalExtendStaticMethods.set(key, methodDefId);
    }
    // Merge the per-module `extendInstanceMethods` map into the global
    // union. Subsequent `extendInstanceMethodsOf(defId)` calls return
    // the global map, so the body typechecker's Tier 1 lookup sees
    // extend/conform methods declared in any module — necessary for
    // cross-module inherent-method resolution (Spec §8.4 Tier 1).
    for (const [key, methodDefId] of extendInstanceMethods) {
      this.globalExtendInstanceMethods.set(key, methodDefId);
    }
  }

  /**
   * Merge a module's ConformanceEnv witnesses into the global union without
   * registering a function decl.
   *
   * Used for packages that declare `conform` blocks but may not contribute
   * every witness through a FunDecl registration path (e.g. library modules
   * whose methods are only reached via expand-site typechecking).
   *
   * @param conformanceEnv - Module Σ to merge.
   */
  public mergeConformanceEnv(conformanceEnv: ConformanceEnv): void {
    for (const witness of conformanceEnv.all) {
      this.globalConformanceEnv.register(witness);
    }
  }

  /**
   * Register the module-level `using conform` directives lexically
   * active at each declaration of a resolved module (Master Plan §15.1
   * #4 / Spec §11.4.2 #4). Accumulates across modules: DefIds are
   * globally unique, so per-module maps merge without collision.
   *
   * @param masksByDef - The `usingConformMasksByDef` map from the
   *                     module's `ResolvedModule`.
   */
  public registerModuleUsingConformMasks(
    masksByDef: ReadonlyMap<DefId, readonly UsingConformDirective[]>,
  ): void {
    for (const [defId, directives] of masksByDef) {
      this.moduleUsingConformMasksByDef.set(defId, directives);
    }
  }

  /**
   * Deferred `using conform from m` carried-witness extractions keyed by
   * the enclosing function's DefId (Spec §11.4.6 #4). Populated during
   * body checking when a directive's instance expression's type mentions
   * an interface-bounded generic parameter of the enclosing declaration;
   * consumed by the Monomorphizer at stamp time, which resolves each
   * extraction's concrete carried witness and pins it with a span-scoped
   * mask. Accumulates across modules (DefIds are globally unique).
   */
  private readonly carriedWitnessExtractionsByDef: Map<DefId, CarriedWitnessExtraction[]> =
    new Map();

  /**
   * The collected deferred carried-witness extractions, keyed by the
   * enclosing function's DefId — handed to the Monomorphizer (Phase 9),
   * which resolves and pins them at stamp time (Spec §11.4.6 #4).
   */
  public get carriedWitnessExtractionsRef(): ReadonlyMap<
    DefId,
    readonly CarriedWitnessExtraction[]
  > {
    return this.carriedWitnessExtractionsByDef;
  }

  /**
   * Merge a module's `extendStaticMethods` map into the global union
   * without registering a function decl.
   *
   * This is used for AMU-only dependency packages whose extend
   * blocks were reconstructed from Section 3 exports during
   * priming. Without this pre-merge, cross-package static
   * method calls (e.g. `Ident::new` from AMU-backed
   * `core.meta.ast`) would fail to resolve in the body
   * typechecker's Tier 1 inherent-method resolution during
   * source-free compiles.
   *
   * @param extendStaticMethods - The module's `extendStaticMethods`
   *                               map to merge into the global union.
   */
  public mergeExtendStaticMethods(extendStaticMethods: ReadonlyMap<string, DefId>): void {
    for (const [key, methodDefId] of extendStaticMethods) {
      this.globalExtendStaticMethods.set(key, methodDefId);
    }
  }

  /**
   * Merge a module's `extendInstanceMethods` map into the global union
   * without registering a function decl.
   *
   * This is used for modules that declare `extend`/`conform` blocks
   * but have no top-level `Fun` decls (e.g. `external_a` which only
   * declares a struct + conform block). Without this pre-merge, those
   * modules' conformance methods would be invisible to the body
   * typechecker's Tier 1 inherent-method resolution.
   *
   * @param extendInstanceMethods - The module's `extendInstanceMethods`
   *                               map to merge into the global union.
   */
  public mergeExtendInstanceMethods(extendInstanceMethods: ReadonlyMap<string, DefId>): void {
    for (const [key, methodDefId] of extendInstanceMethods) {
      this.globalExtendInstanceMethods.set(key, methodDefId);
    }
  }

  /**
   * Look up the `ConformanceEnv` Σ for body typechecking of a function.
   *
   * Returns the global union of every registered module's witnesses so
   * expanded quote free names that introduce concrete types from the
   * defining package (e.g. `Stdout`) can still coerce into existentials
   * declared there (`any Writer`) at the expansion-site module.
   *
   * @param defId - The function's DefId (reserved for future per-module filters).
   * @returns The global ConformanceEnv, or the per-module env if no global
   *          witnesses have been merged yet.
   */
  public conformanceEnvOf(defId: DefId): ConformanceEnv | undefined {
    if (this.globalConformanceEnv.size > 0) {
      return this.globalConformanceEnv;
    }
    return this.moduleConformanceEnvs.get(defId);
  }

  /**
   * Look up the `extendStaticMethods` map for the module enclosing a
   * given function DefId.
   *
   * @param defId - The function's DefId.
   * @returns The map, or `undefined` if not registered.
   */
  public extendStaticMethodsOf(defId: DefId): ReadonlyMap<string, DefId> | undefined {
    void defId;
    return this.globalExtendStaticMethods;
  }

  /**
   * Look up the `extendInstanceMethods` map for the module enclosing
   * a given function DefId.
   *
   * Returns the global union of every registered module's
   * `extendInstanceMethods` map. Per Spec §8.4 Tier 1, inherent
   * instance-method resolution is global: a call `recv.method()`
   * resolves the method by the receiver's type DefId and method name,
   * regardless of which module declares the `extend`/`conform` block.
   *
   * @param defId - The function's DefId.
   * @returns The global map, or `undefined` if no modules have been
   *          registered yet.
   */
  public extendInstanceMethodsOf(defId: DefId): ReadonlyMap<string, DefId> | undefined {
    void defId;
    return this.globalExtendInstanceMethods;
  }

  /**
   * All body-typecheck diagnostics detected so far.
   */
  public get diagnosticsRef(): readonly BodyTypeError[] {
    return this.diagnostics;
  }

  /**
   * All effect-validation diagnostics detected so far.
   */
  public get effectDiagnosticsRef(): readonly EffectError[] {
    return this.effectDiagnostics;
  }

  /**
   * The number of typechecked bodies in the cache.
   */
  public get cachedCount(): number {
    return this.cache.size;
  }

  /**
   * Drop a cached typed body so `typecheck_body` can re-run after
   * pending `where` CTFE demands complete.
   *
   * @param defId - The function DefId.
   */
  public uncacheBody(defId: DefId): void {
    this.cache.delete(defId);
  }

  /**
   * Take and clear pending `where` CTFE demands from the last pass.
   *
   * @returns The pending requests.
   */
  public takePendingWhereCtfe(): WhereCtfeRequest[] {
    const pending: WhereCtfeRequest[] = this.pendingWhereCtfe;
    this.pendingWhereCtfe = [];
    return pending;
  }

  /**
   * Record a completed `ctfe_eval` result for a `where` predicate.
   *
   * @param request - The demand that completed.
   * @param value   - The MetaValue, or `null` on evaluation failure.
   */
  public recordWhereCtfeResult(request: WhereCtfeRequest, value: MetaValue | null): void {
    if (value === null) {
      return;
    }
    this.whereCtfeResults.set(whereCtfeCacheKey(request.targetDefId, request.args), value);
  }

  /**
   * Current diagnostic list length (for truncating a failed CTFE pass).
   *
   * @returns The diagnostic count.
   */
  public diagnosticsLength(): number {
    return this.diagnostics.length;
  }

  /**
   * Truncate diagnostics to `length` (discard a pass that must be retried).
   *
   * @param length - Kept prefix length.
   */
  public truncateDiagnostics(length: number): void {
    if (length < this.diagnostics.length) {
      this.diagnostics.splice(length);
    }
  }

  /**
   * Demand the typed body for a given `DefId`. Returns the cached
   * `TypedBody` if already computed; otherwise resolves and caches it.
   *
   * Builtin DefIds and DefIds without a registered FunDecl return a
   * synthetic empty TypedBody (no body to typecheck).
   *
   * @param defId - The DefId of the function to typecheck.
   * @returns The `TypedBody` for the function.
   */
  public typecheckBody(defId: DefId): TypedBody {
    const key: number = defId;
    const cached: TypedBody | undefined = this.cache.get(key);
    if (cached !== undefined) {
      return cached;
    }
    // Builtin DefIds have no body to typecheck.
    if (isBuiltinDefId(defId)) {
      const empty: TypedBody = emptyTypedBody(defId);
      this.cache.set(key, empty);
      return empty;
    }
    // Find the FunDecl AST node.
    const decl: FunDecl | undefined = this.funDecls.get(defId);
    if (decl === undefined) {
      // Not a function (or no body registered); nothing to typecheck.
      const empty: TypedBody = emptyTypedBody(defId);
      this.cache.set(key, empty);
      return empty;
    }
    // No body (abstract / interface method declaration).
    if (decl.body === null) {
      const empty: TypedBody = emptyTypedBody(defId);
      this.cache.set(key, empty);
      return empty;
    }
    // Recursive cycle detection: a function whose body calls itself
    // is not a real cycle (we only need the signature of callees,
    // which is already resolved). But if we re-enter typecheckBody
    // for the SAME DefId, we return a placeholder to avoid infinite
    // recursion.
    if (this.inProgress.has(key)) {
      return emptyTypedBody(defId);
    }
    this.inProgress.add(key);
    try {
      // Snapshot the diagnostics array so the TypedBody records how many
      // diagnostics THIS body's check window produced. Phase 8's
      // poison guard uses this to distinguish "poison already diagnosed"
      // (cascade suppression) from "poison with no explanation" (the
      // actual leak the E0400 covers).
      const diagMark: number = this.diagnostics.length + this.effectDiagnostics.length;
      const result: TypedBody = this.checkFunctionBody(defId, decl);
      const bodyDiagnosticCount: number =
        this.diagnostics.length + this.effectDiagnostics.length - diagMark;
      const withCount: TypedBody = { ...result, bodyDiagnosticCount };
      this.cache.set(key, withCount);
      return withCount;
    } finally {
      this.inProgress.delete(key);
    }
  }

  /**
   * Typecheck a function's body.
   *
   * Sets up the body context (scope chain, return type, raises set,
   * async/unsafe flags), runs the LocalNameBinder over the body's
   * statements, then typechecks each statement and the trailing
   * expression.
   *
   * @param defId - The function's DefId.
   * @param decl  - The function's AST node.
   * @returns The `TypedBody` summary.
   */
  private checkFunctionBody(defId: DefId, decl: FunDecl): TypedBody {
    const moduleScope: Scope | undefined = this.moduleScopes.get(defId);
    if (moduleScope === undefined) {
      return emptyTypedBody(defId);
    }
    // Resolve the function's signature.
    const sig: Signature = this.signatureChecker.signatureOf(defId);
    // Determine the declared return type.
    let returnType: TypeId | null = null;
    if (sig.returnType !== null) {
      returnType = this.interner.intern(sig.returnType);
    } else if (decl.retType !== null) {
      returnType = this.resolveTypeNode(decl.retType, moduleScope);
    }
    // Determine the declared raises set (as TypeIds).
    const raisesSet: TypeId[] = sig.raises.map((r) => this.interner.intern(r));
    // Determine async/unsafe/const from the declaration's modifiers.
    let isAsync: boolean = false;
    let isUnsafe: boolean = false;
    let isConstFun: boolean = false;
    let isMetaFun: boolean = false;
    for (const m of decl.modifiers) {
      if (m.kind === "Async") {
        isAsync = true;
      } else if (m.kind === "Unsafe") {
        isUnsafe = true;
      } else if (m.kind === "Const") {
        isConstFun = true;
      } else if (m.kind === "Meta") {
        isMetaFun = true;
      }
    }
    // Construct the body context. The ConformanceEnv Σ for the
    // enclosing module is passed in so the expression checker can
    // resolve operator-overloading and method-resolution queries
    // that desugar to interface method calls (e.g. `a + b` where
    // neither operand is a primitive → look up `conform LHS to Add[RHS]`).
    // The `extendStaticMethods` map is passed in so the expression
    // checker can resolve qualified static-method calls of the form
    // `TypeName.method()` (e.g. `FormatOptions.default()`).
    // The `extendInstanceMethods` map is passed in so the expression
    // checker's Tier 1 inherent-method resolution path can dispatch
    // `recv.method(args...)` calls where `method` is declared in an
    // `extend Type do fun method(self, ...) end` block (Spec §6.6 /
    // §8.4). Without this, calls like `header.is_corrupt()` would
    // fall through to the conservative default of returning the
    // receiver's type, producing spurious E0619 diagnostics.
    const conformanceEnv: ConformanceEnv | undefined = this.conformanceEnvOf(defId);
    const extendStaticMethods: ReadonlyMap<string, DefId> | undefined =
      this.extendStaticMethodsOf(defId);
    const extendInstanceMethods: ReadonlyMap<string, DefId> | undefined =
      this.extendInstanceMethodsOf(defId);
    const bodyContext: BodyContextImpl = new BodyContextImpl(
      moduleScope,
      returnType,
      raisesSet,
      conformanceEnv,
      extendStaticMethods,
      this.crossModuleStaticMethodResolver,
      isAsync,
      isUnsafe,
      extendInstanceMethods,
      this.crossModuleTypeResolver,
      sig.whereClauses,
      this.moduleDefIdByFunDecl.get(defId) ?? null,
      this.chainRootByFunDecl.get(defId) ?? null,
    );
    bodyContext.isConstFun = isConstFun;
    bodyContext.isMetaFun = isMetaFun;
    bodyContext.funDefId = defId;
    bodyContext.registerCarriedWitnessExtraction = (extraction: CarriedWitnessExtraction): void => {
      let list: CarriedWitnessExtraction[] | undefined =
        this.carriedWitnessExtractionsByDef.get(defId);
      if (list === undefined) {
        list = [];
        this.carriedWitnessExtractionsByDef.set(defId, list);
      }
      list.push(extraction);
    };
    bodyContext.whereCtfeHost = this.whereCtfeHost;
    // Phase 6 item 8: free names in expanded quote AST resolve against the
    // synthesizing macro's origin module (e.g. `stdout` from `std.println`).
    bodyContext.resolveOriginModuleName = this.originModuleNameResolver;
    bodyContext.funKindOf = (calleeId: DefId): "meta" | "const" | "runtime" | "extern" => {
      if (isBuiltinDefId(calleeId)) {
        // Compiler intrinsics are available in const contexts.
        return "const";
      }
      const calleeDecl: FunDecl | undefined = this.funDecls.get(calleeId);
      if (calleeDecl === undefined) {
        return "runtime";
      }
      if (calleeDecl.modifiers.some((m) => m.kind === "Meta")) {
        return "meta";
      }
      if (calleeDecl.modifiers.some((m) => m.kind === "Const")) {
        return "const";
      }
      return "runtime";
    };
    // Master Plan §15.1 #4 / Spec §11.4.2 #4: module-level `using
    // conform` directives that textually precede this declaration mask
    // overlapping witnesses for the WHOLE body (their lexical scope is
    // the remainder of the file). Push them before the body walk; the
    // body-level directives are pushed at their source position by the
    // StmtChecker/ExprChecker statement-list walks.
    const moduleUsingConformMasks: readonly UsingConformDirective[] =
      this.moduleUsingConformMasksByDef.get(defId) ?? [];
    for (const directive of moduleUsingConformMasks) {
      // A directive whose witness never resolved already failed loudly at
      // its own site (E0801/E0802 in the binding pass); it masks nothing.
      if (directive.witnessId === "") {
        continue;
      }
      bodyContext.usingConformMasks.push(directive);
    }
    // Spec §11.2: verify the function's own `where`
    // clauses are satisfiable in this module (Case 35 is a declaration
    // with no call site — call-site-only checking would miss it).
    if (sig.whereClauses.length > 0) {
      const whereSubsts: Map<DefId, TypeId> = new Map();
      for (const gp of sig.genericParams) {
        whereSubsts.set(gp, this.interner.intern({ kind: "TypeVar", id: gp }));
      }
      const whereSolver: WhereSolver = new WhereSolver(
        this.interner,
        this.signatureChecker,
        moduleScope,
        conformanceEnv ?? null,
        this.whereCtfeHost,
      );
      whereSolver.solve(sig.whereClauses, whereSubsts, decl.span);
      // Phase 5's `diagnoseUndecidableWhereExprs` already reported a
      // statically-undecidable predicate for THIS declaration (loop-
      // invariant — computed once for the whole solver result set).
      const phase5Undecidable: boolean = this.signatureChecker.errorsRef.some(
        (se) =>
          se.defId === defId &&
          se.code === "E0613" &&
          se.message === "invalid where predicate (not a decidable compile-time proposition)",
      );
      for (const d of whereSolver.diagnosticsRef) {
        // Plan §20.1 diagnostic exactness: the solver's undecidable
        // fallback re-reports the SAME defect Phase 5 already diagnosed
        // at the precise clause span — one defect must yield one
        // diagnostic, so the Phase-7 whole-decl-span spelling is
        // suppressed. Solver diagnostics of any other shape (conformance
        // violations, CTFE failures) are Phase 7's exclusive
        // responsibility and always surface.
        const isDuplicateUndecidable: boolean =
          phase5Undecidable &&
          d.code === "E0613" &&
          d.message === "invalid where predicate (not a decidable compile-time proposition)";
        if (!isDuplicateUndecidable) {
          this.diagnostics.push(this.attributeDiagnostic(d));
        }
      }
    }
    // Construct the effect checker with the function's effect context.
    const initialCtx: EffectContext = makeFunctionEffectContext(raisesSet, isAsync, isUnsafe);
    const effectChecker: EffectChecker = new EffectCheckerClass(this.interner, initialCtx);
    // Construct the expression checker.
    const exprChecker: ExprChecker = new ExprChecker(
      this.interner,
      this.signatureChecker,
      effectChecker,
      bodyContext,
      this.spawnViolationKeys,
    );
    // Phase 6 item 10: attribute generated-syntax diagnostics to the
    // active macro invocation span when expansion context is installed.
    if (this.diagnosticExpansion !== null) {
      exprChecker.setDiagnosticExpansion(
        this.diagnosticExpansion.invocationSpan,
        this.diagnosticExpansion.related,
      );
    }
    // Spec §6.4.1: a `const fun` must not return a
    // heap-owning library type across the CTFE→runtime boundary.
    if (isConstFun && returnType !== null) {
      const retRepr = this.interner.resolve(returnType);
      if (isHeapOwningTypeRepr(retRepr, this.signatureChecker)) {
        this.diagnostics.push({
          code: E0502_CONST_VALUE_LEAKS_CTFE_PTR,
          message: "const fun returns heap-allocated value; allocation cannot cross CTFE boundary",
          span: decl.span,
        });
      }
    }
    // Spec §4.1: reject `Nat` as a runtime return type.
    if (returnType !== null && isNatTypeRepr(this.interner.resolve(returnType))) {
      this.diagnostics.push({
        code: E0424_NAT_RUNTIME_TYPE,
        message: "'Nat' is a compile-time type and cannot be used as a runtime value type",
        span: decl.retType !== null ? decl.retType.span : decl.span,
      });
    }
    // Construct the statement checker.
    const stmtChecker: StmtChecker = new StmtChecker(effectChecker, exprChecker, bodyContext);
    // Wire the statement-checker callback so ExprChecker can delegate
    // Let/Var/Defer/Decl statements back to StmtChecker.
    bodyContext.stmtCheckerCallback = (s: Stmt, expected: TypeId | null): TypeId =>
      stmtChecker.checkStmt(s, expected);
    // Bind the function's generic parameters into the body's scope
    // BEFORE the function's value parameters. This is critical: a
    // parameter's type annotation may reference a generic type
    // variable (e.g. `fun process_generic_stream[T](device: mut T)`
    // references `T` in `device: mut T`). If the type variable is
    // not yet bound when the parameter's type is resolved, the
    // TypeNodeResolver will fail to find `T` and return `Error`,
    // causing the parameter to be mistyped and every subsequent
    // method-call on it to fall through Tier 1/2/3 to the
    // conservative default.
    //
    // We use the canonical DefIds allocated by the signature checker
    // (stored in `sig.genericParams`) — these are the same DefIds
    // the signature checker used when it constructed `T`'s
    // typeAlias signature whose `selfType` is `TypeVar(defId)`.
    // Binding them in the body's TYPE namespace (via `bindTypeLocal`)
    // makes `resolveTypeNode(p.ty, currentScope)` find `T` and
    // resolve it to the same `TypeVar(defId)` the signature checker
    // uses, so Tier 3 method resolution can correlate the receiver's
    // TypeVar id back to the matching `where T: ...` clause.
    bodyContext.pushScope();
    // Bind the function's generic parameters FIRST. This includes the
    // synthesized `Self` generic parameter of an `extend Iface` method
    // (the signature checker allocates it together with the implicit
    // `where Self: Iface` bound so Tier 3 can dispatch interface-self
    // calls). That binding is AUTHORITATIVE: the nominal-type `Self`
    // fallback below would otherwise insert a WRONG `Self` first —
    // e.g. binding `Self` to the RETURN type's DefId for
    // `extend Reader do fun read_line(self: mut Self) -> String` — and
    // Tier 3's clause matcher would then compare `Self`=ReturnDefId
    // against the receiver TypeVar=SyntheticSelfDefId and silently
    // reject the clause (E0421 on a method that exists on the bound
    // interface).
    const hasSyntheticSelfGeneric: boolean = sig.genericParams.some((pid: DefId): boolean => {
      const sym = this.signatureChecker.defTableRef.lookup(pid);
      return sym !== undefined && sym.kind === "genericParam" && sym.name === "Self";
    });
    // Resolve `Self` for methods inside structs/enums/unions/interfaces/conforms/extends.
    let selfDefId: DefId | null = null;
    if (!hasSyntheticSelfGeneric) {
      if (sig.params.length > 0) {
        let pTy: TypeRepr = sig.params[0]!.ty;
        while (
          pTy.kind === "Ref" ||
          pTy.kind === "MutBypass" ||
          pTy.kind === "Ptr" ||
          pTy.kind === "Maybe"
        ) {
          pTy = this.interner.resolve(pTy.inner);
        }
        if (
          pTy.kind === "Struct" ||
          pTy.kind === "Enum" ||
          pTy.kind === "Union" ||
          pTy.kind === "Opaque"
        ) {
          selfDefId = pTy.defId;
        }
      }
      if (selfDefId === null && sig.returnType !== null) {
        let rTy: TypeRepr = sig.returnType;
        while (
          rTy.kind === "Ref" ||
          rTy.kind === "MutBypass" ||
          rTy.kind === "Ptr" ||
          rTy.kind === "Maybe"
        ) {
          rTy = this.interner.resolve(rTy.inner);
        }
        if (
          rTy.kind === "Struct" ||
          rTy.kind === "Enum" ||
          rTy.kind === "Union" ||
          rTy.kind === "Opaque"
        ) {
          selfDefId = rTy.defId;
        }
      }
    }
    if (selfDefId !== null) {
      bodyContext.bindTypeLocal("Self", selfDefId);
      bodyContext.currentScope.insert("value", "Self", selfDefId, SYNTHETIC_SPAN_PLACEHOLDER);
    }
    for (const paramDefId of sig.genericParams) {
      const sym = this.signatureChecker.defTableRef.lookup(paramDefId);
      if (sym !== undefined && sym.kind === "genericParam") {
        bodyContext.bindTypeLocal(sym.name, paramDefId);
      }
    }
    // Bind the function's parameters into the body's initial scope.
    // Use `bodyContext.currentScope` (not the bare moduleScope) so the
    // parameter type annotations can resolve generic type variables
    // bound above (e.g. `device: mut T` finds `T` in the current scope).
    for (let i: number = 0; i < decl.params.params.length; i += 1) {
      const p: Param = decl.params.params[i]!;
      if (p.kind === "Regular") {
        const name: string = p.name.kind === "Name" ? p.name.name : "_";
        const sigParam: ParamInfo | undefined = sig.params[i];
        const paramType: TypeId =
          sigParam !== undefined && sigParam.ty.kind !== "Error"
            ? this.interner.intern(sigParam.ty)
            : this.resolveTypeNode(p.ty, bodyContext.currentScope);
        if (isNatTypeRepr(this.interner.resolve(paramType))) {
          this.diagnostics.push({
            code: E0424_NAT_RUNTIME_TYPE,
            message: "'Nat' is a compile-time type and cannot be used as a runtime value type",
            span: p.ty.span,
          });
        }
        bodyContext.bindLocal(name, paramType);
      }
    }
    // Typecheck the body.
    let exprCount: number = 0;
    let stmtCount: number = 0;
    let bodyType: TypeId = this.interner.intern(voidType());
    let diverges: boolean = false;
    const body: FunBody = decl.body as FunBody;
    // §11.4.6 #4: the function body's textual end, recorded for the
    // walk — a `using conform from m` directive at function-body level
    // derives its extraction's lexical range from it. An empty body
    // (`do end`) has no statement span to record.
    const bodyListEnd: SourceSpan | null =
      body.kind === "Expr"
        ? body.expr.span
        : body.stmts.length > 0
          ? body.stmts[body.stmts.length - 1]!.span
          : null;
    if (bodyListEnd !== null) {
      exprChecker.pushStmtListEnd(bodyListEnd);
    }
    if (body.kind === "Expr") {
      bodyType = exprChecker.checkExpr(body.expr, returnType);
      exprChecker.diagnoseEscapingBorrowClosure(body.expr, body.expr.span);
      exprCount += 1;
    } else {
      const stmts: readonly Stmt[] = body.stmts;
      // Bidirectional tail-inference: detect when the trailing
      // statement is a Path reference to a name bound by an earlier
      // Let (with no type annotation), so the function's declared
      // return type can be propagated to that Let's initializer.
      // This enables patterns like `let val = handle ... case _ => 0 end; val`
      // where the function returns `U32` — without this, the `0`
      // literals would default to `I64` (Spec §4.7) and fail to unify
      // with `U32`, producing a spurious E0631.
      const tailInferredName: string | null = exprChecker.detectTailInferredLetName(
        stmts,
        returnType,
      );
      for (let i: number = 0; i < stmts.length; i++) {
        const s: Stmt = stmts[i]!;
        const isLast: boolean = i === stmts.length - 1;
        // Only a trailing *expression* statement receives the function
        // return type. A trailing `let`/`var` must not see `Void` (or
        // any other return type) as the initializer's expected type —
        // that forced pattern/init checks under Void and rejected valid
        // Spec §5.2 / §7.5 trailing bindings (good-code suite FPs).
        let localExpected: TypeId | null = isLast && s.kind === "Expr" ? returnType : null;
        // For the tail-inferred Let, propagate `returnType` so its
        // initializer receives bidirectional inference.
        if (
          tailInferredName !== null &&
          s.kind === "Let" &&
          s.pattern.kind === "Ident" &&
          s.pattern.name === tailInferredName &&
          s.typeAnn === null
        ) {
          localExpected = returnType;
        }
        const t: TypeId = stmtChecker.checkStmt(s, localExpected);
        stmtCount += 1;
        if (s.kind === "Expr") {
          exprCount += 1;
          bodyType = t;
          if (isLast && returnType !== null) {
            exprChecker.diagnoseEscapingBorrowClosure(s.expr, s.span);
            // The trailing expression must match the return type.
            if (!exprChecker.typesCompatible(t, returnType)) {
              this.diagnostics.push({
                code: "E0631",
                message: `function body's last expression type ${this.formatTypeForDiag(t)} does not match declared return type ${this.formatTypeForDiag(returnType)}`,
                span: s.span,
              });
              exprChecker.suppressTypeMismatchAt(s.span);
              exprChecker.suppressTypeMismatchAt(s.expr.span);
            }
          }
          // Detect divergence: if the trailing expression is a
          // Return/Raise/Panic, mark the body as diverging.
          if (s.expr.kind === "Return" || s.expr.kind === "Raise" || s.expr.kind === "Panic") {
            diverges = true;
            bodyType = this.interner.intern(neverType());
          }
        }
      }
    }
    if (bodyListEnd !== null) {
      exprChecker.popStmtListEnd();
    }
    const unusedParams: { name: string; span: SourceSpan }[] = [];
    for (const p of decl.params.params) {
      if (p.kind === "Regular" && p.name.kind === "Name") {
        unusedParams.push({ name: p.name.name, span: p.name.span });
      }
    }
    // Spec §14.5.2: unused-name warnings are on unless explicitly silenced.
    // `@allow(unused)` on the function silences them for that body.
    if (!this.functionAllowsUnused(decl)) {
      exprChecker.warnUnusedBindings(unusedParams, body);
    }
    // Pop the body scope. Module-level and body-level `using conform`
    // masks die with the body (their lexical scope never escapes the
    // enclosing function).
    bodyContext.usingConformMasks.popTo(0);
    bodyContext.popScope();
    // Collect diagnostics from the ExprChecker (Phase 6 item 10 attribution).
    for (const d of exprChecker.diagnosticsRef) {
      this.diagnostics.push(this.attributeDiagnostic(d));
    }
    for (const d of effectChecker.errorsRef) {
      this.effectDiagnostics.push(d);
    }
    // Run the linear type checker (Phase 7, §13.5). The linear checker
    // verifies that every `Task[T]` binding is consumed by `await`,
    // `cancel`, or `unsafe_detach` before scope exit (E0610). It also
    // detects Task-with-borrowed-regions moved into MutBypass (E0611)
    // and unsafe_detach of tasks with captured borrows (E0612 / §12.5).
    // The E0710 yield check is Phase 8 AsyncBorrowCheck's (§14.8).
    // Consumption sites are matched by DefId, not by name.
    // Spec §6.2 file-scoped imports: consumption matching (unsafe_detach)
    // resolves names through the declaring file's import scope when one
    // exists — the import binding lives there, not in the module scope.
    const moduleScopeForLinear: Scope = this.chainRootFor(defId) ?? moduleScope;
    // Bridge the converted `LookupResult<DefId>`-returning resolvers to
    // the legacy `DefId | null` LinearTypeChecker option contract. The
    // const-initializer ternaries below are acceptable coercions per the
    // conversion playbook; the bridges will be removed once
    // LinearTypeChecker's option types are migrated to `LookupResult`.
    const unsafeDetachResult: LookupResult<DefId> =
      this.resolveUnsafeDetachDefId(moduleScopeForLinear);
    const unsafeDetachId: DefId | null = unsafeDetachResult.ok ? unsafeDetachResult.value : null;
    // Spec §12.1: Task[T] bindings are tracked by their TYPECHECKED type
    // (async-fun calls, `async do` blocks, and `spawn` shapes alike), not
    // only by the syntactic spawn form. The typing map and the Task
    // predicate come from the ExprChecker that just typechecked this
    // body, so the linear pass observes the same types the MIR lowerer
    // will.
    const typingForLinear: ReadonlyMap<
      Expr,
      { readonly typeId: TypeId; readonly resolvedCalleeDefId: DefId | null }
    > = exprChecker.peekExprTyping();
    const linearChecker: LinearTypeChecker = new LinearTypeChecker(this.interner, {
      unsafeDetachDefId: unsafeDetachId,
      resolveValuePathDefId: (path: Path): DefId | null => {
        const r: LookupResult<DefId> = this.resolveValuePathDefId(path, moduleScopeForLinear);
        const id: DefId | null = r.ok ? r.value : null;
        return id;
      },
      typeOfExpr: (expr: Expr): TypeId | null => {
        const info = typingForLinear.get(expr);
        return info !== undefined ? info.typeId : null;
      },
      isTaskTypeId: (typeId: TypeId): boolean => exprChecker.isTaskType(typeId),
      exprCapturesLocalBorrowRegions: (expr: Expr): boolean =>
        exprChecker.exprCapturesLocalBorrowRegions(expr),
    });
    linearChecker.checkFunction(decl, isAsync);
    for (const d of linearChecker.diagnosticsRef) {
      this.diagnostics.push(this.attributeDiagnostic(d));
    }
    // Determine diverges: if the body's last statement was a Return,
    // or if the body's type is Never.
    if (!diverges) {
      const bodyRepr: TypeRepr = this.interner.resolve(bodyType);
      if (bodyRepr.kind === "Never") {
        diverges = true;
      }
    }
    return {
      defId,
      exprCount,
      stmtCount,
      deferCount: bodyContext.deferStack.length,
      diverges,
      // Overwritten by typecheckBody with the real diagnostics-window
      // delta; zero here keeps any direct caller of checkFunctionBody
      // honest (a body checked without a window is treated as undiagnosed
      // poison, which fails loud rather than silent).
      bodyDiagnosticCount: 0,
      exprTyping: exprChecker.takeExprTyping(),
    };
  }

  /**
   * Whether `@allow(unused)` silences unused-name warnings for `decl`.
   *
   * Spec §14.5.2 requires those warnings unless they are explicitly
   * silenced. Argument shape is checked by attribute validation; this
   * only detects the silence.
   *
   * @param decl - The function being checked.
   * @returns `true` when unused names in this function should not be warned.
   */
  private functionAllowsUnused(decl: FunDecl): boolean {
    for (const attr of decl.attributes) {
      if (attr.name !== "allow") {
        continue;
      }
      for (const arg of attr.args) {
        if (
          arg.kind === "Path" &&
          arg.path.segments.length === 1 &&
          arg.path.segments[0]!.name === "unused"
        ) {
          return true;
        }
      }
    }
    return false;
  }

  /**
   * Resolve the canonical DefId of `core::unsafe_detach` from a module
   * scope. Caches the first successful lookup.
   *
   * @param moduleScope - A module scope that may bind `unsafe_detach`.
   * @returns `LookupResult<DefId>` — succeeds with the DefId when
   *          `unsafe_detach` is visible (cached or freshly discovered),
   *          fails with `NotFound` otherwise.
   */
  private resolveUnsafeDetachDefId(moduleScope: Scope): LookupResult<DefId> {
    if (this.unsafeDetachDefId !== null) {
      return ok<DefId, NotFound>(this.unsafeDetachDefId);
    }
    const binding = moduleScope.lookupLocal("value", "unsafe_detach");
    if (binding !== null) {
      this.unsafeDetachDefId = binding.defId;
      return ok<DefId, NotFound>(binding.defId);
    }
    // Also scan every registered function's module scope in case the
    // current module has not yet imported `core` into its local map
    // but another registered module has.
    for (const scope of this.moduleScopes.values()) {
      const b = scope.lookupLocal("value", "unsafe_detach");
      if (b !== null) {
        this.unsafeDetachDefId = b.defId;
        return ok<DefId, NotFound>(b.defId);
      }
    }
    return notFound<DefId>();
  }

  /**
   * Resolve a value-namespace path to its DefId against the given
   * module scope (and any nested local scopes via the module root).
   *
   * @param path        - The path to resolve.
   * @param moduleScope - The enclosing module scope.
   * @returns `LookupResult<DefId>` — succeeds with the DefId when the
   *          path resolves, fails with `NotFound` otherwise.
   */
  private resolveValuePathDefId(path: Path, moduleScope: Scope): LookupResult<DefId> {
    if (path.segments.length === 0) {
      return notFound<DefId>();
    }
    const name: string =
      path.segments.length === 1
        ? path.segments[0]!.name
        : path.segments[path.segments.length - 1]!.name;
    const binding =
      lookupInScopeChain(moduleScope, "value", name) ?? moduleScope.lookupLocal("value", name);
    if (binding === null) {
      return notFound<DefId>();
    }
    return ok<DefId, NotFound>(binding.defId);
  }

  /**
   * Resolve a `TypeNode` to a `TypeId` using the signature checker's
   * type resolver. The body checker uses this for return-type
   * annotations and parameter types.
   *
   * @param node        - The AST type node.
   * @param moduleScope - The enclosing module scope (for name resolution).
   * @returns The resolved TypeId (or Error on failure).
   */
  private resolveTypeNode(node: TypeNode, moduleScope: Scope): TypeId {
    return resolveTypeNodeWithScope(node, moduleScope, this.signatureChecker, this.interner);
  }

  /**
   * Format a `TypeId` for inclusion in a diagnostic message.
   *
   * Produces a human-readable rendering of the `TypeRepr` underlying the
   * given `TypeId`. Used by the body-type-mismatch diagnostic to show the
   * actual mismatched types, aiding debugging of cascading type errors.
   *
   * @param typeId - The type to format.
   * @returns A short string rendering of the type.
   */
  private formatTypeForDiag(typeId: TypeId): string {
    const repr: TypeRepr = this.interner.resolve(typeId);
    return formatTypeReprForError(
      repr,
      (tid) => this.interner.resolve(tid),
      (defId) => this.signatureChecker.defTableRef.lookup(defId)?.name ?? null,
    );
  }
}

// ---------------------------------------------------------------------------
// BodyContext implementation
// ---------------------------------------------------------------------------

/**
 * The mutable body typechecking context: scope chain, return type,
 * raises set, defer stack, and the statement-checker callback.
 *
 * The `BodyContext` is constructed once per function body. It is
 * passed to the ExprChecker and StmtChecker, which use it to:
 *  - Push/pop scopes when entering blocks, match arms, etc.
 *  - Bind local names (let/var patterns) into the current scope.
 *  - Look up the current return type for `return` validation.
 *  - Look up the current scope for path resolution.
 *  - Register `defer` expressions for cleanup at scope exit.
 *  - Delegate Let/Var/Defer/Decl statement typechecking back to the
 *    StmtChecker via the callback.
 */
export interface BodyContext {
  /** The module-top scope (root of the scope chain). */
  readonly moduleScope: Scope;
  /** The current scope (top of the scope stack). */
  readonly currentScope: Scope;
  /** The function's declared return type (or null for inferred). */
  readonly returnType: TypeId | null;
  /**
   * The enclosing module's ConformanceEnv Σ, used to resolve operator
   * overloading and method-resolution queries. May be `null` for
   * tests that don't wire up the conformance environment.
   */
  readonly conformanceEnv: ConformanceEnv | null;
  /**
   * The active `using conform` mask set for this body (Master Plan
   * §15.1 #4 / Spec §11.4.2 #4). Module-level directives lexically
   * covering this function are pushed by the BodyChecker for the
   * whole body walk; body-level `using conform` statements are pushed
   * by the StmtChecker at their source position (via
   * {@link ExprChecker.processUsingConformDecl}) and popped when the
   * enclosing statement list exits. Witness-selection sites consult
   * it so `E0801` ambiguity has the Spec-mandated recovery path.
   */
  readonly usingConformMasks: UsingConformMaskSet;
  /**
   * The enclosing module's `extendStaticMethods` map, used to resolve
   * qualified static-method calls of the form `TypeName.method()`.
   * May be `null` for tests that don't wire up the extend-static-method
   * lookup.
   */
  readonly extendStaticMethods: ReadonlyMap<string, DefId> | null;
  /**
   * The enclosing module's `extendInstanceMethods` map, used to
   * resolve Tier 1 inherent-method calls of the form
   * `recv.method(args...)` where `method` is declared in an
   * `extend Type do fun method(self, ...) end` block (Spec §6.6 /
   * §8.4). The map is keyed by `${typeDefId}::${methodName}`. May be
   * `null` for tests that don't wire up the extend-instance-method
   * lookup.
   */
  readonly extendInstanceMethods: ReadonlyMap<string, DefId> | null;
  /**
   * The cross-module static-method resolver, used to resolve
   * 3-segment path calls of the form `PackageName.TypeName.method()`
   * (e.g. `core.MutBypass.new(false)`). May be a no-op resolver for
   * tests that don't wire up cross-module resolution.
   */
  readonly crossModuleStaticMethodResolver: CrossModuleStaticMethodResolver;
  /**
   * The cross-module type resolver, used to resolve
   * `PackageName.TypeName` to its type DefId. Required for 3-segment
   * qualified interface method calls of the form
   * `PackageName.InterfaceName::method(receiver, args...)` (e.g.
   * `std.Display::fmt(ref val, mut f, ref opts)`). May be a no-op
   * resolver for tests that don't wire up cross-module resolution.
   */
  readonly crossModuleTypeResolver: CrossModuleTypeResolver;
  /**
   * The enclosing function's `where` clauses, used by Tier 3
   * generic-bounds method resolution (Spec §8.4 tier 3). When the
   * receiver of a method call is a generic type variable `T` and the
   * function declares `where T: Iface1 & Iface2`, the body
   * typechecker searches each bound interface for the method name
   * and applies the resolved interface-method signature.
   */
  readonly whereClauses: readonly WhereClause[];
  /**
   * The owning module symbol's DefId (§10.2). Phase 7 allocates permanent
   * DefIds for body-nested declarations anchored to this parent so AMU
   * canonical-ID linkage can resolve their ownership. `null` only for
   * contexts constructed without module registration (tests).
   */
  readonly moduleDefId: DefId | null;
  /**
   * The declaring FILE's import scope (Spec §6.2 file-scoped imports),
   * when one is interposed between the body scopes and the module scope.
   * `lookupLocal` against it resolves imported aliases without seeing
   * function-body locals. `null` when the body roots directly at the
   * module scope (synthetic/AMU-primed decls, tests).
   */
  readonly fileImportScope: Scope | null;
  /**
   * Whether the enclosing function is a `const fun` (Spec §6.4.1 /
   * see the const-fun evaluation rules). Call sites inside a const fun may only target other
   * `const` / `meta` functions.
   */
  readonly isConstFun: boolean;
  /**
   * Whether the enclosing function is a `meta fun` (Spec §11).
   * Runtime `@implicit_unquote` rewriting is suppressed inside meta
   * bodies so meta→meta calls keep their AST `Expr` signatures.
   */
  readonly isMetaFun: boolean;
  /**
   * Driver-memoized `ctfe_eval` host for `where` expression predicates
   * (Master Plan §13.7). `null` in tests that do not wire CTFE.
   */
  readonly whereCtfeHost: WhereCtfeHost | null;
  /**
   * Resolve a name in the value or type namespace of a macro-defining
   * origin module (Phase 6 item 8 / Spec §12.3.1). Used when expanded
   * quote paths carry `originModuleId` so free names like `stdout` bind
   * in the macro's package rather than the expansion-site module.
   *
   * @param originModuleId - Defining module of the synthesizing macro.
   * @param name           - Unqualified identifier to look up.
   * @param namespace       - `"value"` or `"type"`.
   * @returns `LookupResult<DefId>` — succeeds with the DefId when the
   *          name resolves in the origin module, fails with `NotFound`
   *          otherwise.
   */
  resolveOriginModuleName(
    originModuleId: number,
    name: string,
    namespace: "value" | "type",
  ): LookupResult<DefId>;
  /**
   * Classify a function DefId for const-fun purity checks.
   *
   * @param defId - The callee DefId.
   * @returns `"meta"` / `"const"` / `"runtime"` / `"extern"`.
   */
  funKindOf(defId: DefId): "meta" | "const" | "runtime" | "extern";
  /**
   * The enclosing function's own DefId (the `typecheckBody` query key).
   * `null` only for contexts constructed outside a function walk (tests).
   * `using conform from m` directives (Spec §11.4.6 #4) key their
   * deferred carried-witness extractions on it for Phase 9.
   */
  funDefId: DefId | null;
  /**
   * Register a deferred `using conform from m` carried-witness
   * extraction for the enclosing function (Spec §11.4.6 #4). Resolved
   * and pinned at Phase 9 stamp time via the Monomorphizer.
   */
  registerCarriedWitnessExtraction(extraction: CarriedWitnessExtraction): void;
  /** Push a child scope. */
  pushScope(): void;
  /** Pop the current scope. */
  popScope(): void;
  /** Bind a local name into the current scope (value namespace).
   *
   * `hygieneId` threads the §11.7 hygiene tag of the
   * declaring pattern through to `Scope.insert`, so a macro expansion's
   * `var f` is keyed `f#hN` and can coexist with a user's bare `f`.
   * Untagged (undefined/0) bindings keep the bare-name key.
   */
  bindLocal(name: string, type: TypeId, mutable?: boolean, hygieneId?: number): void;
  /**
   * Whether a currently-bound local is mutable (`var`).
   * Fails with `NotFound` when `name` is not a local in the scope chain.
   *
   * @param name - The local name.
   * @returns `LookupResult<boolean>` — succeeds with `true`/`false` for
   *          a known local, fails with `NotFound` otherwise.
   */
  isLocalMutable(name: string): LookupResult<boolean>;
  /**
   * Mark a local as holding a Unique-capture closure.
   */
  markUniqueCaptureLocal(name: string): void;
  /**
   * Whether a local holds a Unique-capture closure.
   */
  isUniqueCaptureLocal(name: string): boolean;
  /**
   * Mark a local as holding a closure that captured a local borrow
   * (Master Plan §13.4.1 item 4 / `E0615`).
   *
   * @param name - The local name.
   */
  markBorrowCapturingClosureLocal(name: string): void;
  /**
   * Whether a local holds a borrow-capturing closure.
   *
   * @param name - The local name.
   * @returns `true` if marked by {@link markBorrowCapturingClosureLocal}.
   */
  isBorrowCapturingClosureLocal(name: string): boolean;
  /**
   * Update the recorded TypeId of an already-bound local (used when a
   * named closure is pre-bound so its body can see `self`, then the
   * inferred function type replaces the placeholder).
   *
   * @param name - The local name.
   * @param type - The TypeId to record.
   */
  rebindLocalType(name: string, type: TypeId): void;
  /** Allocate a fresh ephemeral DefId. */
  allocEphemeralDefId(kind?: SymbolKind, name?: string, span?: SourceSpan): DefId;
  /**
   * Bind a local type name into the current scope's TYPE namespace.
   * Used for generic type parameters (`T` in `fun f[T](...)`), which
   * must be resolvable by `resolveTypeNode` when it looks up the
   * parameter's type annotation (e.g. `device: mut T`).
   */
  bindTypeLocal(name: string, defId: DefId): void;
  /** Push a `defer` expression onto the defer stack. */
  pushDefer(expr: Expr): void;
  /** Derive a child effect context for `unsafe`. */
  enterUnsafe(parent: EffectContext): EffectContext;
  /** Derive a child effect context for `async`. */
  enterAsync(parent: EffectContext): EffectContext;
  /** Derive a child effect context for `defer`. */
  enterDefer(parent: EffectContext): EffectContext;
  /** Derive a child effect context for a loop body. */
  enterLoop(parent: EffectContext): EffectContext;
  /** Derive a child effect context for a `handle` arm. */
  enterHandleArm(parent: EffectContext): EffectContext;
  /**
   * Derive a child effect context for a `handle` expression's inner
   * expression. The child context adds the handled error types to the
   * `handledErrors` set, so that calls propagating those errors do not
   * emit E0606 (the `handle` will catch them).
   */
  enterHandle(
    parent: EffectContext,
    handledErrors: readonly TypeId[],
    catchesAllErrors?: boolean,
  ): EffectContext;
  /**
   * Look up a builtin's DefId by source name.
   *
   * @param name - The builtin name (e.g. `"Text"`, `"Maybe"`, `"I32"`).
   * @returns `LookupResult<DefId>` — succeeds with the DefId when the
   *          builtin exists, fails with `NotFound` otherwise.
   */
  builtinDefId(name: string): LookupResult<DefId>;
  /**
   * Look up the TypeId of an ephemeral local DefId (allocated by
   * `bindLocal`). Returns `null` if the DefId is not an ephemeral
   * local or if its type was not recorded.
   *
   * This side-table lookup is necessary because `bindLocal` allocates
   * negative DefIds that are not registered in the signature checker's
   * `signatureOf(DefId)` cache. Without this lookup, downstream
   * queries like `typeIdOfDefId(localDefId)` would return `Error` for
   * all locals, breaking field access on local variables (e.g.
   * `m.data` where `m` is a function parameter).
   *
   * @param defId - The ephemeral local DefId (negative).
   * @returns `LookupResult<TypeId>` — succeeds with the local's TypeId
   *          when recorded, fails with `NotFound` otherwise.
   */
  localTypeOf(defId: DefId): LookupResult<TypeId>;
  /** The statement-checker callback (set by BodyChecker). */
  readonly stmtCheckerCallback: ((s: Stmt, expected: TypeId | null) => TypeId) | null;
}

/**
 * The concrete `BodyContext` implementation.
 */
class BodyContextImpl implements BodyContext {
  /** The scope stack (top of stack = current scope). */
  private readonly scopeStack: Scope[] = [];
  /**
   * The REAL module scope (module-top declarations). Distinct from the
   * scope-stack bottom when §6.2 file-scoped imports interpose a file
   * import scope as the chain root: `moduleScope`-getter consumers use
   * `lookupLocal` against module-top tables, while chain walks from
   * `currentScope` traverse the file scope first.
   */
  private readonly moduleScopeRef: Scope;
  /** The declaring file's import scope, or `null` (see BodyContext). */
  readonly fileImportScope: Scope | null;
  /** The defer expression stack (LIFO). */
  readonly deferStack: Expr[] = [];
  /**
   * Side table mapping ephemeral local DefIds (allocated by
   * `bindLocal`) to their recorded TypeIds. Populated by `bindLocal`
   * and queried by `localTypeOf`. Necessary because the signature
   * checker's `signatureOf(DefId)` cache only knows about top-level
   * decls and builtins, not ephemeral locals.
   */
  private readonly localTypes: Map<DefId, TypeId> = new Map();
  /**
   * Side table mapping local names to mutability (`true` = `var`,
   * `false` = `let`). Spec §5.1
   */
  private readonly localMutability: Map<string, boolean> = new Map();
  /**
   * Locals that hold Unique-capture closures. Calling
   * through a `let`-bound name in this set is forbidden.
   */
  private readonly uniqueCaptureLocals: Set<string> = new Set();
  /**
   * Locals that hold a closure which captured a local `ref`/`mut` loan
   * (Master Plan §13.4.1). Returning these locals is `E0615`.
   */
  private readonly borrowCapturingClosureLocals: Set<string> = new Set();
  /**
   * Monotonic counter for ephemeral local DefIds. Each `bindLocal`
   * call consumes the current value and decrements by 1, guaranteeing
   * a unique negative DefId per binding (Spec §6.4: each local
   * binding receives a distinct DefId for downstream MIR lowering).
   *
   * The previous formula
   * `-(scopeStack.length * 100000 + deferStack.length + name.length + 1)`
   * collided for two locals with the same name length bound in the
   * same scope (e.g. `let (x, (y, z), s) = ...` where `x`, `y`, `z`,
   * `s` all have length 1), causing `localTypes.set(ephemeralId, ...)`
   * to overwrite earlier entries and breaking downstream lookups.
   */
  private nextEphemeralDefId: number = -1;
  /** The function's declared return type (or null). */
  readonly returnType: TypeId | null;
  /** The function's declared raises set. */
  readonly raisesSet: readonly TypeId[];
  /** The initial effect context (function-entry). */
  public readonly initialContext: EffectContext;
  /** The statement-checker callback (installed by BodyChecker). */
  public stmtCheckerCallback: ((s: Stmt, expected: TypeId | null) => TypeId) | null = null;
  /**
   * The enclosing module's ConformanceEnv Σ, used for operator
   * overloading and method-resolution queries.
   */
  readonly conformanceEnv: ConformanceEnv | null;
  /**
   * The active `using conform` mask set for this body (Master Plan
   * §15.1 #4 / Spec §11.4.2 #4). See {@link BodyContext.usingConformMasks}.
   */
  readonly usingConformMasks: UsingConformMaskSet = new UsingConformMaskSet();
  /**
   * The enclosing module's `extendStaticMethods` map, used to resolve
   * qualified static-method calls of the form `TypeName.method()`.
   */
  readonly extendStaticMethods: ReadonlyMap<string, DefId> | null;
  /**
   * The enclosing module's `extendInstanceMethods` map, used to
   * resolve Tier 1 inherent-method calls of the form
   * `recv.method(args...)` where the method is declared in an
   * `extend Type do fun method(self, ...) end` block.
   */
  readonly extendInstanceMethods: ReadonlyMap<string, DefId> | null;
  /**
   * The cross-module static-method resolver, used to resolve
   * 3-segment path calls of the form `PackageName.TypeName.method()`.
   */
  readonly crossModuleStaticMethodResolver: CrossModuleStaticMethodResolver;
  /**
   * The cross-module type resolver, used to resolve
   * `PackageName.TypeName` to its type DefId.
   */
  readonly crossModuleTypeResolver: CrossModuleTypeResolver;
  /**
   * The enclosing function's `where` clauses, used by Tier 3
   * generic-bounds method resolution (Spec §8.4 tier 3).
   */
  readonly whereClauses: readonly WhereClause[];
  /**
   * The owning module symbol's DefId (§10.2). Phase 7 allocates permanent
   * DefIds for body-nested declarations anchored to this parent so AMU
   * canonical-ID linkage can resolve their ownership. `null` only for
   * contexts constructed without module registration (tests).
   */
  readonly moduleDefId: DefId | null;
  /**
   * Whether the enclosing function is a `const fun` (Spec §6.4.1).
   * When true, call sites may only target other `const`/`meta` functions.
   */
  isConstFun: boolean;
  /**
   * Whether the enclosing function is a `meta fun` (Spec §11).
   */
  isMetaFun: boolean;
  /**
   * Driver-memoized `ctfe_eval` host for `where` expression predicates.
   */
  whereCtfeHost: WhereCtfeHost | null;
  /**
   * Origin-module name resolver for expanded quote free names.
   * Defaults to `notFound<DefId>()` until wired by
   * BodyChecker.
   */
  resolveOriginModuleName: (
    originModuleId: number,
    name: string,
    namespace: "value" | "type",
  ) => LookupResult<DefId>;
  /**
   * Classify a callee DefId as `meta` / `const` / `runtime` / `extern`
   * for const-fun purity checks.
   */
  funKindOf: (defId: DefId) => "meta" | "const" | "runtime" | "extern";
  /**
   * The enclosing function's own DefId (the `typecheckBody` query key).
   * `null` only for contexts constructed outside a function walk (tests).
   * `using conform from m` directives (Spec §11.4.6 #4) key their
   * deferred carried-witness extractions on it for Phase 9.
   */
  funDefId: DefId | null = null;
  /**
   * Register a deferred `using conform from m` carried-witness
   * extraction for the enclosing function (Spec §11.4.6 #4). Wired by
   * the BodyChecker's `checkFunctionBody` to the per-function
   * extraction collector; defaults to a no-op (tests).
   */
  registerCarriedWitnessExtraction: (extraction: CarriedWitnessExtraction) => void = (
    _extraction: CarriedWitnessExtraction,
  ): void => {
    void _extraction;
  };

  /**
   * Construct a `BodyContextImpl`.
   *
   * @param moduleScope                       - The module-top scope.
   * @param returnType                        - The function's declared return type (or null).
   * @param raisesSet                         - The function's declared raises set.
   * @param conformanceEnv                    - The enclosing module's ConformanceEnv Σ,
   *                                            or `null` if not available.
   * @param extendStaticMethods               - The enclosing module's
   *                                            `extendStaticMethods` map, or `null`
   *                                            if not available.
   * @param crossModuleStaticMethodResolver   - The cross-module static-method
   *                                            resolver. Defaults to a no-op
   *                                            resolver if not provided.
   * @param isAsync                           - Whether the enclosing function is
   *                                            declared `async fun`. Propagated
   *                                            into the initial effect context so
   *                                            that nested `enterLoop`/`enterAsync`
   *                                            derivations preserve the async
   *                                            permission (Spec §7.4 — `await` is
   *                                            permitted anywhere inside an
   *                                            `async fun` body, including inside
   *                                            nested loops and `spawn async do`
   *                                            blocks).
   * @param isUnsafe                          - Whether the enclosing function is
   *                                            declared `unsafe`. Propagated into
   *                                            the initial effect context so that
   *                                            nested `enterLoop` derivations
   *                                            preserve the unsafe permission.
   * @param extendInstanceMethods             - The enclosing module's
   *                                            `extendInstanceMethods` map, or
   *                                            `null` if not available. Used by
   *                                            the body typechecker's Tier 1 path
   *                                            to resolve `recv.method()` calls
   *                                            on extend-block instance methods.
   * @param crossModuleTypeResolver           - The cross-module type resolver,
   *                                            used to resolve `pkg.Type` to
   *                                            its type DefId. Defaults to a
   *                                            no-op resolver if not provided.
   * @param whereClauses                      - The enclosing function's
   *                                            `where` clauses, used by Tier 3
   *                                            generic-bounds method resolution.
   *                                            Defaults to an empty array.
   */
  public constructor(
    moduleScope: Scope,
    returnType: TypeId | null,
    raisesSet: readonly TypeId[],
    conformanceEnv: ConformanceEnv | null = null,
    extendStaticMethods: ReadonlyMap<string, DefId> | null = null,
    crossModuleStaticMethodResolver: CrossModuleStaticMethodResolver = nullCrossModuleStaticMethodResolver(),
    isAsync: boolean = false,
    isUnsafe: boolean = false,
    extendInstanceMethods: ReadonlyMap<string, DefId> | null = null,
    crossModuleTypeResolver: CrossModuleTypeResolver = nullCrossModuleTypeResolver(),
    whereClauses: readonly WhereClause[] = [],
    moduleDefId: DefId | null = null,
    chainRootScope: Scope | null = null,
  ) {
    this.moduleScopeRef = moduleScope;
    this.fileImportScope =
      chainRootScope !== null && chainRootScope !== moduleScope ? chainRootScope : null;
    this.scopeStack.push(chainRootScope ?? moduleScope);
    this.returnType = returnType;
    this.raisesSet = raisesSet;
    this.conformanceEnv = conformanceEnv;
    this.resolveOriginModuleName = (
      _originModuleId: number,
      _name: string,
      _namespace: "value" | "type",
    ): LookupResult<DefId> => {
      void _originModuleId;
      void _name;
      void _namespace;
      return notFound<DefId>();
    };
    this.extendStaticMethods = extendStaticMethods;
    this.crossModuleStaticMethodResolver = crossModuleStaticMethodResolver;
    this.extendInstanceMethods = extendInstanceMethods;
    this.crossModuleTypeResolver = crossModuleTypeResolver;
    this.whereClauses = whereClauses;
    this.moduleDefId = moduleDefId;
    this.initialContext = makeFunctionEffectContext(raisesSet, isAsync, isUnsafe);
    this.isConstFun = false;
    this.isMetaFun = false;
    this.whereCtfeHost = null;
    this.funKindOf = (_id: DefId): "meta" | "const" | "runtime" | "extern" => {
      void _id;
      return "runtime";
    };
  }

  /** The module-top scope (module-top declarations; `lookupLocal` target). */
  public get moduleScope(): Scope {
    return this.moduleScopeRef;
  }

  /** The current scope (top of the stack). */
  public get currentScope(): Scope {
    const top: Scope | undefined = this.scopeStack[this.scopeStack.length - 1];
    if (top === undefined) {
      return this.moduleScope;
    }
    return top;
  }

  /** Push a child scope. */
  public pushScope(): void {
    this.scopeStack.push(new ScopeClass(this.currentScope));
  }

  /** Pop the current scope (unless it's the module-top). */
  public popScope(): void {
    if (this.scopeStack.length > 1) {
      this.scopeStack.pop();
    }
  }

  /**
   * Bind a local name into the current scope. Allocates an ephemeral
   * DefId and records the name's TypeId and mutability.
   *
   * @param name     - The local name.
   * @param type     - The local's TypeId.
   * @param mutable  - Whether the binding is `var` (`true`) or `let`
   *                   (`false`). Defaults to `false`.
   */
  public bindLocal(name: string, type: TypeId, mutable: boolean = false, hygieneId?: number): void {
    if (name === "_") {
      return;
    }
    // Allocate an ephemeral DefId (negative, monotonic). The DefTable's
    // canonical allocator is for top-level items; we use a parallel
    // negative-ID scheme for locals. Each call consumes the current
    // counter value and decrements by 1, guaranteeing uniqueness across
    // all bindings in this body (Spec §6.4: each local binding receives
    // a distinct DefId).
    const ephemeralId: DefId = this.allocEphemeralDefId();
    this.currentScope.insert("value", name, ephemeralId, SYNTHETIC_SPAN_PLACEHOLDER, hygieneId);
    // Record the local's TypeId in the side table so that downstream
    // `localTypeOf(ephemeralId)` queries can recover the type without
    // going through `signatureOf(DefId)` (which only knows about
    // top-level decls and builtins, not ephemeral locals).
    this.localTypes.set(ephemeralId, type);
    this.localMutability.set(name, mutable);
  }

  /**
   * Whether a currently-bound local is mutable (`var`).
   *
   * @param name - The local name.
   * @returns `LookupResult<boolean>` — succeeds with `true`/`false`
   *          when the local is known, fails with `NotFound` otherwise.
   */
  public isLocalMutable(name: string): LookupResult<boolean> {
    const m: boolean | undefined = this.localMutability.get(name);
    if (m === undefined) {
      return notFound<boolean>();
    }
    return ok<boolean, NotFound>(m);
  }

  /**
   * Mark a local as holding a Unique-capture closure.
   *
   * @param name - The local name.
   */
  public markUniqueCaptureLocal(name: string): void {
    this.uniqueCaptureLocals.add(name);
  }

  /**
   * Whether a local holds a Unique-capture closure.
   *
   * @param name - The local name.
   * @returns `true` if marked by {@link markUniqueCaptureLocal}.
   */
  public isUniqueCaptureLocal(name: string): boolean {
    return this.uniqueCaptureLocals.has(name);
  }

  /**
   * {@inheritDoc BodyContext.markBorrowCapturingClosureLocal}
   */
  public markBorrowCapturingClosureLocal(name: string): void {
    this.borrowCapturingClosureLocals.add(name);
  }

  /**
   * {@inheritDoc BodyContext.isBorrowCapturingClosureLocal}
   */
  public isBorrowCapturingClosureLocal(name: string): boolean {
    return this.borrowCapturingClosureLocals.has(name);
  }

  /**
   * {@inheritDoc BodyContext.rebindLocalType}
   */
  public rebindLocalType(name: string, type: TypeId): void {
    const binding = lookupInScopeChain(this.currentScope, "value", name);
    if (binding !== null) {
      this.localTypes.set(binding.defId, type);
    }
  }

  /**
   * Allocate a fresh ephemeral DefId.
   */
  public allocEphemeralDefId(_kind?: SymbolKind, _name?: string, _span?: SourceSpan): DefId {
    void _kind;
    void _name;
    void _span;
    return this.nextEphemeralDefId-- as DefId;
  }

  /**
   * {@inheritDoc BodyContext.bindTypeLocal}
   *
   * Allocates an ephemeral DefId (negative, monotonic) and inserts it
   * into the current scope's TYPE namespace. Does NOT record a
   * `localTypes` entry — type parameters are looked up by DefId via
   * the signature checker's `signatureOf(DefId)` cache, which returns
   * a placeholder signature whose `selfType` is the TypeVar.
   */
  public bindTypeLocal(name: string, defId: DefId): void {
    if (name === "_") {
      return;
    }
    this.currentScope.insert("type", name, defId, SYNTHETIC_SPAN_PLACEHOLDER);
  }

  /**
   * {@inheritDoc BodyContext.localTypeOf}
   *
   * Looks up the recorded TypeId for an ephemeral local DefId in the
   * side table populated by `bindLocal`. Fails with `NotFound` if the
   * DefId was not recorded (e.g. a top-level decl or builtin DefId).
   */
  public localTypeOf(defId: DefId): LookupResult<TypeId> {
    const tid: TypeId | undefined = this.localTypes.get(defId);
    if (tid !== undefined) {
      return ok<TypeId, NotFound>(tid);
    }
    return notFound<TypeId>();
  }

  /** Push a `defer` expression onto the defer stack. */
  public pushDefer(expr: Expr): void {
    this.deferStack.push(expr);
  }

  /** Derive a child effect context for `unsafe`. */
  public enterUnsafe(parent: EffectContext): EffectContext {
    return enterUnsafe(parent);
  }

  /** Derive a child effect context for `async`. */
  public enterAsync(parent: EffectContext): EffectContext {
    return enterAsync(parent);
  }

  /** Derive a child effect context for `defer`. */
  public enterDefer(parent: EffectContext): EffectContext {
    return enterDefer(parent);
  }

  /** Derive a child effect context for a loop body. */
  public enterLoop(parent: EffectContext): EffectContext {
    return enterLoop(parent);
  }

  /** Derive a child effect context for a `handle` arm. */
  public enterHandleArm(parent: EffectContext): EffectContext {
    return enterHandleArm(parent);
  }

  /**
   * Derive a child effect context for a `handle` expression's inner
   * expression. The child context adds the handled error types to the
   * `handledErrors` set. If `catchesAllErrors` is `true`, the child
   * context's `catchesAllErrors` flag is set, suppressing E0606 for
   * every propagated error type (Spec §7.6 wildcard arm semantics).
   *
   * @param parent            - The parent active context.
   * @param handledErrors     - The error types handled by the
   *                            `handle`'s non-wildcard arms.
   * @param catchesAllErrors  - Whether the `handle` has a wildcard arm
   *                            (`case _ => ...`) that catches every
   *                            error type. Defaults to `false`.
   * @returns A child effect context with the handled errors added.
   */
  public enterHandle(
    parent: EffectContext,
    handledErrors: readonly TypeId[],
    catchesAllErrors: boolean = false,
  ): EffectContext {
    return enterHandle(parent, handledErrors, catchesAllErrors);
  }

  /**
   * Look up a builtin's DefId by source name.
   *
   * @param name - The builtin name (e.g. `"Text"`, `"Maybe"`, `"I32"`).
   * @returns `LookupResult<DefId>` — succeeds with the DefId when the
   *          builtin exists, fails with `NotFound` otherwise.
   */
  public builtinDefId(name: string): LookupResult<DefId> {
    const entry = BUILTINS_BY_NAME.get(name);
    if (entry !== undefined) {
      return ok<DefId, NotFound>(entry.defId);
    }
    return notFound<DefId>();
  }
}

/**
 * A placeholder SourceSpan for synthesized bindings.
 */
const SYNTHETIC_SPAN_PLACEHOLDER: SourceSpan = {
  fileId: 0,
  startLine: 0,
  startColumn: 0,
  startOffset: 0,
  endLine: 0,
  endColumn: 0,
  endOffset: 0,
} as unknown as SourceSpan;

/**
 * Resolve a `TypeNode` to a `TypeId` using the signature checker and
 * the current scope chain.
 *
 * Re-exported from {@link TypeNodeResolver} so existing callers
 * (e.g. {@link BodyChecker.resolveTypeNode}) can import it from this
 * module without changing their import path.
 *
 * @param node        - The AST type node.
 * @param moduleScope - The module-top scope (for name resolution).
 * @param checker     - The signature checker.
 * @param interner    - The type interner.
 * @returns The resolved TypeId.
 */
export { resolveTypeNodeWithScope } from "./TypeNodeResolver";
