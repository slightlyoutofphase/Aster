/**
 * @file BorrowChecker.ts
 * @module asterc.phase8_borrow.borrow_checker
 *
 * Phase 8 borrow-checker orchestrator (Master Plan §14).
 *
 * The `BorrowChecker` exposes the demand-driven `mir_of(DefId)` query:
 * given a function's `DefId`, it lowers the function's AST body into
 * flat MIR control-flow blocks (via {@link CfgBuilder}), runs the
 * RegionGraph liveness analysis (§14.3), enforces the loan
 * invalidation rules (§14.4), and runs the async-borrow consistency
 * check (§14.8) for async functions. The result is a fully
 * type-checked, borrow-checked {@link MirFunction} ready for
 * monomorphization and C code generation.
 *
 * ## Demand-Driven Architecture (§5, §14)
 *
 * The BorrowChecker is memoized: each `DefId` is lowered at most once
 * per compilation. Recursive calls (a function whose body calls itself)
 * are detected and return a placeholder `MirFunction` to break the
 * cycle. The cycle is broken because the function's own *signature*
 * is already resolved by Phase 5 — MIR lowering only needs the
 * signature, not the body, of callees.
 *
 * ## Taint Barrier (§14.10)
 *
 * Per §14.10, the `mir_of_module(ModuleId)` aggregate query is
 * intercepted by the `CacheManager` for AMU emission, BUT only if
 * the module is not Tainted (no error-level diagnostics emitted during
 * typechecking). The BorrowChecker does not perform the AMU emission
 * itself; it surfaces the per-module MIR via {@link mirOfAllInModule}
 * so the driver can perform the emission.
 *
 * ## Diagnostic Strategy
 *
 * Borrow-check diagnostics (`E0701`, `E0702`, `E0611`, `E0710`,
 * `E0711`) are emitted as **errors** per Plan §14.10 (Taint Barrier) and
 * Spec §9.1. Safe borrows pass data-flow checks, and illegal reference
 * aliasings emit detailed invalidation traces via the {@link LoanTracker}'s
 * {@link LoanDiagnostic.trace} field.
 */

import type { FunDecl } from "../phase3_parser/AstNodes";
import type { SourceSpan } from "../common/Span";
import { SYNTHETIC_SPAN } from "../common/Span";
import type { DefId } from "../common/Symbol";
import type { TypeId, TypeRepr } from "../common/Types";
import { TypeInterner, voidType } from "../common/Types";
import type { SignatureChecker, Signature } from "../phase5_signature_type/SignatureCheck";
import type { Scope } from "../phase4_resolve/DefTable";
import type { ConformanceEnv, WitnessEntry } from "../phase4_resolve/ConformanceEnv";
import type { BodyChecker } from "../phase7_body_type/BodyChecker";
import { isBuiltinDefId } from "../common/Builtins";
import type { MirFunction, MirBody, Place } from "../mir/MirNodes";
import { makeBlockId } from "../mir/MirNodes";
import {
  CfgBuilder,
  type BorrowSite,
  type CrossModuleStaticMethodResolver,
  nullCrossModuleStaticMethodResolver,
  type OriginModuleCalleeResolver,
  nullOriginModuleCalleeResolver,
  type ClosureSiteMetadata,
  type AsyncBlockSiteMetadata,
} from "./CfgBuilder";
import { LoanTracker, type LoanDiagnostic, makeOriginId } from "./LoanTracker";
import { RegionGraph } from "./RegionGraph";
import { AsyncBorrowCheck, emptyAsyncContext, makeAsyncContext } from "./AsyncBorrowCheck";

/**
 * Module-private shared empty `Set<DefId>` used as the default value
 * for {@link MirOfResult.typeInfoAccessorCallees} when a function's MIR
 * body is `null` (builtins, extern declarations, abstract methods,
 * recursive-cycle placeholders). Sharing a single frozen empty set
 * avoids allocating a fresh `Set` for every such function.
 */
const emptyDefIdSet: ReadonlySet<DefId> = new Set<DefId>();

/**
 * Module-private shared empty closure-sites array used as the default
 * value for {@link MirOfResult.closureSites} when a function's MIR
 * body is `null` (builtins, extern declarations, abstract methods,
 * recursive-cycle placeholders). Sharing a single frozen empty array
 * avoids allocating a fresh array for every such function.
 */
const emptyClosureSites: readonly ClosureSiteMetadata[] = [];

/**
 * Shared empty `async do` site list for MIR-less placeholders.
 */
const emptyAsyncBlockSites: readonly AsyncBlockSiteMetadata[] = [];

/**
 * A borrow-checker diagnostic, wrapping the {@link LoanDiagnostic} with
 * the originating `DefId` for diagnostic routing.
 */
export interface BorrowDiagnostic {
  /** The DefId of the function the diagnostic was emitted for. */
  readonly defId: DefId;
  /** The wrapped loan diagnostic. */
  readonly inner: LoanDiagnostic;
}

/**
 * A per-function MIR result: the lowered `MirFunction` plus summary
 * statistics (block count, instruction count, borrow-site count,
 * diagnostic count).
 */
export interface MirOfResult {
  /** The DefId of the lowered function. */
  readonly defId: DefId;
  /** The lowered `MirFunction` (with body `null` for extern / abstract). */
  readonly mir: MirFunction;
  /** The number of control-flow blocks. */
  readonly blockCount: number;
  /** The total number of MIR instructions across all blocks. */
  readonly instrCount: number;
  /** The number of borrow sites (ref / mut expressions) recorded. */
  readonly borrowSiteCount: number;
  /** The number of `Drop` instructions emitted. */
  readonly dropCount: number;
  /** The number of `Suspend` instructions emitted (await points). */
  readonly suspendCount: number;
  /** The number of `Move` instructions emitted. */
  readonly moveCount: number;
  /** The number of `Call` instructions emitted. */
  readonly callCount: number;
  /** The number of `Branch` instructions emitted. */
  readonly branchCount: number;
  /** The number of borrow-check diagnostics emitted for this function. */
  readonly diagnosticCount: number;
  /**
   * The set of callee DefIds (within this function's MIR) that were
   * resolved as synthesized `Type::info()` accessor calls (Spec
   * §17.3). Each entry is a struct/enum/union DefId whose signature
   * carries `@derive(RuntimeInfo)`. The C codegen consults this set
   * in `CExprLowering.lowerCall` to emit a call to the synthesized
   * `<mangled>__type_info()` function instead of attempting normal
   * function-symbol resolution.
   *
   * Empty for functions that don't contain any `Type::info()` calls.
   */
  readonly typeInfoAccessorCallees: ReadonlySet<DefId>;
  /**
   * Per-function closure sites recorded by the CfgBuilder (Master
   * Plan §17.7).
   *
   * Each entry corresponds to a `Closure` expression in the function
   * body. The C codegen consults this list to synthesize env-struct
   * typedefs and exec function definitions for each closure, and to
   * replace the placeholder `Const Null` Assign with the proper
   * closure struct literal at each closure-site local.
   *
   * Empty for functions that don't contain any `Closure` expressions.
   */
  readonly closureSites: readonly ClosureSiteMetadata[];
  /**
   * Per-function `async do` sites recorded by the CfgBuilder (Master
   * Plan §17.13). Empty when the function contains no `async do`.
   */
  readonly asyncBlockSites: readonly AsyncBlockSiteMetadata[];
}

/**
 * The Phase 8 borrow checker. Provides the demand-driven
 * `mir_of(DefId)` query.
 *
 * Constructed once per compilation. Holds a reference to the type
 * interner, signature checker, and body checker (for consulting
 * typechecking results during lowering).
 */
export class BorrowChecker {
  /** The type interner. */
  private readonly interner: TypeInterner;
  /** The signature checker. */
  private readonly signatureChecker: SignatureChecker;
  /** The body checker (for consulting typechecking results). */
  private readonly bodyChecker: BodyChecker;
  /** The cross-module static-method resolver (for `pkg.Type.method` calls). */
  private readonly crossModuleStaticMethodResolver: CrossModuleStaticMethodResolver;
  /** The MIR cache: DefId -> MirOfResult. */
  private readonly cache: Map<number, MirOfResult> = new Map();
  /** The set of DefIds currently being lowered (cycle detection). */
  private readonly inProgress: Set<number> = new Set();
  /** The accumulated borrow-check diagnostics. */
  private readonly diagnostics: BorrowDiagnostic[] = [];
  /** The lookup from DefId -> FunDecl AST node (registered by main.ts). */
  private readonly funDecls: Map<number, FunDecl> = new Map();
  /** The lookup from DefId -> enclosing module scope. */
  private readonly moduleScopes: Map<number, Scope> = new Map();
  /**
   * The lookup from DefId -> enclosing module's `extendStaticMethods`
   * map. Used by the CfgBuilder to resolve qualified static-method
   * calls of the form `TypeName.method()` (e.g. `FormatOptions.default()`).
   */
  private readonly moduleExtendStaticMethods: Map<number, ReadonlyMap<string, DefId>> = new Map();
  /**
   * The global union of every registered module's
   * `extendInstanceMethods` map, FILTERED to only include instance
   * methods whose FunDecl was registered with the BorrowChecker (i.e.
   * view-fun methods AND non-view extend-block methods on emit-capable
   * targets — concrete aggregates + builtin intrinsics except Task).
   * Per Spec §8.4 Tier 1, inherent instance-method resolution is
   * global: a call `recv.method()` resolves the method by the
   * receiver's type DefId and method name, regardless of which module
   * declares the `extend`/`conform` block.
   *
   * Only registered methods are included because only their bodies are
   * lowered / eligible for codegen. Interface default methods
   * (`extend Iface`) are emit-capable as generic templates and are
   * monomorphized for concrete receivers (Master Plan §15.4). Task
   * remains excluded. The body typechecker uses its own map (which
   * includes all methods) for diagnostics — see
   * BodyChecker.mergeExtendInstanceMethods.
   */
  private readonly globalExtendInstanceMethods: Map<string, DefId> = new Map();
  /**
   * The global union of every registered module's `extendStaticMethods`
   * map. Used by Phase 8 CfgBuilder to resolve qualified static-method
   * calls of any form `TypeName.method()` across any modules.
   */
  private readonly globalExtendStaticMethods: Map<string, DefId> = new Map();
  /**
   * Global union of every registered module's ConformanceEnv witnesses
   * (Spec §8.4 Tier 1.5: `extend Iface` methods on conforming receivers).
   */
  private readonly globalConformanceWitnesses: WitnessEntry[] = [];
  /** Deduplicate {@link globalConformanceWitnesses} by witness id. */
  private readonly seenWitnessIds: Set<string> = new Set();
  /** The lookup from DefId -> signature type (for the MirFunction record). */
  private readonly signatureTypes: Map<number, TypeId> = new Map();
  /**
   * Per-`PathSegment.originModuleId` callee resolver (Spec §11.7 / §12.3.1).
   * Forwarded to {@link CfgBuilder} during MIR lowering so that
   * quote-synthesized callees from `@implicit_unquote` expansions resolve
   * against their origin module's scope.
   */
  private originModuleCalleeResolver: OriginModuleCalleeResolver = nullOriginModuleCalleeResolver();

  /**
   * Construct a `BorrowChecker`.
   *
   * @param interner                       - The type interner.
   * @param signatureChecker               - The signature checker.
   * @param bodyChecker                    - The body checker.
   * @param crossModuleStaticMethodResolver - Resolves `pkg.Type.method`
   *                                         calls (e.g. `core.MutBypass.new`)
   *                                         to their method DefId. Pass
   *                                         {@link nullCrossModuleStaticMethodResolver}
   *                                         if cross-module static-method
   *                                         resolution is not needed.
   */
  public constructor(
    interner: TypeInterner,
    signatureChecker: SignatureChecker,
    bodyChecker: BodyChecker,
    crossModuleStaticMethodResolver: CrossModuleStaticMethodResolver = nullCrossModuleStaticMethodResolver(),
  ) {
    this.interner = interner;
    this.signatureChecker = signatureChecker;
    this.bodyChecker = bodyChecker;
    this.crossModuleStaticMethodResolver = crossModuleStaticMethodResolver;
  }

  /**
   * Record the declaring module scope for a DefId without registering a
   * runtime function body. Used for `@implicit_unquote` / `meta fun`
   * declarations so MIR lowering of their expanded AST can resolve
   * quote-synthesized names at the declaration site (Spec §11.7).
   *
   * @param defId       - The meta fun's DefId.
   * @param moduleScope - The meta fun's enclosing module scope.
   */
  public registerModuleScope(defId: DefId, moduleScope: Scope): void {
    this.moduleScopes.set(defId, moduleScope);
  }

  /**
   * Merge a module's ConformanceEnv Σ into the global witness list used
   * by Spec §8.4 Tier 1.5 (`extend Iface` methods on conforming types).
   *
   * @param env - The module's conformance environment.
   */
  public registerConformanceEnv(env: ConformanceEnv): void {
    for (const w of env.all) {
      if (this.seenWitnessIds.has(w.id)) {
        continue;
      }
      this.seenWitnessIds.add(w.id);
      this.globalConformanceWitnesses.push(w);
    }
  }

  /**
   * Install the origin-module callee resolver (Spec §11.7 / §12.3.1).
   * When a `PathSegment` carries `originModuleId` (set by
   * {@link QuoteExpander} during CTFE expansion), and the callee
   * cannot be resolved in the current module's scope, the resolver
   * consults the origin module's scope instead. Forwarded to
   * {@link CfgBuilder} during MIR lowering.
   *
   * @param resolver - The resolver callback.
   */
  public setOriginModuleCalleeResolver(resolver: OriginModuleCalleeResolver): void {
    this.originModuleCalleeResolver = resolver;
  }

  /**
   * Look up a function declaration AST node by DefId.
   *
   * @param defId - The function DefId.
   * @returns The FunDecl AST node, or `undefined` if not registered.
   */
  public funDeclOf(defId: DefId): FunDecl | undefined {
    return this.funDecls.get(defId);
  }

  /**
   * Register a function declaration's AST node and enclosing module
   * scope, so the BorrowChecker can find the body when `mir_of` is
   * subsequently demanded.
   *
   * @param defId                  - The function's DefId.
   * @param decl                   - The function's AST node.
   * @param moduleScope            - The enclosing module's top-level scope.
   * @param extendStaticMethods    - The enclosing module's
   *                                 `extendStaticMethods` map for
   *                                 resolving qualified static-method
   *                                 calls of the form `TypeName.method()`.
   * @param extendInstanceMethods  - The enclosing module's
   *                                 `extendInstanceMethods` map for
   *                                 resolving Tier 1 inherent-method
   *                                 calls of the form `recv.method()`.
   *                                 Defaults to an empty map when not
   *                                 provided.
   */
  public registerFunDecl(
    defId: DefId,
    decl: FunDecl,
    moduleScope: Scope,
    extendStaticMethods: ReadonlyMap<string, DefId>,
    extendInstanceMethods: ReadonlyMap<string, DefId> = new Map<string, DefId>(),
  ): void {
    // When the FunDecl body changed (e.g. after @implicit_unquote
    // expansion by expandBodyMacros), invalidate the cached MIR so
    // the next mirOf demand re-lowers with the expanded body.
    const existingDecl: FunDecl | undefined = this.funDecls.get(defId);
    if (existingDecl !== undefined && existingDecl !== decl) {
      this.cache.delete(defId);
    }
    this.funDecls.set(defId, decl);
    this.moduleScopes.set(defId, moduleScope);
    this.moduleExtendStaticMethods.set(defId, extendStaticMethods);
    // Merge the per-module `extendStaticMethods` map into the
    // global union so the CfgBuilder can resolve cross-module
    // inherent static-method calls (TypeName.method()).
    for (const [key, methodDefId] of extendStaticMethods) {
      if (!this.globalExtendStaticMethods.has(key)) {
        this.globalExtendStaticMethods.set(key, methodDefId);
      }
    }
    // Merge the per-module `extendInstanceMethods` map into the
    // global union so the CfgBuilder can resolve cross-module
    // inherent instance-method calls (Spec §8.4 Tier 1 is global).
    // Per Spec §11.4.2 Strict Unambiguous Priority, the first
    // conformant method wins; subsequent registrations for the same
    // key do not overwrite the existing entry, preserving
    // deterministic resolution order across modules.
    //
    // ALL methods in extendInstanceMethods are merged. The orchestrator
    // registers all conformance methods (view and non-view) with the
    // BorrowChecker, so all method bodies are emitted to C. The
    // interface-qualified mangling in CCodegen.mangleFunctionName
    // ensures unique C symbol names for conformance methods.
    for (const [key, methodDefId] of extendInstanceMethods) {
      if (!this.globalExtendInstanceMethods.has(key)) {
        this.globalExtendInstanceMethods.set(key, methodDefId);
      }
    }
    // Pre-compute the signature type for the MirFunction record.
    const sig: Signature = this.signatureChecker.signatureOf(defId);
    this.signatureTypes.set(defId, this.interner.intern(sig.selfType));
  }

  /**
   * All borrow-check diagnostics detected so far.
   */
  public get diagnosticsRef(): readonly BorrowDiagnostic[] {
    return this.diagnostics;
  }

  /**
   * Global `${typeDefId}::${methodName}` → method DefId map used by
   * Phase 9 witness rewriting when monomorphizing `extend Iface`
   * default methods (Master Plan §15.4).
   */
  public get extendInstanceMethodsRef(): ReadonlyMap<string, DefId> {
    return this.globalExtendInstanceMethods;
  }

  /**
   * Merge extend-instance-method bindings from an external source (e.g.
   * AMU priming) into the global table.  Unlike
   * {@link registerFunDecl} — which merges as a side-effect of
   * processing a concrete {@link FunDecl} AST — this method accepts
   * the map directly so that AMU-only dependency packages (which have
   * no rawModules / extendInstanceMethodDecls) can still contribute
   * their method bindings to the CfgBuilder (Phase 8).
   *
   * Per Spec §11.4.2 Strict Unambiguous Priority, the first
   * conformant method wins; subsequent registrations for the same
   * key do not overwrite the existing entry.
   */
  public mergeExtendInstanceMethods(extendInstanceMethods: ReadonlyMap<string, DefId>): void {
    for (const [key, methodDefId] of extendInstanceMethods) {
      if (!this.globalExtendInstanceMethods.has(key)) {
        this.globalExtendInstanceMethods.set(key, methodDefId);
      }
    }
  }

  /**
   * Merge AMU-primed type-associated static methods into the global table
   * so {@link CfgBuilder} can resolve `Ident::new` / `Expr::from_text`
   * when the defining package has no source FunDecl (Spec §6.6 / §18.5).
   *
   * @param extendStaticMethods - `${typeDefId}::${methodName}` → method DefId.
   */
  public mergeExtendStaticMethods(extendStaticMethods: ReadonlyMap<string, DefId>): void {
    for (const [key, methodDefId] of extendStaticMethods) {
      if (!this.globalExtendStaticMethods.has(key)) {
        this.globalExtendStaticMethods.set(key, methodDefId);
      }
    }
  }

  /**
   * Drop a cached MIR result so `mir_of` recomputes after
   * {@link Driver.invalidateKeysForCanonicalIds} (Issue 1).
   *
   * @param defId - The DefId whose MIR must be recomputed.
   */
  public uncacheMir(defId: DefId): void {
    this.cache.delete(defId);
  }

  /**
   * The number of lowered functions in the cache.
   */
  public get cachedCount(): number {
    return this.cache.size;
  }

  /**
   * Prime the MIR cache from an AMU-decoded IR block (§18.5 query
   * interception). Subsequent {@link mirOf} calls return this value without
   * re-lowering AST.
   *
   * @param result - The precomputed MIR result.
   */
  public primeMir(result: MirOfResult): void {
    // Do not overwrite a body already lowered from AST in this session.
    // Mid-build AMU round-trips (write then mono intercept) must not
    // replace live MIR with a remapped copy — that previously corrupted
    // Tier-3 interface-method callees into the enclosing function DefId.
    const existing: MirOfResult | undefined = this.cache.get(result.defId);
    if (existing !== undefined && existing.mir.body !== null) {
      return;
    }
    this.cache.set(result.defId, result);
  }

  /**
   * Demand the MIR for a given `DefId`. Returns the cached
   * `MirOfResult` if already computed; otherwise lowers, borrow-checks,
   * and caches it.
   *
   * Builtin DefIds and DefIds without a registered FunDecl return a
   * synthetic `MirFunction` with `body: null` (an extern declaration).
   *
   * @param defId - The DefId of the function to lower.
   * @returns The `MirOfResult` for the function.
   */
  public mirOf(defId: DefId): MirOfResult {
    const key: number = defId;
    const cached: MirOfResult | undefined = this.cache.get(key);
    if (cached !== undefined) {
      return cached;
    }
    // Builtin DefIds have no body to lower.
    if (isBuiltinDefId(defId)) {
      const sigType: TypeId = this.signatureTypes.get(defId) ?? this.interner.intern(voidType());
      const result: MirOfResult = {
        defId,
        mir: {
          defId,
          signatureType: sigType,
          body: null,
        },
        blockCount: 0,
        instrCount: 0,
        borrowSiteCount: 0,
        dropCount: 0,
        suspendCount: 0,
        moveCount: 0,
        callCount: 0,
        branchCount: 0,
        diagnosticCount: 0,
        typeInfoAccessorCallees: emptyDefIdSet,
        closureSites: emptyClosureSites,
        asyncBlockSites: emptyAsyncBlockSites,
      };
      this.cache.set(key, result);
      return result;
    }
    // Find the FunDecl AST node.
    const decl: FunDecl | undefined = this.funDecls.get(defId);
    if (decl === undefined) {
      const sigType: TypeId = this.signatureTypes.get(defId) ?? this.interner.intern(voidType());
      const result: MirOfResult = {
        defId,
        mir: {
          defId,
          signatureType: sigType,
          body: null,
        },
        blockCount: 0,
        instrCount: 0,
        borrowSiteCount: 0,
        dropCount: 0,
        suspendCount: 0,
        moveCount: 0,
        callCount: 0,
        branchCount: 0,
        diagnosticCount: 0,
        typeInfoAccessorCallees: emptyDefIdSet,
        closureSites: emptyClosureSites,
        asyncBlockSites: emptyAsyncBlockSites,
      };
      this.cache.set(key, result);
      return result;
    }
    // No body (abstract / interface method declaration).
    if (decl.body === null) {
      const sigType: TypeId = this.signatureTypes.get(defId) ?? this.interner.intern(voidType());
      const result: MirOfResult = {
        defId,
        mir: {
          defId,
          signatureType: sigType,
          body: null,
        },
        blockCount: 0,
        instrCount: 0,
        borrowSiteCount: 0,
        dropCount: 0,
        suspendCount: 0,
        moveCount: 0,
        callCount: 0,
        branchCount: 0,
        diagnosticCount: 0,
        typeInfoAccessorCallees: emptyDefIdSet,
        closureSites: emptyClosureSites,
        asyncBlockSites: emptyAsyncBlockSites,
      };
      this.cache.set(key, result);
      return result;
    }
    // Recursive cycle detection.
    if (this.inProgress.has(key)) {
      const sigType: TypeId = this.signatureTypes.get(defId) ?? this.interner.intern(voidType());
      const result: MirOfResult = {
        defId,
        mir: {
          defId,
          signatureType: sigType,
          body: null,
        },
        blockCount: 0,
        instrCount: 0,
        borrowSiteCount: 0,
        dropCount: 0,
        suspendCount: 0,
        moveCount: 0,
        callCount: 0,
        branchCount: 0,
        diagnosticCount: 0,
        typeInfoAccessorCallees: emptyDefIdSet,
        closureSites: emptyClosureSites,
        asyncBlockSites: emptyAsyncBlockSites,
      };
      return result;
    }
    this.inProgress.add(key);
    try {
      const result: MirOfResult = this.lowerAndBorrowCheck(defId, decl);
      this.cache.set(key, result);
      return result;
    } finally {
      this.inProgress.delete(key);
    }
  }

  /**
   * Lower a function's body to MIR and run the borrow checker.
   *
   * @param defId - The function's DefId.
   * @param decl  - The function's AST node.
   * @returns The `MirOfResult` summary.
   */
  private lowerAndBorrowCheck(defId: DefId, decl: FunDecl): MirOfResult {
    const moduleScope: Scope | undefined = this.moduleScopes.get(defId);
    if (moduleScope === undefined) {
      const sigType: TypeId = this.signatureTypes.get(defId) ?? this.interner.intern(voidType());
      return {
        defId,
        mir: { defId, signatureType: sigType, body: null },
        blockCount: 0,
        instrCount: 0,
        borrowSiteCount: 0,
        dropCount: 0,
        suspendCount: 0,
        moveCount: 0,
        callCount: 0,
        branchCount: 0,
        diagnosticCount: 0,
        typeInfoAccessorCallees: emptyDefIdSet,
        closureSites: emptyClosureSites,
        asyncBlockSites: emptyAsyncBlockSites,
      };
    }
    // Demand typecheckBody first (Phase 7) and pass TypedBody into
    // CfgBuilder so MIR lowering consumes expression TypeIds / expected
    // types / resolved callees instead of re-guessing (Phase 2 item 1).
    const typedBody = this.bodyChecker.typecheckBody(defId);
    let hasBodyError: boolean = false;
    for (const info of typedBody.exprTyping.values()) {
      if (this.interner.resolve(info.typeId).kind === "Error") {
        hasBodyError = true;
        break;
      }
    }
    if (hasBodyError) {
      const sigType: TypeId = this.signatureTypes.get(defId) ?? this.interner.intern(voidType());
      return {
        defId,
        mir: { defId, signatureType: sigType, body: null },
        blockCount: 0,
        instrCount: 0,
        borrowSiteCount: 0,
        dropCount: 0,
        suspendCount: 0,
        moveCount: 0,
        callCount: 0,
        branchCount: 0,
        diagnosticCount: 0,
        typeInfoAccessorCallees: emptyDefIdSet,
        closureSites: emptyClosureSites,
        asyncBlockSites: emptyAsyncBlockSites,
      };
    }
    const builder: CfgBuilder = new CfgBuilder(
      decl,
      this.interner,
      this.signatureChecker,
      moduleScope,
      this.globalExtendStaticMethods,
      this.crossModuleStaticMethodResolver,
      this.globalExtendInstanceMethods,
      defId,
      this.globalConformanceWitnesses,
      typedBody,
      this.originModuleCalleeResolver,
    );
    const body: MirBody = builder.build();
    // Construct the loan tracker.
    const loanTracker: LoanTracker = new LoanTracker();
    // Issue loans for each borrow site recorded by the CfgBuilder.
    // Spec §11.6: opaque AST-handle values are by-value arena objects and
    // must not participate in the Region Graph as ordinary loans
    // (remediation Phase 2 item 5).
    const borrowSites: readonly BorrowSite[] = builder.borrowSitesRef;
    for (const site of borrowSites) {
      if (this.isAstHandlePlace(body, site.place)) {
        continue;
      }
      const origin: ReturnType<typeof makeOriginId> = loanTracker.allocOriginId();
      loanTracker.issueLoan(
        site.place,
        site.mode,
        origin,
        site.blockId,
        site.instrIdx,
        site.span,
        null,
        site.holdingLocal,
        site.loopScoped,
      );
    }
    // Run the RegionGraph liveness analysis.
    const regionGraph: RegionGraph = new RegionGraph(body, loanTracker);
    regionGraph.analyze();
    // Walk the CFG forward to enforce invalidation rules.
    regionGraph.walkForward();
    // Run the async-borrow check. The AsyncBorrowCheck now uses the solved
    // RegionGraph for per-instruction liveness at each Suspend (rather than
    // the stale post-walk liveLoanIds), gates the MutBypass anti-leak scan
    // on the dest local's type, and scans spawn Call sites for capture-
    // invalidation (E0711). It runs for every function (the MutBypass and
    // spawn scans are not async-specific); the Suspend yield-invalidation
    // check (E0710) runs only for async functions.
    let asyncContext;
    if (this.isAsyncFun(decl)) {
      // Unique loans live at each `Suspend` are checked against this
      // function's own frame (Master Plan §14.8). Nested `async do`
      // captures are additionally recorded in `capturedParentLocals`
      // when CfgBuilder populates that set.
      const captured: Set<number> = new Set();
      asyncContext = makeAsyncContext(captured, decl.span);
    } else {
      asyncContext = emptyAsyncContext();
    }
    const asyncCheck: AsyncBorrowCheck = new AsyncBorrowCheck(
      body,
      loanTracker,
      regionGraph,
      this.interner,
      (defId: DefId) => this.signatureChecker.defTableRef.lookup(defId)?.name,
      asyncContext,
    );
    asyncCheck.check();
    // Collect diagnostics.
    let diagnosticCount: number = 0;
    for (const d of loanTracker.diagnosticsRef) {
      this.diagnostics.push({ defId, inner: d });
      diagnosticCount += 1;
    }
    for (const d of asyncCheck.diagnosticsRef) {
      this.diagnostics.push({ defId, inner: d });
      diagnosticCount += 1;
    }
    for (const d of builder.diagnosticsRef) {
      this.diagnostics.push({ defId, inner: d });
      diagnosticCount += 1;
    }
    // Count instructions across all blocks.
    let instrCount: number = 0;
    for (const block of body.blocks) {
      instrCount += block.instructions.length;
    }
    const sigType: TypeId = this.signatureTypes.get(defId) ?? this.interner.intern(voidType());
    return {
      defId,
      mir: {
        defId,
        signatureType: sigType,
        body,
      },
      blockCount: body.blocks.length,
      instrCount,
      borrowSiteCount: borrowSites.length,
      dropCount: builder.dropInstrCount,
      suspendCount: builder.suspendInstrCount,
      moveCount: builder.moveInstrCount,
      callCount: builder.callInstrCount,
      branchCount: builder.branchInstrCount,
      diagnosticCount,
      typeInfoAccessorCallees: builder.typeInfoAccessorCallees,
      closureSites: builder.closureSitesRef,
      asyncBlockSites: builder.asyncBlockSitesRef,
    };
  }

  /**
   * Whether a MIR place holds a Spec §11.6 opaque AST-handle value
   * (`Decl` / `Expr` / `TypeNode` / `Pattern` / `Ident` / `AstList` /
   * `TypeInfo` / `Field`). Such values are by-value arena objects and
   * must not enter the Region Graph as ordinary loans.
   *
   * @param body  - The MIR body whose locals are consulted.
   * @param place - The place under consideration.
   * @returns `true` when the place's type is an AST-handle opaque type.
   */
  private isAstHandlePlace(body: MirBody, place: Place): boolean {
    const localIdx: number = Number(place.local);
    if (localIdx < 0 || localIdx >= body.locals.length) {
      return false;
    }
    const typeId: TypeId = body.locals[localIdx]!.type;
    const repr: TypeRepr = this.interner.resolve(typeId);
    let defId: DefId | null = null;
    if (
      repr.kind === "Opaque" ||
      repr.kind === "Struct" ||
      repr.kind === "Enum" ||
      repr.kind === "Union"
    ) {
      defId = repr.defId;
    }
    if (defId === null) {
      return false;
    }
    const name: string | undefined = this.signatureChecker.defTableRef.lookup(defId)?.name;
    if (name === undefined) {
      return false;
    }
    return (
      name === "Decl" ||
      name === "Expr" ||
      name === "TypeNode" ||
      name === "Pattern" ||
      name === "Ident" ||
      name === "AstList" ||
      name === "TypeInfo" ||
      name === "Field"
    );
  }

  /**
   * Determine whether a function declaration has the `async` modifier.
   *
   * @param decl - The function declaration.
   * @returns `true` iff the function is async.
   */
  private isAsyncFun(decl: FunDecl): boolean {
    for (const m of decl.modifiers) {
      if (m.kind === "Async") {
        return true;
      }
    }
    const absent: boolean = false;
    return absent;
  }

  /**
   * Get the MIR for all functions registered in a given module's
   * scope. This is the per-module aggregate query used by the driver
   * for AMU emission (§14.10).
   *
   * @param moduleScope - The module's top-level scope.
   * @returns An array of `MirOfResult` for all functions in the module.
   */
  public mirOfAllInModule(moduleScope: Scope): readonly MirOfResult[] {
    const results: MirOfResult[] = [];
    for (const [defIdKey, scope] of this.moduleScopes) {
      if (scope === moduleScope) {
        results.push(this.mirOf(defIdKey as DefId));
      }
    }
    return results;
  }
}

/**
 * Re-export the `Place` type and `makeBlockId` for downstream
 * convenience (Phase 9 will need them when consuming the MIR).
 */
export type { Place } from "../mir/MirNodes";
export { makeBlockId };

/**
 * A synthetic "no-span" sentinel used when a borrow-check diagnostic
 * has no originating source location (e.g. compiler-synthesized drops).
 */
export const NO_BORROW_SPAN: SourceSpan = SYNTHETIC_SPAN;
