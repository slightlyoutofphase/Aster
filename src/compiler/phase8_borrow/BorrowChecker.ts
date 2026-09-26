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
import type { Operand } from "../mir/MirNodes";
import { ok, notFound, type LookupResult } from "../common/Result";
import { TypeInterner, voidType } from "../common/Types";
import type { SignatureChecker, Signature } from "../phase5_signature_type/SignatureCheck";
import type { Scope } from "../phase4_resolve/DefTable";
import type { ConformanceEnv, WitnessEntry } from "../phase4_resolve/ConformanceEnv";
import type { BodyChecker } from "../phase7_body_type/BodyChecker";
import { isBuiltinDefId } from "../common/Builtins";
import type { MirFunction, MirBody, MirInstr, Place } from "../mir/MirNodes";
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
  type SpawnCaptureSiteMetadata,
} from "./CfgBuilder";
import { LoanTracker, type LoanDiagnostic, type LoanId, makeOriginId } from "./LoanTracker";
import { RegionGraph, type MoveAnalysisTypeProviders } from "./RegionGraph";
import {
  AsyncBorrowCheck,
  emptyAsyncContext,
  makeAsyncContext,
  type NominalFieldInfo,
} from "./AsyncBorrowCheck";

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
   * `true` when MIR lowering refused to run because the typed
   * body still contains Error-typed (poison) expressions. The result is
   * an extern-SHAPED placeholder only — it is never cached, and
   * downstream consumers must treat the function as failed, not as a
   * legitimate extern.
   */
  readonly poisonedBody?: boolean;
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
  /** DefId -> the file import scope chain root (Spec §6.2), when set. */
  private readonly chainRoots: Map<number, Scope> = new Map();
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
    chainRootScope: Scope | null = null,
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
    if (chainRootScope !== null) {
      // Spec §6.2 file-scoped imports: MIR-lowering name resolution roots
      // at the declaring file's import scope (chain reaches the module
      // scope) so imported callees resolve.
      this.chainRoots.set(defId, chainRootScope);
    }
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
   * {@link Driver.invalidateKeysForCanonicalIds}.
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
      // A poison-placeholder result is never memoized — the
      // success shape must not become the cached answer for a function
      // that has a body. Re-demands re-run (deterministic, and the
      // diagnostic re-fires every time).
      if (result.poisonedBody !== true) {
        this.cache.set(key, result);
      }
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
    // Parser-recovery poison: an `ErrorExpr` node the PARSER planted (its
    // own diagnostic already reported the defect). Poison explained by
    // the parser is not a leak even when Phase 7's own window recorded
    // no diagnostics (Phase 7 deliberately lets Error flow to suppress
    // cascades).
    let parsePoisoned: boolean = false;
    for (const [expr, info] of typedBody.exprTyping) {
      if (this.interner.resolve(info.typeId).kind === "Error") {
        hasBodyError = true;
        if (expr.kind === "ErrorExpr") {
          parsePoisoned = true;
        }
      }
    }
    if (hasBodyError) {
      // Fail loud, not extern-shaped. The previous path returned
      // a success-shaped MirOfResult with `body: null`, all-zero counters
      // and ZERO diagnostics — downstream consumed it exactly like a
      // legitimate extern declaration, hiding the poison. A poisoned body
      // still refuses MIR lowering (CfgBuilder cannot lower Error-typed
      // expressions) and the result is deliberately NOT cached.
      //
      // Plan §20.1 diagnostic exactness: the E0400 fires ONLY for the
      // actual poison-leak case — Phase 7 emitted NO diagnostic during
      // this body's check window (`bodyDiagnosticCount === 0`), so the
      // poison would otherwise reach Phase 8 unexplained. When Phase 7
      // already diagnosed the underlying defect, re-reporting it here as
      // an ICE is pure cascade noise (one source defect must yield one
      // diagnostic), so the placeholder carries `diagnosticCount: 0`.
      const isPoisonLeak: boolean = typedBody.bodyDiagnosticCount === 0 && !parsePoisoned;
      if (isPoisonLeak) {
        this.diagnostics.push({
          defId,
          inner: {
            code: "E0400",
            message: `internal compiler error: body of ${decl.name.kind === "Name" ? decl.name.name : "_"} contains Error-typed expressions; MIR lowering refused to run (the previous path returned an extern-shaped result with no diagnostic)`,
            span: decl.span,
            trace: "Fatal MIR lowering error: TypecheckBody poison at borrow-check boundary",
          },
        });
      }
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
        diagnosticCount: isPoisonLeak ? 1 : 0,
        poisonedBody: true,
        typeInfoAccessorCallees: emptyDefIdSet,
        closureSites: emptyClosureSites,
        asyncBlockSites: emptyAsyncBlockSites,
      };
    }
    const builder: CfgBuilder = new CfgBuilder(
      decl,
      this.interner,
      this.signatureChecker,
      this.chainRoots.get(defId) ?? moduleScope,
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
    //. §9.7.3/§14.5: borrows THROUGH a
    // reference (`mut *r`) derive from the loan the reference carries —
    // the derived loan's place is normalized to the parent's storage
    // place so conflicts with the underlying referent are enforced.
    const borrowSites: readonly BorrowSite[] = builder.borrowSitesRef;
    this.issueLoansWithReborrowDerivation(body, borrowSites, loanTracker);
    // Spec §12.2 / §14.8 item 2: materialize every `spawn`'s depends
    // constraint — one spawn-pinned boundary loan per captured place,
    // held by the task join-handle local, indexed at the spawn Call so
    // the captured variables cannot be overwritten, moved, or dropped
    // while the task is live (lexical containment, §12.6 #3).
    this.issueSpawnBoundaryLoans(loanTracker, builder.spawnCaptureSitesRef);
    // Issue §9.7.4 boundary loans at every call site whose callee
    // carries a `where return depends(...)` clause (or qualifies for the
    // Plan §14.6 single-borrow elision). Each depends argument place
    // receives a loan (mode per the parameter's ref/mut-ness) held by
    // the call's destination local: while the returned reference stays
    // live, the borrowed argument places stay locked — "If the returned
    // value is kept live, the Origins of both A and B are forced to
    // remain live" — and conflicting writes/borrows on them are E0701.
    const boundaryDiags: readonly LoanDiagnostic[] = this.issueBoundaryLoans(
      body,
      builder,
      loanTracker,
    );
    // Spec §9.7.4 item 1 (intra-callee half): the returned reference's
    // origin must be a subset of the depends arguments' origins — every
    // Borrow-derived source of the returned reference must be rooted at
    // a depends parameter (or be an unresolvable interprocedural
    // derivation, which the caller-side constraints conservatively
    // cover).
    const dependsDiags: readonly LoanDiagnostic[] = this.validateDependsReturns(body, defId);
    // Run the RegionGraph liveness analysis.
    const regionGraph: RegionGraph = new RegionGraph(body, loanTracker);
    regionGraph.analyze();
    // Wire the §5.2 move/drop analysis providers BEFORE the forward
    // walk: the drop-time implicit-loan check (§9.7.5) gates
    // on the dropped place's drop glue through these.
    regionGraph.setMoveTypeProviders({
      typeOfOperand: (operand: Operand): TypeId => builder.operandTypeIdForAnalysis(operand),
      typeOfPlace: (p: Place): TypeId | undefined => builder.typeOfPlaceForAnalysis(p),
      isCopyType: (typeId: TypeId): boolean => builder.isCopyType(typeId),
      placeIsUnmanaged: (p: Place): boolean => builder.placeIsUnmanaged(p),
      hasDropGlue: (typeId: TypeId): boolean => builder.hasDropGlueForAnalysis(typeId),
    });
    // Walk the CFG forward to enforce invalidation rules.
    regionGraph.walkForward();
    // Spec §5.2 Move Rules: forward move-state dataflow + per-instruction
    // validation. The CfgBuilder lowers every non-Copy whole-value transfer
    // (`let`/`var` init, `=` assignment) as a real `Move` instruction and
    // the analysis additionally classifies non-Copy by-value `Call`
    // arguments / `Return` values as moves; any subsequent access to a
    // moved-from place is the hard E0704 compile error §5.2 mandates.
    // Diagnostics flow through the shared LoanTracker channel collected
    // below.
    regionGraph.walkMoveState();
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
      builder.spawnCaptureSitesRef,
      this.resolveNominalFieldsForThreadSafety(),
      this.bodyChecker.spawnViolationKeysRef,
    );
    asyncCheck.check();
    // §14.2/§14.8: run the same loan machinery over every
    // nested closure / async-do body — their Borrows become loans, the
    // RegionGraph dataflow runs over their MIR, and async bodies get
    // the §12.6 yield check against their capture env locals.
    const nestedDiagnosticCount: number = this.checkNestedBodies(
      builder.closureSitesRef,
      builder.asyncBlockSitesRef,
      defId,
    );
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
    for (const d of boundaryDiags) {
      this.diagnostics.push({ defId, inner: d });
      diagnosticCount += 1;
    }
    for (const d of dependsDiags) {
      this.diagnostics.push({ defId, inner: d });
      diagnosticCount += 1;
    }
    diagnosticCount += nestedDiagnosticCount;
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
   * Issue loans for a body's borrow sites, deriving reborrows per
   * Spec §9.7.3 / Master Plan §14.5.
   *
   * A borrow whose place starts with a `Deref` projection borrows
   * THROUGH a reference (e.g. `mut *r` lowers to
   * `Borrow { place: Deref(r) }`). Without derivation the loan's place
   * is rooted at the reference local `r` — a different storage region
   * from the original borrowed variable — so writes to the underlying
   * variable never conflict with the derived loan and two loans through
   * the same reference never conflict with each other. The derivation:
   *
   *  1. Find the parent loan: the most recently issued loan held by
   *     the deref'd local, following whole-local copy bindings
   *     (`Assign r = Use(temp)` where `temp = Borrow(x)`) when the
   *     binding local never directly held a loan.
   *  2. Normalize the derived loan's place to the parent's storage
   *     place plus the projections after the `Deref`
   *     (`Deref(r).field` over parent place `x` becomes `x.field`),
   *     so the loan covers the actual borrowed storage.
   *  3. Record the parent via `parentLoan` (diagnostic traces;
   *     §9.7.3's "L_new requires the parent loan to remain live" is
   *     satisfied structurally because the derived loan's region is
   *     use-driven by its own holder and its normalized place locks
   *     the actual storage).
   *
   * When no parent can be resolved (deref of a `mut T`/`ref T`
   * parameter — the caller's frame owns that loan), the place is kept
   * as-is: all loans over the same syntactic `Deref` place still
   * conflict with each other.
   *
   * @param body        - The MIR body (for whole-local copy facts and
   *                      the §11.6 AST-handle filter).
   * @param borrowSites - The body's borrow sites in issue order.
   * @param loanTracker - The tracker to issue into.
   */
  private issueLoansWithReborrowDerivation(
    body: MirBody,
    borrowSites: readonly BorrowSite[],
    loanTracker: LoanTracker,
  ): void {
    // Whole-local copy sources: dest local -> source local of the most
    // recent whole-value binding (`Copy r = temp`, `Assign r = Use(temp)`).
    const copySourceOf: Map<number, number> = new Map();
    for (const block of body.blocks) {
      for (const instr of block.instructions) {
        let dest: number = -1;
        let src: number = -1;
        if (instr.kind === "Copy") {
          if (instr.src.projections.length === 0) {
            dest = instr.dest.local;
            src = instr.src.local;
          }
        } else if (
          instr.kind === "Assign" &&
          instr.rvalue.kind === "Use" &&
          instr.rvalue.operand.kind === "Use" &&
          instr.rvalue.operand.place.projections.length === 0
        ) {
          dest = instr.place.local;
          src = instr.rvalue.operand.place.local;
        }
        if (dest >= 0 && src >= 0 && dest !== src) {
          copySourceOf.set(dest, src);
        }
      }
    }
    // Most recently issued loan per holding local, updated as loans are
    // issued (CFG/site order), so a Deref-borrow resolves its parent to
    // the loan live at its own issue point (loop re-issues pair per
    // iteration).
    const lastLoanByHolder: Map<number, LoanId> = new Map();
    for (const site of borrowSites) {
      if (this.isAstHandlePlace(body, site.place)) {
        continue;
      }
      const origin: ReturnType<typeof makeOriginId> = loanTracker.allocOriginId();
      let place: Place = site.place;
      let parentLoanId: LoanId | null = null;
      if (place.projections.length > 0 && place.projections[0]!.kind === "Deref") {
        const parent = this.resolveReborrowParent(
          loanTracker,
          place.local,
          lastLoanByHolder,
          copySourceOf,
        );
        if (parent.ok) {
          parentLoanId = parent.value.loanId;
          place = {
            local: parent.value.place.local,
            projections: [...parent.value.place.projections, ...site.place.projections.slice(1)],
          };
        }
      }
      const loanId: LoanId = loanTracker.issueLoan(
        place,
        site.mode,
        origin,
        site.blockId,
        site.instrIdx,
        site.span,
        parentLoanId,
        site.holdingLocal,
        site.loopScoped,
      );
      if (site.holdingLocal !== null) {
        lastLoanByHolder.set(site.holdingLocal, loanId);
      }
    }
  }

  /**
   * Resolve the parent loan for a Deref-borrow site whose base local is
   * `baseLocal` (§9.7.3): the most recent loan held by the base local,
   * following whole-local copy bindings when the base never directly
   * held a loan (the reference value was copied into it).
   *
   * @param loanTracker      - The tracker (loan lookup).
   * @param baseLocal        - The deref'd local.
   * @param lastLoanByHolder - Most recent loan per holding local.
   * @param copySourceOf     - Whole-local copy bindings (dest -> src).
   * @returns The parent loan's id and (storage) place, or `null`.
   */
  private resolveReborrowParent(
    loanTracker: LoanTracker,
    baseLocal: number,
    lastLoanByHolder: Map<number, LoanId>,
    copySourceOf: Map<number, number>,
  ): LookupResult<{ loanId: LoanId; place: Place }> {
    const visited: Set<number> = new Set();
    let local: number = baseLocal;
    for (;;) {
      if (visited.has(local)) {
        return notFound<{ loanId: LoanId; place: Place }>();
      }
      visited.add(local);
      const loanId: LoanId | undefined = lastLoanByHolder.get(local);
      if (loanId !== undefined) {
        const loan = loanTracker.getLoan(loanId);
        if (loan !== undefined) {
          return ok<{ loanId: LoanId; place: Place }>({ loanId, place: loan.place });
        }
        return notFound<{ loanId: LoanId; place: Place }>();
      }
      const src: number | undefined = copySourceOf.get(local);
      if (src === undefined) {
        return notFound<{ loanId: LoanId; place: Place }>();
      }
      local = src;
    }
  }

  /**
   * Issue the §12.2 spawn-capture boundary loans (Master
   * Plan §14.8 item 2): one spawn-pinned loan per place a `spawn`
   * captured, held by the task's `Task[T]` join-handle local and
   * indexed at the spawn `Call` site.
   *
   * While the task handle is live (from `spawn` until `await`/`cancel`
   * consumes it), the captured variables cannot be overwritten
   * (`Assign` to the place), moved, or dropped — Spec §12.2 "Lexical
   * Containment" and §12.6 #3's "cannot write, or drop P". The loans
   * are `Shared`-mode and skipped by read/borrow validation: further
   * captures of the same variable stay legal (§12.2's concurrent-
   * capture flagship) and the sanctioned shared-state idiom (an
   * internally-synchronized type's `handle.store(v)` taking a fresh
   * unique borrow while the task is live) stays legal; task-side
   * mutation discipline is the §12.6 analysis (E0710).
   *
   * @param loanTracker - The tracker to issue into.
   * @param spawnSites  - The spawn capture sites recorded by the
   *                      CfgBuilder for this function.
   */
  private issueSpawnBoundaryLoans(
    loanTracker: LoanTracker,
    spawnSites: readonly SpawnCaptureSiteMetadata[],
  ): void {
    for (const site of spawnSites) {
      for (const cap of site.captures) {
        const origin: ReturnType<typeof makeOriginId> = loanTracker.allocOriginId();
        loanTracker.issueLoan(
          cap.place,
          "Shared",
          origin,
          site.callBlockId,
          site.callInstrIdx,
          site.span,
          null,
          site.taskLocalId,
          false,
          true,
        );
      }
    }
  }

  /**
   * Run the full borrow analysis over every nested closure/async body
   * recorded by a CfgBuilder (Master Plan §14.2/§14.8): the
   * nested bodies' `Borrow`s become loans in their own tracker, the
   * RegionGraph dataflow runs over the nested MIR, and async-block
   * bodies additionally get the §12.6 yield check with the capture env
   * locals as the parent-context places. Diagnostics
   * aggregate into this function's diagnostic list. Recursion follows
   * the nested sites so closures/async blocks inside nested bodies are
   * analyzed too.
   *
   * @param closureSites   - The enclosing builder's closure sites.
   * @param asyncBlockSites - The enclosing builder's async-block sites.
   * @param defId          - The enclosing function's DefId (attribution).
   * @returns The number of diagnostics pushed (for the MIR summary).
   */
  private checkNestedBodies(
    closureSites: readonly ClosureSiteMetadata[],
    asyncBlockSites: readonly AsyncBlockSiteMetadata[],
    defId: DefId,
  ): number {
    let count: number = 0;
    for (const site of closureSites) {
      count += this.analyzeNestedBody(
        site.bodyMir,
        site.analysisProviders,
        site.borrowSites,
        site.diagnostics,
        defId,
        false,
        new Set<number>(),
        site.nestedSpawnCaptureSites,
      );
      count += this.checkNestedBodies(site.nestedClosureSites, site.nestedAsyncBlockSites, defId);
    }
    for (const site of asyncBlockSites) {
      // §12.6: the async body's parent-context places are the
      // by-reference `Shared`-mode captures' env-mapped locals. A
      // task-internal unique loan over such a place held across a
      // suspension races the parent's concurrent execution (E0710);
      // `Unique`-captured places are exclusively locked away from the
      // parent for the task's lifetime, and move captures are owned
      // copies — neither is parent-accessible.
      const captured: Set<number> = new Set();
      for (let i: number = 0; i < site.captures.length; i++) {
        const cap = site.captures[i];
        const envLocal = site.captureEnvLocals[i];
        if (cap === undefined || envLocal === undefined) {
          continue;
        }
        if (cap.byReference && cap.mode === "Shared") {
          captured.add(envLocal);
        }
      }
      count += this.analyzeNestedBody(
        site.bodyMir,
        site.analysisProviders,
        site.borrowSites,
        site.diagnostics,
        defId,
        true,
        captured,
        site.nestedSpawnCaptureSites,
      );
      count += this.checkNestedBodies(site.nestedClosureSites, site.nestedAsyncBlockSites, defId);
    }
    return count;
  }

  /**
   * Run loan issuance, RegionGraph liveness, the forward invalidation
   * walk, and (when `isAsync`) the async-borrow check over one nested
   * body, collecting all diagnostics into this checker's list.
   *
   * @param body                 - The nested body's MIR.
   * @param borrowSites          - The nested body's borrow sites.
   * @param loweringDiagnostics  - Diagnostics the nested CfgBuilder
   *                               emitted while lowering.
   * @param defId                - The enclosing function's DefId.
   * @param isAsync              - Whether the body is an async state
   *                               machine body (enables E0710).
   * @param capturedParentLocals - Parent-context locals for E0710.
   * @param spawnCaptureSites    - Spawn sites recorded inside the nested
   *        body (§12.2 capture records + §14.8 item 4 thread-safety
   *        crossing records).
   * @returns The number of diagnostics pushed.
   */
  private analyzeNestedBody(
    body: MirBody,
    analysisProviders: MoveAnalysisTypeProviders,
    borrowSites: readonly BorrowSite[],
    loweringDiagnostics: readonly LoanDiagnostic[],
    defId: DefId,
    isAsync: boolean,
    capturedParentLocals: ReadonlySet<number>,
    spawnCaptureSites: readonly SpawnCaptureSiteMetadata[],
  ): number {
    const loanTracker: LoanTracker = new LoanTracker();
    this.issueLoansWithReborrowDerivation(body, borrowSites, loanTracker);
    const regionGraph: RegionGraph = new RegionGraph(body, loanTracker);
    regionGraph.analyze();
    // The nested body's OWN analysis providers (captured from
    // the nested CfgBuilder at site creation) — the drop-glue and
    // place-type queries must answer against THIS body's locals.
    regionGraph.setMoveTypeProviders(analysisProviders);
    regionGraph.walkForward();
    const asyncCheck: AsyncBorrowCheck = new AsyncBorrowCheck(
      body,
      loanTracker,
      regionGraph,
      this.interner,
      (innerDefId: DefId) => this.signatureChecker.defTableRef.lookup(innerDefId)?.name,
      isAsync ? makeAsyncContext(capturedParentLocals, SYNTHETIC_SPAN) : emptyAsyncContext(),
      spawnCaptureSites,
      this.resolveNominalFieldsForThreadSafety(),
      this.bodyChecker.spawnViolationKeysRef,
    );
    asyncCheck.check();
    let count: number = 0;
    for (const d of loweringDiagnostics) {
      this.diagnostics.push({ defId, inner: d });
      count += 1;
    }
    for (const d of loanTracker.diagnosticsRef) {
      this.diagnostics.push({ defId, inner: d });
      count += 1;
    }
    for (const d of asyncCheck.diagnosticsRef) {
      this.diagnostics.push({ defId, inner: d });
      count += 1;
    }
    return count;
  }

  /**
   * Build the nominal-field resolver consumed by the AsyncBorrowCheck's
   * structural thread-safety walk (Master Plan §14.8 item 4).
   *
   * Resolves a nominal type's fields with the type's generic arguments
   * substituted (mirroring ExprChecker's thread-safety field walk), so
   * the Phase 8 ruleset sees exactly the public surface Phase 7 sees:
   * `isPublic` is the §13.5.1 Structural Exclusivity seal flag, and a
   * nominal without field information resolves to no fields (the walk
   * seals — an encapsulated abstraction).
   *
   * @returns The resolver callback.
   */
  private resolveNominalFieldsForThreadSafety(): (
    defId: DefId,
    args: readonly TypeId[],
  ) => readonly NominalFieldInfo[] {
    return (defId: DefId, args: readonly TypeId[]): readonly NominalFieldInfo[] => {
      const sig: Signature = this.signatureChecker.signatureOf(defId);
      const out: NominalFieldInfo[] = [];
      for (const field of sig.fields) {
        let fieldRepr: TypeRepr = field.ty;
        if (sig.genericParams.length > 0 && args.length > 0) {
          fieldRepr = this.signatureChecker.substituteTypeVars(field.ty, sig.genericParams, [
            ...args,
          ]);
        }
        out.push({ isPublic: field.isPublic, ty: this.interner.intern(fieldRepr) });
      }
      return out;
    };
  }

  /**
   * Issue §9.7.4 boundary loans at every call site whose callee carries
   * a `where return depends(...)` clause (or qualifies for the Plan
   * §14.6 single-borrow elision).
   *
   * Spec §9.7.4 items 2–3: at the call site, the returned reference's
   * origin is linked to the actual arguments passed to the depends
   * parameters, and keeping the returned value live keeps the argument
   * origins live. Modeled as one loan per depends argument place, held
   * by the call's destination local — the same holding-local kill
   * machinery that ends ordinary borrows ends the boundary loan when
   * the returned reference is dropped or moved, and the RegionGraph
   * dataflow reports any conflicting write/borrow on the argument place
   * while the returned reference is live as `E0701`.
   *
   * Rvalue (non-place) arguments have no stack place to protect and are
   * skipped: there is nothing the callee could alias in the caller's
   * frame.
   *
   * The protected PLACE is resolved through the argument's derivation
   * chain ({@link resolveBoundaryStoragePlace}): a reborrow-derived
   * binding (a whole-value read of a reference with a non-Copy payload
   * — e.g. the `let MyText(t) = *self` destructuring) roots the loan at
   * the referent (`*self`), because the binding's storage IS the
   * referent's; a Copy-payload read or a plain local keeps the literal
   * frame place, so returning the call's result still trips the E0703
   * frame-escape check.
   *
   * @param body        - The caller's MIR body.
   * @param builder     - The CfgBuilder (Copy-ness queries).
   * @param loanTracker - The loan tracker to issue the boundary loans on.
   * @returns Diagnostics for depends clauses that name unknown parameters.
   */
  private issueBoundaryLoans(
    body: MirBody,
    builder: CfgBuilder,
    loanTracker: LoanTracker,
  ): readonly LoanDiagnostic[] {
    const diags: LoanDiagnostic[] = [];
    // Whole-value definitions by destination local — the derivation
    // walk for the protected place (see resolveBoundaryStoragePlace).
    const valueDefsByLocal: Map<number, MirInstr[]> = new Map();
    for (const block of body.blocks) {
      for (const instr of block.instructions) {
        let defLocal: number = -1;
        if (instr.kind === "Copy" || instr.kind === "Move") {
          defLocal = instr.dest.local;
        } else if (instr.kind === "Assign" && instr.place.projections.length === 0) {
          defLocal = instr.place.local;
        }
        if (defLocal >= 0) {
          const list: MirInstr[] | undefined = valueDefsByLocal.get(defLocal);
          if (list === undefined) {
            valueDefsByLocal.set(defLocal, [instr]);
          } else {
            list.push(instr);
          }
        }
      }
    }
    // Borrow definitions by destination local: `mut x` / `ref x`
    // arguments lower as `Borrow { dest: temp, place: x }` followed by
    // `Call { args: [Use(temp)] }`, so the boundary loan must resolve
    // the argument operand's temp back to the borrowed stack place.
    const borrowDefsByLocal: Map<number, MirInstr[]> = new Map();
    for (const block of body.blocks) {
      for (const instr of block.instructions) {
        if (instr.kind === "Borrow") {
          const key: number = instr.dest.local;
          const list: MirInstr[] | undefined = borrowDefsByLocal.get(key);
          if (list === undefined) {
            borrowDefsByLocal.set(key, [instr]);
          } else {
            list.push(instr);
          }
        }
      }
    }
    for (const block of body.blocks) {
      for (let ii: number = 0; ii < block.instructions.length; ii += 1) {
        const instr: MirInstr = block.instructions[ii]!;
        if (instr.kind !== "Call") {
          continue;
        }
        const func = instr.func;
        if (func.kind !== "Const" || func.value.kind !== "GlobalRef") {
          continue;
        }
        const calleeSig: Signature = this.signatureChecker.signatureOf(func.value.defId);
        if (calleeSig.kind !== "function") {
          continue;
        }
        const retRepr: TypeRepr | null =
          calleeSig.returnType !== null
            ? this.interner.resolve(this.interner.intern(calleeSig.returnType))
            : null;
        if (retRepr === null || retRepr.kind !== "Ref") {
          continue;
        }
        const resolved = this.resolveDependsParams(calleeSig);
        if (resolved.kind !== "Resolved" || resolved.params.length === 0) {
          continue;
        }
        for (const dp of resolved.params) {
          const arg = instr.args[dp.index];
          if (arg === undefined || arg.kind !== "Use") {
            continue;
          }
          const paramTy: TypeRepr | undefined = calleeSig.params[dp.index]?.ty;
          if (paramTy === undefined || paramTy.kind !== "Ref") {
            continue;
          }
          // Resolve the argument place through its (unique) defining
          // Borrow: `mut x` arrives as Use(temp) where temp = Borrow(x).
          // A multi-defined temp (loop-assigned) or a non-borrow temp
          // cannot be attributed to a single stack place — skipped
          // conservatively. An argument whose place local has no Borrow
          // definition is itself the referenced place (a re-exported
          // reference parameter or a global alias) — borrow it directly.
          let targetPlace = arg.place;
          const defs: MirInstr[] | undefined = borrowDefsByLocal.get(arg.place.local);
          if (defs !== undefined) {
            if (defs.length !== 1) {
              continue;
            }
            const def = defs[0]!;
            if (def.kind !== "Borrow") {
              continue;
            }
            targetPlace = def.place;
          }
          // Resolve the protected STORAGE through the derivation chain:
          // a reborrow-derived binding's storage is the referent it was
          // read from, not its own frame slot (§9.7.3).
          targetPlace = this.resolveBoundaryStoragePlace(
            body,
            builder,
            targetPlace,
            valueDefsByLocal,
          );
          const origin = loanTracker.allocOriginId();
          loanTracker.issueLoan(
            targetPlace,
            paramTy.mutable ? "Unique" : "Shared",
            origin,
            block.id,
            ii,
            instr.span ?? SYNTHETIC_SPAN,
            null,
            instr.dest.local,
            false,
          );
          // §9.7.4 items 2–3 (interprocedural origin linking): record
          // the depends argument's OWN loans as co-held by the call's
          // destination — while the returned reference is live, the
          // argument origins are forced to remain live. The RegionGraph
          // alias transfers consult these links, so a use of the
          // returned reference extends the argument loans' regions and
          // conflicting writes to the ULTIMATE referent (behind an
          // argument that is itself a reborrow) are rejected even
          // though the boundary loan's syntactic place differs from the
          // original borrow's place.
          const argLoans: readonly LoanId[] = [
            ...loanTracker.loansForHoldingLocal(arg.place.local),
          ];
          if (argLoans.length > 0) {
            loanTracker.recordBoundaryCoHold(instr.dest.local, argLoans);
          }
        }
      }
    }
    return diags;
  }

  /**
   * Resolve the place a §9.7.4 boundary loan must protect, following
   * the argument's whole-value derivation chain (§9.7.3 structural
   * reborrow).
   *
   * The MIR lowers both "bind a reborrow of the referent" and "bind an
   * independent copy" as a whole-value read (`Assign _t = Use(_r)`);
   * the language semantics distinguish them by the PAYLOAD's Copy-ness:
   * moving a non-Copy payload out of a reference is impossible, so a
   * whole-value read of `ref T` with non-Copy `T` REBORROWS — the
   * binding's storage IS the referent's (e.g. the corpus's
   * `let MyText(t) = *self` destructuring, feeding `t.as_slice()`).
   * A Copy payload read produces independent frame storage.
   *
   * Walk rules from `start`:
   *  - a place already rooted at a `Deref` is final;
   *  - a reference-typed base local is final at `(*base)`;
   *  - a single whole-value definition is followed to its source —
   *    a projected source chains through its projections, a
   *    whole-local source recurses (a reference-typed source with a
   *    non-Copy payload roots at `(*source)`, with a Copy payload stays
   *    frame-bounded);
   *  - anything else (multi-defined locals, non-Use rvalues, calls)
   *    keeps the literal place — frame-bounded, so a returned result
   *    derived from it still trips the E0703 frame-escape check.
   *
   * @param body            - The function's MIR body.
   * @param builder         - The CfgBuilder (Copy-ness queries).
   * @param start           - The argument place to resolve.
   * @param valueDefsByLocal - Whole-value definitions by destination local.
   * @returns The protected place.
   */
  private resolveBoundaryStoragePlace(
    body: MirBody,
    builder: CfgBuilder,
    start: Place,
    valueDefsByLocal: Map<number, MirInstr[]>,
  ): Place {
    let place: Place = start;
    const visited: Set<number> = new Set();
    for (;;) {
      if (place.projections.length > 0 && place.projections[0]!.kind === "Deref") {
        return place;
      }
      const decl = body.locals[place.local];
      if (decl !== undefined) {
        const ty: TypeRepr = this.interner.resolve(decl.type);
        if (ty.kind === "Ref") {
          return { local: place.local, projections: [{ kind: "Deref" }, ...place.projections] };
        }
      }
      if (visited.has(place.local)) {
        return place;
      }
      visited.add(place.local);
      const defs: MirInstr[] | undefined = valueDefsByLocal.get(place.local);
      if (defs === undefined || defs.length !== 1) {
        return place;
      }
      const def = defs[0]!;
      let src: Place | null = null;
      if (def.kind === "Copy" || def.kind === "Move") {
        src = def.src;
      } else if (
        def.kind === "Assign" &&
        def.rvalue.kind === "Use" &&
        def.rvalue.operand.kind === "Use"
      ) {
        src = def.rvalue.operand.place;
      }
      if (src === null) {
        return place;
      }
      const derefIdx: number = src.projections.findIndex((p) => p.kind === "Deref");
      if (derefIdx >= 0) {
        // Derived through an explicit deref chain: the storage is the
        // referent at that chain.
        return src;
      }
      if (src.projections.length > 0) {
        // A projected read (field of some aggregate): continue from the
        // projected place itself — its base's own derivation decides.
        place = src;
        continue;
      }
      const srcDecl = body.locals[src.local];
      if (srcDecl !== undefined) {
        const srcTy: TypeRepr = this.interner.resolve(srcDecl.type);
        if (srcTy.kind === "Ref") {
          const payload: TypeRepr = this.interner.resolve(srcTy.inner);
          if (!builder.isCopyType(this.interner.intern(payload))) {
            // Non-Copy payload: the read is a REBORROW — the
            // binding's storage is the referent.
            return { local: src.local, projections: [{ kind: "Deref" }] };
          }
          // Copy payload: an independent frame copy.
          return place;
        }
      }
      place = src;
    }
  }

  /**
   * Resolve a callee signature's `depends` parameters to their
   * positional indices.
   *
   * Per Plan §14.6 / Spec §9.7.4:
   * - an explicit `where return depends(a, b)` clause maps each name to
   *   the parameter of the same name;
   * - with no clause, the single-borrow elision applies: exactly one
   *   borrow parameter and a reference return type elide
   *   `depends(param)`.
   *
   * @param sig - The callee's signature.
   * @returns `Resolved` with the depends parameters (possibly empty
   *          when the clause names no resolvable parameter), or
   *          `NoBoundary` when the callee has no depends boundary.
   */
  private resolveDependsParams(
    sig: Signature,
  ):
    | { readonly kind: "NoBoundary" }
    | { readonly kind: "Resolved"; readonly params: readonly { index: number; name: string }[] } {
    const names: string[] = [];
    for (const clause of sig.resolvedWhereClauses ?? []) {
      if (clause.kind === "ReturnDepends") {
        for (const n of clause.names) {
          names.push(n);
        }
      }
    }
    if (names.length === 0) {
      // Single-borrow elision (Plan §14.6): exactly one borrow
      // parameter and the return is a borrow.
      const borrowParams: number[] = [];
      for (let i: number = 0; i < sig.params.length; i += 1) {
        if (sig.params[i]!.ty.kind === "Ref") {
          borrowParams.push(i);
        }
      }
      if (borrowParams.length === 1) {
        const i: number = borrowParams[0]!;
        return { kind: "Resolved", params: [{ index: i, name: sig.params[i]!.name }] };
      }
      return { kind: "NoBoundary" };
    }
    const resolved: { index: number; name: string }[] = [];
    for (const n of names) {
      const index: number = sig.params.findIndex((p) => p.name === n);
      if (index >= 0) {
        resolved.push({ index, name: n });
      }
    }
    return { kind: "Resolved", params: resolved };
  }

  /**
   * Spec §9.7.4 item 1 (intra-callee half): validate that every return
   * of a reference derives only from the depends parameters' origins.
   *
   * For each `Return` of a reference value, the returned local's
   * defining chain is traced backwards through copies/moves to the
   * `Borrow` instruction(s) that created the reference (or to a
   * directly re-exported reference parameter). Every traced source must
   * be rooted at a depends-named parameter — `O_ret ⊆ O_A ∪ O_B`.
   *
   * Conservative skips (no false positives): derivations that pass
   * through a `Call` are interprocedural and are covered at the
   * caller's side by the boundary loans; borrows of global-alias
   * locals have static (non-stack) origins. A violation is `E0702` at
   * the offending borrow's span.
   *
   * @param body  - The function's MIR body.
   * @param defId - The function's DefId.
   * @returns Diagnostics for depends-clause violations.
   */
  private validateDependsReturns(body: MirBody, defId: DefId): readonly LoanDiagnostic[] {
    const sig: Signature = this.signatureChecker.signatureOf(defId);
    if (sig.kind !== "function" || sig.returnType === null) {
      return [];
    }
    const retRepr: TypeRepr = this.interner.resolve(this.interner.intern(sig.returnType));
    if (retRepr.kind !== "Ref") {
      return [];
    }
    const resolved = this.resolveDependsParams(sig);
    if (resolved.kind !== "Resolved") {
      return [];
    }
    const dependsParams = resolved.params;
    // MIR convention: local 0 is the return slot, locals 1..argCount are
    // the parameters in signature order.
    const allowedParamLocals: Set<number> = new Set(dependsParams.map((dp) => dp.index + 1));
    const argCount: number = body.argCount;
    // Static-origin locals (top-level `var static` aliases): their
    // origins are not stack-bounded and never violate the clause.
    const staticLocals: Set<number> = new Set();
    for (const local of body.locals) {
      if (local.globalDefId !== undefined) {
        staticLocals.add(local.id);
      }
    }
    // Definition map: local id → the instructions defining it.
    const defsByLocal: Map<number, MirInstr[]> = new Map();
    const addDef = (local: number, instr: MirInstr): void => {
      const list: MirInstr[] | undefined = defsByLocal.get(local);
      if (list === undefined) {
        defsByLocal.set(local, [instr]);
      } else {
        list.push(instr);
      }
    };
    const retSpans: Map<number, MirInstr[]> = new Map();
    for (const block of body.blocks) {
      for (const instr of block.instructions) {
        switch (instr.kind) {
          case "Borrow":
            addDef(instr.dest.local, instr);
            break;
          case "Assign":
            if (instr.place.projections.length === 0) {
              addDef(instr.place.local, instr);
            }
            break;
          case "Copy":
          case "Move":
            addDef(instr.dest.local, instr);
            break;
          case "Call":
            addDef(instr.dest.local, instr);
            break;
          case "Return":
            if (instr.value.kind === "Use") {
              const key: number = instr.value.place.local;
              const list: MirInstr[] | undefined = retSpans.get(key);
              if (list === undefined) {
                retSpans.set(key, [instr]);
              } else {
                list.push(instr);
              }
            }
            break;
          case "Goto":
          case "Branch":
          case "Drop":
          case "Suspend":
            // Terminators / drops define no local.
            break;
        }
      }
    }
    const diags: LoanDiagnostic[] = [];
    const emittedSpans: Set<string> = new Set();
    for (const [retLocal] of retSpans) {
      // Backward trace: collect the borrow sources feeding the returned
      // local. `checked` guards against cycles; `stack` holds locals to
      // expand. A source is (place, span) of a defining Borrow, or a
      // directly re-exported depends/static param origin (valid).
      const visited: Set<number> = new Set();
      const worklist: number[] = [retLocal];
      const sources: { place: Place; span: SourceSpan }[] = [];
      const paramViolations: { local: number; span: SourceSpan }[] = [];
      while (worklist.length > 0) {
        const local: number = worklist.pop()!;
        if (visited.has(local)) {
          continue;
        }
        visited.add(local);
        if (allowedParamLocals.has(local) || staticLocals.has(local)) {
          // Re-exported depends parameter origin or a static origin:
          // within the declared union.
          continue;
        }
        if (local >= 1 && local <= argCount) {
          // A parameter OUTSIDE the depends union re-exported directly:
          // its origin is not within O_A ∪ O_B (Spec §9.7.4 item 1).
          const rets: MirInstr[] | undefined = retSpans.get(retLocal);
          paramViolations.push({
            local,
            span:
              rets !== undefined && rets[0] !== undefined
                ? (rets[0].span ?? SYNTHETIC_SPAN)
                : SYNTHETIC_SPAN,
          });
          continue;
        }
        const defs: MirInstr[] | undefined = defsByLocal.get(local);
        if (defs === undefined) {
          // No defining instruction in this body: untraceable shape;
          // the caller-side boundary constraints cover it.
          continue;
        }
        for (const def of defs) {
          if (def.kind === "Borrow") {
            sources.push({ place: def.place, span: def.span ?? SYNTHETIC_SPAN });
          } else if (def.kind === "Assign") {
            const rv = def.rvalue;
            if (rv.kind === "Use") {
              if (rv.operand.kind === "Use" && rv.operand.place.projections.length === 0) {
                worklist.push(rv.operand.place.local);
              }
              // A Use of a projected place or a Const: the local's
              // origin is the projected/temporary value — no stack
              // borrow to attribute.
            }
            // Non-Use rvalues (Aggregate, BinOp, ...) construct fresh
            // values — no borrow origin.
          } else if (def.kind === "Copy" || def.kind === "Move") {
            if (def.src.projections.length === 0) {
              worklist.push(def.src.local);
            }
          } else if (def.kind === "Call") {
            // Interprocedural derivation: skipped here by design — the
            // caller's boundary loans conservatively cover it.
            continue;
          }
        }
      }
      for (const violation of paramViolations) {
        const name: string =
          dependsParams.length > 0 ? dependsParams.map((dp) => dp.name).join(", ") : "<none>";
        diags.push({
          code: "E0702",
          message: `returned reference re-exports parameter (local ${violation.local}) which is not covered by "where return depends(${name})"`,
          span: violation.span,
          trace: `parameter origin (local ${violation.local}) flows into the returned reference; depends covers only [${name}]`,
        });
      }
      for (const src of sources) {
        const baseLocal: number = src.place.local;
        if (allowedParamLocals.has(baseLocal) || staticLocals.has(baseLocal)) {
          continue;
        }
        const key: string = `${baseLocal}:${src.place.projections.length}`;
        if (emittedSpans.has(key)) {
          continue;
        }
        emittedSpans.add(key);
        const names: string = dependsParams.map((dp) => dp.name).join(", ");
        diags.push({
          code: "E0702",
          message:
            `returned reference is derived from a place not covered by "where return depends(${names})" ` +
            `(the borrow's origin is not within the declared boundary)`,
          span: src.span,
          trace: `borrow of local ${baseLocal} flows into the returned reference; depends covers only [${names}]`,
        });
      }
    }
    return diags;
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
