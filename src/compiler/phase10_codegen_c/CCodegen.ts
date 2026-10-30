/**
 * @file CCodegen.ts
 * @module asterc.phase10_codegen_c.ccodegen
 *
 * The Phase 10 C codegen orchestrator (Master Plan §16).
 *
 * The codegen consumes the flattened MIR (post-monomorphization) and
 * produces:
 *
 *  1. `aster_prelude.h` — the master header (forward declarations,
 *     type definitions, panic/unwind runtime).
 *  2. `aster_executor.h` + `aster_atomics.h` — the runtime headers
 *     copied verbatim from `src/libaster/c_runtime/`. Every module TU
 *     includes `aster_executor.h` from the standard preamble (before
 *     the prelude, which references executor types) and
 *     `aster_atomics.h` only after `aster_workspace.h`, because the
 *     atomic helpers are typed against `aster_Bool_t` from
 *     `aster_prelude.h`.
 *  3. `aster_workspace.h` — the shared workspace header containing
 *     ALL typedefs (structs, enums, unions, type aliases) and ALL
 *     function `extern` prototypes declared across the entire
 *     workspace. Every generated `.c` file `#include`s this header
 *     so cross-module references resolve cleanly at C compile time.
 *  4. One or more `<package>_<module>.c` files — one translation unit
 *     per module, containing function implementations, vtables, and
 *     string-literal pools. Functions are emitted as NON-static so
 *     they can be referenced from other translation units.
 *  5. `aster_main_wrapper.c` — the OS `main()` entry point for
 *     executable packages (§17.21).
 *
 * The orchestrator delegates to:
 *
 *  - {@link CTypeLayout} for type → C type name mapping.
 *  - {@link CTypeLayout} + the typedef passes for top-level decl → C forward decl.
 *  - {@link CStmtLowering} + {@link CExprLowering} for MIR → C body.
 *  - {@link CVtableBuilder} for vtable emission.
 *  - {@link CPanicUnwind} for cleanup-frame boilerplate.
 *  - {@link CClosureLowering} for closure env structs.
 *  - {@link CAsyncLowering} for async state machines.
 *  - {@link IntrinsicRegistry} for @intrinsic interception.
 *  - {@link CEmitter} for text emission.
 */

import { unlinkSync, existsSync } from "node:fs";
import type { TypeId, TypeInterner, TypeRepr } from "../common/Types";
import type { DefId, SymbolEntry, ModuleId } from "../common/Symbol";
import type { DefTable, Scope, ScopeBinding } from "../phase4_resolve/DefTable";
import type { SignatureChecker, Signature } from "../phase5_signature_type/SignatureCheck";
import { signatureHasDeriveRuntimeInfo } from "../phase5_signature_type/SignatureCheck";
import type { BorrowChecker, MirOfResult } from "../phase8_borrow/BorrowChecker";
import type { ClosureSiteMetadata, AsyncBlockSiteMetadata } from "../phase8_borrow/CfgBuilder";
import { Monomorphizer, type MonoResult, type Substs } from "../phase9_mono/Monomorphizer";
import { fingerprintConstant } from "../driver/MonomorphizeKey";
import {
  E0309_IO_FAILURE,
  type WorkspaceDag,
  type WorkspaceDagPackage,
} from "../phase1_workspace/PackageLoader";
import type { Workspace, ModuleEntry } from "../driver/Workspace";
import type { ResolvedModule } from "../phase4_resolve/NameBinder";
import type {
  MirBody,
  MirFunction,
  MirInstr,
  BasicBlock,
  Constant,
  Operand,
  LocalDecl,
} from "../mir/MirNodes";
import type { MetaValue } from "../phase6_meta_ctfe/MetaVm";
import type {
  ConformDecl,
  TypeNode,
  PathType,
  Path,
  Attribute,
  ConstDecl,
  StaticDecl,
} from "../phase3_parser/AstNodes";
import type { DiagnosticEngine } from "../driver/DiagnosticEngine";
import { makeDiagnostic } from "../driver/DiagnosticEngine";
import { SYNTHETIC_SPAN, span } from "../common/Span";
import { makeModuleId } from "../common/Symbol";
import {
  CEmitter,
  writeEmitter,
  writeCFile,
  standardPreamble,
  outputFilePath,
  type CCodegenOutput,
  type CFileWriteError,
  type CodegenPackageArtifact,
} from "./CEmitter";
import { CTypeLayout, sanitizeCIdent } from "./CTypeLayout";
import {
  CExprLowering,
  WorkspaceLiteralPool,
  escapeCStringLiteral,
  escapeCStringBytes,
  utf8ByteLength,
  type ConcreteMethodImpl,
} from "./CExprLowering";
import { codegenIceMessage, type CodegenIceCode, type CodegenIceReporter } from "./CodegenIce";
import { CStmtLowering, type FinalizerMethodEntry, type FinalizerMethodMap } from "./CStmtLowering";
import { cleanupMirBody, cloneMirBody } from "./MirCleanup";
import {
  applyConstFunFolds,
  constFunCallFoldKey,
  computeBlockInEnvs,
  isFoldableGlobalRefConst,
  BlockConstEnv,
  type ConstFunFoldCandidate,
  type FoldedCallValue,
} from "./CtfeFold";
import { applyInlineExpansion, bodyHasInlineCallSite } from "./CInline";
import { CPanicUnwind } from "./CPanicUnwind";
import type { PanicStrategy } from "../common/PanicStrategy";
import { CVtableBuilder } from "./CVtableBuilder";
import { CClosureLowering } from "./CClosureLowering";
import {
  CAsyncLowering,
  collectAsyncSuspendStates,
  mirBodyHasSuspend,
  type AsyncFrameField,
  type AsyncPreFrameTypedef,
  type AsyncSite,
} from "./CAsyncLowering";
import { getSharedIntrinsicRegistry } from "./IntrinsicRegistry";
import {
  generatePreludeHeader,
  generateRuntimeC,
  readExecutorHeader,
  readAtomicsHeader,
  generateMainWrapper,
  PRELUDE_HEADER_NAME,
  EXECUTOR_HEADER_NAME,
  ATOMICS_HEADER_NAME,
  RUNTIME_C_NAME,
} from "./RuntimeHeaders";
import {
  mangleName,
  mangleNameRawItem,
  escapeUnderscoreRuns,
  sanitizeSegment,
  mangleTypeInfoAccessorName,
  mangleVtableTypeName,
  mangleExistentialTypeName,
  mangleResultTypeName,
  mangleVtableInstanceName,
  truncateWitnessShort,
  mangleLocalName,
} from "./CMangler";
import { isExternallyDeclaredName } from "./CStdlibNames";
import { builtinDefIdForPrim, BUILTINS_BY_NAME } from "../common/Builtins";
import { ok, err, notFound, type NotFound, type LookupResult, type Result } from "../common/Result";

/**
 * The name of the shared workspace header emitted into the output
 * directory. Contains all typedefs + all function `extern` prototypes
 * so cross-module references resolve at C compile time.
 */
export const WORKSPACE_HEADER_NAME: string = "aster_workspace.h";

/**
 * Driver-validated reusable artifact knowledge for one package
 * (Master Plan §18.5 item 5).
 *
 * The driver's artifact manifest proves the package's previously emitted
 * files are the exact output of compiling its current AMU with this
 * compiler generation and host toolchain. The codegen then:
 *
 *  - skips the package's translation units entirely (its `.o` files feed
 *    the link / its `.c` files remain the `--emit c` deliverable), and
 *  - routes this session's specializations: a monomorphized instance
 *    whose §19 symbol is listed in {@linkcode monoSymbols} is already
 *    DEFINED inside the reused package's object file and must never be
 *    re-emitted (a duplicate definition would fail the link); any other
 *    instantiation follows the ordinary owner/orphan routing.
 */
export interface ReusedPackageArtifact {
  /** Mangled specialization symbols defined by the reused package's TUs. */
  readonly monoSymbols: ReadonlySet<string>;
  /** Mangled vtable-instance symbols defined by the reused package's TUs. */
  readonly vtableSymbols: ReadonlySet<string>;
}

/**
 * The codegen orchestrator.
 *
 * Constructed once per compilation. The orchestrator holds shared
 * state (the type layout, the intrinsic registry, the vtable builder)
 * and emits all C files for the workspace.
 *
 * The codegen runs in THREE passes:
 *
 *  1. **Typedef pass**: walks every module's `topLevelDefIds` and
 *     forces the {@link CTypeLayout} to compute the typedef text for
 *     each struct/enum/union/opaque type. The typedefs are collected
 *     into a single shared `aster_workspace.h` header. Per §17.25,
 *     opaque types are EXCLUDED from the header's complete definitions
 *     (the header keeps only the incomplete `typedef struct X_s X;`
 *     external form) and their complete shells — plus the complete
 *     definitions of any type embedding an opaque BY VALUE — are
 *     emitted only into their defining module's translation unit.
 *  2. **Prototype pass**: walks every module's function declarations
 *     and emits `extern` prototypes into the same shared header.
 *  3. **Definition pass**: emits one `.c` translation unit per module
 *     with the function bodies (NON-static so they're visible to the
 *     linker), vtables, and string-literal pools.
 */

/**
 * A typedef deferred from the shared workspace header by the §17.25
 * opaque barrier because its complete text embeds an opaque type BY
 * VALUE. Emitted only into the defining module's translation unit by
 * {@link emitModuleOpaqueDefinitions} (dependency-ordered via
 * {@link depTypeIds}).
 */
interface TuDeferredTypedef {
  /** The C typedef name (deduplication key). */
  readonly cTypeName: string;
  /** The complete typedef text, split into lines. */
  readonly lines: readonly string[];
  /**
   * Optional leading comment label (e.g. the `TypeDef:` / `Result struct`
   * header comments the shared-header emission uses).
   */
  readonly comment: string | null;
  /**
   * By-value embedded inner TypeIds whose own typedefs may themselves be
   * deferred (or opaque shells) — emitted before this typedef.
   */
  readonly depTypeIds: readonly import("../common/Types").TypeId[];
}

export class CCodegen {
  /** The type interner. */
  private readonly interner: TypeInterner;
  /** The signature checker. */
  private readonly checker: SignatureChecker;
  /** The DefTable. */
  private readonly defTable: DefTable;
  /** The borrow checker (for MIR access). */
  private readonly borrowChecker: BorrowChecker;
  /** The monomorphizer registry (one per module, indexed by module ID). */
  private readonly monomorphizers: Map<number, Monomorphizer>;
  /** The workspace DAG. */
  private readonly workspaceDag: WorkspaceDag;
  /** The workspace. */
  private readonly workspace: Workspace;
  /** The diagnostic engine. */
  private readonly engine: DiagnosticEngine;
  /** The output directory. */
  private readonly outputDir: string;
  /** The shared type layout computer. */
  private readonly layout: CTypeLayout;
  /** The shared vtable builder. */
  private readonly vtableBuilder: CVtableBuilder;
  /** The shared closure lowering. */
  private readonly closureLowering: CClosureLowering;
  /** The shared async lowering. */
  private readonly asyncLowering: CAsyncLowering;
  /** The resolved modules map (from main.ts). */
  private readonly resolvedModules: Map<number, ResolvedModule>;
  /** The output file paths. */
  private readonly cFiles: string[] = [];
  /** The output header paths. */
  private readonly hFiles: string[] = [];
  /** The set of cTypeNames that have been forward-declared. */
  private readonly forwardDeclared: Set<string> = new Set();
  /** The set of cTypeNames currently being traversed to prevent circular dependency recursion. */
  private readonly visitingTypedefs: Set<string> = new Set();
  /** Parent types while {@link emitDependentTypedefs} walks inward. */
  private readonly typedefDemandStack: string[] = [];
  /**
   * A typedef deferred from the shared workspace header by the §17.25
   * opaque barrier: its complete text embeds an opaque type BY VALUE, so
   * it is emitted ONLY in its defining module's translation unit (see
   * {@link emitModuleOpaqueDefinitions}).
   */
  private tuOpaqueEmbeddedTypedefs: Map<number, TuDeferredTypedef[]> = new Map();
  /**
   * The ModuleId whose typedefs the header pass is currently walking.
   * Set by {@link emitModuleTypedefs} / {@link emitSpecializedMonoTypedefs}
   * so {@link emitDependentTypedefs} can attribute §17.25 deferrals to the
   * defining module.
   */
  private currentTypedefModuleId: number | null = null;
  /** Lazily-built cache for {@link owningModuleOf}. */
  private readonly defIdToOwningModule: Map<number, number> = new Map();
  /** The total number of typedefs emitted. */
  private typedefCount: number = 0;
  /** The total number of function definitions emitted. */
  private functionCount: number = 0;
  /** The total number of string literals emitted. */
  private stringLiteralCount: number = 0;
  /** The total number of vtables emitted. */
  private vtableCount: number = 0;
  /** The total number of trampolines emitted. */
  private trampolineCount: number = 0;
  /** The cleanup-label counter (for unique labels across functions). */
  private cleanupCounter: number = 0;
  /**
   * Map from any DefId to its enclosing module's namespace path.
   *
   * Built once at construction time by walking every ResolvedModule's
   * `topLevelDefIds`. Used by the expression lowering and the vtable
   * builder to recover the canonical module namespace for a callee's
   * DefId (so the mangled C name matches the prototype emission in
   * `aster_workspace.h`).
   */
  private readonly defIdToNamespace: Map<number, string> = new Map();
  /**
   * DefId → owning ModuleId (vtable emission ownership).
   * Populated alongside {@link defIdToNamespace} from the same walk.
   */
  private readonly defIdToOwningModuleId: Map<number, ModuleId> = new Map();
  /**
   * Nominal type DefId → mangled `Finalizer::finalize` C symbol.
   * Built once at construction from every module's conformance tables
   * (Master Plan §17.9).
   */
  private readonly finalizerMethods: FinalizerMethodMap;
  /**
   * Map from each top-level `const`/`static` DefId to its CTFE-resolved
   * initializer value. Populated by the driver via `ctfe_eval` → `mir_of`
   * for every const/static in the workspace. Used by
   * {@link emitModuleConstStaticDefinitions} to emit the actual
   * compile-time-resolved value as the C initializer (instead of the
   * fallback `{0}` zero-initializer).
   */
  private readonly constValues: Map<number, MetaValue>;
  /**
   * Precomputed CTFE fold results for `const fun` calls with all-const
   * arguments, keyed by
   * {@link constFunFoldKey}. Populated by the driver (which owns the
   * async `ctfe_eval` demands) before `run()`; the per-body rewrite
   * ({@link prepareCloneForEmission}) consults it synchronously on a clone
   * of each body. Absent keys keep the runtime call — the defined
   * fallback behavior for any CTFE failure or unsupported result kind.
   */
  private constFunFoldResults: ReadonlyMap<string, FoldedCallValue> = new Map<
    string,
    FoldedCallValue
  >();
  /**
   * The scalar folded constant per fold key — the value the folded
   * call's destination local holds after the rewrite. Used by the
   * candidate collector and the block constant environment to propagate
   * chain arguments (`var a = g(1); var b = f(a);` shapes) within a
   * block. Only scalar folds appear here; an array fold's `Aggregate`
   * rvalue cannot serve as a call argument constant, so those keys are
   * absent and chain propagation for them conservatively stops.
   */
  private constFunFoldConstants: ReadonlyMap<string, Constant> = new Map<string, Constant>();
  /**
   * The translation-unit-wide shared string-literal pool. Created at the start of each
   * `emitModuleTranslationUnit` and passed to every `CExprLowering`
   * constructed while that TU is being emitted, so identical literal
   * text across all of the TU's functions collapses to one file-scope
   * definition. `null` outside TU emission.
   */
  private tuLiteralPool: WorkspaceLiteralPool | null = null;
  /**
   * Full reachability-gated emission. When `--emit bin`
   * produces a self-contained binary, function definitions for the
   * whole workspace can be pruned to the runtime closure of `main`
   * (plus vtable witness methods and address-taken references). All
   * other emit modes keep whole-module emission: the emitted C is the
   * deliverable and external consumers may call any exported symbol.
   */
  private readonly pruneUnreferencedFns: boolean;
  /** The selected panic strategy (Spec §7.6.1) — drives CPanicUnwind and the prelude. */
  private readonly panicStrategy: PanicStrategy;
  /**
   * Runtime-reachable function DefIds (as raw numbers) computed by
   * {@link computeRuntimeReachableFunctions} at the start of `run()`. Only consulted when
   * {@link reachabilityComputed} is set, so pre-run queries (mono demand
   * collection, fold-candidate collection) behave exactly as before.
   */
  private runtimeReachableFunctions: ReadonlySet<number> = new Set<number>();
  /** Whether {@link runtimeReachableFunctions} has been computed. */
  private reachabilityComputed: boolean = false;
  /**
   * Whether the run actually prunes with the main-rooted
   * closure: `--emit bin` on a workspace whose entry function exists.
   * Never true for `--emit c` / `--emit obj` / library workspaces — the
   * emitted C is the deliverable there and external consumers may call
   * any exported symbol.
   */
  private pruneActiveForThisRun: boolean = false;
  /**
   * Set when a fatal `F09xx` ICE is reported. Remaining lowering is
   * skipped and any translation-unit files already written are deleted
   * (Master Plan §6.3 / §17).
   */
  private aborted: boolean = false;
  /**
   * Specialized Phase 9 MonoIr results (non-empty Substs), keyed by
   * source generic DefId. Phase 10 emits these instead of generic
   * templates (Master Plan §16).
   */
  private readonly monoBySourceDefId: Map<number, MonoResult[]> = new Map();
  /** Flat list of all specialized MonoResults for prototype / body emission. */
  private readonly specializedMonoResults: MonoResult[] = [];
  /** Pending `monomorphize(DefId, Substs)` demands discovered by MIR walking. */
  private readonly pendingMonoDemands: { readonly defId: DefId; readonly substs: Substs }[] = [];
  /** Keys of MonoIr function definitions written to a translation unit. */
  private readonly emittedMonoKeys: Set<string> = new Set();
  /** Module namespaces whose translation unit .c files have already been emitted to disk. */
  private readonly emittedModuleNamespaces: Set<string> = new Set();
  /**
   * Validated reusable artifacts per package name (Master Plan §18.5 item 5).
   *
   * A package listed here was proven (by the driver's artifact manifest) to
   * have previously emitted `.c`/`.o` files that are the exact output of
   * compiling its current AMU with this compiler generation. Its
   * translation units are NOT re-emitted — the recorded objects feed the
   * link — and this session's specializations are routed so a definition
   * that already lives inside a reused `.o` is never duplicated.
   */
  private readonly reusedPackages: ReadonlyMap<string, ReusedPackageArtifact>;
  /**
   * Per-package emission metadata accumulated during `run()` for the
   * driver's artifact manifest (defined symbols + written files).
   */
  private readonly packageArtifacts: CodegenPackageArtifact[] = [];
  /** Mono symbols DEFINED by the translation unit currently being emitted. */
  private currentTuMonoSymbols: Set<string> | null = null;
  /** Vtable-instance symbol count snapshot at the start of the current TU. */
  private currentTuVtableSymbolStart: number = 0;
  /** Memo for mangled specialization symbol names (keyed by mono key). */
  private readonly monoSymbolMemo: Map<string, string> = new Map();
  /**
   * Conformance pairs already registered from AMU-replayed Σ environments
   * (`${targetDefId}|${interfaceDefId}`), so a witness imported through
   * several `use` paths registers exactly once.
   */
  private readonly registeredAmuConformancePairs: Set<string> = new Set();

  /**
   * Construct a codegen orchestrator.
   *
   * @param interner       - The type interner.
   * @param checker        - The signature checker.
   * @param defTable       - The DefTable.
   * @param borrowChecker  - The borrow checker.
   * @param monomorphizers - The per-module monomorphizer registry.
   * @param workspaceDag   - The workspace DAG.
   * @param workspace      - The workspace.
   * @param engine         - The diagnostic engine.
   * @param outputDir      - The output directory.
   * @param resolvedModules - The per-moduleId resolved module map.
   * @param reusedPackages - Packages whose translation units are the
   *   driver-validated recorded artifacts instead of fresh emission
   *   (Master Plan §18.5 item 5); empty for every build that compiles
   *   all packages from source.
   * @param panicStrategy  - The panic strategy (Spec §7.6.1).
   */
  public constructor(
    interner: TypeInterner,
    checker: SignatureChecker,
    defTable: DefTable,
    borrowChecker: BorrowChecker,
    monomorphizers: Map<number, Monomorphizer>,
    workspaceDag: WorkspaceDag,
    workspace: Workspace,
    engine: DiagnosticEngine,
    outputDir: string,
    resolvedModules: Map<number, ResolvedModule>,
    constValues: Map<number, MetaValue>,
    pruneUnreferencedFns: boolean = false,
    reusedPackages: ReadonlyMap<string, ReusedPackageArtifact> = new Map(),
    panicStrategy: PanicStrategy,
  ) {
    this.interner = interner;
    this.checker = checker;
    this.defTable = defTable;
    this.borrowChecker = borrowChecker;
    this.monomorphizers = monomorphizers;
    this.workspaceDag = workspaceDag;
    this.workspace = workspace;
    this.engine = engine;
    this.outputDir = outputDir;
    this.resolvedModules = resolvedModules;
    this.constValues = constValues;
    this.pruneUnreferencedFns = pruneUnreferencedFns;
    this.reusedPackages = reusedPackages;
    this.panicStrategy = panicStrategy;
    this.buildDefIdNamespaceIndex();
    this.layout = new CTypeLayout(
      interner,
      checker,
      defTable,
      constValues,
      (id: DefId) => this.namespaceOf(id),
      (code: CodegenIceCode, message: string): void => {
        this.reportIce(code, message);
      },
    );
    this.finalizerMethods = this.buildFinalizerMethodMap();
    const combinedExtendInstanceMethods: Map<string, DefId> = new Map();
    for (const resolved of resolvedModules.values()) {
      for (const [key, defId] of resolved.extendInstanceMethods) {
        combinedExtendInstanceMethods.set(key, defId);
      }
    }
    this.vtableBuilder = new CVtableBuilder(
      defTable,
      checker,
      (id: DefId) => this.namespaceOf(id),
      this.layout,
      (id, ns, name) => this.mangleFunctionName(id, ns, name),
      combinedExtendInstanceMethods,
      // Vtable trampolines share the fatal-ICE channel so an
      // unresolvable checked-arithmetic operand type fails closed (§17.20).
      this.makeIceReporter(),
    );
    this.closureLowering = new CClosureLowering();
    this.asyncLowering = new CAsyncLowering();
    void getSharedIntrinsicRegistry();
  }

  /**
   * Build the nominal-type → mangled-`Finalizer::finalize` map from
   * every resolved module's conformance tables (Master Plan §17.9).
   *
   * Only methods whose `conformanceMethodToInterface` qualifier is
   * `"Finalizer"` are recorded — an inherent method named `finalize`
   * that is not part of a Finalizer conformance is skipped.
   *
   * @returns The immutable finalizer method map.
   */
  private buildFinalizerMethodMap(): FinalizerMethodMap {
    const map: Map<DefId, FinalizerMethodEntry> = new Map();
    for (const resolved of this.resolvedModules.values()) {
      for (const [key, methodDefId] of resolved.extendInstanceMethods) {
        if (!key.endsWith("::finalize")) {
          continue;
        }
        const ifaceQual: string | undefined =
          resolved.conformanceMethodToInterface.get(methodDefId);
        // Accept Finalizer conformances. If the interface qualifier was
        // not recorded, still accept keys ending in `::finalize` when
        // the mangled name will include the Finalizer qualifier via
        // mangleFunctionName (which re-reads conformanceMethodToInterface).
        if (ifaceQual !== undefined && ifaceQual !== "Finalizer") {
          continue;
        }
        const typeDefIdStr: string = key.slice(0, key.length - "::finalize".length);
        const typeDefIdNum: number = Number(typeDefIdStr);
        if (!Number.isFinite(typeDefIdNum)) {
          continue;
        }
        const typeDefId: DefId = typeDefIdNum as DefId;
        const modulePath: string = this.namespaceOf(methodDefId) ?? resolved.namespace;
        const mangled: string = this.mangleFunctionName(methodDefId, modulePath, "finalize");
        // Only record symbols that are clearly Finalizer methods.
        if (ifaceQual === "Finalizer" || mangled.includes("__Finalizer")) {
          // Always resolve at Drop sites so generic targets (`Heap[T]`,
          // `Task[T]`, `Counted[T]`) receive MonoIr §19 names even when
          // the method signature's `genericParams` list is empty.
          map.set(typeDefId, { methodDefId, mangled: null });
        }
      }
    }
    return map;
  }

  /**
   * Resolve a Finalizer::finalize C symbol for a Drop of `placeTypeId`
   * (Master Plan §15.4 / §17.9 / §19).
   *
   * @param methodDefId - The finalize method DefId.
   * @param placeTypeId - Concrete type of the place being dropped.
   * @returns Mangled §19 symbol, or `NotFound` if unresolved.
   */
  private resolveFinalizerName(methodDefId: DefId, placeTypeId: TypeId): LookupResult<string> {
    const placeRepr: TypeRepr = this.interner.resolve(this.stripTypeWrappers(placeTypeId));
    const placeHasTypeArgs: boolean =
      ((placeRepr.kind === "Struct" ||
        placeRepr.kind === "Enum" ||
        placeRepr.kind === "Union" ||
        placeRepr.kind === "Opaque") &&
        placeRepr.args.length > 0) ||
      placeRepr.kind === "Task" ||
      placeRepr.kind === "Maybe" ||
      placeRepr.kind === "MutBypass";
    // Generic places must use MonoIr §19 symbols — never the unspecialized
    // template name (Master Plan §15.4 / §17.9 / §19).
    if (placeHasTypeArgs) {
      return this.resolveMonoCalleeName(methodDefId, [placeTypeId]);
    }
    const sig: Signature = this.checker.signatureOf(methodDefId);
    if (sig.genericParams.length > 0) {
      return this.resolveMonoCalleeName(methodDefId, [placeTypeId]);
    }
    const modulePath: string = this.namespaceOf(methodDefId) ?? "_";
    return ok<string, NotFound>(this.mangleFunctionName(methodDefId, modulePath, "finalize"));
  }

  /**
   * Build the `defIdToNamespace` index by walking every resolved
   * module's `topLevelDefIds`.
   *
   * Each top-level DefId is mapped to its module's `namespace` path
   * (e.g. `"core.meta.ast"`). This is the canonical module path used
   * by `mangleName` for prototype emission in `aster_workspace.h`, so
   * the call-site emission in {@link CExprLowering.lowerCall} must use
   * the same path to produce a matching mangled name.
   */
  private buildDefIdNamespaceIndex(): void {
    for (const [mid, resolved] of this.resolvedModules) {
      const midBranded: ModuleId = makeModuleId(mid);
      for (const defId of resolved.topLevelDefIds) {
        this.defIdToNamespace.set(defId, resolved.namespace);
        if (!this.defIdToOwningModuleId.has(defId)) {
          this.defIdToOwningModuleId.set(defId, midBranded);
        }
      }
      for (const defId of resolved.extendStaticMethodDecls.keys()) {
        this.defIdToNamespace.set(defId, resolved.namespace);
        if (!this.defIdToOwningModuleId.has(defId)) {
          this.defIdToOwningModuleId.set(defId, midBranded);
        }
      }
      for (const defId of resolved.extendInstanceMethodDecls.keys()) {
        this.defIdToNamespace.set(defId, resolved.namespace);
        if (!this.defIdToOwningModuleId.has(defId)) {
          this.defIdToOwningModuleId.set(defId, midBranded);
        }
      }
    }
  }

  /**
   * Look up the canonical module namespace for a given DefId.
   *
   * @param defId - The DefId (any top-level entity: function, struct,
   *                enum, union, interface, etc.).
   * @returns The module namespace path, or `undefined` if the DefId is
   *          not registered in any resolved module.
   */
  public namespaceOf(defId: DefId): string | undefined {
    return this.defIdToNamespace.get(defId);
  }

  /**
   * Mangle a function's C symbol name, qualifying it with the type
   * name when the function is an `extend`-block method (either a
   * static method or an instance method).
   *
   * Top-level functions are mangled as `_aster_<module>__<name>` (per
   * {@link mangleName}). Extend-block methods (e.g.
   * `extend FormatOptions { fun default() }` or
   * `extend DummyHeader { fun is_corrupt(self) }`) are mangled as
   * `_aster_<module>__<TypeName>__<method>` so that multiple types
   * each defining a method of the same name (e.g.
   * `extend Field { fun name(self) }` and
   * `extend TypeNode { fun name(self) }`) produce distinct C symbols.
   *
   * @param defId      - The function's DefId.
   * @param modulePath - The module's namespace path.
   * @param itemName   - The function's source-level name.
   * @returns The mangled C identifier.
   */
  /**
   * Index specialized `monomorphize(DefId, Substs)` results from every
   * module monomorphizer (Master Plan §15.4 / §16 MonoIr input).
   */
  private indexMonomorphizations(): void {
    this.monoBySourceDefId.clear();
    this.specializedMonoResults.length = 0;
    for (const mono of this.monomorphizers.values()) {
      for (const result of mono.allResults) {
        if (!Monomorphizer.isSpecialized(result.substs)) {
          continue;
        }
        if (result.mir.body === null) {
          continue;
        }
        if (this.specializedHasPoison(result)) {
          continue;
        }
        this.specializedMonoResults.push(result);
        const key: number = result.sourceDefId;
        const bucket: MonoResult[] | undefined = this.monoBySourceDefId.get(key);
        if (bucket !== undefined) {
          bucket.push(result);
        } else {
          this.monoBySourceDefId.set(key, [result]);
        }
      }
    }
  }

  /**
   * Index a specialization produced while lowering a `Call` so remaining
   * sites and the MonoIr emission fixed-point see the same MonoIr
   * (Master Plan §15.4). The Driver `monomorphize` query remains the
   * memo table; this only mirrors `Monomorphizer.specialize` into the
   * codegen index.
   *
   * @param result - Specialized MonoIr.
   */
  private recordSpecializedMono(result: MonoResult): void {
    if (!Monomorphizer.isSpecialized(result.substs) || result.mir.body === null) {
      return;
    }
    if (this.specializedHasPoison(result)) {
      return;
    }
    for (const existing of this.specializedMonoResults) {
      if (existing.key === result.key) {
        return;
      }
    }
    this.specializedMonoResults.push(result);
    const key: number = result.sourceDefId;
    const bucket: MonoResult[] | undefined = this.monoBySourceDefId.get(key);
    if (bucket !== undefined) {
      bucket.push(result);
    } else {
      this.monoBySourceDefId.set(key, [result]);
    }
  }

  /**
   * Mangle a monomorphized function per Master Plan §19:
   * `_aster_<module>__<item>[__<type_args>][__W<witness>]`.
   *
   * @param mono - Specialized MonoResult.
   * @returns Mangled C symbol.
   */
  private mangleMonoFunctionName(mono: MonoResult): string {
    const entry: SymbolEntry | undefined = this.defTable.lookup(mono.sourceDefId);
    const itemName: string = entry !== undefined ? entry.name : "anon";
    const modulePath: string = this.namespaceOf(mono.sourceDefId) ?? "_";
    // Reuse qualification rules from mangleFunctionName by deriving the
    // base mangled name and then rebuilding with type-arg / witness
    // suffixes via mangleName.
    const baseMangled: string = this.mangleFunctionName(mono.sourceDefId, modulePath, itemName);
    void baseMangled;
    let qualifiedItem: string = itemName;
    for (const [, resolved] of this.resolvedModules) {
      const interfaceQualifier: string | undefined = resolved.conformanceMethodToInterface.get(
        mono.sourceDefId,
      );
      if (interfaceQualifier !== undefined) {
        const typeDefId: DefId | undefined = resolved.extendInstanceMethodToType.get(
          mono.sourceDefId,
        );
        const typeEntry: SymbolEntry | undefined =
          typeDefId !== undefined ? this.defTable.lookup(typeDefId) : undefined;
        const typeName: string = typeEntry !== undefined ? typeEntry.name : "Type";
        // Composed-symbol discipline (see mangleFunctionName): each
        // user-identifier component is escaped individually BEFORE the
        // `__` join, and the joined text is fed through the raw-item
        // mangler so the join separators survive verbatim.
        qualifiedItem = `${escapeUnderscoreRuns(sanitizeSegment(typeName))}__${escapeUnderscoreRuns(sanitizeSegment(itemName))}__${escapeUnderscoreRuns(sanitizeSegment(interfaceQualifier))}`;
        break;
      }
      const staticTypeDefId: DefId | undefined = resolved.extendMethodToType.get(mono.sourceDefId);
      const instanceTypeDefId: DefId | undefined = resolved.extendInstanceMethodToType.get(
        mono.sourceDefId,
      );
      const typeDefId: DefId | undefined = instanceTypeDefId ?? staticTypeDefId;
      if (typeDefId !== undefined) {
        const typeEntry: SymbolEntry | undefined = this.defTable.lookup(typeDefId);
        if (typeEntry !== undefined) {
          qualifiedItem = `${escapeUnderscoreRuns(sanitizeSegment(typeEntry.name))}__${escapeUnderscoreRuns(sanitizeSegment(itemName))}`;
          break;
        }
      }
    }
    const fingerprints: string[] = [];
    const sig: Signature = this.checker.signatureOf(mono.sourceDefId);
    const fingerprintKeys: DefId[] = [...sig.genericParams];
    // Include type-arg bindings that live on the extended type's params
    // (inherited by conform/extend methods) even when they are absent
    // from the method's own `genericParams` list.
    for (const key of mono.substs.types.keys()) {
      const defKey: DefId = key as DefId;
      if (!fingerprintKeys.includes(defKey)) {
        fingerprintKeys.push(defKey);
      }
    }
    fingerprintKeys.sort((a, b) => (a as number) - (b as number));
    // §19 type_args are the CONCRETE generic arguments of the
    // specialization, one fingerprint per LOGICAL parameter. The same
    // logical parameter can arrive under TWO session DefIds: the
    // conformance method's own generic (bound by parameter unification)
    // and the extended target's generic (bound by the extend-target /
    // intrinsic-arg path — e.g. Task's builtin T at a warm drop site).
    // Fingerprinting both double-counts and mangles a DIFFERENT symbol
    // than the LSWR/witness path (which binds only the method's own T),
    // so warm consumers re-specialize instances the reused dependency .o
    // already defines (observed as `__I64` vs `__I64_I64` for
    // Task[I64]::finalize). Therefore: the callee's
    // OWN generic params fingerprint first and mark their values
    // covered; inherited bindings are fingerprinted only when their
    // value is not already covered. Distinct own params binding equal
    // values (Foo[I64, I64]) never collapse — coverage only suppresses
    // the own/inherited double view.
    const coveredValues: Set<TypeId> = new Set();
    const pushFingerprint = (tid: TypeId): void => {
      // §19 uniqueness: a fingerprint may embed a user type's source name;
      // escape it so a `__`-run inside that name cannot forge a separator
      // inside the joined type-args segment.
      fingerprints.push(escapeUnderscoreRuns(this.typeArgFingerprint(tid)));
      coveredValues.add(tid);
    };
    for (const key of fingerprintKeys) {
      if (!sig.genericParams.includes(key)) {
        continue;
      }
      const tid: TypeId | undefined = mono.substs.types.get(key);
      if (tid === undefined) {
        continue;
      }
      // Skip Self bindings that are just the nominal type constructor —
      // §19 type_args are the concrete generic arguments (e.g. `i32`).
      // Self itself is NEVER a type argument: when the receiver carries
      // generics its args ARE the generic arguments (pushed + covered so
      // the inherited view of the same parameter is suppressed); an
      // arg-less or non-nominal receiver contributes no fingerprint.
      const entry: SymbolEntry | undefined = this.defTable.lookup(key);
      if (entry !== undefined && entry.name === "Self") {
        const selfRepr: TypeRepr = this.interner.resolve(tid);
        if (
          (selfRepr.kind === "Struct" ||
            selfRepr.kind === "Enum" ||
            selfRepr.kind === "Union" ||
            selfRepr.kind === "Opaque") &&
          selfRepr.args.length > 0
        ) {
          for (const arg of selfRepr.args) {
            pushFingerprint(arg);
          }
        }
        continue;
      }
      pushFingerprint(tid);
    }
    for (const key of fingerprintKeys) {
      if (sig.genericParams.includes(key)) {
        continue;
      }
      const tid: TypeId | undefined = mono.substs.types.get(key);
      if (tid === undefined) {
        continue;
      }
      if (coveredValues.has(tid)) {
        // Same logical parameter already fingerprinted through the
        // method's own generic — the inherited view adds nothing.
        continue;
      }
      pushFingerprint(tid);
    }
    const constKeys: number[] = Array.from(mono.substs.consts.keys()).sort(
      (a: number, b: number): number => a - b,
    );
    for (const key of constKeys) {
      const constant = mono.substs.consts.get(key);
      if (constant !== undefined) {
        fingerprints.push(escapeUnderscoreRuns(fingerprintConstant(constant)));
      }
    }
    let witnessShort: string | null = null;
    if (mono.stamp !== null) {
      const hex: string = mono.stamp.startsWith("0x") ? mono.stamp.slice(2) : mono.stamp;
      witnessShort = truncateWitnessShort(hex);
    } else if (mono.substs.witnesses.size > 0) {
      // §19 requires `__W<witness_uuid_short>` on stamped specializations.
      // Prefer the WitnessStamp when present; otherwise derive from the
      // first witness id carried in Substs (Master Plan §15.2 / §19).
      const firstWitness: string = Array.from(mono.substs.witnesses.values())[0]!;
      const hex: string = firstWitness.startsWith("0x")
        ? firstWitness.slice(2)
        : firstWitness.replace(/[^0-9a-fA-F]/g, "");
      if (hex.length > 0) {
        witnessShort = truncateWitnessShort(hex.padEnd(8, "0"));
      }
    }
    return mangleNameRawItem({
      modulePath,
      itemName: qualifiedItem,
      typeArgFingerprints: fingerprints,
      witnessShort,
    });
  }

  /**
   * Canonical type-argument fingerprint for §19 mangling.
   *
   * Delegates to {@link CTypeLayout.typeArgFingerprint} so the
   * fingerprint scheme is identical across type names and function
   * names (§19 mandates a single scheme). The previous inline
   * implementation only returned the outer source name for nominal
   * types, which caused name collisions between instantiations
   * like `Vec[F32]` and `Vec[F64]`; the shared recursive
   * implementation eliminates that defect.
   *
   * @param typeId - Concrete type argument.
   * @returns Fingerprint segment.
   */
  private typeArgFingerprint(typeId: TypeId): string {
    return this.layout.typeArgFingerprint(typeId);
  }

  /**
   * Resolve a specialized MonoIr symbol for a generic call site.
   * Demands `monomorphize(DefId, Substs)` when no cached specialization
   * matches (Master Plan §15.4 / §16 / §19).
   *
   * @param calleeDefId - Generic callee DefId.
   * @param argTypeIds  - Concrete argument TypeIds (receiver first).
   * @returns Mangled mono symbol, or `NotFound` if no specialization
   *          could be derived.
   */
  private resolveMonoCalleeName(
    calleeDefId: DefId,
    argTypeIds: readonly TypeId[],
    resultTypeId?: TypeId,
    calleeFnType?: TypeId,
  ): LookupResult<string> {
    const matched: LookupResult<MonoResult> = this.findMatchingMono(
      calleeDefId,
      argTypeIds,
      resultTypeId,
      calleeFnType,
    );
    if (matched.ok) {
      return ok<string, NotFound>(this.mangleMonoFunctionName(matched.value));
    }
    // Demand-driven monomorphization (§15.4): infer Substs and specialize.
    const mono: LookupResult<Monomorphizer> = this.monomorphizerForDef(calleeDefId);
    if (!mono.ok) {
      return notFound<string>();
    }
    const substs = mono.value.inferSubstsFromArgTypes(
      calleeDefId,
      argTypeIds,
      undefined,
      resultTypeId,
      calleeFnType,
    );
    if (!Monomorphizer.isSpecialized(substs) || this.substsContainError(substs)) {
      return notFound<string>();
    }
    const specialized: MonoResult = mono.value.specialize(calleeDefId, substs);
    if (this.specializedHasPoison(specialized)) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(calleeDefId);
      const name: string = entry !== undefined ? entry.name : "?";
      this.reportIce(
        "F0906",
        `monomorphize(${name}, DefId ${calleeDefId as number}) produced Error types` +
          (specialized.mir.body !== null
            ? ` sites=[${this.describeMirErrorSites(specialized.mir.body)}]`
            : ""),
      );
      return notFound<string>();
    }
    this.recordSpecializedMono(specialized);
    if (specialized.mir.body === null) {
      return notFound<string>();
    }
    return ok<string, NotFound>(this.mangleMonoFunctionName(specialized));
  }

  /**
   * Resolve an interface-method call on a concrete receiver to the
   * concrete conform method's mangled C symbol.
   *
   * Per Master Plan §15.4, when Phase 9 has
   * fully resolved a call on a concrete, fully-monomorphized
   * receiver, the codegen must emit a direct call to the concrete
   * implementation — not a residual empty stub.
   *
   * The resolution walks the resolved modules' conformance tables
   * to find the concrete method DefId that implements the given
   * interface method for the receiver's concrete type, then mangles
   * its C symbol via {@link mangleFunctionName}.
   *
   * @param ifaceMethodDefId - The interface method's DefId.
   * @param ifaceDefId      - The interface's DefId.
   * @param recvTypeId      - The receiver's TypeId (may be Ref/Ptr wrapped).
   * @returns The mangled C symbol, or `NotFound` if no conformance
   *          is known.
   */
  private resolveConcreteMethodName(
    ifaceMethodDefId: DefId,
    ifaceDefId: DefId,
    recvTypeId: TypeId,
  ): LookupResult<ConcreteMethodImpl> {
    // Strip Ref/Ptr wrappers to recover the bare receiver type.
    const baseTypeId: TypeId = this.stripTypeWrappers(recvTypeId);
    const baseRepr: TypeRepr = this.interner.resolve(baseTypeId);
    // Resolve the concrete type's DefId. Nominal types (struct, enum,
    // union, opaque) carry defId directly. Primitive types (U32, I64,
    // etc.) have conformance methods registered under their builtin
    // DefId via NameBinder.collectConformMethods, so they must also
    // be resolved here — mirroring CfgBuilder.typeDefIdOfRepr().
    let concreteDefId: number;
    if (baseRepr.kind === "Primitive") {
      // An unregistered primitive (invariant violation — the
      // builtin table covers the closed PrimitiveType union) fails
      // closed instead of silently resolving against Bool's DefId.
      const primDefId: DefId | null = builtinDefIdForPrim(baseRepr.prim);
      if (primDefId === null) {
        return notFound<ConcreteMethodImpl>();
      }
      concreteDefId = primDefId;
    } else if (
      baseRepr.kind === "Struct" ||
      baseRepr.kind === "Enum" ||
      baseRepr.kind === "Union" ||
      baseRepr.kind === "Opaque"
    ) {
      concreteDefId = baseRepr.defId;
    } else {
      return notFound<ConcreteMethodImpl>();
    }
    // Recover the interface method's source-level name.
    const ifaceMethodEntry: SymbolEntry | undefined = this.defTable.lookup(ifaceMethodDefId);
    if (ifaceMethodEntry === undefined) {
      return notFound<ConcreteMethodImpl>();
    }
    const methodName: string = ifaceMethodEntry.name;
    // Search every resolved module's extendInstanceMethods for the
    // concrete method implementing this interface method.
    const keyWithIface: string = `${concreteDefId}::${ifaceDefId as number}::${methodName}`;
    const keyWithoutIface: string = `${concreteDefId}::${methodName}`;
    for (const resolved of this.resolvedModules.values()) {
      const concreteMethodDefId: DefId | undefined =
        resolved.extendInstanceMethods.get(keyWithIface) ??
        resolved.extendInstanceMethods.get(keyWithoutIface);
      if (concreteMethodDefId === undefined) {
        continue;
      }
      // Verify the method is an instance of the expected interface
      // (the conformanceMethodToInterface map records the interface
      // qualifier for conformance methods).
      const qualifier: string | undefined =
        resolved.conformanceMethodToInterface.get(concreteMethodDefId);
      if (qualifier !== undefined) {
        const ifaceEntry: SymbolEntry | undefined = this.defTable.lookup(ifaceDefId);
        if (ifaceEntry !== undefined && qualifier !== ifaceEntry.name) {
          continue;
        }
      }
      const modulePath: string =
        this.namespaceOf(concreteMethodDefId) ?? this.modulePathOfFallback(concreteMethodDefId);
      // Surface the concrete method's
      // `@intrinsic` token so the call site intercepts intrinsic
      // witness methods (no C body) instead of naming a symbol no TU
      // defines.
      const concreteSig: Signature = this.checker.signatureOf(concreteMethodDefId);
      const intrinsicAttr = concreteSig.attributes.find(
        (a) => a.name === "intrinsic" && a.args.length > 0,
      );
      const intrinsicName: string | undefined =
        intrinsicAttr !== undefined && intrinsicAttr.args[0]!.kind === "StringLit"
          ? (intrinsicAttr.args[0] as { readonly kind: "StringLit"; readonly value: string }).value
          : undefined;
      return ok<ConcreteMethodImpl, NotFound>({
        cName: this.mangleFunctionName(concreteMethodDefId, modulePath, methodName),
        defId: concreteMethodDefId,
        intrinsicName,
      });
    }
    return notFound<ConcreteMethodImpl>();
  }

  /**
   * Module-path fallback when {@link namespaceOf} returns undefined.
   *
   * @param defId - The DefId whose module path to recover.
   * @returns A best-effort module path string.
   */
  private modulePathOfFallback(defId: DefId): string {
    const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
    if (entry === undefined || entry.parentModule === null) {
      return "_anon";
    }
    const parent: SymbolEntry | undefined = this.defTable.lookup(entry.parentModule);
    return parent !== undefined ? parent.name : "_anon";
  }

  /**
   * Find a cached MonoResult matching the call-site argument types.
   *
   * @param calleeDefId  - Generic callee.
   * @param argTypeIds   - Argument types.
   * @param resultTypeId - Optional call destination type.
   * @returns Matching result, or `NotFound` if none in the cache.
   */
  private findMatchingMono(
    calleeDefId: DefId,
    argTypeIds: readonly TypeId[],
    resultTypeId?: TypeId,
    calleeFnType?: TypeId,
  ): LookupResult<MonoResult> {
    const candidates: MonoResult[] | undefined = this.monoBySourceDefId.get(calleeDefId);
    if (candidates === undefined || candidates.length === 0) {
      return notFound<MonoResult>();
    }
    const usable: MonoResult[] = [];
    for (const c of candidates) {
      if (!this.specializedHasPoison(c)) {
        usable.push(c);
      }
    }
    if (usable.length === 0) {
      return notFound<MonoResult>();
    }
    const sig: Signature = this.checker.signatureOf(calleeDefId);
    // Prefer exact Self / positional generic-param match via inferred substs.
    const mono: LookupResult<Monomorphizer> = this.monomorphizerForDef(calleeDefId);
    if (mono.ok) {
      const want: ReturnType<Monomorphizer["inferSubstsFromArgTypes"]> =
        mono.value.inferSubstsFromArgTypes(
          calleeDefId,
          argTypeIds,
          undefined,
          resultTypeId,
          calleeFnType,
        );
      for (const c of usable) {
        if (this.substsMatch(c.substs, want, sig.genericParams)) {
          return ok<MonoResult, NotFound>(c);
        }
      }
    }
    let selfGp: number | undefined = undefined;
    for (const gp of sig.genericParams) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(gp);
      if (entry !== undefined && entry.name === "Self") {
        selfGp = gp;
        break;
      }
    }
    if (selfGp !== undefined && argTypeIds.length > 0) {
      const wantSelf: TypeId = this.stripTypeWrappers(argTypeIds[0]!);
      for (const c of usable) {
        const got: TypeId | undefined = c.substs.types.get(selfGp);
        if (got !== undefined && this.typesStructurallyEqual(got, wantSelf)) {
          return ok<MonoResult, NotFound>(c);
        }
      }
    }
    if (usable.length === 1 && Monomorphizer.isSpecialized(usable[0]!.substs)) {
      const only: MonoResult = usable[0]!;
      if (mono.ok) {
        const want: ReturnType<Monomorphizer["inferSubstsFromArgTypes"]> =
          mono.value.inferSubstsFromArgTypes(
            calleeDefId,
            argTypeIds,
            undefined,
            resultTypeId,
            calleeFnType,
          );
        if (
          Monomorphizer.isSpecialized(want) &&
          !this.substsContainError(want) &&
          !this.substsMatch(only.substs, want, sig.genericParams)
        ) {
          return notFound<MonoResult>();
        }
      }
      return ok<MonoResult, NotFound>(only);
    }
    return notFound<MonoResult>();
  }

  /**
   * Whether two Substs agree on every generic param binding.
   *
   * Conform/extend methods often have an empty `genericParams` list
   * while `T` lives on the extended type (`Task[T]::finalize`). Matching
   * only the method params would treat `Task[U32]` and `Task[U64]` as
   * the same specialization (Master Plan §15.4 / §19).
   *
   * @param a      - Candidate substs.
   * @param b      - Wanted substs.
   * @param params - Generic param DefIds from the callee signature.
   * @returns `true` when all bound params match structurally.
   */
  private substsMatch(a: Substs, b: Substs, params: readonly DefId[]): boolean {
    const keys: DefId[] = [...params];
    const addKey = (k: DefId): void => {
      if (!keys.includes(k)) {
        keys.push(k);
      }
    };
    for (const k of a.types.keys()) {
      addKey(k as DefId);
    }
    for (const k of b.types.keys()) {
      addKey(k as DefId);
    }
    for (const k of a.consts.keys()) {
      addKey(k as DefId);
    }
    for (const k of b.consts.keys()) {
      addKey(k as DefId);
    }
    for (const gp of keys) {
      const ac = a.consts.get(gp);
      const bc = b.consts.get(gp);
      if (ac !== undefined || bc !== undefined) {
        if (ac === undefined || bc === undefined) {
          return false;
        }
        if (fingerprintConstant(ac) !== fingerprintConstant(bc)) {
          return false;
        }
        continue;
      }
      const av: TypeId | undefined = a.types.get(gp);
      const bv: TypeId | undefined = b.types.get(gp);
      if (av === undefined && bv === undefined) {
        continue;
      }
      if (av === undefined || bv === undefined) {
        return false;
      }
      if (!this.typesStructurallyEqual(av, bv)) {
        return false;
      }
    }
    return true;
  }

  /**
   * Whether any type substitution is a poisoned `{ kind: "Error" }`
   * TypeId. Specializing with Error bindings is `F0906` (Master Plan §17).
   *
   * @param substs - Substitution map.
   * @returns `true` when a binding resolves to Error.
   */
  private substsContainError(substs: Substs): boolean {
    for (const tid of substs.types.values()) {
      if (this.interner.resolve(tid).kind === "Error") {
        return true;
      }
    }
    return false;
  }

  /**
   * Whether a specialization is poisoned: Error substs or Error-typed
   * MIR locals. Such MonoIr is not a C symbol; emitting it is `F0906`.
   *
   * @param mono - Specialized result.
   * @returns `true` when the specialization carries Error types.
   */
  private specializedHasPoison(mono: MonoResult): boolean {
    if (this.substsContainError(mono.substs)) {
      return true;
    }
    if (mono.mir.body === null) {
      return false;
    }
    return this.mirBodyHasError(mono.mir.body);
  }

  /**
   * Whether a MIR body contains an Error-typed local, Aggregate type,
   * or Constant operand (Master Plan §17).
   *
   * @param body - MIR body.
   * @returns `true` when Error types are present.
   */
  private mirBodyHasError(body: MirBody): boolean {
    for (const local of body.locals) {
      if (this.interner.resolve(local.type).kind === "Error") {
        return true;
      }
    }
    let found: boolean = false;
    const checkOp = (op: Operand): void => {
      if (found) {
        return;
      }
      if (op.kind === "Const") {
        const val = op.value;
        if (
          (val.kind === "Int" ||
            val.kind === "Float" ||
            val.kind === "Null" ||
            val.kind === "GlobalRef") &&
          this.interner.resolve(val.type).kind === "Error"
        ) {
          found = true;
        }
        return;
      }
      const local: LocalDecl | undefined = body.locals[op.place.local];
      if (local !== undefined && this.interner.resolve(local.type).kind === "Error") {
        found = true;
      }
    };
    for (const block of body.blocks) {
      for (const instr of block.instructions) {
        this.walkInstrForGlobalRef(instr, checkOp);
        if (found) {
          return true;
        }
      }
    }
    return false;
  }

  /**
   * Human-readable Error sites in a MIR body for F0906 diagnostics.
   *
   * @param body - MIR body.
   * @returns Comma-separated site list.
   */
  private describeMirErrorSites(body: MirBody): string {
    const sites: string[] = [];
    for (const local of body.locals) {
      if (this.interner.resolve(local.type).kind === "Error") {
        sites.push(`local_l${local.id}`);
      }
    }
    const checkOp = (op: Operand, where: string): void => {
      if (op.kind === "Const") {
        const val = op.value;
        if (
          (val.kind === "Int" ||
            val.kind === "Float" ||
            val.kind === "Null" ||
            val.kind === "GlobalRef") &&
          this.interner.resolve(val.type).kind === "Error"
        ) {
          sites.push(`${where}:${val.kind}`);
        }
      }
    };
    for (const block of body.blocks) {
      for (const instr of block.instructions) {
        if (instr.kind === "Assign" && instr.rvalue.kind === "Aggregate") {
          if (this.interner.resolve(instr.rvalue.ty).kind === "Error") {
            sites.push(`agg_ty_b${block.id as number}`);
          }
          for (const f of instr.rvalue.fields) {
            checkOp(f, `agg_field_b${block.id as number}`);
          }
        }
        this.walkInstrForGlobalRef(instr, (op: Operand) => {
          checkOp(op, instr.kind);
        });
      }
    }
    return sites.join(",");
  }

  /**
   * Select a Monomorphizer that can specialize `defId` (prefer the
   * def's home module; fall back to any registered monomorphizer).
   *
   * @param defId - Callee DefId.
   * @returns A monomorphizer, or `NotFound` if none is registered.
   */
  private monomorphizerForDef(defId: DefId): LookupResult<Monomorphizer> {
    const ns: string | undefined = this.namespaceOf(defId);
    if (ns !== undefined) {
      for (const [mid, mono] of this.monomorphizers) {
        const resolved: ResolvedModule | undefined = this.resolvedModules.get(mid);
        if (resolved !== undefined && resolved.namespace === ns) {
          return ok<Monomorphizer, NotFound>(mono);
        }
      }
    }
    for (const mono of this.monomorphizers.values()) {
      return ok<Monomorphizer, NotFound>(mono);
    }
    return notFound<Monomorphizer>();
  }

  /**
   * Wire function-item trampoline registration onto an expression
   * lowering (Master Plan §17.7).
   *
   * @param expr - Expression lowering for the current body.
   */
  private wireFunctionItemTrampolines(expr: CExprLowering): void {
    expr.setFunctionItemTrampolineRegistrar(
      (
        targetFunctionName: string,
        returnTypeName: string,
        paramTypeNames: readonly string[],
        returnsVoid: boolean,
      ): string =>
        this.closureLowering.registerTrampoline(
          targetFunctionName,
          returnTypeName,
          paramTypeNames,
          returnsVoid,
        ),
    );
    expr.setConstLiteralResolver((defId: DefId): string | null =>
      this.constLiteralForGlobalRef(defId),
    );
  }

  /**
   * C literal for a `const` GlobalRef when CTFE produced an integer or
   * boolean (Master Plan §17.18).
   *
   * `static` items keep their symbols: their address is observable.
   * A missing or non-scalar value returns `null` so the use site emits
   * the mangled symbol instead.
   *
   * @param defId - The referenced item.
   * @returns A C literal, or `null`.
   */
  private constLiteralForGlobalRef(defId: DefId): string | null {
    const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
    if (entry === undefined || entry.kind !== "constant") {
      const noLiteral: string | null = null;
      return noLiteral;
    }
    const metaValue: MetaValue | undefined = this.constValues.get(defId);
    if (metaValue === undefined || (metaValue.kind !== "Int" && metaValue.kind !== "Bool")) {
      const noLiteral: string | null = null;
      return noLiteral;
    }
    const sig: Signature = this.checker.signatureOf(defId);
    const lowered: { readonly ok: boolean; readonly expr: string } = this.lowerMetaValueToCLiteral(
      metaValue,
      sig.selfType,
      defId,
      entry.name,
    );
    if (!lowered.ok) {
      const noLiteral: string | null = null;
      return noLiteral;
    }
    return lowered.expr;
  }

  /**
   * Strip Ref/Ptr/MutBypass wrappers from a TypeId.
   *
   * @param typeId - Possibly wrapped type.
   * @returns Inner TypeId.
   */
  private stripTypeWrappers(typeId: TypeId): TypeId {
    let cur: TypeId = typeId;
    let repr: TypeRepr = this.interner.resolve(cur);
    while (repr.kind === "Ref" || repr.kind === "Ptr" || repr.kind === "MutBypass") {
      cur = repr.inner;
      repr = this.interner.resolve(cur);
    }
    return cur;
  }

  /**
   * Structural equality for mono matching (DefId-based aggregates /
   * primitives).
   *
   * @param a - First TypeId.
   * @param b - Second TypeId.
   * @returns Whether they denote the same concrete type.
   */
  private typesStructurallyEqual(a: TypeId, b: TypeId): boolean {
    if (a === b) {
      return true;
    }
    const ra: TypeRepr = this.interner.resolve(this.stripTypeWrappers(a));
    const rb: TypeRepr = this.interner.resolve(this.stripTypeWrappers(b));
    if (ra.kind === "Primitive" && rb.kind === "Primitive") {
      return ra.prim === rb.prim;
    }
    if (
      (ra.kind === "Struct" || ra.kind === "Enum" || ra.kind === "Union" || ra.kind === "Opaque") &&
      (rb.kind === "Struct" || rb.kind === "Enum" || rb.kind === "Union" || rb.kind === "Opaque")
    ) {
      return ra.defId === rb.defId;
    }
    return false;
  }

  public mangleFunctionName(defId: DefId, modulePath: string, itemName: string): string {
    // For conformance methods, mangle with BOTH the target
    // type name AND the interface qualifier (e.g.
    // `_aster_std__Stdout__write__Writer`,
    // `_aster_core__Text__at__Subscript_Range`) to avoid C symbol
    // collisions when a type conforms to multiple interfaces with
    // same-named methods. The interface qualifier includes generic args
    // (e.g. "Subscript_Range" vs "Subscript_RangeInclusive").
    for (const [, resolved] of this.resolvedModules) {
      const interfaceQualifier: string | undefined =
        resolved.conformanceMethodToInterface.get(defId);
      if (interfaceQualifier !== undefined) {
        const typeDefId: DefId | undefined = resolved.extendInstanceMethodToType.get(defId);
        const typeEntry: SymbolEntry | undefined =
          typeDefId !== undefined ? this.defTable.lookup(typeDefId) : undefined;
        const typeName: string = typeEntry !== undefined ? typeEntry.name : "Type";
        // Composed-symbol discipline (§19 uniqueness): each USER-IDENTIFIER
        // component is escaped INDIVIDUALLY and only then joined with the
        // `__` separator, so two different (type, method, qualifier)
        // triples can never compose the same item text (e.g. type
        // `Text__at` + method `mut` vs type `Text` + method `at__mut`).
        // The joined text is fed through the raw-item mangler so the join
        // separators and per-component escapes survive verbatim.
        const qualifiedItemName: string = `${escapeUnderscoreRuns(sanitizeSegment(typeName))}__${escapeUnderscoreRuns(sanitizeSegment(itemName))}__${escapeUnderscoreRuns(sanitizeSegment(interfaceQualifier))}`;
        return mangleNameRawItem({
          modulePath,
          itemName: qualifiedItemName,
          typeArgFingerprints: [],
          witnessShort: null,
        });
      }
    }
    // Look up the extend-block method's target type DefId. Both
    // static methods (`extendMethodToType`) and instance methods
    // (`extendInstanceMethodToType`) are checked. The reverse maps
    // are stored on the ResolvedModule; we search every module's
    // maps (the DefId is globally unique, so at most one module
    // will have an entry for each).
    for (const [, resolved] of this.resolvedModules) {
      const staticTypeDefId: DefId | undefined = resolved.extendMethodToType.get(defId);
      const instanceTypeDefId: DefId | undefined = resolved.extendInstanceMethodToType.get(defId);
      const typeDefId: DefId | undefined = instanceTypeDefId ?? staticTypeDefId;
      if (typeDefId !== undefined) {
        const typeEntry: SymbolEntry | undefined = this.defTable.lookup(typeDefId);
        if (typeEntry !== undefined) {
          // Extend-method overload discriminator. core extends Text
          // with both `at(Range)` and `at(RangeInclusive)`; if both
          // instantiations are referenced in one build their extern
          // declarations share the workspace header, so the C symbol
          // must encode the parameter types. When no sibling extend
          // method on the same target type shares the source name the
          // fingerprint is empty and the symbol keeps its pre-existing
          // spelling.
          const overloadFingerprint: string = this.extendMethodOverloadFingerprint(
            defId,
            typeDefId,
            itemName,
          );
          // Same composed-symbol discipline as the conformance path: the
          // type and method identifiers are escaped individually BEFORE
          // the `__` join (two different (type, method) pairs can never
          // compose the same text), and the overload fingerprint's own
          // type-name components are escaped individually (inside
          // extendMethodOverloadFingerprint) so a user type named with a
          // `__` run cannot forge a separator inside the fingerprint. The
          // joined text goes through the raw-item mangler.
          const qualifiedItemName: string = `${escapeUnderscoreRuns(sanitizeSegment(typeEntry.name))}__${escapeUnderscoreRuns(sanitizeSegment(itemName))}${overloadFingerprint}`;
          return mangleNameRawItem({
            modulePath,
            itemName: qualifiedItemName,
            typeArgFingerprints: [],
            witnessShort: null,
          });
        }
      }
    }
    return mangleName({
      modulePath,
      itemName,
      typeArgFingerprints: [],
      witnessShort: null,
    });
  }

  /**
   * The overload discriminator for an extend-block method's C symbol.
   *
   * Returns the empty string when no sibling extend method on the same
   * target type shares the source name (the overwhelmingly common
   * case), and a `__`-joined parameter-type fingerprint when it does —
   * deterministically derived from the method's declared parameter
   * types, so both the definition, every call site, and the workspace
   * header's extern declaration converge on the same symbol.
   *
   * @param defId     - The extend method's DefId.
   * @param typeDefId - The extended type's DefId.
   * @param sourceName- The method's source name.
   * @returns `""` or the `__fingerprint` suffix.
   */
  private extendMethodOverloadFingerprint(
    defId: DefId,
    typeDefId: DefId,
    sourceName: string,
  ): string {
    // Sibling detection keyed by method DefId: the static and instance
    // registration maps may both carry the same method, so counting map
    // entries would misclassify a uniquely-named method as overloaded.
    const sameNameSiblings: Set<number> = new Set<number>();
    for (const [, resolved] of this.resolvedModules) {
      for (const [methodDefId, targetTypeId] of resolved.extendInstanceMethodToType) {
        if (targetTypeId !== typeDefId) {
          continue;
        }
        const entry: SymbolEntry | undefined = this.defTable.lookup(methodDefId as DefId);
        if (entry !== undefined && entry.name === sourceName) {
          sameNameSiblings.add(methodDefId);
        }
      }
      for (const [methodDefId, targetTypeId] of resolved.extendMethodToType) {
        if (targetTypeId !== typeDefId) {
          continue;
        }
        const entry: SymbolEntry | undefined = this.defTable.lookup(methodDefId as DefId);
        if (entry !== undefined && entry.name === sourceName) {
          sameNameSiblings.add(methodDefId);
        }
      }
    }
    if (sameNameSiblings.size <= 1) {
      return "";
    }
    const sig: Signature = this.checker.signatureOf(defId);
    const parts: string[] = sig.params.map((p) =>
      escapeUnderscoreRuns(this.typeReprMangleFingerprint(p.ty, 0)),
    );
    return `__${parts.join("_")}`;
  }

  /**
   * A deterministic, C-identifier-safe fingerprint of a TypeRepr for
   * overload discriminators. Two extend methods that differ in their
   * parameter types must produce different fingerprints; identical
   * parameter types produce identical fingerprints.
   *
   * @param repr  - The type to fingerprint.
   * @param depth - Recursion depth guard (types are finite; the cap is
   *                defensive).
   * @returns The fingerprint fragment.
   */
  private typeReprMangleFingerprint(repr: TypeRepr, depth: number): string {
    if (depth > 12) {
      return "Deep";
    }
    switch (repr.kind) {
      case "Primitive":
        return sanitizeCIdent(repr.prim);
      case "Struct":
      case "Enum":
      case "Union":
      case "Opaque": {
        const entry: SymbolEntry | undefined = this.defTable.lookup(repr.defId);
        return entry !== undefined ? sanitizeCIdent(entry.name) : `D${repr.defId as number}`;
      }
      case "Ref":
        return `ref${repr.mutable ? "Mut" : ""}${this.typeReprMangleFingerprint(this.interner.resolve(repr.inner), depth + 1)}`;
      case "Ptr":
        return `ptr${this.typeReprMangleFingerprint(this.interner.resolve(repr.inner), depth + 1)}`;
      case "MutBypass":
        return `bypass${this.typeReprMangleFingerprint(this.interner.resolve(repr.inner), depth + 1)}`;
      case "Tuple":
        return `tuple${repr.elems.length}`;
      case "Array":
        return `arr${repr.length}_${this.typeReprMangleFingerprint(this.interner.resolve(repr.elem), depth + 1)}`;
      case "Span":
        return `span${this.typeReprMangleFingerprint(this.interner.resolve(repr.elem), depth + 1)}`;
      case "Maybe":
        return `maybe${this.typeReprMangleFingerprint(this.interner.resolve(repr.inner), depth + 1)}`;
      case "Task":
        return `task${this.typeReprMangleFingerprint(this.interner.resolve(repr.result), depth + 1)}`;
      case "EnumVariant": {
        const enumEntry: SymbolEntry | undefined = this.defTable.lookup(repr.enumDefId);
        return `variant${enumEntry !== undefined ? sanitizeCIdent(enumEntry.name) : `D${repr.enumDefId as number}`}_${sanitizeCIdent(repr.variantName)}`;
      }
      case "Fn":
        return `fn${repr.params.length}`;
      case "TypeVar":
        return `T${repr.id}`;
      case "Never":
        return "Never";
      case "Void":
        return "Void";
      case "Error":
        return "Error";
      case "Sum":
        return `sum${repr.arms.length}`;
      case "Any":
        return "Any";
      case "StructRecord":
        return `record${repr.fields.size}`;
    }
  }

  /**
   * Run the full C codegen pipeline.
   *
   * Emits all C files for the workspace and returns the summary
   * statistics.
   *
   * @returns The codegen output summary.
   */
  public run(): CCodegenOutput {
    this.indexMonomorphizations();
    this.emitRuntimeHeaders();
    this.emitRuntimeDefinitionsC();
    this.collectVtableConformances();
    this.collectAmuBackedVtableConformances();
    this.markReusedPackageVtables();
    // Compute the runtime-reachable function closure BEFORE any
    // translation unit is emitted, so `shouldEmitRuntimeCFunction` can
    // withhold C bodies for `const fun`s that no runtime call site can
    // reach (Spec §6.4.1 dual execution requires the *capability*, not
    // unconditional emission; CTFE/meta uses interpret Section-5 MIR and
    // never need the C symbol).
    this.computeRuntimeReachableFunctions();
    this.emitSharedWorkspaceHeader();
    for (const pkg of this.workspaceDag.packages) {
      // Master Plan §18.5 item 5: a driver-validated reusable package's
      // translation units are the recorded artifacts on disk. No `.c` is
      // re-emitted here — its `.o` files feed the link (obj/bin) or its
      // verified `.c` files remain the deliverable (c). The artifact
      // entry is recorded with no fresh files so the manifest keeps
      // describing the reused state.
      if (this.reusedPackages.has(pkg.name)) {
        this.packageArtifacts.push({
          packageName: pkg.name,
          cFiles: [],
          monoSymbols: [],
          vtableSymbols: [],
        });
        continue;
      }
      for (const moduleId of pkg.moduleIds) {
        this.emitModuleTranslationUnit(moduleId, pkg);
      }
    }
    this.emitMainWrapperIfExecutable();
    this.sweepUnplacedSpecializations();
    if (this.aborted || this.engine.fatal) {
      this.discardEmittedTranslationUnits();
    }
    return {
      cFiles: this.cFiles,
      hFiles: this.hFiles,
      typedefCount: this.typedefCount,
      functionCount: this.functionCount,
      stringLiteralCount: this.stringLiteralCount,
      vtableCount: this.vtableCount,
      trampolineCount: this.trampolineCount,
      packageArtifacts: this.packageArtifacts,
    };
  }

  /**
   * Register vtable conformance pairs for AMU-backed (primed) modules.
   *
   * The source walker ({@link collectVtableConformances}) reads `Conform`
   * declarations from `rawModules`, which primed modules do not have —
   * their conformance pairs live in the replayed Section 4 environment
   * (`resolved.conformanceEnv`). Registering them here keeps the shared
   * workspace header's `extern const` vtable declarations and existential
   * coercion symbol lookups complete when a dependency package's
   * translation units come from reused artifacts (§18.5 item 5): the
   * definitions themselves live inside the reused `.o` files, and
   * {@link markReusedPackageVtables} suppresses fresh re-emission.
   */
  private collectAmuBackedVtableConformances(): void {
    for (const resolvedModule of this.resolvedModules.values()) {
      if (resolvedModule.rawModules.length !== 0) {
        continue;
      }
      // This module's package must OWN the witness's target for
      // the pair to be emitted here. An AMU-primed module's replayed Σ
      // also contains TRANSITIVELY MERGED witnesses whose home
      // is a dependency package — the dependency's own modules (primed or
      // source-resolved) register those. Attributing a merged copy to the
      // importing module emitted dependency-owned vtable instances into
      // the importer's TU, where the trampolines reference method symbols
      // only the true owner's TU defines.
      const modulePkgRes: LookupResult<string> = this.packageNameForModule(resolvedModule);
      const modulePkgName: string | undefined = modulePkgRes.ok ? modulePkgRes.value : undefined;
      for (const witness of resolvedModule.conformanceEnv.all) {
        const targetHomeRes: LookupResult<string> = this.packageNameForDefId(witness.targetType);
        const ifaceHomeRes: LookupResult<string> = this.packageNameForDefId(witness.interfaceType);
        const targetHome: string | undefined = targetHomeRes.ok ? targetHomeRes.value : undefined;
        const ifaceHome: string | undefined = ifaceHomeRes.ok ? ifaceHomeRes.value : undefined;
        if (modulePkgName !== undefined) {
          // Builtin/intrinsic targets (Text, I64, …) have no home package;
          // they are owned by whichever package declares the conformance —
          // checked via the interface's home.
          if (targetHome !== undefined && targetHome !== modulePkgName) {
            continue;
          }
          if (targetHome === undefined && ifaceHome !== undefined && ifaceHome !== modulePkgName) {
            continue;
          }
        }
        // A witness imported through several `use` paths appears in every
        // importing module's replayed Σ; the (target, interface) pair is
        // one semantic conformance and must register exactly once.
        const pairKey: string = `${witness.targetType}|${witness.interfaceType}`;
        if (this.registeredAmuConformancePairs.has(pairKey)) {
          continue;
        }
        this.registeredAmuConformancePairs.add(pairKey);
        this.vtableBuilder.registerConformance(
          witness.targetType,
          witness.interfaceType,
          resolvedModule.namespace,
        );
      }
    }
  }

  /**
   * The workspace package a resolved module belongs to, by its top-level
   * DefIds.
   *
   * @param resolved - The resolved module.
   * @returns `ok(name)`, or `notFound` when it cannot be proven.
   */
  private packageNameForModule(resolved: ResolvedModule): LookupResult<string> {
    for (const defId of resolved.topLevelDefIds) {
      const homeRes: LookupResult<string> = this.packageNameForDefId(defId);
      if (homeRes.ok) {
        return homeRes;
      }
    }
    return notFound<string>();
  }

  /**
   * The workspace package whose module declares `defId`.
   *
   * Walks the session's DefId→module index (top-level + extend-method
   * ownership, mirroring {@link buildDefIdNamespaceIndex}) and then the
   * workspace DAG's `moduleIds` membership. Nested declarations fall
   * back to the `parentModule` chain in the DefTable.
   *
   * @param defId - The DefId to locate.
   * @returns `ok(packageName)`, or `notFound` when the DefId has no
   *   workspace home (builtin/intrinsic DefIds).
   */
  private packageNameForDefId(defId: DefId): LookupResult<string> {
    const seen: Set<number> = new Set();
    let current: DefId | null = defId;
    while (current !== null && !seen.has(current)) {
      seen.add(current);
      const mid: ModuleId | undefined = this.defIdToOwningModuleId.get(current);
      if (mid !== undefined) {
        for (const pkg of this.workspaceDag.packages) {
          if (pkg.moduleIds.includes(mid)) {
            return ok<string, NotFound>(pkg.name);
          }
        }
      }
      const entry: SymbolEntry | undefined = this.defTable.lookup(current);
      if (entry === undefined) {
        break;
      }
      current = entry.parentModule;
    }
    return notFound<string>();
  }

  /**
   * Mark conformance pairs whose vtable instances already live inside a
   * reused package's object file as externally emitted (§18.5 item 5).
   *
   * Pair identity for the cross-session check is the mangled §17.8
   * vtable-instance symbol (semantic module path + type/interface names),
   * never the session-local DefId numerals the builder keys pairs by.
   * A pair not found in any reused artifact's recorded symbols is left
   * for ordinary fresh emission.
   */
  private markReusedPackageVtables(): void {
    if (this.reusedPackages.size === 0) {
      return;
    }
    for (const pair of this.vtableBuilder.registeredPairs) {
      const nameRes: LookupResult<string> = this.vtableBuilder.vtableInstanceName(
        pair.concreteDefId,
        pair.interfaceDefId,
      );
      if (!nameRes.ok) {
        continue;
      }
      for (const reused of this.reusedPackages.values()) {
        if (reused.vtableSymbols.has(nameRes.value)) {
          this.vtableBuilder.markPairExternallyEmitted(pair.concreteDefId, pair.interfaceDefId);
          break;
        }
      }
    }
  }

  /**
   * The mangled §19 symbol of a specialization (memoized per mono key).
   *
   * @param mono - The specialized MonoIr result.
   * @returns The mangled function symbol.
   */
  private mangledMonoSymbol(mono: MonoResult): string {
    const memo: string | undefined = this.monoSymbolMemo.get(mono.key);
    if (memo !== undefined) {
      return memo;
    }
    const symbol: string = this.mangleMonoFunctionName(mono);
    this.monoSymbolMemo.set(mono.key, symbol);
    return symbol;
  }

  /**
   * Whether this session's specialization is already DEFINED inside a
   * reused package's object file (§18.5 item 5 duplicate-symbol guard).
   *
   * @param mono - The specialized MonoIr result.
   * @returns `true` when the definition comes from a reused `.o`.
   */
  private monoSymbolRecordedInReusedArtifact(mono: MonoResult): boolean {
    if (this.reusedPackages.size === 0) {
      return false;
    }
    const symbol: string = this.mangledMonoSymbol(mono);
    for (const reused of this.reusedPackages.values()) {
      if (reused.monoSymbols.has(symbol)) {
        return true;
      }
    }
    return false;
  }

  /**
   * Fail-closed sweep: after all translation units are emitted, every
   * emit-worthy specialization must be either emitted or proven to live
   * inside a reused package's artifact. Anything else would link as an
   * undefined symbol — a silent broken binary — so it is a loud `F0908`
   * ICE instead (Master Plan §17: codegen is a total function).
   */
  private sweepUnplacedSpecializations(): void {
    if (this.aborted || this.engine.fatal) {
      return;
    }
    for (const mono of this.specializedMonoResults) {
      if (this.emittedMonoKeys.has(mono.key)) {
        continue;
      }
      if (!this.shouldEmitSpecializedMono(mono) || mono.mir.body === null) {
        continue;
      }
      if (this.monoSymbolRecordedInReusedArtifact(mono)) {
        this.emittedMonoKeys.add(mono.key);
        continue;
      }
      this.reportIce(
        "F0908",
        `${this.mangledMonoSymbol(mono)} (source DefId ${mono.sourceDefId as number}) was neither emitted into a fresh translation unit nor covered by a reused package artifact`,
      );
      return;
    }
  }

  /**
   * Compute the set of runtime-reachable function DefIds.
   *
   * Roots (functions emitted unconditionally, whose callees must
   * therefore have C symbols):
   *
   * - every non-`const`, non-meta/intrinsic/extern/generic top-level
   *   function with a body (including async poll bodies);
   * - every conformance witness method (extend-instance method DefIds
   *   across all resolved modules — vtable trampolines call them
   *   indirectly, a path the GlobalRef operand walk cannot see);
   * - every specialized MonoIr body (generic instantiations and witness
   *   methods emitted this session);
   * - closure exec bodies and `async do` state-machine bodies attached
   *   to each walked function.
   *
   * From the roots the walk follows **every** `GlobalRef` operand —
   * `Call.func` edges, function-item references (`@repr(C)` fn-pointer
   * fields, §17.7 trampolines) — transitively through `const fun` bodies
   * as they become reachable.
   *
   * The result gates ONLY `const fun` definition emission: a `const fun
   * ` not in the closure has no runtime caller, so its C body is dead
   * code in every emitted binary. Prototypes remain unconditional (an
   * unreferenced `extern` declaration costs nothing and keeps the
   * header stable).
   *
   * The walk is fold-aware: the driver completes the CTFE fold
   * fixpoint (collect → `ctfe_eval` → install) BEFORE `run()`, so a
   * `const fun` call site whose fold key is present in the final
   * results is known to be rewritten into a constant before emission
   * and contributes no call edge. Without this, a `const fun` whose
   * every runtime caller was folded would still appear reachable via
   * its pre-fold call sites and its dead C body would be emitted.
   * The per-block constant environment mirrors
   * {@link collectConstFunFoldCandidates} so chained folds decide
   * identically in both walks.
   *
   * @returns The reachable function DefIds (as raw numbers).
   */
  private computeRuntimeReachableFunctions(): Set<number> {
    const reachable: Set<number> = new Set<number>();
    const queue: DefId[] = [];
    const pushFn: (id: DefId) => void = (id: DefId): void => {
      if (!reachable.has(id)) {
        reachable.add(id);
        queue.push(id);
      }
    };
    const isFoldableGRef = (defId: DefId): boolean => {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined) {
        return false;
      }
      return isFoldableGlobalRefConst(defId, entry.kind);
    };
    const globalRefEdge: (op: Operand) => void = (op: Operand): void => {
      if (op.kind === "Const" && op.value.kind === "GlobalRef") {
        const calleeEntry: SymbolEntry | undefined = this.defTable.lookup(op.value.defId);
        if (calleeEntry !== undefined && calleeEntry.kind === "function") {
          pushFn(op.value.defId);
        }
      }
    };
    const walkBody: (body: MirBody) => void = (body: MirBody): void => {
      // Fold-aware call edges: a `const fun` call whose fold key is
      // present in the final fold results is rewritten to a constant
      // before any body is emitted (applyConstFunFolds), so it
      // contributes no runtime call edge. The per-block constant
      // environment mirrors collectConstFunFoldCandidates exactly, so
      // chained folds (`var a = g(1); var b = f(a);`) decide the same
      // way here as they do at emission. With no folds installed the
      // environment is skipped entirely and every GlobalRef stays an
      // edge (the pre-fold-machinery behavior).
      const inEnvs: Map<number, BlockConstEnv> | undefined =
        this.constFunFoldResults.size > 0
          ? computeBlockInEnvs(
              body,
              (defId: DefId): boolean => this.isFoldableConstFunCallee(defId),
              isFoldableGRef,
              this.constFunFoldConstants,
            )
          : undefined;
      for (let bi: number = 0; bi < body.blocks.length; bi += 1) {
        const env: BlockConstEnv | undefined =
          inEnvs !== undefined ? (inEnvs.get(bi) ?? new BlockConstEnv()).copy() : undefined;
        for (const instr of body.blocks[bi]!.instructions) {
          let callFoldedAway: boolean = false;
          if (instr.kind === "Call" && env !== undefined) {
            const keyRes: Result<string, string> = constFunCallFoldKey(
              instr,
              env,
              (defId: DefId): boolean => this.isFoldableConstFunCallee(defId),
              isFoldableGRef,
            );
            callFoldedAway = keyRes.ok && this.constFunFoldResults.has(keyRes.value);
          }
          if (!callFoldedAway) {
            this.walkInstrForGlobalRef(instr, globalRefEdge);
          }
          if (env !== undefined) {
            env.observe(
              instr,
              (defId: DefId): boolean => this.isFoldableConstFunCallee(defId),
              isFoldableGRef,
              this.constFunFoldConstants,
            );
          }
        }
      }
    };
    const walkFunctionWithSubBodies: (defId: DefId) => void = (defId: DefId): void => {
      const mirResult = this.borrowChecker.mirOf(defId);
      if (mirResult.mir.body !== null) {
        walkBody(mirResult.mir.body);
      }
      for (const closure of mirResult.closureSites) {
        walkBody(closure.bodyMir);
      }
      for (const asyncBlock of mirResult.asyncBlockSites) {
        walkBody(asyncBlock.bodyMir);
      }
    };
    for (const resolved of this.resolvedModules.values()) {
      // Roots: vtable witness methods (indirect vtable dispatch).
      for (const methodDefId of resolved.extendInstanceMethods.values()) {
        pushFn(methodDefId);
      }
    }
    for (const mono of this.specializedMonoResults) {
      if (!this.shouldEmitSpecializedMono(mono)) {
        continue;
      }
      if (mono.mir.body !== null) {
        walkBody(mono.mir.body);
      }
      for (const closure of mono.closureSites) {
        walkBody(closure.bodyMir);
      }
    }
    // Root selection:
    // - `--emit bin` on an executable workspace: the root
    //   is `main` alone — everything else must be transitively reached
    //   (vtable witness methods above, mono bodies, and the GlobalRef
    //   walk supply the indirect edges).
    // - every other configuration (the default): every non-const
    //   runtime function is a root, so only compile-time-only `const
    //   fun` bodies can be withheld.
    const mainDefId: DefId | undefined = this.pruneUnreferencedFns
      ? this.findMainFunction()
      : undefined;
    if (mainDefId !== undefined) {
      pushFn(mainDefId);
    } else {
      for (const resolved of this.resolvedModules.values()) {
        for (const defId of resolved.topLevelDefIds) {
          const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
          if (entry === undefined || entry.kind !== "function") {
            continue;
          }
          if (!this.isEmittableFunctionBase(defId)) {
            continue;
          }
          if (!this.checker.isConstFunction(defId)) {
            pushFn(defId);
          }
        }
      }
    }
    // Transitive closure: walk each newly reached function's body.
    while (queue.length > 0) {
      const defId: DefId = queue.pop()!;
      walkFunctionWithSubBodies(defId);
    }
    this.pruneActiveForThisRun = this.pruneUnreferencedFns && mainDefId !== undefined;
    this.runtimeReachableFunctions = reachable;
    this.reachabilityComputed = true;
    return reachable;
  }

  /**
   * The ungated emittability classification (the pre-Finding-1
   * {@link shouldEmitRuntimeCFunction} logic). Used by the reachability
   * computation itself, which must see through the gate it feeds.
   *
   * @param defId - Function DefId.
   * @returns `true` when the function would be a C definition absent
   *          the reachability gate.
   */
  private isEmittableFunctionBase(defId: DefId): boolean {
    if (this.checker.isExternFunction(defId)) {
      return false;
    }
    const sig: Signature = this.checker.signatureOf(defId);
    if (this.isUnspecializedGenericTemplate(sig) || this.isCompileTimeOnlyFunction(defId, sig)) {
      return false;
    }
    return true;
  }

  /**
   * Report a fatal Phase 10 ICE (`F09xx`) and abort the current
   * compilation (Master Plan §6.3 / §17). Subsequent lowering is
   * skipped; {@link run} deletes any translation-unit files already
   * written.
   *
   * @param code    - The `F09xx` code.
   * @param message - Specific hole description (wrapped by
   *                  {@link codegenIceMessage}).
   */
  public reportIce(code: CodegenIceCode, message: string): void {
    if (this.aborted) {
      return;
    }
    this.aborted = true;
    this.engine.emit(
      makeDiagnostic("fatal", code, codegenIceMessage(code, message), SYNTHETIC_SPAN, null),
    );
  }

  /**
   * Persist one emitted file, converting a disk-write failure into a
   * fatal diagnostic (`CEmitter.writeCFile` half). Per
   * Master Plan §1.3 / §3.3 the compiler never throws; per the same
   * intercept discipline a failed emission must also never be silent —
   * an unpersisted translation unit would resurface as a misleading
   * gcc "file not found" or, worse, silently link a stale file left by
   * a previous build.
   *
   * @param filePath - The absolute target path.
   * @param content  - The file content.
   */
  private writeCFileOrDiagnose(filePath: string, content: string): void {
    const res: Result<null, CFileWriteError> = writeCFile(filePath, content);
    if (!res.ok) {
      this.reportIoFailure(filePath, res.error.osMessage);
    }
  }

  /**
   * Persist one emitted file from a pre-built emitter (see
   * {@link writeCFileOrDiagnose}).
   *
   * @param filePath - The absolute target path.
   * @param emitter  - The sealed-file source emitter.
   */
  private writeEmitterOrDiagnose(filePath: string, emitter: CEmitter): void {
    const res: Result<null, CFileWriteError> = writeEmitter(filePath, emitter);
    if (!res.ok) {
      this.reportIoFailure(filePath, res.error.osMessage);
    }
  }

  /**
   * Emit the fatal `E0309` diagnostic for an emission I/O failure and
   * abort the codegen session.
   *
   * `E0309` is the filesystem-I/O code (the same code `PackageLoader`
   * uses when a read or stat fails). `E0306` stays reserved for a
   * conflicting delegated method signature (Master Plan §11.4.2).
   *
   * @param filePath  - The path that could not be written.
   * @param osMessage - The OS-level error message.
   */
  private reportIoFailure(filePath: string, osMessage: string): void {
    if (this.aborted) {
      return;
    }
    this.aborted = true;
    this.engine.emit(
      makeDiagnostic(
        "fatal",
        E0309_IO_FAILURE,
        `emission failed for "${filePath}": ${osMessage}`,
        SYNTHETIC_SPAN,
        null,
      ),
    );
  }

  /**
   * Shared ICE reporter passed to expression/statement/type lowering.
   *
   * @returns A {@link CodegenIceReporter} bound to this orchestrator.
   */
  private makeIceReporter(): CodegenIceReporter {
    return (code: CodegenIceCode, message: string): void => {
      this.reportIce(code, message);
    };
  }

  /**
   * Delete every `.c` / `.h` written during this `run` so an ICE leaves
   * no translation unit on disk.
   */
  private discardEmittedTranslationUnits(): void {
    for (const p of [...this.cFiles, ...this.hFiles]) {
      if (existsSync(p)) {
        unlinkSync(p);
      }
    }
    this.cFiles.length = 0;
    this.hFiles.length = 0;
  }

  /**
   * Walk reachable non-generic MIR and already-specialized MonoIr for
   * generic `Call` sites and queue `monomorphize(DefId, Substs)` keys
   * for the Driver (Master Plan §15.4). Does not run C lowering.
   *
   * @returns Newly discovered specialization demands.
   */
  public collectReachableMonoDemands(): readonly {
    readonly defId: DefId;
    readonly substs: Substs;
  }[] {
    this.pendingMonoDemands.length = 0;
    this.indexMonomorphizations();
    const walkedFuns: Set<number> = new Set();
    for (const resolved of this.resolvedModules.values()) {
      const walkedDefIds: Set<DefId> = new Set<DefId>();
      for (const d of resolved.topLevelDefIds) {
        walkedDefIds.add(d);
      }
      for (const k of resolved.extendStaticMethodDecls.keys()) {
        walkedDefIds.add(k);
      }
      for (const k of resolved.extendInstanceMethodDecls.keys()) {
        walkedDefIds.add(k);
      }
      for (const defId of walkedDefIds) {
        const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
        if (entry === undefined || entry.kind !== "function") {
          continue;
        }
        if (walkedFuns.has(defId)) {
          continue;
        }
        if (!this.shouldEmitRuntimeCFunction(defId)) {
          continue;
        }
        walkedFuns.add(defId);
        const mirResult = this.borrowChecker.mirOf(defId);
        if (mirResult.mir === null || mirResult.mir.body === null) {
          continue;
        }
        this.queueGenericCallsInBody(defId, mirResult.mir.body);
        for (const closure of mirResult.closureSites) {
          this.queueGenericCallsInBody(defId, closure.bodyMir);
        }
      }
    }
    for (const specialized of this.specializedMonoResults) {
      if (specialized.mir.body === null) {
        continue;
      }
      this.queueGenericCallsInBody(specialized.sourceDefId, specialized.mir.body);
      for (const closure of specialized.closureSites) {
        this.queueGenericCallsInBody(specialized.sourceDefId, closure.bodyMir);
      }
    }
    const out: { readonly defId: DefId; readonly substs: Substs }[] =
      this.pendingMonoDemands.slice();
    this.pendingMonoDemands.length = 0;
    return out;
  }

  /**
   * Queue `monomorphize` demands for every generic `Call` in `body`.
   *
   * @param callerDefId - Enclosing function DefId.
   * @param body        - Source or specialized MIR body.
   */
  private queueGenericCallsInBody(callerDefId: DefId, body: MirBody): void {
    const mono: LookupResult<Monomorphizer> = this.monomorphizerForDef(callerDefId);
    if (!mono.ok) {
      return;
    }
    const sites = mono.value.collectGenericCallSites(callerDefId, body);
    for (const site of sites) {
      const substs: Substs = mono.value.inferSubstsFromCallSite(site, body);
      if (Monomorphizer.isSpecialized(substs)) {
        this.queuePendingMono(site.calleeDefId, substs);
      }
    }
    for (const block of body.blocks) {
      for (const instr of block.instructions) {
        if (instr.kind === "Drop") {
          const local = body.locals.find((l) => l.id === instr.place.local);
          if (local !== undefined) {
            const rawTid: TypeId = local.type;
            const strippedRepr: TypeRepr = this.interner.resolve(this.stripTypeWrappers(rawTid));
            const isGenericPlace: boolean =
              ((strippedRepr.kind === "Struct" ||
                strippedRepr.kind === "Enum" ||
                strippedRepr.kind === "Union" ||
                strippedRepr.kind === "Opaque") &&
                strippedRepr.args.length > 0) ||
              strippedRepr.kind === "Task" ||
              strippedRepr.kind === "Maybe" ||
              strippedRepr.kind === "MutBypass";
            if (isGenericPlace) {
              const nomRes: LookupResult<DefId> = this.nominalDefIdOfRepr(strippedRepr);
              if (nomRes.ok) {
                const finEntry = this.finalizerMethods.get(nomRes.value);
                if (finEntry !== undefined) {
                  const finMono = this.monomorphizerForDef(finEntry.methodDefId);
                  if (finMono.ok) {
                    const substs = finMono.value.inferSubstsFromArgTypes(finEntry.methodDefId, [
                      rawTid,
                    ]);
                    if (Monomorphizer.isSpecialized(substs)) {
                      this.queuePendingMono(finEntry.methodDefId, substs);
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
  }

  /**
   * Extract the nominal DefId from a TypeRepr.
   */
  private nominalDefIdOfRepr(repr: TypeRepr): LookupResult<DefId> {
    if (
      repr.kind === "Struct" ||
      repr.kind === "Enum" ||
      repr.kind === "Union" ||
      repr.kind === "Opaque"
    ) {
      return ok<DefId, NotFound>(repr.defId);
    }
    if (repr.kind === "Task") {
      const entry = BUILTINS_BY_NAME.get("Task");
      return entry !== undefined ? ok<DefId, NotFound>(entry.defId) : notFound<DefId>();
    }
    if (repr.kind === "Maybe") {
      const entry = BUILTINS_BY_NAME.get("Maybe");
      return entry !== undefined ? ok<DefId, NotFound>(entry.defId) : notFound<DefId>();
    }
    if (repr.kind === "MutBypass") {
      const entry = BUILTINS_BY_NAME.get("MutBypass");
      return entry !== undefined ? ok<DefId, NotFound>(entry.defId) : notFound<DefId>();
    }
    return notFound<DefId>();
  }

  /**
   * Queue a specialization demand if it is not already pending.
   *
   * @param defId  - Generic callee.
   * @param substs - Inferred substitutions.
   */
  private queuePendingMono(defId: DefId, substs: Substs): void {
    const mono: LookupResult<Monomorphizer> = this.monomorphizerForDef(defId);
    if (!mono.ok) {
      this.pendingMonoDemands.push({ defId, substs });
      return;
    }
    const key: string = mono.value.computeKey(defId, substs);
    for (const existing of this.pendingMonoDemands) {
      if (mono.value.computeKey(existing.defId, existing.substs) === key) {
        return;
      }
    }
    this.pendingMonoDemands.push({ defId, substs });
  }

  /**
   * Emit the runtime headers into the output directory.
   */
  private emitRuntimeHeaders(): void {
    const preludePath: string = outputFilePath(this.outputDir, PRELUDE_HEADER_NAME);
    this.writeCFileOrDiagnose(preludePath, generatePreludeHeader(this.panicStrategy));
    this.hFiles.push(preludePath);
    const executorPath: string = outputFilePath(this.outputDir, EXECUTOR_HEADER_NAME);
    this.writeCFileOrDiagnose(executorPath, readExecutorHeader());
    this.hFiles.push(executorPath);
    const atomicsPath: string = outputFilePath(this.outputDir, ATOMICS_HEADER_NAME);
    this.writeCFileOrDiagnose(atomicsPath, readAtomicsHeader());
    this.hFiles.push(atomicsPath);
  }

  /**
   * Emit the `aster_runtime.c` translation unit that DEFINES the three
   * thread-local panic/unwind globals declared `extern` in
   * `aster_prelude.h`.
   *
   * Per Master Plan §17.9, every TU that includes `aster_prelude.h`
   * sees the `extern` declarations; exactly one TU must provide the
   * definitions or the linker will report them as undefined. This
   * method emits that TU exactly once per build, regardless of whether
   * the root package is an executable or a library.
   */
  private emitRuntimeDefinitionsC(): void {
    const runtimeCPath: string = outputFilePath(this.outputDir, RUNTIME_C_NAME);
    this.writeCFileOrDiagnose(runtimeCPath, generateRuntimeC(this.panicStrategy));
    this.cFiles.push(runtimeCPath);
  }

  /**
   * Walk the workspace's `conform` declarations and register each one
   * with the shared {@link CVtableBuilder}.
   *
   * Per Master Plan §17.8, each `conform T to I` block emits a static
   * vtable instance + trampoline functions per interface method. The
   * vtable builder accumulates these and emits them at the end of
   * each module's translation unit.
   */
  private collectVtableConformances(): void {
    for (const resolvedModule of this.resolvedModules.values()) {
      for (const rawMod of resolvedModule.rawModules) {
        for (const decl of rawMod.decls) {
          if (decl.kind === "Conform") {
            const conformDecl: ConformDecl = decl;
            const targetDefId: DefId | undefined = this.resolveTypePathDefId(
              conformDecl.targetType,
              resolvedModule,
              rawMod.fileId,
            );
            const ifaceDefId: DefId | undefined = this.resolveTypePathDefId(
              conformDecl.ifaceType,
              resolvedModule,
              rawMod.fileId,
            );
            if (targetDefId !== undefined && ifaceDefId !== undefined) {
              // The declaring module owns this pair's vtable
              // emission (its TU defines the concrete methods the
              // trampolines call).
              this.vtableBuilder.registerConformance(
                targetDefId,
                ifaceDefId,
                resolvedModule.namespace,
              );
            }
          }
        }
      }
    }
  }

  /**
   * Resolve a `TypeNode` path to its DefId using the module's scope.
   *
   * `fileId` extends the lookup with the declaring FILE's
   * import scope (Spec §6.2 file-scoped imports). A `conform Point to
   * Display` in a file that imports `Display` via `use std.{Display}`
   * previously failed to resolve the interface (module-top scope only)
   * — the pair was silently dropped from vtable registration and every
   * subsequent concrete→`any Display` coercion then failed fail-closed
   * F0903.
   *
   * @param node        - The TypeNode (must be a Path).
   * @param resolved    - The resolved module (for scope lookup).
   * @param fileId      - The declaring file's id (for its import scope).
   * @returns The DefId, or `undefined` if not resolvable.
   */
  private resolveTypePathDefId(
    node: TypeNode,
    resolved: ResolvedModule,
    fileId?: number,
  ): DefId | undefined {
    if (node.kind !== "Path") {
      const notPath: DefId | undefined = undefined;
      return notPath;
    }
    const pathNode: PathType = node;
    const path: Path = pathNode.path;
    if (path.segments.length === 0) {
      const emptyPath: DefId | undefined = undefined;
      return emptyPath;
    }
    const lastSeg: string = path.segments[path.segments.length - 1]!.name;
    // The declaring file's import scope wins, mirroring the §6.2 rule
    // the name binder and body checker apply (file imports shadow the
    // module-top namespace).
    if (fileId !== undefined) {
      const fileScope: Scope | null = resolved.fileImportScopes.get(fileId) ?? null;
      const fileTypeBinding: ScopeBinding | null = fileScope?.lookupLocal("type", lastSeg) ?? null;
      if (fileTypeBinding !== null) {
        return fileTypeBinding.defId;
      }
      const fileValueBinding: ScopeBinding | null =
        fileScope?.lookupLocal("value", lastSeg) ?? null;
      if (fileValueBinding !== null) {
        return fileValueBinding.defId;
      }
    }
    const typeBinding = resolved.moduleScope.lookupLocal("type", lastSeg);
    if (typeBinding !== null) {
      return typeBinding.defId;
    }
    const valueBinding = resolved.moduleScope.lookupLocal("value", lastSeg);
    if (valueBinding !== null) {
      return valueBinding.defId;
    }
    const notFound: DefId | undefined = undefined;
    return notFound;
  }

  /**
   * Emit the shared `aster_workspace.h` header.
   *
   * This header is `#include`d by every generated `.c` file. It
   * contains:
   *
   *  1. All struct/enum/union/opaque typedefs (computed by walking
   *     every module's `topLevelDefIds` and forcing the CTypeLayout
   *     to materialize the typedef text).
   *  2. All function `extern` prototypes (so cross-module calls
   *     resolve at C compile time without "implicit declaration"
   *     warnings).
   *  3. All `extern` declarations for `extern "C"` FFI items.
   *  4. All `static const` declarations for top-level `const`s.
   *  5. All `static` declarations for top-level `static`s.
   *
   * Without this shared header, each `.c` file would only have
   * prototypes for its own module's functions, producing implicit-
   * declaration warnings whenever a function in module A calls a
   * function in module B.
   */
  private emitSharedWorkspaceHeader(): void {
    const emitter: CEmitter = new CEmitter();
    emitter.appendBlockComment(
      `aster_workspace.h — shared workspace header.\n` +
        `Generated by the asterc compiler. Do not edit by hand.\n\n` +
        `Contains all typedefs and function extern prototypes for\n` +
        `every module in the workspace. Included by every generated\n` +
        `.c file so cross-module references resolve cleanly.`,
    );
    emitter.appendBlank();
    emitter.appendDirective("ifndef ASTER_WORKSPACE_H");
    emitter.appendDirective("define ASTER_WORKSPACE_H");
    emitter.appendBlank();
    emitter.appendDirective(`include "${PRELUDE_HEADER_NAME}"`);
    emitter.appendBlank();
    // Pass 0: emit forward declarations for ALL struct/enum/union/opaque
    // types so cyclic references between types (e.g. Fn typedefs that
    // reference structs that have Fn-typed fields) resolve cleanly.
    emitter.appendComment("=== Forward declarations (all aggregate types) ===");
    for (const resolvedModule of this.resolvedModules.values()) {
      this.emitModuleForwardDecls(emitter, resolvedModule);
    }
    emitter.appendBlank();
    // Pass 1: emit all struct/enum/union/opaque typedefs.
    emitter.appendComment("=== Type definitions (structs, enums, unions, opaque types) ===");
    for (const resolvedModule of this.resolvedModules.values()) {
      this.emitModuleTypedefs(emitter, resolvedModule);
    }
    emitter.appendBlank();
    // Pass 1b: emit dependent typedefs for all specialized monomorphizations.
    emitter.appendComment("=== Specialized monomorphization typedefs ===");
    this.emitSpecializedMonoTypedefs(emitter);
    emitter.appendBlank();
    // Pass 1c: emit all interface vtable typedefs.
    emitter.appendComment("=== Interface vtable typedefs ===");
    this.emitInterfaceVtableTypedefs(emitter);
    emitter.appendBlank();
    // Pass 2: emit all function extern prototypes.
    emitter.appendComment("=== Function prototypes (all modules) ===");
    for (const resolvedModule of this.resolvedModules.values()) {
      this.emitModuleFunctionPrototypes(emitter, resolvedModule);
    }
    emitter.appendBlank();
    // Pass 3: emit all top-level const/static declarations.
    emitter.appendComment("=== Top-level const and static declarations ===");
    for (const resolvedModule of this.resolvedModules.values()) {
      this.emitModuleConstStaticDecls(emitter, resolvedModule);
    }
    emitter.appendBlank();
    // Pass 4: emit all extern FFI prototypes.
    emitter.appendComment('=== extern "C" FFI prototypes ===');
    for (const resolvedModule of this.resolvedModules.values()) {
      this.emitModuleExternDecls(emitter, resolvedModule);
    }
    emitter.appendBlank();
    // Pass 5: emit forward prototypes for every synthesized `TypeInfo`
    // accessor function (Spec §17.3). The accessor function definitions
    // are emitted into each type's defining translation unit by
    // `emitModuleTypeInfoVtables`; cross-module callers need an `extern`
    // prototype in the shared workspace header so the C compiler can
    // type-check the call site before the definition is visible.
    emitter.appendComment("=== @derive(RuntimeInfo) TypeInfo accessor prototypes (Spec §17.3) ===");
    for (const resolvedModule of this.resolvedModules.values()) {
      this.emitModuleTypeInfoPrototypes(emitter, resolvedModule);
    }
    emitter.appendBlank();
    // Pass 6: extern declarations for every conformance vtable instance
    // (Master Plan §17.8). Definitions live in one TU with external
    // linkage; coercion sites in other TUs need these declarations to
    // take `&_Concrete_module__Interface_vtable`.
    emitter.appendComment("=== Interface conformance vtable instances (Master Plan §17.8) ===");
    for (const pair of this.vtableBuilder.registeredPairs) {
      const concreteEntry: SymbolEntry | undefined = this.defTable.lookup(pair.concreteDefId);
      const ifaceEntry: SymbolEntry | undefined = this.defTable.lookup(pair.interfaceDefId);
      if (concreteEntry === undefined || ifaceEntry === undefined) {
        continue;
      }
      const ifaceModulePath: string = this.namespaceOf(pair.interfaceDefId) ?? ifaceEntry.name;
      const vtableTypeName: string = mangleVtableTypeName(ifaceModulePath, ifaceEntry.name);
      const vtableInstance: string = mangleVtableInstanceName(
        ifaceModulePath,
        sanitizeCIdent(concreteEntry.name),
        sanitizeCIdent(ifaceEntry.name),
      );
      emitter.appendLine(`extern const ${vtableTypeName} ${vtableInstance};`);
    }
    emitter.appendBlank();
    emitter.appendDirective("endif /* ASTER_WORKSPACE_H */");
    const path: string = outputFilePath(this.outputDir, WORKSPACE_HEADER_NAME);
    this.writeEmitterOrDiagnose(path, emitter);
    this.hFiles.push(path);
  }

  /**
   * Emit forward declarations for all struct/enum/union/opaque types
   * in a single module.
   *
   * Forward declarations are incomplete struct types:
   *
   * ```c
   * typedef struct _aster_core__Foo_t_s _aster_core__Foo_t;
   * ```
   *
   * These allow cyclic references between types (e.g. a Fn typedef
   * that takes a `Waker*` parameter, where `Waker` itself has a
   * Fn-typed field that returns `Waker`) to resolve cleanly at C
   * compile time. The complete struct definitions are emitted in
   * Pass 1 by {@link emitModuleTypedefs}.
   */
  private emitModuleForwardDecls(emitter: CEmitter, resolved: ResolvedModule): void {
    for (const defId of resolved.topLevelDefIds) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined) {
        continue;
      }
      if (entry.kind === "interface") {
        const anyTypeId = this.interner.intern({
          kind: "Any",
          interfaces: [{ defId, args: [] }],
          assocBounds: [],
        });
        const record = this.layout.layoutOf(anyTypeId);
        if (record.requiresTypedef && record.typedefText !== null) {
          const cTypeName = record.cTypeName;
          if (!this.forwardDeclared.has(cTypeName)) {
            this.forwardDeclared.add(cTypeName);
            emitter.appendLine(`typedef struct ${cTypeName}_s ${cTypeName};`);
          }
        }
        const ns: string | undefined = this.namespaceOf(defId);
        const modulePath: string = ns ?? entry.name;
        const vtableTypeName: string = mangleVtableTypeName(modulePath, entry.name);
        if (!this.forwardDeclared.has(vtableTypeName)) {
          this.forwardDeclared.add(vtableTypeName);
          emitter.appendLine(`typedef struct ${vtableTypeName}_s ${vtableTypeName};`);
        }
        continue;
      }
      if (
        entry.kind !== "struct" &&
        entry.kind !== "enum" &&
        entry.kind !== "union" &&
        entry.kind !== "opaqueType" &&
        entry.kind !== "typeAlias"
      ) {
        continue;
      }
      const sig: Signature = this.checker.signatureOf(defId);
      if (this.isUnspecializedGenericTemplate(sig)) {
        continue;
      }
      const typeId = this.interner.intern(sig.selfType);
      const selfRepr: TypeRepr = this.interner.resolve(typeId);
      if (selfRepr.kind === "TypeVar") {
        continue;
      }
      // Only forward-declare aggregate types (struct/enum/union/opaque).
      // Type aliases that resolve to primitives or functions do not
      // need forward declarations.
      const record = this.layout.layoutOf(typeId);
      if (record.requiresTypedef && record.typedefText !== null) {
        const cTypeName: string = record.cTypeName;
        // Skip if already forward-declared (deduplicate by cTypeName).
        if (this.forwardDeclared.has(cTypeName)) {
          continue;
        }
        this.forwardDeclared.add(cTypeName);
        // Only forward-declare if the typedef text starts with
        // `typedef struct` or `typedef union` (skip Fn typedefs, etc).
        // Unions MUST be forward-declared with the `union` tag kind,
        // because the actual definition uses `typedef union ${cTypeName}_s {...} ${cTypeName};`
        // (a tagged union). Emitting `typedef struct` for a union would
        // create a conflicting tag-typedef at the C level.
        if (record.typedefText.startsWith("typedef union")) {
          emitter.appendLine(`typedef union ${cTypeName}_s ${cTypeName};`);
        } else if (record.typedefText.startsWith("typedef struct")) {
          emitter.appendLine(`typedef struct ${cTypeName}_s ${cTypeName};`);
        }
      }
    }
  }

  /**
   * Emit all struct/enum/union/opaque typedefs for a single module
   * into the shared workspace header.
   *
   * Walks the module's `topLevelDefIds` and forces the CTypeLayout to
   * compute the typedef text for each type declaration.
   */
  private emitModuleTypedefs(emitter: CEmitter, resolved: ResolvedModule): void {
    const previousTypedefModuleId: number | null = this.currentTypedefModuleId;
    this.currentTypedefModuleId = resolved.moduleId;
    try {
      this.emitModuleTypedefsInner(emitter, resolved);
    } finally {
      this.currentTypedefModuleId = previousTypedefModuleId;
    }
  }

  private emitModuleTypedefsInner(emitter: CEmitter, resolved: ResolvedModule): void {
    for (const defId of resolved.topLevelDefIds) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined) {
        continue;
      }
      if (
        entry.kind !== "struct" &&
        entry.kind !== "enum" &&
        entry.kind !== "union" &&
        entry.kind !== "opaqueType" &&
        entry.kind !== "typeAlias"
      ) {
        continue;
      }
      const sig: Signature = this.checker.signatureOf(defId);
      if (this.isUnspecializedGenericTemplate(sig)) {
        continue;
      }
      const typeId = this.interner.intern(sig.selfType);
      const selfRepr: TypeRepr = this.interner.resolve(typeId);
      if (selfRepr.kind === "TypeVar") {
        continue;
      }
      // Recursively emit typedefs for all field types (which may
      // include Fn types, MutBypass[T] types, tuples, etc. that don't
      // appear as top-level decls but are referenced by struct fields).
      for (const field of sig.fields) {
        this.emitDependentTypedefs(emitter, this.interner.intern(field.ty));
      }
      // Now emit the struct/enum/union's own typedef.
      const record = this.layout.layoutOf(typeId);
      if (this.layout.isEmitted(record.cTypeName)) {
        continue;
      }
      // §17.25 opaque barrier: opaque types are emitted INCOMPLETE in the
      // shared workspace header (the forward declaration of Pass 0 is the
      // exact §17.25 external form `typedef struct X_s X;`); the complete
      // shell is emitted ONLY in the defining module's translation unit by
      // {@link emitModuleOpaqueDefinitions}.
      if (entry.kind === "opaqueType") {
        continue;
      }
      // §17.25: a composite embedding an opaque BY VALUE cannot be defined
      // in the shared header either (its member would be incomplete there);
      // its complete definition is deferred to the defining module's TU.
      if (this.embedsOpaqueByValue(typeId)) {
        this.deferTuTypedef(typeId, record, `TypeDef: ${entry.name} (DefId ${defId})`);
        continue;
      }
      this.layout.markEmitted(record.cTypeName);
      if (record.typedefText !== null) {
        emitter.appendComment(`TypeDef: ${entry.name} (DefId ${defId})`);
        for (const line of record.typedefText.split("\n")) {
          emitter.appendRaw(line);
        }
        emitter.appendBlank();
        this.typedefCount += 1;
      }
    }
    // Also walk function signatures for Fn-typed parameters and
    // return types (these may carry Fn typedefs that need emission).
    for (const defId of resolved.topLevelDefIds) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined || entry.kind !== "function") {
        continue;
      }
      const sig: Signature = this.checker.signatureOf(defId);
      if (this.isUnspecializedGenericTemplate(sig) || this.isCompileTimeOnlyFunction(defId, sig)) {
        continue;
      }
      if (sig.returnType !== null) {
        const retTid: TypeId = this.interner.intern(sig.returnType);
        if (this.interner.resolve(retTid).kind === "Error") {
          this.reportIce("F0906", `Error-typed return of ${entry.name} (DefId ${defId as number})`);
          return;
        }
        this.emitDependentTypedefs(emitter, retTid);
      }
      if (this.checker.isAsyncFunction(defId)) {
        const payloadTid: TypeId = this.interner.intern(sig.returnType ?? { kind: "Void" });
        this.emitDependentTypedefs(
          emitter,
          this.interner.intern({ kind: "Task", result: payloadTid }),
        );
      }
      for (const param of sig.params) {
        const pTid: TypeId = this.interner.intern(param.ty);
        if (this.interner.resolve(pTid).kind === "Error") {
          this.reportIce(
            "F0906",
            `Error-typed parameter "${param.name}" of ${entry.name} (DefId ${defId as number})`,
          );
          return;
        }
        this.emitDependentTypedefs(emitter, pTid);
      }
      if (sig.raises.length > 0) {
        const okTid = this.interner.intern(sig.returnType ?? { kind: "Void" });
        const errTid = this.interner.intern(sig.raises[0]!);
        this.emitDependentTypedefs(emitter, okTid);
        this.emitDependentTypedefs(emitter, errTid);
        const resultRecord = this.layout.registerResultType(okTid, errTid);
        if (!this.layout.isEmitted(resultRecord.cTypeName)) {
          // §17.25: a result union embedding an opaque (or an
          // opaque-embedding payload) BY VALUE is deferred to the defining
          // module's TU — the shared header keeps only the declaration
          // surface, whose payload members may stay incomplete.
          if (this.embedsOpaqueByValue(okTid) || this.embedsOpaqueByValue(errTid)) {
            this.deferTuTypedef(
              okTid,
              resultRecord,
              `Result struct for raises function: ${entry.name}`,
            );
            continue;
          }
          this.layout.markEmitted(resultRecord.cTypeName);
          emitter.appendComment(`Result struct for raises function: ${entry.name}`);
          for (const line of resultRecord.typedefText!.split("\n")) {
            emitter.appendRaw(line);
          }
          emitter.appendBlank();
          this.typedefCount += 1;
        }
      }
    }
    // Walk non-generic runtime MIR and specialized MonoIr local types.
    // Generic templates and compile-time-only functions are not C
    // symbols (Master Plan §15.4 / §16 / §19).
    for (const defId of resolved.topLevelDefIds) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined || entry.kind !== "function") {
        continue;
      }
      const sig: Signature = this.checker.signatureOf(defId);
      if (this.isUnspecializedGenericTemplate(sig) || this.isCompileTimeOnlyFunction(defId, sig)) {
        continue;
      }
      const mirResult = this.borrowChecker.mirOf(defId);
      const mirFunc: MirFunction | null = mirResult.mir;
      if (mirFunc === null || mirFunc.body === null) {
        continue;
      }
      for (const local of mirFunc.body.locals) {
        const localRepr: TypeRepr = this.interner.resolve(local.type);
        if (localRepr.kind === "Error") {
          const stringifyReplacer = (_key: string, v: unknown) =>
            typeof v === "bigint" ? v.toString() : v;
          const instrsStr = mirFunc.body.blocks
            .flatMap((b) => b.instructions)
            .filter(
              (i) =>
                JSON.stringify(i, stringifyReplacer).includes(`"local":${local.id}`) ||
                JSON.stringify(i, stringifyReplacer).includes(`"_l${local.id}"`),
            )
            .map((i) => JSON.stringify(i, stringifyReplacer))
            .join("\n");
          this.reportIce(
            "F0906",
            `Error-typed MIR local _l${local.id} in non-generic ${entry.name} (DefId ${defId as number}): instrs=\n${instrsStr}`,
          );
          return;
        }
        if (this.layout.isGenericTemplateType(local.type)) {
          this.reportIce(
            "F0907",
            `generic-template MIR local _l${local.id} kind=${localRepr.kind} in ${entry.name} (DefId ${defId as number})`,
          );
          return;
        }
        this.emitDependentTypedefs(emitter, local.type);
      }
      for (const block of mirFunc.body.blocks) {
        for (const instr of block.instructions) {
          this.emitInstrDependentTypedefs(emitter, instr);
        }
      }
      for (const closure of mirResult.closureSites) {
        for (const local of closure.bodyMir.locals) {
          this.emitDependentTypedefs(emitter, local.type);
        }
        for (const block of closure.bodyMir.blocks) {
          for (const instr of block.instructions) {
            this.emitInstrDependentTypedefs(emitter, instr);
          }
        }
      }
      for (const blk of mirResult.asyncBlockSites) {
        for (const local of blk.bodyMir.locals) {
          this.emitDependentTypedefs(emitter, local.type);
        }
        for (const block of blk.bodyMir.blocks) {
          for (const instr of block.instructions) {
            this.emitInstrDependentTypedefs(emitter, instr);
          }
        }
      }
    }
  }

  /**
   * Emit dependent typedefs for all specialized monomorphizations.
   *
   * @param emitter - Workspace header emitter.
   */
  private emitSpecializedMonoTypedefs(emitter: CEmitter): void {
    for (const specialized of this.specializedMonoResults) {
      if (!this.shouldEmitSpecializedMono(specialized)) {
        continue;
      }
      if (specialized.mir.body === null) {
        continue;
      }
      const previousTypedefModuleId: number | null = this.currentTypedefModuleId;
      const owningModule: number | undefined = this.owningModuleOf(specialized.sourceDefId);
      this.currentTypedefModuleId = owningModule ?? previousTypedefModuleId;
      try {
        for (const local of specialized.mir.body.locals) {
          const localRepr: TypeRepr = this.interner.resolve(local.type);
          if (localRepr.kind === "Error") {
            const monoEntry: SymbolEntry | undefined = this.defTable.lookup(
              specialized.sourceDefId,
            );
            const monoName: string = monoEntry?.name ?? "?";
            this.reportIce(
              "F0906",
              `Error-typed MIR local _l${local.id} in monomorphized ${monoName} (DefId ${specialized.sourceDefId as number})`,
            );
            return;
          }
          if (localRepr.kind === "TypeVar" || this.layout.isGenericTemplateType(local.type)) {
            const monoEntry: SymbolEntry | undefined = this.defTable.lookup(
              specialized.sourceDefId,
            );
            const monoName: string = monoEntry?.name ?? "?";
            this.reportIce(
              "F0907",
              `generic-template MIR local _l${local.id} kind=${localRepr.kind} in monomorphized ${monoName} (DefId ${specialized.sourceDefId as number})`,
            );
            return;
          }
          this.emitDependentTypedefs(emitter, local.type);
        }
        for (const block of specialized.mir.body.blocks) {
          for (const instr of block.instructions) {
            this.emitInstrDependentTypedefs(emitter, instr);
          }
        }
        for (const closure of specialized.closureSites) {
          for (const local of closure.bodyMir.locals) {
            this.emitDependentTypedefs(emitter, local.type);
          }
          for (const block of closure.bodyMir.blocks) {
            for (const instr of block.instructions) {
              this.emitInstrDependentTypedefs(emitter, instr);
            }
          }
        }
        for (const blk of specialized.asyncBlockSites) {
          for (const local of blk.bodyMir.locals) {
            this.emitDependentTypedefs(emitter, local.type);
          }
          for (const block of blk.bodyMir.blocks) {
            for (const instr of block.instructions) {
              this.emitInstrDependentTypedefs(emitter, instr);
            }
          }
        }
      } finally {
        this.currentTypedefModuleId = previousTypedefModuleId;
      }
    }
  }

  /**
   * Walk a single MIR instruction and emit any dependent typedefs its
   * rvalue references.
   *
   * This complements {@link emitDependentTypedefs} for local types by
   * covering intermediate types that appear in `Assign` rvalues (e.g.
   * the target type of a `Cast`, the element type of an `Aggregate`,
   * the result type of a `BinOp`) but may not be declared as locals.
   *
   * Only `Assign` instructions carry an rvalue; other instruction kinds
   * (`Borrow`, `Move`, `Copy`, `Call`, `Goto`, `Branch`, `Return`,
   * `Drop`, `Suspend`) reference places whose types are already covered
   * by the local-declaration pass above.
   *
   * @param emitter - The C emitter to write typedefs to.
   * @param instr   - The MIR instruction to scan.
   */
  private emitInstrDependentTypedefs(
    emitter: CEmitter,
    instr: import("../mir/MirNodes").MirInstr,
  ): void {
    if (instr.kind !== "Assign") {
      return;
    }
    const rv: import("../mir/MirNodes").Rvalue = instr.rvalue;
    switch (rv.kind) {
      case "BinOp":
        this.emitDependentTypedefs(emitter, rv.type);
        break;
      case "UnaryOp":
        this.emitDependentTypedefs(emitter, rv.type);
        break;
      case "Cast":
        this.emitDependentTypedefs(emitter, rv.type);
        break;
      case "Aggregate":
        this.emitDependentTypedefs(emitter, rv.ty);
        break;
      case "Repeat":
        this.emitDependentTypedefs(emitter, rv.type);
        break;
      case "Null":
        this.emitDependentTypedefs(emitter, rv.type);
        break;
      case "Use":
      case "Ref":
      case "Ptr":
      case "Len":
      case "Discriminant":
        // These rvalue kinds don't introduce a new type beyond what
        // their operands/places already reference.
        break;
      default:
        // Exhaustive fallback: no typedef emission needed.
        break;
    }
  }

  /**
   * Locate the ModuleId whose `topLevelDefIds` contain `defId` (the
   * owning module for §17.25 deferral attribution). Cached; `undefined`
   * when the DefId is not a top-level declaration of any resolved module.
   *
   * @param defId - The DefId to locate.
   * @returns The owning ModuleId as a number, or `undefined`.
   */
  private owningModuleOf(defId: DefId): number | undefined {
    const cached: number | undefined = this.defIdToOwningModule.get(defId);
    if (cached !== undefined) {
      return cached;
    }
    let found: number | undefined;
    for (const [mid, resolved] of this.resolvedModules) {
      if (resolved.topLevelDefIds.includes(defId)) {
        found = mid;
        break;
      }
    }
    if (found !== undefined) {
      this.defIdToOwningModule.set(defId, found);
    }
    return found;
  }

  /**
   * Collect every type that `typeId` embeds BY VALUE (transitively),
   * stopping at pointer-like forms (`Ptr` / `Ref` / `Span` / `Any` — a
   * pointer member to an incomplete type is valid C, and the existential
   * fat pointer holds only pointers) and at `Fn` (a function-POINTER
   * typedef is declrable with incomplete parameter/return types; only
   * calling through it requires completeness). Nominal composites
   * recurse through their INSTANTIATED field types, cycle-safe over
   * DefIds.
   *
   * @param typeId - The type to walk.
   * @param seen   - Internal DefId cycle guard.
   * @returns Every by-value embedded TypeId (including nominal composites
   *          themselves, whose own typedef must also precede the container).
   */
  private collectByValueEmbeddedTypeIds(
    typeId: import("../common/Types").TypeId,
    seen: Set<string>,
  ): import("../common/Types").TypeId[] {
    const out: import("../common/Types").TypeId[] = [];
    const walk = (tid: import("../common/Types").TypeId): void => {
      const repr: TypeRepr = this.interner.resolve(tid);
      switch (repr.kind) {
        case "Opaque":
          out.push(tid);
          return;
        case "Ptr":
        case "Ref":
        case "Span":
        case "Any":
        case "Fn":
          // Pointer-shaped: a pointer member to an incomplete type is
          // valid C, so no embedding propagates through these.
          return;
        case "Array":
          walk(repr.elem);
          return;
        case "Tuple":
          for (const elem of repr.elems) {
            walk(elem);
          }
          return;
        case "MutBypass":
        case "Maybe":
        case "Task":
          walk(this.interner.intern(this.interner.resolve(this.innerTypeIdOf(repr))));
          return;
        case "Sum":
          for (const arm of repr.arms) {
            walk(arm);
          }
          return;
        case "Struct":
        case "Union": {
          const key: string = `d${repr.defId as number}`;
          if (seen.has(key)) {
            return;
          }
          seen.add(key);
          out.push(tid);
          const sig: Signature = this.checker.signatureOf(repr.defId);
          for (let fieldIndex: number = 0; fieldIndex < sig.fields.length; fieldIndex += 1) {
            const field = sig.fields[fieldIndex]!;
            const instantiated: TypeRepr = this.layout.instantiatedFieldType(
              repr.defId,
              repr.args,
              field.ty,
              fieldIndex,
            );
            walk(this.interner.intern(instantiated.kind === "Error" ? field.ty : instantiated));
          }
          return;
        }
        case "Enum":
        case "EnumVariant": {
          // Enum payloads live on the parent enum's signature (EnumVariant
          // shares the parent enum's layout per Spec §8.5).
          const enumDefId: DefId = repr.kind === "Enum" ? repr.defId : repr.enumDefId;
          const key: string = `d${enumDefId as number}`;
          if (seen.has(key)) {
            return;
          }
          seen.add(key);
          out.push(tid);
          const sig: Signature = this.checker.signatureOf(enumDefId);
          for (let fieldIndex: number = 0; fieldIndex < sig.fields.length; fieldIndex += 1) {
            const field = sig.fields[fieldIndex]!;
            const instantiated: TypeRepr = this.layout.instantiatedFieldType(
              enumDefId,
              repr.args,
              field.ty,
              fieldIndex,
            );
            walk(this.interner.intern(instantiated.kind === "Error" ? field.ty : instantiated));
          }
          return;
        }
        case "StructRecord":
          for (const fieldTypeId of repr.fields.values()) {
            walk(fieldTypeId);
          }
          return;
        case "Primitive":
        case "Never":
        case "Void":
        case "TypeVar":
        case "Error":
        default:
          return;
      }
    };
    walk(typeId);
    return out;
  }

  /**
   * §17.25 predicate: does `typeId`'s complete C definition embed an
   * opaque type BY VALUE (transitively)? Such typedefs cannot live in
   * the shared workspace header (the opaque is incomplete there) and are
   * deferred to the defining module's translation unit.
   *
   * @param typeId - The type to test.
   * @returns `true` when the type embeds an opaque by value.
   */
  private embedsOpaqueByValue(typeId: import("../common/Types").TypeId): boolean {
    const embedded: readonly import("../common/Types").TypeId[] =
      this.collectByValueEmbeddedTypeIds(typeId, new Set<string>());
    for (const tid of embedded) {
      if (this.interner.resolve(tid).kind === "Opaque") {
        return true;
      }
    }
    return false;
  }

  /**
   * §17.25: defer a typedef whose complete text embeds an opaque by value
   * from the shared header to the defining module's translation unit.
   * Deduplicated by cTypeName (first registration wins). No-ops (leaving
   * the caller to emit into the header as before) when there is no
   * current header-pass module context — the deferral machinery never
   * silently DROPS a typedef.
   *
   * @param typeId  - The deferred typedef's own TypeId.
   * @param record  - Its materialized CTypeRecord.
   * @param comment - Optional leading comment label.
   * @returns `true` when the typedef was deferred.
   */
  private deferTuTypedef(
    typeId: import("../common/Types").TypeId,
    record: import("./CTypeLayout").CTypeRecord,
    comment: string | null,
  ): boolean {
    if (this.currentTypedefModuleId === null || record.typedefText === null) {
      return false;
    }
    const existing: TuDeferredTypedef[] | undefined = this.tuOpaqueEmbeddedTypedefs.get(
      this.currentTypedefModuleId,
    );
    if (existing !== undefined && existing.some((e) => e.cTypeName === record.cTypeName)) {
      return true;
    }
    const entry: TuDeferredTypedef = {
      cTypeName: record.cTypeName,
      lines: record.typedefText.split("\n"),
      comment,
      depTypeIds: this.collectByValueEmbeddedTypeIds(typeId, new Set<string>()).filter(
        (tid: import("../common/Types").TypeId): boolean => {
          const repr: TypeRepr = this.interner.resolve(tid);
          return (
            repr.kind === "Opaque" ||
            repr.kind === "Struct" ||
            repr.kind === "Enum" ||
            repr.kind === "EnumVariant" ||
            repr.kind === "Union" ||
            repr.kind === "StructRecord"
          );
        },
      ),
    };
    if (existing !== undefined) {
      existing.push(entry);
    } else {
      this.tuOpaqueEmbeddedTypedefs.set(this.currentTypedefModuleId, [entry]);
    }
    return true;
  }

  /**
   * §17.25 opaque barrier — defining-module emission.
   *
   * Emits into the defining module's translation unit (before any
   * function definitions):
   *
   *  1. the COMPLETE shell typedef of the module's own `opaque type`
   *     declarations (the shared header keeps only the incomplete
   *     `typedef struct X_s X;` external form), and
   *  2. the complete definitions of every typedef the header pass
   *     deferred because it embeds an opaque BY VALUE (dependency-first:
   *     a deferred dependency's own definition is emitted before its
   *     container).
   *
   * External translation units intentionally cannot see these complete
   * forms: that IS the §17.25 representation barrier. A program that
   * embeds a FOREIGN module's opaque by value fails loudly at the host C
   * compiler (incomplete member/return type), which is the barrier doing
   * its mandated job — never a silent wrong output.
   *
   * @param emitter - The defining module's TU emitter.
   * @param resolved - The defining module.
   */
  private emitModuleOpaqueDefinitions(emitter: CEmitter, resolved: ResolvedModule): void {
    const mid: number = resolved.moduleId;
    // 1. Complete shells for the module's own opaque declarations.
    for (const defId of resolved.topLevelDefIds) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined || entry.kind !== "opaqueType") {
        continue;
      }
      const sig: Signature = this.checker.signatureOf(defId);
      if (this.isUnspecializedGenericTemplate(sig)) {
        continue;
      }
      const typeId = this.interner.intern(sig.selfType);
      const selfRepr: TypeRepr = this.interner.resolve(typeId);
      if (selfRepr.kind === "TypeVar") {
        continue;
      }
      const record = this.layout.layoutOf(typeId);
      if (!record.requiresTypedef || record.typedefText === null) {
        continue;
      }
      if (this.layout.isEmitted(record.cTypeName)) {
        continue;
      }
      this.layout.markEmitted(record.cTypeName);
      emitter.appendComment(`TypeDef: ${entry.name} (DefId ${defId}) — defining-module form`);
      for (const line of record.typedefText.split("\n")) {
        emitter.appendRaw(line);
      }
      emitter.appendBlank();
      this.typedefCount += 1;
    }
    // 2. Deferred opaque-embedding typedefs owned by this module.
    const deferred: readonly TuDeferredTypedef[] | undefined =
      this.tuOpaqueEmbeddedTypedefs.get(mid);
    if (deferred === undefined || deferred.length === 0) {
      return;
    }
    const emittedHere: Set<string> = new Set<string>();
    const emitEntry = (entry: TuDeferredTypedef, visiting: Set<string>): void => {
      if (emittedHere.has(entry.cTypeName) || visiting.has(entry.cTypeName)) {
        return;
      }
      visiting.add(entry.cTypeName);
      // Dependency-first: by-value embedded composites/shells that are
      // themselves deferred (or this module's opaques) must precede.
      for (const depTid of entry.depTypeIds) {
        const depRepr: TypeRepr = this.interner.resolve(depTid);
        if (depRepr.kind === "Opaque") {
          continue; // same-module shells were emitted in step 1
        }
        const depRecord = this.layout.layoutOf(depTid);
        const depEntry: TuDeferredTypedef | undefined = deferred.find(
          (e) => e.cTypeName === depRecord.cTypeName,
        );
        if (depEntry !== undefined) {
          emitEntry(depEntry, visiting);
        }
      }
      if (this.layout.isEmitted(entry.cTypeName)) {
        return;
      }
      this.layout.markEmitted(entry.cTypeName);
      if (entry.comment !== null) {
        emitter.appendComment(entry.comment);
      }
      for (const line of entry.lines) {
        emitter.appendRaw(line);
      }
      emitter.appendBlank();
      this.typedefCount += 1;
      emittedHere.add(entry.cTypeName);
    };
    for (const entry of deferred) {
      emitEntry(entry, new Set<string>());
    }
  }

  /**
   * Recursively emit typedefs for a single TypeId and all of its
   * structural dependencies (field types, inner types, etc.).
   *
   * Used by {@link emitModuleTypedefs} to ensure that all typedefs
   * required by a struct's fields are emitted into the shared
   * workspace header BEFORE the struct's own typedef is emitted.
   *
   * @param emitter - The C emitter to write to.
   * @param typeId  - The TypeId whose typedefs should be emitted.
   */
  private emitDependentTypedefs(emitter: CEmitter, typeId: import("../common/Types").TypeId): void {
    const demandRepr: import("../common/Types").TypeRepr = this.interner.resolve(typeId);
    if (demandRepr.kind === "Error") {
      const walk: string =
        this.typedefDemandStack.length > 0 ? ` during ${this.typedefDemandStack.join(" / ")}` : "";
      this.reportIce("F0906", `emitDependentTypedefs of Error TypeId ${typeId as number}${walk}`);
      return;
    }
    const walkLabel: string =
      demandRepr.kind === "Struct" ||
      demandRepr.kind === "Enum" ||
      demandRepr.kind === "Union" ||
      demandRepr.kind === "Opaque"
        ? `${demandRepr.kind} ${this.defTable.lookup(demandRepr.defId)?.name ?? "?"}`
        : demandRepr.kind;
    this.typedefDemandStack.push(walkLabel);
    try {
      if (demandRepr.kind === "TypeVar" || this.layout.isGenericTemplateType(typeId)) {
        this.reportIce(
          "F0907",
          `emitDependentTypedefs demanded C layout of generic template kind=${demandRepr.kind} TypeId ${typeId as number}`,
        );
        return;
      }
      const record = this.layout.layoutOf(typeId);
      if (this.layout.isEmitted(record.cTypeName) || this.visitingTypedefs.has(record.cTypeName)) {
        return;
      }
      // §17.25 opaque barrier: an Opaque repr's complete shell is NEVER
      // emitted from a dependency walk into the shared header — external
      // translation units keep only the incomplete §17.25 forward
      // declaration, and the defining module's TU carries the complete
      // shell (emitted by {@link emitModuleOpaqueDefinitions}).
      if (demandRepr.kind === "Opaque") {
        return;
      }
      // §17.25: a typedef whose complete text embeds an opaque BY VALUE
      // cannot be defined in the shared header (its member would be
      // incomplete there) — defer its complete definition to the defining
      // module's TU.
      if (this.embedsOpaqueByValue(typeId)) {
        this.deferTuTypedef(typeId, record, null);
        return;
      }
      this.visitingTypedefs.add(record.cTypeName);
      try {
        // For composite types, recursively emit the inner types first.
        // This ensures dependencies are declared before the dependent type.
        const repr: import("../common/Types").TypeRepr = record.repr;
        switch (repr.kind) {
          case "MutBypass":
          case "Maybe":
          case "Task":
            // These have a single inner TypeId that must be emitted first.
            // The inner TypeId is recovered by re-interning the inner TypeRepr.
            this.emitDependentTypedefs(
              emitter,
              this.interner.intern(this.interner.resolve(this.innerTypeIdOf(repr))),
            );
            break;
          case "Span":
            this.emitDependentTypedefs(
              emitter,
              this.interner.intern(this.interner.resolve(repr.elem)),
            );
            break;
          case "Array":
            this.emitDependentTypedefs(
              emitter,
              this.interner.intern(this.interner.resolve(repr.elem)),
            );
            break;
          case "Ref":
            this.emitDependentTypedefs(
              emitter,
              this.interner.intern(this.interner.resolve(repr.inner)),
            );
            break;
          case "Ptr":
            this.emitDependentTypedefs(
              emitter,
              this.interner.intern(this.interner.resolve(repr.inner)),
            );
            break;
          case "Tuple":
            for (const elem of repr.elems) {
              this.emitDependentTypedefs(emitter, elem);
            }
            break;
          case "Fn":
            for (const p of repr.params) {
              this.emitDependentTypedefs(emitter, p);
            }
            this.emitDependentTypedefs(emitter, repr.ret);
            for (const r of repr.raises) {
              this.emitDependentTypedefs(emitter, r);
            }
            break;
          case "Sum":
            for (const a of repr.arms) {
              this.emitDependentTypedefs(emitter, a);
            }
            break;
          case "Struct":
          case "Enum":
          case "EnumVariant":
          case "Union":
          case "Opaque": {
            // For generic user-defined aggregate types, recursively emit
            // the generic arg types first. EnumVariant shares its parent
            // enum's layout (per Spec §8.5 line 697, isolated variants
            // are always injected into the parent enum at the first
            // binding boundary), so the same dependency-walk applies.
            for (const arg of repr.args) {
              // Const-generic encodings are `Array { elem: Void, length: N }`,
              // not C types; walking them would emit dummy array typedefs.
              if (this.checker.decodeConstArg(arg) !== null) {
                continue;
              }
              this.emitDependentTypedefs(emitter, arg);
            }
            if (repr.kind === "Struct" || repr.kind === "Union") {
              const sig: Signature = this.checker.signatureOf(repr.defId);
              for (let fieldIndex: number = 0; fieldIndex < sig.fields.length; fieldIndex += 1) {
                const field = sig.fields[fieldIndex]!;
                // Phase 4: emit the INSTANTIATED field type (with TypeVars
                // substituted and const-dependent array lengths folded) so
                // the typedef referenced by the struct body (e.g.
                // `aster_Array_float_16_t`) is defined. Emitting the raw
                // generic field type (e.g. `aster_Array_void__0_t` with the
                // 0n sentinel) would leave the instantiation's field-type
                // reference undefined.
                const instantiatedField: import("../common/Types").TypeRepr =
                  this.layout.instantiatedFieldType(repr.defId, repr.args, field.ty, fieldIndex);
                if (instantiatedField.kind === "Error") {
                  if (
                    this.checker.defHasPendingTypeUnquotes(repr.defId) &&
                    !this.checker.specializedStructFieldsOf(repr.defId, repr.args).ok
                  ) {
                    continue;
                  }
                  this.reportIce(
                    "F0906",
                    `Error-typed field ${field.name} on ${this.defTable.lookup(repr.defId)?.name ?? "?"} (DefId ${repr.defId as number})`,
                  );
                  return;
                }
                this.emitDependentTypedefs(emitter, this.interner.intern(instantiatedField));
              }
            }
            break;
          }
          case "StructRecord":
            for (const fieldTypeId of repr.fields.values()) {
              this.emitDependentTypedefs(emitter, fieldTypeId);
            }
            break;
          case "Any":
            // Existential types have one inner typedef dependency: a
            // GENERIC interface instance (`any Source[U32]`) references
            // its per-instance vtable typedef (§19 argument-fingerprinted
            // name), so that typedef must exist before the existential
            // struct is read. Emitted here (and deduplicated through the
            // layout's emitted set) so every walk that reaches the
            // existential — workspace-header signature walks and
            // per-TU local walks alike — carries the definition.
            for (const iface of repr.interfaces) {
              if (iface.args.length > 0) {
                this.vtableBuilder.emitInstanceVtableTypedef(emitter, iface.defId, iface.args);
              }
            }
            break;
          case "Primitive":
          case "Never":
          case "Void":
          case "Error":
          case "TypeVar":
            // No recursive dependencies.
            break;
        }
        if (record.typedefText === null) {
          // When `requiresTypedef === false`, the cTypeName is either a
          // primitive (e.g. `int32_t`, defined by system headers), a
          // pointer (e.g. `T*`, no typedef needed), or a forward-
          // declaration placeholder returned by `CTypeLayout.layoutOpaque`
          // when an `Opaque<X>` placeholder refers to a struct/enum/union
          // mid-layout at this very moment. In the last case, calling
          // `markEmitted(cTypeName)` here would prevent the full struct
          // typedef from being emitted afterward by the outer
          // `emitModuleTypedefs` pass. Skip the mark so the full typedef
          // can still be emitted.
          if (record.requiresTypedef) {
            this.layout.markEmitted(record.cTypeName);
          }
          return;
        }
        if (!record.requiresTypedef) {
          // Same rationale as above: a record that has a typedefText but
          // `requiresTypedef === false` should NOT be emitted (and should
          // NOT mark its cTypeName as emitted). This branch is not reached
          // by any code path in the present implementation, but is guarded
          // here for defensive symmetry with the `typedefText === null`
          // branch.
          return;
        }
        this.layout.markEmitted(record.cTypeName);
        emitter.appendComment(`Dependent typedef: ${record.cTypeName}`);
        for (const line of record.typedefText.split("\n")) {
          emitter.appendRaw(line);
        }
        emitter.appendBlank();
        this.typedefCount += 1;
      } finally {
        this.visitingTypedefs.delete(record.cTypeName);
      }
    } finally {
      this.typedefDemandStack.pop();
    }
  }

  /**
   * Extract the inner TypeId from a single-inner TypeRepr variant.
   *
   * @param repr - The TypeRepr (must be MutBypass, Maybe, or Task).
   * @returns The inner TypeId.
   */
  private innerTypeIdOf(
    repr: import("../common/Types").TypeRepr,
  ): import("../common/Types").TypeId {
    if (repr.kind === "MutBypass" || repr.kind === "Maybe") {
      return repr.inner;
    }
    if (repr.kind === "Task") {
      return repr.result;
    }
    this.reportIce("F0906", `innerTypeIdOf applied to ${repr.kind}`);
    return this.interner.intern({ kind: "Void" });
  }

  /**
   * Emit all function `extern` prototypes for a single module into
   * the shared workspace header.
   *
   * Functions are declared `extern` (NOT static) so they can be
   * referenced from any translation unit that includes this header.
   */
  private emitModuleFunctionPrototypes(emitter: CEmitter, resolved: ResolvedModule): void {
    const emitFunProto = (defId: DefId): void => {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined) {
        return;
      }
      if (entry.kind !== "function") {
        return;
      }
      const sig: Signature = this.checker.signatureOf(defId);
      // Generic templates and compile-time-only items (`meta fun`,
      // `@intrinsic`) are not C symbols (Master Plan §15.4 / §16 /
      // §17.20). `const fun` is dual-execution (Spec §6.4.1) and
      // MUST receive a prototype so runtime callees resolve.
      if (this.isUnspecializedGenericTemplate(sig) || this.isCompileTimeOnlyFunction(defId, sig)) {
        return;
      }
      const mangledName: string =
        entry.kind === "function"
          ? this.mangleFunctionName(defId, resolved.namespace, entry.name)
          : mangleName({
              modulePath: resolved.namespace,
              itemName: entry.name,
              typeArgFingerprints: [],
              witnessShort: null,
            });
      let returnType: string;
      if (this.checker.isAsyncFunction(defId)) {
        returnType = this.taskCTypeForAsyncSignature(sig);
      } else if (sig.raises.length > 0) {
        const okTid = this.interner.intern(sig.returnType ?? { kind: "Void" });
        const errTid = this.interner.intern(sig.raises[0]!);
        const resultRecord = this.layout.registerResultType(okTid, errTid);
        returnType = resultRecord.cTypeName;
      } else {
        returnType = this.returnTypeNameOf(sig.returnType);
      }
      const paramTypes: string[] = sig.params.map((p) => this.typeNameOf(p.ty));
      const paramList: string = paramTypes.length > 0 ? paramTypes.join(", ") : "void";
      emitter.appendLine(`extern ${returnType} ${mangledName}(${paramList});`);
    };
    // Top-level functions.
    for (const defId of resolved.topLevelDefIds) {
      emitFunProto(defId);
    }
    // Extend instance methods (conformance/extend blocks). These are
    // NOT in topLevelDefIds but ARE emitted as C functions in their
    // defining translation unit. Without prototypes in the workspace
    // header, cross-module calls to extend methods produce "implicit
    // declaration" errors at C compile time.
    for (const defId of resolved.extendInstanceMethodDecls.keys()) {
      emitFunProto(defId);
    }
    for (const defId of resolved.extendStaticMethodDecls.keys()) {
      emitFunProto(defId);
    }
    // Specialized monomorphizations owned by this module.
    for (const mono of this.specializedMonoResults) {
      if ((this.namespaceOf(mono.sourceDefId) ?? "") !== resolved.namespace) {
        continue;
      }
      if (!this.shouldEmitSpecializedMono(mono)) {
        continue;
      }
      this.emitMonoPrototype(emitter, mono, true);
    }
  }

  /**
   * Emit an `extern` prototype for a specialized MonoIr function.
   *
   * @param emitter  - Workspace header or TU emitter.
   * @param mono     - Specialized monomorphization result.
   * @param isHeader - Whether emitter is the shared workspace header.
   */
  private emitMonoPrototype(emitter: CEmitter, mono: MonoResult, isHeader: boolean = false): void {
    if (mono.mir.body === null) {
      return;
    }
    if (!this.shouldEmitSpecializedMono(mono)) {
      return;
    }
    const mangledName: string = this.mangleMonoFunctionName(mono);
    const sig: Signature = this.checker.signatureOf(mono.sourceDefId);
    const body: MirBody = mono.mir.body;
    let returnType: string;
    if (this.checker.isAsyncFunction(mono.sourceDefId)) {
      const payloadTid: TypeId =
        body.locals.length > 0
          ? body.locals[0]!.type
          : this.interner.intern(sig.returnType ?? { kind: "Void" });
      if (isHeader) {
        this.emitDependentTypedefs(
          emitter,
          this.interner.intern({ kind: "Task", result: payloadTid }),
        );
      }
      returnType = this.taskCTypeForPayload(payloadTid);
    } else if (sig.raises.length > 0) {
      const okTid =
        body.locals.length > 0
          ? body.locals[0]!.type
          : this.interner.intern(sig.returnType ?? { kind: "Void" });
      const errTid = this.interner.intern(sig.raises[0]!);
      if (isHeader) {
        this.emitDependentTypedefs(emitter, okTid);
        this.emitDependentTypedefs(emitter, errTid);
      }
      const resultRecord = this.layout.registerResultType(okTid, errTid);
      returnType = resultRecord.cTypeName;
    } else if (body.locals.length > 0) {
      if (isHeader) {
        this.emitDependentTypedefs(emitter, body.locals[0]!.type);
      }
      returnType = this.returnTypeNameOf(this.interner.resolve(body.locals[0]!.type));
    } else {
      if (isHeader && sig.returnType !== null) {
        this.emitDependentTypedefs(emitter, this.interner.intern(sig.returnType));
      }
      returnType = this.returnTypeNameOf(sig.returnType);
    }
    const paramTypes: string[] = [];
    for (let i: number = 0; i < body.argCount; i += 1) {
      const local = body.locals[i + 1];
      if (local === undefined) {
        continue;
      }
      // Extend methods on generic types may have self-param MIR
      // types as `Struct(Task, [])` or `Opaque(Task, [])` with empty
      // args (the generic param was not recorded as an arg).  When
      // the mono has type substitutions and the signature carries the
      // same defId with populated args, substitute the mono's type
      // args so the prototype matches the caller's concrete type.
      // Also handles `Ref<Struct<Task, []>>` (the common case for
      // `self: mut Task[T]` parameters) by unwrapping one Ref layer.
      let paramType: TypeId = local.type;
      const paramRepr: TypeRepr = this.interner.resolve(paramType);
      let innerRepr: TypeRepr = paramRepr;
      const isRefParam: boolean = innerRepr.kind === "Ref" || innerRepr.kind === "Ptr";
      const isMutableRef: boolean =
        paramRepr.kind === "Ref" && paramRepr.kind === "Ref" ? paramRepr.mutable : false;
      if (isRefParam) {
        const innerTypeId: TypeId = (paramRepr as { inner: TypeId }).inner;
        innerRepr = this.interner.resolve(innerTypeId);
      }
      const isAggregate: boolean =
        innerRepr.kind === "Opaque" ||
        innerRepr.kind === "Struct" ||
        innerRepr.kind === "Enum" ||
        innerRepr.kind === "Union";
      const innerDefId: number | undefined = isAggregate
        ? (innerRepr as { defId: number }).defId
        : undefined;
      // Check whether any arg in the inner type resolves to a
      // TypeVar whose id is a key in the mono's substitution map.
      // The map keys are DefIds (generic param / TypeVar ids),
      // while the args are TypeIds (interner indices), so we must
      // resolve each arg to check.
      const innerArgs: TypeId[] = isAggregate ? (innerRepr as { args: TypeId[] }).args : [];
      // Check whether the inner aggregate type has TypeVar args that
      // need substitution.  This can happen in two forms:
      //   (a) args contain TypeVar TypeIds whose ids are keys in the
      //       mono substitution map (the normal case for source-built MIR),
      //   (b) args are empty but the aggregate's own signature is generic
      //       (the AMU-loaded case where the MIR local references the
      //       generic definition with no args recorded — the TypeVar was
      //       not materialized as an arg TypeId in the serialized MIR).
      // A non-generic aggregate (`UnstableSmallSort` has no type
      // parameters) is already concrete. Treating every empty argument
      // list as form (b) would stamp the enclosing function's type
      // arguments onto that aggregate and emit a typedef no caller
      // produces.
      const aggregateIsGeneric: boolean =
        innerDefId !== undefined &&
        this.checker.signatureOf(innerDefId as DefId).genericParams.length > 0;
      const hasUnsubstitutedArg: boolean =
        isAggregate &&
        mono.substs.types.size > 0 &&
        (innerArgs.some((arg: TypeId) => {
          const argRepr: TypeRepr = this.interner.resolve(arg);
          return argRepr.kind === "TypeVar" && mono.substs.types.has(argRepr.id);
        }) ||
          (innerArgs.length === 0 && aggregateIsGeneric));
      if (isAggregate && hasUnsubstitutedArg) {
        // For function signatures, selfType is the Fn type (the
        // function's own type), not the type of the self parameter.
        // Extend methods on generic types (e.g. `extend Task do pub
        // fun cancel(self: mut Task[T]) ...`) need the self-parameter's
        // type as the substitution template.  Fall back to the first
        // param's inner type when selfType is not an aggregate.
        let selfRepr: TypeRepr = sig.selfType;
        const selfIsAggregate: boolean =
          selfRepr.kind === "Opaque" ||
          selfRepr.kind === "Struct" ||
          selfRepr.kind === "Enum" ||
          selfRepr.kind === "Union";
        if (!selfIsAggregate && sig.params.length > 0) {
          let candidateRepr: TypeRepr = sig.params[0]!.ty;
          if (candidateRepr.kind === "Ref" || candidateRepr.kind === "Ptr") {
            candidateRepr = this.interner.resolve((candidateRepr as { inner: TypeId }).inner);
          }
          const candIsAggregate: boolean =
            candidateRepr.kind === "Opaque" ||
            candidateRepr.kind === "Struct" ||
            candidateRepr.kind === "Enum" ||
            candidateRepr.kind === "Union";
          if (candIsAggregate && (candidateRepr as { args: TypeId[] }).args.length >= 0) {
            selfRepr = candidateRepr;
          }
        }
        const selfDefId: number | undefined =
          selfRepr.kind === "Opaque" ||
          selfRepr.kind === "Struct" ||
          selfRepr.kind === "Enum" ||
          selfRepr.kind === "Union"
            ? (selfRepr as { defId: number }).defId
            : undefined;
        const selfArgs: TypeId[] =
          selfRepr.kind === "Opaque" ||
          selfRepr.kind === "Struct" ||
          selfRepr.kind === "Enum" ||
          selfRepr.kind === "Union"
            ? (selfRepr as { args: TypeId[] }).args
            : [];
        // For the empty-args (AMU) case, the inner type's args are
        // empty but the mono carries substitutions for the
        // signature's generic params. Build a template type from
        // the inner defId + generic params, then substitute.
        const selfMatchesInner: boolean =
          selfDefId !== undefined &&
          selfDefId === innerDefId &&
          (selfArgs.length > 0 || sig.genericParams.length > 0);
        if (selfMatchesInner) {
          const substMap: Map<number, TypeId> = new Map();
          for (const [tvId, concreteId] of mono.substs.types) {
            substMap.set(tvId, concreteId);
          }
          // Use the signature's self-type as template when it has
          // args; otherwise build from inner defId + genericParams.
          let template: TypeRepr;
          if (selfArgs.length > 0) {
            template = selfRepr;
          } else if (sig.genericParams.length > 0 && innerDefId !== undefined) {
            const tvArgs: TypeId[] = sig.genericParams.map((gp: DefId): TypeId =>
              this.interner.intern({ kind: "TypeVar", id: gp }),
            );
            template = {
              kind: innerRepr.kind,
              defId: innerDefId,
              args: tvArgs,
            } as TypeRepr;
          } else {
            template = selfRepr;
          }
          const substituted: TypeRepr = this.layout.substituteTypeVarsForCodegen(
            template,
            substMap,
          );
          if (isRefParam) {
            const refKind: "Ref" | "Ptr" = paramRepr.kind === "Ref" ? "Ref" : "Ptr";
            paramType = this.interner.intern({
              kind: refKind,
              inner: this.interner.intern(substituted),
              mutable: isMutableRef,
            });
          } else {
            paramType = this.interner.intern(substituted);
          }
        }
      }
      this.emitDependentTypedefs(emitter, paramType);
      paramTypes.push(this.typeNameOf(this.interner.resolve(paramType)));
    }
    const paramList: string = paramTypes.length > 0 ? paramTypes.join(", ") : "void";
    emitter.appendLine(`extern ${returnType} ${mangledName}(${paramList});`);
  }

  /**
   * Find the original AST {@link ConstDecl} or {@link StaticDecl} for a
   * top-level const/static DefId by walking the resolved module's raw
   * modules and matching the source name.
   *
   * Used by {@link emitModuleConstStaticDecls} and
   * {@link emitModuleConstStaticDefinitions} to recover the AST-level
   * visibility (`pub` modifier) and, for `static`, the `mutable` flag
   * (`var static`), which determine the C linkage and constness
   * (Master Plan §17.18).
   *
   * @param resolved - The resolved module.
   * @param name     - The source-level name of the const/static.
   * @returns The AST decl, or `NotFound` if not found.
   */
  private findConstStaticAstDecl(
    resolved: ResolvedModule,
    name: string,
  ): LookupResult<ConstDecl | StaticDecl> {
    for (const rawMod of resolved.rawModules) {
      for (const decl of rawMod.decls) {
        if (decl.kind !== "Const" && decl.kind !== "Static") {
          continue;
        }
        const declName: string = decl.name.kind === "Name" ? decl.name.name : "";
        if (declName === name) {
          return ok<ConstDecl | StaticDecl, NotFound>(decl);
        }
      }
    }
    return notFound<ConstDecl | StaticDecl>();
  }

  /**
   * Determine whether a const/static AST decl is `pub` (public visibility),
   * which requires external C linkage so other translation units can
   * reference the symbol (Master Plan §17.18).
   *
   * @param decl - The AST ConstDecl or StaticDecl.
   * @returns `true` iff the decl carries a `pub` visibility modifier.
   */
  private isConstStaticPub(decl: ConstDecl | StaticDecl): boolean {
    for (const mod of decl.modifiers) {
      if (mod.kind === "Visibility" && mod.visibility.kind === "Public") {
        return true;
      }
    }
    return false;
  }

  /**
   * Whether the top-level const/static item `name` of `resolved` is `pub`
   * (external C linkage, Master Plan §17.18).
   *
   * Source-resolved modules read the AST modifier. An AMU-primed module has
   * no AST, so the §6.1 tier its dependency contract recorded on the
   * module-scope binding decides instead.
   *
   * @param resolved - The resolved module that declares the item.
   * @param name     - The source-level name of the const/static.
   * @returns `true` iff the item is `pub`.
   */
  private isConstStaticItemPublic(resolved: ResolvedModule, name: string): boolean {
    const astDecl: LookupResult<ConstDecl | StaticDecl> = this.findConstStaticAstDecl(
      resolved,
      name,
    );
    if (astDecl.ok) {
      return this.isConstStaticPub(astDecl.value);
    }
    return resolved.moduleScope.lookupLocal("value", name)?.visibility === "public";
  }

  /**
   * Whether `defId` denotes a top-level `constant` (immutable const item)
   * DefTable entry. Used as the safety predicate for the MirCleanup
   * const-item materialization retargeting pass: `Constant(GlobalRef)`
   * MIR operands also encode statically resolved direct callees (Phase 7
   * item 1), so only `constant` entries may be treated as item
   * references.
   *
   * @param defId - The DefId to classify.
   * @returns `true` when the entry exists and is a `constant`.
   */
  private isConstItemDefId(defId: DefId): boolean {
    const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
    return entry !== undefined && entry.kind === "constant";
  }

  /**
   * Const/static DefIds that C emission will materialize as objects
   * (Master Plan §5 / §17.18). Non-`pub` consts that never appear as
   * a MIR `GlobalRef` have no runtime storage (Spec §6.3). `static`
   * and `pub const` always have storage. The codegen query demands
   * `ctfe_eval` for these DefIds only.
   *
   * @returns DefIds whose initializers must be `ctfe_eval`'d.
   */
  public collectEmittedConstStaticDefIds(): readonly DefId[] {
    const out: DefId[] = [];
    const seen: Set<number> = new Set();
    for (const resolved of this.resolvedModules.values()) {
      const referenced: Set<number> = this.collectReferencedGlobalRefDefIds(resolved);
      for (const defId of resolved.topLevelDefIds) {
        if (seen.has(defId)) {
          continue;
        }
        const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
        if (entry === undefined) {
          continue;
        }
        if (entry.kind !== "constant" && entry.kind !== "static") {
          continue;
        }
        const isPub: boolean = this.isConstStaticItemPublic(resolved, entry.name);
        if (entry.kind === "constant" && !isPub && !referenced.has(defId)) {
          continue;
        }
        seen.add(defId);
        out.push(defId);
      }
    }
    return out;
  }

  /**
   * Emit all top-level `const` and `static` declarations for a
   * single module into the shared workspace header.
   */
  private emitModuleConstStaticDecls(emitter: CEmitter, resolved: ResolvedModule): void {
    for (const defId of resolved.topLevelDefIds) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined) {
        continue;
      }
      if (entry.kind !== "constant" && entry.kind !== "static") {
        continue;
      }
      // Master Plan §17.18: non-pub const/static compile to C `static`
      // (internal linkage). Only `pub` declarations get an `extern`
      // prototype in the shared workspace header so other translation
      // units can reference the symbol. Non-pub decls are invisible to
      // other TUs (Namespace Firewall, Spec §6.1).
      const isPub: boolean = this.isConstStaticItemPublic(resolved, entry.name);
      if (!isPub) {
        continue;
      }
      const sig: Signature = this.checker.signatureOf(defId);
      const cTypeName: string = this.typeNameOf(sig.selfType);
      const mangledName: string = mangleName({
        modulePath: resolved.namespace,
        itemName: entry.name,
        typeArgFingerprints: [],
        witnessShort: null,
      });
      if (entry.kind === "constant") {
        emitter.appendLine(`extern const ${cTypeName} ${mangledName};`);
      } else {
        emitter.appendLine(`extern ${cTypeName} ${mangledName};`);
      }
    }
  }

  /**
   * Emit all `extern "C"` FFI prototypes for a single module into
   * the shared workspace header.
   */
  private emitModuleExternDecls(emitter: CEmitter, resolved: ResolvedModule): void {
    for (const rawMod of resolved.rawModules) {
      for (const decl of rawMod.decls) {
        if (decl.kind !== "Extern") {
          continue;
        }
        for (const item of decl.decls) {
          if (item.kind === "Fun" && item.name.kind === "Name") {
            const externName: string = item.name.name;
            // Skip emission for any name that's already declared by the
            // C standard library headers (stdlib.h, string.h, stdio.h,
            // setjmp.h, stdint.h, stddef.h, stdbool.h) or by Aster's
            // own runtime headers (aster_prelude.h, aster_executor.h,
            // aster_atomics.h). Re-declaring these names with our own
            // prototype (e.g. `extern int malloc();`) produces
            // `conflicting types` errors at C compile time.
            if (isExternallyDeclaredName(externName)) {
              emitter.appendComment(
                `extern "C" ${externName}: suppressed (already declared by system/runtime header)`,
              );
              continue;
            }
            const defId: DefId | undefined = this.findDefIdByNameInModule(externName, resolved);
            if (defId === undefined) {
              emitter.appendLine(`extern int ${externName}(); /* extern C (unresolved) */`);
              continue;
            }
            const sig: Signature = this.checker.signatureOf(defId);
            const returnType: string = this.returnTypeNameOf(sig.returnType);
            const paramTypes: string[] = sig.params.map((p) => this.typeNameOf(p.ty));
            const paramList: string = paramTypes.length > 0 ? paramTypes.join(", ") : "void";
            emitter.appendLine(`extern ${returnType} ${externName}(${paramList});`);
          }
        }
      }
    }
  }

  /**
   * Emit synthesized `TypeInfo` vtables and accessor functions for
   * every struct / enum / union in a single module whose signature
   * carries the `@derive(RuntimeInfo)` attribute (Spec §17.3 —
   * "Reflection and Opt-In Runtime Metadata").
   *
   * For each such type, this method emits three C constructs into the
   * type's defining translation unit (NOT the shared workspace header,
   * since the data is definition, not declaration):
   *
   *   1. A `static const aster_FieldInfo_t[<N>]` array describing
   *      each declared field's source name, byte offset, and byte size.
   *   2. A `static const aster_TypeInfo_t` global carrying the type
   *      name, field_count, and a pointer+length over the FieldInfo
   *      array. Surface `.fields().len` reads are projected onto
   *      `fields_len` by CExprLowering.
   *   3. A `<mangled>__type_info()` accessor function that returns
   *      the `aster_TypeInfo_t` value by copy. The function is
   *      `extern`-visible so cross-module callers (resolved by the
   *      CfgBuilder's `extractCalleeDefId` and the CExprLowering's
   *      `lowerCall` via the `typeInfoAccessorCallees` set) can
   *      reference it by its mangled symbol name.
   *
   * The C struct layout (`aster_TypeInfo_t` with `name`, `field_count`,
   * `fields_ptr`, and `fields_len`) matches Spec §17.3. The body
   * typechecker still models the return as
   * `StructRecord { fields: Span[U8] }` so MIR locals stay typecheckable;
   * CTypeLayout aliases that record to `aster_TypeInfo_t`, and field
   * projection reconstructs an `aster_bytes_t` view from
   * `fields_ptr`/`fields_len`.
   */
  private emitModuleTypeInfoVtables(emitter: CEmitter, resolved: ResolvedModule): void {
    for (const defId of resolved.topLevelDefIds) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined) {
        continue;
      }
      if (entry.kind !== "struct" && entry.kind !== "enum" && entry.kind !== "union") {
        continue;
      }
      const sig: Signature = this.checker.signatureOf(defId);
      if (!signatureHasDeriveRuntimeInfo(sig) || this.isUnspecializedGenericTemplate(sig)) {
        continue;
      }
      // Synthesize the FieldInfo array. Only struct / union fields
      // have meaningful byte offsets and sizes from the signature
      // (enums carry variant payload field metadata, not byte-layout
      // offsets — for enums we emit zero-offset/zero-size placeholder
      // entries since variant payloads are discriminator-tagged
      // unions, not fixed-layout structs).
      const fieldCount: number = sig.fields.length;
      const modulePath: string = resolved.namespace;
      const accessorName: string = mangleTypeInfoAccessorName(modulePath, entry.name);
      const fieldInfoArrayName: string = `${accessorName}__fields`;
      const typeInfoGlobalName: string = `${accessorName}__data`;
      emitter.appendComment(
        `@derive(RuntimeInfo) vtable for ${entry.name} (DefId ${defId}) — Spec §17.3`,
      );
      // 1. FieldInfo array.
      if (fieldCount === 0) {
        // Empty array — emit a 1-byte placeholder so the pointer is
        // non-null (C prohibits zero-length arrays under ISO C11,
        // though GCC/Clang support them as an extension).
        emitter.appendLine(`static const aster_FieldInfo_t ${fieldInfoArrayName}[1] = {`);
        emitter.appendLine(`    { (aster_text_t){ (uint8_t*)"<empty>", 7 }, 0, 0 },`);
        emitter.appendLine(`};`);
      } else {
        emitter.appendLine(
          `static const aster_FieldInfo_t ${fieldInfoArrayName}[${fieldCount}] = {`,
        );
        for (const field of sig.fields) {
          const fieldNameBytes: string = this.internStringLiteral(field.name);
          emitter.appendLine(
            `    { (aster_text_t){ (uint8_t*)${fieldNameBytes}, ${utf8ByteLength(field.name)} }, ${field.offset}, ${this.layout.layoutOf(this.interner.intern(field.ty)).sizeOf} },`,
          );
        }
        emitter.appendLine(`};`);
      }
      // 2. TypeInfo global (name + field_count + FieldInfo span).
      const typeNameBytes: string = this.internStringLiteral(entry.name);
      emitter.appendLine(`static const aster_TypeInfo_t ${typeInfoGlobalName} = {`);
      emitter.appendLine(
        `    (aster_text_t){ (uint8_t*)${typeNameBytes}, ${utf8ByteLength(entry.name)} },`,
      );
      emitter.appendLine(`    ${fieldCount},`);
      emitter.appendLine(`    (aster_FieldInfo_t*)${fieldInfoArrayName},`);
      emitter.appendLine(`    ${fieldCount},`);
      emitter.appendLine(`};`);
      // 3. Accessor function — returns the TypeInfo value by copy.
      // The void parameter list is explicit so the prototype matches
      // K&R-style C callers as well as strict-prototype C compilers.
      emitter.appendLine(`aster_TypeInfo_t ${accessorName}(void) {`);
      emitter.appendLine(`    return ${typeInfoGlobalName};`);
      emitter.appendLine(`}`);
      emitter.appendBlank();
    }
  }

  /**
   * Intern a source-level string as a workspace-wide string literal
   * and return the C expression that references it.
   *
   * This is used by {@link emitModuleTypeInfoVtables} to materialize
   * field names and type names as UTF-8 string literals accessible
   * from the synthesized `TypeInfo` vtable.
   *
   * @param text - The source-level text to intern.
   * @returns A C string-literal expression (e.g. `"foo"`).
   */
  private internStringLiteral(text: string): string {
    // Emit as a C string literal via the shared UTF-8 byte escaper
    // (three-digit octal escapes for non-printable bytes). Encoding to
    // UTF-8 first keeps non-BMP identifiers correct, and octal escapes
    // cannot merge with a following hex-digit byte the way `\xNN`
    // escapes can under C's longest-match hex-escape rule.
    return escapeCStringLiteral(text);
  }

  /**
   * Emit `extern` prototypes for every synthesized `TypeInfo` accessor
   * function in a single module. Companion to {@link emitModuleTypeInfoVtables}
   * — the prototypes live in the shared workspace header so cross-module
   * callers can resolve the symbol at C compile time, while the
   * definitions live in the type's defining translation unit.
   *
   * Per Spec §17.3, the accessor function has the signature:
   *
   * ```c
   * aster_TypeInfo_t <mangled>__type_info(void);
   * ```
   *
   * It takes no arguments and returns the synthesized `TypeInfo` value
   * by copy. The return type `aster_TypeInfo_t` is defined in
   * `aster_prelude.h` (see {@link PRELUDE_TYPEINFO_VTABLE}).
   */
  private emitModuleTypeInfoPrototypes(emitter: CEmitter, resolved: ResolvedModule): void {
    for (const defId of resolved.topLevelDefIds) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined) {
        continue;
      }
      if (entry.kind !== "struct" && entry.kind !== "enum" && entry.kind !== "union") {
        continue;
      }
      const sig: Signature = this.checker.signatureOf(defId);
      if (!signatureHasDeriveRuntimeInfo(sig) || this.isUnspecializedGenericTemplate(sig)) {
        continue;
      }
      const accessorName: string = mangleTypeInfoAccessorName(resolved.namespace, entry.name);
      emitter.appendLine(
        `extern aster_TypeInfo_t ${accessorName}(void); /* @derive(RuntimeInfo) for ${entry.name} */`,
      );
    }
  }

  /**
   * Emit vtable typedefs for every interface declaration in the
   * workspace.
   *
   * Per Master Plan §17.8 #1, each `interface` declaration compiles to
   * a vtable typedef struct (one function-pointer field per method)
   * plus an existential fat-pointer typedef. Both must be emitted into
   * the shared workspace header so any translation unit that holds an
   * `any Interface` value can resolve the vtable struct type at C
   * compile time.
   */
  private emitInterfaceVtableTypedefs(emitter: CEmitter): void {
    const forwardEmitted: Set<string> = new Set();
    for (const resolved of this.resolvedModules.values()) {
      for (const defId of resolved.topLevelDefIds) {
        const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
        if (entry !== undefined && entry.kind === "interface") {
          const ns: string | undefined = this.namespaceOf(defId);
          const modulePath: string = ns ?? entry.name;
          const existentialTypeName: string = mangleExistentialTypeName(modulePath, entry.name);
          if (!forwardEmitted.has(existentialTypeName)) {
            forwardEmitted.add(existentialTypeName);
            emitter.appendLine(`typedef struct ${existentialTypeName}_s ${existentialTypeName};`);
          }
        }
      }
    }
    const emitted: Set<string> = new Set();
    for (const resolved of this.resolvedModules.values()) {
      for (const defId of resolved.topLevelDefIds) {
        const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
        if (entry === undefined || entry.kind !== "interface") {
          continue;
        }
        const ns: string | undefined = this.namespaceOf(defId);
        const modulePath: string = ns ?? entry.name;
        const vtableTypeName: string = mangleVtableTypeName(modulePath, entry.name);
        if (emitted.has(vtableTypeName)) {
          continue;
        }
        emitted.add(vtableTypeName);
        const sig: Signature = this.checker.signatureOf(defId);
        emitter.appendComment(`Interface vtable: ${modulePath}::${entry.name}`);
        // Unspecialized generic interfaces (`Add[Rhs]` with `Output`, etc.)
        // are templates, not C vtables. Forward-declare the tag so
        // existential fat pointers can name `const vtable_t*` without
        // laying out unsubstituted associated types (Master Plan §15.4 /
        // §17.8). Complete vtables are emitted only when every slot is
        // `Self`-erased or a concrete C type.
        if (!this.layout.interfaceVtableIsCRepresentable(sig)) {
          emitter.appendLine(`typedef struct ${vtableTypeName}_s ${vtableTypeName};`);
          const anyHoleTypeId = this.interner.intern({
            kind: "Any",
            interfaces: [{ defId, args: [] }],
            assocBounds: [],
          });
          this.emitDependentTypedefs(emitter, anyHoleTypeId);
          this.typedefCount += 1;
          continue;
        }
        const fnFields = sig.fields.filter((f) => f.ty.kind === "Fn");
        if (fnFields.length === 0) {
          emitter.appendLine(
            `typedef struct ${vtableTypeName}_s { int _unused; } ${vtableTypeName};`,
          );
        } else {
          for (const field of fnFields) {
            const fieldRepr: TypeRepr = field.ty;
            if (fieldRepr.kind === "Fn") {
              const erasedRet = this.layout.eraseAssociatedTypesForVtable(fieldRepr.ret);
              if (!this.layout.isUnsubstitutedHole(erasedRet)) {
                this.emitDependentTypedefs(emitter, erasedRet);
              }
              for (let i = 1; i < fieldRepr.params.length; i++) {
                const pType: TypeId | undefined = fieldRepr.params[i];
                if (pType !== undefined) {
                  const erasedParam = this.layout.eraseAssociatedTypesForVtable(pType);
                  if (!this.layout.isUnsubstitutedHole(erasedParam)) {
                    this.emitDependentTypedefs(emitter, erasedParam);
                  }
                }
              }
              if (fieldRepr.raises.length > 0) {
                const okTid = this.layout.eraseAssociatedTypesForVtable(fieldRepr.ret);
                const errTid = this.layout.eraseAssociatedTypesForVtable(fieldRepr.raises[0]!);
                if (
                  !this.layout.isUnsubstitutedHole(okTid) &&
                  !this.layout.isUnsubstitutedHole(errTid)
                ) {
                  this.emitDependentTypedefs(emitter, okTid);
                  this.emitDependentTypedefs(emitter, errTid);
                  const resultRecord = this.layout.registerResultType(okTid, errTid);
                  if (!this.layout.isEmitted(resultRecord.cTypeName)) {
                    this.layout.markEmitted(resultRecord.cTypeName);
                    emitter.appendComment(
                      `Result struct for raises interface method: ${field.name}`,
                    );
                    for (const line of resultRecord.typedefText!.split("\n")) {
                      emitter.appendRaw(line);
                    }
                    emitter.appendBlank();
                    this.typedefCount += 1;
                  }
                }
              }
            }
          }
          emitter.beginBlock(`typedef struct ${vtableTypeName}_s`);
          for (const field of fnFields) {
            const methodName: string = sanitizeCIdent(field.name);
            const fieldRepr: TypeRepr = field.ty;
            if (fieldRepr.kind === "Fn") {
              const retCTypeResult = this.layout.vtableOperandCType(fieldRepr.ret);
              if (!retCTypeResult.ok) {
                this.reportIce(
                  "F0907",
                  `interface vtable ${entry.name} method ${field.name} has unsubstituted return type`,
                );
                return;
              }
              let slotRet: string = retCTypeResult.value;
              if (fieldRepr.raises.length > 0) {
                const errCTypeResult = this.layout.vtableOperandCType(fieldRepr.raises[0]!);
                if (!errCTypeResult.ok) {
                  this.reportIce(
                    "F0907",
                    `interface vtable ${entry.name} method ${field.name} has unsubstituted raises type`,
                  );
                  return;
                }
                const retLayoutName: string = slotRet === "void" ? "aster_void_t" : slotRet;
                slotRet = mangleResultTypeName(retLayoutName, errCTypeResult.value);
              }
              const paramCTypes: string[] = ["void* _self"];
              for (let i = 1; i < fieldRepr.params.length; i++) {
                const pType: TypeId | undefined = fieldRepr.params[i];
                if (pType !== undefined) {
                  const pCTypeResult = this.layout.vtableOperandCType(pType);
                  if (!pCTypeResult.ok) {
                    this.reportIce(
                      "F0907",
                      `interface vtable ${entry.name} method ${field.name} has unsubstituted param ${i}`,
                    );
                    return;
                  }
                  paramCTypes.push(`${pCTypeResult.value} _p${i}`);
                }
              }
              emitter.appendLine(
                `${slotRet} (*${methodName})(${paramCTypes.join(", ")}); /* ${field.name} */`,
              );
            }
          }
          emitter.endBlockWith(` ${vtableTypeName};`);
        }
        this.typedefCount += 1;
        // Emit the existential struct typedef (`any_Interface_t`) so that
        // trampolines or function signatures referencing `any Interface`
        // find a complete struct definition in the workspace header.
        const anyTypeId = this.interner.intern({
          kind: "Any",
          interfaces: [{ defId, args: [] }],
          assocBounds: [],
        });
        this.emitDependentTypedefs(emitter, anyTypeId);
      }
    }
  }

  /**
   * Find the DefId for a declaration by name within a single module's
   * scope (preferred over the global DefTable.allEntries scan because
   * the same source name may exist in multiple modules).
   *
   * @param name     - The source-level name.
   * @param resolved - The resolved module to search.
   * @returns The DefId, or `undefined` if not found.
   */
  private findDefIdByNameInModule(name: string, resolved: ResolvedModule): DefId | undefined {
    const typeBinding = resolved.moduleScope.lookupLocal("type", name);
    if (typeBinding !== null) {
      return typeBinding.defId;
    }
    const valueBinding = resolved.moduleScope.lookupLocal("value", name);
    if (valueBinding !== null) {
      return valueBinding.defId;
    }
    const notFound: DefId | undefined = undefined;
    return notFound;
  }

  /**
   * Emit a single module's translation unit.
   *
   * The translation unit consists of:
   *
   *  1. The standard preamble (system includes + runtime includes).
   *  2. The `aster_workspace.h` include (resolves all cross-module
   *     references).
   *  3. Function definitions (NON-static so they're visible to the
   *     linker; the prototype is in `aster_workspace.h`).
   *  4. Top-level `const` and `static` definitions (with initializers).
   *  5. Vtable instances and trampolines.
   *  6. Closure env structs and async state machines.
   *  7. String-literal pools (at file scope, not function scope).
   */
  private emitModuleTranslationUnit(moduleId: ModuleId, pkg: WorkspaceDagPackage): void {
    const moduleEntry: ModuleEntry | undefined = this.workspace.getModule(moduleId);
    if (moduleEntry === undefined) {
      return;
    }
    // §18.5 item 5 per-TU artifact recording: snapshot what this TU
    // defines so the driver's manifest can prove the package's artifacts
    // (mono symbols + vtable instances) on the next reuse build.
    this.currentTuMonoSymbols = new Set<string>();
    this.currentTuVtableSymbolStart = this.vtableBuilder.definedInstanceSymbols.length;
    // Master Plan §17: clear accumulated closure
    // sites from any previously-emitted translation unit so this module's
    // `.c` file only contains closures registered while lowering its own
    // function bodies. Without this, dead foreign closure bodies (e.g. a
    // std `File::open` closure performing POSIX `open`) leak into the
    // primary module's translation unit.
    this.closureLowering.resetForModule();
    this.asyncLowering.resetForModule();
    // One content-deduplicated literal pool per TU.
    // Every CExprLowering constructed below (prescan + real emission)
    // registers into it; definitions flush at TU top from the prescan.
    const tuLiteralPool: WorkspaceLiteralPool = new WorkspaceLiteralPool(moduleEntry.namespace);
    this.tuLiteralPool = tuLiteralPool;
    const resolved: ResolvedModule | undefined = this.resolvedModules.get(moduleId);
    /** Whether this module was AMU-intercepted (no source parsed). */
    const isAmuBackedModule: boolean = resolved !== undefined && resolved.rawModules.length === 0;
    const emitter: CEmitter = new CEmitter();
    emitter.appendRaw(standardPreamble(moduleEntry.namespace));
    emitter.appendDirective(`include "${WORKSPACE_HEADER_NAME}"`);
    // `aster_atomics.h` types its C11 helpers against `aster_Bool_t` and
    // is consumed at call sites together with prelude typedefs, so it
    // must follow `aster_workspace.h` (which pulls in `aster_prelude.h`).
    // `aster_executor.h` stays in the standard preamble ahead of the
    // workspace header: `aster_prelude.h` references the executor's
    // task/waker types but deliberately does not include the executor
    // itself (RuntimeHeaders.ts notes).
    emitter.appendDirective(`include "${ATOMICS_HEADER_NAME}"`);
    emitter.appendBlank();
    if (resolved === undefined) {
      emitter.appendComment("No resolved module registered for this ID.");
      const stubPath: string = outputFilePath(
        this.outputDir,
        `${this.sanitizeFileName(moduleEntry.namespace)}.c`,
      );
      this.writeEmitterOrDiagnose(stubPath, emitter);
      this.cFiles.push(stubPath);
      this.recordTuPackageArtifact(pkg, moduleEntry.namespace, stubPath);
      this.tuLiteralPool = null;
      return;
    }
    // §17.25 opaque barrier — defining-module forms. The complete shells
    // of this module's own `opaque type` declarations and the complete
    // definitions of every typedef that embeds an opaque BY VALUE live
    // ONLY here (the shared header keeps the incomplete external forms),
    // before any const/static or function definition that can reference
    // them.
    this.emitModuleOpaqueDefinitions(emitter, resolved);
    // Pass 1: emit all top-level const/static definitions.
    this.emitModuleConstStaticDefinitions(emitter, resolved);
    // Pass 2: collect string-literal pools from every function FIRST,
    // then emit them at the top of the translation unit. C requires
    // `static` file-scope declarations to appear BEFORE any function
    // body that references them. If we emit the pool after the
    // function body (as the previous implementation did), the C
    // compiler emits `undeclared identifier` errors for every literal.
    const functionDefIds: DefId[] = [];
    for (const defId of resolved.topLevelDefIds) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined) {
        continue;
      }
      if (entry.kind === "function") {
        // Per Spec §7.6 (FFI Extern Blocks): a `Fun` decl inside an
        // `extern "C" do ... end` block is a foreign-function
        // declaration. Its body is provided by the C ABI (e.g. the
        // C standard library), NOT by an Aster translation unit. The
        // C codegen must NOT emit a function definition for these
        // declarations; only the forward `extern` prototype (already
        // emitted by `CDeclLowerning.emitExternForward`) is needed.
        //
        // `const fun` is dual-execution (Spec §6.4.1): it is a runtime
        // C symbol when called with runtime data, and CTFE when all
        // inputs are compile-time known. `meta fun`, `@intrinsic`,
        // extern FFI, and unspecialized generic templates are not C
        // symbols.
        if (!this.shouldEmitRuntimeCFunction(defId)) {
          continue;
        }
        functionDefIds.push(defId);
      }
    }
    const prescanIfaceCallees: Set<DefId> = this.emitStringLiteralPools(
      emitter,
      functionDefIds,
      moduleEntry,
    );
    // Pass 2b: emit forward declarations for interface method stubs
    // discovered during the string-literal pre-scan. C requires a
    // declaration before use; the stub bodies are emitted in
    // Pass 3b (after all function definitions), but function bodies
    // in Pass 3 may call these stubs.
    this.emitBoundInterfaceMethodForwardDecls(emitter, prescanIfaceCallees);
    // Pass 3: emit non-generic function definitions. Generic DefIds are
    // never emitted as templates — Phase 10 consumes MonoIr only
    // (Master Plan §16), with §19 mangled specialization symbols.
    //
    // Function bodies are emitted to a BODY BUFFER (not the main emitter)
    // because they may reference closure env struct types and exec
    // functions that are only known after all bodies are lowered (the
    // closure sites are registered during body lowering via
    // CClosureLowering.registerClosure). After all bodies are buffered,
    // the closure artifacts (env struct typedefs + exec function
    // definitions) are emitted to the MAIN emitter, then the body
    // buffer is flushed so the C compilation order is:
    //   typedefs → closure artifacts → function bodies.
    const boundIfaceCallees: Set<DefId> = new Set();
    const bodyEmitter: CEmitter = new CEmitter();
    for (const defId of functionDefIds) {
      const sig: Signature = this.checker.signatureOf(defId);
      if (this.isUnspecializedGenericTemplate(sig)) {
        continue;
      }
      this.emitFunctionDefinition(
        bodyEmitter,
        defId,
        moduleEntry,
        boundIfaceCallees,
        isAmuBackedModule,
      );
    }
    // Pass 3c: emit specialized monomorphizations. Demand-driven mono
    // during body emission may enqueue more results, including callees
    // whose source module `.c` is on disk. Prototypes are emitted for
    // every specialization this TU may call — including bodies written
    // into an earlier file — because the workspace header only lists
    // specializations known when that header was written.
    for (const mono of this.specializedMonoResults) {
      if (!this.shouldEmitSpecializedMono(mono) || mono.mir.body === null) {
        continue;
      }
      this.emitMonoPrototype(emitter, mono);
    }
    let progress: boolean = true;
    while (progress) {
      progress = false;
      for (const mono of this.specializedMonoResults) {
        if (this.emittedMonoKeys.has(mono.key)) {
          continue;
        }
        // §18.5 item 5: a specialization whose §19 definition already
        // lives inside a reused package's `.o` is never re-emitted — a
        // second definition would be a duplicate-symbol link failure.
        if (this.monoSymbolRecordedInReusedArtifact(mono)) {
          this.emittedMonoKeys.add(mono.key);
          progress = true;
          continue;
        }
        if (!this.shouldEmitSpecializedMono(mono)) {
          this.emittedMonoKeys.add(mono.key);
          continue;
        }
        const monoNs: string = this.namespaceOf(mono.sourceDefId) ?? "";
        const isOwnModule: boolean = monoNs === moduleEntry.namespace;
        const isOrphan: boolean =
          (!this.isModuleNamespaceEmitted(monoNs) || this.emittedModuleNamespaces.has(monoNs)) &&
          pkg.name === this.workspaceDag.rootPackage;
        if (!isOwnModule && !isOrphan) {
          continue;
        }
        this.emittedMonoKeys.add(mono.key);
        progress = true;
        this.emitMonoFunctionDefinition(bodyEmitter, mono, moduleEntry, boundIfaceCallees);
        // Record the §19 symbol this TU now defines (manifest metadata).
        this.currentTuMonoSymbols?.add(this.mangledMonoSymbol(mono));
      }
    }
    // Pass 3b: stubs for residual Tier 2/3 interface-method calls on
    // TypeVar receivers (after mono emission so mono bodies contribute).
    this.emitBoundInterfaceMethodStubs(bodyEmitter, boundIfaceCallees, moduleEntry);
    // Pass 4: emit vtables, closures, async state machines to the MAIN
    // emitter so they appear BEFORE the buffered function bodies. This
    // ensures closure env struct typedefs and exec function definitions
    // are visible to the function bodies that reference them.
    this.vtableBuilder.emitAll(emitter, moduleEntry.namespace);
    this.closureLowering.emitAll(emitter);
    this.asyncLowering.emitAll(emitter);
    // Flush the buffered function bodies AFTER the closure/vtable/async
    // artifacts so all referenced types and functions are declared.
    const bodyText: string = bodyEmitter.serialize();
    if (bodyText.length > 0) {
      emitter.appendRaw(bodyText);
    }
    // Update the vtable/trampoline counts from the builders.
    // The vtableBuilder emits vtables for every registered conformance
    // pair; the counts are reported in the E9009 summary.
    this.vtableCount += this.vtableBuilder.emittedVtableCount;
    this.trampolineCount += this.vtableBuilder.emittedTrampolineCount;
    // Pass 5: emit synthesized `TypeInfo` vtables and accessor
    // functions for every struct/enum/union in this module whose
    // signature carries `@derive(RuntimeInfo)` (Spec §17.3).
    this.emitModuleTypeInfoVtables(emitter, resolved);
    if (this.aborted) {
      return;
    }
    const fileName: string = `${this.sanitizeFileName(moduleEntry.namespace)}.c`;
    const filePath: string = outputFilePath(this.outputDir, fileName);
    this.writeEmitterOrDiagnose(filePath, emitter);
    this.cFiles.push(filePath);
    this.emittedModuleNamespaces.add(moduleEntry.namespace);
    this.recordTuPackageArtifact(pkg, moduleEntry.namespace, filePath);
    // The shared literal pool is scoped to this TU.
    this.tuLiteralPool = null;
  }

  /**
   * Record one translation unit's emission metadata into the per-package
   * artifact list consumed by the driver's §18.5 item 5 manifest.
   *
   * @param pkg       - The workspace package owning the translation unit.
   * @param namespace - The emitting module's namespace (unused today; kept
   *                    for per-module attribution debugging).
   * @param filePath  - The `.c` file just written.
   */
  private recordTuPackageArtifact(
    pkg: WorkspaceDagPackage,
    namespace: string,
    filePath: string,
  ): void {
    void namespace;
    const monoSymbols: readonly string[] = this.currentTuMonoSymbols
      ? [...this.currentTuMonoSymbols]
      : [];
    const vtableSymbols: readonly string[] = this.vtableBuilder.definedInstanceSymbols.slice(
      this.currentTuVtableSymbolStart,
    );
    const existing: CodegenPackageArtifact | undefined = this.packageArtifacts.find(
      (a: CodegenPackageArtifact): boolean => a.packageName === pkg.name,
    );
    if (existing !== undefined) {
      // Several modules can share a package; merge into one entry.
      const merged: CodegenPackageArtifact = {
        packageName: existing.packageName,
        cFiles: [...existing.cFiles, filePath],
        monoSymbols: [...existing.monoSymbols, ...monoSymbols],
        vtableSymbols: [...existing.vtableSymbols, ...vtableSymbols],
      };
      const idx: number = this.packageArtifacts.indexOf(existing);
      this.packageArtifacts[idx] = merged;
    } else {
      this.packageArtifacts.push({
        packageName: pkg.name,
        cFiles: [filePath],
        monoSymbols,
        vtableSymbols,
      });
    }
    this.currentTuMonoSymbols = null;
  }

  /**
   * Emit the string-literal pools for every function in the module at
   * the top of the translation unit.
   *
   * Each function's literals are emitted as `static const uint8_t[]`
   * arrays. The pools must appear at file scope BEFORE any function
   * body that references them, otherwise the C compiler will emit
   * `undeclared identifier` errors for the literal symbols.
   *
   * To collect the literals, this method constructs a temporary
   * CExprLowering for each function and walks its MIR body to intern
   * every string literal encountered. The pools are then emitted in
   * declaration order.
   *
   * @param emitter       - The C emitter to write to.
   * @param functionDefIds - The DefIds of all functions in the module.
   * @param moduleEntry   - The module entry (for namespace lookup).
   */
  private emitStringLiteralPools(
    emitter: CEmitter,
    functionDefIds: readonly DefId[],
    moduleEntry: ModuleEntry,
  ): Set<DefId> {
    let anyLiterals: boolean = false;
    const prescanIfaceCallees: Set<DefId> = new Set();
    for (const defId of functionDefIds) {
      const sig: Signature = this.checker.signatureOf(defId);
      // Generic templates are never emitted as C symbols — only MonoIr
      // specializations. Skip them here so dry-run lowering cannot
      // spuriously emit E0901 against unspecialized TypeVar bodies.
      if (this.isUnspecializedGenericTemplate(sig)) {
        continue;
      }
      const mirResult = this.borrowChecker.mirOf(defId);
      const mirFunc: MirFunction | null = mirResult.mir;
      if (mirFunc === null || mirFunc.body === null) {
        continue;
      }
      // Codegen-only cleanup on a clone — never mutate mir_of / AMU MIR.
      // The clone first receives the conservative @inline expansion
      // and the precomputed CTFE folds.
      const cleanedBody: MirBody = cleanupMirBody(
        this.prepareCloneForEmission(mirFunc.body, defId),
        this.interner,
        this.layout,
        this.checker,
        undefined,
        (id: DefId) => this.isConstItemDefId(id),
      );
      const cleanedFunc: MirFunction = { ...mirFunc, body: cleanedBody };
      // Dry-run: no E0901 reporter. Demand mono so nested generic calls
      // are specialized (and string literals inside them can be pooled
      // on the mono pass below).
      const expr: CExprLowering = new CExprLowering(
        this.interner,
        this.layout,
        this.checker,
        this.defTable,
        cleanedFunc,
        (id: DefId) => this.namespaceOf(id),
        (id: DefId, mp: string, n: string) => this.mangleFunctionName(id, mp, n),
        mirResult.typeInfoAccessorCallees,
        null,
        (
          calleeDefId: DefId,
          argTypeIds: readonly TypeId[],
          resultTypeId?: TypeId,
          calleeFnType?: TypeId,
        ) => this.resolveMonoCalleeName(calleeDefId, argTypeIds, resultTypeId, calleeFnType),
        // The prescan must resolve interface-method
        // callees EXACTLY like the real pass. Passing `null` here made
        // every Tier-3 bound call (`T + T` desugared through `T: Add[T]`)
        // record as a bound interface callee, and the forward-decl
        // emitter then tried to prototype the GENERIC method signature
        // (`Self`/`Output` Opaques) — F0907 on signatures that can never
        // be prototyped. The real pass resolves these concretely; the
        // prescan must not manufacture residuals.
        (ifaceMethodDefId: DefId, ifaceDefId: DefId, recvTypeId: TypeId) =>
          this.resolveConcreteMethodName(ifaceMethodDefId, ifaceDefId, recvTypeId),
        this.tuLiteralPool,
      );
      this.wireFunctionItemTrampolines(expr);
      const stmt: CStmtLowering = new CStmtLowering(
        this.interner,
        this.layout,
        this.checker,
        this.defTable,
        cleanedFunc,
        expr,
        new CPanicUnwind(false, "void", this.cleanupCounter, this.panicStrategy),
        new Map(),
        this.checker.signatureOf(defId).returnType,
        this.interner,
        this.finalizerMethods,
        null,
        (methodDefId: DefId, placeTypeId: TypeId) =>
          this.resolveFinalizerName(methodDefId, placeTypeId),
        // Prescan: pass closureSites so closure bodies are walked
        // (to discover string literals / iface callees inside
        // closures), but pass `null` for closureLowering so no closure
        // artifacts are registered. The real Pass 3 emission registers
        // closures; registering here would cause emitAll to emit
        //         duplicate (dead) closure env structs and exec functions.
        mirResult.closureSites,
        null,
        null,
        mirResult.asyncBlockSites,
        null,
      );
      // Walk the MIR body to intern every string literal and collect
      // bound interface method callees for forward-declaration.
      // Prescan mode — skip emission-only argument coercions
      // (their fail-closed gates require the real pass's collaborators).
      stmt.prescanMode = true;
      stmt.lowerBody(new CEmitter(), cleanedBody);
      for (const ifaceMethodDefId of expr.getBoundInterfaceCallees()) {
        prescanIfaceCallees.add(ifaceMethodDefId);
      }
      const count: number = expr.stringLiteralCount;
      if (count > 0) {
        if (this.tuLiteralPool === null) {
          if (!anyLiterals) {
            emitter.appendComment("=== String-literal pools (file scope) ===");
            anyLiterals = true;
          }
          this.stringLiteralCount += count;
        }
        // With the shared TU pool this flushes only
        // the content-deduplicated definitions not yet written; the
        // deduped total is accounted once after the walk below.
        expr.emitStringLiteralPool(emitter);
      }
    }
    // Also collect string literals from specialized MonoIr bodies owned
    // by this module (Master Plan §16). Demand-driven mono during the
    // walk above may have enqueued additional results — iterate them
    // all (including newly registered ones) to a fixed point.
    const pooledMonoKeys: Set<string> = new Set();
    let monoProgress: boolean = true;
    while (monoProgress) {
      monoProgress = false;
      for (const mono of this.specializedMonoResults) {
        if (pooledMonoKeys.has(mono.key)) {
          continue;
        }
        if ((this.namespaceOf(mono.sourceDefId) ?? "") !== moduleEntry.namespace) {
          continue;
        }
        if (!this.shouldEmitSpecializedMono(mono)) {
          pooledMonoKeys.add(mono.key);
          continue;
        }
        pooledMonoKeys.add(mono.key);
        monoProgress = true;
        if (mono.mir.body === null) {
          continue;
        }
        const cleanedBody: MirBody = cleanupMirBody(
          this.prepareCloneForEmission(mono.mir.body, mono.sourceDefId),
          this.interner,
          this.layout,
          this.checker,
          undefined,
          (id: DefId) => this.isConstItemDefId(id),
        );
        const cleanedFunc: MirFunction = { ...mono.mir, body: cleanedBody };
        const expr: CExprLowering = new CExprLowering(
          this.interner,
          this.layout,
          this.checker,
          this.defTable,
          cleanedFunc,
          (id: DefId) => this.namespaceOf(id),
          (id: DefId, mp: string, n: string) => this.mangleFunctionName(id, mp, n),
          new Set(),
          null,
          (
            calleeDefId: DefId,
            argTypeIds: readonly TypeId[],
            resultTypeId?: TypeId,
            calleeFnType?: TypeId,
          ) => this.resolveMonoCalleeName(calleeDefId, argTypeIds, resultTypeId, calleeFnType),
          // Prescan parity with the real pass:
          // resolve interface-method callees concretely here too, so the
          // prescan never records a callee the real pass resolves — the
          // forward-decl emitter cannot prototype generic interface
          // method signatures (`Self`/`Output` Opaques).
          (ifaceMethodDefId: DefId, ifaceDefId: DefId, recvTypeId: TypeId) =>
            this.resolveConcreteMethodName(ifaceMethodDefId, ifaceDefId, recvTypeId),
          this.tuLiteralPool,
        );
        this.wireFunctionItemTrampolines(expr);
        const stmt: CStmtLowering = new CStmtLowering(
          this.interner,
          this.layout,
          this.checker,
          this.defTable,
          cleanedFunc,
          expr,
          new CPanicUnwind(false, "void", this.cleanupCounter, this.panicStrategy),
          new Map(),
          this.specializedMonoReturnType(mono),
          this.interner,
          this.finalizerMethods,
          null,
          (methodDefId: DefId, placeTypeId: TypeId) =>
            this.resolveFinalizerName(methodDefId, placeTypeId),
          // Prescan: pass closureSites so closure bodies are walked
          // (to discover string literals / iface callees inside
          // closures), but pass `null` for closureLowering so no
          // closure artifacts are registered. The real Pass 3c mono
          // emission registers closures; registering here would cause
          // emitAll to emit duplicate (dead) closure env structs and
          //           exec functions.
          mono.closureSites,
          null,
          null,
          mono.asyncBlockSites,
          null,
        );
        // Prescan mode — skip emission-only argument coercions
        // (their fail-closed gates require the real pass's collaborators).
        stmt.prescanMode = true;
        stmt.lowerBody(new CEmitter(), cleanedBody);
        for (const ifaceMethodDefId of expr.getBoundInterfaceCallees()) {
          prescanIfaceCallees.add(ifaceMethodDefId);
        }
        const count: number = expr.stringLiteralCount;
        if (count > 0) {
          if (this.tuLiteralPool === null) {
            if (!anyLiterals) {
              emitter.appendComment("=== String-literal pools (file scope) ===");
              anyLiterals = true;
            }
            this.stringLiteralCount += count;
          }
          expr.emitStringLiteralPool(emitter);
        }
      }
    }
    if (this.tuLiteralPool !== null) {
      // Account the deduped entry count once per TU.
      this.stringLiteralCount += this.tuLiteralPool.entryCount;
      this.tuLiteralPool.emitPendingDefinitions(emitter);
    } else if (anyLiterals) {
      emitter.appendBlank();
    }
    void moduleEntry;
    return prescanIfaceCallees;
  }

  /**
   * Collect the set of const/static DefIds that are actually referenced
   * as `GlobalRef` operands in the MIR of all non-generic functions and
   * monomorphized functions owned by this module.
   *
   * Used by {@link emitModuleConstStaticDefinitions} to suppress dead
   * `const` definitions: per Spec §6.3, *"`const` has no runtime storage
   * unless the compiler chooses to materialize it for ABI reasons. It
   * behaves as if it is inlined at every usage site."* When CTFE fully
   * evaluates a `const` initializer (e.g. `const T = S + 2` → `42`), the
   * referenced `const S` is inlined and never appears as a `GlobalRef`
   * in any runtime MIR. Emitting it would produce a dead global that
   * wastes `.rodata` / `.bss` space.
   *
   * @param resolved - The resolved module.
   * @returns A `Set<number>` of DefIds referenced via `GlobalRef`.
   */
  private collectReferencedGlobalRefDefIds(resolved: ResolvedModule): Set<number> {
    const referenced: Set<number> = new Set();
    const walkOperand = (op: Operand): void => {
      if (op.kind === "Const" && op.value.kind === "GlobalRef") {
        referenced.add(op.value.defId);
      }
    };
    const walkMirBody = (body: MirBody): void => {
      // A global-alias local (Master Plan §17.18) renders as
      // the raw mangled global symbol at C codegen — every projection
      // rooted at it (`P.a`, `S.field = x`) is a direct symbolic
      // reference to the global's storage object. The definition MUST
      // be emitted or the TU fails to link. (Const(GlobalRef)
      // operands, the other reference form, are handled below.)
      for (const local of body.locals) {
        if (local.globalDefId !== undefined) {
          referenced.add(local.globalDefId);
        }
      }
      for (const block of body.blocks) {
        for (const instr of block.instructions) {
          this.walkInstrForGlobalRef(instr, walkOperand);
        }
      }
    };
    // Walk non-generic function MIR.
    for (const defId of resolved.topLevelDefIds) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined || entry.kind !== "function") {
        continue;
      }
      if (!this.shouldEmitRuntimeCFunction(defId)) {
        continue;
      }
      const mirResult = this.borrowChecker.mirOf(defId);
      if (mirResult.mir.body !== null) {
        walkMirBody(mirResult.mir.body);
      }
    }
    // Walk monomorphized MIR owned by this module.
    for (const mono of this.specializedMonoResults) {
      if ((this.namespaceOf(mono.sourceDefId) ?? "") !== resolved.namespace) {
        continue;
      }
      if (!this.shouldEmitSpecializedMono(mono)) {
        continue;
      }
      if (mono.mir.body !== null) {
        walkMirBody(mono.mir.body);
      }
    }
    return referenced;
  }

  /**
   * Walk a single MIR instruction and invoke `walkOperand` for every
   * `Operand` it contains (function, arguments, rvalue operands, etc.).
   *
   * @param instr       - The MIR instruction.
   * @param walkOperand - Callback for each operand.
   */
  private walkInstrForGlobalRef(instr: MirInstr, walkOperand: (op: Operand) => void): void {
    switch (instr.kind) {
      case "Call":
        walkOperand(instr.func);
        for (const a of instr.args) {
          walkOperand(a);
        }
        break;
      case "Assign":
        if (instr.rvalue.kind === "Use") {
          walkOperand(instr.rvalue.operand);
        } else if (
          instr.rvalue.kind === "BinOp" ||
          instr.rvalue.kind === "UnaryOp" ||
          instr.rvalue.kind === "Cast" ||
          instr.rvalue.kind === "Len" ||
          instr.rvalue.kind === "Discriminant" ||
          instr.rvalue.kind === "Repeat"
        ) {
          if ("operand" in instr.rvalue) {
            walkOperand(instr.rvalue.operand);
          }
          if ("lhs" in instr.rvalue) {
            walkOperand(instr.rvalue.lhs);
          }
          if ("rhs" in instr.rvalue) {
            walkOperand(instr.rvalue.rhs);
          }
        } else if (instr.rvalue.kind === "Aggregate") {
          for (const f of instr.rvalue.fields) {
            walkOperand(f);
          }
        }
        break;
      case "Branch":
        walkOperand(instr.cond);
        break;
      case "Return":
        walkOperand(instr.value);
        break;
      case "Drop":
      case "Goto":
      case "Suspend":
      case "Borrow":
      case "Move":
      case "Copy":
        // These instructions reference Places (local variables), not
        // Operand/Constant values — GlobalRef cannot appear in them.
        break;
      default:
        // Exhaustive: any new MirInstr kind is handled here as a no-op
        // (GlobalRef operands only appear in the kinds above).
        break;
    }
  }

  /**
   * Emit the top-level `const` and `static` definitions (with
   * initializers) for a single module.
   *
   * The declarations (without initializers) are emitted in
   * `aster_workspace.h`. This method emits the actual definitions
   * with their CTFE-resolved initializers.
   */
  private emitModuleConstStaticDefinitions(emitter: CEmitter, resolved: ResolvedModule): void {
    // Spec §6.3: "const has no runtime storage unless the compiler chooses
    // to materialize it for ABI reasons. It behaves as if it is inlined
    // at every usage site." Collect the set of const/static DefIds that
    // are actually referenced as GlobalRef in the MIR of emitted
    // functions. Dead consts (CTFE-inlined, never referenced at runtime)
    // are suppressed. Statics are always emitted (stable address, Spec §6.3).
    const referencedDefIds: Set<number> = this.collectReferencedGlobalRefDefIds(resolved);
    for (const defId of resolved.topLevelDefIds) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined) {
        continue;
      }
      if (entry.kind !== "constant" && entry.kind !== "static") {
        continue;
      }
      const isPub: boolean = this.isConstStaticItemPublic(resolved, entry.name);
      // Suppress dead `const` definitions: per Spec §6.3, const "has no
      // runtime storage unless materialized for ABI reasons." When CTFE
      // fully evaluates an initializer (e.g. `const T = S + 2` → 42),
      // the referenced `const S` is inlined and never appears as a
      // GlobalRef in any runtime MIR. Only emit a const definition if
      // it is `pub` (external linkage, other TUs may reference it) OR
      // it is referenced by at least one emitted function's MIR.
      // `static` declarations are always emitted (Spec §6.3: "stable
      // memory address for the lifetime of the program").
      if (entry.kind === "constant" && !isPub && !referencedDefIds.has(defId)) {
        continue;
      }
      const sig: Signature = this.checker.signatureOf(defId);
      const cTypeName: string = this.typeNameOf(sig.selfType);
      const mangledName: string = mangleName({
        modulePath: resolved.namespace,
        itemName: entry.name,
        typeArgFingerprints: [],
        witnessShort: null,
      });
      // Master Plan §17.18: const/static C representation.
      //   `const X`          → `static const <type>` (internal linkage, const)
      //   `static Y`         → `static <type>`       (internal linkage, mutable)
      //   `var static Z`     → `static <type>`       (internal linkage, mutable)
      //   `pub const X`      → `const <type>`        (external linkage, const)
      //   `pub static Y`     → `<type>`              (external linkage, mutable)
      // Non-pub declarations use C `static` (internal linkage) so the
      // symbol is invisible to other translation units (Namespace Firewall,
      // Spec §6.1). `pub` declarations have external linkage so their
      // stable address is accessible cross-module.
      const linkagePrefix: string = isPub ? "" : "static ";
      // Look up the CTFE-resolved initializer value. If present and
      // representable as a C literal, emit it. If lowering fails
      // (fatal diagnostic emitted inside lowerMetaValueToCLiteral),
      // skip the definition line entirely.
      const metaValue: MetaValue | undefined = this.constValues.get(defId);
      const loweringResult = this.lowerMetaValueToCLiteral(
        metaValue,
        sig.selfType,
        defId,
        entry.name,
      );
      if (loweringResult.ok) {
        if (entry.kind === "constant") {
          emitter.appendLine(
            `${linkagePrefix}const ${cTypeName} ${mangledName} = ${loweringResult.expr};`,
          );
        } else {
          emitter.appendLine(
            `${linkagePrefix}${cTypeName} ${mangledName} = ${loweringResult.expr};`,
          );
        }
      }
    }
  }

  /**
   * Lower a CTFE-resolved {@link MetaValue} to a C initializer
   * expression suitable for use in a top-level `const`/`static`
   * definition.
   *
   * Supported representable variants:
   *  - `Int`     → integer literal cast to the declared C type
   *               (e.g. `((size_t)(40ULL))`). When the declared type is
   *               a pointer, a pointer cast of the integer is emitted
   *               (UART_TX pattern).
   *  - `Bool`    → `1` or `0`.
   *  - `Unit`    → `{0}` (ZST — the only legitimate automatic zero).
   *  - `Text`    → string-literal C expression.
   *  - `Bytes`   → compound byte-array initializer.
   *  - `Array`   → compound literal; each element lowered recursively.
   *  - `TypeInfo` → static TypeInfo initializer.
   *  - `Field`   → static field descriptor.
   *
   * Compile-time-only handle kinds (`DeclHandle`, `ExprHandle`,
   * `TypeHandle`, `PatHandle`) and `AstList` are fatal errors —
   * they cannot appear as runtime const/static initializers.
   *
   * When `metaValue` is `undefined` (CTFE did not resolve), a
   * fatal diagnostic is emitted.
   *
   * @param metaValue - The CTFE-resolved value, or `undefined`.
   * @param declType  - The declared type of the const/static.
   * @param defId     - The DefId of the const/static (for diagnostics).
   * @param entryName - The name of the const/static (for diagnostics).
   * @returns `{ ok: true, expr }` on success, or `{ ok: false }` on
   *          fatal error (diagnostic already emitted).
   */
  private lowerMetaValueToCLiteral(
    metaValue: MetaValue | undefined,
    declType: import("../common/Types").TypeRepr,
    defId: import("../common/Symbol").DefId,
    entryName: string,
  ): { readonly ok: boolean; readonly expr: string } {
    if (metaValue === undefined) {
      this.engine.emit(
        makeDiagnostic(
          "fatal",
          "E0601",
          `internal compiler error: CTFE did not resolve the initializer for const/static '${entryName}'`,
          SYNTHETIC_SPAN,
          null,
        ),
      );
      return { ok: false, expr: "" };
    }
    switch (metaValue.kind) {
      case "Int": {
        const typeId: import("../common/Types").TypeId = this.interner.intern(declType);
        const record = this.layout.layoutOf(typeId);
        const cTypeName: string = record.cTypeName;
        // Pointer-typed const: cast integer to pointer type (UART_TX pattern).
        const isPointer: boolean = cTypeName.endsWith("*");
        if (isPointer) {
          const n: string = metaValue.n.toString();
          return { ok: true, expr: `((${cTypeName})(${n}ULL))` };
        }
        const isUnsigned: boolean = cTypeName.startsWith("uint") || cTypeName === "size_t";
        const suffix: string = isUnsigned ? "U" : "";
        const n: string = metaValue.n.toString();
        if (cTypeName === "int64_t" || cTypeName === "uint64_t" || cTypeName === "size_t") {
          return { ok: true, expr: `((${cTypeName})${n}${suffix}LL)` };
        }
        if (cTypeName.startsWith("int") || cTypeName.startsWith("uint")) {
          return { ok: true, expr: `((${cTypeName})${n}${suffix})` };
        }
        return { ok: true, expr: `${n}${suffix}` };
      }
      case "Bool":
        return { ok: true, expr: metaValue.b ? "1" : "0" };
      case "Float": {
        // IEEE 754 initializers are emitted as the exact decimal
        // round-trip of the folded value: `Number.prototype.toString`
        // produces the shortest string that parses back to the same
        // double, so the C compiler reconstructs the exact value. F32
        // initializers are rounded to single precision first and carry
        // the `f` suffix so the C literal has float type.
        const cTypeId: import("../common/Types").TypeId = this.interner.intern(declType);
        const floatRecord = this.layout.layoutOf(cTypeId);
        const floatCTypeName: string = floatRecord.cTypeName;
        const isF32Literal: boolean = floatCTypeName === "float";
        const raw: number = isF32Literal ? Math.fround(metaValue.value) : metaValue.value;
        if (!Number.isFinite(raw) || Object.is(raw, -0)) {
          // C has no literal for NaN/±Infinity, and a `-0` initializer
          // would lose its sign bit when printed as `0` — both shapes
          // cannot be materialized as a plain C constant literal.
          this.engine.emit(
            makeDiagnostic(
              "fatal",
              "E0605",
              `internal compiler error: float initializer ${String(metaValue.value)} for '${entryName}' cannot be materialized as an exact C literal (non-finite or negative zero)`,
              SYNTHETIC_SPAN,
              null,
            ),
          );
          return { ok: false, expr: "" };
        }
        const lit: string = String(raw);
        if (isF32Literal) {
          return { ok: true, expr: `((float)(${lit}f))` };
        }
        if (floatCTypeName === "double") {
          return { ok: true, expr: `((double)(${lit}))` };
        }
        this.engine.emit(
          makeDiagnostic(
            "fatal",
            "E0605",
            `internal compiler error: float initializer for non-float C type ${floatCTypeName} of '${entryName}'`,
            SYNTHETIC_SPAN,
            null,
          ),
        );
        return { ok: false, expr: "" };
      }
      case "Unit":
        return { ok: true, expr: "{0}" };
      case "Text": {
        // Const-definition position: when
        // the declared type is the Text fat-pointer struct
        // (`aster_text_t`), the initializer must be the FULL span
        // literal `{ .data_ptr, .len }` — a bare C string only fits a
        // raw pointer. The literal has static storage in C, so the
        // inline escaped string is the pointer's initializer.
        const textRecord = this.layout.layoutOf(this.interner.intern(declType));
        // `Text` layouts as the canonical `aster_text_t` OR as a direct
        // `Span[U8]` instantiation (`aster_span_uint8_t_t`) depending on
        // how the declaration resolved — both are the same fat-pointer
        // struct with `data_ptr` / `len` fields.
        const textIsSpan: boolean =
          textRecord.repr.kind === "Span" ||
          textRecord.cTypeName === "aster_text_t" ||
          textRecord.cTypeName === "aster_bytes_t" ||
          textRecord.cTypeName.startsWith("aster_span_");
        if (textIsSpan) {
          const lit: string = this.internStringLiteral(metaValue.s);
          return {
            ok: true,
            expr: `((${textRecord.cTypeName}){ .data_ptr = (uint8_t*)(void*)${lit}, .len = (size_t)${utf8ByteLength(metaValue.s)} })`,
          };
        }
        const cStr: string = this.internStringLiteral(metaValue.s);
        return { ok: true, expr: cStr };
      }
      case "Bytes": {
        // Const-definition position: when
        // the declared type is the Bytes fat-pointer struct
        // (`aster_bytes_t`), emit the full `{ .data_ptr, .len }` span
        // literal with the byte sequence escaped verbatim (octal
        // escapes; embedded NUL preserved) — a bare C string or a
        // brace byte-list is invalid C for the struct.
        const bytes: Uint8Array = metaValue.data;
        const bytesRecord = this.layout.layoutOf(this.interner.intern(declType));
        const bytesIsSpan: boolean =
          bytesRecord.repr.kind === "Span" ||
          bytesRecord.cTypeName === "aster_bytes_t" ||
          bytesRecord.cTypeName === "aster_text_t" ||
          bytesRecord.cTypeName.startsWith("aster_span_");
        if (bytesIsSpan) {
          const lit: string = bytes.length === 0 ? '""' : escapeCStringBytes(bytes);
          return {
            ok: true,
            expr: `((${bytesRecord.cTypeName}){ .data_ptr = (uint8_t*)(void*)${lit}, .len = (size_t)${bytes.length} })`,
          };
        }
        if (bytes.length === 0) {
          return { ok: true, expr: "{0}" };
        }
        const elems: string[] = [];
        for (let i: number = 0; i < bytes.length; i++) {
          elems.push(`0x${bytes[i]!.toString(16).padStart(2, "0")}`);
        }
        return { ok: true, expr: `{ ${elems.join(", ")} }` };
      }
      case "Array": {
        // Typed recursive initializer printer: the CTFE folds
        // array ELEMENTS and positional struct AGGREGATES into one Array
        // MetaValue. Lowering each item with the OUTER declared type made
        // nested Text/Bytes/composite items emit bare C strings where the
        // item's own type needs a `{ .data_ptr, .len }` fat-pointer
        // literal (gcc either rejects the initializer or — worse, via
        // brace elision — silently binds the values to the wrong members:
        // A/B-probed, `Rec { name: "hello", size: 42 }` read back
        // `R.size == 0`). Each item now recurses with its OWN declared
        // type derived from the aggregate's layout: array/span element
        // type, or the struct's positional field types. Any arity
        // mismatch or unsupported aggregate shape is a LOUD ICE — never
        // a silent positional fallback.
        const itemTypes: LookupResult<readonly import("../common/Types").TypeRepr[]> =
          this.aggregateItemTypes(declType, metaValue.items.length, entryName);
        if (!itemTypes.ok) {
          return { ok: false, expr: "" };
        }
        const elems: string[] = [];
        for (let i: number = 0; i < metaValue.items.length; i++) {
          const item: MetaValue = metaValue.items[i]!;
          const lowered = this.lowerMetaValueToCLiteral(
            item,
            itemTypes.value[i]!,
            defId,
            entryName,
          );
          if (!lowered.ok) {
            return { ok: false, expr: "" };
          }
          elems.push(lowered.expr);
        }
        if (elems.length === 0) {
          return { ok: true, expr: "{0}" };
        }
        // §17.12 array storage: a fixed-size `[T; N]` is the wrapper
        // struct `{ T _data[N]; }` — the element list must initialize the
        // `_data` member (the body-side Aggregate lowering uses the same
        // `._data` form; a bare `{ e0, e1, ... }` only brace-elides
        // reliably for scalar elements and BREAKS for composite ones —
        // gcc "extra brace group at end of initializer"). A `Span[T]`
        // declared type is NOT materializable here: its fat-pointer
        // storage needs a .rodata backing symbol the const printer does
        // not mint, so it fails loud (E0605) instead of emitting an
        // invalid positional initializer.
        if (declType.kind === "Array") {
          return {
            ok: true,
            expr: `{ ._data = { ${elems.join(", ")} } }`,
          };
        }
        if (declType.kind === "Span") {
          this.engine.emit(
            makeDiagnostic(
              "fatal",
              "E0605",
              `internal compiler error: Span-typed const/static '${entryName}' cannot be materialized as a C initializer — Span storage is a fat pointer requiring a .rodata backing symbol`,
              SYNTHETIC_SPAN,
              null,
            ),
          );
          return { ok: false, expr: "" };
        }
        return { ok: true, expr: `{ ${elems.join(", ")} }` };
      }
      case "TypeInfo": {
        // TypeInfo is a compile-time-only reflective value.
        // At the top-level const/static boundary, emit a fatal
        // diagnostic — TypeInfo should only appear as return values
        // of Type::info() calls (handled by the vtable emission path),
        // not as stored initializers.
        this.engine.emit(
          makeDiagnostic(
            "fatal",
            "E0602",
            `internal compiler error: TypeInfo MetaValue cannot be a top-level const/static initializer for '${entryName}'; TypeInfo is only valid as a Type::info() return value`,
            SYNTHETIC_SPAN,
            null,
          ),
        );
        return { ok: false, expr: "" };
      }
      case "Field": {
        // Field descriptors are compile-time-only reflective values.
        this.engine.emit(
          makeDiagnostic(
            "fatal",
            "E0603",
            `internal compiler error: Field MetaValue cannot be a top-level const/static initializer for '${entryName}'`,
            SYNTHETIC_SPAN,
            null,
          ),
        );
        return { ok: false, expr: "" };
      }
      case "DeclHandle":
      case "ExprHandle":
      case "TypeHandle":
      case "PatHandle":
      case "AstList": {
        this.engine.emit(
          makeDiagnostic(
            "fatal",
            "E0604",
            `internal compiler error: compile-time-only MetaValue kind '${metaValue.kind}' cannot be a top-level const/static initializer for '${entryName}'; these values only exist during CTFE`,
            SYNTHETIC_SPAN,
            null,
          ),
        );
        return { ok: false, expr: "" };
      }
      default: {
        const _exhaustive: never = metaValue;
        void _exhaustive;
        this.engine.emit(
          makeDiagnostic(
            "fatal",
            "E0605",
            `internal compiler error: unhandled MetaValue kind in lowerMetaValueToCLiteral for '${entryName}'`,
            SYNTHETIC_SPAN,
            null,
          ),
        );
        return { ok: false, expr: "" };
      }
    }
  }

  /**
   * Per-item declared types for an Array-shaped MetaValue initializer
   * (the typed recursive initializer printer).
   *
   * The CTFE folds both array ELEMENTS and positional struct AGGREGATES
   * into the same `Array` MetaValue shape, so the item type cannot be the
   * outer declared type — it must come from the aggregate's own layout:
   *
   * - `Array[T; N]` / `Span[T]` declared type → every item is `T` (a
   *   fixed-length `Array[T; N]` whose folded item count differs from `N`
   *   is a loud ICE — the fold cannot be rendered faithfully).
   * - Nominal struct declared type → item `i` takes field `i`'s resolved
   *   field type (positional aggregate; arity mismatch is a loud ICE).
   * - Anything else (enums, interfaces, opaque, primitives) is not a
   *   legal aggregate-initializer shape here — loud ICE.
   *
   * Every failure path emits a fatal E0605 before returning `err` — the
   * printer never falls back to positional lowering with a wrong type.
   *
   * @param declType  - The aggregate's declared `TypeRepr`.
   * @param itemCount - Folded item count in the MetaValue.
   * @param entryName - The const/static name (for the diagnostic).
   * @returns `ok` with the per-item `TypeRepr`s, or `err` after a fatal
   *   diagnostic.
   */
  private aggregateItemTypes(
    declType: import("../common/Types").TypeRepr,
    itemCount: number,
    entryName: string,
  ): LookupResult<readonly import("../common/Types").TypeRepr[]> {
    if (declType.kind === "Array") {
      if (declType.length !== BigInt(itemCount)) {
        this.engine.emit(
          makeDiagnostic(
            "fatal",
            "E0605",
            `internal compiler error: array initializer for '${entryName}' has ${itemCount} folded item(s) but the declared type holds ${declType.length} — the CTFE fold cannot be rendered faithfully`,
            SYNTHETIC_SPAN,
            null,
          ),
        );
        return notFound<readonly import("../common/Types").TypeRepr[]>();
      }
      const elem: import("../common/Types").TypeRepr = this.interner.resolve(declType.elem);
      const itemTypes: import("../common/Types").TypeRepr[] = [];
      for (let i: number = 0; i < itemCount; i++) {
        itemTypes.push(elem);
      }
      return ok<readonly import("../common/Types").TypeRepr[], NotFound>(itemTypes);
    }
    if (declType.kind === "Span") {
      const elem: import("../common/Types").TypeRepr = this.interner.resolve(declType.elem);
      const itemTypes: import("../common/Types").TypeRepr[] = [];
      for (let i: number = 0; i < itemCount; i++) {
        itemTypes.push(elem);
      }
      return ok<readonly import("../common/Types").TypeRepr[], NotFound>(itemTypes);
    }
    if (declType.kind === "StructRecord") {
      // A folded structural record (Spec §4.5) renders as a positional
      // C initializer over the record's CANONICAL (alphabetical) field
      // order — the same order layoutStructRecord emits C members in
      // and the MIR Aggregate assembles field operands in, so item i
      // initializes the i-th C member.
      const canonicalNames: string[] = Array.from(declType.fields.keys()).sort();
      if (canonicalNames.length !== itemCount) {
        this.engine.emit(
          makeDiagnostic(
            "fatal",
            "E0605",
            `internal compiler error: aggregate initializer for '${entryName}' has ${itemCount} folded item(s) but the structural record declares ${canonicalNames.length} field(s)`,
            SYNTHETIC_SPAN,
            null,
          ),
        );
        return notFound<readonly import("../common/Types").TypeRepr[]>();
      }
      const fieldReprs: import("../common/Types").TypeRepr[] = [];
      for (const name of canonicalNames) {
        const fieldTypeId: TypeId | undefined = declType.fields.get(name);
        if (fieldTypeId === undefined) {
          this.engine.emit(
            makeDiagnostic(
              "fatal",
              "E0605",
              `internal compiler error: structural record field '${name}' of '${entryName}' has no resolved type`,
              SYNTHETIC_SPAN,
              null,
            ),
          );
          return notFound<readonly import("../common/Types").TypeRepr[]>();
        }
        fieldReprs.push(this.interner.resolve(fieldTypeId));
      }
      return ok<readonly import("../common/Types").TypeRepr[], NotFound>(fieldReprs);
    }
    const nomRes: LookupResult<DefId> = this.nominalDefIdOfRepr(declType);
    if (nomRes.ok) {
      const sig: Signature = this.checker.signatureOf(nomRes.value);
      if (sig.kind === "struct" || sig.kind === "union") {
        // FieldInfo.ty is already the resolved field TypeRepr.
        const fieldReprs: import("../common/Types").TypeRepr[] = sig.fields.map((f) => f.ty);
        if (fieldReprs.length !== itemCount) {
          this.engine.emit(
            makeDiagnostic(
              "fatal",
              "E0605",
              `internal compiler error: aggregate initializer for '${entryName}' has ${itemCount} folded item(s) but the struct declares ${fieldReprs.length} field(s)`,
              SYNTHETIC_SPAN,
              null,
            ),
          );
          return notFound<readonly import("../common/Types").TypeRepr[]>();
        }
        return ok<readonly import("../common/Types").TypeRepr[], NotFound>(fieldReprs);
      }
      this.engine.emit(
        makeDiagnostic(
          "fatal",
          "E0605",
          `internal compiler error: aggregate initializer for '${entryName}' has nominal kind ${sig.kind}, which cannot be rendered as a positional C initializer`,
          SYNTHETIC_SPAN,
          null,
        ),
      );
      return notFound<readonly import("../common/Types").TypeRepr[]>();
    }
    this.engine.emit(
      makeDiagnostic(
        "fatal",
        "E0605",
        `internal compiler error: aggregate initializer for '${entryName}' has non-aggregate declared type — no per-item type can be derived`,
        SYNTHETIC_SPAN,
        null,
      ),
    );
    return notFound<readonly import("../common/Types").TypeRepr[]>();
  }

  /**
   * Emit a single function definition.
   *
   * Functions are emitted as NON-static so they're visible to the
   * linker (the `extern` prototype is in `aster_workspace.h`).
   */
  private emitFunctionDefinition(
    emitter: CEmitter,
    defId: DefId,
    moduleEntry: ModuleEntry,
    boundIfaceCallees?: Set<DefId>,
    isAmuBackedModule?: boolean,
  ): void {
    if (this.aborted) {
      return;
    }
    const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
    if (entry === undefined) {
      return;
    }
    const sig: Signature = this.checker.signatureOf(defId);
    const mirResult = this.borrowChecker.mirOf(defId);
    const mirFunc: MirFunction | null = mirResult.mir;
    if (mirFunc === null || mirFunc.body === null) {
      // Extern / intrinsic / meta functions: the prototype is already
      // in the workspace header and no body is needed.  For any other
      // function, missing MIR is expected for AMU-intercepted dependency
      // modules whose ordinary (non-const, non-generic, non-meta)
      // runtime MIR is not stored in AMU Section 5 (§18.5 sentinel
      // rule). In that case, the function is already compiled into the
      // dependency's object file — only ICE `F0901` when the module was
      // built from source (not AMU-backed) to catch genuine codegen bugs.
      if (this.shouldEmitRuntimeCFunction(defId) && !isAmuBackedModule) {
        this.reportIce(
          "F0901",
          `no MIR body for source-backed non-extern function ${entry.name} (DefId ${defId as number})`,
        );
      }
      return;
    }
    for (const local of mirFunc.body.locals) {
      const localRepr: TypeRepr = this.interner.resolve(local.type);
      if (localRepr.kind === "Error") {
        this.reportIce(
          "F0906",
          `Error-typed local in source-backed function ${entry.name} (DefId ${defId as number})`,
        );
        return;
      }
    }
    const mangledName: string = this.mangleFunctionName(defId, moduleEntry.namespace, entry.name);
    const captureIds: Set<number> = this.mergeCaptureLocalIds(
      mirResult.closureSites,
      mirResult.asyncBlockSites,
    );
    const cleanedBody: MirBody = cleanupMirBody(
      this.prepareCloneForEmission(mirFunc.body, defId),
      this.interner,
      this.layout,
      this.checker,
      captureIds,
      (id: DefId) => this.isConstItemDefId(id),
    );
    if (this.checker.isAsyncFunction(defId) || mirBodyHasSuspend(cleanedBody)) {
      if (!this.checker.isAsyncFunction(defId)) {
        this.reportIce(
          "F0905",
          `MIR for ${entry.name} (DefId ${defId as number}) contains Suspend but would be emitted as ordinary C`,
        );
        return;
      }
      this.registerAsyncFunctionSite(
        defId,
        cleanedBody,
        mangledName,
        sig,
        mirResult.closureSites,
        mirResult.asyncBlockSites,
        boundIfaceCallees,
      );
      this.functionCount += 1;
      return;
    }
    let returnType: string;
    if (sig.raises.length > 0) {
      const okTid = this.interner.intern(sig.returnType ?? { kind: "Void" });
      const errTid = this.interner.intern(sig.raises[0]!);
      const resultRecord = this.layout.registerResultType(okTid, errTid);
      returnType = resultRecord.cTypeName;
    } else {
      returnType = this.returnTypeNameOf(sig.returnType);
    }
    const paramTypes: string[] = sig.params.map((p) => this.typeNameOf(p.ty));
    emitter.appendBlank();
    emitter.appendComment(`Function: ${entry.name} (DefId ${defId})`);
    // Emit the function signature with named parameters (NON-static).
    const paramNames: string[] = sig.params.map(
      (_p, i) => `${paramTypes[i]!} _arg${i} ASTER_UNUSED`,
    );
    const paramDecls: string = paramNames.length > 0 ? paramNames.join(", ") : "void";
    emitter.beginBlock(`${returnType} ${mangledName}(${paramDecls})`);
    const cleanedFunc: MirFunction = { ...mirFunc, body: cleanedBody };
    const expr: CExprLowering = new CExprLowering(
      this.interner,
      this.layout,
      this.checker,
      this.defTable,
      cleanedFunc,
      (id: DefId) => this.namespaceOf(id),
      (id: DefId, mp: string, n: string) => this.mangleFunctionName(id, mp, n),
      mirResult.typeInfoAccessorCallees,
      this.makeIceReporter(),
      (
        calleeDefId: DefId,
        argTypeIds: readonly TypeId[],
        resultTypeId?: TypeId,
        calleeFnType?: TypeId,
      ) => this.resolveMonoCalleeName(calleeDefId, argTypeIds, resultTypeId, calleeFnType),
      (ifaceMethodDefId: DefId, ifaceDefId: DefId, recvTypeId: TypeId) =>
        this.resolveConcreteMethodName(ifaceMethodDefId, ifaceDefId, recvTypeId),
      this.tuLiteralPool,
    );
    this.wireFunctionItemTrampolines(expr);
    const returnsValue: boolean =
      (sig.returnType !== null && sig.returnType.kind !== "Void") || sig.raises.length > 0;
    const panic: CPanicUnwind = new CPanicUnwind(
      returnsValue,
      returnType,
      this.cleanupCounter,
      this.panicStrategy,
    );
    this.cleanupCounter += 1;
    const stmt: CStmtLowering = new CStmtLowering(
      this.interner,
      this.layout,
      this.checker,
      this.defTable,
      cleanedFunc,
      expr,
      panic,
      new Map(),
      sig.returnType,
      this.interner,
      this.finalizerMethods,
      this.vtableBuilder,
      (methodDefId: DefId, placeTypeId: TypeId) =>
        this.resolveFinalizerName(methodDefId, placeTypeId),
      mirResult.closureSites,
      this.closureLowering,
      null,
      mirResult.asyncBlockSites,
      this.asyncLowering,
    );
    stmt.lowerBody(emitter, cleanedBody);
    if (boundIfaceCallees !== undefined) {
      for (const ifaceMethodDefId of expr.getBoundInterfaceCallees()) {
        boundIfaceCallees.add(ifaceMethodDefId);
      }
    }
    if (
      returnType !== "void" &&
      returnType !== "aster_Void_ret_t" &&
      !this.bodyAlwaysReturns(cleanedBody, sig.raises.length > 0)
    ) {
      // This defensive append fabricates a return value for a
      // non-void body that MIR-level analysis could not prove always
      // returns. For an accepted program the phase-7/8 contract makes
      // this unreachable; when it fires it is a contract violation, and
      // the previously silent fabricated `return {0};` masked it. Keep
      // the append (C requires every non-void path to return — removing
      // it would produce invalid C) but make the violation loud.
      this.reportIce(
        "F0903",
        `non-void body of ${entry.name} was not proven to always return; a fabricated zero return was appended`,
      );
      const zstInit =
        sig.returnType !== null && this.layout.layoutOf(this.interner.intern(sig.returnType)).isZst
          ? "{}"
          : "{0}";
      const defaultRet: string =
        returnType === "aster_void_t"
          ? "return (aster_void_t){};"
          : `return (${returnType})${zstInit};`;
      emitter.appendLine(defaultRet);
    }
    emitter.endBlock();
    this.functionCount += 1;
  }

  /**
   * Determine whether every reachable control-flow path through the
   * given MIR body terminates with an explicit `Return` instruction.
   *
   * The analysis is a fixpoint over the body's control-flow blocks:
   *
   * - A block whose terminator is `Return` is a return-sink.
   * - A block whose terminator is `Goto(t)` is a return-sink iff `t` is.
   * - A block whose terminator is `Branch(then, else)` is a return-sink
   *   iff both `then` and `else` are.
   * - A block whose terminator is `Call(next, unwind)` is a return-sink
   *   iff `next` is (and `unwind` is, when present or when
   *   `panicUnwindReturns` is true — the `CPanicUnwind` layer
   *   guarantees a return on every unwind edge).
   * - A block whose terminator is `Suspend(r)` is a return-sink iff
   *   `r` is (in C, the suspend point falls through to the resume
   *   block, so the return analysis follows the resume edge).
   * - `Drop` is not a true terminator; the analysis walks backward past
   *   trailing `Drop` instructions to find the actual terminator.
   * - Back-edges (cycles) are treated as return-sinks under the
   *   assumption that well-formed Aster functions terminate. This
   *   avoids spuriously emitting unreachable default returns inside
   *   loops that do exit via a `Return` block.
   *
   * @param body - The lowered MIR body to analyse.
   * @param panicUnwindReturns - When true, all `Call` unwind edges are
   *   treated as return-sinks because `CPanicUnwind` emits a return.
   * @returns `true` when every reachable path ends in `Return`.
   */
  private bodyAlwaysReturns(body: MirBody, panicUnwindReturns: boolean = false): boolean {
    if (body.blocks.length === 0) {
      return false;
    }
    const blockById: Map<number, BasicBlock> = new Map();
    for (const b of body.blocks) {
      blockById.set(b.id, b);
    }
    const memo: Map<number, boolean> = new Map();
    const visiting: Set<number> = new Set();
    const resolve = (blockId: number): BasicBlock | undefined => blockById.get(blockId);
    const analyze = (blockIdNum: number): boolean => {
      const cached: boolean | undefined = memo.get(blockIdNum);
      if (cached !== undefined) {
        return cached;
      }
      if (visiting.has(blockIdNum)) {
        return true;
      }
      visiting.add(blockIdNum);
      const block: BasicBlock | undefined = resolve(blockIdNum);
      if (block === undefined) {
        visiting.delete(blockIdNum);
        memo.set(blockIdNum, false);
        return false;
      }
      const instrs: readonly MirInstr[] = block.instructions;
      if (instrs.length === 0) {
        visiting.delete(blockIdNum);
        memo.set(blockIdNum, false);
        return false;
      }
      let result: boolean = false;
      let idx: number = instrs.length - 1;
      while (idx >= 0) {
        const term: MirInstr = instrs[idx]!;
        if (term.kind === "Drop") {
          idx -= 1;
          continue;
        }
        if (term.kind === "Return") {
          result = true;
        } else if (term.kind === "Goto") {
          result = analyze(term.target);
        } else if (term.kind === "Branch") {
          result = analyze(term.then) && analyze(term.else);
        } else if (term.kind === "Call") {
          const nextReturns: boolean = analyze(term.next);
          const unwindReturns: boolean =
            term.unwind === null || panicUnwindReturns ? true : analyze(term.unwind);
          result = nextReturns && unwindReturns;
        } else if (term.kind === "Suspend") {
          result = analyze(term.resumeBlock);
        } else {
          result = false;
        }
        break;
      }
      visiting.delete(blockIdNum);
      memo.set(blockIdNum, result);
      return result;
    };
    const entryId: number = body.blocks[0]!.id;
    const entryReturns: boolean = analyze(entryId);
    return entryReturns;
  }

  /**
   * Emit a specialized MonoIr function body (Master Plan §15.4 / §16 / §19).
   *
   * @param emitter           - C emitter for this TU.
   * @param mono              - Specialized monomorphization result.
   * @param moduleEntry       - Owning module.
   * @param boundIfaceCallees - Accumulator for residual Tier 2/3 stubs.
   */
  private emitMonoFunctionDefinition(
    emitter: CEmitter,
    mono: MonoResult,
    moduleEntry: ModuleEntry,
    boundIfaceCallees?: Set<DefId>,
  ): void {
    void moduleEntry;
    if (mono.mir.body === null) {
      return;
    }
    if (!this.shouldEmitSpecializedMono(mono)) {
      return;
    }
    const entry: SymbolEntry | undefined = this.defTable.lookup(mono.sourceDefId);
    const name: string = entry !== undefined ? entry.name : "anon";
    const sig: Signature = this.checker.signatureOf(mono.sourceDefId);
    const body: MirBody = mono.mir.body;
    const mangledName: string = this.mangleMonoFunctionName(mono);
    const cleanedBodyEarly: MirBody = cleanupMirBody(
      body,
      this.interner,
      this.layout,
      this.checker,
      this.mergeCaptureLocalIds(mono.closureSites, mono.asyncBlockSites),
      (id: DefId) => this.isConstItemDefId(id),
    );
    if (this.checker.isAsyncFunction(mono.sourceDefId) || mirBodyHasSuspend(cleanedBodyEarly)) {
      if (!this.checker.isAsyncFunction(mono.sourceDefId)) {
        this.reportIce(
          "F0905",
          `specialized MIR for ${name} (DefId ${mono.sourceDefId as number}) contains Suspend but would be emitted as ordinary C`,
        );
        return;
      }
      this.registerAsyncFunctionSite(
        mono.sourceDefId,
        cleanedBodyEarly,
        mangledName,
        sig,
        mono.closureSites,
        mono.asyncBlockSites,
        boundIfaceCallees,
      );
      this.functionCount += 1;
      return;
    }
    let returnType: string;
    if (sig.raises.length > 0) {
      const okTid =
        body.locals.length > 0
          ? body.locals[0]!.type
          : this.interner.intern(sig.returnType ?? { kind: "Void" });
      const errTid = this.interner.intern(sig.raises[0]!);
      const resultRecord = this.layout.registerResultType(okTid, errTid);
      returnType = resultRecord.cTypeName;
    } else if (body.locals.length > 0) {
      returnType = this.returnTypeNameOf(this.interner.resolve(body.locals[0]!.type));
    } else {
      returnType = this.returnTypeNameOf(sig.returnType);
    }
    const paramDeclsParts: string[] = [];
    for (let i: number = 0; i < body.argCount; i += 1) {
      const local = body.locals[i + 1];
      if (local === undefined) {
        continue;
      }
      // Apply the same aggregate-substitution fix as in
      // emitMonoPrototype: when the mono has type substitutions
      // and a parameter's inner aggregate type has args that are
      // still TypeVars (keys in the mono substitution map),
      // substitute from the signature's first param type.
      let paramTypeId: TypeId = local.type;
      const paramRepr: TypeRepr = this.interner.resolve(paramTypeId);
      let innerRepr: TypeRepr = paramRepr;
      const isRefParam: boolean = innerRepr.kind === "Ref" || innerRepr.kind === "Ptr";
      if (isRefParam) {
        const innerTypeId: TypeId = (paramRepr as { inner: TypeId }).inner;
        innerRepr = this.interner.resolve(innerTypeId);
      }
      const isAggregate: boolean =
        innerRepr.kind === "Opaque" ||
        innerRepr.kind === "Struct" ||
        innerRepr.kind === "Enum" ||
        innerRepr.kind === "Union";
      const innerDefId: number | undefined = isAggregate
        ? (innerRepr as { defId: number }).defId
        : undefined;
      const innerArgs: TypeId[] = isAggregate ? (innerRepr as { args: TypeId[] }).args : [];
      // Same dual-check as emitMonoPrototype: handle both the
      // normal case (args contain TypeVar keys in the subst map)
      // and the AMU-loaded case (args empty on a generic aggregate).
      // Non-generic aggregates keep their concrete typedef; see
      // emitMonoPrototype.
      const aggregateIsGeneric: boolean =
        innerDefId !== undefined &&
        this.checker.signatureOf(innerDefId as DefId).genericParams.length > 0;
      const hasUnsubstitutedArg: boolean =
        isAggregate &&
        mono.substs.types.size > 0 &&
        (innerArgs.some((arg: TypeId) => {
          const argRepr: TypeRepr = this.interner.resolve(arg);
          return argRepr.kind === "TypeVar" && mono.substs.types.has(argRepr.id);
        }) ||
          (innerArgs.length === 0 && aggregateIsGeneric));
      if (isAggregate && hasUnsubstitutedArg) {
        let selfRepr: TypeRepr = sig.selfType;
        const selfIsAggregate: boolean =
          selfRepr.kind === "Opaque" ||
          selfRepr.kind === "Struct" ||
          selfRepr.kind === "Enum" ||
          selfRepr.kind === "Union";
        if (!selfIsAggregate && sig.params.length > 0) {
          let candidateRepr: TypeRepr = sig.params[0]!.ty;
          if (candidateRepr.kind === "Ref" || candidateRepr.kind === "Ptr") {
            candidateRepr = this.interner.resolve((candidateRepr as { inner: TypeId }).inner);
          }
          const candIsAggregate: boolean =
            candidateRepr.kind === "Opaque" ||
            candidateRepr.kind === "Struct" ||
            candidateRepr.kind === "Enum" ||
            candidateRepr.kind === "Union";
          if (candIsAggregate) {
            selfRepr = candidateRepr;
          }
        }
        const selfDefId: number | undefined =
          selfRepr.kind === "Opaque" ||
          selfRepr.kind === "Struct" ||
          selfRepr.kind === "Enum" ||
          selfRepr.kind === "Union"
            ? (selfRepr as { defId: number }).defId
            : undefined;
        const selfArgs: TypeId[] =
          selfRepr.kind === "Opaque" ||
          selfRepr.kind === "Struct" ||
          selfRepr.kind === "Enum" ||
          selfRepr.kind === "Union"
            ? (selfRepr as { args: TypeId[] }).args
            : [];
        const selfMatchesInner: boolean =
          selfDefId !== undefined &&
          selfDefId === innerDefId &&
          (selfArgs.length > 0 || sig.genericParams.length > 0);
        if (selfMatchesInner) {
          const substMap: Map<number, TypeId> = new Map();
          for (const [tvId, concreteId] of mono.substs.types) {
            substMap.set(tvId, concreteId);
          }
          // Use the signature's self-type as template when it has
          // args; otherwise build from inner defId + genericParams.
          let template: TypeRepr;
          if (selfArgs.length > 0) {
            template = selfRepr;
          } else if (sig.genericParams.length > 0 && innerDefId !== undefined) {
            const tvArgs: TypeId[] = sig.genericParams.map((gp: DefId): TypeId =>
              this.interner.intern({ kind: "TypeVar", id: gp }),
            );
            template = {
              kind: innerRepr.kind,
              defId: innerDefId,
              args: tvArgs,
            } as TypeRepr;
          } else {
            template = selfRepr;
          }
          const substituted: TypeRepr = this.layout.substituteTypeVarsForCodegen(
            template,
            substMap,
          );
          if (isRefParam) {
            const refKind: "Ref" | "Ptr" = paramRepr.kind === "Ref" ? "Ref" : "Ptr";
            paramTypeId = this.interner.intern({
              kind: refKind,
              inner: this.interner.intern(substituted),
              mutable: paramRepr.kind === "Ref" ? paramRepr.mutable : false,
            });
          } else {
            paramTypeId = this.interner.intern(substituted);
          }
        }
      }
      const pty: string = this.typeNameOf(this.interner.resolve(paramTypeId));
      paramDeclsParts.push(`${pty} _arg${i} ASTER_UNUSED`);
    }
    const paramDecls: string = paramDeclsParts.length > 0 ? paramDeclsParts.join(", ") : "void";
    const cleanedBody: MirBody = cleanupMirBody(
      body,
      this.interner,
      this.layout,
      this.checker,
      this.mergeCaptureLocalIds(mono.closureSites, mono.asyncBlockSites),
      (id: DefId) => this.isConstItemDefId(id),
    );
    emitter.appendBlank();
    emitter.appendComment(
      `Monomorphized: ${name} (DefId ${mono.sourceDefId as number}, key ${mono.key})`,
    );
    emitter.beginBlock(`${returnType} ${mangledName}(${paramDecls})`);
    const cleanedFunc: MirFunction = { ...mono.mir, body: cleanedBody };
    const expr: CExprLowering = new CExprLowering(
      this.interner,
      this.layout,
      this.checker,
      this.defTable,
      cleanedFunc,
      (id: DefId) => this.namespaceOf(id),
      (id: DefId, mp: string, n: string) => this.mangleFunctionName(id, mp, n),
      new Set(),
      this.makeIceReporter(),
      (
        calleeDefId: DefId,
        argTypeIds: readonly TypeId[],
        resultTypeId?: TypeId,
        calleeFnType?: TypeId,
      ) => this.resolveMonoCalleeName(calleeDefId, argTypeIds, resultTypeId, calleeFnType),
      (ifaceMethodDefId: DefId, ifaceDefId: DefId, recvTypeId: TypeId) =>
        this.resolveConcreteMethodName(ifaceMethodDefId, ifaceDefId, recvTypeId),
      this.tuLiteralPool,
    );
    this.wireFunctionItemTrampolines(expr);
    const returnsValue: boolean =
      (sig.returnType !== null && sig.returnType.kind !== "Void") || sig.raises.length > 0;
    const panic: CPanicUnwind = new CPanicUnwind(
      returnsValue,
      returnType,
      this.cleanupCounter,
      this.panicStrategy,
    );
    this.cleanupCounter += 1;
    const substReturn: TypeRepr | null = this.specializedMonoReturnType(mono);
    const stmt: CStmtLowering = new CStmtLowering(
      this.interner,
      this.layout,
      this.checker,
      this.defTable,
      cleanedFunc,
      expr,
      panic,
      new Map(),
      substReturn,
      this.interner,
      this.finalizerMethods,
      this.vtableBuilder,
      (methodDefId: DefId, placeTypeId: TypeId) =>
        this.resolveFinalizerName(methodDefId, placeTypeId),
      mono.closureSites,
      this.closureLowering,
      null,
      mono.asyncBlockSites,
      this.asyncLowering,
    );
    stmt.lowerBody(emitter, cleanedBody);
    if (boundIfaceCallees !== undefined) {
      for (const ifaceMethodDefId of expr.getBoundInterfaceCallees()) {
        boundIfaceCallees.add(ifaceMethodDefId);
      }
    }
    if (
      returnType !== "void" &&
      returnType !== "aster_Void_ret_t" &&
      !this.bodyAlwaysReturns(cleanedBody, sig.raises.length > 0)
    ) {
      // Loud contract-violation report for the monomorphized
      // emission path (mirrors the generic path's reportIce above) — the
      // appended zero return is defense, never silence.
      this.reportIce(
        "F0903",
        `non-void monomorphized body of ${name} was not proven to always return; a fabricated zero return was appended`,
      );
      const zstInit =
        substReturn !== null && this.layout.layoutOf(this.interner.intern(substReturn)).isZst
          ? "{}"
          : "{0}";
      const defaultRet: string =
        returnType === "aster_void_t"
          ? "return (aster_void_t){};"
          : `return (${returnType})${zstInit};`;
      emitter.appendLine(defaultRet);
    }
    emitter.endBlock();
    this.functionCount += 1;
  }

  /**
   * Emit forward declarations (prototypes) for interface method stubs.
   * C requires a declaration before use. The stub bodies are emitted
   * in {@link emitBoundInterfaceMethodStubs} (Pass 3b), but function
   * bodies emitted in Pass 3 may call these stubs, so the forward
   * declarations must appear before Pass 3.
   *
   * Master Plan §17: this emission path must be
   * unreachable once monomorphization has completed. The comment
   * "Forward declarations for interface-method stubs" and any actual
   * prototype declarations are emitted ONLY when at least one entry in
   * `boundIfaceCallees` has NO concrete monomorphization. When every
   * entry has mono (the good-package case), this method emits nothing —
   * the comment never appears, confirming every interface-method call
   * site resolved to a concrete, non-stub implementation.
   *
   * @param emitter           - The C emitter for this TU.
   * @param boundIfaceCallees - Interface-method DefIds to forward-declare.
   */
  private emitBoundInterfaceMethodForwardDecls(
    emitter: CEmitter,
    boundIfaceCallees: ReadonlySet<DefId>,
  ): void {
    // Pre-filter: collect only entries that have NO concrete mono result.
    // If all entries have mono, emit nothing (the comment + declarations
    // are the "unreachable once mono completed" path).
    const unresolved: DefId[] = [];
    for (const methodDefId of boundIfaceCallees) {
      const existingMonoFwd: MonoResult[] | undefined = this.monoBySourceDefId.get(methodDefId);
      if (existingMonoFwd !== undefined && existingMonoFwd.length > 0) {
        continue;
      }
      unresolved.push(methodDefId);
    }
    if (unresolved.length === 0) {
      return;
    }
    emitter.appendComment("=== Forward declarations for interface-method stubs ===");
    for (const methodDefId of unresolved) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(methodDefId);
      if (entry === undefined) {
        continue;
      }
      const sig: Signature = this.checker.signatureOf(methodDefId);
      const modulePath: string =
        this.namespaceOf(methodDefId) ?? this.modulePathOfInterfaceMethod(methodDefId);
      const mangledName: string = this.mangleFunctionName(methodDefId, modulePath, entry.name);
      // Build a proper prototype from the signature so the
      // forward declaration matches the stub body emitted by
      // emitBoundInterfaceMethodStubs.
      let fRetType: string;
      if (sig.raises.length > 0) {
        const okTid = this.interner.intern(sig.returnType ?? { kind: "Void" });
        const errTid = this.interner.intern(sig.raises[0]!);
        this.emitDependentTypedefs(emitter, okTid);
        this.emitDependentTypedefs(emitter, errTid);
        const resultRecord = this.layout.registerResultType(okTid, errTid);
        fRetType = resultRecord.cTypeName;
      } else {
        fRetType = this.returnTypeNameOf(sig.returnType);
      }
      const fParamTypes: string[] = [];
      for (let pi = 0; pi < sig.params.length; pi++) {
        const p = sig.params[pi]!;
        if (pi === 0 && (p.ty.kind === "Ref" || p.ty.kind === "Ptr")) {
          fParamTypes.push("void*");
          continue;
        }
        const pTid = this.interner.intern(p.ty);
        this.emitDependentTypedefs(emitter, pTid);
        fParamTypes.push(this.typeNameOf(this.interner.resolve(pTid)));
      }
      const fParamList: string = fParamTypes.length > 0 ? fParamTypes.join(", ") : "void";
      emitter.appendLine(`${fRetType} ${mangledName}(${fParamList});`);
    }
    emitter.appendBlank();
  }

  /**
   * Emit linkable stub bodies for interface methods referenced via Tier 2/3
   * bound calls on non-existential receivers (Master Plan §8.4).
   *
   * Master Plan §17: this emission path must be
   * unreachable once monomorphization has completed for a given DefId.
   * Phase 9 monomorphization runs to a fixed point before Phase 10 C
   * codegen, so for any package that successfully monomorphizes all
   * referenced interface methods, every interface-method call site
   * resolves to a concrete, non-stub implementation via
   * {@link CExprLowering}'s `concreteMethodResolver` / `monoCalleeResolver`.
   * The previous stub-body emitter (zero-init `return` / empty `return;`)
   * is permanently retired: emitting a function body whose sole content is
   * a zero-init return for an interface method that possesses a concrete
   * witness is strictly forbidden. This method is now a complete no-op so
   * no `.c` file ever contains the "Interface method stub" comment or the
   * characteristic zero-init Result / void return pattern.
   *
   * @param emitter           - The C emitter for this TU (unused).
   * @param boundIfaceCallees - Interface-method DefIds referenced (unused).
   * @param moduleEntry       - Enclosing module (unused).
   */
  private emitBoundInterfaceMethodStubs(
    emitter: CEmitter,
    boundIfaceCallees: ReadonlySet<DefId>,
    moduleEntry: ModuleEntry,
  ): void {
    void emitter;
    void boundIfaceCallees;
    void moduleEntry;
    // Intentionally emits nothing. See method docstring.
  }

  /**
   * Module-path fallback for interface methods (parent SymbolEntry is
   * the interface). Matches {@link CExprLowering.modulePathOf} when
   * {@link namespaceOf} has no entry.
   *
   * @param methodDefId - Interface method DefId.
   * @returns Interface name or `"_anon"`.
   */
  private modulePathOfInterfaceMethod(methodDefId: DefId): string {
    const entry: SymbolEntry | undefined = this.defTable.lookup(methodDefId);
    if (entry === undefined || entry.parentModule === null) {
      return "_anon";
    }
    const parent: SymbolEntry | undefined = this.defTable.lookup(entry.parentModule);
    return parent !== undefined ? parent.name : "_anon";
  }

  /**
   * Whether a module namespace has source that will be emitted as a `.c` file.
   *
   * @param ns - The module namespace path.
   * @returns `true` if the module has source and is not AMU-only.
   */
  private isModuleNamespaceEmitted(ns: string): boolean {
    for (const resolved of this.resolvedModules.values()) {
      if (resolved.namespace === ns && resolved.rawModules.length > 0) {
        return true;
      }
    }
    return false;
  }

  /**
   * Whether a MonoIr specialization is a runtime C symbol (Master Plan
   * §15.4 / §16 / §17.20).
   *
   * Generic `meta fun` / `@intrinsic` helpers are monomorphized for
   * CTFE (every valid meta function must actually execute). Those
   * specializations are not C functions — emitting
   * `panic "Compiler Intrinsic"` bodies as C is an inexpressible
   * mapping (`F0903`). Generic `const fun` specializations *are* C
   * symbols (Spec §6.4.1 dual execution).
   *
   * @param mono - Monomorphization result.
   * @returns `true` when codegen must emit a C definition.
   */
  private shouldEmitSpecializedMono(mono: MonoResult): boolean {
    if (this.specializedHasPoison(mono)) {
      return false;
    }
    const sig: Signature = this.checker.signatureOf(mono.sourceDefId);
    return !this.isCompileTimeOnlyFunction(mono.sourceDefId, sig);
  }

  /**
   * Specialized return type of a MonoIr body (Master Plan §16).
   *
   * `signatureOf(sourceDefId)` is the generic template and may still
   * mention TypeVar `T`. C lowering of `Return` must use the substituted
   * MIR return slot (or an explicit subst of the template) so every
   * valid generic instantiation — including those produced by `meta fun`
   * expansion — has a C-representable return type.
   *
   * @param mono - Monomorphization result.
   * @returns Concrete return `TypeRepr`, or `null` for Void.
   */
  private specializedMonoReturnType(mono: MonoResult): TypeRepr | null {
    const sig: Signature = this.checker.signatureOf(mono.sourceDefId);
    const body: MirBody | null = mono.mir.body;
    if (body !== null && body.locals.length > 0) {
      const slot: TypeId = body.locals[0]!.type;
      if (!this.layout.isGenericTemplateType(slot)) {
        return this.interner.resolve(slot);
      }
    }
    if (sig.returnType === null) {
      return sig.returnType;
    }
    const substMap: Map<number, TypeId> = new Map(mono.substs.types);
    return this.layout.substituteTypeVarsForCodegen(sig.returnType, substMap);
  }

  /**
   * Whether a function is compile-time-only and therefore not a C symbol
   * (Master Plan §15.4 / §16 / §17.20 / Spec §6.4.1).
   *
   * `meta fun` is expanded by CTFE and never exists as a runtime C
   * function. `@intrinsic` bodies are intercepts, not standalone C
   * functions. `const fun` is **not** compile-time-only: Spec §6.4.1
   * dual execution requires a C definition so runtime calls (e.g.
   * `File::open` → `mode_to_flags`, `println` expansion helpers such
   * as `parse_format`) are real symbols, while CTFE still evaluates
   * the same MIR when all inputs are known.
   *
   * @param defId - Function DefId.
   * @param sig   - Function signature.
   * @returns `true` when codegen must not emit C for this function.
   */
  private isCompileTimeOnlyFunction(defId: DefId, sig: Signature): boolean {
    if (this.checker.isMetaFunction(defId)) {
      return true;
    }
    return sig.attributes.some(
      (a: Attribute): boolean => a.name === "meta" || a.name === "intrinsic",
    );
  }

  /**
   * Install the precomputed CTFE fold results. Called by the driver after
   * it awaits
   * `ctfe_eval` for every candidate reported by
   * {@link collectConstFunFoldCandidates}.
   *
   * @param results - Fold key → folded MIR rvalue. Keys absent from
   *                  the map keep their runtime call.
   */
  public setConstFunFoldResults(results: ReadonlyMap<string, FoldedCallValue>): void {
    this.constFunFoldResults = results;
  }

  /**
   * Install the scalar folded constant per fold key (the chain
   * propagation source — see {@link constFunFoldConstants}). Called by
   * the driver alongside {@link setConstFunFoldResults}.
   *
   * @param constants - Fold key → folded scalar constant.
   */
  public setConstFunFoldConstants(constants: ReadonlyMap<string, Constant>): void {
    this.constFunFoldConstants = constants;
  }

  /**
   * Walk the bodies about to be emitted and report every `const fun`
   * call whose arguments are all foldable compile-time constants. The driver awaits
   * `ctfe_eval` for each unique {@link constFunFoldKey} and hands the
   * results back via {@link setConstFunFoldResults}.
   *
   * The walk mirrors the emission enumeration: non-generic runtime
   * function MIR (`topLevelDefIds` per resolved module — including
   * `const fun` bodies themselves, which may call further `const funs`)
   * plus this session's specialized MonoIr bodies, each including its
   * closure and async-block sub-bodies (their foldable calls fold the
   * same way when those sub-bodies are emitted).
   *
   * Argument values are resolved through a per-block constant
   * environment ({@link BlockConstEnv}): a call argument may be a local
   * whose last same-block definition is a compile-time constant or an
   * already-folded call, which is what lets chains like
   * `var a = g(1); var b = f(a);` fold once `g`'s result is installed.
   * The environment's kill rules are conservative (any non-folded call
   * or write through a dereference clears the block's entries), so a
   * reported candidate's argument values are always exact.
   *
   * @returns The deduplicated candidate list.
   */
  public collectConstFunFoldCandidates(): ConstFunFoldCandidate[] {
    const candidates: ConstFunFoldCandidate[] = [];
    const seen: Set<string> = new Set<string>();
    const isFoldableGRef = (defId: DefId): boolean => {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined) {
        return false;
      }
      return isFoldableGlobalRefConst(defId, entry.kind);
    };
    const walkBody = (body: MirBody): void => {
      const inEnvs: Map<number, BlockConstEnv> = computeBlockInEnvs(
        body,
        (defId: DefId): boolean => this.isFoldableConstFunCallee(defId),
        isFoldableGRef,
        this.constFunFoldConstants,
      );
      for (let bi: number = 0; bi < body.blocks.length; bi += 1) {
        const env: BlockConstEnv = (inEnvs.get(bi) ?? new BlockConstEnv()).copy();
        for (const instr of body.blocks[bi]!.instructions) {
          if (instr.kind === "Call") {
            const keyRes: Result<string, string> = constFunCallFoldKey(
              instr,
              env,
              (defId: DefId): boolean => this.isFoldableConstFunCallee(defId),
              isFoldableGRef,
            );
            if (keyRes.ok && !seen.has(keyRes.value)) {
              seen.add(keyRes.value);
              const args: Constant[] = [];
              for (const a of instr.args) {
                const knownRes: Result<Constant, string> = env.constantOfOperand(a);
                if (knownRes.ok) {
                  args.push(knownRes.value);
                }
              }
              const func: Operand = instr.func;
              if (
                func.kind === "Const" &&
                func.value.kind === "GlobalRef" &&
                args.length === instr.args.length
              ) {
                candidates.push({ calleeDefId: func.value.defId, args });
              }
            }
          }
          env.observe(
            instr,
            (defId: DefId): boolean => this.isFoldableConstFunCallee(defId),
            isFoldableGRef,
            this.constFunFoldConstants,
          );
        }
      }
    };
    const walkFunctionWithSubBodies = (mirResult: MirOfResult): void => {
      if (mirResult.mir.body !== null) {
        walkBody(mirResult.mir.body);
      }
      for (const closure of mirResult.closureSites) {
        walkBody(closure.bodyMir);
      }
      for (const asyncBlock of mirResult.asyncBlockSites) {
        walkBody(asyncBlock.bodyMir);
      }
    };
    for (const resolved of this.resolvedModules.values()) {
      for (const defId of resolved.topLevelDefIds) {
        const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
        if (entry === undefined || entry.kind !== "function") {
          continue;
        }
        // `const fun` bodies themselves are walked: they may call
        // further const funs with constant arguments, and those calls
        // fold the same way when the body is emitted.
        if (!this.shouldEmitRuntimeCFunction(defId) && !this.checker.isConstFunction(defId)) {
          continue;
        }
        walkFunctionWithSubBodies(this.borrowChecker.mirOf(defId));
      }
    }
    for (const mono of this.specializedMonoResults) {
      if (!this.shouldEmitSpecializedMono(mono)) {
        continue;
      }
      if (mono.mir.body !== null) {
        walkBody(mono.mir.body);
      }
      for (const closure of mono.closureSites) {
        walkBody(closure.bodyMir);
      }
      for (const asyncBlock of mono.asyncBlockSites) {
        walkBody(asyncBlock.bodyMir);
      }
    }
    return candidates;
  }

  /**
   * Whether `defId` names a `const fun` that this fold pass may CTFE:
   * the callee is `const`, and neither its signature nor its return
   * type is an unspecialized generic template (the MetaVm executes the
   * source-level MIR, so TypeVar-bearing bodies are excluded).
   *
   * @param defId - Candidate callee DefId.
   * @returns `true` when the callee may be folded.
   */
  private isFoldableConstFunCallee(defId: DefId): boolean {
    if (!this.checker.isConstFunction(defId)) {
      return false;
    }
    if (this.checker.isMetaFunction(defId)) {
      return false;
    }
    const sig: Signature = this.checker.signatureOf(defId);
    if (sig.genericParams.length > 0) {
      return false;
    }
    if (
      sig.returnType !== null &&
      this.layout.isGenericTemplateType(this.interner.intern(sig.returnType))
    ) {
      return false;
    }
    return true;
  }

  /**
   * Prepare a body clone for emission cleanup: apply the conservative
   * `@inline` expansion and then the precomputed CTFE folds
   * to a fresh clone and hand the result to
   * {@link cleanupMirBody}. The inline pass runs first so calls that land
   * inside expanded regions still see the fold results (their candidates
   * were collected over the original bodies). When the body has no inline
   * candidates and no fold results are installed the body is passed
   * through untouched — `cleanupMirBody` performs its own clone, so the
   * zero-candidates path adds no overhead.
   *
   * @param body        - The cached MIR body (never mutated).
   * @param callerDefId - The function being emitted (for the
   *                      no-self-expansion rule), or `null` when unknown.
   * @returns The clone to feed into {@link cleanupMirBody}.
   */
  private prepareCloneForEmission(body: MirBody, callerDefId: DefId | null): MirBody {
    // Async callers are excluded from expansion (sequencing):
    // their bodies are re-lowered into poll state machines whose block /
    // Return conventions the inliner does not perturb by design.
    const inlineSafeCaller: boolean =
      callerDefId === null ||
      (!this.checker.isAsyncFunction(callerDefId) && !mirBodyHasSuspend(body));
    const hasInlineSites: boolean =
      inlineSafeCaller &&
      bodyHasInlineCallSite(body, (calleeDefId: DefId): Result<MirBody, string> =>
        this.resolveInlineCalleeBody(callerDefId, calleeDefId),
      );
    if (!hasInlineSites && this.constFunFoldResults.size === 0) {
      return body;
    }
    const clone: MirBody = cloneMirBody(body);
    if (hasInlineSites) {
      applyInlineExpansion(
        clone,
        (calleeDefId: DefId): Result<MirBody, string> =>
          this.resolveInlineCalleeBody(callerDefId, calleeDefId),
        (typeId: TypeId): boolean => this.interner.resolve(typeId).kind === "Never",
      );
    }
    if (this.constFunFoldResults.size > 0) {
      applyConstFunFolds(
        clone,
        this.constFunFoldResults,
        this.constFunFoldConstants,
        (defId: DefId): boolean => this.isFoldableConstFunCallee(defId),
        (defId: DefId): boolean => {
          const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
          return entry !== undefined && isFoldableGlobalRefConst(defId, entry.kind);
        },
      );
    }
    return clone;
  }

  /**
   * Resolve the MIR body of a direct callee when it satisfies every
   * eligibility rule of the conservative `@inline` expansion. Any disqualifying property — explicit
   * attribute missing, extern / meta / const fun, generic template,
   * raising / async / Task-linear signature, closure / async-block /
   * reflection registrations, `defer` sites, `Suspend`, unwinding calls,
   * or self-recursion — yields `err` with the reason, which simply keeps
   * the runtime call (the correct output; ineligibility is a legitimate
   * outcome, not a failure). The returned body is the cached `mir_of`
   * body and is never mutated: the expansion copies instructions out of
   * it into a caller clone.
   *
   * @param callerDefId - The function being emitted, or `null`.
   * @param calleeDefId - The candidate callee DefId.
   * @returns `ok` with the eligible callee body, or `err` naming the
   *          disqualifying rule (the call is kept).
   */
  private resolveInlineCalleeBody(
    callerDefId: DefId | null,
    calleeDefId: DefId,
  ): Result<MirBody, string> {
    if (callerDefId !== null && calleeDefId === callerDefId) {
      return err("self-recursion is never expanded");
    }
    const entry: SymbolEntry | undefined = this.defTable.lookup(calleeDefId);
    if (entry === undefined || entry.kind !== "function") {
      return err("callee is not a function");
    }
    const sig: Signature = this.checker.signatureOf(calleeDefId);
    if (!sig.attributes.some((a: Attribute): boolean => a.name === "inline")) {
      return err("no @inline attribute");
    }
    if (
      this.checker.isExternFunction(calleeDefId) ||
      this.checker.isMetaFunction(calleeDefId) ||
      this.checker.isConstFunction(calleeDefId)
    ) {
      return err("extern / meta / const fun callees use their own compile-time paths");
    }
    if (this.checker.isAsyncFunction(calleeDefId)) {
      return err("async callee");
    }
    if (sig.genericParams.length > 0 || this.isUnspecializedGenericTemplate(sig)) {
      return err("generic-template callee (monomorphized sites keep their calls)");
    }
    if (sig.raises.length > 0) {
      return err("raising callee");
    }
    // Review sequencing: reject Task-linear signatures. `Task[T]` moves
    // are validated by the borrow checker per-function; transplanting a
    // Task-consuming body into a caller frame is deferred until that
    // interaction is individually verified.
    const isTaskRepr = (repr: TypeRepr): boolean => {
      if (repr.kind === "Task") {
        return true;
      }
      if (repr.kind === "Ref" || repr.kind === "Ptr") {
        return this.interner.resolve(repr.inner).kind === "Task";
      }
      return false;
    };
    if (sig.returnType !== null && isTaskRepr(sig.returnType)) {
      return err("Task-typed return (Task-linear expansion deferred)");
    }
    for (const p of sig.params) {
      if (isTaskRepr(p.ty)) {
        return err("Task-typed parameter (Task-linear expansion deferred)");
      }
    }
    const mirResult = this.borrowChecker.mirOf(calleeDefId);
    if (mirResult.mir === null || mirResult.mir.body === null) {
      return err("no MIR body available");
    }
    // Closure / async-block placeholders and reflection accessors are
    // registered per enclosing function during emission; a body that
    // owns any cannot be transplanted into a caller.
    if (
      mirResult.closureSites.length > 0 ||
      mirResult.asyncBlockSites.length > 0 ||
      mirResult.typeInfoAccessorCallees.size > 0
    ) {
      return err("owns closure / async-block / reflection registrations");
    }
    const body: MirBody = mirResult.mir.body;
    if (body.deferSites !== undefined && body.deferSites.length > 0) {
      return err("body carries defer sites");
    }
    if (mirBodyHasSuspend(body)) {
      return err("body contains Suspend");
    }
    for (const block of body.blocks) {
      for (const instr of block.instructions) {
        if (instr.kind === "Call" && instr.unwind !== null) {
          return err("body contains a call with an unwind edge");
        }
      }
    }
    return ok(body);
  }

  /**
   * Whether this DefId is a runtime C function definition (Master Plan
   * §15.4 / §16 / §17.20 / Spec §6.4.1).
   *
   * Extern FFI declarations have C ABI bodies. Generic templates are
   * not C symbols. `meta fun` / `@intrinsic` run in CTFE only.
   * `const fun` is emitted as C (dual execution) so every valid call
   * — meta expansion helpers and ordinary runtime uses — has a real
   * implementation, not a skipped symbol.
   *
   * @param defId - Function DefId.
   * @returns `true` when codegen must emit a C definition.
   */
  private shouldEmitRuntimeCFunction(defId: DefId): boolean {
    if (this.checker.isExternFunction(defId)) {
      return false;
    }
    const sig: Signature = this.checker.signatureOf(defId);
    if (this.isUnspecializedGenericTemplate(sig) || this.isCompileTimeOnlyFunction(defId, sig)) {
      return false;
    }
    // `const fun` dual execution
    // (Spec §6.4.1) requires a C symbol only when a runtime call can
    // actually reach the function. Const funs whose bodies are not in
    // the runtime-reachable closure (computed at the start of `run()`
    // over session bodies, mono bodies, closure/async sub-bodies, and
    // vtable witness roots) are compile-time-only in practice: every
    // use is CTFE/meta, which interprets Section-5 MIR and never needs
    // the C symbol. Their `extern` prototypes remain in the workspace
    // header (an unreferenced declaration is free), so linkage is
    // unchanged for anything the walk conservatively missed.
    //
    // Reachability-gated emission additionally applies the same closure to EVERY function
    // when the run prunes (`--emit bin` on an executable workspace):
    // unreachable definitions are dead weight in a self-contained
    // binary. Other emit modes keep whole-module emission.
    if (
      this.reachabilityComputed &&
      (this.checker.isConstFunction(defId) || this.pruneActiveForThisRun) &&
      !this.runtimeReachableFunctions.has(defId)
    ) {
      return false;
    }
    return true;
  }

  /**
   * Whether this signature is an unspecialized generic template and
   * therefore not a C symbol (Master Plan §15.4).
   *
   * Extend-block methods on generic types (`extend Maybe[T]`) inherit
   * `T` in parameter types while `genericParams` is empty. Those
   * bodies are emitted only as MonoIr specializations. Poisoned
   * `{ kind: "Error" }` signatures are not templates; emitting them
   * is `F0906`.
   *
   * @param sig - Function signature.
   * @returns `true` when codegen must not emit C for this template.
   */
  private isUnspecializedGenericTemplate(sig: Signature): boolean {
    if (sig.genericParams.length > 0) {
      return true;
    }
    if (this.layout.isGenericTemplateType(this.interner.intern(sig.selfType))) {
      return true;
    }
    if (
      sig.returnType !== null &&
      this.layout.isGenericTemplateType(this.interner.intern(sig.returnType))
    ) {
      return true;
    }
    for (const p of sig.params) {
      if (this.layout.isGenericTemplateType(this.interner.intern(p.ty))) {
        return true;
      }
    }
    for (const r of sig.raises) {
      if (this.layout.isGenericTemplateType(this.interner.intern(r))) {
        return true;
      }
    }
    for (const f of sig.fields) {
      if (this.layout.isGenericTemplateType(this.interner.intern(f.ty))) {
        return true;
      }
    }
    return false;
  }

  /**
   * Compute the C type name for a single `TypeRepr`.
   */
  private typeNameOf(repr: TypeRepr | null): string {
    if (repr === null) {
      return "void";
    }
    const typeId = this.interner.intern(repr);
    if (repr.kind === "TypeVar" || this.layout.isGenericTemplateType(typeId)) {
      this.reportIce("F0907", `typeNameOf demanded C name of generic template kind=${repr.kind}`);
    }
    const record = this.layout.layoutOf(typeId);
    return record.cTypeName;
  }

  /**
   * Compute the C return-type name for a function's declared return type.
   *
   * Per Master Plan §17.1, the Aster `Void` type compiles to a ZST
   * struct `aster_void_t` for use as a struct field or local
   * variable. When used as a function return type, however, the C
   * function signature should use `void` (aliased as
   * `aster_Void_ret_t` in the prelude) so that bare `return;`
   * statements are valid C. Using `aster_void_t` as the return type
   * would require every return to be `return ((aster_void_t){0});`,
   * which is needlessly verbose and triggers `-Wreturn-mismatch`
   * warnings whenever the MIR emits a bare `return;` (e.g. at the
   * end of a Void function).
   *
   * @param repr - The function's declared return TypeRepr, or `null`.
   * @returns The C return-type name. `void` for `null` or `Void`.
   */
  private returnTypeNameOf(repr: TypeRepr | null): string {
    if (repr === null) {
      return "void";
    }
    if (repr.kind === "Void") {
      return "aster_Void_ret_t";
    }
    return this.typeNameOf(repr);
  }

  /**
   * Sanitize a module namespace into a valid C file name.
   */
  private sanitizeFileName(namespace: string): string {
    return namespace.replace(/\.|::/g, "_");
  }

  /**
   * Collect the closure capture temp local IDs from a function's
   * closure-site metadata. These IDs are passed to {@link cleanupMirBody}
   * so MirCleanup preserves capture temps (and their Borrow sources)
   * that are read by the C codegen's env-population statements but
   * not by any MIR instruction (Master Plan §17.7).
   */
  private collectClosureCaptureLocalIds(closureSites: readonly ClosureSiteMetadata[]): Set<number> {
    const ids: Set<number> = new Set<number>();
    for (const site of closureSites) {
      for (const cap of site.captures) {
        ids.add(cap.captureLocalId);
      }
    }
    return ids;
  }

  /**
   * Union of closure-capture temps and `async do` capture temps that
   * MirCleanup must preserve (Master Plan §17.7 / §17.13).
   */
  private mergeCaptureLocalIds(
    closureSites: readonly ClosureSiteMetadata[],
    asyncBlockSites: readonly AsyncBlockSiteMetadata[],
  ): Set<number> {
    const ids: Set<number> = this.collectClosureCaptureLocalIds(closureSites);
    for (const site of asyncBlockSites) {
      for (const cap of site.captures) {
        ids.add(cap.captureLocalId);
      }
    }
    return ids;
  }

  /**
   * C type of the `Task[T]` handle for an `async fun` constructor
   * (Master Plan §17.13). Payload `T` is the declared return type.
   *
   * @param sig - Unspecialized signature; do not use for specialized MIR.
   */
  private taskCTypeForAsyncSignature(sig: Signature): string {
    return this.taskCTypeForPayload(this.interner.intern(sig.returnType ?? { kind: "Void" }));
  }

  /**
   * C type of `Task[payload]` from an already-instantiated payload TypeId
   * (specialized MIR return slot, or a non-generic signature).
   *
   * @param payloadTid - Concrete task payload type.
   */
  private taskCTypeForPayload(payloadTid: TypeId): string {
    const taskTid: TypeId = this.interner.intern({ kind: "Task", result: payloadTid });
    return this.layout.layoutOf(taskTid).cTypeName;
  }

  /**
   * Register an `async fun` as a poll state machine + constructor
   * (Master Plan §17.13). Does not emit an ordinary `T fn(args)`.
   */
  private registerAsyncFunctionSite(
    defId: DefId,
    body: MirBody,
    constructorCName: string,
    sig: Signature,
    closureSites: readonly ClosureSiteMetadata[],
    asyncBlockSites: readonly AsyncBlockSiteMetadata[],
    boundIfaceCallees?: Set<DefId>,
  ): void {
    const asyncIndex: number = this.asyncLowering.allocAsyncIndex();
    const collected = collectAsyncSuspendStates(body, asyncIndex);
    const payloadTid: TypeId =
      body.locals.length > 0
        ? body.locals[0]!.type
        : this.interner.intern(sig.returnType ?? { kind: "Void" });
    // Frame `_result` typing (Master Plan §17.9 + §17.13, Spec §12.4):
    // a raising `async fun` stores a `Result[T, E]` record in its frame
    // so the raised error survives across the task boundary and is
    // yielded at the `await` site (the awaiting poll unwraps the record
    // and re-raises into the enclosing `handle`'s unwind block). A
    // non-raising async fun stores the bare task payload, unchanged.
    const frameResultTypeName: string =
      sig.raises.length > 0
        ? this.layout.registerResultType(
            this.interner.intern(sig.returnType ?? { kind: "Void" }),
            this.interner.intern(sig.raises[0]!),
          ).cTypeName
        : this.layout.layoutOf(payloadTid).cTypeName;
    const resultTypeName: string = this.layout.layoutOf(payloadTid).cTypeName;
    const taskCTypeName: string = this.taskCTypeForPayload(payloadTid);
    const taskTid: TypeId = this.interner.intern({ kind: "Task", result: payloadTid });
    const vtablePtrRes = this.layout.namedFieldCTypeName(taskTid, "vtable");
    const vtablePtrCTypeName: string = vtablePtrRes.ok
      ? vtablePtrRes.value
      : "const aster_task_vtable_t*";
    const paramTypeNames: string[] = [];
    const paramCopyLines: string[] = [];
    const frameFields: AsyncFrameField[] = [];
    for (let i: number = 0; i < body.argCount; i += 1) {
      const local = body.locals[i + 1];
      if (local === undefined) {
        continue;
      }
      const fieldName: string = mangleLocalName(local.id, null);
      const cTypeName: string = this.layout.layoutOf(local.type).cTypeName;
      frameFields.push({ cTypeName, fieldName });
      paramTypeNames.push(cTypeName);
      paramCopyLines.push(`_frame->${fieldName} = _p${i};`);
    }
    for (const local of body.locals) {
      if (local.id === 0 || local.id <= body.argCount) {
        continue;
      }
      if (local.envMapping !== undefined || local.globalDefId !== undefined) {
        continue;
      }
      frameFields.push({
        cTypeName: this.layout.layoutOf(local.type).cTypeName,
        fieldName: mangleLocalName(local.id, null),
      });
    }
    const dummyFunc: MirFunction = {
      defId,
      signatureType: 0 as unknown as TypeId,
      body,
    };
    const expr: CExprLowering = new CExprLowering(
      this.interner,
      this.layout,
      this.checker,
      this.defTable,
      dummyFunc,
      (id: DefId) => this.namespaceOf(id),
      (id: DefId, mp: string, n: string) => this.mangleFunctionName(id, mp, n),
      new Set(),
      this.makeIceReporter(),
      (
        calleeDefId: DefId,
        argTypeIds: readonly TypeId[],
        resultTypeId?: TypeId,
        calleeFnType?: TypeId,
      ) => this.resolveMonoCalleeName(calleeDefId, argTypeIds, resultTypeId, calleeFnType),
      (ifaceMethodDefId: DefId, ifaceDefId: DefId, recvTypeId: TypeId) =>
        this.resolveConcreteMethodName(ifaceMethodDefId, ifaceDefId, recvTypeId),
      this.tuLiteralPool,
    );
    this.wireFunctionItemTrampolines(expr);
    const panic: CPanicUnwind = new CPanicUnwind(
      true,
      resultTypeName,
      this.cleanupCounter,
      this.panicStrategy,
    );
    this.cleanupCounter += 1;
    const substReturn: TypeRepr | null =
      sig.returnType !== null ? this.interner.resolve(payloadTid) : { kind: "Void" };
    const stmt: CStmtLowering = new CStmtLowering(
      this.interner,
      this.layout,
      this.checker,
      this.defTable,
      dummyFunc,
      expr,
      panic,
      new Map(),
      substReturn,
      this.interner,
      this.finalizerMethods,
      this.vtableBuilder,
      (methodDefId: DefId, placeTypeId: TypeId) =>
        this.resolveFinalizerName(methodDefId, placeTypeId),
      closureSites,
      this.closureLowering,
      null,
      asyncBlockSites,
      this.asyncLowering,
      true,
      collected.resumeEnumByBlock,
      asyncIndex,
    );
    const bodyEmitter: CEmitter = new CEmitter();
    stmt.lowerBody(bodyEmitter, body);
    // Per-suspend-point CANCEL-path finalizer lines (Spec §12.3): the
    // shared `_cancel_N` tail only runs user defers, so frame locals
    // with Finalizer conformances live at a cancellation point never
    // reach their normal-path MIR Drop sites. Computed here — the only
    // place with finalizer-method/layout knowledge — while `stmt`'s
    // expr is still in async-poll mode (place lowering must address
    // frame fields `_f->_lN`).
    const cancelFinalizerLines: ReadonlyMap<number, readonly string[]> =
      stmt.computeAsyncCancelFinalizerLines(body);
    // Closure env structs created inside this poll body were allocated
    // on the FRAME (they must survive suspends — a poll-function stack
    // local would dangle at the first `return ASTER_POLL_PENDING`);
    // merge the fields the nested lowering collected.
    for (const extraField of stmt.takeExtraAsyncFrameFields()) {
      frameFields.push(extraField);
    }
    if (boundIfaceCallees !== undefined) {
      for (const ifaceMethodDefId of expr.getBoundInterfaceCallees()) {
        boundIfaceCallees.add(ifaceMethodDefId);
      }
    }
    const pollBodyLines: string[] = bodyEmitter
      .serialize()
      .split("\n")
      .filter((line: string): boolean => line.length > 0);
    const site: AsyncSite = {
      asyncIndex,
      resultTypeName: frameResultTypeName,
      paramTypeNames,
      paramCopyLines,
      frameFields,
      states: collected.states,
      pollBodyLines,
      deferLines: panic.getDeferredStatements(),
      cancelFinalizerLines,
      preFrameTypedefs: this.asyncPreFrameTypedefs(body, payloadTid),
      constructorCName,
      taskCTypeName,
      vtablePtrCTypeName,
    };
    this.asyncLowering.registerAsync(site);
  }

  /**
   * Complete §17.25 opaque shells for every frame field (and the
   * `_result` payload) of one async site, for by-value `opaque type`
   * members. The shared workspace header carries only the incomplete
   * forward declaration of an `opaque type`; the complete shell lives in
   * the defining module's TU, so a frame embedding the opaque by value
   * needs the shell emitted into its own TU ahead of the frame struct
   * (see `CAsyncLowering.emitSite`).
   *
   * @param body       - The async MIR body (parameters plus locals).
   * @param payloadTid - The machine's `_result` payload TypeId.
   * @returns Deduplicated shell entries in first-use order.
   */
  private asyncPreFrameTypedefs(
    body: MirBody,
    payloadTid: TypeId,
  ): readonly AsyncPreFrameTypedef[] {
    const out: AsyncPreFrameTypedef[] = [];
    const seen: Set<string> = new Set();
    const collect = (tid: TypeId): void => {
      const shellRes = this.layout.opaqueShellTypedefFor(tid);
      if (shellRes.ok && !seen.has(shellRes.value.cTypeName)) {
        seen.add(shellRes.value.cTypeName);
        out.push(shellRes.value);
      }
    };
    for (const local of body.locals) {
      collect(local.type);
    }
    collect(payloadTid);
    return out;
  }

  /**
   * Emit the main wrapper for executable packages.
   */
  private emitMainWrapperIfExecutable(): void {
    const rootPkgName: string = this.workspaceDag.rootPackage;
    if (rootPkgName.length === 0) {
      return;
    }
    const rootPkg: WorkspaceDagPackage | undefined = this.workspaceDag.packages.find(
      (p: WorkspaceDagPackage) => p.name === rootPkgName,
    );
    if (rootPkg === undefined) {
      return;
    }
    if (rootPkg.target !== "executable") {
      return;
    }
    const mainDefId: DefId | undefined = this.findMainFunction();
    if (mainDefId === undefined) {
      this.engine.emit(
        makeDiagnostic(
          "warning",
          "E1001",
          "executable package declares no `main` function; skipping main wrapper emission",
          SYNTHETIC_SPAN,
          makeModuleId(0),
        ),
      );
      return;
    }
    const entry: SymbolEntry | undefined = this.defTable.lookup(mainDefId);
    if (entry === undefined) {
      return;
    }
    const moduleNamespace: string | undefined = this.namespaceOf(mainDefId);
    if (moduleNamespace === undefined) {
      return;
    }
    const mangledName: string = this.mangleFunctionName(mainDefId, moduleNamespace, entry.name);
    // Derive the declared `main` signature form and enforce the Spec
    // §14.7.1 restrictions (exactly four legal forms; strictly
    // synchronous). The wrapper's forward declaration, argument
    // translation (Spec §14.7.2 / Master Plan §17.21), and exit-code
    // translation are all driven by this form.
    const mainSig: Signature = this.checker.signatureOf(mainDefId);
    if (this.checker.isAsyncFunction(mainDefId)) {
      this.engine.emit(
        makeDiagnostic(
          "fatal",
          "E1001",
          "main cannot be declared `async` (Spec §14.7.1: the entry point is strictly synchronous)",
          SYNTHETIC_SPAN,
          makeModuleId(0),
        ),
      );
    }
    const textDefId: DefId | undefined = BUILTINS_BY_NAME.get("Text")?.defId;
    // `Text` resolves structurally to `Span[U8]` (Spec §4.1), so the
    // Spec §14.7.1 parameter type `ref Span[Text]` resolves to
    // `Span{elem: Span{elem: U8}}`. Accept that canonical repr (an
    // Opaque(Text) element is accepted too for robustness against
    // resolution order).
    let takesArgs: boolean = false;
    let argsParamCType: string | null = null;
    let argsTypedefText: string | null = null;
    if (mainSig.params.length === 1) {
      const paramRepr: TypeRepr = mainSig.params[0]!.ty;
      const paramInner: TypeRepr | null =
        paramRepr.kind === "Ref" ? this.interner.resolve(paramRepr.inner) : null;
      let elemIsText: boolean = false;
      if (paramInner !== null && paramInner.kind === "Span") {
        const elemRepr: TypeRepr = this.interner.resolve(paramInner.elem);
        if (elemRepr.kind === "Span") {
          const innerElem: TypeRepr = this.interner.resolve(elemRepr.elem);
          elemIsText = innerElem.kind === "Primitive" && innerElem.prim === "U8";
        } else if (textDefId !== undefined) {
          elemIsText = elemRepr.kind === "Opaque" && elemRepr.defId === textDefId;
        }
      }
      const isRefSpanText: boolean =
        paramInner !== null && paramInner.kind === "Span" && elemIsText;
      if (!isRefSpanText) {
        this.engine.emit(
          makeDiagnostic(
            "fatal",
            "E1001",
            "main's parameter must be `args: ref Span[Text]` (Spec §14.7.1 legal forms)",
            SYNTHETIC_SPAN,
            makeModuleId(0),
          ),
        );
      }
      takesArgs = true;
      if (paramInner !== null && paramInner.kind === "Span") {
        const spanTid: TypeId = this.interner.intern(paramInner);
        const spanLayout = this.layout.layoutOf(spanTid);
        argsParamCType = `${spanLayout.cTypeName}*`;
        argsTypedefText = spanLayout.typedefText;
      }
    } else if (mainSig.params.length > 1) {
      this.engine.emit(
        makeDiagnostic(
          "fatal",
          "E1001",
          `main declares ${mainSig.params.length} parameters; only () or (args: ref Span[Text]) are legal (Spec §14.7.1)`,
          SYNTHETIC_SPAN,
          makeModuleId(0),
        ),
      );
    }
    let returnsI32: boolean = false;
    if (mainSig.returnType !== null) {
      const retRepr: TypeRepr = mainSig.returnType;
      if (retRepr.kind === "Primitive" && retRepr.prim === "I32") {
        returnsI32 = true;
      } else if (retRepr.kind !== "Void") {
        this.engine.emit(
          makeDiagnostic(
            "fatal",
            "E1001",
            "main's return type must be Void or I32 (Spec §14.7.1 legal forms)",
            SYNTHETIC_SPAN,
            makeModuleId(0),
          ),
        );
      }
    }
    let resultRecordCType: string | null = null;
    const raises: boolean = mainSig.raises.length > 0;
    if (raises) {
      const okTid: TypeId = this.interner.intern(
        returnsI32 ? { kind: "Primitive", prim: "I32" } : { kind: "Void" },
      );
      const errTid: TypeId = this.interner.intern(mainSig.raises[0]!);
      resultRecordCType = this.layout.registerResultType(okTid, errTid).cTypeName;
    }
    const wrapperText: string = generateMainWrapper(mangledName, {
      takesArgs,
      argsParamCType,
      returnsI32,
      raises,
      resultRecordCType,
      argsTypedefText,
    });
    const wrapperPath: string = outputFilePath(this.outputDir, "aster_main_wrapper.c");
    this.writeCFileOrDiagnose(wrapperPath, wrapperText);
    this.cFiles.push(wrapperPath);
    // Attribute the wrapper to the root package's artifact entry so the
    // §18.5 item 5 manifest describes every root-package file (the root
    // is always recompiled, so this entry is informational, but the
    // recorded file set stays complete and honest).
    const existing: CodegenPackageArtifact | undefined = this.packageArtifacts.find(
      (a: CodegenPackageArtifact): boolean => a.packageName === rootPkgName,
    );
    if (existing !== undefined) {
      const idx: number = this.packageArtifacts.indexOf(existing);
      this.packageArtifacts[idx] = { ...existing, cFiles: [...existing.cFiles, wrapperPath] };
    } else {
      this.packageArtifacts.push({
        packageName: rootPkgName,
        cFiles: [wrapperPath],
        monoSymbols: [],
        vtableSymbols: [],
      });
    }
  }

  /**
   * Find the user's `main` function DefId in the root package.
   *
   * @returns The DefId of `main`, or `undefined` if not found.
   */
  private findMainFunction(): DefId | undefined {
    const mainEntry: SymbolEntry | undefined = this.defTable.allEntries.find(
      (e: SymbolEntry) => e.kind === "function" && e.name === "main",
    );
    return mainEntry?.defId;
  }

  /**
   * The shared type layout computer.
   */
  public get typeLayout(): CTypeLayout {
    return this.layout;
  }

  /**
   * The shared vtable builder.
   */
  public get vtables(): CVtableBuilder {
    return this.vtableBuilder;
  }

  /**
   * Emit a single diagnostic.
   *
   * @param severity - The diagnostic severity.
   * @param code     - The diagnostic code.
   * @param message  - The diagnostic message.
   * @param fileId   - The file ID (for span).
   * @param line     - The line number (1-based).
   * @param column   - The column number (1-based).
   */
  public emitDiagnostic(
    severity: "error" | "warning",
    code: string,
    message: string,
    fileId: import("../common/Span").FileId,
    line: number,
    column: number,
  ): void {
    this.engine.emit(
      makeDiagnostic(severity, code, message, span(fileId, line, column, 1), makeModuleId(0)),
    );
  }
}
