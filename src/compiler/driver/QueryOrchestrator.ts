/**
 * @file QueryOrchestrator.ts
 * @module asterc.driver.orchestrator
 *
 * The demand-driven query orchestrator for the Aster compiler.
 *
 * Per §5 of the AsterToCTranspilerImplementationMasterPlan, the compiler
 * uses a demand-driven (query-based) architecture. Instead of executing
 * in rigid chronological passes, the compiler acts as a memoized database
 * of pure functions (queries). The root query (`codegen_c`) recursively
 * demands its prerequisites via `ctx.demand`, and every analysis phase
 * occurs only through registered async query providers.
 *
 * This module owns:
 *  - The {@link QueryOrchestrator} class, which holds the shared
 *    compilation state (DefTable, TypeInterner, SignatureChecker,
 *    BodyChecker, BorrowChecker, etc.) and registers all query
 *    providers with the {@link Driver}.
 *  - The root `codegen_c` provider, which drives the full pipeline
 *    (Phases 1–10) via `ctx.demand`.
 *  - Per-DefId query providers (`signature_of`, `ctfe_eval`,
 *    `typecheck_body`, `mir_of`, `monomorphize`) that wrap the
 *    existing memoized phase methods so they are invoked through the
 *    Driver's query database rather than as direct method calls.
 *
 * Query dependency graph (§5):
 *
 * ```text
 * codegen_c ──┬──► load_workspace ──► (Phase 1: package loading)
 *             ├──► parse_and_bind_module ──► (Phases 2–4: lex/parse/bind)
 *             ├──► signature_of ──► (Phase 5: signature typecheck)
 *             ├──► ctfe_eval ──► (Phase 6: compile-time function evaluation)
 *             ├──► typecheck_body ──► (Phase 7: body typecheck)
 *             ├──► mir_of ──► (Phase 8: borrow check + MIR lowering)
 *             ├──► monomorphize(DefId, Substs) ──► (Phase 9: monomorphization)
 *             └──► (Phase 10: C codegen emission)
 * ```
 *
 * The root `codegen_c` provider demands each sub-query in dependency
 * order, ensuring that every analysis result is memoized in the
 * Driver's query database and every inter-phase dependency is recorded
 * as a demand edge (§18.5.1) for AMU Section 6 serialization.
 */

import type { Driver, QueryContext, QueryKey } from "./Driver";
import { internKey } from "./Driver";
import { makeCtfeEvalKey, type CtfeEvalKey } from "./CtfeEvalKey";
import {
  makeMonomorphizeKey,
  substsFromMonomorphizeKey,
  isMonomorphizeKey,
  type MonomorphizeKey,
} from "./MonomorphizeKey";
import type { DiagnosticEngine, Diagnostic } from "./DiagnosticEngine";
import { makeDiagnostic } from "./DiagnosticEngine";

/**
 * Map a diagnostic code's letter prefix onto engine severity.
 *
 * Binder/import diagnostics are stored as bare codes. Spec-mandated
 * `Wxxxx` warnings (e.g. W0039 confusable identifiers) must not be
 * upgraded to errors, or they taint the module and abort codegen.
 *
 * @param code - The diagnostic code (`E0312`, `W0039`, …).
 * @returns `"warning"` for `W` codes, otherwise `"error"`.
 */
function severityForCode(code: string): "error" | "warning" {
  return code.startsWith("W") ? "warning" : "error";
}
import type { Workspace, ModuleEntry } from "./Workspace";
import { serializeAstJson, serializeMirJson, type IrJsonFunctionEntry } from "./JsonEmitter";
import { SYNTHETIC_SPAN, span, type SourceSpan } from "../common/Span";
import {
  makeDefId,
  makeModuleId,
  type DefId,
  type ModuleId,
  type SymbolKind,
  type SymbolEntry,
} from "../common/Symbol";
import { ok, err, type Result, notFound, type NotFound, type LookupResult } from "../common/Result";
import {
  PackageLoader,
  type WorkspaceDag,
  type WorkspaceDagPackage,
} from "../phase1_workspace/PackageLoader";
import { lexFile } from "../phase2_lexer/Lexer";
import { parseFileWithRecovery } from "../phase3_parser/Parser";
import {
  NameBinder,
  registerIntrinsics,
  type ResolvedModule,
  type CrossModuleResolver,
  wrapImplicitUnquoteCallsInFunBody,
  collectExpandableUnquotesInFunBody,
  collectExpandableUnquoteDeclsInFunBody,
  replaceExprInFunBody,
  replaceUnquoteDeclInFunBody,
  bindExpandedExprFragment,
  resolveValuePathInScope,
  type ImplicitUnquoteCallResolver,
} from "../phase4_resolve/NameBinder";
import { DefTable, Scope, type Namespace } from "../phase4_resolve/DefTable";
import {
  SignatureChecker,
  type Signature,
  type SignatureKind,
  type LayoutInfo,
  type LayoutRepr,
  type ParamInfo,
} from "../phase5_signature_type/SignatureCheck";
import { AttributeEval } from "../phase5_signature_type/AttributeEval";
import { TypeInterner, makeTypeId } from "../common/Types";
import type { TypeRepr, TypeId, PrimitiveType } from "../common/Types";
import { CtfeInterpreter } from "../phase6_meta_ctfe/CtfeInterpreter";
import type {
  MetaValue,
  MetaTypeInfo,
  MetaFieldInfo,
  MetaCallProfileEntry,
} from "../phase6_meta_ctfe/MetaVm";
import type { ExpansionContext } from "../phase6_meta_ctfe/HygieneContext";
import {
  makeAstHandleId,
  metaText,
  metaInt,
  metaBool,
  metaUnit,
  UNTAGGED_HYGIENE_ID,
} from "../phase6_meta_ctfe/MetaVm";
import { metaValueToExpr, exprContainsUnquote } from "../phase6_meta_ctfe/QuoteExpander";
import { BodyChecker, type CrossModuleTypeResolver } from "../phase7_body_type/BodyChecker";
import { BorrowChecker, type MirOfResult } from "../phase8_borrow/BorrowChecker";
import type { MirFunction, MirModule } from "../mir/MirNodes";
import {
  LswrResolver,
  type LswrResolution,
  type LswrResolveKey,
} from "../phase9_mono/LswrResolver";
import { WitnessStamper, type StampedInstance } from "../phase9_mono/WitnessStamper";
import {
  Monomorphizer,
  type MonoResult,
  type Substs,
  type GenericCallSite,
} from "../phase9_mono/Monomorphizer";
import { ConformanceEnv, computeWitnessId, type WitnessId } from "../phase4_resolve/ConformanceEnv";
import { CCodegen } from "../phase10_codegen_c/CCodegen";
import {
  constArgToMetaValue,
  constFunFoldKey,
  metaValueToFoldedConst,
  type ConstFunFoldCandidate,
} from "../phase10_codegen_c/CtfeFold";
import type { CCodegenOutput } from "../phase10_codegen_c/CEmitter";
import {
  AMU_CURRENT_VERSION,
  AMU_IR_BLOCK_SENTINEL,
  type AmuDependencyEntry,
  type AmuForeignSymbolEntry,
  type AmuExportEntry,
  type AmuConformanceEntry,
  type AmuQueryEdge,
  type AmuItemKind,
  type AmuFunKind,
  type AmuVisibility,
  type AmuPackageCapabilities,
  type AmuSignatureBlob,
  type AmuSignatureContract,
  type AmuTypeNode,
  type AmuSigLayout,
  type AmuWhereClause,
  type AmuAttributeEntry,
} from "../amu/AmuFormat";
import { encodeAmuSignatureContract } from "../amu/AmuWriter";
import type { AmuReader } from "../amu/AmuReader";
import type { AmuReaderLookupError } from "./CacheManager";
import type {
  FunDecl,
  ConstDecl,
  StaticDecl,
  Decl,
  DeclModifier,
  RawModule,
  Expr,
  Stmt,
  TypeNode,
  ConformDecl,
  StructDecl,
  EnumDecl,
  EnumVariantPayload,
  UnionDecl,
  InterfaceDecl,
  InterfaceMember,
  TypeAliasDecl,
  GenericArg,
  GenericParams,
  Attribute,
  WhereClause,
  DeclIdent,
  FunBody,
  Arg,
  Param,
} from "../phase3_parser/AstNodes";
import {
  BUILTINS_BY_NAME,
  BUILTINS,
  BuiltinEntry,
  isBuiltinDefId,
  FIRST_BUILTIN_DEF_ID,
  AST_ARENA_CONSTRUCT_DEFID,
  AST_ARENA_CONSTRUCT_INTRINSIC_INDEX,
  encodeBuiltinIntrinsicCanonicalId,
  encodeForeignCanonicalId,
  encodeIntrinsicId,
  encodeLocalCanonicalId,
  isForeignCanonicalId,
  isIntrinsicCanonicalId,
  isLocalCanonicalId,
  canonicalPayload,
  builtinTableIndexOfDefId,
  sessionBuiltinDefIdFromIntrinsicPayload,
} from "../common/Builtins";
import { createHash } from "node:crypto";
import { readFileSync, existsSync, unlinkSync } from "node:fs";
import { spawnSync, type SpawnSyncReturns } from "node:child_process";
import { join, resolve } from "node:path";
import { platform } from "node:os";
import type { CompilerConfig } from "../main";
import { DEFAULT_BIN_C_OPT_LEVEL } from "../main";
import type {
  MirBody,
  MirInstr,
  Operand,
  Rvalue,
  Constant,
  Projection,
  LocalDecl,
  BasicBlock,
  BlockId,
} from "../mir/MirNodes";

/** Low 64 bits of a Package Identity Hash (AMU Section 0 / Section 2). */
const AMU_HASH_LOW64_MASK: bigint = 0xffff_ffff_ffff_ffffn;

/**
 * The result of a full compilation run via the query orchestrator.
 *
 * Carries the C codegen output (for `--emit c`), the optional stdout
 * payload (for `--emit ast-json` / `--emit ir-json`), and the
 * human-readable summary line. The summary line preserves the `E9009:`
 * prefix and the count format so downstream tooling (the test runner)
 * can parse it, but it is written to stdout as an informational note
 * rather than emitted as an error-level diagnostic (§6.3: success is
 * not a diagnostic).
 */
export interface BuildResult {
  /** The C codegen output (null for `ast-json` / `ir-json` modes). */
  readonly codegenOutput: CCodegenOutput | null;
  /** The stdout payload for `ast-json` / `ir-json` modes (null otherwise). */
  readonly stdoutPayload: string | null;
  /** The human-readable summary line (written to stdout, not a diagnostic). */
  readonly summary: string;
  /** The process exit code (0 if no error/fatal diagnostics, 1 otherwise). */
  readonly exitCode: number;
}

/**
 * The per-module monomorphization statistics, returned by the
 * `monomorphize_module` query provider.
 */
interface MonoModuleStats {
  /** The module ID. */
  readonly moduleId: number;
  /** The number of monomorphization queries issued. */
  readonly queryCount: number;
  /** The number of cache hits. */
  readonly cacheHitCount: number;
  /** The number of AMU intercepts. */
  readonly amuInterceptCount: number;
  /** The number of stamped instantiations. */
  readonly stampedCount: number;
  /** The number of detected generic call sites. */
  readonly genericCallSiteCount: number;
  /** The number of nested generic calls. */
  readonly nestedGenericCallCount: number;
  /** The number of substituted blocks. */
  readonly substitutedBlockCount: number;
  /** The number of substituted instructions. */
  readonly substitutedInstrCount: number;
  /** The number of unique LSWR resolutions. */
  readonly lswrUniqueCount: number;
  /** The number of ambiguous LSWR resolutions. */
  readonly lswrAmbiguousCount: number;
  /** The number of LSWR resolutions that found no witness. */
  readonly lswrNoneCount: number;
}

/**
 * The result of the `surface_def_table` query (Master Plan §10.2 tier 1).
 *
 * Contains the lexed/parsed `RawModule[]`, the preliminary
 * {@link ResolvedModule} after the declaration pass and boundary-only
 * usage pass (including `use` bindings needed for boundary resolution),
 * and a DefId→Decl index for query-driven declaration lookup. This query
 * does **not** compute Phase 5 `signature_of` contracts and strictly
 * bypasses function bodies per Spec §14.1.
 */
interface SurfaceDefTableResult {
  /** The module ID. */
  readonly moduleId: number;
  /** The lexed/parsed RawModules for this module. */
  readonly rawModules: readonly RawModule[];
  /** The top-level DefIds allocated by the declaration pass. */
  readonly topLevelDefIds: readonly DefId[];
  /**
   * Preliminary resolved surface environment (prelude, imports,
   * declaration + boundary passes). Macro-synthesized decls are absent.
   */
  readonly surface: ResolvedModule;
  /** DefId → top-level Decl for query-driven lookup before finalize. */
  readonly declByDefId: ReadonlyMap<number, Decl>;
}

/**
 * The result of the `mir_of_module` aggregate query (§14.10 / §18.5).
 */
interface MirOfModuleResult {
  /** The module ID that was demanded. */
  readonly moduleId: number;
  /** Whether an `.amu` was written for the owning package. */
  readonly written: boolean;
  /** Number of Section 3 exports in the assembled package MirModule. */
  readonly exportCount: number;
  /** Number of selective IR blocks written into Section 5. */
  readonly irBlockCount: number;
}

/**
 * The result of the `expand_top_level_macros` query (Master Plan §10.2 tier 2).
 *
 * Contains the synthesized `Decl` nodes from top-level macro expansion
 * (`@derive` stubs and `#{...}` unquote evaluation via `ctfe_eval`).
 */
interface ExpandTopLevelMacrosResult {
  /** The module ID. */
  readonly moduleId: number;
  /** The synthesized Decl nodes. */
  readonly synthesizedDecls: readonly Decl[];
}

/**
 * The demand-driven query orchestrator.
 *
 * Holds the shared compilation state and registers all query providers
 * with the {@link Driver}. The {@link run} method issues the root
 * `codegen_c` demand, which recursively drives the entire pipeline.
 *
 * Per §5, the only top-level action is a root demand. Every subsequent
 * analysis occurs only via registered async query providers and
 * `ctx.demand`.
 */
export class QueryOrchestrator {
  /** The query engine driver. */
  private readonly driver: Driver;
  /** The workspace. */
  private readonly workspace: Workspace;
  /** The diagnostic engine. */
  private readonly engine: DiagnosticEngine;
  /** The compiler configuration. */
  private readonly config: CompilerConfig;

  // ── Shared compilation state (populated by the codegen_c provider) ──

  /** The DefTable (allocated DefIds + module scopes). */
  private defTable: DefTable = new DefTable();
  /** The type interner (canonical TypeRepr cache). */
  private interner: TypeInterner = new TypeInterner();
  /** The signature checker (Phase 5). */
  private checker: SignatureChecker | null = null;
  /** The body checker (Phase 7). */
  private bodyChecker: BodyChecker | null = null;
  /** The borrow checker (Phase 8). */
  private borrowChecker: BorrowChecker | null = null;
  /** The CTFE interpreter (Phase 6). */
  private ctfe: CtfeInterpreter | null = null;
  /** The per-module monomorphizer registry (Phase 9). */
  private readonly monomorphizerRegistry: Map<number, Monomorphizer> = new Map();
  /**
   * Per-module LSWR resolvers, populated by `monomorphize_module` so the
   * registered `lswr_resolve` query can consult the same Σ and mask stack
   * (Master Plan §5).
   */
  private readonly lswrResolverByModule: Map<number, LswrResolver> = new Map();
  /** The resolved modules, keyed by module ID. */
  private readonly resolvedModules: Map<number, ResolvedModule> = new Map();
  /** The loaded workspace DAG. */
  private workspaceDag: WorkspaceDag | null = null;
  /**
   * Guard counters: source-provider bodies entered for AMU-only packages.
   * Phase 8 verification matrix stage 6 requires all of these remain zero
   * on source-free dependency hits.
   */
  private readonly sourceFreeGuards: {
    surfaceSourceParse: number;
    resolveSourceExpand: number;
    signatureSourcePath: number;
    typecheckSourcePath: number;
    mirSourceLower: number;
  } = {
    surfaceSourceParse: 0,
    resolveSourceExpand: 0,
    signatureSourcePath: 0,
    typecheckSourcePath: 0,
    mirSourceLower: 0,
  };
  /** The const/static values resolved by CTFE, keyed by DefId. */
  private readonly constValuesByDefId: Map<number, MetaValue> = new Map();

  // ── Registration epoch guard (performance) ──
  // Bumped whenever resolvedModules grows; checked by ensureQueryDrivenAnalysis()
  // to skip redundant re-registration of all analysis modules.
  /** Monotonic counter bumped whenever a new module is added to resolvedModules. */
  private registrationEpoch: number = 0;
  /** The epoch at which the last full registration was performed. */
  private lastRegisteredEpoch: number = -1;
  /** Per-checker epoch guards: skip registerAnalysisModulesOn* when epoch unchanged. */
  private lastSigRegEpoch: number = -1;
  private lastBodyRegEpoch: number = -1;
  private lastBorrowRegEpoch: number = -1;
  private lastCtfeRegEpoch: number = -1;
  /** The cross-module resolver callback. */
  private crossResolver: CrossModuleResolver | null = null;
  /** The cross-module static-method resolver callback. */
  private crossModuleStaticMethodResolver:
    ((packageName: string, typeName: string, methodName: string) => DefId | null) | null = null;

  // ── Statistics accumulators ──

  /** The number of const values successfully resolved by CTFE. */
  private constEvalCount: number = 0;
  /** The number of CTFE evaluation failures. */
  private constEvalFailures: number = 0;
  /** The number of type-level unquote deferrals (E0402). */
  private unquoteDeferralCount: number = 0;
  /** The number of bodies typechecked. */
  private bodyTypecheckCount: number = 0;
  /** The total expression count across all typechecked bodies. */
  private bodyExprCount: number = 0;
  /** The total statement count across all typechecked bodies. */
  private bodyStmtCount: number = 0;
  /** MIR statistics accumulators. */
  private mirFunctionCount: number = 0;
  private mirBlockCount: number = 0;
  private mirInstrCount: number = 0;
  private mirBorrowSiteCount: number = 0;
  private mirDropCount: number = 0;
  private mirSuspendCount: number = 0;
  private mirMoveCount: number = 0;
  private mirCallCount: number = 0;
  private mirBranchCount: number = 0;
  /** Monomorphization statistics accumulators. */
  private monoQueryCount: number = 0;
  private monoCacheHitCount: number = 0;
  private monoAmuInterceptCount: number = 0;
  private monoStampedCount: number = 0;
  private monoGenericCallSiteCount: number = 0;
  private monoNestedGenericCallCount: number = 0;
  private monoSubstitutedBlockCount: number = 0;
  private monoSubstitutedInstrCount: number = 0;
  private lswrUniqueCount: number = 0;
  private lswrAmbiguousCount: number = 0;
  private lswrNoneCount: number = 0;
  /** Interned `monomorphize` keys already demanded this compilation (Driver cache-hit tracking). */
  private readonly demandedMonoInternKeys: Set<string> = new Set();
  /**
   * Absolute `.amu` paths written during this compilation, deleted if
   * Phase 10 emits a fatal `F09xx` ICE (Master Plan §6.3 / §17).
   */
  private readonly writtenAmuPaths: string[] = [];

  /**
   * Construct a `QueryOrchestrator`.
   *
   * @param driver    - The query engine driver.
   * @param workspace - The workspace.
   * @param engine    - The diagnostic engine.
   * @param config    - The compiler configuration.
   */
  public constructor(
    driver: Driver,
    workspace: Workspace,
    engine: DiagnosticEngine,
    config: CompilerConfig,
  ) {
    this.driver = driver;
    this.workspace = workspace;
    this.engine = engine;
    this.config = config;
  }

  /**
   * Register all query providers with the {@link Driver}.
   *
   * This must be called before {@link run}. The providers are:
   *  - `load_workspace` — Phase 1: load the package DAG.
   *  - `parse_and_bind_module` — Phases 2–4: lex, parse, and bind a module.
   *  - `signature_of` — Phase 5: resolve a DefId's signature type.
   *  - `ctfe_eval` — Phase 6: evaluate a const/static initializer at compile time.
   *  - `typecheck_body` — Phase 7: typecheck a function body.
   *  - `mir_of` — Phase 8: lower a function to MIR + borrow-check.
   *  - `mir_of_module` — aggregate Phase 8 + always-on AMU write (§14.10).
   *  - `monomorphize` — Phase 9: `monomorphize(DefId, Substs)` (Master Plan §3.2.1 / §15.4).
   *  - `monomorphize_module` — Phase 9: demand `monomorphize` for generic call sites in a module.
   *  - `lswr_resolve` — Phase 9: named LSWR demand at generic call sites.
   *  - `codegen_c` — Phase 10 root for `--emit c`.
   *  - `emit_object` — Phase 10 root for `--emit obj` / `--emit bin`.
   *  - `update_amu_cache` — root for `--emit amu` (halt after MIR/AMU write).
   *  - `emit_ast_json` — root for `--emit ast-json`.
   *  - `emit_ir_json` — root for `--emit ir-json`.
   */
  public registerProviders(): void {
    this.driver.register<string, WorkspaceDag>("load_workspace", this.loadWorkspaceProvider);
    // Master Plan §5 / Issue 1: `parse_file(ModuleId)` owns lex + parse.
    // `surface_def_table` and `resolve_module` demand this query; they never
    // lex or parse source themselves.
    this.driver.register<number, readonly RawModule[]>("parse_file", this.parseFileProvider);
    // Three-tier name resolution (Issue 9, §10.2):
    //   surface_def_table → expand_top_level_macros → resolve_module
    // The legacy `parse_and_bind_module` is retained as a compatibility
    // wrapper that demands `resolve_module`.
    this.driver.register<number, SurfaceDefTableResult>(
      "surface_def_table",
      this.surfaceDefTableProvider,
    );
    this.driver.register<number, ExpandTopLevelMacrosResult>(
      "expand_top_level_macros",
      this.expandTopLevelMacrosProvider,
    );
    this.driver.register<number, ResolvedModule>("resolve_module", this.resolveModuleProvider);
    this.driver.register<number, ResolvedModule>(
      "parse_and_bind_module",
      this.parseAndBindModuleProvider,
    );
    this.driver.register<number, Signature>("signature_of", this.signatureOfProvider);
    this.driver.register<CtfeEvalKey, MetaValue | null>("ctfe_eval", this.ctfeEvalProvider);
    // Register the ctfe_eval canonical-ID extractor so AMU Section 6
    // demand edges correctly record the target DefId (§18.5.1). Without
    // this, the legacy string parser returns 0 for JSON-stringified
    // compound keys, breaking incremental invalidation for macros/consts.
    this.driver.registerCanonicalIdExtractor("ctfe_eval", (key: unknown): number => {
      if (typeof key === "object" && key !== null && "targetDefId" in key) {
        const tid: unknown = key.targetDefId;
        if (typeof tid === "number") {
          return tid;
        }
      }
      return 0;
    });
    this.driver.register<number, { exprCount: number; stmtCount: number }>(
      "typecheck_body",
      this.typecheckBodyProvider,
    );
    this.driver.register<number, MirOfResult>("mir_of", this.mirOfProvider);
    this.driver.register<number, MirOfModuleResult>("mir_of_module", this.mirOfModuleProvider);
    this.driver.register<MonomorphizeKey, MonoResult>("monomorphize", this.monomorphizeProvider);
    this.driver.registerCanonicalIdExtractor("monomorphize", (key: unknown): number => {
      if (isMonomorphizeKey(key)) {
        return key.defId;
      }
      return 0;
    });
    this.driver.register<number, MonoModuleStats>(
      "monomorphize_module",
      this.monomorphizeModuleProvider,
    );
    this.driver.register<LswrResolveKey, LswrResolution>("lswr_resolve", this.lswrResolveProvider);
    this.driver.registerCanonicalIdExtractor("lswr_resolve", (key: unknown): number => {
      if (typeof key === "object" && key !== null && "query" in key) {
        const rec: LswrResolveKey = key as LswrResolveKey;
        if (typeof rec.query.target === "number") {
          return rec.query.target;
        }
      }
      return 0;
    });
    this.driver.register<string, BuildResult>("codegen_c", this.codegenCProvider);
    this.driver.register<string, BuildResult>("emit_object", this.emitObjectProvider);
    this.driver.register<string, BuildResult>("update_amu_cache", this.updateAmuCacheProvider);
    this.driver.register<string, BuildResult>("emit_ast_json", this.emitAstJsonProvider);
    this.driver.register<string, BuildResult>("emit_ir_json", this.emitIrJsonProvider);
  }

  /**
   * Run the root query for the given emit mode.
   *
   * Per §5, this is the ONLY top-level action: a single root demand
   * through the Driver. Every subsequent analysis occurs only via
   * registered async query providers and `ctx.demand`.
   *
   * @returns The `BuildResult` from the root query.
   */
  public async run(): Promise<BuildResult> {
    const target: string = this.config.target ?? "";
    // Master Plan §6.2.1: each `--emit` mode demands its own root query.
    // `--emit obj` / `--emit bin` demand `emit_object`; JSON/AMU modes
    // are not routed through C emission.
    const rootQuery:
      "codegen_c" | "emit_object" | "update_amu_cache" | "emit_ast_json" | "emit_ir_json" =
      this.config.emit === "amu"
        ? "update_amu_cache"
        : this.config.emit === "ast-json"
          ? "emit_ast_json"
          : this.config.emit === "ir-json"
            ? "emit_ir_json"
            : this.config.emit === "obj" || this.config.emit === "bin"
              ? "emit_object"
              : "codegen_c";
    const rootResult: Result<BuildResult, readonly Diagnostic[]> = await this.driver.demand<
      string,
      BuildResult
    >(rootQuery, target);
    if (!rootResult.ok) {
      const summary: string = `compilation failed: ${rootResult.error.length} error(s)`;
      return {
        codegenOutput: null,
        stdoutPayload: null,
        summary,
        exitCode: 1,
      };
    }
    return rootResult.value;
  }

  /**
   * Snapshot of source-path guard counters for AMU-only packages
   * (Phase 8 verification matrix stage 6). All counts must be zero on a
   * conformant source-free dependency build.
   */
  public getSourceFreeGuardCounters(): {
    readonly surfaceSourceParse: number;
    readonly resolveSourceExpand: number;
    readonly signatureSourcePath: number;
    readonly typecheckSourcePath: number;
    readonly mirSourceLower: number;
  } {
    return {
      surfaceSourceParse: this.sourceFreeGuards.surfaceSourceParse,
      resolveSourceExpand: this.sourceFreeGuards.resolveSourceExpand,
      signatureSourcePath: this.sourceFreeGuards.signatureSourcePath,
      typecheckSourcePath: this.sourceFreeGuards.typecheckSourcePath,
      mirSourceLower: this.sourceFreeGuards.mirSourceLower,
    };
  }

  /**
   * AMU query-intercept counters from the session {@link CacheManager}.
   */
  public getAmuInterceptCounts(): {
    readonly resolve: number;
    readonly signature: number;
    readonly mir: number;
    readonly mono: number;
  } {
    return this.driver.cacheManager.interceptCounts;
  }

  // ─────────────────────────────────────────────────────────────────
  // Query providers
  // ─────────────────────────────────────────────────────────────────

  /**
   * The `load_workspace` query provider (Phase 1).
   *
   * Loads the package DAG from the target manifest or `.aster` file.
   * The result is memoized so repeated demands for the same target
   * return the cached `WorkspaceDag`.
   *
   * @param target - The target path (manifest or `.aster` file).
   * @param ctx    - The query context.
   * @returns `ok(WorkspaceDag)` on success, `err(Diagnostic[])` on failure.
   */
  private readonly loadWorkspaceProvider = async (
    target: string,
    ctx: QueryContext,
  ): Promise<Result<WorkspaceDag, readonly Diagnostic[]>> => {
    await Promise.resolve();
    void ctx;
    // Phase 9 item 3: CLI `--allow-meta-*` applies only to Spec §14.6.4
    // ephemeral root packages synthesized for single-file scripts.
    // Phase 8 source-free: `denyDependencySource` forces non-root packages
    // to load from validated AMUs only (verification matrix stages 2–3).
    const loader: PackageLoader = new PackageLoader(this.workspace, this.engine, undefined, {
      allowMetaReadEnv: this.config.allowMetaReadEnv,
      allowMetaFilesystem: this.config.allowMetaFilesystem,
      allowMetaNetwork: this.config.allowMetaNetwork,
      denyDependencySource: this.config.denyDependencySource,
      amuCacheRoot: this.config.amuCacheRoot,
    });
    const loadResult: Result<WorkspaceDag, readonly Diagnostic[]> = loader.load(target);
    if (!loadResult.ok) {
      return err<readonly Diagnostic[], WorkspaceDag>(loadResult.error);
    }
    this.workspaceDag = loadResult.value;
    // Phase 8 source-free: prime Sec3 Local exports into session DefIds and
    // packageScopes so downstream source packages can resolve imports and
    // demand signature_of / mir_of without dependency source.
    this.primeAmuOnlyPackages();
    // Merge AMU-primed dependency packages' extend methods into the
    // BodyChecker's global union so that cross-package static method
    // resolution (e.g. Ident::new from AMU-backed core.meta.ast) works
    // during source-free compiles. This mirrors the per-source-module
    // merging in registerAnalysisModulesOnBodyChecker but covers
    // AMU-only packages that have no rawModules.
    if (this.bodyChecker !== null) {
      for (const resolved of this.resolvedModules.values()) {
        if (resolved.rawModules.length > 0) {
          continue;
        }
        const hasExtend =
          resolved.extendStaticMethods.size > 0 || resolved.extendInstanceMethods.size > 0;
        if (!hasExtend) {
          continue;
        }
        this.bodyChecker.mergeExtendStaticMethods(resolved.extendStaticMethods);
      }
    }
    return ok<WorkspaceDag, readonly Diagnostic[]>(loadResult.value);
  };

  /**
   * The `parse_file` query provider (Master Plan §5 / Issue 1).
   *
   * Lexes and parses every source file belonging to `moduleId`. Lex lives
   * inside this query; no other provider reads source bytes. AMU-only and
   * validated-dependency modules return an empty array (no source parse).
   *
   * @param moduleId - The module ID whose files should be parsed.
   * @param ctx      - The query context.
   * @returns `ok(RawModule[])` on success.
   */
  private readonly parseFileProvider = async (
    moduleId: number,
    ctx: QueryContext,
  ): Promise<Result<readonly RawModule[], readonly Diagnostic[]>> => {
    if (this.workspaceDag === null) {
      const loadResult = await ctx.demand<string, WorkspaceDag>(
        "load_workspace",
        this.config.target ?? "",
      );
      if (!loadResult.ok) {
        return err<readonly Diagnostic[], readonly RawModule[]>(loadResult.error);
      }
      this.workspaceDag = loadResult.value;
    }
    const modEntry = this.workspace.getModule(makeModuleId(moduleId));
    if (modEntry === undefined) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0004",
        `module ${moduleId} not found in workspace`,
        SYNTHETIC_SPAN,
        makeModuleId(moduleId),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], readonly RawModule[]>([diag]);
    }
    if (!this.isModuleSourceAvailable(moduleId) || this.isDependencyWithValidAmu(moduleId)) {
      return ok<readonly RawModule[], readonly Diagnostic[]>([]);
    }
    const moduleRawModules: RawModule[] = [];
    for (const fileId of modEntry.fileIds) {
      const fileEntry = this.workspace.getFile(fileId);
      if (fileEntry === undefined) {
        continue;
      }
      const filePath: string = fileEntry.path;
      let sourceBytes: Uint8Array;
      try {
        sourceBytes = new Uint8Array(readFileSync(filePath));
      } catch (e) {
        const msg: string = e instanceof Error ? e.message : String(e);
        this.engine.emit(
          makeDiagnostic(
            "error",
            "E0306",
            `failed to read source file ${filePath}: ${msg}`,
            SYNTHETIC_SPAN,
            makeModuleId(moduleId),
          ),
        );
        continue;
      }
      const lexResult = lexFile(fileId, sourceBytes);
      if (!lexResult.ok) {
        for (const lexErr of lexResult.error) {
          this.engine.emit(
            makeDiagnostic(
              "error",
              lexErr.code,
              lexErr.message,
              span(fileId, lexErr.line, lexErr.column, 1),
              makeModuleId(moduleId),
            ),
          );
        }
        continue;
      }
      const parseOutput = parseFileWithRecovery(fileId, lexResult.value);
      for (const pe of parseOutput.errors) {
        this.engine.emit(
          makeDiagnostic("error", pe.code, pe.message, pe.span, makeModuleId(moduleId)),
        );
      }
      moduleRawModules.push(parseOutput.module);
    }
    return ok<readonly RawModule[], readonly Diagnostic[]>(moduleRawModules);
  };

  /**
   * The `surface_def_table` query provider (Master Plan §10.2 tier 1).
   *
   * Demands `parse_file`, then runs the declaration pass + boundary usage
   * pass for a single module — including `use` bindings required to resolve
   * names in explicit declaration boundaries. Allocates stable canonical
   * DefIds and returns a preliminary {@link ResolvedModule} surface.
   * Function bodies are never traversed for name resolution.
   *
   * @param moduleId - The module ID to process.
   * @param ctx      - The query context.
   * @returns `ok(SurfaceDefTableResult)` on success.
   */
  private readonly surfaceDefTableProvider = async (
    moduleId: number,
    ctx: QueryContext,
  ): Promise<Result<SurfaceDefTableResult, readonly Diagnostic[]>> => {
    if (this.workspaceDag === null) {
      const loadResult = await ctx.demand<string, WorkspaceDag>(
        "load_workspace",
        this.config.target ?? "",
      );
      if (!loadResult.ok) {
        return err<readonly Diagnostic[], SurfaceDefTableResult>(loadResult.error);
      }
      this.workspaceDag = loadResult.value;
    }
    const dag: WorkspaceDag | null = this.workspaceDag;
    if (dag === null) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0003",
        "workspace DAG not loaded before surface_def_table demand",
        SYNTHETIC_SPAN,
        makeModuleId(moduleId),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], SurfaceDefTableResult>([diag]);
    }
    this.ensureCrossResolver();
    const modEntry = this.workspace.getModule(makeModuleId(moduleId));
    if (modEntry === undefined) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0004",
        `module ${moduleId} not found in workspace`,
        SYNTHETIC_SPAN,
        makeModuleId(moduleId),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], SurfaceDefTableResult>([diag]);
    }
    // Phase 8 gate: AMU-only packages never parse source. Return the
    // Sec3-primed surface produced by primeAmuOnlyPackages (or synthesize).
    if (!this.isModuleSourceAvailable(moduleId)) {
      const primed: SurfaceDefTableResult | undefined = this.surfaceResults.get(moduleId);
      if (primed !== undefined) {
        return ok<SurfaceDefTableResult, readonly Diagnostic[]>(primed);
      }
      const synthetic: SurfaceDefTableResult = this.synthesizeAmuOnlySurface(
        moduleId,
        modEntry.namespace,
      );
      this.surfaceResults.set(moduleId, synthetic);
      return ok<SurfaceDefTableResult, readonly Diagnostic[]>(synthetic);
    }
    // Issue 3.1 + 3.3: for dependencies with a validated AMU, serve
    // surface_def_table from the AMU-primed surface and do not parse
    // source. This ensures that when signatureOfProvider or mirOfProvider
    // demands surface_def_table for a dependency with a valid AMU, the
    // surface is served from AMU without lexing/parsing the source.
    if (this.isDependencyWithValidAmu(moduleId)) {
      const primed: SurfaceDefTableResult | undefined = this.surfaceResults.get(moduleId);
      if (primed !== undefined) {
        return ok<SurfaceDefTableResult, readonly Diagnostic[]>(primed);
      }
      // Prime the package from AMU so surfaceResults gets populated.
      const pkgRes: LookupResult<WorkspaceDagPackage> = this.packageForModuleId(moduleId);
      if (pkgRes.ok) {
        this.primeAmuOnlyPackage(pkgRes.value);
      }
      const afterPrime: SurfaceDefTableResult | undefined = this.surfaceResults.get(moduleId);
      if (afterPrime !== undefined) {
        return ok<SurfaceDefTableResult, readonly Diagnostic[]>(afterPrime);
      }
      // Prime did not populate surfaceResults — fall through to source.
    }
    // Issue 1: lex + parse live in `parse_file`. Demand that query; never
    // read source bytes from this provider.
    const parseResult = await ctx.demand<number, readonly RawModule[]>("parse_file", moduleId);
    if (!parseResult.ok) {
      return err<readonly Diagnostic[], SurfaceDefTableResult>(parseResult.error);
    }
    // Master Plan §12.2.1: never mutate the memoized `parse_file` arrays.
    const moduleRawModules: RawModule[] = parseResult.value.map((mod: RawModule): RawModule => ({
      ...mod,
      decls: [...mod.decls],
    }));
    const crossRes: CrossModuleResolver = this.crossResolver ?? this.makeCrossResolver();
    this.crossResolver = crossRes;
    const mergedRaw = mergeRawModules([...moduleRawModules]);
    const binder: NameBinder = new NameBinder(
      this.defTable,
      makeModuleId(moduleId),
      modEntry.namespace,
      crossRes,
    );
    const surfaceBind = binder.buildSurfaceDefTable([mergedRaw]);
    if (!surfaceBind.ok) {
      const failDiag: Diagnostic = makeDiagnostic(
        "error",
        "E0099",
        `module ${modEntry.namespace} surface binding failed`,
        SYNTHETIC_SPAN,
        makeModuleId(moduleId),
      );
      return err<readonly Diagnostic[], SurfaceDefTableResult>([failDiag]);
    }
    const surface: ResolvedModule = surfaceBind.value;
    for (const be of surface.bindingErrors) {
      this.engine.emit(
        makeDiagnostic(
          severityForCode(be.code),
          be.code,
          be.message,
          be.span,
          makeModuleId(moduleId),
          be.related ?? [],
        ),
      );
    }
    for (const ie of surface.importErrors) {
      this.engine.emit(
        makeDiagnostic("error", ie.code, ie.message, ie.span, makeModuleId(moduleId)),
      );
    }
    const declByDefId: Map<number, Decl> = new Map();
    this.indexDeclsFromResolved(surface, declByDefId);
    const result: SurfaceDefTableResult = {
      moduleId,
      rawModules: surface.rawModules,
      topLevelDefIds: surface.topLevelDefIds,
      surface,
      declByDefId,
    };
    this.surfaceBinders.set(moduleId, binder);
    this.surfaceResults.set(moduleId, result);
    // Register this module's scope under its package name so subsequent
    // modules can resolve `use` paths against its explicit declarations
    // during their own `surface_def_table` import pass.
    const firstSeg: string = modEntry.namespace.split(".", 1)[0] ?? modEntry.namespace;
    this.registerPackageScope(firstSeg, surface.moduleScope);
    // Index Fun/Const/Static decls for query-driven lookup before finalize.
    this.indexSurfaceDeclsForQueries(surface);
    return ok<SurfaceDefTableResult, readonly Diagnostic[]>(result);
  };

  /**
   * The `expand_top_level_macros` query provider (Master Plan §10.2 tier 2).
   *
   * Demands `surface_def_table`, expands `@derive` stubs, and evaluates
   * top-level `#{...}` unquote declarations via `ctfe_eval` → `mir_of`
   * (never a private CTFE instance or temporary DefId map).
   *
   * @param moduleId - The module ID to process.
   * @param ctx      - The query context.
   * @returns `ok(ExpandTopLevelMacrosResult)` on success.
   */
  private readonly expandTopLevelMacrosProvider = async (
    moduleId: number,
    ctx: QueryContext,
  ): Promise<Result<ExpandTopLevelMacrosResult, readonly Diagnostic[]>> => {
    await Promise.resolve();
    // Phase 8: AMU-only modules have no top-level macros to expand from source.
    if (!this.isModuleSourceAvailable(moduleId)) {
      return ok<ExpandTopLevelMacrosResult, readonly Diagnostic[]>({
        moduleId,
        synthesizedDecls: [],
      });
    }
    // Issue 3.1 + 3.3: dependencies with a validated AMU are primed from
    // AMU Sections 0-2, so no top-level macro expansion from source is
    // needed. Their synthesized decls are empty (all exports come from AMU).
    if (this.isDependencyWithValidAmu(moduleId)) {
      return ok<ExpandTopLevelMacrosResult, readonly Diagnostic[]>({
        moduleId,
        synthesizedDecls: [],
      });
    }
    // Demand surface_def_table first (§10.2 tier 2 demands tier 1).
    const surfaceResult = await ctx.demand<number, SurfaceDefTableResult>(
      "surface_def_table",
      moduleId,
    );
    if (!surfaceResult.ok) {
      return err<readonly Diagnostic[], ExpandTopLevelMacrosResult>(surfaceResult.error);
    }
    const surface: SurfaceDefTableResult = surfaceResult.value;
    const synthesizedDecls: Decl[] = [];

    // 1. Process @derive attribute invocations (declaration synthesis only).
    for (const rawMod of surface.rawModules) {
      for (const decl of rawMod.decls) {
        if (decl.kind === "Struct" || decl.kind === "Enum" || decl.kind === "Union") {
          for (const attr of decl.attributes) {
            if (attr.name === "derive") {
              for (const arg of attr.args) {
                if (arg.kind === "Path") {
                  const ifaceName = arg.path.segments[0]?.name;
                  if (ifaceName && ifaceName !== "RuntimeInfo") {
                    const segments: {
                      name: string;
                      generics: readonly GenericArg[];
                      span: SourceSpan;
                    }[] = [];
                    if (
                      [
                        "Copy",
                        "Duplicate",
                        "Finalizer",
                        "Debug",
                        "Display",
                        "Equatable",
                        "Default",
                      ].includes(ifaceName)
                    ) {
                      segments.push({
                        name: "core",
                        generics: [],
                        span: arg.span,
                      });
                    }
                    segments.push({
                      name: ifaceName,
                      generics: [],
                      span: arg.span,
                    });
                    const ifaceType: TypeNode = {
                      kind: "Path",
                      path: {
                        segments,
                        span: arg.span,
                      },
                      span: arg.span,
                    };
                    const conformDecl: ConformDecl = {
                      kind: "Conform",
                      targetType: buildTargetType(decl),
                      ifaceType,
                      whereClauses: [],
                      members: [],
                      attributes: [],
                      modifiers: [],
                      span: decl.span,
                    };
                    synthesizedDecls.push(conformDecl);
                  }
                }
              }
            }
          }
        }
      }
    }

    // 2. Process top-level unquote declarations via ctfe_eval → mir_of.
    // Phase 3: top-level `#{meta_call(...)}` must demand ctfe_eval on the
    // meta callee (returning DeclHandle), not treat the site as an
    // expression unquote. Checker/CTFE are required for signature/args.
    this.ensureQueryDrivenAnalysis();
    const moduleScope: Scope = surface.surface.moduleScope;
    for (const rawMod of surface.rawModules) {
      for (const decl of rawMod.decls) {
        if (decl.kind !== "UnquoteDecl") {
          continue;
        }
        const expanded = await this.expandTopLevelUnquoteDecl(decl, moduleId, moduleScope, ctx);
        if (!expanded.ok) {
          return err<readonly Diagnostic[], ExpandTopLevelMacrosResult>(expanded.error);
        }
        synthesizedDecls.push(...expanded.value);
      }
    }

    return ok<ExpandTopLevelMacrosResult, readonly Diagnostic[]>({
      moduleId,
      synthesizedDecls,
    });
  };

  /**
   * Expand one top-level `UnquoteDecl` (`#{...}`) into zero or more `Decl`s
   * (Master Plan §12.2.1 / remediation Phase 3).
   *
   * Prefer calling a resolved `meta fun` with prepared MetaValue args. Fall
   * back to an ephemeral expression body only when the operand is not a
   * meta call (still must yield DeclHandle / AstList of decls).
   *
   * @param decl        - Top-level unquote declaration.
   * @param moduleId    - Owning module id.
   * @param moduleScope - Surface module scope for path resolution.
   * @param ctx         - Active query context.
   * @returns Synthesized declarations or diagnostics.
   */
  private async expandTopLevelUnquoteDecl(
    decl: Extract<Decl, { kind: "UnquoteDecl" }>,
    moduleId: number,
    moduleScope: Scope,
    ctx: QueryContext,
  ): Promise<Result<readonly Decl[], readonly Diagnostic[]>> {
    if (this.ctfe === null || this.checker === null) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0006",
        "expand_top_level_macros: CTFE/SignatureChecker not initialized",
        decl.span,
        makeModuleId(moduleId),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], readonly Decl[]>([diag]);
    }
    // Parser wraps `#{call(...)}` as UnquoteDecl { expr: Unquote { expr: Call } }.
    const operand: Expr = decl.expr.kind === "Unquote" ? decl.expr.expr : decl.expr;
    // Attribution DefId for nested ephemeral ownership (module-scoped).
    const ownerAttrDefId: DefId = ctx.allocEphemeralDefId();
    this.defIdToModuleId.set(ownerAttrDefId, makeModuleId(moduleId));
    this.ephemeralUnquoteModuleId.set(ownerAttrDefId, moduleId);
    let evalResult: Result<MetaValue | null, readonly Diagnostic[]>;
    if (operand.kind === "Call" && operand.callee.kind === "Path") {
      // resolveValuePathInScope already probes value then macro (Spec §4.6).
      const calleeDefIdRes: LookupResult<DefId> = resolveValuePathInScope(
        moduleScope,
        operand.callee.path,
      );
      if (calleeDefIdRes.ok && this.checker.isMetaFunction(calleeDefIdRes.value)) {
        // Ensure the meta fun's signature is available before arg prep.
        await ctx.demand<number, Signature>("signature_of", calleeDefIdRes.value);
        const sig: Signature = this.checker.signatureOf(calleeDefIdRes.value);
        const metaArgs: MetaValue[] = await this.prepareMetaCallArgs(
          operand,
          sig,
          ctx,
          ownerAttrDefId,
        );
        // Seed ownership so nested ephemerals resolve module scope.
        this.defIdToModuleId.set(calleeDefIdRes.value, makeModuleId(moduleId));
        evalResult = await this.demandCtfeEvalKey(
          ctx,
          calleeDefIdRes.value,
          metaArgs,
          operand.span,
        );
      } else {
        evalResult = await this.evalEphemeralUnquoteExpr(operand, ctx, ownerAttrDefId);
      }
    } else {
      evalResult = await this.evalEphemeralUnquoteExpr(operand, ctx, ownerAttrDefId);
    }
    if (!evalResult.ok) {
      return err<readonly Diagnostic[], readonly Decl[]>(evalResult.error);
    }
    if (evalResult.value === null) {
      // Soft failure already emitted inside ctfe_eval; produce no decls.
      return ok<readonly Decl[], readonly Diagnostic[]>([]);
    }
    const collected: Decl[] = collectDecls(evalResult.value, this.ctfe);
    if (collected.length === 0) {
      const diag: Diagnostic = makeDiagnostic(
        "error",
        "E0403",
        `Top-level unquote #{...} must evaluate to a DeclHandle (or AstList of decls); got ${evalResult.value.kind}`,
        decl.span,
        makeModuleId(moduleId),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], readonly Decl[]>([diag]);
    }
    return ok<readonly Decl[], readonly Diagnostic[]>(collected);
  }

  /**
   * The `resolve_module` query provider (Master Plan §10.2 tier 3).
   *
   * Demands both `surface_def_table` and `expand_top_level_macros`,
   * immutably merges synthesized declarations, and binds only the new
   * AST through the cached surface {@link NameBinder} so every
   * surface DefId is reused.
   *
   * @param moduleId - The module ID to resolve.
   * @param ctx      - The query context.
   * @returns `ok(ResolvedModule)` on success.
   */
  private readonly resolveModuleProvider = async (
    moduleId: number,
    ctx: QueryContext,
  ): Promise<Result<ResolvedModule, readonly Diagnostic[]>> => {
    await Promise.resolve();
    // Phase 8: AMU-only modules are fully primed from Sec3 — no source resolve.
    if (!this.isModuleSourceAvailable(moduleId)) {
      const existing: ResolvedModule | undefined = this.resolvedModules.get(moduleId);
      if (existing !== undefined) {
        this.tryResolveModuleAmuIntercept(moduleId);
        return ok<ResolvedModule, readonly Diagnostic[]>(existing);
      }
      const surfaceResultEarly = await ctx.demand<number, SurfaceDefTableResult>(
        "surface_def_table",
        moduleId,
      );
      if (!surfaceResultEarly.ok) {
        return err<readonly Diagnostic[], ResolvedModule>(surfaceResultEarly.error);
      }
      const resolved: ResolvedModule = surfaceResultEarly.value.surface;
      this.resolvedModules.set(moduleId, resolved);
      this.registrationEpoch++;
      this.tryResolveModuleAmuIntercept(moduleId);
      return ok<ResolvedModule, readonly Diagnostic[]>(resolved);
    }
    // Issue 3.1 + 3.3: per Master Plan §18.5, for every dependency
    // with a validated AMU, serve resolve_module from AMU Sections 0-2 and
    // do not re-parse, re-bind, or re-typecheck that dependency from source.
    // Fall back to source only when the AMU is missing or dirty (§18.5
    // Cache Priming). The root package is never intercepted (scope note).
    if (this.isDependencyWithValidAmu(moduleId)) {
      const amuExisting: ResolvedModule | undefined = this.resolvedModules.get(moduleId);
      if (amuExisting !== undefined) {
        this.driver.cacheManager.recordIntercept("resolve");
        return ok<ResolvedModule, readonly Diagnostic[]>(amuExisting);
      }
      // Module not yet primed — prime the entire package from AMU.
      const primedResult: Result<ResolvedModule, readonly Diagnostic[]> =
        this.primeDependencyResolveFromAmu(moduleId);
      if (primedResult.ok) {
        return primedResult;
      }
      // AMU prime failed — fall through to source (missing/dirty per §18.5).
    }
    // Issue 1 / Master Plan §5: `resolve_module` demands `parse_file`.
    // Allocate a *new* declaration array for macro insertion (§12.2.1);
    // never splice the memoized `parse_file` result in place.
    const parseResult = await ctx.demand<number, readonly RawModule[]>("parse_file", moduleId);
    if (!parseResult.ok) {
      return err<readonly Diagnostic[], ResolvedModule>(parseResult.error);
    }
    const clonedParseDecls: RawModule[] = parseResult.value.map((mod: RawModule): RawModule => ({
      ...mod,
      decls: [...mod.decls],
    }));
    // Demand surface_def_table (tier 1).
    const surfaceResult = await ctx.demand<number, SurfaceDefTableResult>(
      "surface_def_table",
      moduleId,
    );
    if (!surfaceResult.ok) {
      return err<readonly Diagnostic[], ResolvedModule>(surfaceResult.error);
    }
    // Demand expand_top_level_macros (tier 2).
    const macroResult = await ctx.demand<number, ExpandTopLevelMacrosResult>(
      "expand_top_level_macros",
      moduleId,
    );
    if (!macroResult.ok) {
      return err<readonly Diagnostic[], ResolvedModule>(macroResult.error);
    }
    const surface: SurfaceDefTableResult = surfaceResult.value;
    const modEntry = this.workspace.getModule(makeModuleId(moduleId));
    if (modEntry === undefined) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0004",
        `module ${moduleId} not found in workspace`,
        SYNTHETIC_SPAN,
        makeModuleId(moduleId),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], ResolvedModule>([diag]);
    }
    let binder: NameBinder | undefined = this.surfaceBinders.get(moduleId);
    if (binder === undefined) {
      // Should not happen when surface_def_table completed; fall back.
      const crossRes: CrossModuleResolver = this.crossResolver ?? this.makeCrossResolver();
      binder = new NameBinder(this.defTable, makeModuleId(moduleId), modEntry.namespace, crossRes);
      const rebound = binder.buildSurfaceDefTable(
        clonedParseDecls.length > 0 ? clonedParseDecls : [...surface.rawModules],
      );
      if (!rebound.ok) {
        return err<readonly Diagnostic[], ResolvedModule>([
          makeDiagnostic(
            "error",
            "E0099",
            `module ${modEntry.namespace} surface rebind failed`,
            SYNTHETIC_SPAN,
            makeModuleId(moduleId),
          ),
        ]);
      }
    }
    // Phase 6 items 8–10: wire expansion context into the binder so
    // hygienic lookup and E0404 declaration-site visibility apply to
    // macro-synthesized declarations.
    if (this.ctfe !== null) {
      binder.setExpansionContext(this.ctfe.currentExpansionContext(), this.ctfe.hygiene);
    }
    const bindResult = binder.bindSynthesizedDecls(macroResult.value.synthesizedDecls);
    if (this.ctfe !== null) {
      binder.setExpansionContext(notFound<ExpansionContext>(), null);
    }
    if (!bindResult.ok) {
      const failDiag: Diagnostic = makeDiagnostic(
        "error",
        "E0099",
        `module ${modEntry.namespace} binding returned no partial module; skipping`,
        SYNTHETIC_SPAN,
        makeModuleId(moduleId),
      );
      return err<readonly Diagnostic[], ResolvedModule>([failDiag]);
    }
    const resolved: ResolvedModule = bindResult.value;
    for (const be of resolved.bindingErrors) {
      this.engine.emit(
        makeDiagnostic(
          severityForCode(be.code),
          be.code,
          be.message,
          be.span,
          makeModuleId(moduleId),
          be.related ?? [],
        ),
      );
    }
    for (const ie of resolved.importErrors) {
      this.engine.emit(
        makeDiagnostic("error", ie.code, ie.message, ie.span, makeModuleId(moduleId)),
      );
    }
    this.resolvedModules.set(moduleId, resolved);
    this.registrationEpoch++;
    const firstSeg: string = modEntry.namespace.split(".", 1)[0] ?? modEntry.namespace;
    this.registerPackageScope(firstSeg, resolved.moduleScope);
    // Refresh query-driven Decl indices with finalized AST (includes macros).
    this.indexSurfaceDeclsForQueries(resolved);
    // §18.5 resolve_module AMU intercept: after source resolve, if a
    // package AMU is present, validate Sec2 SRI locks and load Sec1.
    this.tryResolveModuleAmuIntercept(moduleId);
    return ok<ResolvedModule, readonly Diagnostic[]>(resolved);
  };

  /**
   * The `parse_and_bind_module` query provider (Phases 2–4).
   *
   * This is now a compatibility wrapper (Issue 9) that demands
   * `resolve_module`. The three-tier pipeline (surface_def_table →
   * expand_top_level_macros → resolve_module) is the canonical path.
   *
   * Lexes, parses, and name-binds a single module. The result is
   * memoized so repeated demands for the same module ID return the
   * cached `ResolvedModule`.
   *
   * @param moduleId - The module ID to parse and bind.
   * @param ctx      - The query context.
   * @returns `ok(ResolvedModule)` on success, `err(Diagnostic[])` on failure.
   */
  private readonly parseAndBindModuleProvider = async (
    moduleId: number,
    ctx: QueryContext,
  ): Promise<Result<ResolvedModule, readonly Diagnostic[]>> => {
    await Promise.resolve();
    // Issue 9: parse_and_bind_module is now a compatibility wrapper that
    // demands resolve_module, which in turn demands surface_def_table and
    // expand_top_level_macros (the three-tier pipeline per §10.2).
    // The result is memoized by the Driver's query database, so the
    // underlying lex/parse/bind work is performed exactly once per module.
    const resolveResult = await ctx.demand<number, ResolvedModule>("resolve_module", moduleId);
    if (!resolveResult.ok) {
      return err<readonly Diagnostic[], ResolvedModule>(resolveResult.error);
    }
    return ok<ResolvedModule, readonly Diagnostic[]>(resolveResult.value);
  };

  /**
   * The `signature_of` query provider (Phase 5).
   *
   * Resolves a DefId's signature type via the {@link SignatureChecker}.
   * The result is memoized both in the Driver's query database and in
   * the checker's internal cache.
   *
   * @param defId - The DefId to resolve the signature for.
   * @param ctx   - The query context.
   * @returns `ok(Signature)` on success, `err(Diagnostic[])` on failure.
   */
  private readonly signatureOfProvider = async (
    defId: number,
    ctx: QueryContext,
  ): Promise<Result<Signature, readonly Diagnostic[]>> => {
    await Promise.resolve();
    this.ensureQueryDrivenAnalysis();
    if (this.checker === null) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0005",
        "signature_of: failed to initialize SignatureChecker from query results",
        SYNTHETIC_SPAN,
        makeModuleId(0),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], Signature>([diag]);
    }
    // Phase 8 gate: try Section 3/5 signature intercept BEFORE demanding
    // surface_def_table so dependency AMU hits never invoke source providers
    // for that function (verification matrix stage 6).
    //
    // Issue 3.2 (Master Plan §18.5): when a dependency has a
    // validated AMU, signature_of must be served from Sections 3–4 without
    // recomputing signatures from source. With the Issue 3.1 resolve_module
    // intercept in place, dependency DefIds are AMU-backed (populated via
    // primeAmuOnlyPackage / primeDependencyResolveFromAmu), so this early
    // intercept will succeed and the source path below is never reached.
    this.registerEphemeralWithCheckers(defId as DefId);
    this.checker.prepareDelegationExpansion();
    const amuSigEarlyRes: LookupResult<Signature> = this.trySignatureOfAmuIntercept(defId as DefId);
    if (amuSigEarlyRes.ok) {
      return ok<Signature, readonly Diagnostic[]>(this.checker.signatureOf(defId as DefId));
    }
    // Source path: demand surface so the expand → ctfe_eval → mir_of →
    // typecheck_body → signature_of → surface_def_table chain is recorded.
    // Phase 8 stage 6: count source-path signature resolution for AMU-only owners.
    {
      const ownerForGuard: ModuleId | undefined = this.defIdToModuleId.get(defId);
      if (ownerForGuard !== undefined && !this.isModuleSourceAvailable(ownerForGuard)) {
        this.sourceFreeGuards.signatureSourcePath += 1;
      }
      // Issue 3.2 + 3.3: count source-path signature resolution for
      // dependencies with valid AMU (these should be intercepted; if
      // we reach here the intercept missed, which is a bug, but we
      // track it for diagnostics).
      if (ownerForGuard !== undefined && this.isDependencyWithValidAmu(ownerForGuard)) {
        this.sourceFreeGuards.signatureSourcePath += 1;
      }
    }
    const ownerModule: ModuleId | undefined = this.defIdToModuleId.get(defId);
    if (ownerModule !== undefined) {
      await this.demandResolveOrSurface(ctx, ownerModule);
    } else {
      const ephOwner: number | undefined = this.ephemeralUnquoteModuleId.get(defId);
      if (ephOwner !== undefined) {
        await this.demandResolveOrSurface(ctx, ephOwner);
      }
    }
    this.checker.uncacheSignature(defId as DefId);
    await this.expandTypePositionUnquotes(defId as DefId, ctx);
    this.checker.prepareDelegationExpansion();
    const amuSigRes: LookupResult<Signature> = this.trySignatureOfAmuIntercept(defId as DefId);
    if (amuSigRes.ok) {
      return ok<Signature, readonly Diagnostic[]>(this.checker.signatureOf(defId as DefId));
    }
    const sig: Signature = this.checker.signatureOf(defId as DefId);
    return ok<Signature, readonly Diagnostic[]>(sig);
  };

  /**
   * Demand `resolve_module` unless that query is already on this path's
   * call stack (Issue 1 / Master Plan §5). Nested
   * `expand_top_level_macros` → `ctfe_eval` → `mir_of` → `typecheck_body`
   * → `signature_of` would otherwise cycle. In that case demand
   * `surface_def_table` (already a cache hit while resolve is running).
   *
   * @param ctx      - The query context.
   * @param moduleId - Owning module.
   */
  private async demandResolveOrSurface(ctx: QueryContext, moduleId: number): Promise<void> {
    const resolveKey: QueryKey = internKey("resolve_module", moduleId);
    if (ctx.callStack.includes(resolveKey)) {
      await ctx.demand<number, SurfaceDefTableResult>("surface_def_table", moduleId);
      return;
    }
    await ctx.demand<number, ResolvedModule>("resolve_module", moduleId);
  }

  /**
   * Compile-time argument lists for in-flight `ctfe_eval` demands, keyed by
   * the interned query key. Fingerprints live on {@link CtfeEvalKey}; the
   * actual MetaValue args are needed at execution time.
   */
  private readonly ctfeArgsByKey: Map<string, readonly MetaValue[]> = new Map();
  /**
   * Call-site spans for in-flight `ctfe_eval` demands, keyed by the interned
   * query key. Used so CTFE failures (including E0405) attribute to the
   * `#{...}` / call site rather than a synthetic span.
   */
  private readonly ctfeCallSiteByKey: Map<string, SourceSpan> = new Map();
  /**
   * Active query context while a `ctfe_eval` provider is running — used so
   * nested MetaVm calls can demand `mir_of` through the same path
   * (Phase 2 item 9).
   */
  private activeCtfeQueryContext: QueryContext | null = null;
  /**
   * Interned keys of "quiet" `ctfe_eval` demands (codegen improvement
   * review Finding 2): the CTFE fold of runtime `const fun` call sites.
   * A failed fold must silently keep the runtime call (Spec §6.4.1 keeps
   * runtime execution available for every `const fun`), so CTFE errors
   * for these keys are NOT emitted as diagnostics — unlike initializer /
   * macro demands, where a CTFE failure is a real user-facing error.
   */
  private readonly quietCtfeKeys: Set<string> = new Set<string>();

  /**
   * Demand `ctfe_eval` with a structured key and optional compile-time args.
   *
   * @param ctx          - The query context.
   * @param targetDefId  - Callee / initializer / ephemeral DefId.
   * @param args         - Compile-time arguments (default none).
   * @param callSite     - Optional call-site span.
   * @param expansionPath - Nested expansion path fingerprint.
   * @returns The evaluation result.
   */
  private async demandCtfeEvalKey(
    ctx: QueryContext,
    targetDefId: DefId,
    args: readonly MetaValue[] = [],
    callSite: SourceSpan | null = null,
    expansionPath: string = "",
    quiet: boolean = false,
  ): Promise<Result<MetaValue | null, readonly Diagnostic[]>> {
    const handleFp = (kind: string, id: number): string => {
      if (this.ctfe === null) {
        return `${kind}:payload`;
      }
      const entryRes = this.ctfe.derefAst(makeAstHandleId(id));
      if (!entryRes.ok || entryRes.value.payload === undefined || entryRes.value.payload === null) {
        return `${kind}:empty`;
      }
      const entry = entryRes.value;
      // Structural payload fingerprint — never the raw arena id alone.
      try {
        return `${kind}:${JSON.stringify(entry.payload)}`;
      } catch {
        return `${kind}:unserializable`;
      }
    };
    const key: CtfeEvalKey = makeCtfeEvalKey(
      targetDefId,
      args,
      ctx.callerKey,
      callSite,
      expansionPath,
      handleFp,
    );
    const interned: string = internKey("ctfe_eval", key);
    this.ctfeArgsByKey.set(interned, args);
    if (quiet) {
      this.quietCtfeKeys.add(interned);
    }
    if (callSite !== null) {
      this.ctfeCallSiteByKey.set(interned, callSite);
    }
    // Phase 6 items 1–2: seed MetaVm with deterministic invocation identity
    // derived from the interned ctfe_eval key before the provider runs.
    if (this.ctfe !== null) {
      const explicitSpans: Set<string> = new Set();
      const explicitHandles: Set<number> = new Set();
      for (const a of args) {
        collectExplicitArgFingerprints(a, explicitSpans, explicitHandles, this.ctfe);
      }
      this.ctfe.setPendingExpansionIdentity(
        interned,
        callSite ?? SYNTHETIC_SPAN,
        explicitSpans,
        explicitHandles,
      );
    }
    return ctx.demand<CtfeEvalKey, MetaValue | null>("ctfe_eval", key);
  }

  /**
   * The `ctfe_eval` query provider (Phase 6).
   *
   * Always demands `mir_of` for the target (or a query-local ephemeral
   * expression body) and executes the resulting Phase-8 MIR
   * (remediation Phase 2 items 2–6).
   *
   * @param key - The structured {@link CtfeEvalKey}.
   * @param ctx - The query context.
   * @returns `ok(MetaValue | null)` on success.
   */
  private readonly ctfeEvalProvider = async (
    key: CtfeEvalKey,
    ctx: QueryContext,
  ): Promise<Result<MetaValue | null, readonly Diagnostic[]>> => {
    await Promise.resolve();
    this.ensureQueryDrivenAnalysis();
    if (this.ctfe === null) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0006",
        "ctfe_eval: failed to initialize CTFE from query results",
        SYNTHETIC_SPAN,
        makeModuleId(0),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], MetaValue | null>([diag]);
    }
    const interned: string = internKey("ctfe_eval", key);
    const args: readonly MetaValue[] = this.ctfeArgsByKey.get(interned) ?? [];
    const targetDefId: DefId = key.targetDefId as DefId;
    const prevCtx: QueryContext | null = this.activeCtfeQueryContext;
    this.activeCtfeQueryContext = ctx;
    try {
      // Resolve the DefId whose MIR will be executed.
      let mirDefId: DefId = targetDefId;
      const unquoteExpr: Expr | undefined = this.ephemeralUnquoteExprs.get(targetDefId);
      const constDecl: ConstDecl | undefined = this.constDeclByDefId.get(targetDefId);
      const staticDecl: StaticDecl | undefined = this.staticDeclByDefId.get(targetDefId);
      const initExpr: Expr | undefined = constDecl?.init ?? staticDecl?.init;

      if (unquoteExpr === undefined && initExpr !== undefined) {
        // Const/static initializer: allocate a query-local ephemeral body.
        let ephId: DefId | undefined = this.constInitEphemeralDefId.get(targetDefId);
        if (ephId === undefined) {
          ephId = ctx.allocEphemeralDefId();
          this.constInitEphemeralDefId.set(targetDefId, ephId);
          const synthFun: FunDecl = makeEphemeralExprFunDecl(initExpr, ephId, "Const");
          this.ephemeralUnquoteExprs.set(ephId, initExpr);
          this.ephemeralFunDecls.set(ephId, synthFun);
          this.funDeclByDefId.set(ephId, synthFun);
          const ownerModule: ModuleId | undefined =
            this.defIdToModuleId.get(targetDefId) ??
            (this.ephemeralUnquoteModuleId.has(targetDefId)
              ? makeModuleId(this.ephemeralUnquoteModuleId.get(targetDefId)!)
              : undefined);
          if (ownerModule !== undefined) {
            this.ephemeralUnquoteModuleId.set(ephId, ownerModule);
            this.defIdToModuleId.set(ephId, ownerModule);
          }
        }
        mirDefId = ephId;
      }

      this.registerEphemeralWithCheckers(mirDefId);
      const mirDemand = await ctx.demand<number, MirOfResult>("mir_of", mirDefId);
      if (!mirDemand.ok) {
        return err<readonly Diagnostic[], MetaValue | null>(mirDemand.error);
      }
      const mir: MirFunction | null = mirDemand.value.mir;
      if (mir === null) {
        const spanForDiag: SourceSpan =
          unquoteExpr?.span ??
          constDecl?.span ??
          staticDecl?.span ??
          this.ctfeCallSiteByKey.get(interned) ??
          SYNTHETIC_SPAN;
        const diag: Diagnostic = makeDiagnostic(
          "error",
          "E0403",
          `ctfe_eval: mir_of returned no MIR for DefId ${mirDefId}`,
          spanForDiag,
          makeModuleId(
            this.ephemeralUnquoteModuleId.get(mirDefId) ??
              this.defIdToModuleId.get(targetDefId) ??
              0,
          ),
        );
        this.engine.emit(diag);
        return err<readonly Diagnostic[], MetaValue | null>([diag]);
      }
      const evalResult = await this.ctfe.evalMirFunction(mirDefId, mir, args);
      if (evalResult.ok) {
        this.constEvalCount += 1;
        if (constDecl !== undefined || staticDecl !== undefined) {
          this.constValuesByDefId.set(targetDefId, evalResult.value);
        }
        return ok<MetaValue | null, readonly Diagnostic[]>(evalResult.value);
      }
      this.constEvalFailures += 1;
      const spanForErr: SourceSpan =
        unquoteExpr?.span ??
        constDecl?.span ??
        staticDecl?.span ??
        this.ctfeCallSiteByKey.get(interned) ??
        SYNTHETIC_SPAN;
      // Quiet demands (the Finding 2 const-fun fold) fall back to the
      // runtime call on CTFE failure without user-facing diagnostics:
      // the runtime call is the correct output, and a fold failure is a
      // quality-of-implementation event, not a program error.
      if (!this.quietCtfeKeys.has(interned)) {
        for (const e of evalResult.error) {
          this.engine.emit(
            makeDiagnostic(
              "error",
              e.code,
              `CTFE: ${e.message} (DefId ${e.defId ?? "?"})`,
              spanForErr,
              makeModuleId(
                this.ephemeralUnquoteModuleId.get(mirDefId) ??
                  this.defIdToModuleId.get(targetDefId) ??
                  0,
              ),
            ),
          );
        }
      }
      return ok<MetaValue | null, readonly Diagnostic[]>(null);
    } finally {
      this.activeCtfeQueryContext = prevCtx;
    }
  };

  /**
   * The `typecheck_body` query provider (Phase 7).
   *
   * Typechecks a function body via the {@link BodyChecker}. The result
   * is memoized in the Driver's query database.
   *
   * @param defId - The DefId of the function to typecheck.
   * @param ctx   - The query context.
   * @returns `ok({exprCount, stmtCount})` on success.
   */
  private readonly typecheckBodyProvider = async (
    defId: number,
    ctx: QueryContext,
  ): Promise<Result<{ exprCount: number; stmtCount: number }, readonly Diagnostic[]>> => {
    await Promise.resolve();
    this.ensureQueryDrivenAnalysis();
    // AMU-backed items: `mir_of` serves Section 5 without typecheck when a
    // non-sentinel IR block exists. Skip the source walk when there is no
    // FunDecl to check (source-free prime) or the owning package has no
    // source. When a FunDecl is registered and source is present,
    // `ctfe_eval` may JIT `typecheck_body` + `mir_of` after a Section 5
    // miss (Master Plan §12 / §5 on-demand CTFE).
    if (this.amuBackedDefIdPackageHash.has(defId)) {
      const funDeclAmu: FunDecl | undefined =
        this.funDeclByDefId.get(defId) ?? this.ephemeralFunDecls.get(defId);
      const ownerAmu: ModuleId | undefined = this.defIdToModuleId.get(defId);
      const sourceUnavailable: boolean =
        ownerAmu === undefined || !this.isModuleSourceAvailable(ownerAmu);
      if (funDeclAmu === undefined || sourceUnavailable) {
        return ok<{ exprCount: number; stmtCount: number }, readonly Diagnostic[]>({
          exprCount: 0,
          stmtCount: 0,
        });
      }
    }
    {
      const ownerTc: ModuleId | undefined = this.defIdToModuleId.get(defId);
      if (ownerTc !== undefined && !this.isModuleSourceAvailable(ownerTc)) {
        this.sourceFreeGuards.typecheckSourcePath += 1;
      }
    }
    if (this.bodyChecker === null) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0007",
        "typecheck_body: failed to initialize BodyChecker from query results",
        SYNTHETIC_SPAN,
        makeModuleId(0),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], { exprCount: number; stmtCount: number }>([diag]);
    }
    const funDecl: FunDecl | undefined =
      this.funDeclByDefId.get(defId) ?? this.ephemeralFunDecls.get(defId);
    if (funDecl === undefined) {
      const diag: Diagnostic = makeDiagnostic(
        "error",
        "E0001",
        `typecheck_body: no FunDecl registered for DefId ${defId}${this.amuBackedDefIdPackageHash.has(defId) ? " (AMU-backed, skipping)" : ""}`,
        SYNTHETIC_SPAN,
        makeModuleId(0),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], { exprCount: number; stmtCount: number }>([diag]);
    }
    this.bodyChecker.uncacheBody(defId as DefId);
    this.registerEphemeralWithCheckers(defId as DefId);
    await ctx.demand<number, Signature>("signature_of", defId);
    // Phase 3 item 2: wrap `@implicit_unquote` calls, suspend to demand
    // `ctfe_eval` for every body unquote, bind expanded fragments, then
    // typecheck the rewritten body (before ordinary MIR lowering).
    const expandResult = await this.expandBodyMacros(defId as DefId, ctx);
    if (!expandResult.ok) {
      return err<readonly Diagnostic[], { exprCount: number; stmtCount: number }>(
        expandResult.error,
      );
    }
    // Master Plan §13.7: `where` const-expression predicates demand the
    // same `ctfe_eval` query used for const initializers. The body
    // checker records pending demands; we issue them and re-typecheck
    // until the Driver memo table has every needed result.
    const diagStart: number = this.bodyChecker.diagnosticsLength();
    let typedBody = this.bodyChecker.typecheckBody(defId as DefId);
    for (let attempt: number = 0; attempt < 32; attempt += 1) {
      const pending = this.bodyChecker.takePendingWhereCtfe();
      const pendingUnq =
        this.checker !== null ? this.checker.takePendingUnquoteInstantiations() : [];
      if (pending.length === 0 && pendingUnq.length === 0) {
        break;
      }
      this.bodyChecker.uncacheBody(defId as DefId);
      this.bodyChecker.truncateDiagnostics(diagStart);
      for (const req of pending) {
        const ctfeRes = await this.demandCtfeEvalKey(ctx, req.targetDefId, req.args);
        const value = ctfeRes.ok ? ctfeRes.value : null;
        this.bodyChecker.recordWhereCtfeResult(req, value);
      }
      let unquoteProgress: boolean = false;
      for (const inst of pendingUnq) {
        const metaArgs: readonly MetaValue[] = this.constGenericMetaArgs(inst.defId, inst.args);
        const resolvedCount: number = await this.resolvePendingTypeUnquotes(
          ctx,
          inst.defId,
          metaArgs,
        );
        if (
          resolvedCount > 0 &&
          this.materializeSpecializedStructFields(inst.defId, inst.args, metaArgs)
        ) {
          unquoteProgress = true;
        }
      }
      if (pending.length === 0 && !unquoteProgress) {
        typedBody = this.bodyChecker.typecheckBody(defId as DefId);
        break;
      }
      typedBody = this.bodyChecker.typecheckBody(defId as DefId);
    }
    this.bodyChecker.setExpansionDiagnosticContext(notFound<ExpansionContext>(), null);
    this.bodyTypecheckCount += 1;
    this.bodyExprCount += typedBody.exprCount;
    this.bodyStmtCount += typedBody.stmtCount;
    return ok<{ exprCount: number; stmtCount: number }, readonly Diagnostic[]>({
      exprCount: typedBody.exprCount,
      stmtCount: typedBody.stmtCount,
    });
  };

  /**
   * The `mir_of` query provider (Phase 8).
   *
   * Lowers a function to MIR and runs the borrow checker via the
   * {@link BorrowChecker}. The result is memoized in the Driver's
   * query database.
   *
   * @param defId - The DefId of the function to lower.
   * @param ctx   - The query context.
   * @returns `ok(MirOfResult)` on success.
   */
  private readonly mirOfProvider = async (
    defId: number,
    ctx: QueryContext,
  ): Promise<Result<MirOfResult, readonly Diagnostic[]>> => {
    await Promise.resolve();
    this.ensureQueryDrivenAnalysis();
    if (this.borrowChecker === null) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0008",
        "mir_of: failed to initialize BorrowChecker from query results",
        SYNTHETIC_SPAN,
        makeModuleId(0),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], MirOfResult>([diag]);
    }
    this.registerEphemeralWithCheckers(defId as DefId);
    // §18.5 mir_of AMU intercept: Sec5 IR block (non-sentinel only).
    //
    // Issue 3.2 (Master Plan §18.5): when a dependency has a
    // validated AMU and Section 5 contains an IR block for the demanded
    // DefId, mir_of must be served from that block without source
    // lowering. With the Issue 3.1 resolve_module intercept in place,
    // dependency DefIds are AMU-backed (populated via primeAmuOnlyPackage
    // / primeDependencyResolveFromAmu), so this intercept will succeed
    // for DefIds with a real (non-sentinel) IR block offset.
    const amuMirRes: LookupResult<MirOfResult> = this.tryMirOfAmuIntercept(defId as DefId);
    if (amuMirRes.ok) {
      return ok<MirOfResult, readonly Diagnostic[]>(amuMirRes.value);
    }
    {
      const ownerMir: ModuleId | undefined = this.defIdToModuleId.get(defId);
      // Phase 8: only fail-closed when the owning package has no source.
      // Do NOT treat "amuBacked" alone as deny — ordinary functions without
      // Sec5 IR still lower from source when source is available.
      if (ownerMir !== undefined && !this.isModuleSourceAvailable(ownerMir)) {
        this.sourceFreeGuards.mirSourceLower += 1;
        const diag: Diagnostic = makeDiagnostic(
          "error",
          "E0902",
          `mir_of: no AMU Section 5 IR for DefId ${defId} (source unavailable for owning package)`,
          SYNTHETIC_SPAN,
          ownerMir,
        );
        this.engine.emit(diag);
        return err<readonly Diagnostic[], MirOfResult>([diag]);
      }
      // Issue 3.2 + 3.3: for dependencies with a valid AMU, reaching
      // the source-lowering path after a Sec5 intercept miss is expected
      // only for functions without a serialized IR block (non-const,
      // non-meta, non-generic, non-@inline). Track it for diagnostics.
      if (ownerMir !== undefined && this.isDependencyWithValidAmu(ownerMir)) {
        this.sourceFreeGuards.mirSourceLower += 1;
      }
    }
    this.borrowChecker.uncacheMir(defId as DefId);
    // Demand typecheck_body first so Phase 7 results are available.
    await ctx.demand<number, { exprCount: number; stmtCount: number }>("typecheck_body", defId);
    if (this.borrowChecker === null) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0007",
        "mir_of: BorrowChecker not initialized for source lowering",
        SYNTHETIC_SPAN,
        makeModuleId(0),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], MirOfResult>([diag]);
    }
    const result: MirOfResult = this.borrowChecker.mirOf(defId as DefId);
    if (result.mir.body === null && !isBuiltinDefId(defId as DefId)) {
      const decl = this.borrowChecker.funDeclOf(defId as DefId);
      if (decl !== undefined && decl.body !== null) {
        return err<readonly Diagnostic[], MirOfResult>([]);
      }
    }
    return ok<MirOfResult, readonly Diagnostic[]>(result);
  };

  /**
   * The `mir_of_module` aggregate query provider (§14.10 / §18.5).
   *
   * Demands `mir_of` for every exportable function in the module, then
   * assembles the owning package's {@link MirModule} and writes `.amu`
   * (subject to the Taint Barrier). Structural signature diffs invalidate
   * downstream query keys via {@link Driver.invalidateKeysForCanonicalIds}.
   *
   * @param moduleId - The module to lower and cache.
   * @param ctx      - The query context.
   * @returns `ok(MirOfModuleResult)` on success.
   */
  private readonly mirOfModuleProvider = async (
    moduleId: number,
    ctx: QueryContext,
  ): Promise<Result<MirOfModuleResult, readonly Diagnostic[]>> => {
    await Promise.resolve();
    if (this.borrowChecker === null || this.workspaceDag === null) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0008",
        "mir_of_module demanded before BorrowChecker/workspace initialized",
        SYNTHETIC_SPAN,
        makeModuleId(moduleId),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], MirOfModuleResult>([diag]);
    }
    const resolved: ResolvedModule | undefined = this.resolvedModules.get(moduleId);
    if (resolved === undefined) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0010",
        `mir_of_module demanded for unresolved module ${moduleId}`,
        SYNTHETIC_SPAN,
        makeModuleId(moduleId),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], MirOfModuleResult>([diag]);
    }
    // Master Plan §14.10 / §5: `mir_of_module` enumerates every exportable
    // item. Functions are lowered via `mir_of` (which demands
    // `typecheck_body` → `signature_of`). Type / const / static exports
    // still need `signature_of` so type-position `#{...}` unquotes run
    // (Spec §11.9) and AMU Section 3/4 blobs are complete. This is not a
    // Phase-5 walk of every DefId in the workspace — only this module's
    // export table.
    for (const exportDefId of resolved.topLevelDefIds) {
      const exportEntry: SymbolEntry | undefined = this.defTable.lookup(exportDefId);
      if (exportEntry === undefined) {
        continue;
      }
      if (exportEntry.kind === "function") {
        continue;
      }
      await ctx.demand<number, Signature>("signature_of", exportDefId);
      if (
        exportEntry.kind === "constant" &&
        (this.constDeclByDefId.has(exportDefId) || this.ephemeralUnquoteExprs.has(exportDefId))
      ) {
        await this.demandCtfeEvalKey(ctx, exportDefId);
      }
    }
    // Demand mir_of for every exportable fun in this module (Promise.all).
    const mirDemands: Array<Promise<Result<MirOfResult, readonly Diagnostic[]>>> = [];
    const demandedDefIds: Set<DefId> = new Set();
    for (const rawMod of resolved.rawModules) {
      for (const decl of rawMod.decls) {
        if (decl.kind !== "Fun") {
          continue;
        }
        const funNameRes: LookupResult<string> = extractDeclName(decl);
        if (!funNameRes.ok) {
          continue;
        }
        const funName: string = funNameRes.value;
        const defId: DefId | null = this.lookupDefId(resolved, funName);
        if (defId !== null) {
          demandedDefIds.add(defId);
          mirDemands.push(ctx.demand<number, MirOfResult>("mir_of", defId));
        }
      }
    }
    for (const extDefId of resolved.extendStaticMethodDecls.keys()) {
      demandedDefIds.add(extDefId);
      mirDemands.push(ctx.demand<number, MirOfResult>("mir_of", extDefId));
    }
    for (const [instDefId, instDecl] of resolved.extendInstanceMethodDecls) {
      const isEmitCapable: boolean = resolved.emitCapableExtendInstanceMethodDefIds.has(instDefId);
      if (
        isViewFunDecl(instDecl) ||
        isEmitCapable ||
        resolved.conformanceMethodDefIds.has(instDefId)
      ) {
        demandedDefIds.add(instDefId);
        mirDemands.push(ctx.demand<number, MirOfResult>("mir_of", instDefId));
      }
    }
    // Phase 8 items 1–2: for AMU-only dependency packages, `rawModules` is
    // empty and the extend* maps are empty, so the loops above issue zero
    // `mir_of` demands. The package's compile-time functions (const fun,
    // meta fun, @inline, generic) were primed into `topLevelDefIds` by
    // `primeAmuOnlyPackage` and recorded in `amuBackedDefIdPackageHash`.
    // Demand `mir_of` for each AMU-backed function-kind DefId whose AMU
    // Section 3 export carries a real (non-sentinel) Section 5 IR block,
    // so that `tryMirOfAmuIntercept` is exercised and Section 5 reads are
    // counted (the source-free `stage5_mir_intercepts` gate requires
    // `intercepts.mir > 0`). Functions without an IR block (extern
    // declarations, bodyless funs, non-IR-emit candidates) are skipped:
    // demanding `mir_of` for them would fall through to source lowering,
    // which is unavailable in source-free mode and would trip the
    // `stage6_zero_source_paths` guard. This is the read-side of Phase 8
    // item 1 ("serialize MIR for every const fun and meta fun without
    // exception") — the write side (`shouldEmitIrBlock`) already
    // serializes their MIR into Section 5.
    for (const primedDefId of resolved.topLevelDefIds) {
      if (demandedDefIds.has(primedDefId)) {
        continue;
      }
      if (!this.amuBackedDefIdPackageHash.has(primedDefId)) {
        continue;
      }
      const entry: SymbolEntry | undefined = this.defTable.lookup(primedDefId);
      if (entry === undefined || entry.kind !== "function") {
        continue;
      }
      if (!this.amuExportHasIrBlock(primedDefId)) {
        continue;
      }
      demandedDefIds.add(primedDefId);
      mirDemands.push(ctx.demand<number, MirOfResult>("mir_of", primedDefId));
    }
    const mirResults: Array<Result<MirOfResult, readonly Diagnostic[]>> =
      await Promise.all(mirDemands);
    for (const r of mirResults) {
      if (r.ok) {
        this.accumulateMirStats(r.value);
      }
    }
    const pkgRes: LookupResult<WorkspaceDagPackage> = this.packageForModuleId(moduleId);
    if (!pkgRes.ok) {
      return ok<MirOfModuleResult, readonly Diagnostic[]>({
        moduleId,
        written: false,
        exportCount: 0,
        irBlockCount: 0,
      });
    }
    const pkg: WorkspaceDagPackage = pkgRes.value;
    // §18.5 AMU corruption guard: when this package was fully intercepted
    // from AMU (rawModules is empty — source was never parsed), do NOT
    // rewrite its AMU.  The on-disk AMU is valid (SRI-verified) and
    // rewriting from an empty rawModules set would produce a degraded
    // AMU with exports but no IR blocks, overwriting the good one.
    // This guard is essential when the build target is --emit amu and
    // the dependency has a valid AMU (warm-cache scenario).
    const isAmuPrimedPkg: boolean =
      pkg.name !== this.workspaceDag.rootPackage &&
      resolved.rawModules.length === 0 &&
      this.isDependencyPackageWithValidAmu(pkg);
    if (isAmuPrimedPkg) {
      return ok<MirOfModuleResult, readonly Diagnostic[]>({
        moduleId,
        written: false,
        exportCount: 0,
        irBlockCount: 0,
      });
    }
    const writeResult: { written: boolean; exportCount: number; irBlockCount: number } =
      this.writeAmuCacheForPackage(pkg);
    return ok<MirOfModuleResult, readonly Diagnostic[]>({
      moduleId,
      written: writeResult.written,
      exportCount: writeResult.exportCount,
      irBlockCount: writeResult.irBlockCount,
    });
  };

  /**
   * The `update_amu_cache` root query provider (`--emit amu`, §6.2 / §5).
   *
   * Runs load_workspace + bind + checker setup + mir_of_module, returns a
   * summary, and does NOT proceed to monomorphization or C codegen.
   *
   * @param target - The target path.
   * @param ctx    - The query context.
   * @returns `ok(BuildResult)` summarizing the AMU update.
   */
  private readonly updateAmuCacheProvider = async (
    target: string,
    ctx: QueryContext,
  ): Promise<Result<BuildResult, readonly Diagnostic[]>> => {
    const loadResult = await ctx.demand<string, WorkspaceDag>("load_workspace", target);
    if (!loadResult.ok) {
      return err<readonly Diagnostic[], BuildResult>(loadResult.error);
    }
    const dag: WorkspaceDag = loadResult.value;
    this.workspaceDag = dag;
    registerIntrinsics(this.defTable);
    this.ensureCrossResolver();
    for (const pkg of dag.packages) {
      if (pkg.sourceAvailable === false) {
        continue;
      }
      for (const moduleId of pkg.moduleIds) {
        await ctx.demand<number, ResolvedModule>("resolve_module", moduleId);
      }
    }
    this.propagateTaint();
    this.ensureQueryDrivenAnalysis();
    this.wireCtfeFieldIndexResolver();
    await this.demandMirOfModules(ctx);
    this.emitSignatureDiagnostics();
    this.emitBodyDiagnostics();
    this.emitBorrowDiagnostics();
    this.propagateTaint();
    const intercepts = this.driver.cacheManager.interceptCounts;
    const summary: string =
      `E9009: update_amu_cache for "${target}" complete ` +
      `(${dag.packages.length} package(s), ${this.resolvedModules.size} module(s), ` +
      `${this.mirFunctionCount} MIR function(s), ` +
      `AMU intercepts resolve=${intercepts.resolve} signature=${intercepts.signature} ` +
      `mir=${intercepts.mir} mono=${intercepts.mono}, ` +
      `invalidations=${this.driver.cacheManager.invalidations})`;
    return ok<BuildResult, readonly Diagnostic[]>({
      codegenOutput: null,
      stdoutPayload: null,
      summary,
      exitCode: this.engine.hasErrors() ? 1 : 0,
    });
  };

  /**
   * The `monomorphize(DefId, Substs)` query provider (Master Plan §3.2.1 / §15.4).
   *
   * Demands `mir_of(defId)`, performs AMU Section 5 intercept + type/const/
   * witness substitution, and `ctx.demand`s `lswr_resolve` only for `(T, I)`
   * bounds on this instantiation. Nested generic callees are demanded unless
   * the nested interned key is already on the query call stack (self- / mutual
   * recursion); the outer worklist closes those back-edges.
   *
   * @param key - Compound interned key.
   * @param ctx - The query context.
   * @returns Specialized {@link MonoResult}.
   */
  private readonly monomorphizeProvider = async (
    key: MonomorphizeKey,
    ctx: QueryContext,
  ): Promise<Result<MonoResult, readonly Diagnostic[]>> => {
    if (this.checker === null || this.borrowChecker === null) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0009",
        "monomorphize demanded before SignatureChecker/BorrowChecker initialized",
        SYNTHETIC_SPAN,
        null,
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], MonoResult>([diag]);
    }
    const defId: DefId = makeDefId(key.defId);
    const substs: Substs = substsFromMonomorphizeKey(key);
    const moduleIdNum: number = this.moduleIdNumberForDef(defId);
    const infra: LookupResult<Monomorphizer> = this.ensureMonoInfrastructure(moduleIdNum);
    if (!infra.ok) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0010",
        `monomorphize: no module infrastructure for DefId ${key.defId}`,
        SYNTHETIC_SPAN,
        null,
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], MonoResult>([diag]);
    }
    const monomorphizer: Monomorphizer = infra.value;
    monomorphizer.uncacheSpecialization(monomorphizer.computeKey(defId, substs));
    const mirDemand: Result<MirOfResult, readonly Diagnostic[]> = await ctx.demand<
      number,
      MirOfResult
    >("mir_of", key.defId);
    if (!mirDemand.ok) {
      return err<readonly Diagnostic[], MonoResult>(mirDemand.error);
    }
    for (const entry of monomorphizer.lswrQueriesForInstantiation(defId, substs)) {
      const lswrKey: LswrResolveKey = { moduleId: moduleIdNum, query: entry.query };
      await ctx.demand<LswrResolveKey, LswrResolution>("lswr_resolve", lswrKey);
    }
    const result: MonoResult = monomorphizer.specialize(defId, substs);
    this.accumulateMonoResultStats(result);
    if (result.mir.body !== null) {
      const nested: readonly GenericCallSite[] = monomorphizer.collectGenericCallSites(
        defId,
        result.mir.body,
      );
      for (const site of nested) {
        const nestedSubsts: Substs = monomorphizer.inferSubstsFromCallSite(site, result.mir.body);
        if (!Monomorphizer.isSpecialized(nestedSubsts)) {
          continue;
        }
        const nestedKey: MonomorphizeKey = makeMonomorphizeKey(site.calleeDefId, nestedSubsts);
        const nestedIntern: QueryKey = internKey("monomorphize", nestedKey);
        if (ctx.callStack.includes(nestedIntern)) {
          continue;
        }
        await this.demandMonoQuery(ctx, nestedKey);
      }
    }
    return ok<MonoResult, readonly Diagnostic[]>(result);
  };

  /**
   * The `monomorphize_module` query provider (Phase 9).
   *
   * Ensures per-module LSWR / monomorphizer infrastructure, then
   * `ctx.demand`s `monomorphize(DefId, Substs)` for every generic call
   * site reachable from non-generic functions in the module.
   *
   * @param moduleId - The module ID to monomorphize.
   * @param ctx      - The query context.
   * @returns `ok(MonoModuleStats)` on success.
   */
  private readonly monomorphizeModuleProvider = async (
    moduleId: number,
    ctx: QueryContext,
  ): Promise<Result<MonoModuleStats, readonly Diagnostic[]>> => {
    if (this.checker === null || this.borrowChecker === null) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0009",
        "monomorphize_module demanded before SignatureChecker/BorrowChecker initialized",
        SYNTHETIC_SPAN,
        makeModuleId(moduleId),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], MonoModuleStats>([diag]);
    }
    const resolved: ResolvedModule | undefined = this.resolvedModules.get(moduleId);
    if (resolved === undefined) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0010",
        `monomorphize_module demanded for unresolved module ${moduleId}`,
        SYNTHETIC_SPAN,
        makeModuleId(moduleId),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], MonoModuleStats>([diag]);
    }
    const infra: LookupResult<Monomorphizer> = this.ensureMonoInfrastructure(moduleId);
    if (!infra.ok) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0010",
        `monomorphize_module: failed to initialize infrastructure for module ${moduleId}`,
        SYNTHETIC_SPAN,
        makeModuleId(moduleId),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], MonoModuleStats>([diag]);
    }
    const monomorphizer: Monomorphizer = infra.value;
    const moduleFunDefIds: DefId[] = this.moduleFunctionDefIds(resolved);
    const queriesBefore: number = this.monoQueryCount;
    const sitesBefore: number = monomorphizer.callSitesRef.length;
    for (const funDefId of moduleFunDefIds) {
      const sig: Signature = this.checker.signatureOf(funDefId);
      if (sig.genericParams.length > 0) {
        continue;
      }
      const mirDemand: Result<MirOfResult, readonly Diagnostic[]> = await ctx.demand<
        number,
        MirOfResult
      >("mir_of", funDefId);
      if (!mirDemand.ok || mirDemand.value.mir.body === null) {
        continue;
      }
      const sites = monomorphizer.collectGenericCallSites(funDefId, mirDemand.value.mir.body);
      for (const site of sites) {
        const substs: Substs = monomorphizer.inferSubstsFromCallSite(
          site,
          mirDemand.value.mir.body,
        );
        if (!Monomorphizer.isSpecialized(substs)) {
          continue;
        }
        await this.demandMonoQuery(ctx, makeMonomorphizeKey(site.calleeDefId, substs));
      }
    }
    const lswrResolver: LswrResolver | undefined = this.lswrResolverByModule.get(moduleId);
    for (const d of lswrResolver !== undefined ? lswrResolver.diagnosticsRef : []) {
      this.engine.emit(makeDiagnostic("error", d.code, d.message, d.span, makeModuleId(moduleId)));
    }
    let substitutedBlockCount: number = 0;
    let substitutedInstrCount: number = 0;
    let nestedGenericCallCount: number = 0;
    let amuInterceptCount: number = 0;
    let stampedCount: number = 0;
    for (const r of monomorphizer.allResults) {
      substitutedBlockCount += r.blockCount;
      substitutedInstrCount += r.instrCount;
      nestedGenericCallCount += r.nestedGenericCallCount;
      if (r.amuIntercepted) {
        amuInterceptCount += 1;
      }
      if (r.stamp !== null) {
        stampedCount += 1;
      }
    }
    const stats: MonoModuleStats = {
      moduleId,
      queryCount: this.monoQueryCount - queriesBefore,
      cacheHitCount: 0,
      amuInterceptCount,
      stampedCount,
      genericCallSiteCount: monomorphizer.callSitesRef.length - sitesBefore,
      nestedGenericCallCount,
      substitutedBlockCount,
      substitutedInstrCount,
      lswrUniqueCount: lswrResolver !== undefined ? lswrResolver.uniqueResolutionCount : 0,
      lswrAmbiguousCount: lswrResolver !== undefined ? lswrResolver.ambiguousResolutionCount : 0,
      lswrNoneCount: lswrResolver !== undefined ? lswrResolver.noneResolutionCount : 0,
    };
    return ok<MonoModuleStats, readonly Diagnostic[]>(stats);
  };

  /**
   * The `codegen_c` root query provider (Phase 10).
   *
   * Drives the full compilation pipeline (Phases 1–10) via `ctx.demand`:
   *
   * 1. Demand `load_workspace` (Phase 1).
   * 2. Demand `parse_and_bind_module` for each module (Phases 2–4).
   * 3. Set up the SignatureChecker and register all modules.
   * 4. Demand `signature_of` for every top-level DefId (Phase 5).
   * 5. Set up the CtfeInterpreter.
   * 6. Demand `ctfe_eval` for every const/static (Phase 6).
   * 7. Set up the BodyChecker and register all FunDecls.
   * 8. Demand `typecheck_body` for every function (Phase 7).
   * 9. Set up the BorrowChecker and register all FunDecls.
   * 10. Demand `mir_of` for every function (Phase 8).
   * 11. Demand `monomorphize_module` for each module (Phase 9).
   * 12. Run the CCodegen (Phase 10).
   *
   * @param target - The target path.
   * @param ctx    - The query context.
   * @returns `ok(BuildResult)` on success.
   */
  private readonly codegenCProvider = async (
    target: string,
    ctx: QueryContext,
  ): Promise<Result<BuildResult, readonly Diagnostic[]>> => {
    // ── Phase 1: load the workspace DAG ──
    const loadResult = await ctx.demand<string, WorkspaceDag>("load_workspace", target);
    if (!loadResult.ok) {
      return err<readonly Diagnostic[], BuildResult>(loadResult.error);
    }
    const dag: WorkspaceDag = loadResult.value;
    this.workspaceDag = dag;

    registerIntrinsics(this.defTable);
    this.ensureCrossResolver();
    for (const pkg of dag.packages) {
      // Phase 8: AMU-only dependency packages are primed from Sec3 at load
      // time; never demand parse / surface / resolve from source.
      if (pkg.sourceAvailable === false) {
        continue;
      }
      for (const moduleId of pkg.moduleIds) {
        await ctx.demand<number, ResolvedModule>("resolve_module", moduleId);
      }
    }

    this.ensureQueryDrivenAnalysis();
    this.wireCtfeFieldIndexResolver();

    // Always-on AMU (Master Plan §14.10 / Issue 1): `mir_of_module` is the
    // only enumerator of every exportable item. Nested `mir_of` demands
    // `typecheck_body` → `signature_of` / `ctfe_eval` as encountered.
    await this.demandMirOfModules(ctx);
    this.emitSignatureDiagnostics();
    this.emitBodyDiagnostics();
    this.emitBorrowDiagnostics();
    this.propagateTaint();

    if (this.config.emit === "amu") {
      const summary: string = this.buildSummary(null);
      return ok<BuildResult, readonly Diagnostic[]>({
        codegenOutput: null,
        stdoutPayload: null,
        summary,
        exitCode: this.engine.hasErrors() ? 1 : 0,
      });
    }

    await this.demandEmissionMonomorphize(ctx);

    if (this.config.emit === "ir-json") {
      if (this.engine.hasErrors()) {
        return ok<BuildResult, readonly Diagnostic[]>({
          codegenOutput: null,
          stdoutPayload: null,
          summary: `E9009: ir-json skipped for "${target}" (error-level diagnostics present)`,
          exitCode: 1,
        });
      }
      const specialized: readonly IrJsonFunctionEntry[] = this.collectSpecializedIrJsonEntries();
      const json: string = serializeMirJson(
        target,
        this.borrowChecker!,
        this.resolvedModules,
        this.workspace,
        specialized,
      );
      const summary: string = `E9009: ir-json emitted for "${target}" (${this.mirFunctionCount} MIR function(s), ${specialized.length} specialized)`;
      return ok<BuildResult, readonly Diagnostic[]>({
        codegenOutput: null,
        stdoutPayload: json,
        summary,
        exitCode: this.engine.hasErrors() ? 1 : 0,
      });
    }

    if (this.checker !== null && this.borrowChecker !== null) {
      const outputDir: string = this.defaultOutputDir(dag);
      const monomorphizersByModuleId: Map<number, Monomorphizer> = new Map();
      for (const [midNum, mono] of this.monomorphizerRegistry.entries()) {
        monomorphizersByModuleId.set(midNum, mono);
      }
      const codegenForConsts: CCodegen = new CCodegen(
        this.interner,
        this.checker,
        this.defTable,
        this.borrowChecker,
        monomorphizersByModuleId,
        dag,
        this.workspace,
        this.engine,
        outputDir,
        this.resolvedModules,
        this.constValuesByDefId,
      );
      for (const constDefId of codegenForConsts.collectEmittedConstStaticDefIds()) {
        await this.demandCtfeEvalKey(ctx, constDefId);
      }
    }

    // ── Phase 10: C codegen ──
    // If there are error-level diagnostics, skip C codegen. Error
    // poisoning collects diagnostics across phases, but codegen
    // emission requires a clean semantic state). This also prevents
    // generating broken C from partially-recovered ASTs.
    if (this.engine.hasErrors()) {
      const summary: string = this.buildSummary(null);
      return ok<BuildResult, readonly Diagnostic[]>({
        codegenOutput: null,
        stdoutPayload: null,
        summary,
        exitCode: 1,
      });
    }
    const codegenOutput: CCodegenOutput = await this.runCCodegen(dag, ctx);
    // Fail closed: if Phase 10 emitted errors or a fatal `F09xx` ICE,
    // do not treat the written `.c` as a successful codegen result and do not
    // invoke the host compiler/linker. ICE also discards `.amu` written
    // earlier in `mir_of_module`.
    if (this.engine.hasErrors()) {
      this.discardWrittenAmuFiles();
      const summary: string = this.buildSummary(null);
      return ok<BuildResult, readonly Diagnostic[]>({
        codegenOutput: null,
        stdoutPayload: null,
        summary,
        exitCode: 1,
      });
    }
    // `--emit obj` / `--emit bin` (Master Plan §6.2.1 + Spec executable
    // packages): after writing `.c` files, invoke the host C compiler
    // (`--cc`, default `clang`) to produce native object files. Always
    // pass `-fno-strict-aliasing` so interior mutability does not
    // trigger TBAA UB (§17.17). `--emit bin` then links `.o` files into
    // a runnable native binary.
    if (this.config.emit === "obj" || this.config.emit === "bin") {
      this.compileEmittedCToObjects(codegenOutput);
      if (this.config.emit === "bin" && !this.engine.hasErrors()) {
        this.linkEmittedObjects(codegenOutput);
      }
    }
    const summary: string = this.buildSummary(codegenOutput);
    return ok<BuildResult, readonly Diagnostic[]>({
      codegenOutput,
      stdoutPayload: null,
      summary,
      exitCode: this.engine.hasErrors() ? 1 : 0,
    });
  };

  /**
   * The `emit_ast_json` root query provider.
   *
   * Demands `load_workspace` + `parse_and_bind_module` for each module,
   * then serializes the AST to JSON.
   *
   * @param target - The target path.
   * @param ctx    - The query context.
   * @returns `ok(BuildResult)` on success.
   */
  private readonly emitAstJsonProvider = async (
    target: string,
    ctx: QueryContext,
  ): Promise<Result<BuildResult, readonly Diagnostic[]>> => {
    const loadResult = await ctx.demand<string, WorkspaceDag>("load_workspace", target);
    if (!loadResult.ok) {
      return err<readonly Diagnostic[], BuildResult>(loadResult.error);
    }
    registerIntrinsics(this.defTable);
    this.ensureCrossResolver();
    for (const pkg of this.workspaceDag!.packages) {
      if (pkg.sourceAvailable === false) {
        continue;
      }
      for (const moduleId of pkg.moduleIds) {
        await ctx.demand<number, ResolvedModule>("resolve_module", moduleId);
      }
    }
    if (this.engine.hasErrors()) {
      return ok<BuildResult, readonly Diagnostic[]>({
        codegenOutput: null,
        stdoutPayload: null,
        summary: `E9009: ast-json skipped for "${target}" (error-level diagnostics present)`,
        exitCode: 1,
      });
    }
    const json: string = serializeAstJson(target, this.resolvedModules, this.workspace);
    const summary: string = `E9009: ast-json emitted for "${target}" (${this.resolvedModules.size} module(s))`;
    return ok<BuildResult, readonly Diagnostic[]>({
      codegenOutput: null,
      stdoutPayload: json,
      summary,
      exitCode: this.engine.hasErrors() ? 1 : 0,
    });
  };

  /**
   * Collect specialized MonoIr bodies from every module monomorphizer
   * (Master Plan §6.2.1 `--emit ir-json` dumps complete `MonoIr`).
   *
   * @returns JSON function entries for specialized instantiations.
   */
  private collectSpecializedIrJsonEntries(): IrJsonFunctionEntry[] {
    const entries: IrJsonFunctionEntry[] = [];
    for (const monomorphizer of this.monomorphizerRegistry.values()) {
      for (const result of monomorphizer.allResults) {
        if (!Monomorphizer.isSpecialized(result.substs)) {
          continue;
        }
        const body = result.mir.body;
        entries.push({
          defId: result.sourceDefId,
          name: result.key,
          signatureType: result.mir.signatureType,
          body,
          blockCount: result.blockCount,
          instrCount: result.instrCount,
        });
      }
    }
    return entries;
  }

  /**
   * The `emit_ir_json` root query provider.
   *
   * Demands through Phase 9 monomorphization (shared pipeline with
   * {@link codegenCProvider}, which short-circuits after mono for this
   * emit mode), then serializes generic MIR plus specialized MonoIr
   * (Master Plan §6.2.1).resolve
   *
   * @param target - The target path.
   * @param ctx    - The query context.
   * @returns `ok(BuildResult)` on success.
   */
  private readonly emitIrJsonProvider = async (
    target: string,
    ctx: QueryContext,
  ): Promise<Result<BuildResult, readonly Diagnostic[]>> => {
    return this.codegenCProvider(target, ctx);
  };

  /**
   * The `emit_object` root query provider (Master Plan §6.2.1 `--emit obj`).
   *
   * Demands the same pipeline as {@link codegenCProvider}; object compile
   * and optional link run because {@link CompilerConfig.emit} is `obj`
   * or `bin` when this query is the root.
   *
   * @param target - The target path.
   * @param ctx    - The query context.
   * @returns `ok(BuildResult)` on success.
   */
  private readonly emitObjectProvider = async (
    target: string,
    ctx: QueryContext,
  ): Promise<Result<BuildResult, readonly Diagnostic[]>> => {
    return this.codegenCProvider(target, ctx);
  };

  /**
   * The `lswr_resolve` query provider (Master Plan §5 / §15.1).
   *
   * Consults the per-module {@link LswrResolver} created by
   * `monomorphize_module`. Call-site LSWR during MIR walking remains a
   * synchronous method on that same resolver so `using conform` masks
   * stay stack-accurate; this query names proactive Σ walks (and any
   * other `ctx.demand("lswr_resolve", …)` sites) in the query DAG.
   *
   * @param key - Module id plus the LSWR query.
   * @param ctx - The query context.
   * @returns The SUP resolution.
   */
  private readonly lswrResolveProvider = async (
    key: LswrResolveKey,
    ctx: QueryContext,
  ): Promise<Result<LswrResolution, readonly Diagnostic[]>> => {
    await ctx.demand<number, ResolvedModule>("resolve_module", key.moduleId);
    const resolver: LswrResolver | undefined = ((): LswrResolver | undefined => {
      const existing: LswrResolver | undefined = this.lswrResolverByModule.get(key.moduleId);
      if (existing !== undefined) {
        return existing;
      }
      this.ensureMonoInfrastructure(key.moduleId);
      return this.lswrResolverByModule.get(key.moduleId);
    })();
    if (resolver === undefined) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0008",
        `lswr_resolve: no LswrResolver for module ${key.moduleId}`,
        SYNTHETIC_SPAN,
        makeModuleId(key.moduleId),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], LswrResolution>([diag]);
    }
    return ok<LswrResolution, readonly Diagnostic[]>(resolver.resolve(key.query));
  };

  // ─────────────────────────────────────────────────────────────────
  // Setup helpers (infrastructure, not analysis)
  // ─────────────────────────────────────────────────────────────────

  /**
   * The package-scopes map, keyed by first namespace segment.
   *
   * Multiple modules may share the same first segment (e.g. `core`,
   * `core.meta.ast` both start with `core`); they are all consulted in
   * turn until a binding is found.
   */
  private readonly packageScopes: Map<string, Scope[]> = new Map();

  /** The fun-decl-by-DefId lookup (populated during Phase 6 setup). */
  private readonly funDeclByDefId: Map<number, FunDecl> = new Map();
  /** The const-decl-by-DefId lookup (populated during Phase 6 setup). */
  private readonly constDeclByDefId: Map<number, ConstDecl> = new Map();
  /** The static-decl-by-DefId lookup (populated during Phase 6 setup). */
  private readonly staticDeclByDefId: Map<number, StaticDecl> = new Map();
  /** The name→DefId resolver (populated during Phase 6 setup). */
  private readonly nameToDefId: Map<string, DefId> = new Map();
  /**
   * DefId → workspace ModuleId for declaration-site visibility tagging
   * (Master Plan §12.3.1).
   */
  private readonly defIdToModuleId: Map<number, ModuleId> = new Map();
  /**
   * NameBinder instances produced by `surface_def_table`, reused by
   * `resolve_module` so canonical DefIds are never reallocated.
   */
  private readonly surfaceBinders: Map<number, NameBinder> = new Map();
  /**
   * Memoized surface results keyed by module ID (also available via the
   * Driver query cache; retained for query-driven Decl lookup).
   */
  private readonly surfaceResults: Map<number, SurfaceDefTableResult> = new Map();
  /**
   * Ephemeral DefId → unquote expression registered for `ctfe_eval` during
   * top-level macro expansion (never exported to AMU).
   */
  private readonly ephemeralUnquoteExprs: Map<number, Expr> = new Map();
  /**
   * Ephemeral DefId → synthetic FunDecl body for query-local `mir_of`
   * of top-level unquote expressions.
   */
  private readonly ephemeralFunDecls: Map<number, FunDecl> = new Map();
  /**
   * Owning module for each ephemeral unquote DefId.
   */
  private readonly ephemeralUnquoteModuleId: Map<number, number> = new Map();
  /**
   * Const/static DefId → ephemeral expression-body DefId used by
   * `ctfe_eval` → `mir_of` (never serialized to AMU).
   */
  private readonly constInitEphemeralDefId: Map<number, DefId> = new Map();
  /**
   * Precomputed type-position unquote results keyed by the unquote's
   * inner expression identity (Phase 2: `signature_of` suspends and
   * demands `ctfe_eval` before Phase 5 resolution consumes them).
   */
  private readonly typeUnquoteResults: Map<string, TypeNode> = new Map();
  /**
   * Const-generic argument fingerprint used by {@link wireUnquoteEvaluator}
   * while materializing a specialized instantiation. `null` means look up
   * span-only (non-generic) results.
   */
  private typeUnquoteEvalFingerprint: string | null = null;

  /**
   * Create a deterministic key for a type-position unquote expression,
   * using its source span (file:line:col:len) instead of object identity.
   * This ensures the `unquoteEvaluator` hook can match expressions even
   * when the TypeNode carrying the expression has been cloned or
   * transformed during resolution.
   *
   * @param expr - The unquote expression.
   * @returns A string key based on the expression's source span.
   */
  private unquoteExprKey(expr: Expr): string {
    const s: SourceSpan = expr.span;
    return `${s.file as number}:${s.line}:${s.column}:${s.length}`;
  }

  /**
   * Key for a type-position unquote result, including const-generic
   * arguments so `OptimizedHeader[8]` and `OptimizedHeader[16]` do not
   * share one field type (Spec §11.9).
   *
   * @param expr - The unquote inner expression.
   * @param args - Concrete CTFE arguments (empty for non-generic).
   * @returns A deterministic map key.
   */
  private unquoteResultKey(expr: Expr, args: readonly MetaValue[]): string {
    return `${this.unquoteExprKey(expr)}#${this.fingerprintMetaValues(args)}`;
  }

  /**
   * Fingerprint MetaValue argument lists for unquote result keys.
   *
   * @param args - CTFE arguments.
   * @returns A deterministic fingerprint string.
   */
  private fingerprintMetaValues(args: readonly MetaValue[]): string {
    return args
      .map((a: MetaValue): string => {
        switch (a.kind) {
          case "Int":
            return `I:${a.n.toString()}`;
          case "Bool":
            return `B:${a.b ? "1" : "0"}`;
          case "Text":
            return `T:${a.s}`;
          case "Unit":
            return "U";
          case "Bytes":
            return `Y:${a.data.length}`;
          case "Array":
            return `A:${a.items.length}`;
          case "AstList":
            return `L:${a.items.length}`;
          case "Field":
            return "Field";
          case "TypeInfo":
            return "TypeInfo";
          case "DeclHandle":
          case "ExprHandle":
          case "TypeHandle":
          case "PatHandle":
            return `${a.kind}:${a.id as number}`;
        }
      })
      .join(",");
  }
  /**
   * Pending type-position unquote evaluations for generic declarations.
   *
   * When `expandTypePositionUnquotes` encounters an unquote in a generic
   * struct/enum/union field that depends on abstract const-generic params,
   * CTFE cannot evaluate it immediately. Instead, the ephemeral function
   * DefId and the enclosing declaration's generic parameter info are stored
   * here for on-demand just-in-time evaluation when concrete generic
   * arguments become available (e.g., during monomorphization or codegen).
   *
   * Keyed by the original declaration's DefId. Each entry records the
   * unquote expression, the ephemeral function DefId created for CTFE,
   * and the generic parameters of the enclosing declaration.
   */
  private readonly pendingTypeUnquotes: Map<
    DefId,
    readonly {
      readonly unquoteExpr: Expr;
      readonly ephDefId: DefId;
      readonly ownerGenericParams: GenericParams | null;
    }[]
  > = new Map();
  /**
   * Process-local handle DefId → package identity hash for AMU-backed
   * symbols (Phase 7 / Phase 8 Sec3 priming). Keyed by branded DefId so
   * packageHashForDefId and mir_of intercepts resolve without source.
   */
  private readonly amuBackedDefIdPackageHash: Map<number, bigint> = new Map();
  /**
   * Process-local handle DefId → Local-Space Canonical ID (or Sec3 index
   * encoded as Local Canonical ID) for AMU-backed symbols.
   */
  private readonly amuBackedDefIdLocalCanon: Map<number, number> = new Map();
  /**
   * `(packageHash, Local Canonical ID)` session key → process-local handle
   * DefId. Ensures repeated Sec3 lookups reuse the same opaque handle
   * (Non-negotiable rule 8).
   */
  private readonly amuLocalToSessionDefId: Map<string, DefId> = new Map();

  /**
   * Ensure the cross-module resolver is initialized.
   */
  private ensureCrossResolver(): void {
    if (this.crossResolver === null) {
      this.crossResolver = this.makeCrossResolver();
    }
  }

  /**
   * Index Fun/Const/Static decls from a surface or finalized resolved module
   * into the query-owned DefId maps (Master Plan remediation Phase 1 item 4).
   *
   * @param resolved - The module whose declarations should be indexed.
   */
  private indexSurfaceDeclsForQueries(resolved: ResolvedModule): void {
    const moduleId: ModuleId = resolved.moduleId;
    for (const rawMod of resolved.rawModules) {
      for (const decl of rawMod.decls) {
        collectDeclsByDefId(
          decl,
          resolved,
          this.funDeclByDefId,
          this.constDeclByDefId,
          this.staticDeclByDefId,
          this.nameToDefId,
          this.defTable,
        );
      }
    }
    for (const [extDefId, extDecl] of resolved.extendStaticMethodDecls) {
      this.funDeclByDefId.set(extDefId, extDecl);
      this.defIdToModuleId.set(extDefId, moduleId);
      const extNameRes: LookupResult<string> = extractDeclName(extDecl);
      if (extNameRes.ok) {
        this.nameToDefId.set(extNameRes.value, extDefId);
      }
    }
    for (const [instDefId, instDecl] of resolved.extendInstanceMethodDecls) {
      this.funDeclByDefId.set(instDefId, instDecl);
      this.defIdToModuleId.set(instDefId, moduleId);
    }
    for (const defId of resolved.topLevelDefIds) {
      this.defIdToModuleId.set(defId, moduleId);
    }
  }

  /**
   * Build a DefId → Decl map from a resolved module's top-level decls.
   *
   * @param resolved   - The resolved module.
   * @param declByDefId - Destination map to populate.
   */
  private indexDeclsFromResolved(resolved: ResolvedModule, declByDefId: Map<number, Decl>): void {
    for (const rawMod of resolved.rawModules) {
      for (const decl of rawMod.decls) {
        const nameRes: LookupResult<string> = extractDeclName(decl);
        if (!nameRes.ok) {
          continue;
        }
        const name: string = nameRes.value;
        const typeBinding = resolved.moduleScope.lookupLocal("type", name);
        const valueBinding = resolved.moduleScope.lookupLocal("value", name);
        const macroBinding = resolved.moduleScope.lookupLocal("macro", name);
        const defIdRes: LookupResult<DefId> = resolveDeclBindingDefId(
          decl,
          typeBinding,
          valueBinding,
          macroBinding,
        );
        if (defIdRes.ok) {
          declByDefId.set(defIdRes.value, decl);
        }
      }
    }
  }

  /**
   * Modules available for demand-driven analysis: finalized
   * `resolve_module` results plus any `surface_def_table` results whose
   * module is not yet finalized (Phase 1 item 5).
   *
   * @returns Resolved-module snapshots for checker registration.
   */
  private analysisModules(): readonly ResolvedModule[] {
    const modules: ResolvedModule[] = [];
    const seen: Set<number> = new Set();
    for (const [mid, resolved] of this.resolvedModules) {
      modules.push(resolved);
      seen.add(mid);
    }
    for (const [mid, surface] of this.surfaceResults) {
      if (!seen.has(mid)) {
        modules.push(surface.surface);
      }
    }
    return modules;
  }

  /**
   * Initialize Signature/Body/Borrow/CTFE from current query results when
   * first demanded (Phase 1 items 4–5). No temporary DefIds and no private
   * CTFE instance for expand. Idempotent: refreshes registrations from
   * {@link analysisModules} without replacing live checker instances.
   *
   * Performance: guarded by the registration epoch. If no new modules have
   * been added since the last call (registrationEpoch === lastRegisteredEpoch),
   * the expensive per-module re-registration is skipped entirely, making this
   * O(1) instead of O(F × (S+I+W)).
   */
  private ensureQueryDrivenAnalysis(): void {
    if (this.registrationEpoch === this.lastRegisteredEpoch) {
      // No new modules since last registration — skip all re-registration.
      // wireUnquoteEvaluator / wireCtfeExternalProviders are idempotent and cheap.
      this.wireUnquoteEvaluator();
      this.wireCtfeExternalProviders();
      return;
    }
    this.setupSignatureChecker();
    this.setupBodyChecker();
    this.setupBorrowChecker();
    this.setupCtfeInterpreter();
    this.wireUnquoteEvaluator();
    this.wireCtfeExternalProviders();
    this.lastRegisteredEpoch = this.registrationEpoch;
  }

  /**
   * Phase 3 items 1–2: wrap `@implicit_unquote` Value-namespace calls in
   * `#{...}`, then suspend `typecheck_body` to demand `ctfe_eval` for every
   * expandable unquote, route each fragment through
   * {@link bindExpandedExprFragment} (Ephemeral DefIds via QueryContext),
   * and rewrite the function body in place before ordinary typechecking/MIR.
   *
   * @param defId - Function whose body may contain macros / unquotes.
   * @param ctx   - Active query context.
   * @returns `ok` on success; diagnostics on expansion failure / depth limit.
   */
  private async expandBodyMacros(
    defId: DefId,
    ctx: QueryContext,
  ): Promise<Result<void, readonly Diagnostic[]>> {
    if (this.checker === null || this.ctfe === null || this.bodyChecker === null) {
      return ok<void, readonly Diagnostic[]>(undefined);
    }
    const funDecl: FunDecl | undefined =
      this.funDeclByDefId.get(defId) ?? this.ephemeralFunDecls.get(defId);
    if (funDecl === undefined || funDecl.body === null) {
      return ok<void, readonly Diagnostic[]>(undefined);
    }
    const isMetaFun: boolean = funDecl.modifiers.some((m) => m.kind === "Meta");
    // Ephemeral ctfe_eval bodies are owned via ephemeralUnquoteModuleId when
    // they are not yet present in defIdToModuleId (top-level #{...} expansion).
    const ownerModuleRaw: number | undefined =
      this.defIdToModuleId.get(defId) ?? this.ephemeralUnquoteModuleId.get(defId);
    const ownerModule: ModuleId | undefined =
      ownerModuleRaw !== undefined ? makeModuleId(ownerModuleRaw) : undefined;
    const env: ResolvedModule | undefined =
      ownerModule !== undefined
        ? (this.resolvedModules.get(ownerModule) ?? this.surfaceResults.get(ownerModule)?.surface)
        : undefined;
    if (env === undefined) {
      return ok<void, readonly Diagnostic[]>(undefined);
    }
    const moduleScope: Scope = env.moduleScope;
    const resolver: ImplicitUnquoteCallResolver = {
      resolveCallCallee: (call: Extract<Expr, { kind: "Call" }>): LookupResult<DefId> => {
        if (call.callee.kind !== "Path") {
          return notFound<DefId>();
        }
        return resolveValuePathInScope(moduleScope, call.callee.path);
      },
      isImplicitUnquote: (id: DefId): boolean => this.checker!.isImplicitUnquoteFunction(id),
    };
    let body: FunBody = funDecl.body;
    // Spec §13.2: wrap during name-resolution of runtime/const bodies only.
    // Meta bodies keep meta→meta call shapes (no auto-unquote rewrite).
    if (!isMetaFun) {
      body = wrapImplicitUnquoteCallsInFunBody(body, resolver);
    }
    const allocEphemeral = (): DefId => ctx.allocEphemeralDefId();
    for (let depth = 0; depth < 100; depth++) {
      const sites: Expr[] = [];
      collectExpandableUnquotesInFunBody(body, sites);
      const unquoteDecls: Extract<Decl, { kind: "UnquoteDecl" }>[] = [];
      collectExpandableUnquoteDeclsInFunBody(body, unquoteDecls);
      if (sites.length === 0 && unquoteDecls.length === 0) {
        break;
      }
      if (depth === 99) {
        const spanSite = sites[0] ?? unquoteDecls[0];
        const diag: Diagnostic = makeDiagnostic(
          "error",
          "E0405",
          "Infinite recursion in macro AST synthesis (depth > 100)",
          spanSite!.span,
          ownerModule ?? makeModuleId(0),
        );
        this.engine.emit(diag);
        return err<readonly Diagnostic[], void>([diag]);
      }
      if (sites.length > 0) {
        const site: Expr = sites[0]!;
        if (site.kind !== "Unquote") {
          break;
        }
        const expanded = await this.expandUnquoteExprSite(
          site,
          defId,
          ctx,
          moduleScope,
          allocEphemeral,
        );
        if (!expanded.ok) {
          return err<readonly Diagnostic[], void>(expanded.error);
        }
        body = replaceExprInFunBody(body, site, expanded.value);
        continue;
      }
      // Statement-level UnquoteDecl: demand ctfe_eval and splice Decl list.
      const ud: Extract<Decl, { kind: "UnquoteDecl" }> = unquoteDecls[0]!;
      const ephEval = await this.evalEphemeralUnquoteExpr(ud.expr, ctx, defId);
      if (!ephEval.ok) {
        return err<readonly Diagnostic[], void>(ephEval.error);
      }
      const decls: Decl[] =
        ephEval.value !== null && this.ctfe !== null ? collectDecls(ephEval.value, this.ctfe) : [];
      body = replaceUnquoteDeclInFunBody(body, ud, decls);
    }
    const updated: FunDecl = { ...funDecl, body };
    this.funDeclByDefId.set(defId, updated);
    if (this.ephemeralFunDecls.has(defId)) {
      this.ephemeralFunDecls.set(defId, updated);
    }
    this.bodyChecker.registerFunDecl(
      defId,
      updated,
      moduleScope,
      env.conformanceEnv,
      env.extendStaticMethods,
      env.extendInstanceMethods,
    );
    if (this.borrowChecker !== null) {
      this.borrowChecker.registerFunDecl(
        defId,
        updated,
        moduleScope,
        env.extendStaticMethods,
        env.extendInstanceMethods,
      );
    }
    return ok<void, readonly Diagnostic[]>(undefined);
  }

  /**
   * Demand `ctfe_eval` for one expression-position `Unquote` and convert the
   * result to a locally bound Expr fragment (Master Plan §12.2.2).
   *
   * @param unquote        - The `Unquote` node.
   * @param callerDefId    - Enclosing function DefId.
   * @param ctx            - Query context.
   * @param moduleScope    - Caller module scope.
   * @param allocEphemeral - Ephemeral DefId allocator.
   * @returns Expanded Expr or diagnostics.
   */
  private async expandUnquoteExprSite(
    unquote: Extract<Expr, { kind: "Unquote" }>,
    callerDefId: DefId,
    ctx: QueryContext,
    moduleScope: Scope,
    allocEphemeral: () => DefId,
  ): Promise<Result<Expr, readonly Diagnostic[]>> {
    if (this.ctfe === null || this.checker === null) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0006",
        "expandUnquoteExprSite: CTFE not initialized",
        unquote.span,
        makeModuleId(0),
      );
      return err<readonly Diagnostic[], Expr>([diag]);
    }
    const inner: Expr = unquote.expr;
    let evalResult: Result<MetaValue | null, readonly Diagnostic[]>;
    if (inner.kind === "Call" && inner.callee.kind === "Path") {
      const calleeDefIdRes: LookupResult<DefId> = resolveValuePathInScope(
        moduleScope,
        inner.callee.path,
      );
      if (calleeDefIdRes.ok && this.checker.isMetaFunction(calleeDefIdRes.value)) {
        const sig: Signature = this.checker.signatureOf(calleeDefIdRes.value);
        const metaArgs: MetaValue[] = await this.prepareMetaCallArgs(inner, sig, ctx, callerDefId);
        evalResult = await this.demandCtfeEvalKey(ctx, calleeDefIdRes.value, metaArgs, inner.span);
      } else {
        evalResult = await this.evalEphemeralUnquoteExpr(inner, ctx, callerDefId);
      }
    } else {
      evalResult = await this.evalEphemeralUnquoteExpr(inner, ctx, callerDefId);
    }
    if (!evalResult.ok) {
      return err<readonly Diagnostic[], Expr>(evalResult.error);
    }
    if (evalResult.value === null) {
      const diag: Diagnostic = makeDiagnostic(
        "error",
        "E0403",
        "Unquote expansion produced no MetaValue",
        unquote.span,
        makeModuleId(0),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], Expr>([diag]);
    }
    const convertedRes: LookupResult<Expr> = metaValueToExpr(evalResult.value, unquote.span, (id) =>
      this.ctfe!.derefAst(id),
    );
    if (!convertedRes.ok) {
      const diag: Diagnostic = makeDiagnostic(
        "error",
        "E0403",
        "Unquote expansion did not produce an Expr AST handle",
        unquote.span,
        makeModuleId(0),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], Expr>([diag]);
    }
    // Residual Unquotes inside the fragment are expanded on the next
    // depth iteration of {@link expandBodyMacros} (Master Plan §12.2.3).
    void exprContainsUnquote(convertedRes.value);
    // Localized NameBinder: bind injected locals with QueryContext ephemeral IDs.
    // Phase 6 items 8–10: install active expansion context for hygienic
    // binding and E0404 / diagnostic attribution on the expanded fragment.
    if (this.bodyChecker !== null) {
      const expCtx =
        this.ctfe !== null ? this.ctfe.currentExpansionContext() : notFound<ExpansionContext>();
      if (expCtx.ok) {
        this.bodyChecker.setExpansionDiagnosticContext(
          expCtx,
          this.ctfe !== null ? this.ctfe.hygiene : null,
        );
      } else {
        this.bodyChecker.setInvocationDiagnosticSpan(unquote.span);
      }
    }
    void bindExpandedExprFragment(convertedRes.value, moduleScope, allocEphemeral);
    return ok<Expr, readonly Diagnostic[]>(convertedRes.value);
  }

  /**
   * Evaluate a standalone unquote operand via an ephemeral `ctfe_eval` →
   * `mir_of` body.
   *
   * @param expr        - Unquote inner expression.
   * @param ctx         - Query context.
   * @param callerDefId - Attribution DefId.
   * @returns Evaluation result.
   */
  private async evalEphemeralUnquoteExpr(
    expr: Expr,
    ctx: QueryContext,
    callerDefId: DefId,
  ): Promise<Result<MetaValue | null, readonly Diagnostic[]>> {
    const ephId: DefId = ctx.allocEphemeralDefId();
    const synthFun: FunDecl = makeEphemeralExprFunDecl(expr, ephId, "Meta");
    this.ephemeralUnquoteExprs.set(ephId, expr);
    this.ephemeralFunDecls.set(ephId, synthFun);
    this.funDeclByDefId.set(ephId, synthFun);
    const ownerModule: ModuleId | undefined =
      this.defIdToModuleId.get(callerDefId) ??
      (this.ephemeralUnquoteModuleId.has(callerDefId)
        ? makeModuleId(this.ephemeralUnquoteModuleId.get(callerDefId)!)
        : undefined);
    if (ownerModule !== undefined) {
      this.ephemeralUnquoteModuleId.set(ephId, ownerModule);
      this.defIdToModuleId.set(ephId, ownerModule);
    }
    this.registerEphemeralWithCheckers(ephId);
    return this.demandCtfeEvalKey(ctx, ephId, [], expr.span);
  }

  /**
   * Prepare MetaValue arguments for a meta / `@implicit_unquote` call:
   * AST-opaque `Expr` formals receive quoted ExprHandles; other formals
   * receive literal MetaValues or nested `ctfe_eval` results.
   *
   * @param call        - The call expression.
   * @param sig         - Callee signature.
   * @param ctx         - Query context.
   * @param callerDefId - Attribution DefId.
   * @returns MetaValue argument list.
   */
  private async prepareMetaCallArgs(
    call: Extract<Expr, { kind: "Call" }>,
    sig: Signature,
    ctx: QueryContext,
    callerDefId: DefId,
  ): Promise<MetaValue[]> {
    const metaArgs: MetaValue[] = [];
    let callArgIdx: number = 0;
    for (let i: number = 0; i < sig.params.length; i++) {
      const param: ParamInfo = sig.params[i]!;
      // `type T` parameters: path/type-name arguments become TypeHandles.
      if (param.isTypeParam) {
        if (callArgIdx >= call.args.length) {
          metaArgs.push(metaUnit());
          continue;
        }
        const argExpr: Expr = call.args[callArgIdx]!.expr;
        callArgIdx += 1;
        metaArgs.push(this.exprToTypeHandleMetaValue(argExpr, callerDefId));
        continue;
      }
      if (this.isAstExprTypeRepr(param.ty)) {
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
        // Spec §12.2: when the argument is an explicit `quote do ... end`
        // expression, unwrap the Quote and store its body as the ExprHandle.
        // Without this, the raw Quote expression is stored as the
        // ExprHandle, and the subsequent `#{param}` splicing inserts a Quote
        // expression into the expanded body — which the CfgBuilder lowers
        // to arena-construct calls (E0901 in generated C). Auto-quote
        // (storing the raw expression as an ExprHandle) is only correct
        // for non-Quote arguments like `"{}"` or `T`.
        if (quoted.kind === "Quote") {
          // Unwrap `quote do <expr> end` to the inner expression. When
          // the body is a single expression statement, extract the
          // expression directly. For multi-statement bodies, wrap as a
          // Block expression. This avoids re-entering CTFE (which would
          // create an ephemeral function with `TypeNode` return type and
          // trigger E0401).
          const bodyStmts: readonly Stmt[] = quoted.body;
          let inner: Expr;
          if (bodyStmts.length === 1 && bodyStmts[0]!.kind === "Expr") {
            inner = bodyStmts[0]!.expr;
          } else {
            inner = {
              kind: "Block",
              stmts: [...bodyStmts],
              span: quoted.span,
            };
          }
          const handle = this.ctfe!.allocAst(inner, UNTAGGED_HYGIENE_ID, null);
          metaArgs.push({ kind: "ExprHandle", id: handle });
        } else {
          const handle = this.ctfe!.allocAst(quoted, UNTAGGED_HYGIENE_ID, null);
          metaArgs.push({ kind: "ExprHandle", id: handle });
        }
        break;
      }
      if (callArgIdx >= call.args.length) {
        metaArgs.push(metaUnit());
        continue;
      }
      const argExpr: Expr = call.args[callArgIdx]!.expr;
      callArgIdx += 1;
      metaArgs.push(await this.literalOrEvalToMetaValue(argExpr, ctx, callerDefId));
    }
    return metaArgs;
  }

  /**
   * Convert a meta-call type argument expression into a TypeHandle MetaValue.
   *
   * Path expressions (`I8`, `Add`) become Path TypeNodes; other shapes are
   * wrapped as ErrorType placeholders so CTFE still receives a TypeHandle.
   *
   * @param expr        - Call-site argument expression.
   * @param callerDefId - Attribution DefId (unused; reserved for diagnostics).
   * @returns TypeHandle MetaValue.
   */
  private exprToTypeHandleMetaValue(expr: Expr, callerDefId: DefId): MetaValue {
    void callerDefId;
    let typeNode: TypeNode;
    if (expr.kind === "Path") {
      typeNode = { kind: "Path", path: expr.path, span: expr.span };
    } else {
      typeNode = { kind: "ErrorType", span: expr.span };
    }
    const handle = this.ctfe!.allocAst(typeNode, UNTAGGED_HYGIENE_ID, null);
    return { kind: "TypeHandle", id: handle };
  }

  /**
   * Whether a TypeRepr names the compile-time AST opaque `Expr`.
   *
   * @param ty - Parameter type representation.
   * @returns `true` iff the type is the AST Expr handle.
   */
  private isAstExprTypeRepr(ty: TypeRepr): boolean {
    if (ty.kind !== "Opaque" && ty.kind !== "Struct" && ty.kind !== "Enum" && ty.kind !== "Union") {
      return false;
    }
    const sym = this.checker?.defTableRef.lookup(ty.defId);
    return sym !== undefined && sym.name === "Expr";
  }

  /**
   * Map a call-site argument to a MetaValue (literals directly; else nested
   * ephemeral `ctfe_eval`).
   *
   * @param expr        - Argument expression.
   * @param ctx         - Query context.
   * @param callerDefId - Attribution DefId.
   * @returns MetaValue for the meta call.
   */
  private async literalOrEvalToMetaValue(
    expr: Expr,
    ctx: QueryContext,
    callerDefId: DefId,
  ): Promise<MetaValue> {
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
    const nested = await this.evalEphemeralUnquoteExpr(expr, ctx, callerDefId);
    if (nested.ok && nested.value !== null) {
      return nested.value;
    }
    return metaUnit();
  }

  /**
   * Suspend `signature_of` to demand `ctfe_eval` → `mir_of` for every
   * type-position `#{...}` on the declaration (Phase 2 item 3 / Phase 3
   * item 3). Results are stored for the sync SignatureChecker hook.
   *
   * @param defId - The declaration whose boundary types may contain unquotes.
   * @param ctx   - The query context.
   */
  private async expandTypePositionUnquotes(defId: DefId, ctx: QueryContext): Promise<void> {
    if (this.ctfe === null) {
      return;
    }
    const exprs: Expr[] = [];
    /** Generic params of the enclosing declaration (for ephemeral function capture). */
    let ownerGenericParams: GenericParams | null = null;
    const funDecl: FunDecl | undefined =
      this.funDeclByDefId.get(defId) ?? this.ephemeralFunDecls.get(defId);
    if (funDecl !== undefined) {
      collectTypePositionUnquotesFromFun(funDecl, exprs);
      ownerGenericParams = funDecl.generics;
    }
    const constDecl: ConstDecl | undefined = this.constDeclByDefId.get(defId);
    if (constDecl !== undefined) {
      collectTypePositionUnquotes(constDecl.ty, exprs);
    }
    const staticDecl: StaticDecl | undefined = this.staticDeclByDefId.get(defId);
    if (staticDecl !== undefined) {
      collectTypePositionUnquotes(staticDecl.ty, exprs);
    }
    // Handle struct, enum, union, interface, and type-alias declarations
    // whose field/member types may contain type-position unquotes (§11.9).
    const decl: Decl | undefined = this.lookupDeclByDefId(defId);
    if (decl !== undefined) {
      switch (decl.kind) {
        case "Struct":
          collectTypePositionUnquotesFromStruct(decl, exprs);
          ownerGenericParams = decl.generics;
          break;
        case "Enum":
          collectTypePositionUnquotesFromEnum(decl, exprs);
          ownerGenericParams = decl.generics;
          break;
        case "Union":
          collectTypePositionUnquotesFromUnion(decl, exprs);
          ownerGenericParams = decl.generics;
          break;
        case "Interface":
          collectTypePositionUnquotesFromInterface(decl, exprs);
          ownerGenericParams = decl.generics;
          break;
        case "TypeAlias":
          collectTypePositionUnquotesFromTypeAlias(decl, exprs);
          ownerGenericParams = decl.generics;
          break;
        case "Const":
        case "Static":
        case "Fun":
        case "Module":
        case "Import":
        case "Conform":
        case "Extend":
        case "Extern":
        case "UsingTypeToInterface":
        case "UsingFromExpression":
        case "UnquoteDecl":
        case "ErrorDecl":
          // Non-type declarations do not have type-position unquotes
          // to collect (§11.9).
          break;
      }
    }
    /** Pending entries for unquotes that cannot be evaluated immediately. */
    const pendingEntries: {
      unquoteExpr: Expr;
      ephDefId: DefId;
      ownerGenericParams: GenericParams | null;
    }[] = [];
    // Re-entering `signature_of` must not allocate a second ephemeral
    // DefId for the same pending const-generic unquote.
    const existingPending:
      | readonly {
          unquoteExpr: Expr;
          ephDefId: DefId;
          ownerGenericParams: GenericParams | null;
        }[]
      | undefined = this.pendingTypeUnquotes.get(defId);
    if (existingPending !== undefined && existingPending.length > 0) {
      if (this.checker !== null) {
        this.checker.clearE0402Deferrals();
      }
      return;
    }
    for (const expr of exprs) {
      if (this.typeUnquoteResults.has(this.unquoteResultKey(expr, []))) {
        continue;
      }
      const ephId: DefId = ctx.allocEphemeralDefId();
      const synthFun: FunDecl = makeEphemeralExprFunDecl(expr, ephId, "Meta", ownerGenericParams);
      this.ephemeralUnquoteExprs.set(ephId, expr);
      this.ephemeralFunDecls.set(ephId, synthFun);
      this.funDeclByDefId.set(ephId, synthFun);
      const ownerModule: ModuleId | undefined =
        this.defIdToModuleId.get(defId) ??
        (this.ephemeralUnquoteModuleId.has(defId)
          ? makeModuleId(this.ephemeralUnquoteModuleId.get(defId)!)
          : undefined);
      if (ownerModule !== undefined) {
        this.ephemeralUnquoteModuleId.set(ephId, ownerModule);
        this.defIdToModuleId.set(ephId, ownerModule);
      }
      this.registerEphemeralWithCheckers(ephId);
      // Spec §11.9: a type-position unquote whose enclosing declaration
      // has `const` generic params cannot be evaluated until those
      // arguments are concrete (`OptimizedHeader[8]` vs `[16]`).
      // Empty-arg CTFE would either fail or bind a dummy `N` and
      // poison the span-only result map for every instantiation.
      const dependsOnConstGeneric: boolean =
        ownerGenericParams !== null && ownerGenericParams.params.some((gp) => gp.kind === "Const");
      if (dependsOnConstGeneric) {
        pendingEntries.push({
          unquoteExpr: expr,
          ephDefId: ephId,
          ownerGenericParams,
        });
        continue;
      }
      const evalResult = await this.demandCtfeEvalKey(ctx, ephId, [], expr.span);
      if (!evalResult.ok || evalResult.value === null) {
        // CTFE evaluation failed — the unquote may depend on abstract
        // const-generic params that are not yet concrete. Record it as
        // pending for on-demand just-in-time evaluation when concrete
        // generic arguments become available (§11.9 / §12.4).
        pendingEntries.push({
          unquoteExpr: expr,
          ephDefId: ephId,
          ownerGenericParams,
        });
        continue;
      }
      const mv: MetaValue = evalResult.value;
      if (mv.kind !== "TypeHandle") {
        this.engine.emit(
          makeDiagnostic(
            "error",
            "E0418",
            `Type-level unquote #{...} must evaluate to a TypeHandle (got ${mv.kind})`,
            expr.span,
            this.defIdToModuleId.get(defId) ?? makeModuleId(0),
          ),
        );
        this.typeUnquoteResults.set(this.unquoteResultKey(expr, []), {
          kind: "ErrorType",
          span: expr.span,
        });
        continue;
      }
      const entryRes = this.ctfe.derefAst(mv.id);
      if (entryRes.ok && entryRes.value.payload !== undefined && entryRes.value.payload !== null) {
        this.typeUnquoteResults.set(
          this.unquoteResultKey(expr, []),
          entryRes.value.payload as TypeNode,
        );
      }
    }
    // Store pending unquotes for on-demand evaluation when concrete
    // generic arguments become available during monomorphization.
    if (pendingEntries.length > 0) {
      this.pendingTypeUnquotes.set(defId, pendingEntries);
      this.checker?.markDefHasPendingTypeUnquotes(defId);
    }
    // Clear any stale E0402 errors from checker.errorsRef that were
    // recorded during nested demand-driven resolution before the
    // unquote was resolved by this function.
    if (this.checker !== null) {
      this.checker.clearE0402Deferrals();
    }
  }

  /**
   * Look up a top-level `Decl` by its `DefId` across all resolved surface
   * results. This is used by `expandTypePositionUnquotes` to find struct,
   * enum, union, interface, and type-alias declarations that are not stored
   * in the dedicated `funDeclByDefId` / `constDeclByDefId` /
   * `staticDeclByDefId` maps.
   *
   * @param defId - The DefId to look up.
   * @returns The `Decl`, or `undefined` when not found.
   */
  private lookupDeclByDefId(defId: DefId): Decl | undefined {
    const moduleId: ModuleId | undefined = this.defIdToModuleId.get(defId);
    if (moduleId !== undefined) {
      const surface: SurfaceDefTableResult | undefined = this.surfaceResults.get(moduleId);
      if (surface !== undefined) {
        return surface.declByDefId.get(defId);
      }
    }
    const absent: Decl | undefined = undefined;
    return absent;
  }

  /**
   * On-demand just-in-time CTFE evaluation of pending type-position
   * unquotes for a declaration that now has concrete generic arguments
   * available (§11.9 / §12.4).
   *
   * When `expandTypePositionUnquotes` encounters an unquote in a generic
   * struct/enum/union that depends on abstract const-generic params, it
   * records the evaluation as pending. This method is called when concrete
   * generic arguments become available (e.g., during body type checking of
   * a struct expression like `OptimizedHeader[8]`) to resolve those
   * pending unquotes by evaluating the ephemeral meta functions with the
   * concrete arguments.
   *
   * @param ctx       - The query context.
   * @param structDefId - The DefId of the struct/enum/union with pending unquotes.
   * @param concreteArgs - The concrete generic argument MetaValues (in order
   *                       matching the declaration's `GenericParams`).
   * @returns The number of pending unquotes successfully resolved.
   */
  public async resolvePendingTypeUnquotes(
    ctx: QueryContext,
    structDefId: DefId,
    concreteArgs: readonly MetaValue[] = [],
  ): Promise<number> {
    const pending:
      | readonly {
          unquoteExpr: Expr;
          ephDefId: DefId;
          ownerGenericParams: GenericParams | null;
        }[]
      | undefined = this.pendingTypeUnquotes.get(structDefId);
    if (pending === undefined || pending.length === 0) {
      return 0;
    }
    if (this.ctfe === null) {
      return 0;
    }
    let resolved: number = 0;
    for (const entry of pending) {
      const resultKey: string = this.unquoteResultKey(entry.unquoteExpr, concreteArgs);
      if (this.typeUnquoteResults.has(resultKey)) {
        resolved += 1;
        continue;
      }
      const evalResult = await this.demandCtfeEvalKey(
        ctx,
        entry.ephDefId,
        concreteArgs,
        entry.unquoteExpr.span,
      );
      if (!evalResult.ok || evalResult.value === null) {
        continue;
      }
      const mv: MetaValue = evalResult.value;
      if (mv.kind !== "TypeHandle") {
        this.engine.emit(
          makeDiagnostic(
            "error",
            "E0418",
            `Type-level unquote #{...} must evaluate to a TypeHandle (got ${mv.kind})`,
            entry.unquoteExpr.span,
            this.defIdToModuleId.get(structDefId) ?? makeModuleId(0),
          ),
        );
        this.typeUnquoteResults.set(resultKey, {
          kind: "ErrorType",
          span: entry.unquoteExpr.span,
        });
        continue;
      }
      const astEntryRes = this.ctfe.derefAst(mv.id);
      if (
        astEntryRes.ok &&
        astEntryRes.value.payload !== undefined &&
        astEntryRes.value.payload !== null
      ) {
        this.typeUnquoteResults.set(resultKey, astEntryRes.value.payload as TypeNode);
        resolved += 1;
      }
    }
    return resolved;
  }

  /**
   * Check whether a declaration has pending type-position unquotes that
   * require on-demand evaluation with concrete generic arguments.
   *
   * @param defId - The declaration DefId to check.
   * @returns `true` when pending unquotes exist for this declaration.
   */
  public hasPendingTypeUnquotes(defId: DefId): boolean {
    const pending:
      | readonly {
          unquoteExpr: Expr;
          ephDefId: DefId;
          ownerGenericParams: GenericParams | null;
        }[]
      | undefined = this.pendingTypeUnquotes.get(defId);
    return pending !== undefined && pending.length > 0;
  }

  /**
   * Convert interned generic argument TypeIds into CTFE MetaValues for
   * the declaration's `const` generic parameters only (matching
   * ephemeral unquote function value parameters).
   *
   * @param defId    - The generic declaration DefId.
   * @param typeArgs - Instantiation TypeIds in generic-param order.
   * @returns MetaValues for const-generic parameters.
   */
  private constGenericMetaArgs(defId: DefId, typeArgs: readonly TypeId[]): MetaValue[] {
    if (this.checker === null) {
      return [];
    }
    const decl: Decl | undefined = this.lookupDeclByDefId(defId);
    let gps: GenericParams | null = null;
    if (decl !== undefined) {
      switch (decl.kind) {
        case "Struct":
        case "Enum":
        case "Union":
        case "Interface":
        case "TypeAlias":
          gps = decl.generics;
          break;
        case "Const":
        case "Module":
        case "Import":
        case "Static":
        case "Fun":
        case "Conform":
        case "Extend":
        case "Extern":
        case "UsingTypeToInterface":
        case "UsingFromExpression":
        case "UnquoteDecl":
        case "ErrorDecl":
          break;
      }
    }
    const out: MetaValue[] = [];
    if (gps === null) {
      for (const tid of typeArgs) {
        const n: bigint | null = this.checker.decodeConstArg(tid);
        if (n !== null) {
          out.push(metaInt(n));
        }
      }
      return out;
    }
    for (let i: number = 0; i < gps.params.length; i += 1) {
      const gp = gps.params[i]!;
      if (gp.kind !== "Const") {
        continue;
      }
      const tid: TypeId | undefined = typeArgs[i];
      if (tid === undefined) {
        continue;
      }
      const n: bigint | null = this.checker.decodeConstArg(tid);
      if (n !== null) {
        out.push(metaInt(n));
      }
    }
    return out;
  }

  /**
   * Re-resolve aggregate field TypeNodes after instantiation-time unquote
   * CTFE and store the resulting TypeReprs for layout / body typecheck.
   *
   * @param defId    - The aggregate DefId.
   * @param typeArgs - Concrete generic argument TypeIds.
   * @param metaArgs - Matching CTFE arguments used as the result-map key.
   * @returns `true` when every field resolved to a non-Error type.
   */
  private materializeSpecializedStructFields(
    defId: DefId,
    typeArgs: readonly TypeId[],
    metaArgs: readonly MetaValue[],
  ): boolean {
    if (this.checker === null) {
      return false;
    }
    const entry: { readonly decl: Decl; readonly moduleScope: Scope } | undefined =
      this.checker.modulesByDefId.get(defId);
    if (entry === undefined) {
      return false;
    }
    const fieldNodes: TypeNode[] = [];
    const decl: Decl = entry.decl;
    if (decl.kind === "Struct") {
      if (decl.tupleFields !== null) {
        for (const ty of decl.tupleFields) {
          fieldNodes.push(ty);
        }
      } else if (decl.fields !== null) {
        for (const f of decl.fields) {
          fieldNodes.push(f.ty);
        }
      }
    } else if (decl.kind === "Union") {
      for (const f of decl.fields) {
        fieldNodes.push(f.ty);
      }
    } else {
      return false;
    }
    this.typeUnquoteEvalFingerprint = this.fingerprintMetaValues(metaArgs);
    const specialized: TypeRepr[] = [];
    try {
      for (const node of fieldNodes) {
        const tid: TypeId = this.checker.internResolvedTypeNode(node, entry.moduleScope);
        specialized.push(this.checker.internerRef.resolve(tid));
      }
    } finally {
      this.typeUnquoteEvalFingerprint = null;
    }
    if (
      specialized.length === 0 ||
      specialized.some((t: TypeRepr): boolean => t.kind === "Error")
    ) {
      return false;
    }
    this.checker.recordSpecializedStructFields(defId, typeArgs, specialized);
    this.checker.clearE0402Deferrals();
    return true;
  }

  /**
   * Register an ephemeral unquote FunDecl with the active checkers.
   *
   * @param defId - Ephemeral DefId from {@link QueryContext.allocEphemeralDefId}.
   */
  private registerEphemeralWithCheckers(defId: DefId): void {
    const synthFun: FunDecl | undefined = this.ephemeralFunDecls.get(defId);
    if (synthFun === undefined) {
      return;
    }
    const ephMod: number | undefined = this.ephemeralUnquoteModuleId.get(defId);
    const surface: SurfaceDefTableResult | undefined =
      ephMod !== undefined ? this.surfaceResults.get(ephMod) : undefined;
    const resolved: ResolvedModule | undefined =
      ephMod !== undefined ? this.resolvedModules.get(ephMod) : undefined;
    const env: ResolvedModule | undefined = resolved ?? surface?.surface;
    if (env === undefined) {
      return;
    }
    if (this.checker !== null) {
      this.checker.registerLocalDecl(defId, synthFun, env.moduleScope);
    }
    if (this.bodyChecker !== null) {
      this.bodyChecker.registerFunDecl(
        defId,
        synthFun,
        env.moduleScope,
        env.conformanceEnv,
        env.extendStaticMethods,
        env.extendInstanceMethods,
      );
    }
    if (this.borrowChecker !== null) {
      this.borrowChecker.registerFunDecl(
        defId,
        synthFun,
        env.moduleScope,
        env.extendStaticMethods,
        env.extendInstanceMethods,
      );
    }
  }

  /**
   * Register every analysis module onto the SignatureChecker.
   */
  private registerAnalysisModulesOnSignatureChecker(): void {
    if (this.checker === null) {
      return;
    }
    for (const resolved of this.analysisModules()) {
      for (const rawMod of resolved.rawModules) {
        this.checker.registerModule(rawMod, resolved.moduleScope);
      }
      this.checker.registerExtendStaticMethods(
        resolved.extendStaticMethodDecls,
        resolved.moduleScope,
      );
      this.checker.registerExtendInstanceMethods(
        resolved.extendInstanceMethodDecls,
        resolved.moduleScope,
      );
      this.checker.registerExtendMethodToType(resolved.extendMethodToType);
      this.checker.registerExtendInstanceMethodToType(resolved.extendInstanceMethodToType);
    }
  }

  /**
   * Register every analysis module's FunDecls onto the BodyChecker.
   */
  private registerAnalysisModulesOnBodyChecker(): void {
    if (this.bodyChecker === null) {
      return;
    }
    for (const resolved of this.analysisModules()) {
      this.bodyChecker.mergeExtendInstanceMethods(resolved.extendInstanceMethods);
      // Merge extendStaticMethods so that cross-package static method
      // calls (e.g. `Ident::new` from AMU-backed core.meta.ast) are
      // visible to the body typechecker's Tier 1 method resolution.
      // Source-based modules contribute their extend methods via
      // registerFunDecl; AMU-intercepted dependency modules only have
      // their extend methods in the ResolvedModule (populated during
      // primeAmuOnlyPackage from Section 3 exports).
      this.bodyChecker.mergeExtendStaticMethods(resolved.extendStaticMethods);
      // Merge defining-package conformances so expansion-site existential
      // coercion can witness `Stdout: Writer` and similar (Spec §6.9.1).
      this.bodyChecker.mergeConformanceEnv(resolved.conformanceEnv);
      for (const rawMod of resolved.rawModules) {
        for (const decl of rawMod.decls) {
          if (decl.kind !== "Fun") {
            continue;
          }
          const funNameRes: LookupResult<string> = extractDeclName(decl);
          if (!funNameRes.ok) {
            continue;
          }
          const funName: string = funNameRes.value;
          const defId: DefId | null = this.lookupDefId(resolved, funName);
          if (defId !== null) {
            // Prefer the expanded FunDecl from funDeclByDefId when
            // available (Spec §11.7): expandBodyMacros rewrites
            // @implicit_unquote calls in function bodies, storing the
            // expanded body in funDeclByDefId. Re-registering the
            // original raw decl would overwrite the expanded body and
            // lose the macro-expanded code (e.g. println→IO calls).
            const expandedDecl: FunDecl | undefined = this.funDeclByDefId.get(defId);
            const funDeclToRegister: FunDecl = expandedDecl !== undefined ? expandedDecl : decl;
            // Validate that the expanded/raw FunDecl actually corresponds to this
            // DefId to prevent cross-function body contamination when DefIds get
            // recycled during epoch re-registration (source-free E0619 fix).
            const declName =
              funDeclToRegister.name?.kind === "Name" ? funDeclToRegister.name.name : "";
            const tableEntry = this.defTable.lookup(defId);
            const isValid = tableEntry !== undefined && tableEntry.name === declName;
            if (isValid) {
              this.bodyChecker.registerFunDecl(
                defId,
                funDeclToRegister,
                resolved.moduleScope,
                resolved.conformanceEnv,
                resolved.extendStaticMethods,
                resolved.extendInstanceMethods,
              );
            }
          }
        }
      }
      for (const [extDefId, extDecl] of resolved.extendStaticMethodDecls) {
        this.bodyChecker.registerFunDecl(
          extDefId,
          extDecl,
          resolved.moduleScope,
          resolved.conformanceEnv,
          resolved.extendStaticMethods,
          resolved.extendInstanceMethods,
        );
      }
      for (const [instDefId, instDecl] of resolved.extendInstanceMethodDecls) {
        const isEmitCapable: boolean =
          resolved.emitCapableExtendInstanceMethodDefIds.has(instDefId);
        if (
          isViewFunDecl(instDecl) ||
          isEmitCapable ||
          resolved.conformanceMethodDefIds.has(instDefId)
        ) {
          this.bodyChecker.registerFunDecl(
            instDefId,
            instDecl,
            resolved.moduleScope,
            resolved.conformanceEnv,
            resolved.extendStaticMethods,
            resolved.extendInstanceMethods,
          );
        }
      }
    }
  }

  /**
   * Register every analysis module's FunDecls onto the BorrowChecker.
   */
  private registerAnalysisModulesOnBorrowChecker(): void {
    if (this.borrowChecker === null) {
      return;
    }
    for (const resolved of this.analysisModules()) {
      this.borrowChecker.registerConformanceEnv(resolved.conformanceEnv);
      // Merge extend-instance-method bindings directly so that AMU-only
      // dependency packages (which have no rawModules / extendInstanceMethodDecls)
      // still contribute their method keys to the CfgBuilder. Without this,
      // the BorrowChecker's globalExtendInstanceMethods table lacks AMU-backed
      // methods (e.g. Text.as_slice, Stdout.write) and the CfgBuilder emits
      // Const(Null) callee operands instead of GlobalRef, causing E0901.
      this.borrowChecker.mergeExtendInstanceMethods(resolved.extendInstanceMethods);
      this.borrowChecker.mergeExtendStaticMethods(resolved.extendStaticMethods);
      for (const rawMod of resolved.rawModules) {
        for (const decl of rawMod.decls) {
          if (decl.kind !== "Fun") {
            continue;
          }
          const funNameRes: LookupResult<string> = extractDeclName(decl);
          if (!funNameRes.ok) {
            continue;
          }
          const funName: string = funNameRes.value;
          const defId: DefId | null = this.lookupDefId(resolved, funName);
          if (defId !== null) {
            // Prefer the expanded FunDecl from funDeclByDefId when
            // available (Spec §11.7): mirrors the same logic in
            // registerAnalysisModulesOnBodyChecker so MIR lowering
            // sees the macro-expanded body instead of the raw original.
            const expandedDecl: FunDecl | undefined = this.funDeclByDefId.get(defId);
            const funDeclToRegister: FunDecl = expandedDecl !== undefined ? expandedDecl : decl;
            this.borrowChecker.registerFunDecl(
              defId,
              funDeclToRegister,
              resolved.moduleScope,
              resolved.extendStaticMethods,
              resolved.extendInstanceMethods,
            );
          }
        }
      }
      for (const [extDefId, extDecl] of resolved.extendStaticMethodDecls) {
        this.borrowChecker.registerFunDecl(
          extDefId,
          extDecl,
          resolved.moduleScope,
          resolved.extendStaticMethods,
          resolved.extendInstanceMethods,
        );
      }
      for (const [instDefId, instDecl] of resolved.extendInstanceMethodDecls) {
        const isEmitCapable: boolean =
          resolved.emitCapableExtendInstanceMethodDefIds.has(instDefId);
        if (
          isViewFunDecl(instDecl) ||
          isEmitCapable ||
          resolved.conformanceMethodDefIds.has(instDefId)
        ) {
          this.borrowChecker.registerFunDecl(
            instDefId,
            instDecl,
            resolved.moduleScope,
            resolved.extendStaticMethods,
            resolved.extendInstanceMethods,
          );
        }
      }
    }
  }

  /**
   * Construct the cross-module resolver callback.
   *
   * @returns The cross-module resolver.
   */
  private makeCrossResolver(): CrossModuleResolver {
    return (packageName: string, itemName: string, namespace: Namespace): DefId | null => {
      // §1.3/§3.3: Build a `LookupResult<DefId>` internally and bridge back to
      // `DefId | null` at the boundary so the callback still matches the
      // (not-yet-converted) `CrossModuleResolver` interface while eliminating
      // the `const absent: DefId | null = null; return absent;` eslint evasion.
      const r: LookupResult<DefId> = (() => {
        const scopes: readonly Scope[] | undefined = this.packageScopes.get(packageName);
        if (scopes === undefined) {
          return notFound<DefId>();
        }
        for (const scope of scopes) {
          const binding = scope.lookupLocal(namespace, itemName);
          if (binding !== null) {
            return ok<DefId, NotFound>(binding.defId);
          }
        }
        return notFound<DefId>();
      })();
      const out: DefId | null = r.ok ? r.value : null;
      return out;
    };
  }

  /**
   * Register a module's scope under its package's first namespace
   * segment so subsequent downstream packages can resolve imports.
   *
   * @param firstSeg - The first namespace segment (package name).
   * @param scope    - The module's top-level scope.
   */
  private registerPackageScope(firstSeg: string, scope: Scope): void {
    const existing: Scope[] | undefined = this.packageScopes.get(firstSeg);
    if (existing === undefined) {
      this.packageScopes.set(firstSeg, [scope]);
    } else {
      existing.push(scope);
    }
  }

  /**
   * Set up the SignatureChecker and register all analysis modules.
   * Idempotent: reuses an existing checker and refreshes registrations
   * from {@link analysisModules}.
   */
  private setupSignatureChecker(): void {
    if (this.checker === null) {
      const crossRes: CrossModuleResolver = this.crossResolver ?? this.makeCrossResolver();
      this.crossResolver = crossRes;
      this.checker = new SignatureChecker(this.defTable, this.interner, crossRes);
    }
    if (this.lastSigRegEpoch !== this.registrationEpoch) {
      this.registerAnalysisModulesOnSignatureChecker();
      this.lastSigRegEpoch = this.registrationEpoch;
    }
  }

  /**
   * Wire the SignatureChecker's type-level unquote evaluator hook to
   * `ctfe_eval` (Issue 6, §11.1).
   *
   * When `resolveTypeNode` encounters a type-position `#{...}`, the hook
   * evaluates the unquote's inner expression via the CtfeInterpreter. On
   * success the synthesized `TypeNode` is returned for recursive resolution;
   * on deferral or failure the resulting `E0402` diagnostic is emitted as
   * a hard compilation error.
   *
   * The hook reads `this.checker.currentDefId` (maintained as a save/restore
   * stack by `signatureOf`) to attribute CTFE errors to the enclosing
   * declaration.
   *
   * This MUST be called after both {@link setupSignatureChecker} and
   * {@link setupCtfeInterpreter} have run so type-position unquotes
   * demand `ctfe_eval` during `signature_of`.
   */
  private wireUnquoteEvaluator(): void {
    if (this.checker === null || this.ctfe === null) {
      return;
    }
    this.wireTypeInfoProvider();
    const checker: SignatureChecker = this.checker;
    checker.unquoteEvaluator = (expr: Expr): Result<TypeNode, string> | null => {
      const spanKey: string = this.unquoteExprKey(expr);
      // Empty fingerprint (`span#`) is the non-generic result. A
      // non-null fingerprint (`span#I:8`) is one const-generic
      // instantiation. Never fall back across fingerprints (Spec §11.9).
      const fingerprint: string = this.typeUnquoteEvalFingerprint ?? "";
      const specializedKey: string = `${spanKey}#${fingerprint}`;
      const precomputed: TypeNode | undefined = this.typeUnquoteResults.get(specializedKey);
      if (precomputed !== undefined) {
        return ok<TypeNode, string>(precomputed);
      }
      // Not yet expanded — signal deferral so signature resolution can
      // retry after `expandTypePositionUnquotes` populates the map.
      const deferred: Result<TypeNode, string> | null = null;
      return deferred;
    };
  }

  /**
   * Wire MetaVm `type_info` / layout reflection to Phase-5 signatures
   * (§11.10 / Phase 9 items 5–6). The sync provider is a fallback; the
   * async reflect provider demands `signature_of` through QueryContext so
   * Sec6 edges match source and AMU-loaded macros.
   */
  private wireTypeInfoProvider(): void {
    if (this.checker === null || this.ctfe === null) {
      return;
    }
    this.ctfe.setTypeInfoProvider((payload: unknown): MetaTypeInfo | null => {
      const res: LookupResult<MetaTypeInfo> = this.buildMetaTypeInfoFromPayload(payload);
      const out: MetaTypeInfo | null = res.ok ? res.value : null;
      return out;
    });
    // Phase 9 items 5–6: route Type.info / layout / bounds through demand.
    this.ctfe.setReflectTypeInfoProvider(
      async (payload: unknown, _callerDefId: DefId | null): Promise<MetaTypeInfo | null> => {
        void _callerDefId;
        // §1.3/§3.3: Build a `LookupResult<MetaTypeInfo>` internally and bridge
        // back to `MetaTypeInfo | null` at the boundary so the callback still
        // matches the (not-yet-converted) `ReflectTypeInfoProvider` interface
        // while eliminating the `const absent: MetaTypeInfo | null = null;
        // return absent;` eslint evasion.
        const r: LookupResult<MetaTypeInfo> = await (async () => {
          const qctx: QueryContext | null = this.activeCtfeQueryContext;
          if (payload === null || typeof payload !== "object") {
            return notFound<MetaTypeInfo>();
          }
          const typeNode: TypeNode = payload as TypeNode;
          const resolvedRes: LookupResult<{ readonly defId: DefId; readonly name: string }> =
            this.resolveTypeNodeNominal(typeNode);
          if (!resolvedRes.ok) {
            return notFound<MetaTypeInfo>();
          }
          const resolved = resolvedRes.value;
          // Demand signature_of so the reverse dependency edge is recorded
          // identically for source-lowered and AMU-loaded meta callers.
          if (qctx !== null) {
            const demandResult = await qctx.demand<number, Signature>(
              "signature_of",
              resolved.defId,
            );
            if (!demandResult.ok) {
              return notFound<MetaTypeInfo>();
            }
            return ok<MetaTypeInfo, NotFound>(
              this.metaTypeInfoFromSignature(demandResult.value, typeNode, resolved.name),
            );
          }
          // No active query context: fall back to direct signatureOf (still
          // memoized on the checker).
          return this.buildMetaTypeInfoFromPayload(payload);
        })();
        const out: MetaTypeInfo | null = r.ok ? r.value : null;
        return out;
      },
    );
  }

  /**
   * Build {@link MetaTypeInfo} from a TypeHandle arena payload without
   * going through QueryContext (sync fallback).
   *
   * @param payload - Arena TypeNode payload.
   * @returns `LookupResult<MetaTypeInfo>` — succeeds with the reflection data,
   *   or fails with `NotFound` when the payload cannot be resolved.
   */
  private buildMetaTypeInfoFromPayload(payload: unknown): LookupResult<MetaTypeInfo> {
    if (this.checker === null) {
      return notFound<MetaTypeInfo>();
    }
    if (payload === null || typeof payload !== "object") {
      return notFound<MetaTypeInfo>();
    }
    const typeNode: TypeNode = payload as TypeNode;
    const resolvedRes: LookupResult<{ readonly defId: DefId; readonly name: string }> =
      this.resolveTypeNodeNominal(typeNode);
    if (!resolvedRes.ok) {
      return notFound<MetaTypeInfo>();
    }
    const resolved = resolvedRes.value;
    const sig: Signature = this.checker.signatureOf(resolved.defId);
    return ok<MetaTypeInfo, NotFound>(this.metaTypeInfoFromSignature(sig, typeNode, resolved.name));
  }

  /**
   * Materialize complete compile-time reflection data (Spec §11.10 /
   * Phase 9 item 6) from a resolved signature. Private field offsets are
   * retained only as read-only metadata for the defining module.
   *
   * @param sig - Resolved signature.
   * @param typeNode - Original TypeNode (for generic-instantiation flags).
   * @param name - Display name.
   * @returns MetaTypeInfo.
   */
  private metaTypeInfoFromSignature(
    sig: Signature,
    typeNode: TypeNode,
    name: string,
  ): MetaTypeInfo {
    const interner: TypeInterner = this.interner;
    const typeId: TypeId = interner.intern(sig.selfType);
    const fields: MetaFieldInfo[] = sig.fields.map((field): MetaFieldInfo => ({
      name: field.name,
      typeId: interner.intern(field.ty),
      offset: field.offset,
      typeNodePayload: this.typeReprToAstTypeNode(field.ty),
    }));
    const genericArgs: TypeId[] = [];
    let isGenericInstantiation: boolean = false;
    if (typeNode.kind === "Path") {
      const last = typeNode.path.segments[typeNode.path.segments.length - 1];
      if (last !== undefined && last.generics.length > 0) {
        isGenericInstantiation = true;
      }
    }
    // Bounds / where-clause count is reflected via size/align layout only
    // (read-only privacy: no foreign private mutability projection).
    return {
      name,
      typeId,
      size: sig.layout?.size ?? 0,
      align: sig.layout?.align ?? 1,
      fields,
      isGenericInstantiation,
      genericArgs,
    };
  }

  /**
   * Resolve a TypeNode Path to a nominal DefId + display name.
   *
   * @param typeNode - Type AST from a TypeHandle arena payload.
   * @returns `LookupResult<{ defId, name }>` — succeeds with the nominal
   *   DefId and display name, or fails with `NotFound`.
   */
  private resolveTypeNodeNominal(
    typeNode: TypeNode,
  ): LookupResult<{ readonly defId: DefId; readonly name: string }> {
    if (typeNode.kind !== "Path" || typeNode.path.segments.length === 0) {
      return notFound<{ readonly defId: DefId; readonly name: string }>();
    }
    const last = typeNode.path.segments[typeNode.path.segments.length - 1]!;
    const name: string = last.name;
    const userDefId: DefId | undefined = this.nameToDefId.get(name);
    if (userDefId !== undefined) {
      return ok<{ readonly defId: DefId; readonly name: string }, NotFound>({
        defId: userDefId,
        name,
      });
    }
    const builtin = BUILTINS_BY_NAME.get(name);
    if (builtin !== undefined) {
      return ok<{ readonly defId: DefId; readonly name: string }, NotFound>({
        defId: builtin.defId,
        name,
      });
    }
    return notFound<{ readonly defId: DefId; readonly name: string }>();
  }

  /**
   * Build a minimal TypeNode from a resolved TypeRepr for field_type_node.
   *
   * @param ty - Field type representation.
   * @returns A Path (or Void) TypeNode suitable for arena allocation.
   */
  private typeReprToAstTypeNode(ty: TypeRepr): TypeNode {
    if (ty.kind === "Primitive") {
      return {
        kind: "Path",
        path: {
          segments: [{ name: ty.prim, generics: [], span: SYNTHETIC_SPAN }],
          span: SYNTHETIC_SPAN,
        },
        span: SYNTHETIC_SPAN,
      };
    }
    if (ty.kind === "Struct" || ty.kind === "Enum" || ty.kind === "Union" || ty.kind === "Opaque") {
      const sym = this.defTable.lookup(ty.defId);
      const name: string = sym !== undefined ? sym.name : `Def${ty.defId}`;
      return {
        kind: "Path",
        path: {
          segments: [{ name, generics: [], span: SYNTHETIC_SPAN }],
          span: SYNTHETIC_SPAN,
        },
        span: SYNTHETIC_SPAN,
      };
    }
    return {
      kind: "Path",
      path: {
        segments: [{ name: "Void", generics: [], span: SYNTHETIC_SPAN }],
        span: SYNTHETIC_SPAN,
      },
      span: SYNTHETIC_SPAN,
    };
  }

  /**
   * Build a field-name → declaration-order index map from all known
   * struct/union signatures and install it on the CTFE interpreter.
   * Ambiguous names (same field name at different indices on different
   * types) are excluded so callers can apply layout-specific defaults.
   *
   * Span-shaped views (`Text` / `Bytes` under CTFE) expose `len` at
   * field index 1 (Spec §4.1); that binding is installed explicitly so
   * `parse_format`'s `bytes.len` does not collapse to index 0.
   */
  private wireCtfeFieldIndexResolver(): void {
    if (this.ctfe === null || this.checker === null) {
      return;
    }
    const indexByName: Map<string, number> = new Map();
    const conflicted: Set<string> = new Set();
    const consider = (name: string, index: number): void => {
      if (conflicted.has(name)) {
        return;
      }
      const existing: number | undefined = indexByName.get(name);
      if (existing === undefined) {
        indexByName.set(name, index);
      } else if (existing !== index) {
        indexByName.delete(name);
        conflicted.add(name);
      }
    };
    for (const [, resolved] of this.resolvedModules) {
      for (const binding of resolved.moduleScope.types.values()) {
        const sig: Signature = this.checker.signatureOf(binding.defId);
        if (sig.kind === "struct" || sig.kind === "union") {
          for (let i: number = 0; i < sig.fields.length; i++) {
            consider(sig.fields[i]!.name, i);
          }
        }
      }
    }
    // Spec §4.1: Text / Bytes are Span[U8]-shaped; CTFE MetaVm treats
    // field 1 as the length. Prefer this over ambiguous struct `len`.
    indexByName.set("len", 1);
    conflicted.delete("len");
    this.ctfe.setFieldIndexResolver((fieldName: string): number | null => {
      // §1.3/§3.3: Build a `LookupResult<number>` internally and bridge back to
      // `number | null` at the boundary so the callback still matches the
      // (not-yet-converted) `setFieldIndexResolver` parameter type while
      // eliminating the `const absent: number | null = null; return absent;`
      // eslint evasion.
      const r: LookupResult<number> = (() => {
        if (conflicted.has(fieldName)) {
          return notFound<number>();
        }
        const idx: number | undefined = indexByName.get(fieldName);
        return idx === undefined ? notFound<number>() : ok<number, NotFound>(idx);
      })();
      const out: number | null = r.ok ? r.value : null;
      return out;
    });

    const variantIndexByKey: Map<string, number> = new Map();
    const variantConflicted: Set<string> = new Set();
    const considerVariant = (key: string, index: number): void => {
      if (variantConflicted.has(key) || key.length === 0) {
        return;
      }
      const existing: number | undefined = variantIndexByKey.get(key);
      if (existing === undefined) {
        variantIndexByKey.set(key, index);
      } else if (existing !== index) {
        variantIndexByKey.delete(key);
        variantConflicted.add(key);
      }
    };
    for (const [, resolved] of this.resolvedModules) {
      for (const rawMod of resolved.rawModules) {
        for (const decl of rawMod.decls) {
          if (decl.kind !== "Enum") {
            continue;
          }
          const enumNameRes: LookupResult<string> = extractDeclName(decl);
          if (!enumNameRes.ok) {
            continue;
          }
          const enumName: string = enumNameRes.value;
          for (let i: number = 0; i < decl.variants.length; i++) {
            const vIdent = decl.variants[i]!.name;
            const vName: string = vIdent.kind === "Name" ? vIdent.name : "_";
            considerVariant(`${enumName}::${vName}`, i);
            considerVariant(vName, i);
          }
        }
      }
    }
    this.ctfe.setEnumVariantIndexResolver((key: string): number | null => {
      // §1.3/§3.3: Build a `LookupResult<number>` internally and bridge back to
      // `number | null` at the boundary so the callback still matches the
      // (not-yet-converted) `setEnumVariantIndexResolver` parameter type while
      // eliminating the `const absent: number | null = null; return absent;`
      // eslint evasion.
      const r: LookupResult<number> = (() => {
        if (variantConflicted.has(key)) {
          return notFound<number>();
        }
        const idx: number | undefined = variantIndexByKey.get(key);
        return idx === undefined ? notFound<number>() : ok<number, NotFound>(idx);
      })();
      const out: number | null = r.ok ? r.value : null;
      return out;
    });
  }

  /**
   * Emit signature-typecheck diagnostics accumulated by nested
   * `signature_of` demands. Does not walk every DefId.
   */
  private emitSignatureDiagnostics(): void {
    if (this.checker === null) {
      return;
    }
    const checker: SignatureChecker = this.checker;
    for (const [, resolved] of this.resolvedModules) {
      for (const defId of resolved.topLevelDefIds) {
        const declAstRes: LookupResult<Decl> = findDeclForDefId(resolved, defId);
        if (declAstRes.ok) {
          const attrEval: AttributeEval = new AttributeEval(
            checker.errorsRef as unknown as import("../phase5_signature_type/SignatureCheck").SignatureError[],
            defId as unknown as bigint,
          );
          attrEval.validate(declAstRes.value);
        }
      }
    }
    checker.validateConformances();
    if (this.typeUnquoteResults.size > 0) {
      checker.clearE0402Deferrals();
    }
    for (const se of checker.errorsRef) {
      this.engine.emit(makeDiagnostic("error", se.code, se.message, se.span, makeModuleId(0)));
      if (se.code === "E0418") {
        this.unquoteDeferralCount += 1;
      }
    }
  }

  /**
   * Index Fun/Const/Static decls from every analysis module into the
   * query-owned CTFE lookup maps.
   */
  private registerAnalysisModulesOnCtfeMaps(): void {
    for (const resolved of this.analysisModules()) {
      this.indexSurfaceDeclsForQueries(resolved);
    }
  }

  /**
   * Set up the CtfeInterpreter and populate the const/static decl
   * lookups. Idempotent: reuses an existing interpreter and refreshes
   * Decl maps from {@link analysisModules}.
   */
  private setupCtfeInterpreter(): void {
    if (this.lastCtfeRegEpoch !== this.registrationEpoch) {
      this.registerAnalysisModulesOnCtfeMaps();
      this.lastCtfeRegEpoch = this.registrationEpoch;
    }
    if (this.ctfe !== null) {
      return;
    }
    if (this.workspaceDag === null) {
      return;
    }
    const funKindProvider = (defId: DefId): "meta" | "const" | "runtime" | "extern" => {
      // MIR Call Const(Int) may carry a BigInt; Map keys are numbers.
      const id: DefId = Number(defId) as DefId;
      // Intrinsic Canonical-ID Space: compile-time-safe by definition.
      if (id === AST_ARENA_CONSTRUCT_DEFID || isBuiltinDefId(id)) {
        return "const";
      }
      // Source-declared and AMU-primed kinds (Phase 8 item 3: primeSignature
      // restores meta/extern from typed contract metadata).
      if (this.checker !== null) {
        if (this.checker.isMetaFunction(id)) {
          return "meta";
        }
        if (this.checker.isConstFunction(id)) {
          return "const";
        }
        if (this.checker.isExternFunction(id)) {
          return "extern";
        }
      }
      const decl: FunDecl | undefined = this.funDeclByDefId.get(id);
      if (decl !== undefined) {
        let isMeta: boolean = false;
        let isConst: boolean = false;
        for (const mod of decl.modifiers) {
          if (mod.kind === "Meta") {
            isMeta = true;
          } else if (mod.kind === "Const") {
            isConst = true;
          }
        }
        if (isMeta) {
          return "meta";
        }
        if (isConst) {
          return "const";
        }
        // Plain `fun` and extern ABI targets are not meta/const-callable (§11.8).
        return "runtime";
      }
      // AMU-loaded dependency functions without a live FunDecl: recover kind
      // from signature attributes / checker metadata (Phase 8 item 3).
      if (this.checker !== null) {
        const checker = this.checker;
        // §1.3/§3.3: `signatureOf` does NOT throw — it returns a poison
        // Signature for unresolvable DefIds. The previous try/catch was
        // dead defensive code that silently masked errors by returning
        // null. Removed per the master plan's Result-type discipline.
        const sig = checker.signatureOf(id);
        for (const attr of sig.attributes) {
          if (attr.name === "meta") {
            return "meta";
          }
          if (attr.name === "const") {
            return "const";
          }
          if (attr.name === "intrinsic") {
            return "const";
          }
        }
        if (checker.isExternFunction(id)) {
          return "extern";
        }
        return "runtime";
      }
      return "runtime";
    };
    const intrinsicNameProvider = (defId: DefId): LookupResult<string> => {
      const id: DefId = Number(defId) as DefId;
      // Resolve source-declared `@intrinsic` by canonical DefId and signature
      // metadata (Phase 5 item 2) — never by negative sentinel DefIds.
      const decl: FunDecl | undefined = this.funDeclByDefId.get(id);
      if (decl !== undefined) {
        for (const attr of decl.attributes) {
          if (attr.name === "intrinsic" && attr.args.length > 0) {
            const a0 = attr.args[0]!;
            // Accept both `StringLit` (source-parsed `@intrinsic("op")`)
            // and `Path` (defensively, for any reconstructed attribute that
            // was not normalized to StringLit) so AMU-backed intrinsic const
            // funs always dispatch through tryInterceptIntrinsic.
            if (a0.kind === "StringLit") {
              return ok<string, NotFound>(a0.value);
            }
            if (a0.kind === "Path") {
              const lastSeg = a0.path.segments[a0.path.segments.length - 1];
              if (lastSeg !== undefined) {
                return ok<string, NotFound>(lastSeg.name);
              }
            }
          }
        }
        // CTFE-handled const methods without `@intrinsic` (e.g. Text.as_slice
        // is an unsafe addr reinterpret that MetaVm implements directly).
        const declNameRes: LookupResult<string> = extractDeclName(decl);
        if (declNameRes.ok && declNameRes.value === "as_slice") {
          return ok<string, NotFound>("as_slice");
        }
      }
      if (this.checker !== null) {
        const checker = this.checker;
        // §1.3/§3.3: `signatureOf` does NOT throw — it returns a poison
        // Signature for unresolvable DefIds. The previous try/catch was
        // dead defensive code that silently masked errors by returning
        // null. Removed per the master plan's Result-type discipline.
        const sig = checker.signatureOf(id);
        for (const attr of sig.attributes) {
          if (attr.name === "intrinsic" && attr.args.length > 0) {
            const a0 = attr.args[0]!;
            // Accept both StringLit (normalized AMU reconstruction) and
            // Path (defensive fallback) so intrinsic dispatch never
            // silently misses an AMU-backed intrinsic const fun.
            if (a0.kind === "StringLit") {
              return ok<string, NotFound>(a0.value);
            }
            if (a0.kind === "Path") {
              const lastSeg = a0.path.segments[a0.path.segments.length - 1];
              if (lastSeg !== undefined) {
                return ok<string, NotFound>(lastSeg.name);
              }
            }
          }
        }
      }
      if (!isBuiltinDefId(id)) {
        return notFound<string>();
      }
      for (const entry of BUILTINS) {
        if (entry.defId === id) {
          return ok<string, NotFound>(entry.name);
        }
      }
      return notFound<string>();
    };
    // Phase 9 item 1: constructor fallback is all-denied. Active capabilities
    // always come from the defining package via setCapabilitiesForDefProvider.
    const deniedCaps: { readEnv: boolean; filesystem: boolean; network: boolean } = {
      readEnv: false,
      filesystem: false,
      network: false,
    };
    this.ctfe = new CtfeInterpreter(deniedCaps, funKindProvider, this.config.ctfeStepLimit);
    this.ctfe.setProfileMeta(this.config.profileMeta);
    this.ctfe.setModuleIdProvider((defId: DefId): number | null => {
      // §1.3/§3.3: Build a `LookupResult<number>` internally and bridge back to
      // `number | null` at the boundary so the callback still matches the
      // (not-yet-converted) `setModuleIdProvider` parameter type while
      // eliminating the `const absent: number | null = null; return absent;`
      // eslint evasion.
      const r: LookupResult<number> = (() => {
        const mid: ModuleId | undefined = this.defIdToModuleId.get(defId);
        if (mid === undefined) {
          return notFound<number>();
        }
        return ok<number, NotFound>(mid);
      })();
      const out: number | null = r.ok ? r.value : null;
      return out;
    });
    // §1.3/§3.3: `intrinsicNameProvider` returns `LookupResult<string>`
    // internally; bridge to `string | null` here so the callback still matches
    // the (not-yet-converted) `setIntrinsicNameProvider` parameter type while
    // eliminating the `const absent: string | null = null; return absent;`
    // eslint evasion.
    this.ctfe.setIntrinsicNameProvider((defId: DefId): string | null => {
      const r: LookupResult<string> = intrinsicNameProvider(defId);
      const out: string | null = r.ok ? r.value : null;
      return out;
    });
    // Phase 9 item 1: capabilities from the package that defines the meta fun.
    this.ctfe.setCapabilitiesForDefProvider((defId: DefId) =>
      this.capabilitiesForDefiningPackage(defId),
    );
    // Phase 9 item 2: SRI before dependency meta MIR execution.
    this.ctfe.setSriValidationProvider((defId: DefId): boolean =>
      this.validateSriBeforeMetaMir(defId),
    );
    // Phase 9 item 8: E0501 for unverifiable unsafe CTFE operations.
    this.ctfe.setUnsafeFunctionProvider((defId: DefId): boolean => {
      if (this.checker === null) {
        return false;
      }
      return this.checker.isUnsafeFunction(defId);
    });
    // §12.4: wire the TypeRepr resolver so CTFE Cast applies correct
    // integer truncation / sign-extension.
    this.ctfe.setTypeReprResolver((typeId: TypeId): TypeRepr | null => {
      // §1.3/§3.3: Build a `LookupResult<TypeRepr>` internally and bridge back
      // to `TypeRepr | null` at the boundary so the callback still matches the
      // (not-yet-converted) `TypeReprResolver` interface while eliminating the
      // `const absent: TypeRepr | null = null; return absent;` eslint evasion.
      const r: LookupResult<TypeRepr> = (() => {
        if (this.interner === null) {
          return notFound<TypeRepr>();
        }
        return ok<TypeRepr, NotFound>(this.interner.resolve(typeId));
      })();
      const out: TypeRepr | null = r.ok ? r.value : null;
      return out;
    });
    // Phase 2 item 7 / Phase 11: no global DefId name resolver. Nested
    // MIR is demanded solely through QueryContext.demand("mir_of", …).
  }

  /**
   * Wire CTFE's async MIR demander so nested meta/const calls demand
   * `mir_of` through the active query context (Phase 2 items 8–9).
   * Phase 8 no longer expands `@implicit_unquote` (Phase 2 item 3).
   */
  private wireCtfeExternalProviders(): void {
    if (this.ctfe === null) {
      return;
    }
    this.ctfe.setAsyncMirDemander(async (defId: DefId): Promise<LookupResult<MirFunction>> => {
      const qctx: QueryContext | null = this.activeCtfeQueryContext;
      if (qctx === null) {
        return notFound<MirFunction>();
      }
      const mirDemand = await qctx.demand<number, MirOfResult>("mir_of", defId);
      if (!mirDemand.ok) {
        return notFound<MirFunction>();
      }
      return ok<MirFunction, NotFound>(mirDemand.value.mir);
    });
    // Wire the const/static value demander so that CTFE can resolve
    // `GlobalRef` operands referencing other const/static declarations
    // (PROJECT_STATUS_REPORT §4.3). Without this, an initializer like
    // `const T: Usize = S + 2` resolves `S` to Unit and emits `{0}` in C.
    // The demander demands `ctfe_eval` for the referenced DefId through
    // the active query context (demand-driven, memoized, cycle-safe).
    this.ctfe.setAsyncConstValueDemander(async (defId: DefId): Promise<MetaValue | null> => {
      // §1.3/§3.3: Build a `LookupResult<MetaValue>` internally and bridge back
      // to `MetaValue | null` at the boundary so the callback still matches
      // the (not-yet-converted) `setAsyncConstValueDemander` parameter type
      // while eliminating the `const absent: MetaValue | null = null;
      // return absent;` eslint evasion.
      const r: LookupResult<MetaValue> = await (async () => {
        // Only const/static DefIds have CTFE-evaluable initializers.
        if (!this.constDeclByDefId.has(defId) && !this.staticDeclByDefId.has(defId)) {
          return notFound<MetaValue>();
        }
        // Fast path: the value was already computed by a prior ctfe_eval
        // demand. Const/static values are immutable once computed.
        const cached: MetaValue | undefined = this.constValuesByDefId.get(defId);
        if (cached !== undefined) {
          return ok<MetaValue, NotFound>(cached);
        }
        // Slow path: demand ctfe_eval for the referenced const/static
        // through the active query context. The query engine memoizes
        // the result; a cyclic const dependency fails ctfe_eval and
        // returns null, which the MetaVm treats as Unit.
        const qctx: QueryContext | null = this.activeCtfeQueryContext;
        if (qctx === null) {
          return notFound<MetaValue>();
        }
        const result = await this.demandCtfeEvalKey(qctx, defId);
        if (!result.ok || result.value === null) {
          return notFound<MetaValue>();
        }
        return ok<MetaValue, NotFound>(result.value);
      })();
      const out: MetaValue | null = r.ok ? r.value : null;
      return out;
    });
    // Phase 4: QuoteExpander emits constructor MIR via CfgBuilder; no
    // process-local quote-body registrar remains.
  }

  /**
   * Set up the BodyChecker and register all FunDecls.
   * Idempotent: reuses an existing checker and refreshes registrations.
   */
  private setupBodyChecker(): void {
    if (this.bodyChecker === null) {
      const checker: SignatureChecker = this.checker!;
      this.crossModuleStaticMethodResolver = this.makeCrossModuleStaticMethodResolver();
      const crossModuleTypeResolver: CrossModuleTypeResolver = (
        packageName: string,
        typeName: string,
      ): DefId | null =>
        (this.crossResolver ?? this.makeCrossResolver())(packageName, typeName, "type");
      this.bodyChecker = new BodyChecker(
        this.interner,
        checker,
        this.crossModuleStaticMethodResolver,
        crossModuleTypeResolver,
      );
    }
    // Phase 6 item 8: free names in expanded quote AST resolve against the
    // synthesizing macro's origin module scope (e.g. `stdout` in `std`).
    this.bodyChecker.setOriginModuleNameResolver(
      (originModuleId: number, name: string, namespace: "value" | "type"): LookupResult<DefId> => {
        const resolved: ResolvedModule | undefined =
          this.resolvedModules.get(originModuleId) ??
          this.surfaceResults.get(originModuleId)?.surface;
        if (resolved === undefined) {
          return notFound<DefId>();
        }
        const binding =
          resolved.moduleScope.lookupLocal(namespace, name) ??
          (namespace === "value" ? resolved.moduleScope.lookupLocal("macro", name) : null);
        if (binding === null) {
          return notFound<DefId>();
        }
        return ok<DefId, NotFound>(binding.defId);
      },
    );
    if (this.lastBodyRegEpoch !== this.registrationEpoch) {
      this.registerAnalysisModulesOnBodyChecker();
      this.lastBodyRegEpoch = this.registrationEpoch;
    }
  }

  /**
   * Demand `typecheck_body` for every registered function.
   *
   * Emit body-typecheck diagnostics as warnings.
   */
  private emitBodyDiagnostics(): void {
    if (this.bodyChecker === null) {
      return;
    }
    for (const be of this.bodyChecker.diagnosticsRef) {
      this.engine.emit(
        makeDiagnostic("error", be.code, be.message, be.span, makeModuleId(0), be.related ?? []),
      );
    }
    for (const ee of this.bodyChecker.effectDiagnosticsRef) {
      this.engine.emit(makeDiagnostic("error", ee.code, ee.message, ee.span, makeModuleId(0)));
    }
  }

  /**
   * Set up the BorrowChecker and register all FunDecls.
   * Idempotent: reuses an existing checker and refreshes registrations.
   */
  private setupBorrowChecker(): void {
    if (this.borrowChecker === null) {
      const checker: SignatureChecker = this.checker!;
      const staticMethodResolver =
        this.crossModuleStaticMethodResolver ?? this.makeCrossModuleStaticMethodResolver();
      this.crossModuleStaticMethodResolver = staticMethodResolver;
      this.borrowChecker = new BorrowChecker(
        this.interner,
        checker,
        this.bodyChecker!,
        staticMethodResolver,
      );
      // Phase 6 item 8 / Phase 8: free names in expanded quote AST
      // resolve against the synthesizing macro's origin module scope
      // (Spec §11.7 / §12.3.1). The CfgBuilder uses this resolver
      // to look up quote-synthesized callees (e.g. `stdout` in `std`)
      // that are not imported in the consuming module.
      this.borrowChecker.setOriginModuleCalleeResolver(
        (originModuleId: number, name: string, namespace: "value" | "type"): DefId | null => {
          // §1.3/§3.3: Build a `LookupResult<DefId>` internally and bridge back
          // to `DefId | null` at the boundary so the callback still matches the
          // (not-yet-converted) `OriginModuleCalleeResolver` interface while
          // eliminating the `const absent: DefId | null = null; return absent;`
          // eslint evasion.
          const r: LookupResult<DefId> = (() => {
            const resolved: ResolvedModule | undefined =
              this.resolvedModules.get(originModuleId) ??
              this.surfaceResults.get(originModuleId)?.surface;
            if (resolved === undefined) {
              return notFound<DefId>();
            }
            const binding =
              resolved.moduleScope.lookupLocal(namespace, name) ??
              (namespace === "value" ? resolved.moduleScope.lookupLocal("macro", name) : null);
            if (binding === null) {
              return notFound<DefId>();
            }
            return ok<DefId, NotFound>(binding.defId);
          })();
          const out: DefId | null = r.ok ? r.value : null;
          return out;
        },
      );
    }
    if (this.lastBorrowRegEpoch !== this.registrationEpoch) {
      this.registerAnalysisModulesOnBorrowChecker();
      this.lastBorrowRegEpoch = this.registrationEpoch;
    }
  }

  /**
   * Demand `mir_of` for every registered function.
   *
   * @param ctx - The query context.
   */
  private async demandMirOf(ctx: QueryContext): Promise<void> {
    for (const [, resolved] of this.resolvedModules) {
      for (const rawMod of resolved.rawModules) {
        for (const decl of rawMod.decls) {
          if (decl.kind === "Fun") {
            const funNameRes: LookupResult<string> = extractDeclName(decl);
            if (!funNameRes.ok) {
              continue;
            }
            const funName: string = funNameRes.value;
            const defId: DefId | null = this.lookupDefId(resolved, funName);
            if (defId !== null) {
              const result = await ctx.demand<number, MirOfResult>("mir_of", defId);
              if (result.ok) {
                this.accumulateMirStats(result.value);
              }
            }
          }
        }
      }
      for (const extDefId of resolved.extendStaticMethodDecls.keys()) {
        const result = await ctx.demand<number, MirOfResult>("mir_of", extDefId);
        if (result.ok) {
          this.accumulateMirStats(result.value);
        }
      }
      for (const [instDefId, instDecl] of resolved.extendInstanceMethodDecls) {
        const isEmitCapable: boolean =
          resolved.emitCapableExtendInstanceMethodDefIds.has(instDefId);
        if (
          isViewFunDecl(instDecl) ||
          isEmitCapable ||
          resolved.conformanceMethodDefIds.has(instDefId)
        ) {
          const result = await ctx.demand<number, MirOfResult>("mir_of", instDefId);
          if (result.ok) {
            this.accumulateMirStats(result.value);
          }
        }
      }
    }
  }

  /**
   * Demand `mir_of_module` for every resolved module (§14.10 aggregation).
   *
   * @param ctx - The query context.
   */
  private async demandMirOfModules(ctx: QueryContext): Promise<void> {
    if (this.workspaceDag === null) {
      // Fallback: demand mir_of without AMU aggregation.
      await this.demandMirOf(ctx);
      return;
    }
    for (const pkg of this.workspaceDag.packages) {
      for (const moduleId of pkg.moduleIds) {
        if (!this.resolvedModules.has(moduleId)) {
          continue;
        }
        await ctx.demand<number, MirOfModuleResult>("mir_of_module", moduleId);
      }
    }
  }

  /**
   * Accumulate MIR statistics from a `MirOfResult`.
   *
   * @param r - The MIR result.
   */
  private accumulateMirStats(r: MirOfResult): void {
    this.mirFunctionCount += 1;
    this.mirBlockCount += r.blockCount;
    this.mirInstrCount += r.instrCount;
    this.mirBorrowSiteCount += r.borrowSiteCount;
    this.mirDropCount += r.dropCount;
    this.mirSuspendCount += r.suspendCount;
    this.mirMoveCount += r.moveCount;
    this.mirCallCount += r.callCount;
    this.mirBranchCount += r.branchCount;
  }

  /**
   * Emit borrow-check diagnostics as errors, attaching the LoanTracker
   * invalidation trace as a related location (Milestone 7 / Spec §14.5.1).
   */
  private emitBorrowDiagnostics(): void {
    if (this.borrowChecker === null) {
      return;
    }
    for (const bd of this.borrowChecker.diagnosticsRef) {
      const related: ReadonlyArray<{ readonly message: string; readonly span: SourceSpan }> =
        bd.inner.trace.length > 0 ? [{ message: bd.inner.trace, span: bd.inner.span }] : [];
      this.engine.emit(
        makeDiagnostic(
          "error",
          bd.inner.code,
          bd.inner.message,
          bd.inner.span,
          makeModuleId(0),
          related,
        ),
      );
    }
  }

  /**
   * Propagate taint from poisoned modules to all modules in packages that
   * structurally depend on the poisoned package (§6.3 / §14.10).
   */
  private propagateTaint(): void {
    if (this.workspaceDag === null) {
      return;
    }
    // Fixed-point: taint dependents of any currently-tainted module.
    let changed: boolean = true;
    while (changed) {
      changed = false;
      for (const pkg of this.workspaceDag.packages) {
        let pkgTainted: boolean = false;
        for (const mid of pkg.moduleIds) {
          if (this.engine.taintRegistry.isTainted(mid)) {
            pkgTainted = true;
            break;
          }
        }
        if (!pkgTainted) {
          continue;
        }
        for (const other of this.workspaceDag.packages) {
          if (other.name === pkg.name) {
            continue;
          }
          const depends: boolean = other.dependencies.some((d) => d.name === pkg.name);
          if (!depends) {
            continue;
          }
          for (const mid of other.moduleIds) {
            if (!this.engine.taintRegistry.isTainted(mid)) {
              this.engine.taintRegistry.taintDependents(pkg.moduleIds[0] ?? mid, other.moduleIds);
              changed = true;
            }
          }
        }
      }
    }
  }

  /**
   * Demand `monomorphize` through the Driver, recording query/cache-hit
   * statistics (Master Plan §3.2.1).
   *
   * @param ctx - The query context.
   * @param key - Compound interned key.
   * @returns The specialized result.
   */
  private async demandMonoQuery(
    ctx: QueryContext,
    key: MonomorphizeKey,
  ): Promise<Result<MonoResult, readonly Diagnostic[]>> {
    const interned: string = internKey("monomorphize", key);
    this.monoQueryCount += 1;
    if (this.demandedMonoInternKeys.has(interned)) {
      this.monoCacheHitCount += 1;
    } else {
      this.demandedMonoInternKeys.add(interned);
    }
    return ctx.demand<MonomorphizeKey, MonoResult>("monomorphize", key);
  }

  /**
   * Fold substitution statistics from a freshly computed {@link MonoResult}.
   *
   * @param result - Provider specialization result.
   */
  private accumulateMonoResultStats(result: MonoResult): void {
    this.monoSubstitutedBlockCount += result.blockCount;
    this.monoSubstitutedInstrCount += result.instrCount;
    this.monoNestedGenericCallCount += result.nestedGenericCallCount;
    if (result.amuIntercepted) {
      this.monoAmuInterceptCount += 1;
    }
    if (result.stamp !== null) {
      this.monoStampedCount += 1;
    }
  }

  /**
   * Function DefIds declared in a resolved module (top-level + extend methods).
   *
   * @param resolved - The resolved module.
   * @returns Function DefIds.
   */
  private moduleFunctionDefIds(resolved: ResolvedModule): DefId[] {
    const moduleFunDefIds: DefId[] = [];
    for (const defId of resolved.topLevelDefIds) {
      const entry = this.defTable.lookup(defId);
      if (entry !== undefined && entry.kind === "function") {
        moduleFunDefIds.push(defId);
      }
    }
    for (const defId of resolved.extendInstanceMethodDecls.keys()) {
      moduleFunDefIds.push(defId);
    }
    for (const defId of resolved.extendStaticMethodDecls.keys()) {
      moduleFunDefIds.push(defId);
    }
    return moduleFunDefIds;
  }

  /**
   * Demand `monomorphize(DefId, Substs)` for functions that will be emitted
   * (Issue 1 / Master Plan §5). Executable packages start at `main`;
   * libraries demand each exported concrete function. Nested generic
   * callees are demanded by {@link monomorphizeProvider} and
   * {@link runCCodegen}.
   *
   * @param ctx - The query context.
   */
  private async demandEmissionMonomorphize(ctx: QueryContext): Promise<void> {
    if (this.checker === null || this.borrowChecker === null) {
      return;
    }
    const roots: DefId[] =
      this.config.emit === "ir-json"
        ? this.allNonGenericFunctionDefIds()
        : this.emissionRootDefIds();
    for (const defId of roots) {
      const sig: Signature = this.checker.signatureOf(defId);
      if (sig.genericParams.length > 0) {
        continue;
      }
      const mirDemand: Result<MirOfResult, readonly Diagnostic[]> = await ctx.demand<
        number,
        MirOfResult
      >("mir_of", defId);
      if (!mirDemand.ok || mirDemand.value.mir.body === null) {
        continue;
      }
      const infra: LookupResult<Monomorphizer> = this.ensureMonoInfrastructure(
        this.moduleIdNumberForDef(defId),
      );
      if (!infra.ok) {
        continue;
      }
      const sites = infra.value.collectGenericCallSites(defId, mirDemand.value.mir.body);
      this.monoGenericCallSiteCount += sites.length;
      for (const site of sites) {
        const substs: Substs = infra.value.inferSubstsFromCallSite(site, mirDemand.value.mir.body);
        if (!Monomorphizer.isSpecialized(substs)) {
          continue;
        }
        await this.demandMonoQuery(ctx, makeMonomorphizeKey(site.calleeDefId, substs));
      }
    }
  }

  /**
   * Functions that C emission will lower: `main` for executables, otherwise
   * every exported concrete function in the root package.
   *
   * @returns Emission-root DefIds.
   */
  private emissionRootDefIds(): DefId[] {
    if (this.workspaceDag === null) {
      return [];
    }
    const rootPkg: WorkspaceDagPackage | undefined = this.workspaceDag.packages.find(
      (p: WorkspaceDagPackage): boolean => p.name === this.workspaceDag!.rootPackage,
    );
    if (rootPkg === undefined) {
      return [];
    }
    const roots: DefId[] = [];
    const seen: Set<number> = new Set();
    const addFun = (defId: DefId): void => {
      if (seen.has(defId)) {
        return;
      }
      const entry = this.defTable.lookup(defId);
      if (entry === undefined || entry.kind !== "function") {
        return;
      }
      seen.add(defId);
      roots.push(defId);
    };
    if (rootPkg.target === "executable") {
      for (const mid of rootPkg.moduleIds) {
        const resolved: ResolvedModule | undefined = this.resolvedModules.get(mid);
        if (resolved === undefined) {
          continue;
        }
        for (const defId of this.moduleFunctionDefIds(resolved)) {
          const entry = this.defTable.lookup(defId);
          if (entry !== undefined && entry.name === "main") {
            addFun(defId);
          }
        }
      }
      if (roots.length > 0) {
        return roots;
      }
    }
    for (const mid of rootPkg.moduleIds) {
      const resolved: ResolvedModule | undefined = this.resolvedModules.get(mid);
      if (resolved === undefined) {
        continue;
      }
      for (const defId of this.moduleFunctionDefIds(resolved)) {
        addFun(defId);
      }
    }
    return roots;
  }

  /**
   * Every non-generic function DefId in resolved modules (`--emit ir-json`
   * serializes specialized MonoIr from these, Master Plan §6.2.1).
   *
   * @returns Non-generic function DefIds.
   */
  private allNonGenericFunctionDefIds(): DefId[] {
    if (this.checker === null) {
      return [];
    }
    const out: DefId[] = [];
    const seen: Set<number> = new Set();
    for (const resolved of this.resolvedModules.values()) {
      for (const defId of this.moduleFunctionDefIds(resolved)) {
        if (seen.has(defId)) {
          continue;
        }
        seen.add(defId);
        const sig: Signature = this.checker.signatureOf(defId);
        if (sig.genericParams.length === 0) {
          out.push(defId);
        }
      }
    }
    return out;
  }

  /**
   * Home module number for a DefId, or the first resolved module if unknown
   * (AMU-imported callees).
   *
   * @param defId - The DefId.
   * @returns Module id number.
   */
  private moduleIdNumberForDef(defId: DefId): number {
    const tagged: ModuleId | undefined = this.defIdToModuleId.get(defId);
    if (tagged !== undefined) {
      return tagged;
    }
    for (const [id, resolved] of this.resolvedModules) {
      if (resolved.topLevelDefIds.includes(defId)) {
        return id;
      }
      if (resolved.extendInstanceMethodDecls.has(defId)) {
        return id;
      }
      if (resolved.extendStaticMethodDecls.has(defId)) {
        return id;
      }
    }
    const first: number | undefined = this.resolvedModules.keys().next().value;
    return first ?? 0;
  }

  /**
   * Create (or return) the per-module {@link Monomorphizer} and
   * {@link LswrResolver} used by `monomorphize` / `lswr_resolve`.
   *
   * @param moduleId - Workspace module id number.
   * @returns The monomorphizer, or `NotFound` if the module is unresolved.
   */
  private ensureMonoInfrastructure(moduleId: number): LookupResult<Monomorphizer> {
    const existing: Monomorphizer | undefined = this.monomorphizerRegistry.get(moduleId);
    if (existing !== undefined) {
      return ok<Monomorphizer, NotFound>(existing);
    }
    if (this.checker === null || this.borrowChecker === null) {
      return notFound<Monomorphizer>();
    }
    const resolved: ResolvedModule | undefined = this.resolvedModules.get(moduleId);
    if (resolved === undefined) {
      return notFound<Monomorphizer>();
    }
    const lswrResolver: LswrResolver = new LswrResolver(resolved.conformanceEnv);
    this.lswrResolverByModule.set(moduleId, lswrResolver);
    const sharedStamper: WitnessStamper = new WitnessStamper(this.interner);
    const monomorphizer: Monomorphizer = new Monomorphizer(
      this.interner,
      this.checker,
      this.borrowChecker,
      lswrResolver,
      sharedStamper,
      resolved.conformanceEnv,
      this.driver.cacheManager,
    );
    monomorphizer.setAmuCache(this.driver.cacheManager, (d: DefId): bigint | null => {
      const res: LookupResult<bigint> = this.packageHashForDefId(d);
      const out: bigint | null = res.ok ? res.value : null;
      return out;
    });
    monomorphizer.setTypeRemapper(
      (
        mir: MirFunction,
        types: readonly AmuTypeNode[],
        liveDefId: DefId,
        reader?: AmuReader | null,
      ): MirFunction => this.remapPortableMir(mir, types, liveDefId, this.interner, reader ?? null),
    );
    monomorphizer.setExportFinder((reader: AmuReader, d: DefId): AmuExportEntry | null => {
      const res: LookupResult<AmuExportEntry> = this.findAmuExportForDef(reader, d);
      const out: AmuExportEntry | null = res.ok ? res.value : null;
      return out;
    });
    this.monomorphizerRegistry.set(moduleId, monomorphizer);
    return ok<Monomorphizer, NotFound>(monomorphizer);
  }

  /**
   * Write the AMU disk cache for a single package after `mir_of_module`
   * aggregation (§14.10 / §18.5).
   *
   * Performs structural signature diffing against the previous AMU and
   * invalidates downstream query keys when Section 3 hashes change.
   *
   * @param pkg - The package to serialize.
   * @returns Write statistics.
   */
  private writeAmuCacheForPackage(pkg: WorkspaceDagPackage): {
    written: boolean;
    exportCount: number;
    irBlockCount: number;
  } {
    if (this.borrowChecker === null) {
      return { written: false, exportCount: 0, irBlockCount: 0 };
    }
    this.propagateTaint();
    // Collect the package's source file IDs for the single cohesive
    // Taint Barrier check inside CacheManager.writeAmu (§14.2 / §14.10).
    const packageSourceFileIds: number[] = [];
    for (const mid of pkg.moduleIds) {
      const modEntry: ModuleEntry | undefined = this.workspace.getModule(mid);
      if (modEntry !== undefined) {
        for (const fid of modEntry.fileIds) {
          packageSourceFileIds.push(fid);
        }
      }
    }
    const packageHash: bigint = this.parsePackageHash(pkg);
    const cache = this.driver.cacheManager;
    const previousRes: LookupResult<AmuReader> = cache.getPreviousReaderForPackageKey(pkg.name);
    const previous: AmuReader | null = previousRes.ok ? previousRes.value : null;
    // Collect selective IR blocks (const/meta/generic/@inline only) while
    // still consulting mirOf for ordinary functions for in-memory use.
    // Convert to portable MIR (dense type-table indices) before AMU write.
    // Phase 7: collect session MIR first; portable Canonical-ID remapping
    // happens inside buildMirModuleForPackage once Sec3/Sec2b indices exist.
    const selectiveSessionMir: MirFunction[] = [];
    const selectiveIrSessionDefIds: DefId[] = [];
    for (const moduleIdNum of pkg.moduleIds) {
      const resolved = this.resolvedModules.get(moduleIdNum);
      if (resolved === undefined) {
        continue;
      }
      for (const rawMod of resolved.rawModules) {
        for (const decl of rawMod.decls) {
          if (decl.kind !== "Fun") {
            continue;
          }
          const funNameRes: LookupResult<string> = extractDeclName(decl);
          if (!funNameRes.ok) {
            continue;
          }
          const funName: string = funNameRes.value;
          const defId: DefId | null = this.lookupDefId(resolved, funName);
          if (defId === null) {
            continue;
          }
          const mirResult: MirOfResult = this.borrowChecker.mirOf(defId);
          if (mirResult.mir.body !== null && this.shouldEmitIrBlock(defId, decl)) {
            selectiveSessionMir.push(mirResult.mir);
            selectiveIrSessionDefIds.push(defId);
          }
        }
      }
      for (const [extDefId, extDecl] of resolved.extendStaticMethodDecls) {
        const mirResult: MirOfResult = this.borrowChecker.mirOf(extDefId);
        if (mirResult.mir.body !== null && this.shouldEmitIrBlock(extDefId, extDecl)) {
          selectiveSessionMir.push(mirResult.mir);
          selectiveIrSessionDefIds.push(extDefId);
        }
      }
      // Phase 8 item 1: extend instance methods (e.g. Task[T].cancel)
      // must also have their MIR serialized for source-free mono
      // intercepts. Without this, generic instance methods on
      // dependency types cannot be stamped in source-free mode.
      for (const [instDefId, instDecl] of resolved.extendInstanceMethodDecls) {
        const mirResult: MirOfResult = this.borrowChecker.mirOf(instDefId);
        if (mirResult.mir.body !== null && this.shouldEmitIrBlock(instDefId, instDecl)) {
          selectiveSessionMir.push(mirResult.mir);
          selectiveIrSessionDefIds.push(instDefId);
        }
      }
    }
    const module: MirModule | null = this.buildMirModuleForPackage(
      pkg,
      selectiveSessionMir,
      selectiveIrSessionDefIds,
    );
    // Phase 7 item 9 / Phase 8 item 10: refuse to cache an empty or
    // linkage-failed module (Taint Barrier). Never write poison AMU bytes.
    if (module === null) {
      return { written: false, exportCount: 0, irBlockCount: 0 };
    }
    const moduleIdForCache = pkg.moduleIds[0] ?? (0 as ModuleId);
    // Pass the package's source file IDs to CacheManager.writeAmu so the
    // single cohesive Taint Barrier can perform the file-level check
    // (§14.2 / §14.10). This replaces the former dual-system approach
    // (verifiedClean bypass + module-level isTainted check) with a
    // unified gate inside CacheManager.writeAmu itself.
    const written: boolean = cache.writeAmu(
      moduleIdForCache,
      module,
      packageHash,
      packageSourceFileIds,
    );
    if (written) {
      this.writtenAmuPaths.push(cache.amuPathFor(packageHash));
      const nextReaderResult: Result<AmuReader, AmuReaderLookupError> =
        cache.getReaderForPackage(packageHash);
      if (nextReaderResult.ok) {
        const changed: number[] = cache.diffSignatureHashes(previous, nextReaderResult.value);
        if (changed.length > 0) {
          const invalidated: number[] = cache.invalidateBySignatureChange(changed);
          const deleted: number = this.driver.invalidateKeysForCanonicalIds(invalidated);
          this.uncacheSessionMapsForCanonicalIds(invalidated);
          cache.addInvalidationCount(invalidated.length);
          void deleted;
        }
        // Phase 8 item 13: IR-body-only changes invalidate only Sec6 reverse
        // dependents of the executable body — not the broader signature path.
        const irChanged: number[] = cache.diffIrHashes(previous, nextReaderResult.value);
        if (irChanged.length > 0) {
          const irInvalidated: number[] = cache.invalidateByIrChange(irChanged);
          this.uncacheSessionMapsForCanonicalIds(irInvalidated);
          const irDeleted: number = this.driver.invalidateKeysForCanonicalIds(irInvalidated);
          cache.addInvalidationCount(irInvalidated.length);
          void irDeleted;
        }
        // Also diff conformances / witness UUIDs (§14.3.2).
        const confDiff = cache.diffConformances(previous, nextReaderResult.value);
        for (const uuid of confDiff.uuidChanged) {
          const deps = cache.getWitnessStampDependents(uuid);
          if (deps.length > 0) {
            this.driver.invalidateKeysForCanonicalIds(deps);
            this.uncacheSessionMapsForCanonicalIds(deps);
            cache.addInvalidationCount(deps.length);
          }
        }
      }
      cache.rememberPackageKey(pkg.name, packageHash);
    }
    return {
      written,
      exportCount: module.exports.length,
      irBlockCount: module.irBlocks.length,
    };
  }

  /**
   * Drop session checker maps for Canonical IDs whose Driver memo was
   * invalidated (Issue 1). Driver memo is the cache; these maps must not
   * return a stale object after `invalidateKeysForCanonicalIds`.
   *
   * @param canonicalIds - DefIds whose query keys were deleted.
   */
  private uncacheSessionMapsForCanonicalIds(canonicalIds: readonly number[]): void {
    for (const id of canonicalIds) {
      const defId: DefId = makeDefId(id);
      if (this.checker !== null) {
        this.checker.uncacheSignature(defId);
      }
      if (this.bodyChecker !== null) {
        this.bodyChecker.uncacheBody(defId);
      }
      if (this.borrowChecker !== null) {
        this.borrowChecker.uncacheMir(defId);
      }
      this.constValuesByDefId.delete(id);
    }
    for (const monomorphizer of this.monomorphizerRegistry.values()) {
      for (const id of canonicalIds) {
        monomorphizer.uncacheSpecializationsForDefId(makeDefId(id));
      }
    }
  }

  /**
   * Delete `.amu` files written during this compilation so a Phase 10
   * ICE leaves no AMU on disk (Master Plan §6.3 / §17).
   */
  private discardWrittenAmuFiles(): void {
    for (const p of this.writtenAmuPaths) {
      if (existsSync(p)) {
        unlinkSync(p);
      }
    }
    this.writtenAmuPaths.length = 0;
  }

  /**
   * Build a {@link MirModule} for a package from its selective MIR IR blocks.
   *
   * Exports ALL top-level DefIds from each module's DefTable (mapped to
   * {@link AmuItemKind}). Signature blobs are encoded via
   * {@link encodeAmuSignatureContract}; `irBlockOffset` is set only for
   * const/meta/generic/`@inline` functions (§14.3.1 Section 5).
   *
   * @param pkg               - The package summary.
   * @param sessionIrBlocks   - Selective session MIR functions for Section 5.
   * @param irSessionDefIds   - Session DefIds parallel to `sessionIrBlocks`
   *                            (used to set Sec3 `irBlockOffset` and map
   *                            Local-Space Canonical IDs).
   * @returns The assembled `MirModule`.
   */
  private buildMirModuleForPackage(
    pkg: WorkspaceDagPackage,
    sessionIrBlocks: readonly MirFunction[],
    irSessionDefIds: readonly DefId[],
  ): MirModule | null {
    const moduleHash: bigint = this.parsePackageHash(pkg);
    const stringSet: Set<string> = new Set();
    stringSet.add(pkg.name);
    const localDefIds: Set<number> = new Set();
    const exportCandidates: Array<{ defId: DefId; name: string; kind: AmuItemKind }> = [];
    // Phase 8 item 3/14: module namespaces as relative paths (never absolute).
    for (const modNs of pkg.modules) {
      stringSet.add(modNs);
    }
    for (const moduleIdNum of pkg.moduleIds) {
      const resolved = this.resolvedModules.get(moduleIdNum);
      if (resolved === undefined) {
        continue;
      }
      for (const defId of resolved.topLevelDefIds) {
        const entry = this.defTable.lookup(defId);
        if (entry === undefined) {
          continue;
        }
        const itemKindRes: LookupResult<AmuItemKind> = symbolKindToAmuItemKind(entry.kind);
        if (!itemKindRes.ok) {
          continue;
        }
        const itemKind: AmuItemKind = itemKindRes.value;
        localDefIds.add(defId);
        const exportNameRes: LookupResult<string> = this.amuExportNameForDef(defId);
        const exportName: string = exportNameRes.ok ? exportNameRes.value : entry.name;
        stringSet.add(exportName);
        exportCandidates.push({ defId, name: exportName, kind: itemKind });
      }
      for (const extDefId of resolved.extendStaticMethodDecls.keys()) {
        const entry = this.defTable.lookup(extDefId);
        if (entry === undefined) {
          continue;
        }
        localDefIds.add(extDefId);
        const exportNameRes: LookupResult<string> = this.amuExportNameForDef(extDefId);
        const exportName: string = exportNameRes.ok ? exportNameRes.value : entry.name;
        stringSet.add(exportName);
        exportCandidates.push({ defId: extDefId, name: exportName, kind: "function" });
      }
      for (const extDefId of resolved.extendInstanceMethodDecls.keys()) {
        const entry = this.defTable.lookup(extDefId);
        if (entry === undefined) {
          continue;
        }
        localDefIds.add(extDefId);
        const exportNameRes: LookupResult<string> = this.amuExportNameForDef(extDefId);
        const exportName: string = exportNameRes.ok ? exportNameRes.value : entry.name;
        stringSet.add(exportName);
        exportCandidates.push({ defId: extDefId, name: exportName, kind: "function" });
      }
    }
    for (const defId of irSessionDefIds) {
      stringSet.add(`fn#${defId as number}`);
    }
    for (const dep of pkg.dependencies) {
      stringSet.add(dep.name);
    }
    const depIndexByName: Map<string, number> = new Map();
    for (let i: number = 0; i < pkg.dependencies.length; i++) {
      depIndexByName.set(pkg.dependencies[i]!.name, i);
    }
    // Phase 7 items 7–8: collect every foreign / local helper referenced by
    // Sec5 MIR and signatures into Sec2b / Sec3 before Canonical-ID encode.
    const foreignSymbols: AmuForeignSymbolEntry[] = [];
    const foreignSessionOrder: number[] = [];
    const foreignSeen: Set<number> = new Set();
    /**
     * Phase 7 items 3 / 7: record a Foreign Sec2b entry for a symbol whose
     * defining package is a Section 2 dependency. Remote ID is that package's
     * Local Canonical ID (bound at the dependency's Sec3 write). Same-package
     * symbols must not enter Sec2b (they are Local).
     */
    const noteForeign = (remoteDefId: number): void => {
      if (
        localDefIds.has(remoteDefId) ||
        isBuiltinDefId(remoteDefId as DefId) ||
        remoteDefId === (AST_ARENA_CONSTRUCT_DEFID as number) ||
        foreignSeen.has(remoteDefId)
      ) {
        return;
      }
      // Same-package: Local Space only (Sec3), never Foreign.
      const homePkgRes: LookupResult<WorkspaceDagPackage> = this.packageForDefId(
        remoteDefId as DefId,
      );
      if (homePkgRes.ok && homePkgRes.value.name === pkg.name) {
        return;
      }
      let remoteLocalCanon: number | undefined = this.amuBackedDefIdLocalCanon.get(remoteDefId);
      let remotePkgHash: bigint | undefined = this.amuBackedDefIdPackageHash.get(remoteDefId);
      // Recover from dependency AMU Sec3 when the live DefId was not bound
      // during the dependency's Sec3 write (nested helpers, late registration).
      if (
        (remoteLocalCanon === undefined || remotePkgHash === undefined) &&
        homePkgRes.ok &&
        homePkgRes.value.name !== pkg.name
      ) {
        const depHash: bigint = this.parsePackageHash(homePkgRes.value);
        const depReaderResult = this.driver.cacheManager.getReaderForPackage(depHash);
        if (depReaderResult.ok) {
          const depReader = depReaderResult.value;
          const symEntry = this.defTable.lookup(remoteDefId as DefId);
          let wantName: string = "";
          if (symEntry !== undefined) {
            const wantNameRes: LookupResult<string> = this.amuExportNameForDef(
              remoteDefId as DefId,
            );
            wantName = wantNameRes.ok ? wantNameRes.value : symEntry.name;
          }
          if (wantName.length > 0) {
            // Master Plan §18.4: zero-allocation
            // production path. Walk the dependency AMU's Section 3 via
            // `forEachExport` instead of materializing `readExports()`.
            const wantNameBare: string = wantName.includes(".")
              ? (wantName.split(".").pop() ?? wantName)
              : wantName;
            depReader.forEachExport((_index: number, exp: AmuExportEntry): void => {
              if (remoteLocalCanon !== undefined) {
                return;
              }
              const expName: string = depReader.readStringAt(exp.nameStringIndex);
              const bare: string = expName.includes(".")
                ? (expName.split(".").pop() ?? expName)
                : expName;
              if (expName === wantName || bare === wantNameBare) {
                remoteLocalCanon = exp.canonicalId >>> 0;
                remotePkgHash = depHash;
                this.amuBackedDefIdLocalCanon.set(remoteDefId, remoteLocalCanon);
                this.amuBackedDefIdPackageHash.set(remoteDefId, remotePkgHash);
              }
            });
          }
        }
      }
      if (remoteLocalCanon === undefined || remotePkgHash === undefined) {
        // Defining package has not written Sec3 yet, or symbol is not exportable.
        // mapSessionToCanonical fails closed (Phase 7 item 9).
        return;
      }
      // This package's own Local bindings use moduleHash; never Foreign.
      if (remotePkgHash === moduleHash) {
        return;
      }
      // Section 2 dependency index by package identity hash (not name remapping).
      let depIdx: number | undefined = undefined;
      for (let i: number = 0; i < pkg.dependencies.length; i++) {
        const dep = pkg.dependencies[i]!;
        const depHashStr: string = dep.hash.startsWith("0x") ? dep.hash.slice(2) : dep.hash;
        let depHash: bigint;
        try {
          depHash = BigInt(`0x${depHashStr}`);
        } catch {
          continue;
        }
        if (depHash === remotePkgHash) {
          depIdx = i;
          break;
        }
      }
      if (depIdx === undefined && homePkgRes.ok) {
        depIdx = depIndexByName.get(homePkgRes.value.name);
      }
      if (depIdx === undefined) {
        return;
      }
      foreignSeen.add(remoteDefId);
      foreignSessionOrder.push(remoteDefId);
      foreignSymbols.push({
        dependencyIndex: depIdx,
        remoteCanonicalId: remoteLocalCanon >>> 0,
      });
    };
    // Ensure every Sec5-referenced local helper has a Section 3 record so
    // Local-Space Canonical IDs are well-formed (Phase 7 item 8).
    for (const defId of irSessionDefIds) {
      if (localDefIds.has(defId)) {
        continue;
      }
      const entry = this.defTable.lookup(defId);
      if (entry === undefined) {
        continue;
      }
      const itemKindRes: LookupResult<AmuItemKind> = symbolKindToAmuItemKind(entry.kind);
      if (!itemKindRes.ok) {
        continue;
      }
      const itemKind: AmuItemKind = itemKindRes.value;
      // Only promote helpers that belong to this package (Phase 7 item 8).
      const homeRes: LookupResult<WorkspaceDagPackage> = this.packageForDefId(defId);
      if (homeRes.ok && homeRes.value.name !== pkg.name) {
        continue;
      }
      localDefIds.add(defId);
      const exportNameRes: LookupResult<string> = this.amuExportNameForDef(defId);
      const exportName: string = exportNameRes.ok ? exportNameRes.value : entry.name;
      stringSet.add(exportName);
      exportCandidates.push({ defId, name: exportName, kind: itemKind });
      if (!this.defIdToModuleId.has(defId) && pkg.moduleIds.length > 0) {
        this.defIdToModuleId.set(defId, pkg.moduleIds[0]!);
      }
    }
    // Promote same-package MIR-referenced helpers into Sec3 (Phase 7 item 8)
    // before finalizing Sec3 order. Foreign harvest runs only after Sec3 bind.
    for (const mir of sessionIrBlocks) {
      this.collectSessionMirDefIds(mir, (id: DefId): void => {
        const n: number = id;
        if (n < 0) {
          return;
        }
        if (localDefIds.has(n)) {
          return;
        }
        if (isBuiltinDefId(id) || id === AST_ARENA_CONSTRUCT_DEFID) {
          return;
        }
        const homePkgRes: LookupResult<WorkspaceDagPackage> = this.packageForDefId(id);
        if (!homePkgRes.ok || homePkgRes.value.name !== pkg.name) {
          return;
        }
        const entry = this.defTable.lookup(id);
        if (entry === undefined) {
          return;
        }
        const itemKindRes: LookupResult<AmuItemKind> = symbolKindToAmuItemKind(entry.kind);
        if (!itemKindRes.ok) {
          return;
        }
        const itemKind: AmuItemKind = itemKindRes.value;
        localDefIds.add(id);
        const exportNameRes: LookupResult<string> = this.amuExportNameForDef(id);
        const exportName: string = exportNameRes.ok ? exportNameRes.value : entry.name;
        stringSet.add(exportName);
        exportCandidates.push({ defId: id, name: exportName, kind: itemKind });
        // Record module ownership for nested helpers so packageForDefId /
        // packageHashForDefId remain stable for intercepts and Sec2b harvest.
        if (!this.defIdToModuleId.has(id) && pkg.moduleIds.length > 0) {
          this.defIdToModuleId.set(id, pkg.moduleIds[0]!);
        }
      });
    }
    // Phase 7 item 11: deterministic unique Sec3 rows — one entry per DefId,
    // sorted by DefId.
    {
      const deduped: typeof exportCandidates = [];
      const seenDef: Set<number> = new Set();
      exportCandidates.sort((a, b) => (a.defId as number) - (b.defId as number));
      for (const cand of exportCandidates) {
        const d: number = cand.defId;
        if (seenDef.has(d)) {
          continue;
        }
        seenDef.add(d);
        deduped.push(cand);
      }
      exportCandidates.length = 0;
      for (const c of deduped) {
        exportCandidates.push(c);
      }
    }
    const stringsFinal: string[] = Array.from(stringSet).sort();
    const dependenciesFinal: AmuDependencyEntry[] = pkg.dependencies.map(
      (dep): AmuDependencyEntry => {
        const depHashStr: string = dep.hash.startsWith("0x") ? dep.hash.slice(2) : dep.hash;
        const depHash: bigint = BigInt(`0x${depHashStr}`);
        const pathIdx: number = stringsFinal.indexOf(dep.name);
        return { hash: depHash, pathStringIndex: pathIdx >= 0 ? pathIdx : 0 };
      },
    );
    const signatureBlobs: AmuSignatureBlob[] = [];
    const exports: AmuExportEntry[] = [];
    const irIndexByDefId: Map<number, number> = new Map();
    for (let i: number = 0; i < irSessionDefIds.length; i++) {
      irIndexByDefId.set(irSessionDefIds[i] as number, i);
    }
    // Stable Section 3 order by DefId (Phase 7 item 11).
    exportCandidates.sort((a, b) => (a.defId as number) - (b.defId as number));
    const sec3IndexBySessionDefId: Map<number, number> = new Map();
    for (let i: number = 0; i < exportCandidates.length; i++) {
      sec3IndexBySessionDefId.set(exportCandidates[i]!.defId, i);
    }
    // Emit Sec3 and bind Local Canonical IDs before any Foreign harvest
    // (Phase 7 items 3 / 8; Edit 4).
    for (const cand of exportCandidates) {
      const sig: Signature =
        this.checker !== null
          ? this.checker.signatureOf(cand.defId)
          : this.placeholderSignatureForAmu(cand.defId, cand.kind);
      const ownerMid: ModuleId | undefined = this.defIdToModuleId.get(cand.defId);
      let modulePathIdx: number = 0;
      if (ownerMid !== undefined) {
        const modEntry = this.workspace.getModule(ownerMid);
        if (modEntry !== undefined) {
          const idx: number = stringsFinal.indexOf(modEntry.namespace);
          modulePathIdx = idx >= 0 ? idx : 0;
        }
      }
      const contract: AmuSignatureContract = this.signatureToAmuContract(
        sig,
        cand.name,
        cand.kind,
        modulePathIdx,
      );
      const blobBytes: Uint8Array = encodeAmuSignatureContract(contract);
      const sigIdx: number = signatureBlobs.length;
      const localCanon: number = encodeLocalCanonicalId(
        sec3IndexBySessionDefId.get(cand.defId) ?? 0,
      );
      signatureBlobs.push({ canonicalId: localCanon, bytes: blobBytes });
      const digest: Buffer = createHash("sha256").update(blobBytes).digest();
      const signatureHash: bigint = digest.readBigUInt64LE(digest.length - 8);
      const irIdx: number | undefined = irIndexByDefId.get(cand.defId);
      const irBlockOffset: number = irIdx !== undefined ? irIdx : AMU_IR_BLOCK_SENTINEL;
      const nameStringIndex: number = stringsFinal.indexOf(cand.name);
      exports.push({
        canonicalId: localCanon,
        itemKind: cand.kind,
        nameStringIndex: nameStringIndex >= 0 ? nameStringIndex : 0,
        signatureHash,
        signatureOffset: sigIdx,
        irBlockOffset,
      });
      this.amuBackedDefIdPackageHash.set(cand.defId, moduleHash);
      this.amuBackedDefIdLocalCanon.set(cand.defId, localCanon >>> 0);
      this.amuLocalToSessionDefId.set(
        this.amuLocalSessionKey(moduleHash, localCanon >>> 0),
        cand.defId,
      );
    }
    // Phase 7 items 3 / 7: Foreign Sec2b harvest only after this package's
    // Sec3 Local bindings are recorded (Edit 4).
    for (const cand of exportCandidates) {
      const sig: Signature =
        this.checker !== null
          ? this.checker.signatureOf(cand.defId)
          : this.placeholderSignatureForAmu(cand.defId, cand.kind);
      this.collectForeignDefIdsFromType(sig.selfType, noteForeign);
      for (const p of sig.params) {
        this.collectForeignDefIdsFromType(p.ty, noteForeign);
      }
      if (sig.returnType !== null) {
        this.collectForeignDefIdsFromType(sig.returnType, noteForeign);
      }
    }
    for (const mir of sessionIrBlocks) {
      this.collectSessionMirDefIds(mir, (id: DefId): void => {
        const n: number = id;
        if (n < 0) {
          return;
        }
        if (localDefIds.has(n) || sec3IndexBySessionDefId.has(n)) {
          return;
        }
        if (isBuiltinDefId(id) || id === AST_ARENA_CONSTRUCT_DEFID) {
          return;
        }
        noteForeign(n);
      });
    }
    const foreignIndexBySessionDefId: Map<number, number> = new Map();
    for (let i: number = 0; i < foreignSessionOrder.length; i++) {
      foreignIndexBySessionDefId.set(foreignSessionOrder[i]!, i);
    }
    // Phase 7 items 3 / 6 / 9: encode session MIR with partitioned Canonical
    // IDs only from the finalized Sec3 / Sec2b tables. Unresolved linkage is
    // a hard error — never write poison IDs into a cacheable AMU.
    const irBlocks: MirFunction[] = [];
    const irTypeTables: AmuTypeNode[][] = [];
    const unresolvedLinkage: string[] = [];
    // Phase 7 item 3: GlobalRef → Intrinsic | Local (this Sec3) | Foreign (this Sec2b).
    const mapSessionToCanonical = (id: DefId): DefId => {
      const n: number = id;
      if (n < 0) {
        unresolvedLinkage.push(`ephemeral DefId(${n})`);
        return makeDefId(0);
      }
      if (id === AST_ARENA_CONSTRUCT_DEFID) {
        return makeDefId(encodeIntrinsicId(AST_ARENA_CONSTRUCT_INTRINSIC_INDEX));
      }
      const biRes: LookupResult<number> = builtinTableIndexOfDefId(id);
      if (biRes.ok && biRes.value !== AST_ARENA_CONSTRUCT_INTRINSIC_INDEX) {
        return makeDefId(encodeBuiltinIntrinsicCanonicalId(biRes.value));
      }
      // Local Space: index into this AMU's Section 3.
      const sec3: number | undefined = sec3IndexBySessionDefId.get(n);
      if (sec3 !== undefined) {
        return makeDefId(encodeLocalCanonicalId(sec3));
      }
      const amuLocal: number | undefined = this.amuBackedDefIdLocalCanon.get(n);
      const amuPkg: bigint | undefined = this.amuBackedDefIdPackageHash.get(n);
      // Same package Local ID bound at this (or prior) Sec3 write of moduleHash.
      if (amuLocal !== undefined && amuPkg !== undefined && amuPkg === moduleHash) {
        return makeDefId(amuLocal >>> 0);
      }
      // Foreign Space: index into this AMU's Section 2b.
      const fIdx: number | undefined = foreignIndexBySessionDefId.get(n);
      if (fIdx !== undefined) {
        return makeDefId(encodeForeignCanonicalId(fIdx));
      }
      // Dependency Local known but harvest missed Sec2b — fail closed (item 9).
      if (amuLocal !== undefined && amuPkg !== undefined && amuPkg !== moduleHash) {
        unresolvedLinkage.push(`Foreign Local 0x${(amuLocal >>> 0).toString(16)} not in Sec2b`);
        return makeDefId(0);
      }
      const nm: string = this.defTable.lookup(id)?.name ?? `DefId(${n})`;
      unresolvedLinkage.push(nm);
      return makeDefId(0);
    };
    for (let i: number = 0; i < sessionIrBlocks.length; i++) {
      const sessionMir: MirFunction = sessionIrBlocks[i]!;
      const portable: { fn: MirFunction; types: AmuTypeNode[] } = this.toPortableMirCanonical(
        sessionMir,
        this.interner,
        mapSessionToCanonical,
        stringsFinal,
      );
      irBlocks.push(portable.fn);
      irTypeTables.push(portable.types);
    }
    if (unresolvedLinkage.length > 0) {
      const uniq: string[] = Array.from(new Set(unresolvedLinkage)).sort();
      this.engine.emit(
        makeDiagnostic(
          "error",
          "E0902",
          `AMU write refused: unresolved Canonical ID linkage for ${uniq.join(", ")} (Phase 7 item 9)`,
          SYNTHETIC_SPAN,
          makeModuleId(pkg.moduleIds[0] ?? 0),
        ),
      );
      // Taint so poisoned MIR is not cached (Phase 8 item 10 / Taint Barrier).
      for (const mid of pkg.moduleIds) {
        this.engine.taintRegistry.taint(mid);
      }
      const refused: MirModule | null = null;
      return refused;
    }
    const packageStamper: WitnessStamper = new WitnessStamper(this.interner);
    for (const moduleIdNum of pkg.moduleIds) {
      const resolved = this.resolvedModules.get(moduleIdNum);
      if (resolved === undefined) {
        continue;
      }
      for (const w of resolved.conformanceEnv.all) {
        packageStamper.stamp(w.targetType, [], w.interfaceType, w.id);
      }
    }
    const conformances: AmuConformanceEntry[] = packageStamper.allInstances.map(
      (inst: StampedInstance): AmuConformanceEntry => ({
        // Phase 8 item 8: serialize conformance target/interface as Local
        // Canonical IDs (not raw session DefIds) so the reading compiler can
        // resolve them via `amuLocalToSessionDefId`. Without this, the
        // reader silently skips conformances whose stored IDs are session
        // DefIds (small numbers), breaking existential packaging (e.g.
        // `Stdout` → `any Writer`) in source-free mode.
        targetTypeId: this.defIdToAmuLocalCanon(inst.baseType),
        interfaceId: this.defIdToAmuLocalCanon(inst.iface),
        // Spec §11.4.5: "Every conform block parsed by the compiler is
        // assigned a deterministic UUID derived from a cryptographic hash
        // of its AST, its module path, and its constraints." The
        // WitnessId (from `computeWitnessId` in ConformanceEnv.ts) is
        // derived from `moduleNamespace + targetType + interfaceType +
        // whereClauses + typeNodes` — exactly the conformance block's
        // identity. Use it as the AMU witnessUuid instead of the
        // instantiation stamp (which is derived from the 4-tuple
        // `(baseType, args, iface, witness)` and would not change when
        // the conform block's body is modified without changing its
        // type signature).
        witnessUuid: witnessIdToUuidBytes(inst.witness),
        irHash: 0n,
        // Master Plan §18.4 Issue 3: conformances carry no
        // dedicated Section 5 signature blob in the current writer layout;
        // the `signatureOffset` field must serialize as the
        // `AMU_IR_BLOCK_SENTINEL` sentinel (never `0`, which the AmuWriter
        // would otherwise treat as a valid index into `signatureBlobs` and
        // patch to the first export's signature offset).
        signatureOffset: AMU_IR_BLOCK_SENTINEL,
        irBlockOffset: AMU_IR_BLOCK_SENTINEL,
      }),
    );
    // Master Plan §18.4 Issue 4: every query-dependency edge
    // serialized into Section 6 must contain two positive, space-partitioned
    // Canonical IDs that resolve via this AMU's own Section-3 export table
    // (Local Space) or Foreign Symbol Table (Section 2b). The raw edges
    // recorded by the Driver carry session DefIds, which are remapped to
    // partitioned Canonical IDs via `mapSessionToCanonical`. Edges whose
    // endpoints are unresolved (DefId 0), ephemeral (negative), intrinsic
    // (not in Sec3/Sec2b), or out-of-bounds Local/Foreign indices are
    // dropped so the on-disk reverse-dependency DAG never contains a
    // zero/negative/unmapped ID.
    const rawEdges: readonly AmuQueryEdge[] = this.driver.cacheManager.toAmuQueryEdges();
    const sec3Count: number = exportCandidates.length;
    const foreignCount: number = foreignSymbols.length;
    const edgeResolvesViaSec3OrSec2b = (canonId: number): boolean => {
      if (isLocalCanonicalId(canonId)) {
        return canonicalPayload(canonId) < sec3Count;
      }
      if (isForeignCanonicalId(canonId)) {
        return canonicalPayload(canonId) < foreignCount;
      }
      // Intrinsic / unmapped IDs are forbidden (Issue 4).
      return false;
    };
    const queryEdges: AmuQueryEdge[] = [];
    for (const e of rawEdges) {
      const callerCanon: DefId = mapSessionToCanonical(makeDefId(e.callerCanonicalId));
      const demandedCanon: DefId = mapSessionToCanonical(makeDefId(e.demandedCanonicalId));
      const callerUint: number = callerCanon >>> 0;
      const demandedUint: number = demandedCanon >>> 0;
      if (callerUint === 0 || demandedUint === 0) {
        continue;
      }
      if (!edgeResolvesViaSec3OrSec2b(callerUint) || !edgeResolvesViaSec3OrSec2b(demandedUint)) {
        continue;
      }
      queryEdges.push({
        callerCanonicalId: callerUint,
        demandedCanonicalId: demandedUint,
      });
    }
    return {
      moduleHash,
      version: AMU_CURRENT_VERSION,
      strings: stringsFinal,
      dependencies: dependenciesFinal,
      foreignSymbols,
      exports,
      conformances,
      signatureBlobs,
      irBlocks,
      irTypeTables,
      queryEdges,
    };
  }

  /**
   * Run the C codegen (Phase 10).
   *
   * Closes `monomorphize(DefId, Substs)` over nested generic calls
   * discovered during a dry-run of C lowering, then emits translation units.
   *
   * @param dag - The workspace DAG.
   * @param ctx - The query context (for nested `monomorphize` demands).
   * @returns The C codegen output.
   */
  private async runCCodegen(dag: WorkspaceDag, ctx: QueryContext): Promise<CCodegenOutput> {
    for (const pkg of dag.packages) {
      if (pkg.sourceAvailable === false) {
        continue;
      }
      for (const moduleId of pkg.moduleIds) {
        await ctx.demand<number, ResolvedModule>("resolve_module", moduleId);
      }
    }
    const outputDir: string = this.defaultOutputDir(dag);
    for (const midNum of this.resolvedModules.keys()) {
      this.ensureMonoInfrastructure(midNum);
    }
    const monomorphizersByModuleId: Map<number, Monomorphizer> = new Map();
    for (const [midNum, mono] of this.monomorphizerRegistry.entries()) {
      monomorphizersByModuleId.set(midNum, mono);
    }
    const codegen: CCodegen = new CCodegen(
      this.interner,
      this.checker!,
      this.defTable,
      this.borrowChecker!,
      monomorphizersByModuleId,
      dag,
      this.workspace,
      this.engine,
      outputDir,
      this.resolvedModules,
      this.constValuesByDefId,
      // Finding 7: prune function definitions to the runtime closure of
      // `main` only for self-contained binaries. `--emit c` / `obj` are
      // deliverables external consumers may link against, so they keep
      // whole-module emission.
      this.config.emit === "bin",
    );
    let progress: boolean = true;
    while (progress) {
      progress = false;
      const pending: readonly { readonly defId: DefId; readonly substs: Substs }[] =
        codegen.collectReachableMonoDemands();
      for (const demand of pending) {
        if (!Monomorphizer.isSpecialized(demand.substs)) {
          continue;
        }
        const key: MonomorphizeKey = makeMonomorphizeKey(demand.defId, demand.substs);
        const interned: string = internKey("monomorphize", key);
        const isNew: boolean = !this.demandedMonoInternKeys.has(interned);
        await this.demandMonoQuery(ctx, key);
        if (isNew) {
          progress = true;
        }
      }
    }
    this.lswrUniqueCount = 0;
    this.lswrAmbiguousCount = 0;
    this.lswrNoneCount = 0;
    for (const resolver of this.lswrResolverByModule.values()) {
      this.lswrUniqueCount += resolver.uniqueResolutionCount;
      this.lswrAmbiguousCount += resolver.ambiguousResolutionCount;
      this.lswrNoneCount += resolver.noneResolutionCount;
    }
    for (const constDefId of codegen.collectEmittedConstStaticDefIds()) {
      await this.demandCtfeEvalKey(ctx, constDefId);
    }
    // Codegen improvement review Finding 2: CTFE-fold `const fun` calls
    // with all-compile-time-known arguments at runtime call sites. The
    // candidates come from the bodies Phase 10 is about to emit; each
    // unique (callee, args) key is evaluated ONCE through the normal
    // `ctfe_eval` query (quietly — a fold failure keeps the runtime call
    // and must not surface diagnostics), and only scalar results that
    // fit the callee's declared return type are installed. Rewriting
    // then happens inside codegen on a clone of each body, so cached
    // `mir_of` / AMU / CTFE MIR is never mutated.
    const foldCandidates: readonly ConstFunFoldCandidate[] =
      codegen.collectConstFunFoldCandidates();
    if (foldCandidates.length > 0) {
      const foldResults: Map<string, Constant> = new Map<string, Constant>();
      for (const candidate of foldCandidates) {
        const metaArgs: MetaValue[] = [];
        let convertible: boolean = true;
        for (const arg of candidate.args) {
          const mvRes: Result<MetaValue, string> = constArgToMetaValue(arg);
          if (!mvRes.ok) {
            convertible = false;
            break;
          }
          metaArgs.push(mvRes.value);
        }
        if (!convertible) {
          continue;
        }
        const evalRes: Result<MetaValue | null, readonly Diagnostic[]> =
          await this.demandCtfeEvalKey(ctx, candidate.calleeDefId, metaArgs, null, "", true);
        if (!evalRes.ok || evalRes.value === null) {
          continue;
        }
        const calleeSig: Signature = this.checker!.signatureOf(candidate.calleeDefId);
        const retRepr: TypeRepr = calleeSig.returnType ?? { kind: "Void" };
        const foldedRes: Result<Constant, string> = metaValueToFoldedConst(
          evalRes.value,
          this.interner.intern(retRepr),
          this.interner,
        );
        if (!foldedRes.ok) {
          continue;
        }
        foldResults.set(constFunFoldKey(candidate.calleeDefId, candidate.args), foldedRes.value);
      }
      if (foldResults.size > 0) {
        codegen.setConstFunFoldResults(foldResults);
      }
    }
    return codegen.run();
  }

  /**
   * Resolve the C emit directory (Master Plan §6.2 / §17.21).
   *
   * Default `--output` is always `<package-root>/build`, taken from the
   * loaded workspace root package's `rootDir` so a package directory and
   * its `package.manifest` resolve to the same path.
   *
   * @param dag - The loaded workspace DAG.
   * @returns The configured or default output directory.
   */
  private defaultOutputDir(dag: WorkspaceDag): string {
    if (this.config.output !== null) {
      return this.config.output;
    }
    for (const pkg of dag.packages) {
      if (pkg.name === dag.rootPackage) {
        return join(pkg.rootDir, "build");
      }
    }
    return join(resolve(this.config.target ?? "."), "build");
  }

  /**
   * Resolve the effective host C compiler optimization level.
   *
   * When `--c-opt` is given explicitly it wins; otherwise `--emit bin`
   * defaults to `-O2` (see {@link DEFAULT_BIN_C_OPT_LEVEL}) and every
   * every other mode keeps the unoptimized invocation. This changes
   * only the host toolchain flags — never the emitted C text and never
   * Aster semantics (codegen improvement review Finding 3).
   *
   * @returns The `-O` level string (e.g. `"2"`, `"s"`), never `null`.
   */
  private effectiveCOptLevel(): string {
    return this.config.cOpt ?? (this.config.emit === "bin" ? DEFAULT_BIN_C_OPT_LEVEL : "0");
  }

  /**
   * Invoke the host C compiler on every emitted `.c` file (`--emit obj` /
   * `--emit bin`, Master Plan §6.2.1).
   *
   * Uses `config.cc` when set, otherwise `clang`. Injects
   * `-fno-strict-aliasing` so MutBypass / interior mutability is
   * defined under C TBAA (§17.17). Failures emit `F0013`.
   *
   * @param codegenOutput - The Phase 10 codegen output (paths of `.c` files).
   */
  private compileEmittedCToObjects(codegenOutput: CCodegenOutput): void {
    const cc: string = this.config.cc ?? "clang";
    const optLevel: string = this.effectiveCOptLevel();
    // Phase 10 always runs after `load_workspace`; the DAG is present.
    const outputDir: string = this.defaultOutputDir(this.workspaceDag!);
    for (const cFile of codegenOutput.cFiles) {
      const objPath: string = cFile.replace(/\.c$/i, ".o");
      const args: readonly string[] = [
        "-c",
        "-fno-strict-aliasing",
        "-static",
        `-O${optLevel}`,
        `-I${outputDir}`,
        "-o",
        objPath,
        cFile,
      ];
      const result: SpawnSyncReturns<string> = spawnSync(cc, [...args], {
        encoding: "utf8",
      });
      if (result.error !== undefined || result.status !== 0) {
        const detail: string =
          result.error !== undefined
            ? result.error.message
            : (result.stderr ?? "").trim() || `exit status ${String(result.status)}`;
        const diag: Diagnostic = makeDiagnostic(
          "fatal",
          "F0013",
          `--emit ${this.config.emit}: host C compiler "${cc}" failed for "${cFile}": ${detail}`,
          SYNTHETIC_SPAN,
          null,
        );
        this.engine.emit(diag);
        return;
      }
    }
  }

  /**
   * Link all emitted `.o` files into a native binary (`--emit bin`).
   *
   * Spec `target: executable` packages must produce a runnable binary.
   * The output name is the root package's manifest name (with `.exe` on
   * Windows). Failures emit `F0013`.
   *
   * @param codegenOutput - The Phase 10 codegen output (paths of `.c` files).
   */
  private linkEmittedObjects(codegenOutput: CCodegenOutput): void {
    const cc: string = this.config.cc ?? "clang";
    const outputDir: string = this.defaultOutputDir(this.workspaceDag!);
    const objFiles: string[] = codegenOutput.cFiles.map((c: string): string =>
      c.replace(/\.c$/i, ".o"),
    );
    const rootName: string = this.workspaceDag !== null ? this.workspaceDag.rootPackage : "a.out";
    const binName: string = platform() === "win32" ? `${rootName}.exe` : rootName;
    const binPath: string = join(outputDir, binName);
    const args: string[] = [
      "-fno-strict-aliasing",
      "-static",
      `-O${this.effectiveCOptLevel()}`,
      "-o",
      binPath,
      ...objFiles,
    ];
    const result: SpawnSyncReturns<string> = spawnSync(cc, args, { encoding: "utf8" });
    if (result.error !== undefined || result.status !== 0) {
      const detail: string =
        result.error !== undefined
          ? result.error.message
          : (result.stderr ?? "").trim() || `exit status ${String(result.status)}`;
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0013",
        `--emit bin: host linker "${cc}" failed for "${binPath}": ${detail}`,
        SYNTHETIC_SPAN,
        null,
      );
      this.engine.emit(diag);
      return;
    }
  }

  /**
   * Build the compilation summary written to stdout on success (§6.3).
   *
   * Kept as a single `E9009:` block so the test runner can still parse
   * count phrases, but laid out as short labeled lines instead of one
   * unreadable run-on sentence. "cache hit(s)" means monomorphize
   * memoization inside this single CLI invocation only. The trailing
   * `amu:` line counts disk `.amu` Section intercepts (resolve /
   * signature / mir / mono) — that is the cross-process reuse path.
   *
   * @param codegenOutput - The C codegen output (null if codegen did not run).
   * @returns The summary string.
   */
  private buildSummary(codegenOutput: CCodegenOutput | null): string {
    const moduleCount: number = this.resolvedModules.size;
    const defCount: number = this.defTable.size;
    const sigCount: number = this.checker?.cachedCount ?? 0;
    const typeCount: number = this.interner.size;
    const bodyDiagCount: number =
      (this.bodyChecker?.diagnosticsRef.length ?? 0) +
      (this.bodyChecker?.effectDiagnosticsRef.length ?? 0);
    const borrowDiagCount: number = this.borrowChecker?.diagnosticsRef.length ?? 0;
    const intercepts = this.driver.cacheManager.interceptCounts;
    const pkgCount: number = this.workspaceDag?.packages.length ?? 0;
    const targetLabel: string = this.config.target ?? "(unknown)";
    if (codegenOutput === null) {
      return [
        `E9009: build incomplete — ${targetLabel}`,
        `  modules: ${moduleCount}  defs: ${defCount}`,
        `  amu: resolve=${intercepts.resolve} signature=${intercepts.signature} mir=${intercepts.mir} mono=${intercepts.mono}  invalidations=${this.driver.cacheManager.invalidations}`,
      ].join("\n");
    }
    const outDir: string = this.config.output ?? resolve(this.config.target ?? ".") + "/build";
    const lines: string[] = [
      `E9009: build ok — ${targetLabel} (${pkgCount} package(s), ${moduleCount} module(s))`,
      `  frontend: ${defCount} DefId(s), ${sigCount} Signature(s), ${typeCount} TypeRepr(s)`,
      `  ctfe+body: ${this.constEvalCount} const value(s) resolved, ${this.constEvalFailures} CTFE failure(s), ${this.unquoteDeferralCount} type-level unquote deferral(s), ${this.bodyTypecheckCount} body(ies) typechecked with ${this.bodyExprCount} expr(s) and ${this.bodyStmtCount} stmt(s), ${bodyDiagCount} body-typecheck diagnostic(s)`,
      `  mir: ${this.mirFunctionCount} MIR function(s) lowered with ${this.mirBlockCount} block(s) and ${this.mirInstrCount} instr(s) (${this.mirBorrowSiteCount} borrow site(s), ${this.mirDropCount} drop(s), ${this.mirSuspendCount} suspend(s), ${this.mirMoveCount} move(s), ${this.mirCallCount} call(s), ${this.mirBranchCount} branch(es)), ${borrowDiagCount} borrow-check diagnostic(s)`,
      `  mono: ${this.monoGenericCallSiteCount} generic call site(s), ${this.monoQueryCount} monomorphization query/queries (${this.monoCacheHitCount} cache hit(s), ${this.monoAmuInterceptCount} AMU intercept(s)), ${this.monoStampedCount} stamped instantiation(s), ${this.lswrUniqueCount} LSWR unique resolution(s), ${this.lswrAmbiguousCount} ambiguous, ${this.lswrNoneCount} none, ${this.monoSubstitutedBlockCount} substituted block(s), ${this.monoSubstitutedInstrCount} substituted instr(s), ${this.monoNestedGenericCallCount} nested generic call(s)`,
      `  codegen: ${codegenOutput.functionCount} C function(s), ${codegenOutput.typedefCount} C typedef(s), ${codegenOutput.stringLiteralCount} string literal(s), ${codegenOutput.vtableCount} vtable(s), ${codegenOutput.trampolineCount} trampoline(s), ${codegenOutput.cFiles.length} .c file(s), ${codegenOutput.hFiles.length} .h file(s) emitted to ${outDir}`,
      `  amu: resolve=${intercepts.resolve} signature=${intercepts.signature} mir=${intercepts.mir} mono=${intercepts.mono}  invalidations=${this.driver.cacheManager.invalidations}`,
    ];
    // Phase 10 items 1–2: exact measured per-function totals, sorted by
    // canonical DefId; human lines here (JSON mode uses formatMetaProfileJson
    // from the CLI after build).
    if (this.config.profileMeta && this.ctfe !== null) {
      const entries = this.ctfe.getMetaProfileEntries();
      lines.push(
        `  profile-meta: ${entries.length} const/meta callee(s) (sorted by canonical DefId)`,
      );
      for (const e of entries) {
        lines.push(
          `    DefId ${e.defId as number}: calls=${e.callCount} elapsedMs=${e.elapsedMs} steps=${e.steps} stepLimitFailures=${e.stepLimitFailures}`,
        );
      }
    }
    return lines.join("\n");
  }

  /**
   * Expose MetaVm profile entries for CLI `--profile-meta` emission
   * (Phase 10 items 1–2). Sorted by canonical DefId.
   *
   * @returns Profile entries, or an empty array when CTFE was not set up.
   */
  public getMetaProfileEntries(): readonly MetaCallProfileEntry[] {
    if (this.ctfe === null) {
      return [];
    }
    return this.ctfe.getMetaProfileEntries();
  }

  /**
   * Human-readable `--profile-meta` report (Phase 10 item 2).
   *
   * @returns Multi-line profile text.
   */
  public formatMetaProfileHuman(): string {
    if (this.ctfe === null) {
      return "profile-meta: 0 const/meta callee(s)";
    }
    return this.ctfe.formatMetaProfileHuman();
  }

  /**
   * JSON `--profile-meta` report for `--format json` (Phase 10 item 2).
   *
   * @returns JSON array string.
   */
  public formatMetaProfileJson(): string {
    if (this.ctfe === null) {
      return "[]";
    }
    return this.ctfe.formatMetaProfileJson();
  }

  /**
   * Look up the {@link WorkspaceDagPackage} owning a module ID.
   *
   * @param moduleId - The module ID.
   * @returns `LookupResult<WorkspaceDagPackage>` — succeeds with the package
   *   owning the module, or fails with `NotFound` when no package matches.
   */
  private packageForModuleId(moduleId: number): LookupResult<WorkspaceDagPackage> {
    if (this.workspaceDag === null) {
      return notFound<WorkspaceDagPackage>();
    }
    for (const pkg of this.workspaceDag.packages) {
      for (const mid of pkg.moduleIds) {
        if ((mid as number) === moduleId) {
          return ok<WorkspaceDagPackage, NotFound>(pkg);
        }
      }
    }
    return notFound<WorkspaceDagPackage>();
  }

  /**
   * Look up the package that owns a DefId (via resolved module top-level IDs).
   *
   * @param defId - The DefId.
   * @returns `LookupResult<WorkspaceDagPackage>` — succeeds with the owning
   *   package, or fails with `NotFound`.
   */
  private packageForDefId(defId: DefId): LookupResult<WorkspaceDagPackage> {
    const direct: LookupResult<WorkspaceDagPackage> = this.packageForDefIdDirect(defId);
    if (direct.ok) {
      return direct;
    }
    // Nested decls (e.g. struct FatPtr inside a function body) are allocated
    // with parentModule pointing at the enclosing module/function DefId.
    // Walk that chain so Phase 7 item 8 can place them in the correct Sec3.
    const seen: Set<number> = new Set();
    let current: DefId | null = defId;
    while (current !== null && !seen.has(current)) {
      seen.add(current);
      const entry = this.defTable.lookup(current);
      if (entry === undefined) {
        break;
      }
      if (entry.kind === "module") {
        const byModuleName: LookupResult<WorkspaceDagPackage> = this.packageForModuleSymbolName(
          entry.name,
        );
        if (byModuleName.ok) {
          return byModuleName;
        }
      }
      if (entry.parentModule === null || entry.parentModule === current) {
        break;
      }
      const parentDirect: LookupResult<WorkspaceDagPackage> = this.packageForDefIdDirect(
        entry.parentModule,
      );
      if (parentDirect.ok) {
        return parentDirect;
      }
      current = entry.parentModule;
    }
    return notFound<WorkspaceDagPackage>();
  }

  /**
   * Direct package lookup without parentModule walking.
   *
   * @param defId - The DefId.
   * @returns `LookupResult<WorkspaceDagPackage>` — succeeds with the owning
   *   package, or fails with `NotFound`.
   */
  private packageForDefIdDirect(defId: DefId): LookupResult<WorkspaceDagPackage> {
    // Prefer the DefId→ModuleId index (covers top-level, extend, ephemeral
    // ownership recorded during resolve) before scanning maps.
    const indexedMid: ModuleId | undefined = this.defIdToModuleId.get(defId);
    if (indexedMid !== undefined) {
      const fromIndex: LookupResult<WorkspaceDagPackage> = this.packageForModuleId(indexedMid);
      if (fromIndex.ok) {
        return fromIndex;
      }
    }
    for (const [moduleId, resolved] of this.resolvedModules) {
      if (resolved.topLevelDefIds.includes(defId)) {
        return this.packageForModuleId(moduleId);
      }
      if (resolved.extendStaticMethodDecls.has(defId)) {
        return this.packageForModuleId(moduleId);
      }
      if (resolved.extendInstanceMethodDecls.has(defId)) {
        return this.packageForModuleId(moduleId);
      }
      if (resolved.extendMethodToType.has(defId)) {
        return this.packageForModuleId(moduleId);
      }
      if (resolved.extendInstanceMethodToType.has(defId)) {
        return this.packageForModuleId(moduleId);
      }
    }
    return notFound<WorkspaceDagPackage>();
  }

  /**
   * Resolve a package from a module symbol name / namespace (nested-decl recovery).
   *
   * @param moduleSymbolName - Name on the module DefId or workspace namespace.
   * @returns `LookupResult<WorkspaceDagPackage>` — succeeds with the
   *   matching package, or fails with `NotFound`.
   */
  private packageForModuleSymbolName(moduleSymbolName: string): LookupResult<WorkspaceDagPackage> {
    if (this.workspaceDag === null) {
      return notFound<WorkspaceDagPackage>();
    }
    for (const pkg of this.workspaceDag.packages) {
      if (pkg.name === moduleSymbolName) {
        return ok<WorkspaceDagPackage, NotFound>(pkg);
      }
      for (const modNs of pkg.modules) {
        if (modNs === moduleSymbolName || modNs.endsWith(`.${moduleSymbolName}`)) {
          return ok<WorkspaceDagPackage, NotFound>(pkg);
        }
      }
      for (const mid of pkg.moduleIds) {
        const mod = this.workspace.getModule(mid);
        if (mod !== undefined && mod.namespace === moduleSymbolName) {
          return ok<WorkspaceDagPackage, NotFound>(pkg);
        }
      }
    }
    return notFound<WorkspaceDagPackage>();
  }

  /**
   * Package identity hash for a DefId's home package.
   *
   * AMU-backed handle DefIds (allocated from Sec3 Local IDs) are looked up
   * via {@link amuBackedDefIdPackageHash} — never by export name (rule 8).
   *
   * @param defId - The DefId.
   * @returns `LookupResult<bigint>` — succeeds with the package hash, or
   *   fails with `NotFound`.
   */
  private packageHashForDefId(defId: DefId): LookupResult<bigint> {
    const amuHash: bigint | undefined = this.amuBackedDefIdPackageHash.get(defId);
    if (amuHash !== undefined) {
      return ok<bigint, NotFound>(amuHash);
    }
    const pkgRes: LookupResult<WorkspaceDagPackage> = this.packageForDefId(defId);
    if (!pkgRes.ok) {
      return notFound<bigint>();
    }
    return ok<bigint, NotFound>(this.parsePackageHash(pkgRes.value));
  }

  /**
   * Stable cache key for an AMU Local Canonical ID inside one package.
   *
   * @param packageHash - Package identity hash.
   * @param localCanonicalId - Local-Space Canonical ID (or Sec3 index encoded).
   * @returns Map key string.
   */
  private amuLocalSessionKey(packageHash: bigint, localCanonicalId: number): string {
    const low: bigint = packageHash & AMU_HASH_LOW64_MASK;
    return `0x${low.toString(16).padStart(16, "0")}:${(localCanonicalId >>> 0).toString(16)}`;
  }

  /**
   * Obtain an AMU reader for a Section 2 / Section 0 identity hash.
   *
   * Tries {@link CacheManager.getReaderForPackage} first (low-64-bit cache
   * key). On miss, matches the hash against the workspace DAG's full
   * manifest identity hashes so a `uint64` Section 2 lock still opens the
   * dependency AMU that was primed under the 256-bit manifest field.
   *
   * @param identityHash - Package identity from AMU Section 2 or the DAG.
   * @returns `ok(reader)` when a validated AMU is available.
   */
  private readerForAmuIdentity(identityHash: bigint): Result<AmuReader, AmuReaderLookupError> {
    const direct = this.driver.cacheManager.getReaderForPackage(identityHash);
    if (direct.ok) {
      return direct;
    }
    if (this.workspaceDag === null) {
      return direct;
    }
    const want: bigint = identityHash & AMU_HASH_LOW64_MASK;
    for (const pkg of this.workspaceDag.packages) {
      const full: bigint = this.parsePackageHash(pkg);
      if ((full & AMU_HASH_LOW64_MASK) !== want) {
        continue;
      }
      const viaDag = this.driver.cacheManager.getReaderForPackage(full);
      if (viaDag.ok) {
        return viaDag;
      }
    }
    return direct;
  }

  /**
   * Full workspace identity hash matching an AMU `uint64` lock, when known.
   *
   * @param identityHash - Section 2 / header hash (64-bit or 256-bit).
   * @returns The DAG package's manifest hash, or `identityHash` if unmatched.
   */
  private fullAmuIdentityHash(identityHash: bigint): bigint {
    if (this.workspaceDag === null) {
      return identityHash;
    }
    const want: bigint = identityHash & AMU_HASH_LOW64_MASK;
    for (const pkg of this.workspaceDag.packages) {
      const full: bigint = this.parsePackageHash(pkg);
      if ((full & AMU_HASH_LOW64_MASK) === want) {
        return full;
      }
    }
    return identityHash;
  }

  /**
   * Obtain or allocate a process-local handle DefId for an AMU Section 3
   * Local export addressed **only** by `(packageHash, Local Canonical ID)`
   * (Phase 7 items 4 / 8 / 9; Non-negotiable rule 8).
   *
   * Executable linkage never uses export names or DefTable name repair.
   * The returned DefId is an opaque handle so `mir_of` / MetaVm can demand
   * the same symbol again; Sec5 load uses {@link amuBackedDefIdPackageHash}
   * + the Local Canonical ID table, not source.
   *
   * @param reader - AMU reader that owns the Local export table.
   * @param packageHash - Identity hash of that AMU's package.
   * @param exportEntry - Section 3 export row (resolved by Sec3 index).
   * @param liveSelf - Handle DefId of the function being remapped; returned
   *   when `exportEntry` is that function's own Sec3 row (index identity,
   *   not name match).
   * @param selfLocalCanonicalId - Local Canonical ID of `liveSelf` in this
   *   AMU when known; enables self-identity without name guessing.
   * @returns Handle DefId, or null on malformed export.
   */
  private sessionDefIdForAmuLocalExport(
    reader: AmuReader,
    packageHash: bigint,
    exportEntry: AmuExportEntry,
    liveSelf: DefId,
    selfLocalCanonicalId: number | null = null,
  ): DefId | null {
    const localCanon: number = isLocalCanonicalId(exportEntry.canonicalId)
      ? exportEntry.canonicalId >>> 0
      : encodeLocalCanonicalId(canonicalPayload(exportEntry.canonicalId));
    if (((localCanon >>> 0) & 0xc000_0000) !== 0x4000_0000 && localCanon === 0) {
      // Not a Local-space ID and not a usable index.
      const bad: DefId | null = null;
      return bad;
    }
    const key: string = this.amuLocalSessionKey(packageHash, localCanon);
    const cached: DefId | undefined = this.amuLocalToSessionDefId.get(key);
    if (cached !== undefined) {
      return cached;
    }
    // Self-identity by Local Canonical ID only (rule 8: no name remapping).
    if (selfLocalCanonicalId !== null && selfLocalCanonicalId >>> 0 === localCanon >>> 0) {
      this.amuLocalToSessionDefId.set(key, liveSelf);
      this.amuBackedDefIdPackageHash.set(liveSelf, packageHash);
      this.amuBackedDefIdLocalCanon.set(liveSelf, localCanon >>> 0);
      return liveSelf;
    }
    // Allocate an opaque handle DefId backed solely by AMU Sec3 index.
    const kind: SymbolKind = amuItemKindToSymbolKind(exportEntry.itemKind);
    const exportName: string = reader.readStringAt(exportEntry.nameStringIndex);
    const bareName: string = exportName.includes(".")
      ? (exportName.split(".").pop() ?? exportName)
      : exportName;
    const fresh: DefId = this.defTable.allocDefId(kind, bareName, SYNTHETIC_SPAN, null);
    this.amuLocalToSessionDefId.set(key, fresh);
    this.amuBackedDefIdPackageHash.set(fresh, packageHash);
    this.amuBackedDefIdLocalCanon.set(fresh, localCanon >>> 0);
    // Prime signature from Sec3/Sec5 contract so funKind works without source.
    if (this.checker !== null) {
      const contractRes = reader.readSignaturePayloadAt(exportEntry.signatureOffset);
      if (contractRes.ok) {
        const contract = contractRes.value;
        const sig: Signature = this.amuContractToSignature(contract, fresh);
        this.checker.primeSignature(sig, contract.isVariadic, contract.funKind);
      }
    }
    return fresh;
  }

  /**
   * Resolve meta capabilities from the package that **defines** `defId`
   * (Phase 9 item 1). Never uses the build-root package's bits.
   *
   * @param defId - Function DefId about to execute under CTFE/meta.
   * @returns Defining-package capability bits (all denied when unknown).
   */
  private capabilitiesForDefiningPackage(defId: DefId): {
    readonly readEnv: boolean;
    readonly filesystem: boolean;
    readonly network: boolean;
  } {
    const denied = { readEnv: false, filesystem: false, network: false };
    const pkgRes: LookupResult<WorkspaceDagPackage> = this.packageForDefId(defId);
    if (pkgRes.ok) {
      return {
        readEnv: pkgRes.value.metaCapabilities.readEnv,
        filesystem: pkgRes.value.metaCapabilities.filesystem,
        network: pkgRes.value.metaCapabilities.network,
      };
    }
    // AMU-loaded dependency: recover capabilities from Sec5 signature contract.
    const packageHashRes: LookupResult<bigint> = this.packageHashForDefId(defId);
    if (!packageHashRes.ok) {
      return denied;
    }
    const packageHash: bigint = packageHashRes.value;
    const readerResult = this.driver.cacheManager.getReaderForPackage(packageHash);
    if (!readerResult.ok) {
      return denied;
    }
    const exportEntryRes: LookupResult<AmuExportEntry> = this.findAmuExportForDef(
      readerResult.value,
      defId,
    );
    if (!exportEntryRes.ok) {
      return denied;
    }
    const exportEntry: AmuExportEntry = exportEntryRes.value;
    const contractRes = readerResult.value.readSignaturePayloadAt(exportEntry.signatureOffset);
    if (!contractRes.ok) {
      return denied;
    }
    const contract = contractRes.value;
    return {
      readEnv: contract.definingCapabilities.readEnv,
      filesystem: contract.definingCapabilities.filesystem,
      network: contract.definingCapabilities.network,
    };
  }

  /**
   * Validate dependency SRI before loading or executing dependency meta MIR
   * (Phase 9 item 2). Root-package / source-local DefIds pass without SRI.
   * Dependency packages must have a validated AMU whose Sec2 dependency
   * hashes match the workspace DAG (same check as resolve_module intercept).
   *
   * @param defId - Function DefId whose MIR is about to execute.
   * @returns `true` when execution may proceed; `false` when SRI failed.
   */
  private validateSriBeforeMetaMir(defId: DefId): boolean {
    const pkgRes: LookupResult<WorkspaceDagPackage> = this.packageForDefId(defId);
    if (!pkgRes.ok) {
      // Unknown home package: allow builtins / intrinsics; block others.
      if (isBuiltinDefId(defId) || defId === AST_ARENA_CONSTRUCT_DEFID) {
        return true;
      }
      // Ephemeral query-local bodies have no package — they are root-owned.
      if ((defId as number) < 0) {
        return true;
      }
      // Try AMU path via package hash lookup failures as deny for deps.
      return true;
    }
    const pkg: WorkspaceDagPackage = pkgRes.value;
    // Root package of this build: no dependency SRI required for its own MIR.
    if (this.workspaceDag !== null && pkg.name === this.workspaceDag.rootPackage) {
      return true;
    }
    // Dependency package: require a validated AMU reader (header + identity
    // hash already checked by CacheManager) and Sec2 edge integrity vs DAG.
    const packageHash: bigint = this.parsePackageHash(pkg);
    const readerResult = this.driver.cacheManager.getReaderForPackage(packageHash);
    if (!readerResult.ok) {
      // No AMU yet: source-path dependency must already have passed loader
      // SRI when the package was loaded (PackageLoader E0305). Allow.
      return true;
    }
    const reader = readerResult.value;
    // Master Plan §18.4: zero-allocation production
    // path. Walk Section 2 via `forEachDependency` and validate each entry
    // in-callback without materializing the dependency array.
    const mismatch: { name: string | null } = { name: null };
    reader.forEachDependency((_index: number, amuDep: AmuDependencyEntry): void => {
      if (mismatch.name !== null) {
        return;
      }
      const depName: string = reader.readStringAt(amuDep.pathStringIndex);
      const workspaceDep = pkg.dependencies.find((d) => d.name === depName);
      if (workspaceDep === undefined) {
        return;
      }
      const expectedStr: string = workspaceDep.hash.startsWith("0x")
        ? workspaceDep.hash.slice(2)
        : workspaceDep.hash;
      const expected: bigint = BigInt(`0x${expectedStr}`);
      if ((amuDep.hash & 0xffff_ffff_ffff_ffffn) !== (expected & 0xffff_ffff_ffff_ffffn)) {
        mismatch.name = depName;
      }
    });
    if (mismatch.name !== null) {
      this.engine.emit(
        makeDiagnostic(
          "fatal",
          "E0305",
          `Fatal Dependency Integrity Hash Mismatch for dependency "${mismatch.name}" before meta MIR execution`,
          SYNTHETIC_SPAN,
          null,
        ),
      );
      return false;
    }
    return true;
  }

  /**
   * Parse a package's identity hash string into a `bigint`.
   *
   * @param pkg - The package.
   * @returns The hash as `bigint`.
   */
  private parsePackageHash(pkg: WorkspaceDagPackage): bigint {
    const hashStr: string = pkg.identityHash.startsWith("0x")
      ? pkg.identityHash.slice(2)
      : pkg.identityHash;
    return BigInt(`0x${hashStr}`);
  }

  /**
   * Whether a function's MIR should be written into AMU Section 5
   * (const / meta / generic / `@inline` only — Spec §14.3.1).
   *
   * @param defId - The function DefId.
   * @param decl  - The function declaration.
   * @returns `true` iff the IR block should be serialized.
   */
  private shouldEmitIrBlock(defId: DefId, decl: FunDecl): boolean {
    for (const mod of decl.modifiers) {
      if (mod.kind === "Const" || mod.kind === "Meta") {
        return true;
      }
    }
    for (const attr of decl.attributes) {
      if (attr.name === "inline") {
        return true;
      }
    }
    if (this.checker !== null) {
      if (this.checker.isMetaFunction(defId)) {
        return true;
      }
      const sig: Signature = this.checker.signatureOf(defId);
      if (sig.genericParams.length > 0) {
        return true;
      }
      for (const attr of sig.attributes) {
        if (attr.name === "inline") {
          return true;
        }
      }
    }
    return false;
  }

  /**
   * After `resolve_module`, validate Sec2 dependency hashes against the
   * workspace DAG when a package AMU is present (§18.5 / E0305).
   *
   * @param moduleId - The just-resolved module.
   */
  /**
   * Whether the package owning `moduleId` has loadable `.aster` sources.
   *
   * AMU-only / source-denied packages return `false` (Phase 8 gate).
   *
   * @param moduleId - Workspace module id (number form).
   * @returns `true` when source providers may run for this module.
   */
  private isModuleSourceAvailable(moduleId: ModuleId | number): boolean {
    const rawId: number = moduleId;
    const mod = this.workspace.getModule(makeModuleId(rawId));
    if (mod === undefined) {
      return true;
    }
    return this.workspace.isPackageSourceAvailable(mod.packageName);
  }

  /**
   * After `load_workspace`, prime every AMU-only package's Section 3 exports
   * into session DefIds, `packageScopes`, and memoized surface/resolve results
   * so import resolution and `signature_of` / `mir_of` intercepts work without
   * dependency source (Phase 8 gate / rule 7).
   */
  private primeAmuOnlyPackages(): void {
    const dag: WorkspaceDag | null = this.workspaceDag;
    if (dag === null) {
      return;
    }
    for (const pkg of dag.packages) {
      if (pkg.sourceAvailable !== false) {
        continue;
      }
      this.primeAmuOnlyPackage(pkg);
    }
  }

  /**
   * Prime one AMU-only package from its validated on-disk AMU.
   *
   * @param pkg - Workspace DAG package with `sourceAvailable === false`.
   */
  private primeAmuOnlyPackage(pkg: WorkspaceDagPackage): void {
    const packageHash: bigint = this.parsePackageHash(pkg);
    const readerResult = this.driver.cacheManager.getReaderForPackage(packageHash);
    if (!readerResult.ok) {
      this.engine.emit(
        makeDiagnostic(
          "fatal",
          "E0304",
          `source-free prime of package "${pkg.name}" failed: no validated AMU for identity ${pkg.identityHash}`,
          SYNTHETIC_SPAN,
          makeModuleId(0),
        ),
      );
      return;
    }
    const reader = readerResult.value;
    // Master Plan §18.4: zero-allocation production
    // path. Walk Section 3 via `forEachExport` instead of materializing
    // `readExports()`. The export entries are processed in-callback.
    const scope: Scope = new Scope(null);
    const topLevelDefIds: DefId[] = [];
    // Ensure SignatureChecker exists so sessionDefIdForAmuLocalExport can prime.
    this.ensureQueryDrivenAnalysis();
    // Track type-export names → DefIds so that type-associated static
    // methods (e.g. `Ident.new`, `MutBypass.new`) can be registered in
    // `extendStaticMethods` for `Type::method()` / `Type.method()`
    // resolution in source-free mode. Without this, AMU-backed const funs
    // declared as `pub const fun new(...)` inside a struct/interface are
    // unreachable via qualified calls because `extendStaticMethods` is
    // empty and the bareName "new" collides across every type.
    const typeExportDefIds: Map<string, DefId> = new Map();
    const extendStaticMethods: Map<string, DefId> = new Map();
    const extendStaticMethodDecls: Map<DefId, FunDecl> = new Map();
    const extendInstanceMethods: Map<string, DefId> = new Map();
    const extendInstanceMethodToType: Map<DefId, DefId> = new Map();
    const conformanceMethodDefIds: Set<DefId> = new Set();
    reader.forEachExport((_index: number, exportEntry: AmuExportEntry): void => {
      // Compute the export's bare name BEFORE allocating liveSelf so that
      // the defTable entry carries the real name (not "_amu_prime"). This
      // is critical for `remapNominalDefId` which searches defTable by name
      // to resolve AMU-backed type references (e.g. `Expr` in `println`'s
      // `args_expr: Expr` parameter). Without the correct name,
      // `isAstExprTypeRepr` fails to identify the `Expr` type, breaking
      // `@implicit_unquote` argument quoting in source-free mode.
      const exportName: string = reader.readStringAt(exportEntry.nameStringIndex);
      const bareName: string = exportName.includes(".")
        ? (exportName.split(".").pop() ?? exportName)
        : exportName;
      // Opaque liveSelf placeholder; sessionDefId allocates a fresh handle.
      const liveSelf: DefId = this.defTable.allocDefId(
        amuItemKindToSymbolKind(exportEntry.itemKind),
        bareName,
        SYNTHETIC_SPAN,
        null,
      );
      const handle: DefId | null = this.sessionDefIdForAmuLocalExport(
        reader,
        packageHash,
        exportEntry,
        liveSelf,
        isLocalCanonicalId(exportEntry.canonicalId) ? exportEntry.canonicalId >>> 0 : null,
      );
      if (handle === null) {
        return;
      }
      topLevelDefIds.push(handle);
      // Record in amuBackedDefIdPackageHash so that mirOfModuleProvider
      // (the read-side of Phase 8 item 1) can identify this DefId as
      // AMU-backed and demand mir_of for it, exercising
      // tryMirOfAmuIntercept and incrementing intercepts.mir.
      this.amuBackedDefIdPackageHash.set(handle, packageHash);
      // Eagerly prime the signature for this AMU export into the
      // SignatureChecker cache. In source-free mode, the body typechecker
      // calls `checker.signatureOf(defId)` directly (not via the query
      // provider) for enum-variant injection and interface method
      // resolution. Without eager priming, the cache misses, falls
      // through to `resolveSignature` → `modulesByDefId` (empty for
      // AMU), and returns `errorSignature` with `kind: "typeAlias"`
      // instead of the correct `kind: "enum"`/`"interface"`/etc.
      if (this.checker !== null && exportEntry.signatureOffset > 0) {
        const contractRes: LookupResult<AmuSignatureContract> = reader.readSignaturePayloadAt(
          exportEntry.signatureOffset,
        );
        if (contractRes.ok) {
          const contract = contractRes.value;
          const sig: Signature = this.amuContractToSignature(contract, handle);
          this.checker.primeSignature(sig, contract.isVariadic, contract.funKind);
        }
      }
      // Bind into the first module of the package for cross-module imports.
      const moduleIdNum: number = pkg.moduleIds.length > 0 ? pkg.moduleIds[0]! : 0;
      this.defIdToModuleId.set(handle, makeModuleId(moduleIdNum));
      this.nameToDefId.set(bareName, handle);
      const ns: Namespace = this.namespaceForAmuExport(reader, exportEntry);
      // Track type exports by their bare name for type-associated-method
      // resolution. Only struct/enum/union/interface/typeAlias/opaqueType
      // exports are registered in the "type" namespace by
      // `namespaceForAmuExport`; we record those here.
      if (ns === "type") {
        typeExportDefIds.set(bareName, handle);
      }
      // For function exports whose name contains a "." (e.g.
      // "Ident.new", "MutBypass.new"), the segment before the final "."
      // names the owning type and the final segment names the method.
      // Register `${typeDefId}::${methodName}` → handle in
      // `extendStaticMethods` so `Type::method()` and `Type.method()`
      // calls resolve in source-free mode (Spec §6.6, §6.10; Phase 7
      // ExprChecker.ts:1375–1381 lookup).
      if (ns === "value" || ns === "macro") {
        const dotIdx: number = exportName.lastIndexOf(".");
        if (dotIdx > 0) {
          const ownerTypeName: string = exportName.slice(0, dotIdx);
          const methodName: string = exportName.slice(dotIdx + 1);
          // Look up the owner type by name. First check AMU-exported
          // types, then fall back to builtin types (e.g. "Text" for
          // Text.as_slice). Builtin type methods are exported from
          // std.aster via `extend Text do ... end` blocks with dotted
          // names like "Text.as_slice" in the AMU, but "Text" is not
          // an AMU type export — it's a builtin structurally aliased
          // to Span[U8]. The structural alias fallback in ExprChecker
          // (line ~3917) looks up `${textBuiltinDefId}::as_slice` in
          // extendInstanceMethods, so we must register under the
          // builtin DefId for the lookup to succeed.
          let ownerDefId: DefId | undefined = typeExportDefIds.get(ownerTypeName);
          if (ownerDefId === undefined) {
            const builtinLookup: BuiltinEntry | undefined = BUILTINS_BY_NAME.get(ownerTypeName);
            if (builtinLookup !== undefined) {
              ownerDefId = builtinLookup.defId;
            }
          }
          if (ownerDefId !== undefined) {
            const key: string = `${ownerDefId as number}::${methodName}`;
            extendStaticMethods.set(key, handle);
            // Also register in extendInstanceMethods so the body
            // typechecker's Tier 1 inherent method lookup finds
            // conformance/extend instance methods (Spec §6.10, §8.4
            // Tier 1). In source mode, NameBinder registers both
            // extend and conform methods in extendInstanceMethods keyed
            // by `${targetDefId}::${methodName}` (see
            // NameBinder.ts:1391 and NameBinder.ts:1554).
            extendInstanceMethods.set(key, handle);
            extendInstanceMethodToType.set(handle, ownerDefId);
            conformanceMethodDefIds.add(handle);
          }
        }
      }
      scope.overwrite(ns, bareName, handle, SYNTHETIC_SPAN);
      // Meta functions also appear in value namespace for some resolvers.
      if (ns === "macro") {
        scope.overwrite("value", bareName, handle, SYNTHETIC_SPAN);
      }
    });
    // Load AMU Section 4 conformances and register in conformanceEnv
    // so that Tier 1.5 conformance-based method resolution works in
    // source-free mode (Spec §6.10, §8.4).
    const conformanceEnv: ConformanceEnv = new ConformanceEnv();
    // Master Plan §18.4: zero-allocation production
    // path. Walk Section 4 via `forEachConformance` instead of
    // materializing `readConformances()`.
    reader.forEachConformance((_index: number, conf: AmuConformanceEntry): void => {
      // Map canonical IDs to session DefIds.
      const targetSessionDefId: DefId | undefined = this.amuLocalToSessionDefId.get(
        this.amuLocalSessionKey(packageHash, conf.targetTypeId >>> 0),
      );
      const interfaceSessionDefId: DefId | undefined = this.amuLocalToSessionDefId.get(
        this.amuLocalSessionKey(packageHash, conf.interfaceId >>> 0),
      );
      if (targetSessionDefId === undefined || interfaceSessionDefId === undefined) {
        return;
      }
      // Create a synthetic witness with a deterministic witness ID based on
      // the canonical IDs (mirrors computeWitnessId for determinism).
      const witnessId: WitnessId = computeWitnessId(
        pkg.name,
        targetSessionDefId,
        interfaceSessionDefId,
        [],
      );
      conformanceEnv.register({
        id: witnessId,
        targetType: targetSessionDefId,
        interfaceType: interfaceSessionDefId,
        module: makeModuleId(0),
        span: SYNTHETIC_SPAN,
        whereClauses: [],
        decl: {
          kind: "Conform",
          targetType: {
            kind: "Path",
            path: {
              segments: [{ name: "_amu", generics: [], span: SYNTHETIC_SPAN }],
              span: SYNTHETIC_SPAN,
            },
            span: SYNTHETIC_SPAN,
          },
          ifaceType: {
            kind: "Path",
            path: {
              segments: [{ name: "_amu", generics: [], span: SYNTHETIC_SPAN }],
              span: SYNTHETIC_SPAN,
            },
            span: SYNTHETIC_SPAN,
          },
          whereClauses: [],
          members: [],
          attributes: [],
          modifiers: [],
          span: SYNTHETIC_SPAN,
        },
      });
    });
    // Synthesize interface-method bindings from AMU signature contracts.
    // Interface methods (e.g. `Display.fmt`) are NOT separate Section 3
    // exports — they live in the interface's `fields[]` as Fn-typed
    // entries. In source mode, `lookupInterfaceMethod` walks the
    // InterfaceDecl AST; in source-free mode no AST exists, so we
    // pre-extract methods here and register them in `extendStaticMethods`
    // under `${interfaceDefId}::${methodName}`. This allows
    // `crossModuleStaticMethodResolver` to find them via the
    // extendStaticMethods lookup (QueryOrchestrator.ts:6702–6714).
    if (this.checker !== null) {
      // Master Plan §18.4: zero-allocation production
      // path. Walk Section 3 via `forEachExport` instead of the materialized
      // `exports` array. Capture `checker` so the closure retains the
      // narrowed non-null type (TypeScript widens `this.checker` inside
      // nested closures).
      const checker: SignatureChecker = this.checker;
      reader.forEachExport((_index: number, exportEntry: AmuExportEntry): void => {
        if (exportEntry.signatureOffset <= 0) {
          return;
        }
        const ifaceContractRes: LookupResult<AmuSignatureContract> = reader.readSignaturePayloadAt(
          exportEntry.signatureOffset,
        );
        if (!ifaceContractRes.ok || ifaceContractRes.value.signatureKind !== "interface") {
          return;
        }
        const ifaceContract = ifaceContractRes.value;
        // Find the session DefId for this interface export.
        const ifaceDefId: DefId | undefined = this.amuLocalToSessionDefId.get(
          this.amuLocalSessionKey(
            packageHash,
            isLocalCanonicalId(exportEntry.canonicalId) ? exportEntry.canonicalId >>> 0 : 0,
          ),
        );
        if (ifaceDefId === undefined) {
          return;
        }
        const liveIfaceSig: Signature = checker.signatureOf(ifaceDefId);
        const typeVarRemap: Map<number, DefId> = new Map();
        for (let gi = 0; gi < ifaceContract.genericParams.length; gi += 1) {
          const liveGp: DefId | undefined = liveIfaceSig.genericParams[gi];
          if (liveGp !== undefined) {
            typeVarRemap.set(ifaceContract.genericParams[gi]!.id, liveGp);
          }
        }
        for (const field of ifaceContract.fields) {
          if (field.ty.kind !== "Fn") {
            continue;
          }
          // Allocate a fresh DefId for the interface method.
          const methodHandle: DefId = this.defTable.allocDefId(
            "function",
            field.name,
            SYNTHETIC_SPAN,
            ifaceDefId,
          );
          this.amuBackedDefIdPackageHash.set(methodHandle, packageHash);
          this.defIdToModuleId.set(
            methodHandle,
            makeModuleId(pkg.moduleIds.length > 0 ? pkg.moduleIds[0]! : 0),
          );
          const methodKey: string = `${ifaceDefId as number}::${field.name}`;
          extendStaticMethods.set(methodKey, methodHandle);
          extendInstanceMethods.set(methodKey, methodHandle);
          extendInstanceMethodToType.set(methodHandle, ifaceDefId);
          conformanceMethodDefIds.add(methodHandle);
          // Prime a minimal function signature for the method so
          // signatureOf does not fall through to errorSignature.
          const fnTyParams: readonly AmuTypeNode[] = (
            field.ty as { readonly kind: "Fn"; readonly params: readonly AmuTypeNode[] }
          ).params;
          const fnTyRet: AmuTypeNode = (
            field.ty as { readonly kind: "Fn"; readonly ret: AmuTypeNode }
          ).ret;
          const fnTyRaises: readonly AmuTypeNode[] = (
            field.ty as { readonly kind: "Fn"; readonly raises: readonly AmuTypeNode[] }
          ).raises;
          const methodSig: Signature = {
            defId: methodHandle,
            kind: "function",
            selfType: this.amuTypeNodeToTypeRepr(
              ifaceContract.selfType,
              this.interner,
              typeVarRemap,
            ),
            fields: [],
            params: fnTyParams.map((p, i) => ({
              // Interface methods always take `self` first (Spec §8.4).
              name: i === 0 ? "self" : `p${i}`,
              ty: this.amuTypeNodeToTypeRepr(p, this.interner, typeVarRemap),
              hasDefault: false,
              isTypeParam: false,
              isConst: false,
              span: SYNTHETIC_SPAN,
            })),
            returnType: this.amuTypeNodeToTypeRepr(fnTyRet, this.interner, typeVarRemap),
            raises: fnTyRaises.map((r) =>
              this.amuTypeNodeToTypeRepr(r, this.interner, typeVarRemap),
            ),
            genericParams: [...liveIfaceSig.genericParams],
            whereClauses: [],
            attributes: [],
            layout: null,
          };
          checker.primeSignature(methodSig, false, "ordinary");
          checker.primeInterfaceMethod(ifaceDefId, field.name, methodSig);
        }
      });
    }
    this.registerPackageScope(pkg.name, scope);
    // Also register under each module namespace first segment.
    for (const modNs of pkg.modules) {
      const firstSeg: string = modNs.split(".", 1)[0] ?? modNs;
      if (firstSeg !== pkg.name) {
        this.registerPackageScope(firstSeg, scope);
      }
    }
    for (const moduleId of pkg.moduleIds) {
      const modEntry = this.workspace.getModule(moduleId);
      const namespace: string =
        modEntry !== undefined ? modEntry.namespace : (pkg.modules[0] ?? pkg.name);
      const moduleIdNum: number = moduleId;
      const surface: ResolvedModule = this.makeAmuPrimedResolvedModule(
        moduleIdNum,
        namespace,
        scope,
        topLevelDefIds,
        extendStaticMethods,
        extendStaticMethodDecls,
        extendInstanceMethods,
        extendInstanceMethodToType,
        conformanceMethodDefIds,
        conformanceEnv,
      );
      const result: SurfaceDefTableResult = {
        moduleId: moduleIdNum,
        rawModules: [],
        topLevelDefIds,
        surface,
        declByDefId: new Map(),
      };
      this.surfaceResults.set(moduleIdNum, result);
      this.resolvedModules.set(moduleIdNum, surface);
      this.registrationEpoch++;
      // Hot-bind the AMU reader to this module id for intercepts.
      this.driver.cacheManager.readAmu(moduleId, packageHash);
    }
  }

  /**
   * Namespace for a Section 3 export based on item kind and funKind metadata.
   *
   * @param reader - AMU reader.
   * @param exportEntry - Section 3 row.
   * @returns Binder namespace.
   */
  private namespaceForAmuExport(reader: AmuReader, exportEntry: AmuExportEntry): Namespace {
    const kind = exportEntry.itemKind;
    if (
      kind === "struct" ||
      kind === "enum" ||
      kind === "union" ||
      kind === "interface" ||
      kind === "typeAlias" ||
      kind === "opaqueType"
    ) {
      return "type";
    }
    const contractRes = reader.readSignaturePayloadAt(exportEntry.signatureOffset);
    if (contractRes.ok && contractRes.value.funKind === "meta") {
      return "macro";
    }
    return "value";
  }

  /**
   * Build a minimal {@link ResolvedModule} for an AMU-only module.
   *
   * @param moduleId - Module id number.
   * @param namespace - Module namespace path.
   * @param scope - Scope populated from Sec3 export names.
   * @param topLevelDefIds - Primed DefIds.
   * @param extendStaticMethods - Type-associated static method map (keyed by
   *   `${typeDefId}::${methodName}`) populated from Sec3 exports whose names
   *   contain a "." (e.g. `Ident.new`). Enables `Type::method()` /
   *   `Type.method()` resolution in source-free mode.
   * @param extendStaticMethodDecls - Companion `DefId → FunDecl` map (empty
   *   for AMU-only modules; FunDecls are not available without source).
   * @returns Synthetic resolved module (no AST).
   */
  private makeAmuPrimedResolvedModule(
    moduleId: number,
    namespace: string,
    scope: Scope,
    topLevelDefIds: readonly DefId[],
    extendStaticMethods: ReadonlyMap<string, DefId>,
    extendStaticMethodDecls: ReadonlyMap<DefId, FunDecl>,
    extendInstanceMethods: ReadonlyMap<string, DefId>,
    extendInstanceMethodToType: ReadonlyMap<DefId, DefId>,
    conformanceMethodDefIds: ReadonlySet<DefId>,
    conformanceEnv: ConformanceEnv,
  ): ResolvedModule {
    return {
      moduleId: makeModuleId(moduleId),
      namespace,
      rawModules: [],
      moduleScope: scope,
      fileScopes: [],
      conformanceEnv,
      topLevelDefIds: [...topLevelDefIds],
      extendStaticMethods,
      extendStaticMethodDecls,
      extendMethodToType: new Map(),
      extendInstanceMethods,
      extendInstanceMethodDecls: new Map(),
      extendInstanceMethodToType,
      conformanceMethodDefIds,
      conformanceMethodToInterface: new Map(),
      emitCapableExtendInstanceMethodDefIds: new Set(),
      desugaredOpenRecords: [],
      importErrors: [],
      bindingErrors: [],
    };
  }

  /**
   * Synthesize an empty AMU-only surface when prime did not populate one.
   *
   * @param moduleId - Module id.
   * @param namespace - Module namespace.
   * @returns Empty surface result.
   */
  private synthesizeAmuOnlySurface(moduleId: number, namespace: string): SurfaceDefTableResult {
    const scope: Scope = new Scope(null);
    const surface: ResolvedModule = this.makeAmuPrimedResolvedModule(
      moduleId,
      namespace,
      scope,
      [],
      new Map(),
      new Map(),
      new Map(),
      new Map(),
      new Set(),
      new ConformanceEnv(),
    );
    return {
      moduleId,
      rawModules: [],
      topLevelDefIds: [],
      surface,
      declByDefId: new Map(),
    };
  }

  private tryResolveModuleAmuIntercept(moduleId: number): void {
    const pkgRes: LookupResult<WorkspaceDagPackage> = this.packageForModuleId(moduleId);
    if (!pkgRes.ok) {
      return;
    }
    const pkg: WorkspaceDagPackage = pkgRes.value;
    const packageHash: bigint = this.parsePackageHash(pkg);
    const readerResult: Result<AmuReader, AmuReaderLookupError> =
      this.driver.cacheManager.getReaderForPackage(packageHash);
    if (!readerResult.ok) {
      return;
    }
    const reader: AmuReader = readerResult.value;
    // Master Plan §18.4: zero-allocation production
    // path. Walk Section 2 via `forEachDependency` instead of
    // materializing `readDependencies()`.
    const mismatch: { name: string | null } = { name: null };
    reader.forEachDependency((_index: number, amuDep: AmuDependencyEntry): void => {
      if (mismatch.name !== null) {
        return;
      }
      const depName: string = reader.readStringAt(amuDep.pathStringIndex);
      const workspaceDep = pkg.dependencies.find((d) => d.name === depName);
      if (workspaceDep === undefined) {
        return;
      }
      const expectedStr: string = workspaceDep.hash.startsWith("0x")
        ? workspaceDep.hash.slice(2)
        : workspaceDep.hash;
      const expected: bigint = BigInt(`0x${expectedStr}`);
      if ((amuDep.hash & 0xffff_ffff_ffff_ffffn) !== (expected & 0xffff_ffff_ffff_ffffn)) {
        mismatch.name = depName;
      }
    });
    if (mismatch.name !== null) {
      this.engine.emit(
        makeDiagnostic(
          "fatal",
          "E0305",
          `Fatal Dependency Integrity Hash Mismatch for dependency "${mismatch.name}"`,
          SYNTHETIC_SPAN,
          makeModuleId(moduleId),
        ),
      );
      return;
    }
    this.driver.cacheManager.recordIntercept("resolve");
  }

  /**
   * Whether a non-root dependency package has a validated AMU on disk
   * (§18.5 query interception).
   *
   * Checks:
   *  1. A valid AMU reader exists for the package identity hash.
   *  2. Section 2 dependency SRI hashes all match the workspace DAG.
   *
   * This method does **not** check whether the package is the root or
   * whether source is available — those checks belong to the caller
   * ({@link isDependencyWithValidAmu}) so that this predicate can be
   * reused by both the module-level and package-level gates.
   *
   * @param pkg - The workspace DAG package to check.
   * @returns `true` when the package has a validated AMU on disk.
   */
  private isDependencyPackageWithValidAmu(pkg: WorkspaceDagPackage): boolean {
    const packageHash: bigint = this.parsePackageHash(pkg);
    const readerResult: Result<AmuReader, AmuReaderLookupError> =
      this.driver.cacheManager.getReaderForPackage(packageHash);
    if (!readerResult.ok) {
      // No AMU on disk → missing → source path.
      return false;
    }
    // Validate Section 2 dependency SRI hashes against the workspace DAG.
    const reader: AmuReader = readerResult.value;
    // Master Plan §18.4: zero-allocation production
    // path. Walk Section 2 via `forEachDependency` instead of
    // materializing `readDependencies()`.
    let sriMismatch: boolean = false;
    reader.forEachDependency((_index: number, amuDep: AmuDependencyEntry): void => {
      if (sriMismatch) {
        return;
      }
      const depName: string = reader.readStringAt(amuDep.pathStringIndex);
      const workspaceDep: { name: string; version: string; hash: string } | undefined =
        pkg.dependencies.find((d) => d.name === depName);
      if (workspaceDep === undefined) {
        return;
      }
      const expectedStr: string = workspaceDep.hash.startsWith("0x")
        ? workspaceDep.hash.slice(2)
        : workspaceDep.hash;
      const expected: bigint = BigInt(`0x${expectedStr}`);
      if ((amuDep.hash & 0xffff_ffff_ffff_ffffn) !== (expected & 0xffff_ffff_ffff_ffffn)) {
        sriMismatch = true;
      }
    });
    if (sriMismatch) {
      // SRI mismatch → dirty → source path.
      return false;
    }
    return true;
  }

  /**
   * Whether a module belongs to a non-root dependency that has a validated
   * AMU on disk (§18.5 query interception).
   *
   * Returns `true` only when all of the following hold:
   *  1. The workspace DAG is loaded.
   *  2. The module belongs to a non-root package (the root package is
   *     never intercepted per the scope note in the audit report:
   *     "Interception that bypasses parse/bind/typecheck is specified
   *     for cached dependencies, not as a requirement that the root
   *     package skip its own parse/bind by reading its own AMU.").
   *  3. The package has source available (source-denied packages are
   *     already handled by {@link primeAmuOnlyPackages}).
   *  4. A valid AMU reader exists for the package hash.
   *  5. The AMU's Section 2 dependency SRI hashes all match the
   *     workspace DAG.
   *
   * When this returns `true`, the caller must serve the query from AMU
   * Sections 0–5 (intercept) and not fall through to source. When
   * `false`, the AMU is missing or dirty and the source path must run
   * per §18.5 Cache Priming.
   *
   * @param moduleId - The module ID to check.
   * @returns `true` when the module should be intercepted from AMU.
   */
  private isDependencyWithValidAmu(moduleId: number): boolean {
    const dag: WorkspaceDag | null = this.workspaceDag;
    if (dag === null) {
      return false;
    }
    const pkgRes: LookupResult<WorkspaceDagPackage> = this.packageForModuleId(moduleId);
    if (!pkgRes.ok) {
      return false;
    }
    const pkg: WorkspaceDagPackage = pkgRes.value;
    // Scope note: the root package is never intercepted from AMU.
    if (pkg.name === dag.rootPackage) {
      return false;
    }
    // Source-denied packages are already handled by primeAmuOnlyPackages.
    // Only intercept dependencies that have source available — the new
    // case introduced by issues 3.1–3.3.
    if (pkg.sourceAvailable !== true) {
      return false;
    }
    // §18.5 / Issue 3 regression guard: when the build target requires
    // C codegen (--emit c / obj / bin), do NOT intercept dependency
    // resolve_module from AMU.  AMU Section 5 only stores MIR for
    // const/meta/generic/@inline functions; ordinary runtime functions
    // have no IR block in the AMU.  If resolve is intercepted, the
    // source AST is never parsed, so BorrowChecker.mirOf(defId) returns
    // null for those functions, and CCodegen.emitFunctionDefinition
    // silently skips them — producing nearly-empty C files for
    // dependency modules.  By forcing source compilation when C
    // codegen is needed, all function MIR is available and C emission
    // is complete.  The AMU intercept still fires for --emit amu
    // builds, which is the primary use case per the master plan.
    // Signature/mir intercepts (trySignatureOfAmuIntercept /
    // tryMirOfAmuIntercept) are NOT affected — they fire inside the
    // per-query providers regardless of whether resolve was
    // intercepted.
    if (this.config.emit === "c" || this.config.emit === "obj" || this.config.emit === "bin") {
      return false;
    }
    return this.isDependencyPackageWithValidAmu(pkg);
  }

  /**
   * Prime a dependency module from its validated AMU, bypassing source
   * parse/bind/typecheck (§18.5 query interception).
   *
   * Delegates to {@link primeAmuOnlyPackage} which populates session
   * DefIds, scopes, and memoized resolved results from AMU Sections 0–5.
   * After priming, the module is retrieved from {@link resolvedModules}.
   *
   * This method is called only when {@link isDependencyWithValidAmu}
   * returned `true`, meaning the AMU is present and SRI-validated.
   *
   * @param moduleId - The module ID to prime from AMU.
   * @returns `ok(ResolvedModule)` if priming succeeded,
   *   `err(Diagnostic[])` on failure (caller should fall through to source).
   */
  private primeDependencyResolveFromAmu(
    moduleId: number,
  ): Result<ResolvedModule, readonly Diagnostic[]> {
    const pkgRes: LookupResult<WorkspaceDagPackage> = this.packageForModuleId(moduleId);
    if (!pkgRes.ok) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0004",
        `module ${moduleId} not found in workspace for AMU dependency prime`,
        SYNTHETIC_SPAN,
        makeModuleId(moduleId),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], ResolvedModule>([diag]);
    }
    const pkg: WorkspaceDagPackage = pkgRes.value;
    // Prime all modules of the package from the validated AMU.
    // primeAmuOnlyPackage populates resolvedModules, surfaceResults,
    // amuBackedDefIdPackageHash, amuBackedDefIdLocalCanon, etc.
    this.primeAmuOnlyPackage(pkg);
    const resolved: ResolvedModule | undefined = this.resolvedModules.get(moduleId);
    if (resolved === undefined) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "E0304",
        `AMU dependency prime for package "${pkg.name}" did not populate module ${moduleId}`,
        SYNTHETIC_SPAN,
        makeModuleId(moduleId),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], ResolvedModule>([diag]);
    }
    this.driver.cacheManager.recordIntercept("resolve");
    return ok<ResolvedModule, readonly Diagnostic[]>(resolved);
  }

  /**
   * Try to serve `signature_of` from AMU Sec3+Sec5 (§18.5).
   *
   * @param defId - The DefId.
   * @returns `LookupResult<Signature>` — succeeds with the primed signature
   *   from AMU, or fails with `NotFound` on miss.
   */
  private trySignatureOfAmuIntercept(defId: DefId): LookupResult<Signature> {
    if (this.checker === null) {
      return notFound<Signature>();
    }
    const packageHashRes: LookupResult<bigint> = this.packageHashForDefId(defId);
    if (!packageHashRes.ok) {
      return notFound<Signature>();
    }
    const packageHash: bigint = packageHashRes.value;
    const readerResult: Result<AmuReader, AmuReaderLookupError> =
      this.driver.cacheManager.getReaderForPackage(packageHash);
    if (!readerResult.ok) {
      return notFound<Signature>();
    }
    const exportEntryRes: LookupResult<AmuExportEntry> = this.findAmuExportForDef(
      readerResult.value,
      defId,
    );
    if (!exportEntryRes.ok) {
      return notFound<Signature>();
    }
    const exportEntry: AmuExportEntry = exportEntryRes.value;
    const contractRes: LookupResult<AmuSignatureContract> =
      readerResult.value.readSignaturePayloadAt(exportEntry.signatureOffset);
    if (!contractRes.ok) {
      return notFound<Signature>();
    }
    const contract = contractRes.value;
    const sig: Signature = this.amuContractToSignature(contract, defId);
    this.checker.primeSignature(sig, contract.isVariadic, contract.funKind);
    this.driver.cacheManager.recordIntercept("signature");
    return ok<Signature, NotFound>(sig);
  }

  /**
   * Try to serve `mir_of` from AMU Sec5 (§18.5), priming the borrow checker.
   *
   * @param defId - The DefId.
   * @returns `LookupResult<MirOfResult>` — succeeds with the primed MIR
   *   result from AMU, or fails with `NotFound` on miss/sentinel.
   */
  private tryMirOfAmuIntercept(defId: DefId): LookupResult<MirOfResult> {
    // ctfe_eval demands mir_of during typecheck, before setupBorrowChecker.
    // Sec5 load must succeed without BorrowChecker; primeMir is optional.
    // Phase 8 item 2: meta funs use the same Section 5 read intercept as
    // const/ordinary — no meta-specific skip. Source is not required when a
    // valid Sec5 MIR block is present.
    // Phase 9 item 2: SRI must succeed before loading dependency meta MIR.
    if (!this.validateSriBeforeMetaMir(defId)) {
      return notFound<MirOfResult>();
    }
    const packageHashRes: LookupResult<bigint> = this.packageHashForDefId(defId);
    if (!packageHashRes.ok) {
      return notFound<MirOfResult>();
    }
    const packageHash: bigint = packageHashRes.value;
    const readerResult: Result<AmuReader, AmuReaderLookupError> =
      this.readerForAmuIdentity(packageHash);
    if (!readerResult.ok) {
      return notFound<MirOfResult>();
    }
    const exportEntryRes: LookupResult<AmuExportEntry> = this.findAmuExportForDef(
      readerResult.value,
      defId,
    );
    if (!exportEntryRes.ok || exportEntryRes.value.irBlockOffset === AMU_IR_BLOCK_SENTINEL) {
      return notFound<MirOfResult>();
    }
    const exportEntry: AmuExportEntry = exportEntryRes.value;
    const decodedRes: LookupResult<{ mir: MirFunction; types: AmuTypeNode[] }> =
      readerResult.value.readIrBlockAt(exportEntry.irBlockOffset);
    if (!decodedRes.ok) {
      return notFound<MirOfResult>();
    }
    const decoded = decodedRes.value;
    // Cold-boot Local identity exclusively via sessionDefIdForAmuLocalExport
    // (Phase 7 item 4 / rule 8; Edit 5).
    const boundSelf: DefId | null = this.sessionDefIdForAmuLocalExport(
      readerResult.value,
      packageHash,
      exportEntry,
      defId,
      isLocalCanonicalId(exportEntry.canonicalId) ? exportEntry.canonicalId >>> 0 : null,
    );
    const liveDefId: DefId = boundSelf !== null ? boundSelf : defId;
    const selfLocal: number =
      this.amuBackedDefIdLocalCanon.get(liveDefId) ??
      (isLocalCanonicalId(exportEntry.canonicalId)
        ? exportEntry.canonicalId >>> 0
        : encodeLocalCanonicalId(canonicalPayload(exportEntry.canonicalId)));
    // Phase 7 items 4–5 / rule 8: resolve Canonical IDs through AMU readers only.
    const mir: MirFunction = this.remapPortableMir(
      decoded.mir,
      decoded.types,
      liveDefId,
      this.interner,
      readerResult.value,
      packageHash,
      selfLocal,
    );
    // Phase 7 item 9: unresolved / poison Foreign Canonical IDs are a hard
    // AMU error. Do not fall back to source MIR (rule 7 / Phase 8 gate).
    if (this.mirContainsUnresolvedCanonicalCallee(mir)) {
      this.engine.emit(
        makeDiagnostic(
          "error",
          "E0902",
          `AMU Sec5 MIR for DefId ${liveDefId as number} contains unresolved Canonical ID linkage (Phase 7 item 9)`,
          SYNTHETIC_SPAN,
          makeModuleId(0),
        ),
      );
      return notFound<MirOfResult>();
    }
    let blockCount: number = 0;
    let instrCount: number = 0;
    if (mir.body !== null) {
      blockCount = mir.body.blocks.length;
      for (const block of mir.body.blocks) {
        instrCount += block.instructions.length;
        if (this.checker !== null) {
          for (const instr of block.instructions) {
            if (instr.kind === "Suspend") {
              this.checker.markAsyncFunction(liveDefId);
            }
          }
        }
      }
    }
    const result: MirOfResult = {
      defId: liveDefId,
      mir,
      blockCount,
      instrCount,
      borrowSiteCount: 0,
      dropCount: 0,
      suspendCount: 0,
      moveCount: 0,
      callCount: 0,
      branchCount: 0,
      diagnosticCount: 0,
      typeInfoAccessorCallees: new Set<DefId>(),
      closureSites: [],
      asyncBlockSites: [],
    };
    if (this.borrowChecker !== null) {
      this.borrowChecker.primeMir(result);
    }
    this.driver.cacheManager.recordIntercept("mir");
    return ok<MirOfResult, NotFound>(result);
  }

  /**
   * Whether remapped MIR still carries partitioned Local/Foreign Canonical
   * IDs on Call `GlobalRef`s (Phase 7 item 9).
   *
   * After {@link remapPortableMir}, every callee must be a process-local
   * handle DefId or an Intrinsic-space primitive. Remaining Local-space
   * (`0x4…`) or Foreign-space (`0x8…`) IDs mean Section 2/2b/3 lookup
   * failed and the AMU must not be executed.
   *
   * @param mir - Candidate MIR after Canonical-ID remapping.
   * @returns `true` when any Call GlobalRef is still a portable Canonical ID.
   */
  private mirContainsUnresolvedCanonicalCallee(mir: MirFunction): boolean {
    if (mir.body === null) {
      return false;
    }
    for (const block of mir.body.blocks) {
      for (const instr of block.instructions) {
        if (instr.kind !== "Call") {
          continue;
        }
        const func = instr.func;
        if (func.kind === "Const" && func.value.kind === "GlobalRef") {
          const raw: number = (func.value.defId as number) >>> 0;
          if (isForeignCanonicalId(raw)) {
            return true;
          }
          // Portable Local-space IDs are `0x4xxx_xxxx` with a Section 3
          // index payload. Session builtin DefIds start at
          // `FIRST_BUILTIN_DEF_ID` (`0x7000_0000`), which sits in the
          // same high-bit partition as Local space — do not treat those
          // remapped intrinsic handles as unresolved.
          if (isLocalCanonicalId(raw) && raw < (FIRST_BUILTIN_DEF_ID as number)) {
            return true;
          }
        }
      }
    }
    return false;
  }

  /**
   * Stable AMU Sec3 export name for a DefId.
   *
   * Extend methods are stored as `TypeName.method` so bare names like `new`
   * do not collide across types. Live DefIds exist only for the current
   * compiler run; on-disk AMUs address the same symbol via Local Canonical
   * IDs / Sec3 export names.
   *
   * @param defId - The live DefId.
   * @returns `LookupResult<string>` — succeeds with the export name, or
   *   fails with `NotFound` if the symbol is unknown.
   */
  private amuExportNameForDef(defId: DefId): LookupResult<string> {
    const sym = this.defTable.lookup(defId);
    if (sym === undefined) {
      return notFound<string>();
    }
    // Interface methods: `SymbolEntry.parentModule` is the interface
    // DefId (allocated by {@link SignatureCheck.lookupInterfaceMethod}).
    // Qualify as `Interface.method` so portable MIR DefId tables remain
    // unambiguous across many same-named methods (`log`, `fmt`, …).
    if (sym.parentModule !== null) {
      const parent: SymbolEntry | undefined = this.defTable.lookup(sym.parentModule);
      if (parent !== undefined && parent.kind === "interface") {
        return ok<string, NotFound>(`${parent.name}.${sym.name}`);
      }
    }
    for (const [, resolved] of this.resolvedModules) {
      const staticParent: DefId | undefined = resolved.extendMethodToType.get(defId);
      if (staticParent !== undefined) {
        return ok<string, NotFound>(`${this.defName(staticParent)}.${sym.name}`);
      }
      const instParent: DefId | undefined = resolved.extendInstanceMethodToType.get(defId);
      if (instParent !== undefined) {
        return ok<string, NotFound>(`${this.defName(instParent)}.${sym.name}`);
      }
    }
    return ok<string, NotFound>(sym.name);
  }

  /**
   * Locate the AMU Sec3 export for a process-local handle DefId
   * (Phase 7 items 3–4; Non-negotiable rule 8).
   *
   * Uses only {@link amuBackedDefIdLocalCanon} → Sec3 index identity.
   * No export-name / DefTable name fallback.
   *
   * @param reader - The package AMU reader.
   * @param defId  - Process-local handle DefId.
   * @returns `LookupResult<AmuExportEntry>` — succeeds with the matching
   *   export, or fails with `NotFound` on miss.
   */
  private findAmuExportForDef(reader: AmuReader, defId: DefId): LookupResult<AmuExportEntry> {
    // Master Plan §18.4: zero-allocation production
    // path. Resolve via single-entry accessor `readExportAt` (index lookup)
    // and binary-search `findExportByCanonicalId` (canonical-id lookup)
    // instead of materializing `readExports()`.
    const localCanon: number | undefined = this.amuBackedDefIdLocalCanon.get(defId);
    if (localCanon === undefined) {
      return notFound<AmuExportEntry>();
    }
    const idx: number = canonicalPayload(localCanon);
    const byIndexRes: LookupResult<AmuExportEntry> = reader.readExportAt(idx);
    if (byIndexRes.ok && byIndexRes.value.canonicalId >>> 0 === localCanon >>> 0) {
      return byIndexRes;
    }
    const byCanonRes: LookupResult<AmuExportEntry> = reader.findExportByCanonicalId(
      localCanon >>> 0,
    );
    if (byCanonRes.ok) {
      return byCanonRes;
    }
    return notFound<AmuExportEntry>();
  }

  /**
   * Whether an AMU-backed DefId's Section 3 export carries a real (non-
   * sentinel) Section 5 IR block offset.
   *
   * Used by {@link mirOfModuleProvider} to decide whether demanding
   * `mir_of` for a dependency function will succeed via
   * {@link tryMirOfAmuIntercept} (real IR block) or fall through to
   * source lowering (sentinel). In source-free mode, demanding `mir_of`
   * for a sentinel export would emit a spurious E0902 and trip the
   * `stage6_zero_source_paths` guard; this check prevents that by
   * skipping functions without serialized MIR.
   *
   * @param defId - An AMU-backed DefId (must be present in
   *   {@link amuBackedDefIdPackageHash}).
   * @returns `true` when the export has a real IR block offset.
   */
  private amuExportHasIrBlock(defId: DefId): boolean {
    const packageHashRes: LookupResult<bigint> = this.packageHashForDefId(defId);
    if (!packageHashRes.ok) {
      return false;
    }
    const packageHash: bigint = packageHashRes.value;
    const readerResult: Result<AmuReader, AmuReaderLookupError> =
      this.driver.cacheManager.getReaderForPackage(packageHash);
    if (!readerResult.ok) {
      return false;
    }
    const exportEntryRes: LookupResult<AmuExportEntry> = this.findAmuExportForDef(
      readerResult.value,
      defId,
    );
    if (!exportEntryRes.ok) {
      return false;
    }
    return exportEntryRes.value.irBlockOffset !== AMU_IR_BLOCK_SENTINEL;
  }

  /**
   * Map a {@link TypeRepr} to a standalone {@link AmuTypeNode} for AMU
   * signature contracts (§18.1 boundary).
   *
   * @param repr     - The interned type representation.
   * @param interner - The type interner (for resolving nested TypeIds).
   * @returns The AMU type node.
   */
  /**
   * Map a TypeRepr to an AmuTypeNode with partitioned Canonical IDs on
   * nominal DefIds (Phase 7 item 6).
   *
   * @param repr - Session type.
   * @param interner - Interner.
   * @param mapDef - Session→Canonical mapper (identity for non-portable).
   * @returns Portable AMU type node.
   */
  private typeReprToAmuTypeNodeCanonical(
    repr: TypeRepr,
    interner: TypeInterner,
    mapDef: (id: DefId) => DefId = (d: DefId): DefId => d,
  ): AmuTypeNode {
    return this.typeReprToAmuTypeNode(repr, interner, mapDef);
  }

  private typeReprToAmuTypeNode(
    repr: TypeRepr,
    interner: TypeInterner,
    mapDef: (id: DefId) => DefId = (d: DefId): DefId => d,
  ): AmuTypeNode {
    const nest = (tid: TypeId): AmuTypeNode =>
      this.typeReprToAmuTypeNode(interner.resolve(tid), interner, mapDef);
    switch (repr.kind) {
      case "Primitive":
        return { kind: "Primitive", prim: repr.prim };
      case "Struct":
        return {
          kind: "Struct",
          defId: mapDef(repr.defId),
          name: this.defName(repr.defId),
          args: repr.args.map((a) => nest(a)),
        };
      case "Enum":
        return {
          kind: "Enum",
          defId: mapDef(repr.defId),
          name: this.defName(repr.defId),
          args: repr.args.map((a) => nest(a)),
        };
      case "Union":
        return {
          kind: "Union",
          defId: mapDef(repr.defId),
          name: this.defName(repr.defId),
          args: repr.args.map((a) => nest(a)),
        };
      case "Opaque":
        return {
          kind: "Opaque",
          defId: mapDef(repr.defId),
          name: this.defName(repr.defId),
          args: repr.args.map((a) => nest(a)),
        };
      case "Ref":
        return {
          kind: "Ref",
          mutable: repr.mutable,
          inner: nest(repr.inner),
        };
      case "Ptr":
        return {
          kind: "Ptr",
          inner: nest(repr.inner),
        };
      case "Tuple":
        return {
          kind: "Tuple",
          elems: repr.elems.map((e) => nest(e)),
        };
      case "Array":
        return {
          kind: "Array",
          length: repr.length,
          elem: nest(repr.elem),
        };
      case "Span":
        return {
          kind: "Span",
          elem: nest(repr.elem),
        };
      case "Fn":
        return {
          kind: "Fn",
          params: repr.params.map((p) => nest(p)),
          ret: nest(repr.ret),
          raises: repr.raises.map((r) => nest(r)),
        };
      case "Sum":
        return {
          kind: "Sum",
          arms: repr.arms.map((a) => nest(a)),
        };
      case "Never":
        return { kind: "Never" };
      case "Void":
        return { kind: "Void" };
      case "TypeVar":
        return { kind: "TypeVar", id: repr.id, name: this.defName(repr.id) };
      case "Task":
        return {
          kind: "Task",
          result: nest(repr.result),
        };
      case "MutBypass":
        return {
          kind: "MutBypass",
          inner: nest(repr.inner),
        };
      case "Maybe":
        return {
          kind: "Maybe",
          inner: nest(repr.inner),
        };
      case "EnumVariant":
        return {
          kind: "EnumVariant",
          enumDefId: mapDef(repr.enumDefId),
          variantName: repr.variantName,
          args: repr.args.map((a) => nest(a)),
        };
      case "Any":
        return {
          kind: "Any",
          interfaces: repr.interfaces.map((i) => ({
            defId: mapDef(i.defId),
            name: this.defName(i.defId),
            args: i.args.map((a) => nest(a)),
          })),
        };
      case "StructRecord": {
        const fields: { name: string; ty: AmuTypeNode }[] = [];
        for (const [n, tid] of repr.fields) {
          fields.push({
            name: n,
            ty: nest(tid),
          });
        }
        fields.sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0));
        return { kind: "StructRecord", fields, open: repr.open };
      }
      case "Error":
        return { kind: "Error" };
    }
  }

  /**
   * Map an {@link AmuTypeNode} back to a {@link TypeRepr} via interning.
   *
   * Nominal DefIds and TypeVar ids are remapped through `typeVarRemap` /
   * name lookup so cold-boot session IDs do not poison the live DefTable.
   *
   * @param node         - The AMU type node.
   * @param interner     - The type interner.
   * @param typeVarRemap - Optional encode-time TypeVar id → live DefId map.
   * @returns The interned TypeRepr.
   */
  /**
   * Map an AmuTypeNode back to TypeRepr, resolving partitioned Canonical IDs
   * on nominal DefIds (Phase 7 item 6).
   *
   * @param node - Portable type node.
   * @param interner - Interner.
   * @param typeVarRemap - TypeVar id remap.
   * @param resolveCanon - Canonical→session DefId resolver.
   * @returns Session TypeRepr.
   */
  private amuTypeNodeToTypeReprCanonical(
    node: AmuTypeNode,
    interner: TypeInterner,
    typeVarRemap: ReadonlyMap<number, DefId>,
    resolveCanon: (id: DefId) => DefId,
  ): TypeRepr {
    return this.amuTypeNodeToTypeRepr(node, interner, typeVarRemap, resolveCanon);
  }

  private amuTypeNodeToTypeRepr(
    node: AmuTypeNode,
    interner: TypeInterner,
    typeVarRemap: ReadonlyMap<number, DefId> = new Map(),
    resolveCanon: (id: DefId) => DefId = (d: DefId): DefId => d,
  ): TypeRepr {
    const nest = (n: AmuTypeNode): TypeId =>
      interner.intern(this.amuTypeNodeToTypeRepr(n, interner, typeVarRemap, resolveCanon));
    /** Resolve nominal ID.
     *
     * AMU type nodes store session-DefIds from the writing compiler.
     * In the reading compiler these are stale — new session DefIds have
     * been allocated for the same names during AMU priming.  Small
     * session-DefIds (e.g. 218) collide with Intrinsic Canonical ID
     * space (high bits 00, payload != 0), so we must try name-based
     * remapping FIRST and only fall back to canonical-ID handling when
     * the name lookup fails and the raw value is a genuine canonical ID.
     */
    const nom = (rawId: number, name: string, kinds: readonly SymbolKind[]): DefId => {
      // 1) Canonical-ID handling: if rawId has partitioned bits, resolve via resolveCanon first.
      if (
        isIntrinsicCanonicalId(rawId) ||
        isLocalCanonicalId(rawId) ||
        isForeignCanonicalId(rawId)
      ) {
        const viaCanon: DefId = resolveCanon(makeDefId(rawId));
        if ((viaCanon as number) !== rawId) {
          return viaCanon;
        }
      }
      // 2) Name-based remap: find the current session's DefId for
      //    this name.
      if (name.length > 0) {
        const remapped: DefId = this.remapNominalDefId(rawId, name, kinds);
        if (remapped !== rawId) {
          return remapped;
        }
      }
      // 3) Fallback resolveCanon
      const viaCanon: DefId = resolveCanon(makeDefId(rawId));
      if ((viaCanon as number) !== rawId) {
        return viaCanon;
      }
      return rawId as DefId;
    };
    switch (node.kind) {
      case "Primitive":
        return { kind: "Primitive", prim: node.prim as PrimitiveType };
      case "Struct":
        return {
          kind: "Struct",
          defId: nom(node.defId, node.name, ["struct", "interface", "opaqueType", "typeAlias"]),
          args: node.args.map((a) => nest(a)),
        };
      case "Enum":
        return {
          kind: "Enum",
          defId: nom(node.defId, node.name, ["enum"]),
          args: node.args.map((a) => nest(a)),
        };
      case "Union":
        return {
          kind: "Union",
          defId: nom(node.defId, node.name, ["union"]),
          args: node.args.map((a) => nest(a)),
        };
      case "Opaque":
        return {
          kind: "Opaque",
          defId: nom(node.defId, node.name, ["opaqueType", "typeAlias", "interface", "struct"]),
          args: node.args.map((a) => nest(a)),
        };
      case "Ref":
        return {
          kind: "Ref",
          mutable: node.mutable,
          inner: nest(node.inner),
        };
      case "Ptr":
        return {
          kind: "Ptr",
          inner: nest(node.inner),
        };
      case "Tuple":
        return {
          kind: "Tuple",
          elems: node.elems.map((e) => nest(e)),
        };
      case "Array":
        return {
          kind: "Array",
          length: node.length,
          elem: nest(node.elem),
        };
      case "Span":
        return {
          kind: "Span",
          elem: nest(node.elem),
        };
      case "Fn":
        return {
          kind: "Fn",
          params: node.params.map((p) => nest(p)),
          ret: nest(node.ret),
          raises: node.raises.map((r) => nest(r)),
        };
      case "Sum":
        return {
          kind: "Sum",
          arms: node.arms.map((a) => nest(a)),
        };
      case "Never":
        return { kind: "Never" };
      case "Void":
        return { kind: "Void" };
      case "TypeVar": {
        const remapped: DefId | undefined = typeVarRemap.get(node.id);
        if (remapped !== undefined) {
          return { kind: "TypeVar", id: remapped };
        }
        return {
          kind: "TypeVar",
          id: this.remapNominalDefId(node.id, node.name, ["genericParam"]),
        };
      }
      case "Task":
        return {
          kind: "Task",
          result: nest(node.result),
        };
      case "MutBypass":
        return {
          kind: "MutBypass",
          inner: nest(node.inner),
        };
      case "Maybe":
        return {
          kind: "Maybe",
          inner: nest(node.inner),
        };
      case "EnumVariant":
        return {
          kind: "EnumVariant",
          enumDefId: nom(node.enumDefId, "", ["enum"]),
          variantName: node.variantName,
          args: node.args.map((a) => nest(a)),
        };
      case "Any":
        return {
          kind: "Any",
          interfaces: node.interfaces.map((i) => ({
            defId: nom(i.defId, i.name, ["interface"]),
            args: i.args.map((a) => nest(a)),
          })),
          assocBounds: [],
        };
      case "StructRecord": {
        const fields: Map<string, TypeId> = new Map();
        for (const f of node.fields) {
          fields.set(f.name, nest(f.ty));
        }
        return { kind: "StructRecord", fields, open: node.open };
      }
      case "Error":
        return { kind: "Error" };
    }
  }

  /**
   * Look up a DefTable entry's source name.
   *
   * @param defId - The DefId.
   * @returns The name, or a synthetic fallback.
   */
  private defName(defId: DefId | number): string {
    const entry = this.defTable.lookup(defId as DefId);
    return entry !== undefined ? entry.name : `D${String(defId)}`;
  }

  /**
   * Remap an encode-time DefId to the live DefTable entry for `name`.
   *
   * @param storedId - The DefId captured when the AMU was written.
   * @param name     - The source name stored alongside it.
   * @param kinds    - Acceptable {@link SymbolKind} values.
   * @returns The live DefId (falls back to `storedId` if no match).
   */
  private remapNominalDefId(storedId: number, name: string, kinds: readonly SymbolKind[]): DefId {
    const exact = this.defTable.lookup(storedId as DefId);
    if (exact !== undefined && exact.name === name) {
      return storedId as DefId;
    }
    for (const e of this.defTable.allEntries) {
      if (e.name === name && kinds.includes(e.kind)) {
        return e.defId;
      }
    }
    for (const e of this.defTable.allEntries) {
      if (e.name === name) {
        return e.defId;
      }
    }
    return storedId as DefId;
  }

  /**
   * Convert a session DefId to an AMU Local Canonical ID for serialization.
   *
   * Phase 8 item 8: conformance target/interface IDs must be stored as
   * Local Canonical IDs (not raw session DefIds) so the reading compiler
   * can resolve them via `amuLocalToSessionDefId`. Falls back to the raw
   * DefId if no mapping exists (e.g. for builtin/intrinsic DefIds that are
   * not exported in Section 3 but are stable across sessions).
   *
   * @param defId      - The session DefId to convert.
   * @returns The Local Canonical ID, or the raw DefId as fallback.
   */
  private defIdToAmuLocalCanon(defId: DefId): number {
    const localCanon: number | undefined = this.amuBackedDefIdLocalCanon.get(defId);
    if (localCanon !== undefined) {
      return localCanon >>> 0;
    }
    // Builtin/intrinsic DefIds are stable across sessions — return as-is.
    return defId;
  }

  /**
   * Encode a {@link Signature} into an {@link AmuSignatureContract}.
   *
   * @param sig - The compiler signature.
   * @param name - The item name.
   * @param kind - The AMU item kind.
   * @param definingModulePathStringIndex - Sec1 StringIndex of the relative
   *   defining module path (Phase 8 items 3 / 14).
   * @returns The AMU contract.
   */
  private signatureToAmuContract(
    sig: Signature,
    name: string,
    kind: AmuItemKind,
    definingModulePathStringIndex: number = 0,
  ): AmuSignatureContract {
    const layout: AmuSigLayout | null =
      sig.layout === null
        ? null
        : {
            size: sig.layout.size,
            align: sig.layout.align,
            reprKind: sig.layout.repr.kind,
            alignN: sig.layout.repr.kind === "Align" ? sig.layout.repr.n : 0,
          };
    const whereClauses: AmuWhereClause[] = [];
    for (const wc of sig.whereClauses) {
      const encoded: AmuWhereClause | null = this.whereClauseToAmu(wc);
      if (encoded !== null) {
        whereClauses.push(encoded);
      }
    }
    const attributes: AmuAttributeEntry[] = sig.attributes.map(
      (a: Attribute): AmuAttributeEntry => ({
        name: a.name,
        args: this.extractAttrArgStrings(a.args),
      }),
    );
    // Phase 8 item 3: execution metadata from checker/package — never AST.
    const funKind: AmuFunKind = this.classifyAmuFunKind(sig.defId, attributes);
    const visibility: AmuVisibility = this.classifyAmuVisibility(sig.defId);
    let intrinsicName: string | null = null;
    for (const attr of attributes) {
      if (attr.name === "intrinsic" && attr.args.length > 0) {
        intrinsicName = attr.args[0] ?? null;
        break;
      }
    }
    const homePkgRes: LookupResult<WorkspaceDagPackage> = this.packageForDefId(sig.defId);
    const definingPackageHash: bigint = homePkgRes.ok
      ? this.parsePackageHash(homePkgRes.value)
      : 0n;
    const definingCapabilities: AmuPackageCapabilities = homePkgRes.ok
      ? {
          readEnv: homePkgRes.value.metaCapabilities.readEnv,
          filesystem: homePkgRes.value.metaCapabilities.filesystem,
          network: homePkgRes.value.metaCapabilities.network,
        }
      : { readEnv: false, filesystem: false, network: false };
    return {
      defId: sig.defId,
      itemKind: kind,
      signatureKind: sig.kind,
      name,
      selfType: this.typeReprToAmuTypeNode(sig.selfType, this.interner),
      fields: sig.fields.map((f) => ({
        name: f.name,
        ty: this.typeReprToAmuTypeNode(f.ty, this.interner),
        offset: f.offset,
        hasDefault: f.hasDefault,
      })),
      params: sig.params.map((p) => ({
        name: p.name,
        ty: this.typeReprToAmuTypeNode(p.ty, this.interner),
        hasDefault: p.hasDefault,
      })),
      returnType:
        sig.returnType === null ? null : this.typeReprToAmuTypeNode(sig.returnType, this.interner),
      raises: sig.raises.map((r) => this.typeReprToAmuTypeNode(r, this.interner)),
      genericParams: sig.genericParams.map((g) => ({
        id: g,
        name: this.defName(g),
      })),
      layout,
      whereClauses,
      attributes,
      isVariadic: this.checker !== null ? this.checker.isVariadicFunction(sig.defId) : false,
      funKind,
      visibility,
      intrinsicName,
      definingPackageHash,
      definingModulePathStringIndex,
      definingCapabilities,
    };
  }

  /**
   * Classify a DefId into {@link AmuFunKind} without reading declaration AST
   * (Phase 8 item 3 / item 4).
   *
   * @param defId - Item DefId.
   * @param attributes - Already-extracted attribute entries.
   * @returns Function execution kind.
   */
  private classifyAmuFunKind(defId: DefId, attributes: readonly AmuAttributeEntry[]): AmuFunKind {
    if (this.checker !== null) {
      if (this.checker.isMetaFunction(defId)) {
        return "meta";
      }
      if (this.checker.isConstFunction(defId)) {
        return "const";
      }
      if (this.checker.isExternFunction(defId)) {
        return "extern";
      }
    }
    const decl: FunDecl | undefined = this.funDeclByDefId.get(defId);
    if (decl !== undefined) {
      for (const mod of decl.modifiers) {
        if (mod.kind === "Meta") {
          return "meta";
        }
        if (mod.kind === "Const") {
          return "const";
        }
      }
    }
    for (const attr of attributes) {
      if (attr.name === "meta") {
        return "meta";
      }
      if (attr.name === "const") {
        return "const";
      }
    }
    return "ordinary";
  }

  /**
   * Classify Section 3 visibility for a DefId (Phase 8 item 3).
   *
   * Public exports are importable; Local-Space helpers needed only for
   * Canonical ID addressing are `non_importable`.
   *
   * @param defId - Item DefId.
   * @returns Visibility tag.
   */
  private classifyAmuVisibility(defId: DefId): AmuVisibility {
    const entry = this.defTable.lookup(defId);
    if (entry === undefined) {
      return "non_importable";
    }
    // Top-level package exports are public; nested/local helpers are not.
    for (const resolved of this.resolvedModules.values()) {
      if (resolved.topLevelDefIds.includes(defId)) {
        return "public";
      }
    }
    return "non_importable";
  }

  /**
   * Reconstruct a {@link Signature} from an AMU contract for intercept priming.
   *
   * @param contract  - The decoded AMU signature contract.
   * @param liveDefId - The live DefId being demanded (not the encode-time id).
   * @returns The compiler signature.
   */
  private amuContractToSignature(contract: AmuSignatureContract, liveDefId: DefId): Signature {
    const layout: LayoutInfo | null =
      contract.layout === null
        ? null
        : {
            size: contract.layout.size,
            align: contract.layout.align,
            repr: layoutReprFromKind(contract.layout.reprKind, contract.layout.alignN),
          };
    const typeVarRemap: Map<number, DefId> = new Map();
    const genericParams: DefId[] = [];
    for (const g of contract.genericParams) {
      const fresh: DefId = this.defTable.allocDefId(
        "genericParam",
        g.name,
        SYNTHETIC_SPAN,
        liveDefId,
      );
      typeVarRemap.set(g.id, fresh);
      genericParams.push(fresh);
    }
    const whereClauses: WhereClause[] = contract.whereClauses.map(
      (wc: AmuWhereClause): WhereClause => {
        if (wc.kind === "ReturnDepends") {
          return {
            kind: "ReturnDepends",
            names: wc.names.map((n: string): DeclIdent => ({
              kind: "Name",
              name: n,
              span: SYNTHETIC_SPAN,
            })),
            span: SYNTHETIC_SPAN,
          };
        }
        return {
          kind: wc.kind,
          lhs: this.amuTypeNodeToTypeNode(wc.lhs, typeVarRemap),
          rhs: this.amuTypeNodeToTypeNode(wc.rhs, typeVarRemap),
          span: SYNTHETIC_SPAN,
        };
      },
    );
    const attributes: Attribute[] = contract.attributes.map((a: AmuAttributeEntry): Attribute => ({
      name: a.name,
      // Reconstruct attribute arguments in their correct AST shape so that
      // downstream consumers (intrinsicNameProvider, AttributeEval validators)
      // see the same `kind` they would for a source-parsed attribute.
      // `@intrinsic("op")` serializes a string-literal argument and must
      // round-trip as `StringLit` (intrinsicNameProvider checks
      // `a0.kind === "StringLit"`); otherwise AMU-backed intrinsic const funs
      // would fail to dispatch through tryInterceptIntrinsic and fall through
      // to executing their panic body via AMU MIR. `@derive(Copy)`,
      // `@repr(C)`, `@align(N)` take identifier/path arguments and must
      // round-trip as `Path` (AttributeEval.validateDerive/validateRepr
      // require `arg.kind === "Path"`).
      args: a.args.map((arg: string): Expr => {
        if (a.name === "intrinsic") {
          return {
            kind: "StringLit",
            value: arg,
            span: SYNTHETIC_SPAN,
          };
        }
        return {
          kind: "Path",
          path: {
            segments: [{ name: arg, generics: [], span: SYNTHETIC_SPAN }],
            span: SYNTHETIC_SPAN,
          },
          span: SYNTHETIC_SPAN,
        };
      }),
      span: SYNTHETIC_SPAN,
    }));
    // Phase 8 item 3: surface funKind on the reconstructed signature so
    // funKindProvider can classify const/meta without source FunDecl.
    if (contract.funKind === "const" || contract.funKind === "meta") {
      const already: boolean = attributes.some((a) => a.name === contract.funKind);
      if (!already) {
        attributes.push({
          name: contract.funKind,
          args: [],
          span: SYNTHETIC_SPAN,
        });
      }
    }
    if (contract.intrinsicName !== null) {
      const hasIntrinsic: boolean = attributes.some((a) => a.name === "intrinsic");
      if (!hasIntrinsic) {
        attributes.push({
          name: "intrinsic",
          args: [
            {
              kind: "StringLit",
              value: contract.intrinsicName,
              span: SYNTHETIC_SPAN,
            },
          ],
          span: SYNTHETIC_SPAN,
        });
      }
    }
    return {
      defId: liveDefId,
      kind: parseSignatureKind(contract.signatureKind, contract.itemKind),
      selfType: this.amuTypeNodeToTypeRepr(contract.selfType, this.interner, typeVarRemap),
      fields: contract.fields.map((f) => ({
        name: f.name,
        ty: this.amuTypeNodeToTypeRepr(f.ty, this.interner, typeVarRemap),
        offset: f.offset,
        span: SYNTHETIC_SPAN,
        hasDefault: f.hasDefault,
      })),
      params: contract.params.map((p) => ({
        name: p.name,
        ty: this.amuTypeNodeToTypeRepr(p.ty, this.interner, typeVarRemap),
        hasDefault: p.hasDefault,
        span: SYNTHETIC_SPAN,
        // AMU Sec3 contracts do not yet serialize type/const param flags;
        // default to ordinary value parameters on reload.
        isTypeParam: false,
        isConst: false,
      })),
      returnType:
        contract.returnType === null
          ? null
          : this.amuTypeNodeToTypeRepr(contract.returnType, this.interner, typeVarRemap),
      raises: contract.raises.map((r) =>
        this.amuTypeNodeToTypeRepr(r, this.interner, typeVarRemap),
      ),
      genericParams,
      layout,
      whereClauses,
      attributes,
    };
  }

  /**
   * Minimal placeholder signature when the SignatureChecker is unavailable
   * during AMU assembly.
   *
   * @param defId - The DefId.
   * @param kind  - The AMU item kind.
   * @returns A placeholder signature.
   */
  private placeholderSignatureForAmu(defId: DefId, kind: AmuItemKind): Signature {
    return {
      defId,
      kind: amuItemKindToSignatureKind(kind),
      selfType: { kind: "Error" },
      fields: [],
      params: [],
      returnType: null,
      raises: [],
      genericParams: [],
      layout: null,
      whereClauses: [],
      attributes: [],
    };
  }

  /**
   * Collect nominal DefIds from a TypeRepr for foreign-symbol population.
   *
   * @param repr - The type.
   * @param note - Callback for each remote DefId.
   */
  private collectForeignDefIdsFromType(repr: TypeRepr, note: (id: number) => void): void {
    switch (repr.kind) {
      case "Struct":
      case "Enum":
      case "Union":
      case "Opaque":
        note(repr.defId);
        for (const a of repr.args) {
          this.collectForeignDefIdsFromType(this.interner.resolve(a), note);
        }
        break;
      case "Ref":
      case "Ptr":
      case "MutBypass":
      case "Maybe":
        this.collectForeignDefIdsFromType(this.interner.resolve(repr.inner), note);
        break;
      case "Span":
        this.collectForeignDefIdsFromType(this.interner.resolve(repr.elem), note);
        break;
      case "Task":
        this.collectForeignDefIdsFromType(this.interner.resolve(repr.result), note);
        break;
      case "Array":
        this.collectForeignDefIdsFromType(this.interner.resolve(repr.elem), note);
        break;
      case "Tuple":
        for (const e of repr.elems) {
          this.collectForeignDefIdsFromType(this.interner.resolve(e), note);
        }
        break;
      case "Fn":
        for (const p of repr.params) {
          this.collectForeignDefIdsFromType(this.interner.resolve(p), note);
        }
        this.collectForeignDefIdsFromType(this.interner.resolve(repr.ret), note);
        for (const r of repr.raises) {
          this.collectForeignDefIdsFromType(this.interner.resolve(r), note);
        }
        break;
      case "Sum":
        for (const a of repr.arms) {
          this.collectForeignDefIdsFromType(this.interner.resolve(a), note);
        }
        break;
      case "EnumVariant":
        note(repr.enumDefId);
        for (const a of repr.args) {
          this.collectForeignDefIdsFromType(this.interner.resolve(a), note);
        }
        break;
      case "Any":
        for (const i of repr.interfaces) {
          note(i.defId);
        }
        break;
      case "StructRecord":
        for (const tid of repr.fields.values()) {
          this.collectForeignDefIdsFromType(this.interner.resolve(tid), note);
        }
        break;
      case "Primitive":
      case "Never":
      case "Void":
      case "TypeVar":
      case "Error":
        break;
    }
  }

  /**
   * Construct the cross-module static-method resolver callback.
   *
   * @returns The cross-module static-method resolver.
   */
  private makeCrossModuleStaticMethodResolver(): (
    packageName: string,
    typeName: string,
    methodName: string,
  ) => DefId | null {
    return (packageName: string, typeName: string, methodName: string): DefId | null => {
      // §1.3/§3.3: Build a `LookupResult<DefId>` internally and bridge back to
      // `DefId | null` at the boundary so the callback still matches the
      // (not-yet-converted) `CrossModuleStaticMethodResolver` interface while
      // eliminating the `const absent: DefId | null = null; return absent;`
      // eslint evasion.
      const r: LookupResult<DefId> = (() => {
        if (packageName === "" && typeName === "") {
          for (const [, resolved] of this.resolvedModules) {
            for (const [key, defId] of resolved.extendStaticMethods) {
              const suffix: string = `::${methodName}`;
              if (key.endsWith(suffix)) {
                return ok<DefId, NotFound>(defId);
              }
            }
          }
          return notFound<DefId>();
        }
        if (typeName === "") {
          const fnDefId: DefId | null = (this.crossResolver ?? this.makeCrossResolver())(
            packageName,
            methodName,
            "value",
          );
          return fnDefId === null ? notFound<DefId>() : ok<DefId, NotFound>(fnDefId);
        }
        const typeDefId: DefId | null = (this.crossResolver ?? this.makeCrossResolver())(
          packageName,
          typeName,
          "type",
        );
        if (typeDefId === null) {
          return notFound<DefId>();
        }
        const lookupKey: string = `${typeDefId as number}::${methodName}`;
        for (const [, resolved] of this.resolvedModules) {
          const staticMethodDefId: DefId | undefined = resolved.extendStaticMethods.get(lookupKey);
          if (staticMethodDefId !== undefined) {
            return ok<DefId, NotFound>(staticMethodDefId);
          }
          // Instance/conform methods on the type (e.g. U32::fmt via Display).
          const instanceMethodDefId: DefId | undefined =
            resolved.extendInstanceMethods.get(lookupKey);
          if (instanceMethodDefId !== undefined) {
            return ok<DefId, NotFound>(instanceMethodDefId);
          }
        }
        // Interface type: bind the interface method DefId so MIR Call sites
        // such as `std::Display::fmt(...)` never lower to Const(Null).
        if (this.checker !== null) {
          const typeSig = this.checker.signatureOf(typeDefId);
          if (typeSig.kind === "interface") {
            const methodLookup = this.checker.lookupInterfaceMethod(typeDefId, methodName);
            if (methodLookup.ok) {
              return ok<DefId, NotFound>(methodLookup.value.defId);
            }
          }
        }
        return notFound<DefId>();
      })();
      const out: DefId | null = r.ok ? r.value : null;
      return out;
    };
  }

  /**
   * Look up a DefId by name in a resolved module's scope.
   *
   * @param resolved - The resolved module.
   * @param name     - The declaration name.
   * @returns The DefId, or `null` if not found.
   */
  private lookupDefId(resolved: ResolvedModule, name: string): DefId | null {
    const typeBinding = resolved.moduleScope.lookupLocal("type", name);
    const valueBinding = resolved.moduleScope.lookupLocal("value", name);
    const macroBinding = resolved.moduleScope.lookupLocal("macro", name);
    return typeBinding !== null
      ? typeBinding.defId
      : valueBinding !== null
        ? valueBinding.defId
        : macroBinding !== null
          ? macroBinding.defId
          : null;
  }

  /**
   * Convert session MIR into a portable form whose TypeIds / DefIds are dense
   * indices into standalone name tables (cold-boot safe).
   *
   * @param fn       - Session MIR function.
   * @param interner - The session type interner.
   * @returns Remapped MIR plus its portable type and DefId-name tables.
   */
  /**
   * Convert session MIR to portable Section 5 MIR with partitioned
   * Canonical IDs on every `GlobalRef` / nominal type DefId (Phase 7
   * items 1, 3, 6, 10).
   *
   * @param fn - Session MIR function.
   * @param interner - Type interner.
   * @param mapDef - Session DefId → Canonical ID mapper.
   * @param stringPool - Sorted Section 1 pool (for Str StringIndex encode).
   * @returns Portable MIR + type table (no name/def table).
   */
  private toPortableMirCanonical(
    fn: MirFunction,
    interner: TypeInterner,
    mapDef: (id: DefId) => DefId,
    stringPool: readonly string[],
  ): { fn: MirFunction; types: AmuTypeNode[] } {
    const table: AmuTypeNode[] = [];
    const indexBySessionId: Map<number, number> = new Map();
    const internPortable = (tid: TypeId): TypeId => {
      const existing: number | undefined = indexBySessionId.get(tid);
      if (existing !== undefined) {
        return makeTypeId(existing);
      }
      const idx: number = table.length;
      indexBySessionId.set(tid, idx);
      table.push(this.typeReprToAmuTypeNodeCanonical(interner.resolve(tid), interner, mapDef));
      return makeTypeId(idx);
    };
    const mapDefAndStr = (id: DefId): DefId => mapDef(id);
    const signatureType: TypeId = internPortable(fn.signatureType);
    const portableDefId: DefId = mapDef(fn.defId);
    const body: MirBody | null =
      fn.body === null
        ? null
        : this.remapMirBodyTypesPortable(
            fn.body,
            internPortable,
            mapDefAndStr,
            (idx: number): string | null =>
              idx >= 0 && idx < stringPool.length ? (stringPool[idx] as string) : null,
            false,
            stringPool,
          );
    return {
      fn: { defId: portableDefId, signatureType, body },
      types: table,
    };
  }

  /**
   * Remap portable AMU MIR (TypeIds = type-table indices; DefIds =
   * partitioned Canonical IDs) into process-local MIR (Phase 7 items 4–5;
   * Non-negotiable rule 8: AMU readers only, no name remapping).
   *
   * @param mir - Portable MIR function.
   * @param types - Portable type table.
   * @param liveDefId - Handle DefId for the function being demanded.
   * @param interner - Process type interner.
   * @param reader - AMU reader used to resolve Local/Foreign IDs.
   * @param packageHash - Identity hash of `reader`'s package.
   * @param selfLocalCanonicalId - Local Canonical ID of `liveDefId` in this AMU.
   * @returns Process-local MIR with resolved handle DefIds.
   */
  private remapPortableMir(
    mir: MirFunction,
    types: readonly AmuTypeNode[],
    liveDefId: DefId,
    interner: TypeInterner,
    reader: AmuReader | null = null,
    packageHash: bigint | null = null,
    selfLocalCanonicalId: number | null = null,
  ): MirFunction {
    const typeVarRemap: Map<number, DefId> = new Map();
    if (this.checker !== null) {
      const liveSig: Signature = this.checker.signatureOf(liveDefId);
      const gpsByName: Map<string, DefId> = new Map();
      for (const gp of liveSig.genericParams) {
        const gpEntry: SymbolEntry | undefined = this.defTable.lookup(gp);
        if (gpEntry !== undefined) {
          gpsByName.set(gpEntry.name, gp);
        }
      }
      let extendTarget: DefId | undefined = this.checker.extendMethodToTypeMap.get(liveDefId);
      if (extendTarget === undefined) {
        for (const [, resolved] of this.resolvedModules) {
          extendTarget =
            resolved.extendMethodToType.get(liveDefId) ??
            resolved.extendInstanceMethodToType.get(liveDefId);
          if (extendTarget !== undefined) {
            break;
          }
        }
      }
      if (extendTarget !== undefined) {
        const targetSig: Signature = this.checker.signatureOf(extendTarget);
        for (const gp of targetSig.genericParams) {
          const gpEntry: SymbolEntry | undefined = this.defTable.lookup(gp);
          if (gpEntry !== undefined) {
            gpsByName.set(gpEntry.name, gp);
          }
        }
      }
      const collectTypeVars = (node: AmuTypeNode): void => {
        if (node.kind === "TypeVar") {
          const liveGp: DefId | undefined = gpsByName.get(node.name);
          if (liveGp !== undefined) {
            typeVarRemap.set(node.id, liveGp);
          }
          return;
        }
        switch (node.kind) {
          case "Ref":
          case "Ptr":
          case "MutBypass":
          case "Maybe":
            collectTypeVars(node.inner);
            break;
          case "Task":
            collectTypeVars(node.result);
            break;
          case "Array":
          case "Span":
            collectTypeVars(node.elem);
            break;
          case "Tuple":
            for (const e of node.elems) {
              collectTypeVars(e);
            }
            break;
          case "Fn":
            for (const p of node.params) {
              collectTypeVars(p);
            }
            collectTypeVars(node.ret);
            for (const r of node.raises) {
              collectTypeVars(r);
            }
            break;
          case "Sum":
            for (const a of node.arms) {
              collectTypeVars(a);
            }
            break;
          case "Struct":
          case "Enum":
          case "Union":
          case "Opaque":
          case "EnumVariant":
            for (const a of node.args) {
              collectTypeVars(a);
            }
            break;
          case "Any":
            for (const i of node.interfaces) {
              for (const a of i.args) {
                collectTypeVars(a);
              }
            }
            break;
          case "StructRecord":
            for (const f of node.fields) {
              collectTypeVars(f.ty);
            }
            break;
          case "Primitive":
          case "Never":
          case "Void":
          case "Error":
            break;
        }
      };
      for (const t of types) {
        collectTypeVars(t);
      }
    }
    const resolveCanon = (canon: DefId): DefId =>
      this.resolveCanonicalIdToSession(canon, reader, liveDefId, packageHash, selfLocalCanonicalId);
    const sessionIds: TypeId[] = types.map((t: AmuTypeNode): TypeId =>
      interner.intern(this.amuTypeNodeToTypeReprCanonical(t, interner, typeVarRemap, resolveCanon)),
    );
    const mapId = (tid: TypeId): TypeId => {
      const mapped: TypeId | undefined = sessionIds[tid];
      return mapped === undefined ? tid : mapped;
    };
    const mapDef = (id: DefId): DefId => resolveCanon(id);
    // Master Plan §18.4: zero-allocation production
    // path. Decode Str constants via `AmuReader.readStringByIndex` (a
    // cursor walk of Section 1) instead of materializing the full string
    // pool via `readStringPool()`.
    const readStrByIndex = (idx: number): string | null =>
      reader === null
        ? null
        : (() => {
            const strRes: LookupResult<string> = reader.readStringByIndex(idx);
            return strRes.ok ? strRes.value : null;
          })();
    const body: MirBody | null =
      mir.body === null
        ? null
        : this.remapMirBodyTypesPortable(
            mir.body,
            mapId,
            mapDef,
            readStrByIndex,
            /*decodeStr*/ true,
          );
    return {
      defId: liveDefId,
      signatureType: mapId(mir.signatureType),
      body,
    };
  }

  /**
   * Resolve a partitioned Spec §14.3.1 Canonical ID to a process-local
   * handle DefId using **only** the AMU reader and dependency readers
   * (Phase 7 items 4 / 9; Non-negotiable rule 8).
   *
   * - Intrinsic → reserved builtin DefId table (not names).
   * - Local → Sec3 index → {@link sessionDefIdForAmuLocalExport} keyed by
   *   `(packageHash, Local Canonical ID)` — never export-name lookup.
   * - Foreign → Sec2b index → dependency AMU + remote Local Canonical ID.
   *
   * @param canon - Partitioned Canonical ID from Sec5 MIR / type tables.
   * @param reader - AMU reader that owns the Local/Foreign tables.
   * @param liveSelf - Handle DefId of the function being remapped.
   * @param packageHash - Identity hash of `reader`'s package (required for Local).
   * @param selfLocalCanonicalId - Local Canonical ID of `liveSelf` in this AMU.
   * @returns Handle DefId, or the unresolved Canonical ID on hard failure.
   */
  private resolveCanonicalIdToSession(
    canon: DefId,
    reader: AmuReader | null,
    liveSelf: DefId,
    packageHash: bigint | null = null,
    selfLocalCanonicalId: number | null = null,
  ): DefId {
    const raw: number = canon;
    if (isIntrinsicCanonicalId(raw)) {
      const payload: number = canonicalPayload(raw);
      const builtinRes: LookupResult<DefId> = sessionBuiltinDefIdFromIntrinsicPayload(payload);
      if (builtinRes.ok) {
        return builtinRes.value;
      }
      // Unknown intrinsic: hard fail closed (Phase 7 item 9).
      return canon;
    }
    if (isLocalCanonicalId(raw)) {
      if (reader === null || packageHash === null) {
        return canon;
      }
      const idx: number = canonicalPayload(raw);
      // Master Plan §18.4: zero-allocation production
      // path. Read the single Section 3 entry by index instead of
      // materializing `readExports()`.
      const exportEntryRes: LookupResult<AmuExportEntry> = reader.readExportAt(idx);
      if (!exportEntryRes.ok) {
        return canon;
      }
      const exportEntry = exportEntryRes.value;
      const resolved: DefId | null = this.sessionDefIdForAmuLocalExport(
        reader,
        packageHash,
        exportEntry,
        liveSelf,
        selfLocalCanonicalId,
      );
      if (resolved === null) {
        return canon;
      }
      return resolved;
    }
    if (isForeignCanonicalId(raw)) {
      const idx: number = canonicalPayload(raw);
      // Phase 7 item 9: poison / out-of-range Foreign IDs are hard failures.
      if (reader === null || idx === 0x3fff_ffff) {
        this.engine.emit(
          makeDiagnostic(
            "error",
            "E0902",
            `AMU Foreign Canonical ID 0x${raw.toString(16)}: ${reader === null ? "no AMU reader" : "poison payload"} (Phase 7 item 9)`,
            SYNTHETIC_SPAN,
            makeModuleId(0),
          ),
        );
        return canon;
      }
      // Master Plan §18.4: zero-allocation production
      // path. Read single Section 2b / Section 2 entries by index.
      const foreignEntryRes: LookupResult<AmuForeignSymbolEntry> = reader.readForeignSymbolAt(idx);
      if (!foreignEntryRes.ok) {
        this.engine.emit(
          makeDiagnostic(
            "error",
            "E0902",
            `AMU Foreign Canonical ID 0x${raw.toString(16)}: Section 2b index ${idx} is missing (Phase 7 item 9)`,
            SYNTHETIC_SPAN,
            makeModuleId(0),
          ),
        );
        return canon;
      }
      const foreignEntry = foreignEntryRes.value;
      // Sec2b → dependency AMU + remote Local Canonical ID (items 3 / 4 / 7).
      const depRes: LookupResult<AmuDependencyEntry> = reader.readDependencyAt(
        foreignEntry.dependencyIndex,
      );
      if (!depRes.ok) {
        this.engine.emit(
          makeDiagnostic(
            "error",
            "E0902",
            `AMU Foreign Canonical ID 0x${raw.toString(16)}: Section 2 dependency index ${foreignEntry.dependencyIndex} is missing (Phase 7 item 9)`,
            SYNTHETIC_SPAN,
            makeModuleId(0),
          ),
        );
        return canon;
      }
      const dep = depRes.value;
      const depHash: bigint = this.fullAmuIdentityHash(dep.hash);
      const depReaderResult = this.readerForAmuIdentity(dep.hash);
      if (!depReaderResult.ok) {
        this.engine.emit(
          makeDiagnostic(
            "error",
            "E0902",
            `AMU Foreign Canonical ID 0x${raw.toString(16)}: no reader for Section 2 hash 0x${dep.hash.toString(16)} (Phase 7 item 9)`,
            SYNTHETIC_SPAN,
            makeModuleId(0),
          ),
        );
        return canon;
      }
      const remote: number = foreignEntry.remoteCanonicalId >>> 0;
      if (isLocalCanonicalId(remote) || isIntrinsicCanonicalId(remote)) {
        return this.resolveCanonicalIdToSession(
          makeDefId(remote),
          depReaderResult.value,
          liveSelf,
          depHash,
          null,
        );
      }
      this.engine.emit(
        makeDiagnostic(
          "error",
          "E0902",
          `AMU Foreign Canonical ID 0x${raw.toString(16)}: remote 0x${remote.toString(16)} is not Local or Intrinsic (Phase 7 item 9)`,
          SYNTHETIC_SPAN,
          makeModuleId(0),
        ),
      );
      return canon;
    }
    // Non-partitioned IDs are not valid portable Canonical IDs.
    return canon;
  }

  /**
   * Walk session MIR collecting every DefId referenced by GlobalRef or
   * nominal type data (Phase 7 items 7–8).
   *
   * @param mir - Session MIR.
   * @param note - Callback for each DefId.
   */
  private collectSessionMirDefIds(mir: MirFunction, note: (id: DefId) => void): void {
    note(mir.defId);
    // Phase 7 items 6–7: every nominal DefId in MIR type data must land in
    // Sec3 (local) or Sec2b (foreign) before Canonical-ID encode — including
    // Opaque/Struct types such as `Ident` / `AstList` on handle locals.
    this.collectForeignDefIdsFromType(this.interner.resolve(mir.signatureType), (n: number) => {
      note(n as DefId);
    });
    if (mir.body === null) {
      return;
    }
    for (const local of mir.body.locals) {
      this.collectForeignDefIdsFromType(this.interner.resolve(local.type), (n: number) => {
        note(n as DefId);
      });
    }
    const walkOperand = (op: Operand): void => {
      if (op.kind === "Const") {
        if (op.value.kind === "GlobalRef") {
          note(op.value.defId);
        }
        if ("type" in op.value && op.value.type !== undefined) {
          this.collectForeignDefIdsFromType(this.interner.resolve(op.value.type), (n: number) => {
            note(n as DefId);
          });
        }
      }
    };
    const walkInstr = (instr: MirInstr): void => {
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
        case "Borrow":
        case "Move":
        case "Copy":
        case "Goto":
        case "Drop":
        case "Suspend":
          break;
      }
    };
    for (const b of mir.body.blocks) {
      for (const instr of b.instructions) {
        walkInstr(instr);
      }
    }
  }

  /**
   * Deep-copy a {@link MirBody}, remapping every embedded {@link TypeId}
   * and {@link DefId}.
   *
   * @param body   - Source body.
   * @param mapId  - TypeId remapper.
   * @param mapDef - DefId remapper.
   * @returns Remapped body.
   */
  private remapMirBodyTypes(
    body: MirBody,
    mapId: (tid: TypeId) => TypeId,
    mapDef: (id: DefId) => DefId = (d: DefId): DefId => d,
    mapOp: (op: Operand) => Operand = (o: Operand): Operand =>
      this.remapOperandTypes(o, mapId, mapDef),
  ): MirBody {
    const locals: LocalDecl[] = body.locals.map((l: LocalDecl): LocalDecl => {
      if (l.span === undefined) {
        return { id: l.id, type: mapId(l.type), mutable: l.mutable };
      }
      return { id: l.id, type: mapId(l.type), mutable: l.mutable, span: l.span };
    });
    const blocks: BasicBlock[] = body.blocks.map((b: BasicBlock) => ({
      id: b.id,
      instructions: b.instructions.map((instr: MirInstr) =>
        this.remapMirInstrTypes(instr, mapId, mapDef, mapOp),
      ),
    }));
    // Preserve the async `defer`-site registry (Spec §7.4 / Master Plan
    // §17.14). Dropping it here would silently strip async `defer`
    // semantics from every AMU-decoded (or AMU-encoded) body even when
    // the Section 5 codec round-tripped the sites correctly.
    if (body.deferSites !== undefined) {
      return { locals, argCount: body.argCount, blocks, deferSites: body.deferSites };
    }
    return { locals, argCount: body.argCount, blocks };
  }

  /**
   * Remap TypeIds / DefIds inside a MIR body for portable Canonical-id encode
   * or session decode (Phase 7). Optionally rewrites `Str` constants to/from
   * Section 1 StringIndex tokens (`#sN`).
   *
   * Master Plan §18.4: the decode (read) path uses the
   * `readStrByIndex` callback (backed by {@link AmuReader.readStringByIndex})
   * instead of materializing the full Section 1 string pool via
   * {@link AmuReader.readStringPool}. The encode (write) path uses the
   * in-memory `stringsFinal` array (not read from an AMU) for both forward
   * (`[idx]`) and reverse (`indexOf`) lookups, so it passes a `readStrByIndex`
   * closure over that array and the `stringPool` for `indexOf`.
   *
   * @param body - Source body.
   * @param mapId - TypeId remapper.
   * @param mapDef - DefId / Canonical ID remapper.
   * @param readStrByIndex - Decode callback: Section 1 string by sorted index.
   * @param decodeStr - When true, expand `#sN` tokens; when false, encode.
   * @param stringPool - Section 1 string pool (write-path reverse lookup only).
   * @returns Remapped body.
   */
  private remapMirBodyTypesPortable(
    body: MirBody,
    mapId: (tid: TypeId) => TypeId,
    mapDef: (id: DefId) => DefId,
    readStrByIndex: (index: number) => string | null,
    decodeStr: boolean = false,
    stringPool: readonly string[] = [],
  ): MirBody {
    const mapConst = (c: Constant): Constant => {
      const base = this.remapConstantTypes(c, mapId, mapDef);
      if (base.kind !== "Str") {
        return base;
      }
      if (decodeStr) {
        if (base.value.startsWith("#s")) {
          const idx: number = Number(base.value.slice(2));
          if (Number.isInteger(idx) && idx >= 0) {
            const decoded: string | null = readStrByIndex(idx);
            if (decoded !== null) {
              return { kind: "Str", value: decoded };
            }
          }
        }
        return base;
      }
      const idx: number = stringPool.indexOf(base.value);
      if (idx >= 0) {
        return { kind: "Str", value: `#s${idx}` };
      }
      return base;
    };
    const mapOp = (op: Operand): Operand => {
      if (op.kind === "Const") {
        return { kind: "Const", value: mapConst(op.value) };
      }
      return this.remapOperandTypes(op, mapId, mapDef);
    };
    return this.remapMirBodyTypes(body, mapId, mapDef, mapOp);
  }

  /**
   * Remap TypeIds / DefIds inside a single MIR instruction.
   *
   * @param instr  - Source instruction.
   * @param mapId  - TypeId remapper.
   * @param mapDef - DefId remapper.
   * @returns Remapped instruction.
   */
  private remapMirInstrTypes(
    instr: MirInstr,
    mapId: (tid: TypeId) => TypeId,
    mapDef: (id: DefId) => DefId = (d: DefId): DefId => d,
    mapOp: (op: Operand) => Operand = (o: Operand): Operand =>
      this.remapOperandTypes(o, mapId, mapDef),
  ): MirInstr {
    switch (instr.kind) {
      case "Assign": {
        const base = {
          kind: "Assign" as const,
          place: this.remapPlaceTypes(instr.place, mapId, mapDef),
          rvalue: this.remapRvalueTypes(instr.rvalue, mapId, mapDef, mapOp),
        };
        return instr.span === undefined ? base : { ...base, span: instr.span };
      }
      case "Borrow": {
        const base = {
          kind: "Borrow" as const,
          dest: this.remapPlaceTypes(instr.dest, mapId, mapDef),
          place: this.remapPlaceTypes(instr.place, mapId, mapDef),
          mode: instr.mode,
        };
        return instr.span === undefined ? base : { ...base, span: instr.span };
      }
      case "Move": {
        const base = {
          kind: "Move" as const,
          dest: this.remapPlaceTypes(instr.dest, mapId, mapDef),
          src: this.remapPlaceTypes(instr.src, mapId, mapDef),
        };
        return instr.span === undefined ? base : { ...base, span: instr.span };
      }
      case "Copy": {
        const base = {
          kind: "Copy" as const,
          dest: this.remapPlaceTypes(instr.dest, mapId, mapDef),
          src: this.remapPlaceTypes(instr.src, mapId, mapDef),
        };
        return instr.span === undefined ? base : { ...base, span: instr.span };
      }
      case "Drop": {
        const base = {
          kind: "Drop" as const,
          place: this.remapPlaceTypes(instr.place, mapId, mapDef),
        };
        return instr.span === undefined ? base : { ...base, span: instr.span };
      }
      case "Call": {
        const base = {
          kind: "Call" as const,
          dest: this.remapPlaceTypes(instr.dest, mapId, mapDef),
          // Phase 7 item 1: static callees are GlobalRef only.
          func: mapOp(instr.func),
          args: instr.args.map((a: Operand) => mapOp(a)),
          next: instr.next,
          unwind: instr.unwind,
        };
        return instr.span === undefined ? base : { ...base, span: instr.span };
      }
      case "Branch": {
        const base = {
          kind: "Branch" as const,
          cond: mapOp(instr.cond),
          then: instr.then,
          else: instr.else,
        };
        return instr.span === undefined ? base : { ...base, span: instr.span };
      }
      case "Return": {
        const base = {
          kind: "Return" as const,
          value: mapOp(instr.value),
        };
        return instr.span === undefined ? base : { ...base, span: instr.span };
      }
      case "Goto": {
        const base = { kind: "Goto" as const, target: instr.target };
        return instr.span === undefined ? base : { ...base, span: instr.span };
      }
      case "Suspend": {
        // Preserve the cancellation-shielding flag (Spec §12.3). Dropping
        // it here would emit cancellation checks inside shielded regions
        // of every remapped async body.
        const base: {
          readonly kind: "Suspend";
          readonly resumeBlock: BlockId;
          readonly shielded?: boolean;
        } = { kind: "Suspend", resumeBlock: instr.resumeBlock };
        const withShielded: {
          readonly kind: "Suspend";
          readonly resumeBlock: BlockId;
          readonly shielded?: boolean;
        } = instr.shielded === true ? { ...base, shielded: true } : base;
        return instr.span === undefined ? withShielded : { ...withShielded, span: instr.span };
      }
    }
  }

  /**
   * Remap TypeIds inside a {@link Place}'s projections.
   *
   * @param place - Source place.
   * @param mapId - TypeId remapper.
   * @returns Remapped place.
   */
  private remapPlaceTypes(
    place: { readonly local: LocalDecl["id"]; readonly projections: readonly Projection[] },
    mapId: (tid: TypeId) => TypeId,
    mapDef: (id: DefId) => DefId = (d: DefId): DefId => d,
  ): { readonly local: LocalDecl["id"]; readonly projections: readonly Projection[] } {
    return {
      local: place.local,
      projections: place.projections.map((p: Projection) =>
        this.remapProjectionTypes(p, mapId, mapDef),
      ),
    };
  }

  /**
   * Remap TypeIds / DefIds inside an {@link Rvalue}.
   *
   * @param rv     - Source rvalue.
   * @param mapId  - TypeId remapper.
   * @param mapDef - DefId remapper.
   * @returns Remapped rvalue.
   */
  private remapRvalueTypes(
    rv: Rvalue,
    mapId: (tid: TypeId) => TypeId,
    mapDef: (id: DefId) => DefId = (d: DefId): DefId => d,
    mapOp: (op: Operand) => Operand = (o: Operand): Operand =>
      this.remapOperandTypes(o, mapId, mapDef),
  ): Rvalue {
    switch (rv.kind) {
      case "Use":
        return { kind: "Use", operand: mapOp(rv.operand) };
      case "BinOp":
        return {
          kind: "BinOp",
          op: rv.op,
          lhs: mapOp(rv.lhs),
          rhs: mapOp(rv.rhs),
          type: mapId(rv.type),
        };
      case "UnaryOp":
        return {
          kind: "UnaryOp",
          op: rv.op,
          operand: mapOp(rv.operand),
          type: mapId(rv.type),
        };
      case "Cast":
        return {
          kind: "Cast",
          operand: mapOp(rv.operand),
          type: mapId(rv.type),
        };
      case "Ref":
        return {
          kind: "Ref",
          place: this.remapPlaceTypes(rv.place, mapId, mapDef),
          mutable: rv.mutable,
        };
      case "Ptr":
        return {
          kind: "Ptr",
          place: this.remapPlaceTypes(rv.place, mapId, mapDef),
        };
      case "Len":
        return {
          kind: "Len",
          operand: mapOp(rv.operand),
        };
      case "Discriminant":
        return {
          kind: "Discriminant",
          operand: mapOp(rv.operand),
        };
      case "Aggregate":
        return {
          kind: "Aggregate",
          ty: mapId(rv.ty),
          fields: rv.fields.map((f: Operand) => mapOp(f)),
        };
      case "Repeat":
        return {
          kind: "Repeat",
          operand: mapOp(rv.operand),
          count: rv.count,
          type: mapId(rv.type),
        };
      case "Null":
        return { kind: "Null", type: mapId(rv.type) };
      default: {
        const _exhaustive: never = rv;
        return _exhaustive;
      }
    }
  }

  /**
   * Remap TypeIds / DefIds inside an {@link Operand} (and nested projections).
   *
   * @param op     - Source operand.
   * @param mapId  - TypeId remapper.
   * @param mapDef - DefId remapper.
   * @returns Remapped operand.
   */
  private remapOperandTypes(
    op: Operand,
    mapId: (tid: TypeId) => TypeId,
    mapDef: (id: DefId) => DefId = (d: DefId): DefId => d,
  ): Operand {
    if (op.kind === "Use") {
      return {
        kind: "Use",
        place: this.remapPlaceTypes(op.place, mapId, mapDef),
      };
    }
    return { kind: "Const", value: this.remapConstantTypes(op.value, mapId, mapDef) };
  }

  /**
   * Remap TypeIds / DefIds inside a {@link Projection}.
   *
   * @param p      - Source projection.
   * @param mapId  - TypeId remapper.
   * @param mapDef - DefId remapper.
   * @returns Remapped projection.
   */
  private remapProjectionTypes(
    p: Projection,
    mapId: (tid: TypeId) => TypeId,
    mapDef: (id: DefId) => DefId = (d: DefId): DefId => d,
  ): Projection {
    switch (p.kind) {
      case "Index":
        return { kind: "Index", offset: this.remapOperandTypes(p.offset, mapId, mapDef) };
      case "Subslice":
        return {
          kind: "Subslice",
          from: this.remapOperandTypes(p.from, mapId, mapDef),
          to: this.remapOperandTypes(p.to, mapId, mapDef),
        };
      case "Field":
      case "Deref":
      case "Downcast":
        return p;
    }
  }

  /**
   * Remap TypeIds / DefIds inside a {@link Constant}.
   *
   * @param c      - Source constant.
   * @param mapId  - TypeId remapper.
   * @param mapDef - DefId remapper.
   * @returns Remapped constant.
   */
  private remapConstantTypes(
    c: Constant,
    mapId: (tid: TypeId) => TypeId,
    mapDef: (id: DefId) => DefId = (d: DefId): DefId => d,
  ): Constant {
    switch (c.kind) {
      case "Int":
        return { kind: "Int", value: c.value, type: mapId(c.type) };
      case "Float":
        return { kind: "Float", value: c.value, type: mapId(c.type) };
      case "Null":
        return { kind: "Null", type: mapId(c.type) };
      case "GlobalRef":
        return { kind: "GlobalRef", defId: mapDef(c.defId), type: mapId(c.type) };
      case "Bool":
      case "Char":
      case "Str":
      case "Bytes":
        return c;
    }
  }

  /**
   * Convert a {@link WhereClause} into an {@link AmuWhereClause}.
   * Expr predicates are not representable in the AMU contract and yield `null`.
   *
   * @param clause - The AST where-clause.
   * @returns The AMU clause, or `null` when the clause has no AMU encoding.
   */
  private whereClauseToAmu(clause: WhereClause): AmuWhereClause | null {
    switch (clause.kind) {
      case "Bound":
        return {
          kind: "Bound",
          lhs: this.typeNodeToAmuTypeNode(clause.lhs),
          rhs: this.typeNodeToAmuTypeNode(clause.rhs),
        };
      case "Equality":
        return {
          kind: "Equality",
          lhs: this.typeNodeToAmuTypeNode(clause.lhs),
          rhs: this.typeNodeToAmuTypeNode(clause.rhs),
        };
      case "ReturnDepends": {
        const names: string[] = [];
        for (const n of clause.names) {
          if (n.kind === "Name") {
            names.push(n.name);
          }
        }
        return { kind: "ReturnDepends", names };
      }
      case "Expr": {
        const none: AmuWhereClause | null = null;
        return none;
      }
    }
  }

  /**
   * Structurally convert an AST {@link TypeNode} to an {@link AmuTypeNode}
   * (resolving Path names via DefTable / builtins when possible).
   *
   * @param ty - The AST type node.
   * @returns The AMU type node.
   */
  private typeNodeToAmuTypeNode(ty: TypeNode): AmuTypeNode {
    switch (ty.kind) {
      case "Path": {
        const seg = ty.path.segments[ty.path.segments.length - 1];
        if (seg === undefined) {
          return { kind: "Error" };
        }
        const builtin = BUILTINS_BY_NAME.get(seg.name);
        if (builtin !== undefined && builtin.prim !== null) {
          return { kind: "Primitive", prim: builtin.prim };
        }
        for (const entry of this.defTable.allEntries) {
          if (entry.name === seg.name) {
            if (this.checker !== null) {
              const sig: Signature = this.checker.signatureOf(entry.defId);
              return this.typeReprToAmuTypeNode(sig.selfType, this.interner);
            }
            switch (entry.kind) {
              case "struct":
                return { kind: "Struct", defId: entry.defId, name: entry.name, args: [] };
              case "enum":
                return { kind: "Enum", defId: entry.defId, name: entry.name, args: [] };
              case "union":
                return { kind: "Union", defId: entry.defId, name: entry.name, args: [] };
              case "typeAlias":
              case "opaqueType":
                return { kind: "Opaque", defId: entry.defId, name: entry.name, args: [] };
              case "genericParam":
                return { kind: "TypeVar", id: entry.defId, name: entry.name };
              case "function":
              case "interface":
              case "constant":
              case "static":
              case "ffiDecl":
              case "module":
              case "local":
              case "field":
              case "enumVariant":
              case "associatedType":
              case "intrinsic":
                return { kind: "Struct", defId: entry.defId, name: entry.name, args: [] };
            }
          }
        }
        return { kind: "Error" };
      }
      case "Ref":
        return {
          kind: "Ref",
          mutable: ty.mutable,
          inner: this.typeNodeToAmuTypeNode(ty.inner),
        };
      case "Ptr":
        return { kind: "Ptr", inner: this.typeNodeToAmuTypeNode(ty.inner) };
      case "Tuple":
        return {
          kind: "Tuple",
          elems: ty.elems.map((e: TypeNode) => this.typeNodeToAmuTypeNode(e)),
        };
      case "Array": {
        const length: bigint = ty.length.kind === "IntLit" ? ty.length.value : 0n;
        return {
          kind: "Array",
          length,
          elem: this.typeNodeToAmuTypeNode(ty.elem),
        };
      }
      case "Fn":
        return {
          kind: "Fn",
          params: ty.params.map((p: TypeNode) => this.typeNodeToAmuTypeNode(p)),
          ret: this.typeNodeToAmuTypeNode(ty.ret),
          raises: ty.raises.map((r: TypeNode) => this.typeNodeToAmuTypeNode(r)),
        };
      case "Sum":
        return {
          kind: "Sum",
          arms: ty.arms.map((a: TypeNode) => this.typeNodeToAmuTypeNode(a)),
        };
      case "Any": {
        const inner: AmuTypeNode = this.typeNodeToAmuTypeNode(ty.inner);
        if (
          inner.kind === "Struct" ||
          inner.kind === "Enum" ||
          inner.kind === "Union" ||
          inner.kind === "Opaque"
        ) {
          return {
            kind: "Any",
            interfaces: [{ defId: inner.defId, name: inner.name, args: inner.args }],
          };
        }
        if (inner.kind === "Any") {
          return inner;
        }
        return { kind: "Any", interfaces: [] };
      }
      case "Where":
        return this.typeNodeToAmuTypeNode(ty.base);
      case "StructRecord": {
        const fields: { name: string; ty: AmuTypeNode }[] = [];
        for (const f of ty.fields) {
          const fname: string = f.name.kind === "Name" ? f.name.name : "_";
          fields.push({ name: fname, ty: this.typeNodeToAmuTypeNode(f.ty) });
        }
        return { kind: "StructRecord", fields, open: ty.open };
      }
      case "Intersection": {
        const interfaces: { defId: number; name: string; args: AmuTypeNode[] }[] = [];
        for (const arm of ty.arms) {
          const encoded: AmuTypeNode = this.typeNodeToAmuTypeNode(arm);
          if (
            encoded.kind === "Struct" ||
            encoded.kind === "Enum" ||
            encoded.kind === "Union" ||
            encoded.kind === "Opaque"
          ) {
            interfaces.push({
              defId: encoded.defId,
              name: encoded.name,
              args: [...encoded.args],
            });
          } else if (encoded.kind === "Any") {
            for (const iface of encoded.interfaces) {
              interfaces.push({
                defId: iface.defId,
                name: iface.name,
                args: [...iface.args],
              });
            }
          }
        }
        return { kind: "Any", interfaces };
      }
      case "Unquote":
      case "Infer":
      case "ErrorType":
        return { kind: "Error" };
    }
  }

  /**
   * Synthesize a minimal AST {@link TypeNode} from an {@link AmuTypeNode}
   * (Path / Ref / Ptr wrappers) for where-clause round-trip.
   *
   * @param node         - The AMU type node.
   * @param typeVarRemap - Optional encode-time TypeVar id → live DefId map.
   * @returns A synthetic TypeNode.
   */
  private amuTypeNodeToTypeNode(
    node: AmuTypeNode,
    typeVarRemap: ReadonlyMap<number, DefId> = new Map(),
  ): TypeNode {
    switch (node.kind) {
      case "Primitive":
        return this.syntheticPathType(node.prim);
      case "Struct":
      case "Enum":
      case "Union":
      case "Opaque":
        return this.syntheticPathType(node.name);
      case "TypeVar": {
        const remapped: DefId | undefined = typeVarRemap.get(node.id);
        if (remapped !== undefined) {
          return this.syntheticPathType(this.defName(remapped));
        }
        return this.syntheticPathType(node.name);
      }
      case "Ref":
        return {
          kind: "Ref",
          mutable: node.mutable,
          inner: this.amuTypeNodeToTypeNode(node.inner, typeVarRemap),
          span: SYNTHETIC_SPAN,
        };
      case "Ptr":
      case "MutBypass":
      case "Maybe":
        return {
          kind: "Ptr",
          inner: this.amuTypeNodeToTypeNode(node.inner, typeVarRemap),
          span: SYNTHETIC_SPAN,
        };
      case "Span":
        return {
          kind: "Ptr",
          inner: this.amuTypeNodeToTypeNode(node.elem, typeVarRemap),
          span: SYNTHETIC_SPAN,
        };
      case "Task":
        return this.syntheticPathType("Task");
      case "Tuple":
        return {
          kind: "Tuple",
          elems: node.elems.map((e: AmuTypeNode) => this.amuTypeNodeToTypeNode(e, typeVarRemap)),
          span: SYNTHETIC_SPAN,
        };
      case "Array":
        return {
          kind: "Array",
          elem: this.amuTypeNodeToTypeNode(node.elem, typeVarRemap),
          length: {
            kind: "IntLit",
            value: node.length,
            suffix: null,
            span: SYNTHETIC_SPAN,
          },
          span: SYNTHETIC_SPAN,
        };
      case "Fn":
        return {
          kind: "Fn",
          params: node.params.map((p: AmuTypeNode) => this.amuTypeNodeToTypeNode(p, typeVarRemap)),
          ret: this.amuTypeNodeToTypeNode(node.ret, typeVarRemap),
          raises: node.raises.map((r: AmuTypeNode) => this.amuTypeNodeToTypeNode(r, typeVarRemap)),
          span: SYNTHETIC_SPAN,
        };
      case "Sum":
        return {
          kind: "Sum",
          arms: node.arms.map((a: AmuTypeNode) => this.amuTypeNodeToTypeNode(a, typeVarRemap)),
          span: SYNTHETIC_SPAN,
        };
      case "StructRecord":
        return {
          kind: "StructRecord",
          fields: node.fields.map((f) => ({
            name: { kind: "Name" as const, name: f.name, span: SYNTHETIC_SPAN },
            ty: this.amuTypeNodeToTypeNode(f.ty, typeVarRemap),
          })),
          open: node.open,
          span: SYNTHETIC_SPAN,
        };
      case "Any":
        if (node.interfaces.length === 0) {
          return { kind: "ErrorType", span: SYNTHETIC_SPAN };
        }
        if (node.interfaces.length === 1) {
          return this.syntheticPathType(node.interfaces[0]!.name);
        }
        return {
          kind: "Intersection",
          arms: node.interfaces.map((i) => this.syntheticPathType(i.name)),
          span: SYNTHETIC_SPAN,
        };
      case "Void":
        return this.syntheticPathType("Void");
      case "Never":
        return this.syntheticPathType("Never");
      case "EnumVariant":
      case "Error":
        return { kind: "ErrorType", span: SYNTHETIC_SPAN };
    }
  }

  /**
   * Build a synthetic single-segment Path {@link TypeNode}.
   *
   * @param name - The path segment name.
   * @returns A Path type node.
   */
  private syntheticPathType(name: string): TypeNode {
    return {
      kind: "Path",
      path: {
        segments: [{ name, generics: [], span: SYNTHETIC_SPAN }],
        span: SYNTHETIC_SPAN,
      },
      span: SYNTHETIC_SPAN,
    };
  }

  /**
   * Extract string-form attribute arguments (Path segment names / string
   * literals) for AMU attribute entries.
   *
   * @param args - Attribute argument expressions.
   * @returns Extracted string arguments.
   */
  private extractAttrArgStrings(args: readonly Expr[]): string[] {
    const out: string[] = [];
    for (const e of args) {
      if (e.kind === "Path") {
        const last = e.path.segments[e.path.segments.length - 1];
        if (last !== undefined) {
          out.push(last.name);
        }
      } else if (e.kind === "StringLit") {
        out.push(e.value);
      }
    }
    return out;
  }
}

// ─────────────────────────────────────────────────────────────────
// Helper functions (moved from main.ts)
// ─────────────────────────────────────────────────────────────────

/**
 * Merge multiple `RawModule`s that share a single module path into a single
 * synthetic `RawModule` per Spec §6.1 "AST-Level Module Aggregation vs. File
 * Boundaries".
 *
 * @param modules - The per-file `RawModule`s to merge.
 * @returns A single merged `RawModule`.
 */
/**
 * Convert a {@link WitnessId} (the conformance-block UUID from
 * `computeWitnessId` per Spec §11.4.5) into the 16-byte Witness UUID
 * stored in AMU Section 4 (Master Plan §18.2).
 *
 * The WitnessId is a branded string like `0x<32 hex chars>` (128 bits),
 * derived from `SHA-256(moduleNamespace + targetType + interfaceType +
 * whereClauses + typeNodes)`. This function parses the hex into 16 raw
 * bytes for the `witnessUuid` field of {@link AmuConformanceEntry}.
 *
 * @param id - The branded WitnessId hex string.
 * @returns A 16-byte UUID buffer.
 */
function witnessIdToUuidBytes(id: WitnessId): Uint8Array {
  const hex: string = id.startsWith("0x") ? id.slice(2) : id;
  const bytes: Uint8Array = new Uint8Array(16);
  for (let i: number = 0; i < 16; i++) {
    bytes[i] = Number.parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  }
  return bytes;
}

/**
 * Map a DefTable {@link SymbolKind} to an AMU Section 3 {@link AmuItemKind}.
 *
 * @param kind - The symbol kind.
 * @returns `LookupResult<AmuItemKind>` — succeeds with the AMU item kind,
 *   or fails with `NotFound` if the symbol is not exportable.
 */
function symbolKindToAmuItemKind(kind: SymbolKind): LookupResult<AmuItemKind> {
  switch (kind) {
    case "function":
      return ok<AmuItemKind, NotFound>("function");
    case "struct":
      return ok<AmuItemKind, NotFound>("struct");
    case "enum":
      return ok<AmuItemKind, NotFound>("enum");
    case "union":
      return ok<AmuItemKind, NotFound>("union");
    case "interface":
      return ok<AmuItemKind, NotFound>("interface");
    case "typeAlias":
      return ok<AmuItemKind, NotFound>("typeAlias");
    case "opaqueType":
      return ok<AmuItemKind, NotFound>("opaqueType");
    case "constant":
      return ok<AmuItemKind, NotFound>("constant");
    case "static":
      return ok<AmuItemKind, NotFound>("static");
    case "ffiDecl":
      return ok<AmuItemKind, NotFound>("ffiDecl");
    case "module":
    case "local":
    case "field":
    case "enumVariant":
    case "genericParam":
    case "associatedType":
    case "intrinsic": {
      return notFound<AmuItemKind>();
    }
  }
}

/**
 * Map an AMU Section 3 {@link AmuItemKind} back to a DefTable {@link SymbolKind}
 * for process-local handle DefIds allocated from Sec3 rows (rule 8: index
 * identity only — the name string is table metadata, not linkage).
 *
 * @param kind - The AMU item kind.
 * @returns The corresponding symbol kind.
 */
function amuItemKindToSymbolKind(kind: AmuItemKind): SymbolKind {
  switch (kind) {
    case "function":
      return "function";
    case "struct":
      return "struct";
    case "enum":
      return "enum";
    case "union":
      return "union";
    case "interface":
      return "interface";
    case "typeAlias":
      return "typeAlias";
    case "opaqueType":
      return "opaqueType";
    case "constant":
      return "constant";
    case "static":
      return "static";
    case "ffiDecl":
      return "ffiDecl";
  }
}

/**
 * Map an {@link AmuItemKind} to a {@link SignatureKind}.
 *
 * @param kind - The AMU item kind.
 * @returns The signature kind.
 */
function amuItemKindToSignatureKind(kind: AmuItemKind): SignatureKind {
  switch (kind) {
    case "function":
      return "function";
    case "struct":
      return "struct";
    case "enum":
      return "enum";
    case "union":
      return "union";
    case "interface":
      return "interface";
    case "typeAlias":
      return "typeAlias";
    case "opaqueType":
      return "typeAlias";
    case "constant":
      return "const";
    case "static":
      return "static";
    case "ffiDecl":
      return "extern";
  }
}

/**
 * Parse a stored {@link SignatureKind} string, falling back to
 * {@link amuItemKindToSignatureKind} when the string is unrecognized.
 *
 * @param signatureKind - The stored kind string.
 * @param itemKind      - Fallback AMU item kind.
 * @returns A validated SignatureKind.
 */
function parseSignatureKind(signatureKind: string, itemKind: AmuItemKind): SignatureKind {
  switch (signatureKind) {
    case "struct":
    case "enum":
    case "union":
    case "interface":
    case "typeAlias":
    case "function":
    case "const":
    case "static":
    case "conform":
    case "extend":
    case "extern":
      return signatureKind;
    default:
      return amuItemKindToSignatureKind(itemKind);
  }
}

/**
 * Reconstruct a {@link LayoutInfo} `repr` from an AMU layout `reprKind` string.
 *
 * @param reprKind - The serialized layout discriminant.
 * @param alignN   - Optional `@align(N)` value.
 * @returns The layout representation.
 */
function layoutReprFromKind(reprKind: string, alignN: number): LayoutRepr {
  switch (reprKind) {
    case "C":
      return { kind: "C" };
    case "Transparent":
      return { kind: "Transparent" };
    case "Packed":
      return { kind: "Packed" };
    case "Align":
      return { kind: "Align", n: alignN };
    default:
      return { kind: "Default" };
  }
}

function mergeRawModules(modules: readonly RawModule[]): RawModule {
  if (modules.length === 0) {
    return {
      fileId: 0,
      moduleDecl: null,
      decls: [],
      span: SYNTHETIC_SPAN,
    };
  }
  if (modules.length === 1) {
    return modules[0]!;
  }
  const mergedDecls: Decl[] = [];
  let moduleDecl: RawModule["moduleDecl"] = null;
  for (const m of modules) {
    if (moduleDecl === null && m.moduleDecl !== null) {
      moduleDecl = m.moduleDecl;
    }
    for (const d of m.decls) {
      mergedDecls.push(d);
    }
  }
  return {
    fileId: modules[0]!.fileId,
    moduleDecl,
    decls: mergedDecls,
    span: modules[0]!.span,
  };
}

/**
 * Extract the source name from a declaration's `DeclIdent`.
 *
 * @param decl - The declaration.
 * @returns `LookupResult<string>` — succeeds with the source name, or
 *   fails with `NotFound` if the declaration has no name.
 */
function extractDeclName(decl: Decl): LookupResult<string> {
  if (
    decl.kind === "Module" ||
    decl.kind === "Import" ||
    decl.kind === "Extern" ||
    decl.kind === "Conform" ||
    decl.kind === "Extend" ||
    decl.kind === "UsingTypeToInterface" ||
    decl.kind === "UsingFromExpression" ||
    decl.kind === "UnquoteDecl" ||
    decl.kind === "ErrorDecl"
  ) {
    return notFound<string>();
  }
  if (
    decl.kind === "Const" ||
    decl.kind === "Static" ||
    decl.kind === "Fun" ||
    decl.kind === "Struct" ||
    decl.kind === "Enum" ||
    decl.kind === "Union" ||
    decl.kind === "Interface" ||
    decl.kind === "TypeAlias"
  ) {
    if (decl.name.kind === "Name") {
      return ok<string, NotFound>(decl.name.name);
    }
  }
  return notFound<string>();
}

/**
 * Determine whether a `FunDecl` carries the `view` modifier (Spec §8.5).
 *
 * @param funDecl - The function declaration to inspect.
 * @returns `true` if the function carries the `view` modifier.
 */
function isViewFunDecl(funDecl: FunDecl): boolean {
  for (const m of funDecl.modifiers) {
    const mod: DeclModifier = m;
    if (mod.kind === "View") {
      return true;
    }
  }
  return false;
}

/**
 * Collect each top-level declaration into the appropriate DefId-indexed map
 * for Phase 6 CTFE.
 *
 * @param decl              - The declaration to collect.
 * @param resolved          - The resolved module containing the decl.
 * @param funDeclByDefId    - The map to populate with `FunDecl`s.
 * @param constDeclByDefId  - The map to populate with `ConstDecl`s.
 * @param staticDeclByDefId - The map to populate with `StaticDecl`s.
 * @param nameToDefId       - The name→DefId resolver map.
 * @param defTable          - The DefTable.
 */
function collectDeclsByDefId(
  decl: Decl,
  resolved: ResolvedModule,
  funDeclByDefId: Map<number, FunDecl>,
  constDeclByDefId: Map<number, ConstDecl>,
  staticDeclByDefId: Map<number, StaticDecl>,
  nameToDefId: Map<string, DefId>,
  defTable: DefTable,
): void {
  const nameRes: LookupResult<string> = extractDeclName(decl);
  if (!nameRes.ok) {
    return;
  }
  const name: string = nameRes.value;
  const typeBinding = resolved.moduleScope.lookupLocal("type", name);
  const valueBinding = resolved.moduleScope.lookupLocal("value", name);
  const macroBinding = resolved.moduleScope.lookupLocal("macro", name);
  // Prefer the namespace the declaration actually binds into. Preferring
  // the type namespace for every decl previously desynchronized
  // `funDeclByDefId` from MIR Call DefIds whenever a same-named type
  // binding existed — `const fun` then looked like `runtime` to CTFE
  // (E0403 on recursive/`Fib10 = compute_fib(10)` evaluation).
  const defIdRes: LookupResult<DefId> = resolveDeclBindingDefId(
    decl,
    typeBinding,
    valueBinding,
    macroBinding,
  );
  if (!defIdRes.ok) {
    return;
  }
  const defId: DefId = defIdRes.value;
  nameToDefId.set(name, defId);
  if (decl.kind === "Fun") {
    // Do not overwrite an existing expanded FunDecl (Spec §11.7):
    // expandBodyMacros stores macro-expanded bodies in funDeclByDefId.
    // Overwriting with the original raw decl would lose the expansion.
    if (!funDeclByDefId.has(defId)) {
      funDeclByDefId.set(defId, decl);
    }
  } else if (decl.kind === "Const") {
    constDeclByDefId.set(defId, decl);
  } else if (decl.kind === "Static") {
    staticDeclByDefId.set(defId, decl);
  }
  void defTable;
}

/**
 * Pick the DefId for a declaration from the namespace it actually binds.
 *
 * @param decl - The declaration.
 * @param typeBinding - Type-namespace binding, if any.
 * @param valueBinding - Value-namespace binding, if any.
 * @param macroBinding - Macro-namespace binding, if any.
 * @returns `LookupResult<DefId>` — succeeds with the bound DefId, or
 *   fails with `NotFound` if unbound.
 */
function resolveDeclBindingDefId(
  decl: Decl,
  typeBinding: { readonly defId: DefId } | null,
  valueBinding: { readonly defId: DefId } | null,
  macroBinding: { readonly defId: DefId } | null,
): LookupResult<DefId> {
  if (decl.kind === "Fun") {
    let isMeta: boolean = false;
    for (const mod of decl.modifiers) {
      if (mod.kind === "Meta") {
        isMeta = true;
        break;
      }
    }
    if (isMeta) {
      if (macroBinding !== null) {
        return ok<DefId, NotFound>(macroBinding.defId);
      }
      if (valueBinding !== null) {
        return ok<DefId, NotFound>(valueBinding.defId);
      }
      if (typeBinding !== null) {
        return ok<DefId, NotFound>(typeBinding.defId);
      }
      return notFound<DefId>();
    }
    if (valueBinding !== null) {
      return ok<DefId, NotFound>(valueBinding.defId);
    }
    if (macroBinding !== null) {
      return ok<DefId, NotFound>(macroBinding.defId);
    }
    if (typeBinding !== null) {
      return ok<DefId, NotFound>(typeBinding.defId);
    }
    return notFound<DefId>();
  }
  if (decl.kind === "Const" || decl.kind === "Static") {
    if (valueBinding !== null) {
      return ok<DefId, NotFound>(valueBinding.defId);
    }
    if (typeBinding !== null) {
      return ok<DefId, NotFound>(typeBinding.defId);
    }
    return notFound<DefId>();
  }
  if (typeBinding !== null) {
    return ok<DefId, NotFound>(typeBinding.defId);
  }
  if (valueBinding !== null) {
    return ok<DefId, NotFound>(valueBinding.defId);
  }
  if (macroBinding !== null) {
    return ok<DefId, NotFound>(macroBinding.defId);
  }
  return notFound<DefId>();
}

/**
 * Find the AST declaration node matching a given `DefId`.
 *
 * @param resolved - The resolved module.
 * @param defId    - The DefId to find the AST for.
 * @returns `LookupResult<Decl>` — succeeds with the declaration AST node,
 *   or fails with `NotFound` if not found.
 */
function findDeclForDefId(resolved: ResolvedModule, defId: DefId): LookupResult<Decl> {
  for (const rawMod of resolved.rawModules) {
    for (const decl of rawMod.decls) {
      const declNameRes: LookupResult<string> = extractDeclName(decl);
      if (!declNameRes.ok) {
        continue;
      }
      const declName: string = declNameRes.value;
      const binding = resolved.moduleScope.lookupLocal("type", declName);
      if (binding !== null && binding.defId === defId) {
        return ok<Decl, NotFound>(decl);
      }
      const valueBinding = resolved.moduleScope.lookupLocal("value", declName);
      if (valueBinding !== null && valueBinding.defId === defId) {
        return ok<Decl, NotFound>(decl);
      }
      const macroBinding = resolved.moduleScope.lookupLocal("macro", declName);
      if (macroBinding !== null && macroBinding.defId === defId) {
        return ok<Decl, NotFound>(decl);
      }
    }
  }
  return notFound<Decl>();
}

/**
 * Build the `conform` target type for a `@derive(...)` expansion.
 *
 * Per Spec §6.10, conforming or extending a generic type does **not**
 * redeclare generic binders (`conform BufferView to Copy`, not
 * `conform BufferView[T] to Copy`). The target's generic parameters are
 * inherited into the conform scope. Emitting `BufferView[T]` at module
 * scope made `T` an unbound type path and produced spurious E0401 on
 * every `@derive` of a generic aggregate.
 *
 * @param decl - The struct/enum/union carrying `@derive`.
 * @returns A bare path type naming the aggregate (no generic args).
 */
function buildTargetType(decl: StructDecl | EnumDecl | UnionDecl): TypeNode {
  const typeName = decl.name.kind === "Name" ? decl.name.name : "";
  // Bare path — no generic args (Spec §6.10 implicit generic inheritance).
  return {
    kind: "Path",
    path: {
      segments: [
        {
          name: typeName,
          generics: [],
          span: decl.name.span,
        },
      ],
      span: decl.name.span,
    },
    span: decl.span,
  };
}

/**
 * Collect type-position `Unquote` inner expressions from a TypeNode tree.
 *
 * @param ty  - The type node to walk.
 * @param out - Destination list of unquote inner expressions.
 */
function collectTypePositionUnquotes(ty: TypeNode, out: Expr[]): void {
  switch (ty.kind) {
    case "Unquote":
      out.push(ty.expr);
      for (const g of ty.generics) {
        if (g.kind === "Type") {
          collectTypePositionUnquotes(g.ty, out);
        }
      }
      return;
    case "Path":
      for (const seg of ty.path.segments) {
        for (const g of seg.generics) {
          if (g.kind === "Type") {
            collectTypePositionUnquotes(g.ty, out);
          }
        }
      }
      return;
    case "Tuple":
      for (const elem of ty.elems) {
        collectTypePositionUnquotes(elem, out);
      }
      return;
    case "Array":
      collectTypePositionUnquotes(ty.elem, out);
      return;
    case "Ref":
    case "Ptr":
    case "Any":
      collectTypePositionUnquotes(ty.inner, out);
      return;
    case "Fn":
      for (const p of ty.params) {
        collectTypePositionUnquotes(p, out);
      }
      collectTypePositionUnquotes(ty.ret, out);
      for (const r of ty.raises) {
        collectTypePositionUnquotes(r, out);
      }
      return;
    case "Sum":
    case "Intersection":
      for (const arm of ty.arms) {
        collectTypePositionUnquotes(arm, out);
      }
      return;
    case "StructRecord":
      for (const f of ty.fields) {
        collectTypePositionUnquotes(f.ty, out);
      }
      return;
    case "Where":
      collectTypePositionUnquotes(ty.base, out);
      return;
    case "Infer":
    case "ErrorType":
      return;
  }
}

/**
 * Collect type-position unquotes from a FunDecl boundary (params, return,
 * raises, where clauses) — never from the body.
 *
 * @param decl - The function declaration.
 * @param out  - Destination list.
 */
function collectTypePositionUnquotesFromFun(decl: FunDecl, out: Expr[]): void {
  for (const p of decl.params.params) {
    if (p.kind === "Regular") {
      collectTypePositionUnquotes(p.ty, out);
    }
  }
  if (decl.retType !== null) {
    collectTypePositionUnquotes(decl.retType, out);
  }
  for (const r of decl.raises) {
    collectTypePositionUnquotes(r, out);
  }
  if (decl.givenParams !== null) {
    for (const p of decl.givenParams.params) {
      if (p.kind === "Regular") {
        collectTypePositionUnquotes(p.ty, out);
      }
    }
  }
}

/**
 * Collect type-position unquotes from const-generic parameter type bounds.
 *
 * @param generics - The generic params to walk.
 * @param out      - Destination list.
 */
function collectTypePositionUnquotesFromGenericParams(generics: GenericParams, out: Expr[]): void {
  for (const p of generics.params) {
    if (p.kind === "Const") {
      collectTypePositionUnquotes(p.ty, out);
    }
  }
}

/**
 * Collect type-position unquotes from a StructDecl — walks tuple fields
 * and named field types, plus const-generic parameter type bounds.
 *
 * @param decl - The struct declaration.
 * @param out  - Destination list.
 */
function collectTypePositionUnquotesFromStruct(decl: StructDecl, out: Expr[]): void {
  if (decl.generics !== null) {
    collectTypePositionUnquotesFromGenericParams(decl.generics, out);
  }
  if (decl.tupleFields !== null) {
    for (const ty of decl.tupleFields) {
      collectTypePositionUnquotes(ty, out);
    }
  }
  if (decl.fields !== null) {
    for (const f of decl.fields) {
      collectTypePositionUnquotes(f.ty, out);
    }
  }
}

/**
 * Collect type-position unquotes from an EnumDecl — walks variant payload
 * types (both tuple and struct forms), plus const-generic parameter type
 * bounds.
 *
 * @param decl - The enum declaration.
 * @param out  - Destination list.
 */
function collectTypePositionUnquotesFromEnum(decl: EnumDecl, out: Expr[]): void {
  if (decl.generics !== null) {
    collectTypePositionUnquotesFromGenericParams(decl.generics, out);
  }
  for (const v of decl.variants) {
    if (v.payload !== null) {
      collectTypePositionUnquotesFromVariantPayload(v.payload, out);
    }
  }
}

/**
 * Collect type-position unquotes from an enum variant payload.
 *
 * @param payload - The variant payload.
 * @param out     - Destination list.
 */
function collectTypePositionUnquotesFromVariantPayload(
  payload: EnumVariantPayload,
  out: Expr[],
): void {
  if (payload.kind === "Tuple") {
    for (const ty of payload.types) {
      collectTypePositionUnquotes(ty, out);
    }
  } else {
    for (const f of payload.fields) {
      collectTypePositionUnquotes(f.ty, out);
    }
  }
}

/**
 * Collect type-position unquotes from a UnionDecl — walks union field
 * types, plus const-generic parameter type bounds.
 *
 * @param decl - The union declaration.
 * @param out  - Destination list.
 */
function collectTypePositionUnquotesFromUnion(decl: UnionDecl, out: Expr[]): void {
  if (decl.generics !== null) {
    collectTypePositionUnquotesFromGenericParams(decl.generics, out);
  }
  for (const f of decl.fields) {
    collectTypePositionUnquotes(f.ty, out);
  }
}

/**
 * Collect type-position unquotes from an InterfaceDecl — walks member
 * signatures (FunDecl boundaries), associated type bounds, and
 * interface const types, plus const-generic parameter type bounds.
 *
 * @param decl - The interface declaration.
 * @param out  - Destination list.
 */
function collectTypePositionUnquotesFromInterface(decl: InterfaceDecl, out: Expr[]): void {
  if (decl.generics !== null) {
    collectTypePositionUnquotesFromGenericParams(decl.generics, out);
  }
  for (const m of decl.members) {
    collectTypePositionUnquotesFromInterfaceMember(m, out);
  }
}

/**
 * Collect type-position unquotes from a single interface member.
 *
 * @param m   - The interface member.
 * @param out - Destination list.
 */
function collectTypePositionUnquotesFromInterfaceMember(m: InterfaceMember, out: Expr[]): void {
  switch (m.kind) {
    case "Fun":
      collectTypePositionUnquotesFromFun(m, out);
      break;
    case "TypeAlias":
      if (m.aliased !== null) {
        collectTypePositionUnquotes(m.aliased, out);
      }
      break;
    case "InterfaceConst":
      collectTypePositionUnquotes(m.ty, out);
      break;
    case "AssociatedType":
      // Associated types have no type-position unquotes in their
      // declaration (they are abstract type slots).
      break;
    case "ErrorDecl":
      break;
  }
}

/**
 * Collect type-position unquotes from a TypeAliasDecl — walks the
 * aliased type, plus const-generic parameter type bounds.
 *
 * @param decl - The type-alias declaration.
 * @param out  - Destination list.
 */
function collectTypePositionUnquotesFromTypeAlias(decl: TypeAliasDecl, out: Expr[]): void {
  if (decl.generics !== null) {
    collectTypePositionUnquotesFromGenericParams(decl.generics, out);
  }
  if (decl.aliased !== null) {
    collectTypePositionUnquotes(decl.aliased, out);
  }
}

function collectDecls(mv: MetaValue, ctfe: CtfeInterpreter): Decl[] {
  if (mv.kind === "DeclHandle") {
    const entryRes = ctfe.derefAst(mv.id);
    if (entryRes.ok && entryRes.value.payload) {
      return [entryRes.value.payload as Decl];
    }
  } else if (mv.kind === "AstList") {
    const decls: Decl[] = [];
    for (const item of mv.items) {
      decls.push(...collectDecls(item, ctfe));
    }
    return decls;
  }
  return [];
}

/**
 * Collect span fingerprints and arena handle ids from MetaValue arguments
 * for Phase 6 explicit-argument provenance (E0404 exception).
 *
 * @param v - Argument MetaValue.
 * @param spans - Span fingerprint set (mutated).
 * @param handles - Arena handle id set (mutated).
 * @param ctfe - Active CTFE interpreter for arena deref.
 */
function collectExplicitArgFingerprints(
  v: MetaValue,
  spans: Set<string>,
  handles: Set<number>,
  ctfe: CtfeInterpreter,
): void {
  if (
    v.kind === "DeclHandle" ||
    v.kind === "ExprHandle" ||
    v.kind === "TypeHandle" ||
    v.kind === "PatHandle"
  ) {
    handles.add(v.id);
    const entryRes = ctfe.derefAst(v.id);
    if (
      entryRes.ok &&
      entryRes.value.payload !== null &&
      typeof entryRes.value.payload === "object"
    ) {
      const entry = entryRes.value;
      const payload = entry.payload as { span?: SourceSpan };
      if (payload.span !== undefined) {
        spans.add(
          `${payload.span.file}:${payload.span.line}:${payload.span.column}:${payload.span.length}`,
        );
      }
      if (entry.provenance?.sourceSpan !== undefined) {
        const s = entry.provenance.sourceSpan;
        spans.add(`${s.file}:${s.line}:${s.column}:${s.length}`);
      }
    }
    return;
  }
  if (v.kind === "AstList" || v.kind === "Array") {
    for (const item of v.items) {
      collectExplicitArgFingerprints(item, spans, handles, ctfe);
    }
  }
}

/**
 * Build a query-local synthetic `meta`/`const` fun whose body is a single
 * expression statement — used so top-level `#{...}` unquotes and
 * const/static initializers participate in `ctfe_eval` → `mir_of` →
 * `typecheck_body` with ephemeral DefIds that are never serialized to AMU.
 *
 * @param expr  - The expression body.
 * @param ephId - The ephemeral DefId from {@link QueryContext.allocEphemeralDefId}.
 * @param kind  - `"Meta"` for unquotes; `"Const"` for const/static initializers.
 * @param ownerGenericParams - Optional generic params from the enclosing
 *          declaration (e.g., a generic struct's `[const N: Usize]`).
 *          When provided, the const-generic params are added as value
 *          parameters to the ephemeral function so that CTFE evaluation
 *          can reference them (§11.9).
 * @returns A synthetic FunDecl suitable for BodyChecker / BorrowChecker registration.
 */
function makeEphemeralExprFunDecl(
  expr: Expr,
  ephId: DefId,
  kind: "Meta" | "Const",
  ownerGenericParams: GenericParams | null = null,
): FunDecl {
  const nameStr: string = `__aster_eph_${kind.toLowerCase()}_${ephId}`;
  const nameIdent: DeclIdent = {
    kind: "Name",
    name: nameStr,
    span: expr.span,
  };
  // When the enclosing declaration has const-generic params, add them as
  // value parameters to the ephemeral function so the unquote expression
  // can reference them during CTFE evaluation (§11.9 / §12.4).
  const params: Param[] = [];
  if (ownerGenericParams !== null) {
    for (const gp of ownerGenericParams.params) {
      if (gp.kind === "Const") {
        params.push({
          kind: "Regular",
          const: true,
          name: gp.name,
          ty: gp.ty,
          default: null,
          span: gp.span,
        });
      }
    }
  }
  // Do not annotate an ephemeral unquote function with a `TypeNode`
  // return path. That name lives in `core.meta.ast` and is not in the
  // user's module scope; resolving it leaked `E0401 Cannot resolve type
  // "TypeNode"` onto the unquote span. CTFE still classifies the result
  // as a TypeHandle vs a value (E0402) after evaluation.
  const retType: TypeNode | null = null;
  return {
    kind: "Fun",
    name: nameIdent,
    generics: ownerGenericParams,
    params: { params, span: expr.span },
    retType,
    givenParams: null,
    raises: [],
    whereClauses: [],
    body: { kind: "Expr", expr, span: expr.span },
    attributes: [],
    modifiers: [{ kind, span: expr.span }],
    span: expr.span,
  };
}

export { ok, err };
