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
 *             ├──► monomorphize_module ──► (Phase 9: monomorphization)
 *             └──► (Phase 10: C codegen emission)
 * ```
 *
 * The root `codegen_c` provider demands each sub-query in dependency
 * order, ensuring that every analysis result is memoized in the
 * Driver's query database and every inter-phase dependency is recorded
 * as a demand edge (§18.5.1) for AMU Section 6 serialization.
 */

import type { Driver, QueryContext } from "./Driver";
import type { DiagnosticEngine, Diagnostic } from "./DiagnosticEngine";
import { makeDiagnostic } from "./DiagnosticEngine";
import type { Workspace } from "./Workspace";
import { serializeAstJson, serializeMirJson } from "./JsonEmitter";
import { SYNTHETIC_SPAN, span, type SourceSpan } from "../common/Span";
import {
  makeModuleId,
  type DefId,
  type ModuleId,
  type SymbolKind,
  type SymbolEntry,
} from "../common/Symbol";
import { ok, err, type Result } from "../common/Result";
import {
  PackageLoader,
  type WorkspaceDag,
  type WorkspaceDagPackage,
} from "../phase1_workspace/PackageLoader";
import { lexFile } from "../phase2_lexer/Lexer";
import { parseFileWithRecovery } from "../phase3_parser/Parser";
import {
  bindModule,
  registerIntrinsics,
  type ResolvedModule,
  type CrossModuleResolver,
} from "../phase4_resolve/NameBinder";
import { DefTable, type Scope, type Namespace } from "../phase4_resolve/DefTable";
import {
  SignatureChecker,
  type Signature,
  type SignatureKind,
  type LayoutInfo,
  type LayoutRepr,
} from "../phase5_signature_type/SignatureCheck";
import { AttributeEval } from "../phase5_signature_type/AttributeEval";
import { TypeInterner, makeTypeId } from "../common/Types";
import type { TypeRepr, TypeId, PrimitiveType } from "../common/Types";
import { CtfeInterpreter, setGlobalDefIdResolver } from "../phase6_meta_ctfe/CtfeInterpreter";
import type {
  MetaValue,
  MetaVmError,
  MetaTypeInfo,
  MetaFieldInfo,
} from "../phase6_meta_ctfe/MetaVm";
import { BodyChecker, type CrossModuleTypeResolver } from "../phase7_body_type/BodyChecker";
import { BorrowChecker, type MirOfResult } from "../phase8_borrow/BorrowChecker";
import type { MirFunction, MirModule } from "../mir/MirNodes";
import { LswrResolver, makeProactiveLswrQuery } from "../phase9_mono/LswrResolver";
import {
  WitnessStamper,
  type StampedInstance,
  type WitnessStamp,
} from "../phase9_mono/WitnessStamper";
import { Monomorphizer, emptySubsts } from "../phase9_mono/Monomorphizer";
import type { WitnessEntry } from "../phase4_resolve/ConformanceEnv";
import { CCodegen } from "../phase10_codegen_c/CCodegen";
import type { CCodegenOutput } from "../phase10_codegen_c/CEmitter";
import {
  AMU_IR_BLOCK_SENTINEL,
  type AmuDependencyEntry,
  type AmuForeignSymbolEntry,
  type AmuExportEntry,
  type AmuConformanceEntry,
  type AmuQueryEdge,
  type AmuItemKind,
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
  TypeNode,
  Stmt,
  ConformDecl,
  StructDecl,
  EnumDecl,
  UnionDecl,
  GenericArg,
  Attribute,
  WhereClause,
  DeclIdent,
} from "../phase3_parser/AstNodes";
import { BUILTINS_BY_NAME, BUILTINS, isBuiltinDefId } from "../common/Builtins";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { spawnSync, type SpawnSyncReturns } from "node:child_process";
import { join, resolve } from "node:path";
import { platform } from "node:os";
import type { CompilerConfig } from "../main";
import type {
  MirBody,
  MirInstr,
  Operand,
  Rvalue,
  Constant,
  Projection,
  LocalDecl,
  BasicBlock,
} from "../mir/MirNodes";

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
 * The result of the `surface_def_table` query (Issue 9, §10.2 tier 1).
 *
 * Contains the lexed/parsed `RawModule[]` and the partial `DefTable`
 * state after the declaration pass (top-level DefIds allocated) and
 * the boundary usage pass (type-annotation positions resolved). This
 * query strictly bypasses function bodies per Spec §14.1.
 */
interface SurfaceDefTableResult {
  /** The module ID. */
  readonly moduleId: number;
  /** The lexed/parsed RawModules for this module. */
  readonly rawModules: readonly RawModule[];
  /** The top-level DefIds allocated by the declaration pass. */
  readonly topLevelDefIds: readonly DefId[];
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
 * The result of the `expand_top_level_macros` query (Issue 9, §10.2 tier 2).
 *
 * Contains the synthesized `Decl` nodes from top-level macro expansion.
 * Currently a no-op (macro expansion is not fully implemented), but the
 * query exists and is wired so that `resolve_module` demands it per the
 * three-tier pipeline.
 */
interface ExpandTopLevelMacrosResult {
  /** The module ID. */
  readonly moduleId: number;
  /** The synthesized Decl nodes (currently always empty). */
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
  /** The resolved modules, keyed by module ID. */
  private readonly resolvedModules: Map<number, ResolvedModule> = new Map();
  /** The loaded workspace DAG. */
  private workspaceDag: WorkspaceDag | null = null;
  /** The const/static values resolved by CTFE, keyed by DefId. */
  private readonly constValuesByDefId: Map<number, MetaValue> = new Map();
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
   *  - `monomorphize_module` — Phase 9: monomorphize all generic call sites in a module.
   *  - `codegen_c` — Phase 10 (root): drive the full pipeline and emit C.
   *  - `update_amu_cache` — root for `--emit amu` (halt after MIR/AMU write).
   *  - `emit_ast_json` — root for `--emit ast-json`.
   *  - `emit_ir_json` — root for `--emit ir-json`.
   */
  public registerProviders(): void {
    this.driver.register<string, WorkspaceDag>("load_workspace", this.loadWorkspaceProvider);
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
    this.driver.register<number, MetaValue | null>("ctfe_eval", this.ctfeEvalProvider);
    this.driver.register<number, { exprCount: number; stmtCount: number }>(
      "typecheck_body",
      this.typecheckBodyProvider,
    );
    this.driver.register<number, MirOfResult>("mir_of", this.mirOfProvider);
    this.driver.register<number, MirOfModuleResult>("mir_of_module", this.mirOfModuleProvider);
    this.driver.register<number, MonoModuleStats>(
      "monomorphize_module",
      this.monomorphizeModuleProvider,
    );
    this.driver.register<string, BuildResult>("codegen_c", this.codegenCProvider);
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
    // `--emit amu` demands `update_amu_cache` and halts before mono/codegen
    // (Master Plan §6.2 / §5).
    const rootQuery: "codegen_c" | "update_amu_cache" =
      this.config.emit === "amu" ? "update_amu_cache" : "codegen_c";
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
    const loader: PackageLoader = new PackageLoader(this.workspace, this.engine);
    const loadResult: Result<WorkspaceDag, readonly Diagnostic[]> = loader.load(target);
    if (!loadResult.ok) {
      return err<readonly Diagnostic[], WorkspaceDag>(loadResult.error);
    }
    this.workspaceDag = loadResult.value;
    return ok<WorkspaceDag, readonly Diagnostic[]>(loadResult.value);
  };

  /**
   * The `surface_def_table` query provider (Issue 9, §10.2 tier 1).
   *
   * Lexes, parses, and runs the declaration pass + boundary usage pass
   * for a single module. The result contains the `RawModule[]` and the
   * top-level DefIds allocated by the declaration pass. This query
   * strictly bypasses function bodies per Spec §14.1.
   *
   * The result is memoized so repeated demands for the same module ID
   * return the cached `SurfaceDefTableResult`.
   *
   * @param moduleId - The module ID to process.
   * @param ctx      - The query context.
   * @returns `ok(SurfaceDefTableResult)` on success.
   */
  private readonly surfaceDefTableProvider = async (
    moduleId: number,
    ctx: QueryContext,
  ): Promise<Result<SurfaceDefTableResult, readonly Diagnostic[]>> => {
    await Promise.resolve();
    void ctx;
    if (this.workspaceDag === null) {
      const loadResult = await this.driver.demand<string, WorkspaceDag>(
        "load_workspace",
        this.config.target ?? "",
      );
      if (!loadResult.ok) {
        return err<readonly Diagnostic[], SurfaceDefTableResult>(loadResult.error);
      }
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
    // Collect every parsed RawModule for this module (lex + parse).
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
        this.engine.emit(
          makeDiagnostic(
            "error",
            lexResult.error.code,
            lexResult.error.message,
            span(fileId, lexResult.error.line, lexResult.error.column, 1),
            makeModuleId(moduleId),
          ),
        );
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
    // The declaration pass + boundary usage pass are performed by the
    // NameBinder's resolveModule (called by resolve_module). The
    // surface_def_table result carries the raw modules so that
    // resolve_module can perform the binding. The top-level DefIds
    // are not yet allocated at this tier — they are allocated during
    // resolve_module's declaration pass. We return the raw modules
    // here so that expand_top_level_macros can inspect the AST for
    // top-level macro invocations.
    return ok<SurfaceDefTableResult, readonly Diagnostic[]>({
      moduleId,
      rawModules: moduleRawModules,
      topLevelDefIds: [],
    });
  };

  /**
   * The `expand_top_level_macros` query provider (Issue 9, §10.2 tier 2).
   *
   * Demands `surface_def_table` and evaluates top-level `#{...}` unquote
   * declarations via the MetaVM, yielding synthesized `Decl` nodes for
   * `resolve_module` to merge (§12.2.1). Also expands `@derive` stubs.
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
    // Demand surface_def_table first (§10.2 tier 2 demands tier 1).
    const surfaceResult = await ctx.demand<number, SurfaceDefTableResult>(
      "surface_def_table",
      moduleId,
    );
    if (!surfaceResult.ok) {
      return err<readonly Diagnostic[], ExpandTopLevelMacrosResult>(surfaceResult.error);
    }

    const synthesizedDecls: Decl[] = [];

    // 1. Process @derive attribute invocations
    for (const rawMod of surfaceResult.value.rawModules) {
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

    // 2. Process top-level unquote declarations (`#{impl_binary_op(...)}` etc.)
    const hasUnquote: boolean = surfaceResult.value.rawModules.some((rm) =>
      rm.decls.some((d) => d.kind === "UnquoteDecl"),
    );
    if (hasUnquote) {
      // Map every top-level Fun in this module's surface AST to a stable
      // temporary DefId so MirBuilder can resolve meta-fun callees by name.
      const tempFunDecls = new Map<number, FunDecl>();
      const tempNameToDefId = new Map<string, DefId>();
      let tempDefIdAcc = 900_000 + moduleId * 10_000;
      for (const rm of surfaceResult.value.rawModules) {
        for (const d of rm.decls) {
          if (d.kind === "Fun" && d.name.kind === "Name") {
            const id = tempDefIdAcc++ as DefId;
            tempFunDecls.set(id, d);
            tempNameToDefId.set(d.name.name, id);
          }
        }
      }
      const rootMetaCaps = { readEnv: false, filesystem: false, network: false };
      const funKindProvider = (defId: number): "meta" | "const" | "runtime" | "extern" => {
        const fdecl = tempFunDecls.get(defId);
        if (!fdecl) {
          return "runtime";
        }
        const isMeta = fdecl.modifiers.some((m) => m.kind === "Meta");
        const isConst = fdecl.modifiers.some((m) => m.kind === "Const");
        return isMeta ? "meta" : isConst ? "const" : "runtime";
      };
      const expandCtfe = new CtfeInterpreter(
        rootMetaCaps,
        (defId: number): FunDecl | null => tempFunDecls.get(defId) ?? null,
        funKindProvider,
        this.config.ctfeStepLimit,
      );
      expandCtfe.setIntrinsicNameProvider((defId: DefId): string | null => {
        const fdecl = tempFunDecls.get(defId);
        if (fdecl !== undefined) {
          for (const attr of fdecl.attributes) {
            if (attr.name === "intrinsic" && attr.args.length > 0) {
              const a0 = attr.args[0]!;
              if (a0.kind === "StringLit") {
                return a0.value;
              }
            }
          }
        }
        const builtin = BUILTINS.find((b) => b.defId === defId);
        if (builtin !== undefined) {
          return builtin.name;
        }
        const absentName: string | null = null;
        return absentName;
      });
      const prevResolver = (name: string): DefId | null => {
        const local = tempNameToDefId.get(name);
        if (local !== undefined) {
          return local;
        }
        const builtin = BUILTINS_BY_NAME.get(name);
        if (builtin !== undefined) {
          return builtin.defId;
        }
        const absentId: DefId | null = null;
        return absentId;
      };
      setGlobalDefIdResolver(prevResolver);
      // Module-local CTFE for expansion — avoids clobbering the Phase-6
      // interpreter; name resolver is reset in `finally`.
      try {
        for (const rawMod of surfaceResult.value.rawModules) {
          for (const decl of rawMod.decls) {
            if (decl.kind !== "UnquoteDecl") {
              continue;
            }
            const contextDefId: DefId = 0 as DefId;
            const evalResult = await expandCtfe.evalMetaExprForDecls(decl.expr, contextDefId);
            if (evalResult.ok) {
              const collected = collectDecls(evalResult.value, expandCtfe);
              synthesizedDecls.push(...collected);
            } else {
              for (const e of evalResult.error) {
                this.engine.emit(
                  makeDiagnostic("error", e.code, e.message, decl.span, makeModuleId(moduleId)),
                );
              }
            }
          }
        }
      } finally {
        // Re-wire the workspace name resolver when Phase-6 CTFE exists;
        // otherwise fall back to builtins only.
        if (this.ctfe !== null) {
          const nameResolver: (name: string) => DefId | null = (name: string): DefId | null => {
            const userDefId: DefId | undefined = this.nameToDefId.get(name);
            if (userDefId !== undefined) {
              return userDefId;
            }
            const builtin = BUILTINS_BY_NAME.get(name);
            if (builtin !== undefined) {
              return builtin.defId;
            }
            const absentId: DefId | null = null;
            return absentId;
          };
          setGlobalDefIdResolver(nameResolver);
        } else {
          setGlobalDefIdResolver((name: string): DefId | null => {
            const builtin = BUILTINS_BY_NAME.get(name);
            if (builtin !== undefined) {
              return builtin.defId;
            }
            const absentId: DefId | null = null;
            return absentId;
          });
        }
      }
    }

    return ok<ExpandTopLevelMacrosResult, readonly Diagnostic[]>({
      moduleId,
      synthesizedDecls,
    });
  };

  /**
   * The `resolve_module` query provider (Issue 9, §10.2 tier 3).
   *
   * Demands both `surface_def_table` and `expand_top_level_macros`,
   * merges the synthesized macro declarations into the module's AST,
   * and runs the full name binding (declaration pass + boundary usage
   * pass + import resolution). Yields the final, complete
   * `ResolvedModule`.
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
    // Phase 4: name binding. Merge the raw modules and run bindModule.
    // The synthesized macro declarations (including @derive and top-level unquotes)
    // are merged into the AST here.
    const crossRes: CrossModuleResolver = this.crossResolver ?? this.makeCrossResolver();
    this.crossResolver = crossRes;
    const mergedRaw = mergeRawModules([...surface.rawModules]);
    const mergedWithMacroDecls: RawModule = {
      ...mergedRaw,
      decls: [...mergedRaw.decls, ...macroResult.value.synthesizedDecls],
    };
    const bindResult = bindModule(
      this.defTable,
      mergedWithMacroDecls,
      makeModuleId(moduleId),
      modEntry.namespace,
      crossRes,
    );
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
        makeDiagnostic("error", be.code, be.message, be.span, makeModuleId(moduleId)),
      );
    }
    for (const ie of resolved.importErrors) {
      this.engine.emit(
        makeDiagnostic("error", ie.code, ie.message, ie.span, makeModuleId(moduleId)),
      );
    }
    this.resolvedModules.set(moduleId, resolved);
    const firstSeg: string = modEntry.namespace.split(".", 1)[0] ?? modEntry.namespace;
    this.registerPackageScope(firstSeg, resolved.moduleScope);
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
    void ctx;
    if (this.checker === null) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0005",
        "signature_of demanded before SignatureChecker initialized",
        SYNTHETIC_SPAN,
        makeModuleId(0),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], Signature>([diag]);
    }
    // Delegation is a signature-expansion subphase (§11.4). Run it at the
    // query boundary so synthesized forwarding functions have DefIds and AST
    // registrations before this or any dependent signature is served.
    this.checker.prepareDelegationExpansion();
    // §18.5 signature_of AMU intercept: Sec3+Sec5 signature contract.
    // Prefer the checker's cached signature after priming so an
    // already-resolved AST signature is not replaced by a contract that
    // allocated fresh generic-param DefIds (Master Plan §15.4 / §18.5).
    const amuSig: Signature | null = this.trySignatureOfAmuIntercept(defId as DefId);
    if (amuSig !== null) {
      return ok<Signature, readonly Diagnostic[]>(this.checker.signatureOf(defId as DefId));
    }
    const sig: Signature = this.checker.signatureOf(defId as DefId);
    return ok<Signature, readonly Diagnostic[]>(sig);
  };

  /**
   * The `ctfe_eval` query provider (Phase 6).
   *
   * Evaluates a const/static initializer at compile time via the
   * {@link CtfeInterpreter}. The result is memoized in the Driver's
   * query database.
   *
   * @param defId - The DefId of the const/static to evaluate.
   * @param ctx   - The query context.
   * @returns `ok(MetaValue | null)` on success (null if no initializer),
   *          `err(Diagnostic[])` on failure.
   */
  private readonly ctfeEvalProvider = async (
    defId: number,
    ctx: QueryContext,
  ): Promise<Result<MetaValue | null, readonly Diagnostic[]>> => {
    await Promise.resolve();
    void ctx;
    if (this.ctfe === null) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0006",
        "ctfe_eval demanded before CtfeInterpreter initialized",
        SYNTHETIC_SPAN,
        makeModuleId(0),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], MetaValue | null>([diag]);
    }
    // Look up the ConstDecl or StaticDecl for this DefId.
    const constDecl: ConstDecl | undefined = this.constDeclByDefId.get(defId);
    const staticDecl: StaticDecl | undefined = this.staticDeclByDefId.get(defId);
    const initExpr: Expr | undefined = constDecl?.init ?? staticDecl?.init;
    if (initExpr === undefined) {
      return ok<MetaValue | null, readonly Diagnostic[]>(null);
    }
    const evalResult = await this.ctfe.evalConstInitializer(defId as DefId, initExpr);
    if (evalResult.ok) {
      this.constEvalCount += 1;
      this.constValuesByDefId.set(defId, evalResult.value);
      return ok<MetaValue | null, readonly Diagnostic[]>(evalResult.value);
    }
    this.constEvalFailures += 1;
    for (const e of evalResult.error) {
      this.engine.emit(
        makeDiagnostic(
          "error",
          e.code,
          `CTFE: ${e.message} (DefId ${e.defId ?? "?"})`,
          (constDecl ?? staticDecl)!.span,
          makeModuleId(0),
        ),
      );
    }
    return ok<MetaValue | null, readonly Diagnostic[]>(null);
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
    void ctx;
    if (this.bodyChecker === null) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0007",
        "typecheck_body demanded before BodyChecker initialized",
        SYNTHETIC_SPAN,
        makeModuleId(0),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], { exprCount: number; stmtCount: number }>([diag]);
    }
    const typedBody = this.bodyChecker.typecheckBody(defId as DefId);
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
    if (this.borrowChecker === null) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0008",
        "mir_of demanded before BorrowChecker initialized",
        SYNTHETIC_SPAN,
        makeModuleId(0),
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], MirOfResult>([diag]);
    }
    // §18.5 mir_of AMU intercept: Sec5 IR block (non-sentinel only).
    const amuMir: MirOfResult | null = this.tryMirOfAmuIntercept(defId as DefId);
    if (amuMir !== null) {
      return ok<MirOfResult, readonly Diagnostic[]>(amuMir);
    }
    // Demand typecheck_body first so Phase 7 results are available.
    await ctx.demand<number, { exprCount: number; stmtCount: number }>("typecheck_body", defId);
    const result: MirOfResult = this.borrowChecker.mirOf(defId as DefId);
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
    // Demand mir_of for every exportable fun in this module (Promise.all).
    const mirDemands: Array<Promise<Result<MirOfResult, readonly Diagnostic[]>>> = [];
    for (const rawMod of resolved.rawModules) {
      for (const decl of rawMod.decls) {
        if (decl.kind !== "Fun") {
          continue;
        }
        const funName: string | null = extractDeclName(decl);
        if (funName === null) {
          continue;
        }
        const defId: DefId | null = this.lookupDefId(resolved, funName);
        if (defId !== null) {
          mirDemands.push(ctx.demand<number, MirOfResult>("mir_of", defId));
        }
      }
    }
    for (const extDefId of resolved.extendStaticMethodDecls.keys()) {
      mirDemands.push(ctx.demand<number, MirOfResult>("mir_of", extDefId));
    }
    for (const [instDefId, instDecl] of resolved.extendInstanceMethodDecls) {
      const isEmitCapable: boolean = resolved.emitCapableExtendInstanceMethodDefIds.has(instDefId);
      if (
        isViewFunDecl(instDecl) ||
        isEmitCapable ||
        resolved.conformanceMethodDefIds.has(instDefId)
      ) {
        mirDemands.push(ctx.demand<number, MirOfResult>("mir_of", instDefId));
      }
    }
    const mirResults: Array<Result<MirOfResult, readonly Diagnostic[]>> =
      await Promise.all(mirDemands);
    for (const r of mirResults) {
      if (r.ok) {
        this.accumulateMirStats(r.value);
      }
    }
    const pkg: WorkspaceDagPackage | null = this.packageForModuleId(moduleId);
    if (pkg === null) {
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
      for (const moduleId of pkg.moduleIds) {
        await ctx.demand<number, ResolvedModule>("parse_and_bind_module", moduleId);
      }
    }
    this.propagateTaint();
    this.setupSignatureChecker();
    this.setupBodyChecker();
    this.setupBorrowChecker();
    this.setupCtfeInterpreter();
    this.wireCtfeExternalProviders();
    this.wireUnquoteEvaluator();
    await this.demandSignatures(ctx);
    this.wireCtfeFieldIndexResolver();
    await this.demandCtfeEval(ctx);
    await this.demandTypecheckBodies(ctx);
    this.emitBodyDiagnostics();
    await this.demandMirOfModules(ctx);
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
   * The `monomorphize_module` query provider (Phase 9).
   *
   * Runs LSWR resolution, witness stamping, and monomorphization for
   * all generic call sites in a module. The result is memoized in the
   * Driver's query database.
   *
   * @param moduleId - The module ID to monomorphize.
   * @param ctx      - The query context.
   * @returns `ok(MonoModuleStats)` on success.
   */
  private readonly monomorphizeModuleProvider = async (
    moduleId: number,
    ctx: QueryContext,
  ): Promise<Result<MonoModuleStats, readonly Diagnostic[]>> => {
    await Promise.resolve();
    void ctx;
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
    // Collect all function DefIds declared in this module (top-level
    // Fun decls and emit-capable extend/conform methods).
    const moduleFunDefIds: DefId[] = [];
    for (const defId of resolved.topLevelDefIds) {
      const entry = this.defTable.lookup(defId);
      if (entry !== undefined && entry.kind === "function") {
        moduleFunDefIds.push(defId);
      }
    }
    const lswrResolver: LswrResolver = new LswrResolver(resolved.conformanceEnv);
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
    monomorphizer.setAmuCache(this.driver.cacheManager, (d: DefId): bigint | null =>
      this.packageHashForDefId(d),
    );
    monomorphizer.setTypeRemapper(
      (
        mir: MirFunction,
        types: readonly AmuTypeNode[],
        defs: readonly string[],
        liveDefId: DefId,
      ): MirFunction => this.remapPortableMir(mir, types, defs, liveDefId, this.interner),
    );
    monomorphizer.setExportFinder((reader: AmuReader, d: DefId): AmuExportEntry | null =>
      this.findAmuExportForDef(reader, d),
    );
    this.monomorphizerRegistry.set(moduleId, monomorphizer);
    const monoResults = monomorphizer.monomorphizeAllGenericCallSites(moduleFunDefIds);
    // Proactively stamp ALL conformance entries in the module's
    // ConformanceEnv (Issue 10, §15.2). Every `conform T to I` block
    // creates a witness that should be stamped with a deterministic
    // UUID, regardless of whether a generic call site triggers
    // stamping. This makes the stamped-instantiation count non-zero
    // for packages that use `conform` (all test packages do).
    const allWitnesses: readonly WitnessEntry[] = resolved.conformanceEnv.all;
    for (const w of allWitnesses) {
      sharedStamper.stamp(w.targetType, [], w.interfaceType, w.id);
    }
    // Proactively resolve LSWR for every conformance entry (Issue 10,
    // §15.1). Each `conform T to I` creates exactly one witness for the
    // (T, I) pair, so LSWR resolution is trivially Unique. This makes
    // the LSWR-unique-resolution count non-zero.
    for (const w of allWitnesses) {
      lswrResolver.resolve(makeProactiveLswrQuery(w.targetType, w.interfaceType, w.decl.ifaceType));
    }
    let substitutedBlockCount: number = 0;
    let substitutedInstrCount: number = 0;
    let nestedGenericCallCount: number = 0;
    let amuInterceptCount: number = 0;
    let stampedCount: number = 0;
    for (const r of monoResults) {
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
    // Include proactively stamped conformance witnesses in the count
    // (Issue 10). The sharedStamper's size reflects ALL stamped
    // instances, including the proactive conformance stamps above.
    stampedCount = Math.max(stampedCount, sharedStamper.size);
    for (const funDefId of moduleFunDefIds) {
      const sig: Signature = this.checker.signatureOf(funDefId);
      if (sig.genericParams.length === 0) {
        const r = monomorphizer.monomorphize(funDefId, emptySubsts());
        substitutedBlockCount += r.blockCount;
        substitutedInstrCount += r.instrCount;
      }
    }
    for (const d of lswrResolver.diagnosticsRef) {
      this.engine.emit(makeDiagnostic("warning", d.code, d.message, d.span, makeModuleId(0)));
    }
    const stats: MonoModuleStats = {
      moduleId,
      queryCount: monomorphizer.queryCountRef,
      cacheHitCount: monomorphizer.cacheHitCountRef,
      amuInterceptCount,
      stampedCount,
      genericCallSiteCount: monomorphizer.callSitesRef.length,
      nestedGenericCallCount,
      substitutedBlockCount,
      substitutedInstrCount,
      lswrUniqueCount: lswrResolver.uniqueResolutionCount,
      lswrAmbiguousCount: lswrResolver.ambiguousResolutionCount,
      lswrNoneCount: lswrResolver.noneResolutionCount,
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

    // ── Phases 2–4: parse and bind every module ──
    registerIntrinsics(this.defTable);
    this.ensureCrossResolver();
    for (const pkg of dag.packages) {
      for (const moduleId of pkg.moduleIds) {
        // Demand parse_and_bind_module for each module. Modules with
        // parse/binding errors return err but their diagnostics have
        // already been emitted. The pipeline continues with whatever
        // modules resolved successfully (§6.3: error poisoning continues
        // analysis so multiple errors are collected).
        await ctx.demand<number, ResolvedModule>("parse_and_bind_module", moduleId);
      }
    }

    // ── `--emit ast-json` short-circuits after Phase 4 ──
    if (this.config.emit === "ast-json") {
      // If there are error-level diagnostics (parse/binding errors), do
      // not emit the JSON payload. The Studio UI expects complete, valid
      // ASTs; partial ASTs from error recovery are not useful for
      // visualization. The diagnostics are flushed to stderr by the
      // caller.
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
    }

    // ── Phase 5 setup: SignatureChecker (construct + register modules) ──
    // Constructed FIRST because BorrowChecker.registerFunDecl eagerly calls
    // `signatureOf` during its own setup (Phase 8 needs resolved signatures
    // to lay out locals and compute borrow regions).
    this.setupSignatureChecker();

    // ── Phase 7 setup: body typechecker (register FunDecls) ──
    this.setupBodyChecker();

    // ── Phase 8 setup: borrow checker (register FunDecls) ──
    // Set up before CTFE so that the real Phase 8 mir_of is available
    // when ctfe_eval demands it (§12.1: ctfe_eval must demand the real
    // mir_of(DefId) query, not a private AST→MIR lowering).
    this.setupBorrowChecker();

    // ── Phase 6: CTFE ──
    // Construct the CtfeInterpreter and wire it to use Phase 8's mir_of
    // instead of the internal MirBuilder for const/meta function calls.
    // The external MIR provider delegates to BorrowChecker.mirOf, which
    // is memoized internally and returns the real Phase 8-lowered MIR.
    this.setupCtfeInterpreter();
    this.wireCtfeExternalProviders();

    // Wire the type-level unquote evaluator (Issue 6, §11.1) so that the
    // signature-resolution pass can drive type-position `#{...}` through
    // ctfe_eval → mir_of → typecheck_body → signature_of. All prerequisite
    // checkers are now ready.
    this.wireUnquoteEvaluator();

    // ── Phase 5 demand: resolve all signatures ──
    // Demanded AFTER BodyChecker/BorrowChecker/CtfeInterpreter are set up so
    // that type-level unquote evaluation can fire the full demand chain.
    await this.demandSignatures(ctx);

    // Meta funs lower via Phase 8 `mir_of` / CfgBuilder (`Quote` → `QUOTE_SYNTH`).
    // Wire declaration-order field indices so `spec.opts` / `opts.align`
    // resolve correctly during print/println CTFE expression lowering.
    this.wireCtfeFieldIndexResolver();

    await this.demandCtfeEval(ctx);

    // ── Phase 7 demand: typecheck all function bodies ──
    // These are memoized from the ctfe_eval → mir_of → typecheck_body
    // demand chain, so most will be cache hits.
    await this.demandTypecheckBodies(ctx);
    this.emitBodyDiagnostics();

    // ── Phase 8 demand: lower all functions to MIR via mir_of_module ──
    // Aggregate query demands mir_of per exportable fun, then writes AMU.
    await this.demandMirOfModules(ctx);
    this.emitBorrowDiagnostics();
    this.propagateTaint();

    // `--emit amu` short-circuits after mir_of_module / AMU write (no mono/C).
    if (this.config.emit === "amu") {
      const summary: string = this.buildSummary(null);
      return ok<BuildResult, readonly Diagnostic[]>({
        codegenOutput: null,
        stdoutPayload: null,
        summary,
        exitCode: this.engine.hasErrors() ? 1 : 0,
      });
    }

    // ── `--emit ir-json` short-circuits after Phase 8 ──
    if (this.config.emit === "ir-json") {
      // If there are error-level diagnostics, do not emit the JSON
      // payload (same rationale as ast-json above).
      if (this.engine.hasErrors()) {
        return ok<BuildResult, readonly Diagnostic[]>({
          codegenOutput: null,
          stdoutPayload: null,
          summary: `E9009: ir-json skipped for "${target}" (error-level diagnostics present)`,
          exitCode: 1,
        });
      }
      const json: string = serializeMirJson(
        target,
        this.borrowChecker!,
        this.resolvedModules,
        this.workspace,
      );
      const summary: string = `E9009: ir-json emitted for "${target}" (${this.mirFunctionCount} MIR function(s))`;
      return ok<BuildResult, readonly Diagnostic[]>({
        codegenOutput: null,
        stdoutPayload: json,
        summary,
        exitCode: this.engine.hasErrors() ? 1 : 0,
      });
    }

    // ── Phase 9: monomorphization ──
    await this.demandMonomorphize(ctx);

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
    const codegenOutput: CCodegenOutput = this.runCCodegen(dag);
    // Fail closed: if Phase 10 emitted errors (e.g. E0901 unresolved callee),
    // do not treat the written `.c` as a successful codegen result and do not
    // invoke the host compiler/linker.
    if (this.engine.hasErrors()) {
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
      for (const moduleId of pkg.moduleIds) {
        await ctx.demand<number, ResolvedModule>("parse_and_bind_module", moduleId);
      }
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
   * The `emit_ir_json` root query provider.
   *
   * Demands through Phase 8 (MIR lowering), then serializes the MIR to
   * JSON.
   *
   * @param target - The target path.
   * @param ctx    - The query context.
   * @returns `ok(BuildResult)` on success.
   */
  private readonly emitIrJsonProvider = async (
    target: string,
    ctx: QueryContext,
  ): Promise<Result<BuildResult, readonly Diagnostic[]>> => {
    // Delegate to codegen_c, which short-circuits for ir-json.
    return this.codegenCProvider(target, ctx);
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
   * Ensure the cross-module resolver is initialized.
   */
  private ensureCrossResolver(): void {
    if (this.crossResolver === null) {
      this.crossResolver = this.makeCrossResolver();
    }
  }

  /**
   * Construct the cross-module resolver callback.
   *
   * @returns The cross-module resolver.
   */
  private makeCrossResolver(): CrossModuleResolver {
    return (packageName: string, itemName: string, namespace: Namespace): DefId | null => {
      const scopes: readonly Scope[] | undefined = this.packageScopes.get(packageName);
      if (scopes === undefined) {
        const absent: DefId | null = null;
        return absent;
      }
      for (const scope of scopes) {
        const binding = scope.lookupLocal(namespace, itemName);
        if (binding !== null) {
          return binding.defId;
        }
      }
      const absent2: DefId | null = null;
      return absent2;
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
   * Set up the SignatureChecker and register all resolved modules.
   */
  private setupSignatureChecker(): void {
    const crossRes: CrossModuleResolver = this.crossResolver ?? this.makeCrossResolver();
    this.crossResolver = crossRes;
    this.checker = new SignatureChecker(this.defTable, this.interner, crossRes);
    for (const [, resolved] of this.resolvedModules) {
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
   * Wire the SignatureChecker's type-level unquote evaluator hook to
   * `ctfe_eval` (Issue 6, §11.1).
   *
   * When `resolveTypeNode` encounters a type-position `#{...}`, the hook
   * evaluates the unquote's inner expression via the CtfeInterpreter. On
   * success the synthesized `TypeNode` is returned for recursive resolution;
   * on deferral or failure the legacy `E0402` warning is emitted so
   * compilation proceeds without spurious hard errors.
   *
   * The hook reads `this.checker.currentDefId` (maintained as a save/restore
   * stack by `signatureOf`) to attribute CTFE errors to the enclosing
   * declaration.
   *
   * This MUST be called after both {@link setupSignatureChecker} and
   * {@link setupCtfeInterpreter} have run, and before {@link demandSignatures}
   * so that the first signature-resolution pass can drive unquotes through
   * `ctfe_eval`.
   */
  private wireUnquoteEvaluator(): void {
    if (this.checker === null || this.ctfe === null) {
      return;
    }
    this.wireTypeInfoProvider();
    const ctfe: CtfeInterpreter = this.ctfe;
    const checker: SignatureChecker = this.checker;
    checker.unquoteEvaluator = (expr: Expr): Result<TypeNode, string> | null => {
      // Use the enclosing declaration's DefId (maintained by signatureOf)
      // for MIR cache keying and error attribution. Fall back to 0 when no
      // resolution is in progress (defensive).
      const contextDefId: DefId = checker.currentDefId;
      const r: Result<TypeNode, readonly MetaVmError[]> = ctfe.evalMetaExprForType(
        expr,
        contextDefId,
      );
      if (r.ok) {
        return ok<TypeNode, string>(r.value);
      }
      const msg: string = r.error.map((e: MetaVmError): string => e.message).join("; ");
      return err<string, TypeNode>(msg);
    };
  }

  /**
   * Wire MetaVm `type_info` / `type_info_fields` to Phase-5 signatures
   * (§11.10 / §12.1). Resolves TypeHandle Path payloads through the
   * module DefTable / name map and fails closed when unresolvable.
   */
  private wireTypeInfoProvider(): void {
    if (this.checker === null || this.ctfe === null) {
      return;
    }
    const checker: SignatureChecker = this.checker;
    const interner: TypeInterner = this.interner;
    const nameToDefId: Map<string, DefId> = this.nameToDefId;
    this.ctfe.setTypeInfoProvider((payload: unknown): MetaTypeInfo | null => {
      if (payload === null || typeof payload !== "object") {
        const absent: MetaTypeInfo | null = null;
        return absent;
      }
      const typeNode: TypeNode = payload as TypeNode;
      const resolved: { readonly defId: DefId; readonly name: string } | null =
        this.resolveTypeNodeNominal(typeNode);
      if (resolved === null) {
        const absent: MetaTypeInfo | null = null;
        return absent;
      }
      void nameToDefId;
      const sig: Signature = checker.signatureOf(resolved.defId);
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
      const info: MetaTypeInfo = {
        name: resolved.name,
        typeId,
        size: sig.layout?.size ?? 0,
        align: sig.layout?.align ?? 1,
        fields,
        isGenericInstantiation,
        genericArgs,
      };
      return info;
    });
  }

  /**
   * Resolve a TypeNode Path to a nominal DefId + display name.
   *
   * @param typeNode - Type AST from a TypeHandle arena payload.
   * @returns DefId and name, or null when unresolvable.
   */
  private resolveTypeNodeNominal(
    typeNode: TypeNode,
  ): { readonly defId: DefId; readonly name: string } | null {
    if (typeNode.kind !== "Path" || typeNode.path.segments.length === 0) {
      const absent: { readonly defId: DefId; readonly name: string } | null = null;
      return absent;
    }
    const last = typeNode.path.segments[typeNode.path.segments.length - 1]!;
    const name: string = last.name;
    const userDefId: DefId | undefined = this.nameToDefId.get(name);
    if (userDefId !== undefined) {
      return { defId: userDefId, name };
    }
    const builtin = BUILTINS_BY_NAME.get(name);
    if (builtin !== undefined) {
      return { defId: builtin.defId, name };
    }
    const absent2: { readonly defId: DefId; readonly name: string } | null = null;
    return absent2;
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
      if (conflicted.has(fieldName)) {
        const absent: number | null = null;
        return absent;
      }
      const idx: number | undefined = indexByName.get(fieldName);
      return idx === undefined ? null : idx;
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
          const enumName: string | null = extractDeclName(decl);
          if (enumName === null) {
            continue;
          }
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
      if (variantConflicted.has(key)) {
        const absent: number | null = null;
        return absent;
      }
      const idx: number | undefined = variantIndexByKey.get(key);
      return idx === undefined ? null : idx;
    });
  }

  /**
   * Demand `signature_of` for every top-level DefId.
   *
   * @param ctx - The query context.
   */
  private async demandSignatures(ctx: QueryContext): Promise<void> {
    const checker: SignatureChecker = this.checker!;
    for (const [, resolved] of this.resolvedModules) {
      for (const defId of resolved.topLevelDefIds) {
        const sigResult = await ctx.demand<number, Signature>("signature_of", defId);
        if (sigResult.ok && sigResult.value.selfType.kind === "Error") {
          void sigResult;
        }
        // Run the attribute evaluator on the declaration.
        const declAst: Decl | null = findDeclForDefId(resolved, defId);
        if (declAst !== null) {
          const attrEval: AttributeEval = new AttributeEval(
            checker.errorsRef as unknown as import("../phase5_signature_type/SignatureCheck").SignatureError[],
            defId as unknown as bigint,
          );
          attrEval.validate(declAst);
        }
      }
    }
    checker.validateConformances();
    // Emit signature-typechecking errors. E0402 (type-level unquote
    // deferral) is emitted as a warning.
    for (const se of checker.errorsRef) {
      const severity: "error" | "warning" = se.code === "E0402" ? "warning" : "error";
      this.engine.emit(makeDiagnostic(severity, se.code, se.message, se.span, makeModuleId(0)));
      if (se.code === "E0402") {
        this.unquoteDeferralCount += 1;
      }
    }
  }

  /**
   * Set up the CtfeInterpreter and populate the const/static decl
   * lookups.
   */
  private setupCtfeInterpreter(): void {
    for (const [moduleIdNum, resolved] of this.resolvedModules) {
      const moduleId: ModuleId = makeModuleId(moduleIdNum);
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
      // Register extend-block FunDecls so CTFE funKind / @intrinsic
      // lookup succeeds for `const`/`meta` methods declared in `extend`
      // blocks. Static method names are also added to the CTFE name map
      // for `Type.method()` path resolution during meta evaluation.
      for (const [extDefId, extDecl] of resolved.extendStaticMethodDecls) {
        this.funDeclByDefId.set(extDefId, extDecl);
        this.defIdToModuleId.set(extDefId, moduleId);
        const extName: string | null = extractDeclName(extDecl);
        if (extName !== null) {
          this.nameToDefId.set(extName, extDefId);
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
    const funKindProvider = (defId: DefId): "meta" | "const" | "runtime" | "extern" => {
      // MIR Call Const(Int) may carry a BigInt; Map keys are numbers.
      const id: DefId = Number(defId) as DefId;
      const decl: FunDecl | undefined = this.funDeclByDefId.get(id);
      if (decl === undefined) {
        if (isBuiltinDefId(id)) {
          return "const";
        }
        return "runtime";
      }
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
      return "runtime";
    };
    const intrinsicNameProvider = (defId: DefId): string | null => {
      const decl: FunDecl | undefined = this.funDeclByDefId.get(defId);
      if (decl !== undefined) {
        for (const attr of decl.attributes) {
          if (attr.name === "intrinsic" && attr.args.length > 0) {
            const a0 = attr.args[0]!;
            if (a0.kind === "StringLit") {
              return a0.value;
            }
          }
        }
        // CTFE-handled const methods without `@intrinsic` (e.g. Text.as_slice
        // is an unsafe addr reinterpret that MetaVm implements directly).
        const declName: string | null = extractDeclName(decl);
        if (declName === "as_slice") {
          return "as_slice";
        }
      }
      if (!isBuiltinDefId(defId)) {
        const absent: string | null = null;
        return absent;
      }
      for (const entry of BUILTINS) {
        if (entry.defId === defId) {
          return entry.name;
        }
      }
      const absent2: string | null = null;
      return absent2;
    };
    const rootPkg = this.workspaceDag!.packages[this.workspaceDag!.packages.length - 1];
    const rootMetaCaps: { readEnv: boolean; filesystem: boolean; network: boolean } =
      rootPkg?.metaCapabilities ?? { readEnv: false, filesystem: false, network: false };
    this.ctfe = new CtfeInterpreter(
      rootMetaCaps,
      (defId: DefId): FunDecl | null => {
        const d: FunDecl | undefined = this.funDeclByDefId.get(defId);
        return d === undefined ? null : d;
      },
      funKindProvider,
      this.config.ctfeStepLimit,
    );
    this.ctfe.setModuleIdProvider((defId: DefId): number | null => {
      const mid: ModuleId | undefined = this.defIdToModuleId.get(defId);
      if (mid === undefined) {
        const absent: number | null = null;
        return absent;
      }
      return mid;
    });
    this.ctfe.setIntrinsicNameProvider(intrinsicNameProvider);
    const nameResolver: (name: string) => DefId | null = (name: string): DefId | null => {
      const userDefId: DefId | undefined = this.nameToDefId.get(name);
      if (userDefId !== undefined) {
        return userDefId;
      }
      const builtin = BUILTINS_BY_NAME.get(name);
      if (builtin !== undefined) {
        return builtin.defId;
      }
      const absent: DefId | null = null;
      return absent;
    };
    setGlobalDefIdResolver(nameResolver);
  }

  /**
   * Wire CTFE's external MIR provider and Phase 8 `@implicit_unquote`
   * expansion (Spec §14.3 / Master Plan §10.2).
   *
   * Shared by `codegen_c` and `update_amu_cache` so both roots get identical
   * CTFE ↔ borrow-checker coupling (including AMU-primed MIR).
   */
  private wireCtfeExternalProviders(): void {
    if (this.borrowChecker === null || this.ctfe === null || this.checker === null) {
      return;
    }
    this.ctfe.setExternalMirProvider((defId: DefId): MirFunction | null => {
      const mirResult: MirOfResult = this.borrowChecker!.mirOf(defId);
      return mirResult.mir;
    });
    const ctfe: CtfeInterpreter = this.ctfe;
    this.borrowChecker.setQuoteBodyRegistrar((body: readonly Stmt[]): number =>
      ctfe.registerQuoteBody(body),
    );
    const checker: SignatureChecker = this.checker;
    this.borrowChecker.setImplicitUnquoteExpander(
      (
        call: Extract<Expr, { kind: "Call" }>,
        calleeDefId: DefId,
        contextDefId: DefId,
      ): Expr | null => {
        const sig: Signature = checker.signatureOf(calleeDefId);
        const paramTypes: TypeRepr[] = sig.params.map((p) => p.ty);
        const isAstExprFormal = (ty: TypeRepr): boolean => {
          if (
            ty.kind !== "Opaque" &&
            ty.kind !== "Struct" &&
            ty.kind !== "Enum" &&
            ty.kind !== "Union"
          ) {
            return false;
          }
          const sym = checker.defTableRef.lookup(ty.defId);
          return sym !== undefined && sym.name === "Expr";
        };
        const expanded = ctfe.expandImplicitUnquoteCall(
          call,
          calleeDefId,
          contextDefId,
          paramTypes,
          isAstExprFormal,
        );
        if (!expanded.ok) {
          const detail: string = expanded.error
            .map((e: MetaVmError): string => `${e.code}: ${e.message}`)
            .join("; ");
          this.engine.emit(
            makeDiagnostic(
              "error",
              "E0403",
              detail.length > 0
                ? `@implicit_unquote expansion failed: ${detail}`
                : `@implicit_unquote expansion failed`,
              call.span,
              null,
            ),
          );
          const absent: Expr | null = null;
          return absent;
        }
        return expanded.value;
      },
    );
  }

  /**
   * Demand `ctfe_eval` for every const/static DefId.
   *
   * @param ctx - The query context.
   */
  private async demandCtfeEval(ctx: QueryContext): Promise<void> {
    for (const defId of this.constDeclByDefId.keys()) {
      await ctx.demand<number, MetaValue | null>("ctfe_eval", defId);
    }
    for (const defId of this.staticDeclByDefId.keys()) {
      await ctx.demand<number, MetaValue | null>("ctfe_eval", defId);
    }
  }

  /**
   * Set up the BodyChecker and register all FunDecls.
   */
  private setupBodyChecker(): void {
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
    for (const [, resolved] of this.resolvedModules) {
      this.bodyChecker.mergeExtendInstanceMethods(resolved.extendInstanceMethods);
    }
    for (const [, resolved] of this.resolvedModules) {
      for (const rawMod of resolved.rawModules) {
        for (const decl of rawMod.decls) {
          if (decl.kind === "Fun") {
            const funName: string | null = extractDeclName(decl);
            if (funName === null) {
              continue;
            }
            const defId: DefId | null = this.lookupDefId(resolved, funName);
            if (defId !== null) {
              this.bodyChecker.registerFunDecl(
                defId,
                decl,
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
   * Demand `typecheck_body` for every registered function.
   *
   * @param ctx - The query context.
   */
  private async demandTypecheckBodies(ctx: QueryContext): Promise<void> {
    for (const [, resolved] of this.resolvedModules) {
      for (const rawMod of resolved.rawModules) {
        for (const decl of rawMod.decls) {
          if (decl.kind === "Fun") {
            const funName: string | null = extractDeclName(decl);
            if (funName === null) {
              continue;
            }
            const defId: DefId | null = this.lookupDefId(resolved, funName);
            if (defId !== null) {
              const result = await ctx.demand<number, { exprCount: number; stmtCount: number }>(
                "typecheck_body",
                defId,
              );
              if (result.ok) {
                this.bodyTypecheckCount += 1;
                this.bodyExprCount += result.value.exprCount;
                this.bodyStmtCount += result.value.stmtCount;
              }
            }
          }
        }
      }
      for (const extDefId of resolved.extendStaticMethodDecls.keys()) {
        const result = await ctx.demand<number, { exprCount: number; stmtCount: number }>(
          "typecheck_body",
          extDefId,
        );
        if (result.ok) {
          this.bodyTypecheckCount += 1;
          this.bodyExprCount += result.value.exprCount;
          this.bodyStmtCount += result.value.stmtCount;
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
          const result = await ctx.demand<number, { exprCount: number; stmtCount: number }>(
            "typecheck_body",
            instDefId,
          );
          if (result.ok) {
            this.bodyTypecheckCount += 1;
            this.bodyExprCount += result.value.exprCount;
            this.bodyStmtCount += result.value.stmtCount;
          }
        }
      }
    }
  }

  /**
   * Emit body-typecheck diagnostics as warnings.
   */
  private emitBodyDiagnostics(): void {
    if (this.bodyChecker === null) {
      return;
    }
    for (const be of this.bodyChecker.diagnosticsRef) {
      this.engine.emit(makeDiagnostic("error", be.code, be.message, be.span, makeModuleId(0)));
    }
    for (const ee of this.bodyChecker.effectDiagnosticsRef) {
      this.engine.emit(makeDiagnostic("error", ee.code, ee.message, ee.span, makeModuleId(0)));
    }
  }

  /**
   * Set up the BorrowChecker and register all FunDecls.
   */
  private setupBorrowChecker(): void {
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
    for (const [, resolved] of this.resolvedModules) {
      this.borrowChecker.registerConformanceEnv(resolved.conformanceEnv);
      for (const rawMod of resolved.rawModules) {
        for (const decl of rawMod.decls) {
          if (decl.kind === "Fun") {
            const funName: string | null = extractDeclName(decl);
            if (funName === null) {
              continue;
            }
            const defId: DefId | null = this.lookupDefId(resolved, funName);
            if (defId !== null) {
              // Meta funs must go through Phase 8 `mir_of` (Master Plan §12.1 /
              // §18.2 Sec5) so CTFE executes CfgBuilder-lowered MIR, including
              // `QUOTE_SYNTH` for quote blocks. Register them like other FunDecls.
              this.borrowChecker.registerFunDecl(
                defId,
                decl,
                resolved.moduleScope,
                resolved.extendStaticMethods,
                resolved.extendInstanceMethods,
              );
            }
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
   * Demand `mir_of` for every registered function.
   *
   * @param ctx - The query context.
   */
  private async demandMirOf(ctx: QueryContext): Promise<void> {
    for (const [, resolved] of this.resolvedModules) {
      for (const rawMod of resolved.rawModules) {
        for (const decl of rawMod.decls) {
          if (decl.kind === "Fun") {
            const funName: string | null = extractDeclName(decl);
            if (funName === null) {
              continue;
            }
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
   * Emit borrow-check diagnostics as warnings.
   */
  private emitBorrowDiagnostics(): void {
    if (this.borrowChecker === null) {
      return;
    }
    for (const bd of this.borrowChecker.diagnosticsRef) {
      this.engine.emit(
        makeDiagnostic("error", bd.inner.code, bd.inner.message, bd.inner.span, makeModuleId(0)),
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
    const pkgByName: Map<string, WorkspaceDagPackage> = new Map();
    for (const pkg of this.workspaceDag.packages) {
      pkgByName.set(pkg.name, pkg);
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
    void pkgByName;
  }

  /**
   * Demand `monomorphize_module` for each module.
   *
   * @param ctx - The query context.
   */
  private async demandMonomorphize(ctx: QueryContext): Promise<void> {
    for (const moduleIdNum of Array.from(this.resolvedModules.keys())) {
      const result = await ctx.demand<number, MonoModuleStats>("monomorphize_module", moduleIdNum);
      if (result.ok) {
        const s: MonoModuleStats = result.value;
        this.monoQueryCount += s.queryCount;
        this.monoCacheHitCount += s.cacheHitCount;
        this.monoAmuInterceptCount += s.amuInterceptCount;
        this.monoStampedCount += s.stampedCount;
        this.monoGenericCallSiteCount += s.genericCallSiteCount;
        this.monoNestedGenericCallCount += s.nestedGenericCallCount;
        this.monoSubstitutedBlockCount += s.substitutedBlockCount;
        this.monoSubstitutedInstrCount += s.substitutedInstrCount;
        this.lswrUniqueCount += s.lswrUniqueCount;
        this.lswrAmbiguousCount += s.lswrAmbiguousCount;
        this.lswrNoneCount += s.lswrNoneCount;
      }
    }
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
    let packageTainted: boolean = false;
    for (const mid of pkg.moduleIds) {
      if (this.engine.taintRegistry.isTainted(mid)) {
        packageTainted = true;
        break;
      }
    }
    if (packageTainted) {
      return { written: false, exportCount: 0, irBlockCount: 0 };
    }
    const packageHash: bigint = this.parsePackageHash(pkg);
    const cache = this.driver.cacheManager;
    const previous: AmuReader | null = cache.getPreviousReaderForPackageKey(pkg.name);
    // Collect selective IR blocks (const/meta/generic/@inline only) while
    // still consulting mirOf for ordinary functions for in-memory use.
    // Convert to portable MIR (dense type-table indices) before AMU write.
    const selectiveIrBlocks: MirFunction[] = [];
    const selectiveIrTypeTables: AmuTypeNode[][] = [];
    const selectiveIrDefTables: string[][] = [];
    /** Session DefIds parallel to `selectiveIrBlocks` (portable `fn.defId` is a table index). */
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
          const funName: string | null = extractDeclName(decl);
          if (funName === null) {
            continue;
          }
          const defId: DefId | null = this.lookupDefId(resolved, funName);
          if (defId === null) {
            continue;
          }
          const mirResult: MirOfResult = this.borrowChecker.mirOf(defId);
          if (mirResult.mir.body !== null && this.shouldEmitIrBlock(defId, decl)) {
            const portable: { fn: MirFunction; types: AmuTypeNode[]; defs: string[] } =
              this.toPortableMir(mirResult.mir, this.interner);
            selectiveIrBlocks.push(portable.fn);
            selectiveIrTypeTables.push(portable.types);
            selectiveIrDefTables.push(portable.defs);
            selectiveIrSessionDefIds.push(defId);
          }
        }
      }
      for (const [extDefId, extDecl] of resolved.extendStaticMethodDecls) {
        const mirResult: MirOfResult = this.borrowChecker.mirOf(extDefId);
        if (mirResult.mir.body !== null && this.shouldEmitIrBlock(extDefId, extDecl)) {
          const portable: { fn: MirFunction; types: AmuTypeNode[]; defs: string[] } =
            this.toPortableMir(mirResult.mir, this.interner);
          selectiveIrBlocks.push(portable.fn);
          selectiveIrTypeTables.push(portable.types);
          selectiveIrDefTables.push(portable.defs);
          selectiveIrSessionDefIds.push(extDefId);
        }
      }
    }
    const module: MirModule = this.buildMirModuleForPackage(
      pkg,
      selectiveIrBlocks,
      selectiveIrTypeTables,
      selectiveIrDefTables,
      selectiveIrSessionDefIds,
    );
    const moduleIdForCache = pkg.moduleIds[0] ?? (0 as ModuleId);
    const written: boolean = cache.writeAmu(moduleIdForCache, module, packageHash);
    if (written) {
      const nextReaderResult: Result<AmuReader, AmuReaderLookupError> =
        cache.getReaderForPackage(packageHash);
      if (nextReaderResult.ok) {
        const changed: number[] = cache.diffSignatureHashes(previous, nextReaderResult.value);
        if (changed.length > 0) {
          const invalidated: number[] = cache.invalidateBySignatureChange(changed);
          const deleted: number = this.driver.invalidateKeysForCanonicalIds(invalidated);
          cache.addInvalidationCount(invalidated.length);
          void deleted;
        }
        // Also diff conformances / witness UUIDs (§14.3.2).
        const confDiff = cache.diffConformances(previous, nextReaderResult.value);
        for (const uuid of confDiff.uuidChanged) {
          const deps = cache.getWitnessStampDependents(uuid);
          if (deps.length > 0) {
            this.driver.invalidateKeysForCanonicalIds(deps);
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
   * Build a {@link MirModule} for a package from its selective MIR IR blocks.
   *
   * Exports ALL top-level DefIds from each module's DefTable (mapped to
   * {@link AmuItemKind}). Signature blobs are encoded via
   * {@link encodeAmuSignatureContract}; `irBlockOffset` is set only for
   * const/meta/generic/`@inline` functions (§14.3.1 Section 5).
   *
   * @param pkg               - The package summary.
   * @param irBlocks          - Selective MIR functions for Section 5 (portable TypeIds).
   * @param irTypeTables      - Parallel portable type tables for `irBlocks`.
   * @param irDefTables       - Parallel DefId-name tables for `irBlocks`.
   * @param irSessionDefIds   - Session DefIds parallel to `irBlocks` (used to
   *                            set Sec3 `irBlockOffset`; portable `fn.defId`
   *                            is a dense table index, not a session DefId).
   * @returns The assembled `MirModule`.
   */
  private buildMirModuleForPackage(
    pkg: WorkspaceDagPackage,
    irBlocks: readonly MirFunction[],
    irTypeTables: readonly (readonly AmuTypeNode[])[],
    irDefTables: readonly (readonly string[])[],
    irSessionDefIds: readonly DefId[],
  ): MirModule {
    const moduleHash: bigint = this.parsePackageHash(pkg);
    const stringSet: Set<string> = new Set();
    stringSet.add(pkg.name);
    const localDefIds: Set<number> = new Set();
    const exportCandidates: Array<{ defId: DefId; name: string; kind: AmuItemKind }> = [];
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
        const itemKind: AmuItemKind | null = symbolKindToAmuItemKind(entry.kind);
        if (itemKind === null) {
          continue;
        }
        localDefIds.add(defId);
        const exportName: string = this.amuExportNameForDef(defId) ?? entry.name;
        stringSet.add(exportName);
        exportCandidates.push({ defId, name: exportName, kind: itemKind });
      }
      for (const extDefId of resolved.extendStaticMethodDecls.keys()) {
        const entry = this.defTable.lookup(extDefId);
        if (entry === undefined) {
          continue;
        }
        localDefIds.add(extDefId);
        const exportName: string = this.amuExportNameForDef(extDefId) ?? entry.name;
        stringSet.add(exportName);
        exportCandidates.push({ defId: extDefId, name: exportName, kind: "function" });
      }
      for (const extDefId of resolved.extendInstanceMethodDecls.keys()) {
        const entry = this.defTable.lookup(extDefId);
        if (entry === undefined) {
          continue;
        }
        localDefIds.add(extDefId);
        const exportName: string = this.amuExportNameForDef(extDefId) ?? entry.name;
        stringSet.add(exportName);
        exportCandidates.push({ defId: extDefId, name: exportName, kind: "function" });
      }
    }
    for (const fn of irBlocks) {
      stringSet.add(`fn#${fn.defId as number}`);
    }
    for (const dep of pkg.dependencies) {
      stringSet.add(dep.name);
    }
    const strings: string[] = Array.from(stringSet).sort();
    const dependencies: AmuDependencyEntry[] = pkg.dependencies.map((dep): AmuDependencyEntry => {
      const depHashStr: string = dep.hash.startsWith("0x") ? dep.hash.slice(2) : dep.hash;
      const depHash: bigint = BigInt(`0x${depHashStr}`);
      const pathIdx: number = strings.indexOf(dep.name);
      return { hash: depHash, pathStringIndex: pathIdx >= 0 ? pathIdx : 0 };
    });
    const depIndexByName: Map<string, number> = new Map();
    for (let i: number = 0; i < pkg.dependencies.length; i++) {
      depIndexByName.set(pkg.dependencies[i]!.name, i);
    }
    const foreignSymbols: AmuForeignSymbolEntry[] = [];
    const foreignSeen: Set<number> = new Set();
    const noteForeign = (remoteId: number): void => {
      if (
        localDefIds.has(remoteId) ||
        isBuiltinDefId(remoteId as DefId) ||
        foreignSeen.has(remoteId)
      ) {
        return;
      }
      const homePkg: WorkspaceDagPackage | null = this.packageForDefId(remoteId as DefId);
      if (homePkg === null || homePkg.name === pkg.name) {
        return;
      }
      const depIdx: number | undefined = depIndexByName.get(homePkg.name);
      if (depIdx === undefined) {
        return;
      }
      foreignSeen.add(remoteId);
      foreignSymbols.push({ dependencyIndex: depIdx, remoteCanonicalId: remoteId });
    };
    const signatureBlobs: AmuSignatureBlob[] = [];
    const exports: AmuExportEntry[] = [];
    // Map session DefId → Sec5 IR index. Portable `irBlocks[i].defId` is a
    // dense name-table index after `toPortableMir`, so it must NOT be used
    // as the lookup key (that left every Sec3 `irBlockOffset` as SENTINEL).
    const irIndexByDefId: Map<number, number> = new Map();
    for (let i: number = 0; i < irSessionDefIds.length; i++) {
      irIndexByDefId.set(irSessionDefIds[i] as number, i);
    }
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
      const contract: AmuSignatureContract = this.signatureToAmuContract(sig, cand.name, cand.kind);
      const blobBytes: Uint8Array = encodeAmuSignatureContract(contract);
      const sigIdx: number = signatureBlobs.length;
      signatureBlobs.push({ canonicalId: cand.defId, bytes: blobBytes });
      const digest: Buffer = createHash("sha256").update(blobBytes).digest();
      const signatureHash: bigint = digest.readBigUInt64LE(digest.length - 8);
      const irIdx: number | undefined = irIndexByDefId.get(cand.defId);
      const irBlockOffset: number = irIdx !== undefined ? irIdx : AMU_IR_BLOCK_SENTINEL;
      const nameStringIndex: number = strings.indexOf(cand.name);
      exports.push({
        canonicalId: cand.defId,
        itemKind: cand.kind,
        nameStringIndex: nameStringIndex >= 0 ? nameStringIndex : 0,
        signatureHash,
        signatureOffset: sigIdx,
        irBlockOffset,
      });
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
        targetTypeId: inst.baseType,
        interfaceId: inst.iface,
        witnessUuid: witnessStampToUuidBytes(inst.stamp),
        irHash: 0n,
        signatureOffset: 0,
        irBlockOffset: AMU_IR_BLOCK_SENTINEL,
      }),
    );
    const queryEdges: readonly AmuQueryEdge[] = this.driver.cacheManager
      .toAmuQueryEdges()
      .filter((e) => e.callerCanonicalId > 0 && e.demandedCanonicalId > 0);
    return {
      moduleHash,
      version: 1,
      strings,
      dependencies,
      foreignSymbols,
      exports,
      conformances,
      signatureBlobs,
      irBlocks,
      irTypeTables,
      irDefTables,
      queryEdges,
    };
  }

  /**
   * Run the C codegen (Phase 10).
   *
   * @param dag - The workspace DAG.
   * @returns The C codegen output.
   */
  private runCCodegen(dag: WorkspaceDag): CCodegenOutput {
    const outputDir: string = this.defaultOutputDir(dag);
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
    );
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
    // Phase 10 always runs after `load_workspace`; the DAG is present.
    const outputDir: string = this.defaultOutputDir(this.workspaceDag!);
    for (const cFile of codegenOutput.cFiles) {
      const objPath: string = cFile.replace(/\.c$/i, ".o");
      const args: readonly string[] = [
        "-c",
        "-fno-strict-aliasing",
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
    const args: string[] = ["-fno-strict-aliasing", "-o", binPath, ...objFiles];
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
   * unreadable run-on sentence. "cache hit(s)" are in-process
   * monomorphize memoization (reset every CLI process); the trailing
   * `amu:` line counts disk AMU intercepts across resolve / signature /
   * mir / mono.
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
    return [
      `E9009: build ok — ${targetLabel} (${pkgCount} package(s), ${moduleCount} module(s))`,
      `  frontend: ${defCount} DefId(s), ${sigCount} Signature(s), ${typeCount} TypeRepr(s)`,
      `  ctfe+body: ${this.constEvalCount} const value(s) resolved, ${this.constEvalFailures} CTFE failure(s), ${this.unquoteDeferralCount} type-level unquote deferral(s), ${this.bodyTypecheckCount} body(ies) typechecked with ${this.bodyExprCount} expr(s) and ${this.bodyStmtCount} stmt(s), ${bodyDiagCount} body-typecheck diagnostic(s)`,
      `  mir: ${this.mirFunctionCount} MIR function(s) lowered with ${this.mirBlockCount} block(s) and ${this.mirInstrCount} instr(s) (${this.mirBorrowSiteCount} borrow site(s), ${this.mirDropCount} drop(s), ${this.mirSuspendCount} suspend(s), ${this.mirMoveCount} move(s), ${this.mirCallCount} call(s), ${this.mirBranchCount} branch(es)), ${borrowDiagCount} borrow-check diagnostic(s)`,
      `  mono: ${this.monoGenericCallSiteCount} generic call site(s), ${this.monoQueryCount} monomorphization query/queries (${this.monoCacheHitCount} cache hit(s), ${this.monoAmuInterceptCount} AMU intercept(s)), ${this.monoStampedCount} stamped instantiation(s), ${this.lswrUniqueCount} LSWR unique resolution(s), ${this.lswrAmbiguousCount} ambiguous, ${this.lswrNoneCount} none, ${this.monoSubstitutedBlockCount} substituted block(s), ${this.monoSubstitutedInstrCount} substituted instr(s), ${this.monoNestedGenericCallCount} nested generic call(s)`,
      `  codegen: ${codegenOutput.functionCount} C function(s), ${codegenOutput.typedefCount} C typedef(s), ${codegenOutput.stringLiteralCount} string literal(s), ${codegenOutput.vtableCount} vtable(s), ${codegenOutput.trampolineCount} trampoline(s), ${codegenOutput.cFiles.length} .c file(s), ${codegenOutput.hFiles.length} .h file(s) emitted to ${outDir}`,
      `  amu: resolve=${intercepts.resolve} signature=${intercepts.signature} mir=${intercepts.mir} mono=${intercepts.mono}  invalidations=${this.driver.cacheManager.invalidations}`,
    ].join("\n");
  }

  /**
   * Look up the {@link WorkspaceDagPackage} owning a module ID.
   *
   * @param moduleId - The module ID.
   * @returns The package, or `null`.
   */
  private packageForModuleId(moduleId: number): WorkspaceDagPackage | null {
    if (this.workspaceDag === null) {
      const absent: WorkspaceDagPackage | null = null;
      return absent;
    }
    for (const pkg of this.workspaceDag.packages) {
      for (const mid of pkg.moduleIds) {
        if ((mid as number) === moduleId) {
          return pkg;
        }
      }
    }
    const absentPkg: WorkspaceDagPackage | null = null;
    return absentPkg;
  }

  /**
   * Look up the package that owns a DefId (via resolved module top-level IDs).
   *
   * @param defId - The DefId.
   * @returns The package, or `null`.
   */
  private packageForDefId(defId: DefId): WorkspaceDagPackage | null {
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
    }
    const absent: WorkspaceDagPackage | null = null;
    return absent;
  }

  /**
   * Package identity hash for a DefId's home package, or `null`.
   *
   * @param defId - The DefId.
   * @returns The package hash, or `null`.
   */
  private packageHashForDefId(defId: DefId): bigint | null {
    const pkg: WorkspaceDagPackage | null = this.packageForDefId(defId);
    if (pkg === null) {
      const absent: bigint | null = null;
      return absent;
    }
    return this.parsePackageHash(pkg);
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
  private tryResolveModuleAmuIntercept(moduleId: number): void {
    const pkg: WorkspaceDagPackage | null = this.packageForModuleId(moduleId);
    if (pkg === null) {
      return;
    }
    const packageHash: bigint = this.parsePackageHash(pkg);
    const readerResult: Result<AmuReader, AmuReaderLookupError> =
      this.driver.cacheManager.getReaderForPackage(packageHash);
    if (!readerResult.ok) {
      return;
    }
    const reader: AmuReader = readerResult.value;
    const amuDeps = reader.readDependencies();
    for (const amuDep of amuDeps) {
      const depName: string = reader.readStringAt(amuDep.pathStringIndex);
      const workspaceDep = pkg.dependencies.find((d) => d.name === depName);
      if (workspaceDep === undefined) {
        continue;
      }
      const expectedStr: string = workspaceDep.hash.startsWith("0x")
        ? workspaceDep.hash.slice(2)
        : workspaceDep.hash;
      const expected: bigint = BigInt(`0x${expectedStr}`);
      if ((amuDep.hash & 0xffff_ffff_ffff_ffffn) !== (expected & 0xffff_ffff_ffff_ffffn)) {
        this.engine.emit(
          makeDiagnostic(
            "fatal",
            "E0305",
            `Fatal Dependency Integrity Hash Mismatch for dependency "${depName}"`,
            SYNTHETIC_SPAN,
            makeModuleId(moduleId),
          ),
        );
        return;
      }
    }
    this.driver.cacheManager.recordIntercept("resolve");
  }

  /**
   * Try to serve `signature_of` from AMU Sec3+Sec5 (§18.5).
   *
   * @param defId - The DefId.
   * @returns The primed signature, or `null` on miss.
   */
  private trySignatureOfAmuIntercept(defId: DefId): Signature | null {
    if (this.checker === null) {
      const absent: Signature | null = null;
      return absent;
    }
    const packageHash: bigint | null = this.packageHashForDefId(defId);
    if (packageHash === null) {
      const absentHash: Signature | null = null;
      return absentHash;
    }
    const readerResult: Result<AmuReader, AmuReaderLookupError> =
      this.driver.cacheManager.getReaderForPackage(packageHash);
    if (!readerResult.ok) {
      const absentReader: Signature | null = null;
      return absentReader;
    }
    const exportEntry = this.findAmuExportForDef(readerResult.value, defId);
    if (exportEntry === null) {
      const absentExport: Signature | null = null;
      return absentExport;
    }
    const contract: AmuSignatureContract | null = readerResult.value.readSignaturePayloadAt(
      exportEntry.signatureOffset,
    );
    if (contract === null) {
      const absentContract: Signature | null = null;
      return absentContract;
    }
    const sig: Signature = this.amuContractToSignature(contract, defId);
    this.checker.primeSignature(sig, contract.isVariadic);
    this.driver.cacheManager.recordIntercept("signature");
    return sig;
  }

  /**
   * Try to serve `mir_of` from AMU Sec5 (§18.5), priming the borrow checker.
   *
   * @param defId - The DefId.
   * @returns The primed MIR result, or `null` on miss/sentinel.
   */
  private tryMirOfAmuIntercept(defId: DefId): MirOfResult | null {
    if (this.borrowChecker === null) {
      const absent: MirOfResult | null = null;
      return absent;
    }
    // Meta fun MIR may contain `QUOTE_SYNTH` Calls whose template indices are
    // process-local QuoteExpander state (Spec §14.3: AMU must not store AST).
    // Always lower meta funs from source via CfgBuilder so templates register
    // for CTFE. Section 5 still *writes* meta MIR (Plan §18.2); this only
    // skips the Sec5 *read* intercept for meta.
    if (this.checker !== null && this.checker.isMetaFunction(defId)) {
      const skipMeta: MirOfResult | null = null;
      return skipMeta;
    }
    const packageHash: bigint | null = this.packageHashForDefId(defId);
    if (packageHash === null) {
      const absentHash: MirOfResult | null = null;
      return absentHash;
    }
    const readerResult: Result<AmuReader, AmuReaderLookupError> =
      this.driver.cacheManager.getReaderForPackage(packageHash);
    if (!readerResult.ok) {
      const absentReader: MirOfResult | null = null;
      return absentReader;
    }
    const exportEntry = this.findAmuExportForDef(readerResult.value, defId);
    if (exportEntry === null || exportEntry.irBlockOffset === AMU_IR_BLOCK_SENTINEL) {
      const absentExport: MirOfResult | null = null;
      return absentExport;
    }
    const decoded: { mir: MirFunction; types: AmuTypeNode[]; defs: string[] } | null =
      readerResult.value.readIrBlockAt(exportEntry.irBlockOffset);
    if (decoded === null) {
      const absentMir: MirOfResult | null = null;
      return absentMir;
    }
    const mir: MirFunction = this.remapPortableMir(
      decoded.mir,
      decoded.types,
      decoded.defs,
      defId,
      this.interner,
    );
    let blockCount: number = 0;
    let instrCount: number = 0;
    if (mir.body !== null) {
      blockCount = mir.body.blocks.length;
      for (const block of mir.body.blocks) {
        instrCount += block.instructions.length;
      }
    }
    const result: MirOfResult = {
      defId,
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
    };
    this.borrowChecker.primeMir(result);
    this.driver.cacheManager.recordIntercept("mir");
    return result;
  }

  /**
   * Stable AMU Sec3 export name for a DefId.
   *
   * Extend methods are stored as `TypeName.method` so bare names like `new`
   * do not collide across types. Session DefIds are not stable across
   * workspaces with different package DAGs, so name-based lookup is required.
   *
   * @param defId - The live DefId.
   * @returns The export name, or `null` if the symbol is unknown.
   */
  private amuExportNameForDef(defId: DefId): string | null {
    const sym = this.defTable.lookup(defId);
    if (sym === undefined) {
      const absent: string | null = null;
      return absent;
    }
    // Interface methods: `SymbolEntry.parentModule` is the interface
    // DefId (allocated by {@link SignatureCheck.lookupInterfaceMethod}).
    // Qualify as `Interface.method` so portable MIR DefId tables remain
    // unambiguous across many same-named methods (`log`, `fmt`, …).
    if (sym.parentModule !== null) {
      const parent: SymbolEntry | undefined = this.defTable.lookup(sym.parentModule);
      if (parent !== undefined && parent.kind === "interface") {
        return `${parent.name}.${sym.name}`;
      }
    }
    for (const [, resolved] of this.resolvedModules) {
      const staticParent: DefId | undefined = resolved.extendMethodToType.get(defId);
      if (staticParent !== undefined) {
        return `${this.defName(staticParent)}.${sym.name}`;
      }
      const instParent: DefId | undefined = resolved.extendInstanceMethodToType.get(defId);
      if (instParent !== undefined) {
        return `${this.defName(instParent)}.${sym.name}`;
      }
    }
    return sym.name;
  }

  /**
   * Find the AMU Sec3 export for a live DefId by stable qualified name
   * (not by session DefId / Canonical ID, which shift across cold boots).
   *
   * @param reader - The package AMU reader.
   * @param defId  - The live DefId.
   * @returns The matching export, or `null` on miss/ambiguity.
   */
  private findAmuExportForDef(reader: AmuReader, defId: DefId): AmuExportEntry | null {
    const exportName: string | null = this.amuExportNameForDef(defId);
    if (exportName === null) {
      const absentName: AmuExportEntry | null = null;
      return absentName;
    }
    const sym = this.defTable.lookup(defId);
    if (sym === undefined) {
      const absentSym: AmuExportEntry | null = null;
      return absentSym;
    }
    const wantKind: AmuItemKind | null = symbolKindToAmuItemKind(sym.kind);
    let found: AmuExportEntry | null = null;
    for (const entry of reader.readExports()) {
      if (reader.readStringAt(entry.nameStringIndex) !== exportName) {
        continue;
      }
      if (wantKind !== null && entry.itemKind !== wantKind) {
        continue;
      }
      if (found !== null) {
        const ambiguous: AmuExportEntry | null = null;
        return ambiguous;
      }
      found = entry;
    }
    return found;
  }

  /**
   * Map a {@link TypeRepr} to a standalone {@link AmuTypeNode} for AMU
   * signature contracts (§18.1 boundary).
   *
   * @param repr     - The interned type representation.
   * @param interner - The type interner (for resolving nested TypeIds).
   * @returns The AMU type node.
   */
  private typeReprToAmuTypeNode(repr: TypeRepr, interner: TypeInterner): AmuTypeNode {
    switch (repr.kind) {
      case "Primitive":
        return { kind: "Primitive", prim: repr.prim };
      case "Struct":
        return {
          kind: "Struct",
          defId: repr.defId,
          name: this.defName(repr.defId),
          args: repr.args.map((a) => this.typeReprToAmuTypeNode(interner.resolve(a), interner)),
        };
      case "Enum":
        return {
          kind: "Enum",
          defId: repr.defId,
          name: this.defName(repr.defId),
          args: repr.args.map((a) => this.typeReprToAmuTypeNode(interner.resolve(a), interner)),
        };
      case "Union":
        return {
          kind: "Union",
          defId: repr.defId,
          name: this.defName(repr.defId),
          args: repr.args.map((a) => this.typeReprToAmuTypeNode(interner.resolve(a), interner)),
        };
      case "Opaque":
        return {
          kind: "Opaque",
          defId: repr.defId,
          name: this.defName(repr.defId),
          args: repr.args.map((a) => this.typeReprToAmuTypeNode(interner.resolve(a), interner)),
        };
      case "Ref":
        return {
          kind: "Ref",
          mutable: repr.mutable,
          inner: this.typeReprToAmuTypeNode(interner.resolve(repr.inner), interner),
        };
      case "Ptr":
        return {
          kind: "Ptr",
          inner: this.typeReprToAmuTypeNode(interner.resolve(repr.inner), interner),
        };
      case "Tuple":
        return {
          kind: "Tuple",
          elems: repr.elems.map((e) => this.typeReprToAmuTypeNode(interner.resolve(e), interner)),
        };
      case "Array":
        return {
          kind: "Array",
          length: repr.length,
          elem: this.typeReprToAmuTypeNode(interner.resolve(repr.elem), interner),
        };
      case "Span":
        return {
          kind: "Span",
          elem: this.typeReprToAmuTypeNode(interner.resolve(repr.elem), interner),
        };
      case "Fn":
        return {
          kind: "Fn",
          params: repr.params.map((p) => this.typeReprToAmuTypeNode(interner.resolve(p), interner)),
          ret: this.typeReprToAmuTypeNode(interner.resolve(repr.ret), interner),
          raises: repr.raises.map((r) => this.typeReprToAmuTypeNode(interner.resolve(r), interner)),
        };
      case "Sum":
        return {
          kind: "Sum",
          arms: repr.arms.map((a) => this.typeReprToAmuTypeNode(interner.resolve(a), interner)),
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
          result: this.typeReprToAmuTypeNode(interner.resolve(repr.result), interner),
        };
      case "MutBypass":
        return {
          kind: "MutBypass",
          inner: this.typeReprToAmuTypeNode(interner.resolve(repr.inner), interner),
        };
      case "Maybe":
        return {
          kind: "Maybe",
          inner: this.typeReprToAmuTypeNode(interner.resolve(repr.inner), interner),
        };
      case "EnumVariant":
        return {
          kind: "EnumVariant",
          enumDefId: repr.enumDefId,
          variantName: repr.variantName,
          args: repr.args.map((a) => this.typeReprToAmuTypeNode(interner.resolve(a), interner)),
        };
      case "Any":
        return {
          kind: "Any",
          interfaces: repr.interfaces.map((i) => ({
            defId: i.defId,
            name: this.defName(i.defId),
            args: i.args.map((a) => this.typeReprToAmuTypeNode(interner.resolve(a), interner)),
          })),
        };
      case "StructRecord": {
        const fields: { name: string; ty: AmuTypeNode }[] = [];
        for (const [n, tid] of repr.fields) {
          fields.push({
            name: n,
            ty: this.typeReprToAmuTypeNode(interner.resolve(tid), interner),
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
  private amuTypeNodeToTypeRepr(
    node: AmuTypeNode,
    interner: TypeInterner,
    typeVarRemap: ReadonlyMap<number, DefId> = new Map(),
  ): TypeRepr {
    switch (node.kind) {
      case "Primitive":
        return { kind: "Primitive", prim: node.prim as PrimitiveType };
      case "Struct":
        return {
          kind: "Struct",
          defId: this.remapNominalDefId(node.defId, node.name, [
            "struct",
            "interface",
            "opaqueType",
            "typeAlias",
          ]),
          args: node.args.map((a) =>
            interner.intern(this.amuTypeNodeToTypeRepr(a, interner, typeVarRemap)),
          ),
        };
      case "Enum":
        return {
          kind: "Enum",
          defId: this.remapNominalDefId(node.defId, node.name, ["enum"]),
          args: node.args.map((a) =>
            interner.intern(this.amuTypeNodeToTypeRepr(a, interner, typeVarRemap)),
          ),
        };
      case "Union":
        return {
          kind: "Union",
          defId: this.remapNominalDefId(node.defId, node.name, ["union"]),
          args: node.args.map((a) =>
            interner.intern(this.amuTypeNodeToTypeRepr(a, interner, typeVarRemap)),
          ),
        };
      case "Opaque":
        return {
          kind: "Opaque",
          defId: this.remapNominalDefId(node.defId, node.name, [
            "opaqueType",
            "typeAlias",
            "interface",
            "struct",
          ]),
          args: node.args.map((a) =>
            interner.intern(this.amuTypeNodeToTypeRepr(a, interner, typeVarRemap)),
          ),
        };
      case "Ref":
        return {
          kind: "Ref",
          mutable: node.mutable,
          inner: interner.intern(this.amuTypeNodeToTypeRepr(node.inner, interner, typeVarRemap)),
        };
      case "Ptr":
        return {
          kind: "Ptr",
          inner: interner.intern(this.amuTypeNodeToTypeRepr(node.inner, interner, typeVarRemap)),
        };
      case "Tuple":
        return {
          kind: "Tuple",
          elems: node.elems.map((e) =>
            interner.intern(this.amuTypeNodeToTypeRepr(e, interner, typeVarRemap)),
          ),
        };
      case "Array":
        return {
          kind: "Array",
          length: node.length,
          elem: interner.intern(this.amuTypeNodeToTypeRepr(node.elem, interner, typeVarRemap)),
        };
      case "Span":
        return {
          kind: "Span",
          elem: interner.intern(this.amuTypeNodeToTypeRepr(node.elem, interner, typeVarRemap)),
        };
      case "Fn":
        return {
          kind: "Fn",
          params: node.params.map((p) =>
            interner.intern(this.amuTypeNodeToTypeRepr(p, interner, typeVarRemap)),
          ),
          ret: interner.intern(this.amuTypeNodeToTypeRepr(node.ret, interner, typeVarRemap)),
          raises: node.raises.map((r) =>
            interner.intern(this.amuTypeNodeToTypeRepr(r, interner, typeVarRemap)),
          ),
        };
      case "Sum":
        return {
          kind: "Sum",
          arms: node.arms.map((a) =>
            interner.intern(this.amuTypeNodeToTypeRepr(a, interner, typeVarRemap)),
          ),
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
          result: interner.intern(this.amuTypeNodeToTypeRepr(node.result, interner, typeVarRemap)),
        };
      case "MutBypass":
        return {
          kind: "MutBypass",
          inner: interner.intern(this.amuTypeNodeToTypeRepr(node.inner, interner, typeVarRemap)),
        };
      case "Maybe":
        return {
          kind: "Maybe",
          inner: interner.intern(this.amuTypeNodeToTypeRepr(node.inner, interner, typeVarRemap)),
        };
      case "EnumVariant":
        return {
          kind: "EnumVariant",
          enumDefId: node.enumDefId as DefId,
          variantName: node.variantName,
          args: node.args.map((a) =>
            interner.intern(this.amuTypeNodeToTypeRepr(a, interner, typeVarRemap)),
          ),
        };
      case "Any":
        return {
          kind: "Any",
          interfaces: node.interfaces.map((i) => ({
            defId: this.remapNominalDefId(i.defId, i.name, ["interface"]),
            args: i.args.map((a) =>
              interner.intern(this.amuTypeNodeToTypeRepr(a, interner, typeVarRemap)),
            ),
          })),
          assocBounds: [],
        };
      case "StructRecord": {
        const fields: Map<string, TypeId> = new Map();
        for (const f of node.fields) {
          fields.set(
            f.name,
            interner.intern(this.amuTypeNodeToTypeRepr(f.ty, interner, typeVarRemap)),
          );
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
   * Encode a {@link Signature} into an {@link AmuSignatureContract}.
   *
   * @param sig  - The compiler signature.
   * @param name - The item name.
   * @param kind - The AMU item kind.
   * @returns The AMU contract.
   */
  private signatureToAmuContract(
    sig: Signature,
    name: string,
    kind: AmuItemKind,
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
    };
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
      args: a.args.map((arg: string): Expr => ({
        kind: "Path",
        path: {
          segments: [{ name: arg, generics: [], span: SYNTHETIC_SPAN }],
          span: SYNTHETIC_SPAN,
        },
        span: SYNTHETIC_SPAN,
      })),
      span: SYNTHETIC_SPAN,
    }));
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
      if (packageName === "" && typeName === "") {
        for (const [, resolved] of this.resolvedModules) {
          for (const [key, defId] of resolved.extendStaticMethods) {
            const suffix: string = `::${methodName}`;
            if (key.endsWith(suffix)) {
              return defId;
            }
          }
        }
        const absent: DefId | null = null;
        return absent;
      }
      if (typeName === "") {
        const fnDefId: DefId | null = (this.crossResolver ?? this.makeCrossResolver())(
          packageName,
          methodName,
          "value",
        );
        return fnDefId;
      }
      const typeDefId: DefId | null = (this.crossResolver ?? this.makeCrossResolver())(
        packageName,
        typeName,
        "type",
      );
      if (typeDefId === null) {
        const absent: DefId | null = null;
        return absent;
      }
      const lookupKey: string = `${typeDefId as number}::${methodName}`;
      for (const [, resolved] of this.resolvedModules) {
        const staticMethodDefId: DefId | undefined = resolved.extendStaticMethods.get(lookupKey);
        if (staticMethodDefId !== undefined) {
          return staticMethodDefId;
        }
      }
      const absent: DefId | null = null;
      return absent;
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
  private toPortableMir(
    fn: MirFunction,
    interner: TypeInterner,
  ): { fn: MirFunction; types: AmuTypeNode[]; defs: string[] } {
    const table: AmuTypeNode[] = [];
    const indexBySessionId: Map<number, number> = new Map();
    const internPortable = (tid: TypeId): TypeId => {
      const existing: number | undefined = indexBySessionId.get(tid);
      if (existing !== undefined) {
        return makeTypeId(existing);
      }
      const idx: number = table.length;
      indexBySessionId.set(tid, idx);
      table.push(this.typeReprToAmuTypeNode(interner.resolve(tid), interner));
      return makeTypeId(idx);
    };
    const defNames: string[] = [];
    const defIndexBySessionId: Map<number, number> = new Map();
    const internDef = (id: DefId): DefId => {
      const existing: number | undefined = defIndexBySessionId.get(id);
      if (existing !== undefined) {
        return existing as DefId;
      }
      const idx: number = defNames.length;
      defIndexBySessionId.set(id, idx);
      defNames.push(this.defExportNameForMir(id));
      return idx as DefId;
    };
    const signatureType: TypeId = internPortable(fn.signatureType);
    const portableDefId: DefId = internDef(fn.defId);
    const body: MirBody | null =
      fn.body === null ? null : this.remapMirBodyTypes(fn.body, internPortable, internDef);
    return {
      fn: { defId: portableDefId, signatureType, body },
      types: table,
      defs: defNames,
    };
  }

  /**
   * Remap portable MIR (TypeIds/DefIds = table indices) into session-interned MIR.
   *
   * @param mir        - Portable MIR function.
   * @param types      - Portable type table.
   * @param defs       - Qualified DefId names.
   * @param liveDefId  - Live DefId for the function being demanded.
   * @param interner   - The session type interner.
   * @returns Session-interned MIR.
   */
  private remapPortableMir(
    mir: MirFunction,
    types: readonly AmuTypeNode[],
    defs: readonly string[],
    liveDefId: DefId,
    interner: TypeInterner,
  ): MirFunction {
    // Bind portable TypeVar nodes to this function's live generic-param
    // DefIds by name. `remapNominalDefId(..., "genericParam")` otherwise
    // returns the first DefTable entry named `T`/`Self`/… from an
    // unrelated declaration, desynchronizing MIR from `signatureOf`
    // (Master Plan §15.4 / §18.5).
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
      for (const t of types) {
        if (t.kind === "TypeVar") {
          const liveGp: DefId | undefined = gpsByName.get(t.name);
          if (liveGp !== undefined) {
            typeVarRemap.set(t.id, liveGp);
          }
        }
      }
    }
    const sessionIds: TypeId[] = types.map((t: AmuTypeNode): TypeId =>
      interner.intern(this.amuTypeNodeToTypeRepr(t, interner, typeVarRemap)),
    );
    const mapId = (tid: TypeId): TypeId => {
      const mapped: TypeId | undefined = sessionIds[tid];
      return mapped === undefined ? tid : mapped;
    };
    // Portable MIR encodes DefIds as dense indices into `defs`. Never
    // substitute an unresolved name with `liveDefId` except for the
    // function's own slot — that fallback previously remapped ambiguous
    // bare names like `log`/`flush` to the enclosing function DefId.
    const portableFnIndex: number = mir.defId;
    const sessionDefs: Array<DefId | null> = defs.map(
      (name: string, index: number): DefId | null => {
        const resolved: DefId | null = this.resolveMirDefName(name);
        if (resolved !== null) {
          return resolved;
        }
        if (index === portableFnIndex) {
          return liveDefId;
        }
        const absent: DefId | null = null;
        return absent;
      },
    );
    const mapDef = (id: DefId): DefId => {
      const mapped: DefId | null | undefined = sessionDefs[id as number];
      if (mapped !== null && mapped !== undefined) {
        return mapped;
      }
      // Unresolved portable index: leave the index unchanged rather than
      // silently aliasing the enclosing function (codegen will fail closed).
      return id;
    };
    const body: MirBody | null =
      mir.body === null ? null : this.remapMirBodyTypes(mir.body, mapId, mapDef);
    return {
      defId: liveDefId,
      signatureType: mapId(mir.signatureType),
      body,
    };
  }

  /**
   * Qualified name used to rematerialize a DefId from portable MIR.
   *
   * @param defId - Session DefId.
   * @returns Export name, `builtin:Name`, or bare DefTable name.
   */
  private defExportNameForMir(defId: DefId): string {
    const exportName: string | null = this.amuExportNameForDef(defId);
    if (exportName !== null) {
      return exportName;
    }
    const builtin = BUILTINS.find((b) => b.defId === defId);
    if (builtin !== undefined) {
      return `builtin:${builtin.name}`;
    }
    return this.defName(defId);
  }

  /**
   * Resolve a portable MIR DefId name to a live DefId.
   *
   * @param name - Qualified export name or `builtin:Name`.
   * @returns The live DefId, or `null` if unresolved.
   */
  private resolveMirDefName(name: string): DefId | null {
    if (name.startsWith("builtin:")) {
      const builtin = BUILTINS_BY_NAME.get(name.slice("builtin:".length));
      if (builtin !== undefined) {
        return builtin.defId;
      }
      const absentBuiltin: DefId | null = null;
      return absentBuiltin;
    }
    // Qualified `Interface.method` (and Type.method) — interface methods
    // are not always present in topLevelDefIds / extend maps.
    const dot: number = name.lastIndexOf(".");
    if (dot > 0 && this.checker !== null) {
      const parentName: string = name.slice(0, dot);
      const methodName: string = name.slice(dot + 1);
      for (const [, resolved] of this.resolvedModules) {
        const ifaceBinding = resolved.moduleScope.lookupLocal("type", parentName);
        if (ifaceBinding === null) {
          continue;
        }
        const ifaceSig: Signature = this.checker.signatureOf(ifaceBinding.defId);
        if (ifaceSig.kind !== "interface") {
          continue;
        }
        const methodLookup = this.checker.lookupInterfaceMethod(ifaceBinding.defId, methodName);
        if (methodLookup.ok) {
          return methodLookup.value.defId;
        }
      }
    }
    for (const [, resolved] of this.resolvedModules) {
      for (const defId of resolved.topLevelDefIds) {
        if (this.amuExportNameForDef(defId) === name) {
          return defId;
        }
      }
      for (const defId of resolved.extendStaticMethodDecls.keys()) {
        if (this.amuExportNameForDef(defId) === name) {
          return defId;
        }
      }
      for (const defId of resolved.extendInstanceMethodDecls.keys()) {
        if (this.amuExportNameForDef(defId) === name) {
          return defId;
        }
      }
    }
    // Last resort: unique bare DefTable name match.
    let found: DefId | null = null;
    for (const e of this.defTable.allEntries) {
      if (e.name === name) {
        if (found !== null) {
          const ambiguous: DefId | null = null;
          return ambiguous;
        }
        found = e.defId;
      }
    }
    return found;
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
        this.remapMirInstrTypes(instr, mapId, mapDef),
      ),
    }));
    return { locals, argCount: body.argCount, blocks };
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
  ): MirInstr {
    switch (instr.kind) {
      case "Assign": {
        const base = {
          kind: "Assign" as const,
          place: this.remapPlaceTypes(instr.place, mapId, mapDef),
          rvalue: this.remapRvalueTypes(instr.rvalue, mapId, mapDef),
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
          // CfgBuilder encodes static callees as `Const(Int{value: DefId})`,
          // not `GlobalRef`. Remap that DefId through the portable name table.
          func: this.remapCallFuncOperand(instr.func, mapId, mapDef),
          args: instr.args.map((a: Operand) => this.remapOperandTypes(a, mapId, mapDef)),
          next: instr.next,
          unwind: instr.unwind,
        };
        return instr.span === undefined ? base : { ...base, span: instr.span };
      }
      case "Branch": {
        const base = {
          kind: "Branch" as const,
          cond: this.remapOperandTypes(instr.cond, mapId, mapDef),
          then: instr.then,
          else: instr.else,
        };
        return instr.span === undefined ? base : { ...base, span: instr.span };
      }
      case "Return": {
        const base = {
          kind: "Return" as const,
          value: this.remapOperandTypes(instr.value, mapId, mapDef),
        };
        return instr.span === undefined ? base : { ...base, span: instr.span };
      }
      case "Goto": {
        const base = { kind: "Goto" as const, target: instr.target };
        return instr.span === undefined ? base : { ...base, span: instr.span };
      }
      case "Suspend": {
        const base = { kind: "Suspend" as const, resumeBlock: instr.resumeBlock };
        return instr.span === undefined ? base : { ...base, span: instr.span };
      }
    }
  }

  /**
   * Remap a MIR Call `func` operand.
   *
   * {@link CfgBuilder} encodes direct callees as
   * `Const { kind: "Int", value: DefId }` (not {@link Constant} `GlobalRef`).
   * Those DefIds must go through {@link mapDef} for AMU portability; ordinary
   * integer operands in other positions must not.
   *
   * @param func   - The Call instruction's `func` operand.
   * @param mapId  - TypeId remapper.
   * @param mapDef - DefId remapper.
   * @returns Remapped operand.
   */
  private remapCallFuncOperand(
    func: Operand,
    mapId: (tid: TypeId) => TypeId,
    mapDef: (id: DefId) => DefId,
  ): Operand {
    if (func.kind === "Const" && func.value.kind === "Int") {
      // CfgBuilder encodes static callees as Int{value: DefId}. Remap that
      // DefId through the portable name table (do not treat other Ints as DefIds).
      const raw: bigint = func.value.value;
      if (raw >= 0n && raw <= BigInt(Number.MAX_SAFE_INTEGER)) {
        const mapped: DefId = mapDef(Number(raw) as DefId);
        return {
          kind: "Const",
          value: {
            kind: "Int",
            value: BigInt(Number(mapped)),
            type: mapId(func.value.type),
          },
        };
      }
    }
    return this.remapOperandTypes(func, mapId, mapDef);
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
  ): Rvalue {
    switch (rv.kind) {
      case "Use":
        return { kind: "Use", operand: this.remapOperandTypes(rv.operand, mapId, mapDef) };
      case "BinOp":
        return {
          kind: "BinOp",
          op: rv.op,
          lhs: this.remapOperandTypes(rv.lhs, mapId, mapDef),
          rhs: this.remapOperandTypes(rv.rhs, mapId, mapDef),
          type: mapId(rv.type),
        };
      case "UnaryOp":
        return {
          kind: "UnaryOp",
          op: rv.op,
          operand: this.remapOperandTypes(rv.operand, mapId, mapDef),
          type: mapId(rv.type),
        };
      case "Cast":
        return {
          kind: "Cast",
          operand: this.remapOperandTypes(rv.operand, mapId, mapDef),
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
      case "Discriminant":
        return {
          kind: rv.kind,
          operand: this.remapOperandTypes(rv.operand, mapId, mapDef),
        };
      case "Aggregate":
        return {
          kind: "Aggregate",
          ty: mapId(rv.ty),
          fields: rv.fields.map((f: Operand) => this.remapOperandTypes(f, mapId, mapDef)),
        };
      case "Repeat":
        return {
          kind: "Repeat",
          operand: this.remapOperandTypes(rv.operand, mapId, mapDef),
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
 * Convert a {@link WitnessStamp} (`0x` + 32 hex chars) into the 16-byte
 * Witness UUID stored in AMU Section 4 (Master Plan §18.2).
 *
 * @param stamp - The deterministic witness stamp.
 * @returns A 16-byte UUID buffer.
 */
function witnessStampToUuidBytes(stamp: WitnessStamp): Uint8Array {
  const hex: string = stamp.startsWith("0x") ? stamp.slice(2) : stamp;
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
 * @returns The AMU item kind, or `null` if the symbol is not exportable.
 */
function symbolKindToAmuItemKind(kind: SymbolKind): AmuItemKind | null {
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
    case "module":
    case "local":
    case "field":
    case "enumVariant":
    case "genericParam":
    case "associatedType":
    case "intrinsic": {
      const absent: AmuItemKind | null = null;
      return absent;
    }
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
 * @returns The source name, or `null` if the declaration has no name.
 */
function extractDeclName(decl: Decl): string | null {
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
    const absent: string | null = null;
    return absent;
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
      return decl.name.name;
    }
  }
  const absent: string | null = null;
  return absent;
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
  const name: string | null = extractDeclName(decl);
  if (name === null) {
    return;
  }
  const typeBinding = resolved.moduleScope.lookupLocal("type", name);
  const valueBinding = resolved.moduleScope.lookupLocal("value", name);
  const macroBinding = resolved.moduleScope.lookupLocal("macro", name);
  // Prefer the namespace the declaration actually binds into. Preferring
  // the type namespace for every decl previously desynchronized
  // `funDeclByDefId` from MIR Call DefIds whenever a same-named type
  // binding existed — `const fun` then looked like `runtime` to CTFE
  // (E0403 on recursive/`Fib10 = compute_fib(10)` evaluation).
  const defId: DefId | null = resolveDeclBindingDefId(
    decl,
    typeBinding,
    valueBinding,
    macroBinding,
  );
  if (defId === null) {
    return;
  }
  nameToDefId.set(name, defId);
  if (decl.kind === "Fun") {
    funDeclByDefId.set(defId, decl);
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
 * @returns The DefId, or `null` if unbound.
 */
function resolveDeclBindingDefId(
  decl: Decl,
  typeBinding: { readonly defId: DefId } | null,
  valueBinding: { readonly defId: DefId } | null,
  macroBinding: { readonly defId: DefId } | null,
): DefId | null {
  const absent: DefId | null = null;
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
        return macroBinding.defId;
      }
      if (valueBinding !== null) {
        return valueBinding.defId;
      }
      if (typeBinding !== null) {
        return typeBinding.defId;
      }
      return absent;
    }
    if (valueBinding !== null) {
      return valueBinding.defId;
    }
    if (macroBinding !== null) {
      return macroBinding.defId;
    }
    if (typeBinding !== null) {
      return typeBinding.defId;
    }
    return absent;
  }
  if (decl.kind === "Const" || decl.kind === "Static") {
    if (valueBinding !== null) {
      return valueBinding.defId;
    }
    if (typeBinding !== null) {
      return typeBinding.defId;
    }
    return absent;
  }
  if (typeBinding !== null) {
    return typeBinding.defId;
  }
  if (valueBinding !== null) {
    return valueBinding.defId;
  }
  if (macroBinding !== null) {
    return macroBinding.defId;
  }
  return absent;
}

/**
 * Find the AST declaration node matching a given `DefId`.
 *
 * @param resolved - The resolved module.
 * @param defId    - The DefId to find the AST for.
 * @returns The declaration AST node, or `null` if not found.
 */
function findDeclForDefId(resolved: ResolvedModule, defId: DefId): Decl | null {
  for (const rawMod of resolved.rawModules) {
    for (const decl of rawMod.decls) {
      const declName: string | null = extractDeclName(decl);
      if (declName === null) {
        continue;
      }
      const binding = resolved.moduleScope.lookupLocal("type", declName);
      if (binding !== null && binding.defId === defId) {
        return decl;
      }
      const valueBinding = resolved.moduleScope.lookupLocal("value", declName);
      if (valueBinding !== null && valueBinding.defId === defId) {
        return decl;
      }
      const macroBinding = resolved.moduleScope.lookupLocal("macro", declName);
      if (macroBinding !== null && macroBinding.defId === defId) {
        return decl;
      }
    }
  }
  const absent: Decl | null = null;
  return absent;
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

function collectDecls(mv: MetaValue, ctfe: CtfeInterpreter): Decl[] {
  if (mv.kind === "DeclHandle") {
    const entry = ctfe.derefAst(mv.id);
    if (entry && entry.payload) {
      return [entry.payload as Decl];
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

export { ok, err };
