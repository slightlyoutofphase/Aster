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

/**
 * A validated reusable artifact set for one dependency package
 * (Master Plan §18.5 item 5).
 *
 * Produced by `reusableArtifactForPackage` after every fail-closed check
 * passes (AMU byte identity, compiler generation, host toolchain,
 * emit-mode equality, on-disk artifact hashes).
 */
/**
 * An entry in {@link QueryOrchestrator}`'s package-scopes map: a module's
 * top-level scope plus the FULL namespace that declared it —
 * the defining-module identity the §6.1 Namespace Firewall gate reports.
 */
interface PackageScopeEntry {
  /** The module's top-level scope. */
  readonly scope: Scope;
  /** The module's full namespace path (e.g. `"lib.internal"`). */
  readonly namespace: string;
}

interface ReusablePackageArtifact {
  /** The package's canonical AMU cache-directory key. */
  readonly cacheKey: string;
  /** The manifest entry recorded by the producing build. */
  readonly entry: ArtifactPackageEntry;
  /** The directory holding the manifest and the recorded artifact files. */
  readonly manifestDir: string;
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
  E0301_NAMESPACE_FIREWALL,
  E0308_DEP_NOT_FOUND,
  E0309_IO_FAILURE,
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
  type CrossModuleResolution,
  declVisibilityTierOf,
  E0313_NON_PUB_IMPORT,
  wrapImplicitUnquoteCallsInFunBody,
  collectExpandableUnquotesInFunBody,
  collectExpandableUnquoteDeclsInFunBody,
  replaceExprInFunBody,
  replaceUnquoteDeclInFunBody,
  bindExpandedExprFragment,
  resolveValuePathInScope,
  type ImplicitUnquoteCallResolver,
} from "../phase4_resolve/NameBinder";
import {
  DefTable,
  Scope,
  type DeclVisibilityTier,
  type Namespace,
  type ScopeBinding,
  lookupInScopeChain,
} from "../phase4_resolve/DefTable";
import {
  SignatureChecker,
  type Signature,
  type LayoutInfo,
  type ParamInfo,
  type FieldInfo,
  type ResolvedWhereClause,
  type DelegatedMethodRegistration,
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
  TypeLayoutProvider,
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
import { bodyTypeErrorRelated } from "../phase7_body_type/ExprChecker";
import { BorrowChecker, type MirOfResult } from "../phase8_borrow/BorrowChecker";
import {
  amuRecordsFromClosureSites,
  closureSitesFromAmuRecords,
} from "../phase8_borrow/CfgBuilder";
import type { AmuClosureRecord, MirFunction, MirModule } from "../mir/MirNodes";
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
import { ConformanceEnv, canonicalDefRef, type WitnessId } from "../phase4_resolve/ConformanceEnv";
import { CCodegen } from "../phase10_codegen_c/CCodegen";
import { CTypeLayout, type CTypeRecord } from "../phase10_codegen_c/CTypeLayout";
import {
  constArgToMetaValue,
  constFunFoldKey,
  metaValueToFoldedConst,
  type ConstFunFoldCandidate,
  type FoldedCallValue,
} from "../phase10_codegen_c/CtfeFold";
import type { CCodegenOutput } from "../phase10_codegen_c/CEmitter";
import type { ReusedPackageArtifact } from "../phase10_codegen_c/CCodegen";
import {
  ARTIFACT_MANIFEST_VERSION,
  isPackageArtifactEntryReusable,
  readArtifactManifest,
  sha256File,
  writeArtifactManifestAtomic,
  type ArtifactHostFingerprint,
  type ArtifactManifestFile,
  type ArtifactPackageEntry,
} from "./ArtifactManifest";
import { compilerBuildStamp } from "../common/CompilerBuildStamp";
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
  type AmuSigField,
  type AmuTypeNode,
  type AmuSigLayout,
  type AmuWhereClause,
  type AmuAttributeEntry,
} from "../amu/AmuFormat";
import { computeIdentityBodyIrHash, encodeAmuSignatureContract } from "../amu/AmuWriter";
import {
  amuItemKindToSignatureKind,
  amuItemKindToSymbolKind,
  isZeroWitnessUuid,
  layoutReprFromKind,
  parseSignatureKind,
  symbolKindToAmuItemKind,
  uuidBytesToWitnessId,
  witnessIdToUuidBytes,
} from "./AmuKindMapping";
import {
  collectTypePositionUnquotes,
  collectTypePositionUnquotesFromEnum,
  collectTypePositionUnquotesFromFun,
  collectTypePositionUnquotesFromInterface,
  collectTypePositionUnquotesFromStruct,
  collectTypePositionUnquotesFromTypeAlias,
  collectTypePositionUnquotesFromUnion,
} from "./TypePositionUnquotes";
import type { AmuReader } from "../amu/AmuReader";
import { CacheManager, type AmuReaderLookupError, type AmuWriteOutcome } from "./CacheManager";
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
  UnionDecl,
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
/**
 * Builtins whose values carry a DEDICATED TypeRepr variant (kind
 * "Task" / "Maybe" / "Span" / "MutBypass") rather than the nominal
 * struct repr their source declaration produces. AMU source-free
 * extend-method registration must key these under the BUILTIN DefId —
 * that is the DefId Phase 7's `typeDefIdOfRepr` derives from the
 * intrinsic repr on the consumer side. (Text/Bytes are structural
 * aliases handled separately by the Span[U8] alias fallbacks.)
 */
const INTRINSIC_REPR_BUILTIN_NAMES: ReadonlySet<string> = new Set<string>([
  "Task",
  "Maybe",
  "Span",
  "MutBypass",
]);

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
import { join, resolve, basename } from "node:path";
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
 * Recursion guard: maximum in-flight `monomorphize`
 * demand depth. Real programs nest generic instantiations a handful of
 * levels (type-constructor depth ≈ nesting); 128 sits far above every
 * legitimate body and can only be exceeded by a demand chain growing at
 * novel types each level — non-termination, fatal F0011.
 */
const MONO_DEPTH_BUDGET: number = 128;

/**
 * Recursion guard: maximum distinct demanded
 * `monomorphize` keys per session. Bounds the total specialization
 * population; a finite program's instantiations are bounded by its call
 * graph × type lattice, which for real code is orders of magnitude below
 * 65536. Exhaustion is fatal F0011, never a hang or OOM.
 */
const MONO_INSTANTIATION_BUDGET: number = 65536;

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
  /**
   * Identity support: DefIds the AMU loader bound for the
   * compile-time AST `Expr` handle (module namespace `core.meta_ast`,
   * bare name `Expr`). In source-free/warm-cache mode the Expr arrives
   * remapped with a null parent module, so the workspace-mode module-
   * chain identity cannot apply — this load-time record is the AMU
   * branch's identity source for `isAstExprTypeRepr`.
   */
  private readonly metaAstExprDefIds: Set<number> = new Set();
  /** The type interner (canonical TypeRepr cache). */
  private interner: TypeInterner = new TypeInterner();
  /** The signature checker (Phase 5). */
  private checker: SignatureChecker | null = null;
  /**
   * Encoded generic-parameter id → live DefId, keyed by package hash.
   *
   * A type and its extend methods share one parameter DefId in source
   * (Spec §6.10 implicit generic inheritance). Each AMU signature
   * contract records that same id. Decoding every contract with a fresh
   * DefId splits the parameter in two, so MIR TypeVars and the
   * monomorphizer's substitution keys no longer match (Master Plan §15.4).
   */
  private readonly amuGenericParamByPackage: Map<string, DefId> = new Map();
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
  /** E0306 collisions already reported by delegation environment merges (dedup). */
  private readonly reportedDelegationCollisions: Set<string> = new Set();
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
   * Session memo of §18.5 item 5 artifact-reuse validation results, keyed
   * by the package's canonical cache key. A `notFound` result = validated
   * as not reusable (the package compiles from source); an `ok` value
   * carries the manifest entry consumed by codegen/link/manifest
   * recording.
   *
   * The memo is sound for the process lifetime: an `ok` result means the
   * package is intercepted (its AMU is never rewritten mid-build), and a
   * `notFound` result pins the package to the source path for this build
   * even if a source rebuild refreshes its AMU afterwards.
   */
  private readonly artifactReuseMemo: Map<string, LookupResult<ReusablePackageArtifact>> =
    new Map();
  /**
   * The validated reusable dependency packages for the running build,
   * computed once after `load_workspace` and consumed by Phase 10
   * (translation-unit skip + specialization routing) and the linker
   * (recorded `.o` substitution).
   */
  private sessionReusableArtifacts: ReadonlyMap<string, ReusablePackageArtifact> = new Map();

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
    // Master Plan §5: `parse_file(ModuleId)` owns lex + parse.
    // `surface_def_table` and `resolve_module` demand this query; they never
    // lex or parse source themselves.
    this.driver.register<number, readonly RawModule[]>("parse_file", this.parseFileProvider);
    // Three-tier name resolution (§10.2):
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
   * The `parse_file` query provider (Master Plan §5).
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
            E0309_IO_FAILURE,
            `failed to read source file ${filePath}: ${msg}`,
            SYNTHETIC_SPAN,
            makeModuleId(moduleId),
          ),
        );
        continue;
      }
      const lexResult = lexFile(fileId, sourceBytes);
      if (!lexResult.ok) {
        // `lexFile` errs ONLY on the UTF-8 validation step —
        // Plan §8.2 makes E0001 ("Source file contains invalid UTF-8")
        // a FATAL abort, not a skip-and-continue error. The previous
        // handling emitted the diagnostic at `error` severity and
        // `continue`d past the file, so a corrupt source silently
        // dropped out of the compilation while the build went on
        // without its declarations (the module taint barrier was the
        // only thing keeping the final output honest). Emit at `fatal`
        // severity and abort the whole provider, mirroring the
        // E0301/E0305 fatal pattern below.
        for (const lexErr of lexResult.error) {
          this.engine.emit(
            makeDiagnostic(
              "fatal",
              lexErr.code,
              lexErr.message,
              span(fileId, lexErr.line, lexErr.column, 1),
              makeModuleId(moduleId),
            ),
          );
        }
        const utf8Diag: Diagnostic = makeDiagnostic(
          "fatal",
          lexResult.error[0]?.code ?? "E0001",
          `aborting: ${filePath} cannot be lexed (${lexResult.error[0]?.message ?? "invalid UTF-8"}); Plan §8.2 mandates a fatal abort for E0001`,
          SYNTHETIC_SPAN,
          makeModuleId(moduleId),
        );
        this.engine.emit(utf8Diag);
        return err<readonly Diagnostic[], readonly RawModule[]>([utf8Diag]);
      }
      const parseOutput = parseFileWithRecovery(fileId, lexResult.value);
      for (const pe of parseOutput.errors) {
        this.engine.emit(
          makeDiagnostic("error", pe.code, pe.message, pe.span, makeModuleId(moduleId)),
        );
      }
      // Namespace Firewall — declaration check (Master Plan §7.1, Spec
      // §14.6.2). The loader enforces the physical-path mapping; THIS is
      // the Plan §7.1 letter: the file's parsed `module` declaration path
      // must be explicitly authorized by its OWN package's manifest
      // `modules` array. A file named per the manifest but declaring a
      // rogue `module` path is a fatal security violation, instantly
      // aborting compilation. Files without a declaration (legal in
      // ephemeral periphery) contribute to their path-derived namespace,
      // which the loader's check authorizes. Ephemeral single-file mode
      // synthesizes `modules = [basename]`, so the same rule enforces
      // §14.6.4: a declared path differing from the basename is fatal.
      const pkgEntry = this.workspace.getPackage(modEntry.packageName);
      if (pkgEntry === undefined) {
        const diag: Diagnostic = makeDiagnostic(
          "fatal",
          "F0004",
          `module ${modEntry.namespace} references unregistered package ${modEntry.packageName}`,
          SYNTHETIC_SPAN,
          makeModuleId(moduleId),
        );
        this.engine.emit(diag);
        return err<readonly Diagnostic[], readonly RawModule[]>([diag]);
      }
      const moduleDecl = parseOutput.module.moduleDecl;
      if (moduleDecl !== null) {
        const declaredPath: string = moduleDecl.path.segments.map((seg) => seg.name).join(".");
        if (!pkgEntry.manifest.modules.includes(declaredPath)) {
          const diag: Diagnostic = makeDiagnostic(
            "fatal",
            E0301_NAMESPACE_FIREWALL,
            `Module path "${declaredPath}" declared in ${fileEntry.path} is not declared in the Namespace Firewall of package.manifest (authorized: ${pkgEntry.manifest.modules.join(", ")})`,
            moduleDecl.span,
            makeModuleId(moduleId),
          );
          this.engine.emit(diag);
          return err<readonly Diagnostic[], readonly RawModule[]>([diag]);
        }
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
    // For dependencies with a validated AMU, serve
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
    // Lex + parse live in `parse_file`. Demand that query; never
    // read source bytes from this provider.
    const parseResult = await ctx.demand<number, readonly RawModule[]>("parse_file", moduleId);
    if (!parseResult.ok) {
      return err<readonly Diagnostic[], SurfaceDefTableResult>(parseResult.error);
    }
    // Master Plan §12.2.1: never mutate the memoized `parse_file` arrays
    // — nor the decl objects they contain: the array-
    // only clone still shared every Decl, so the Phase 4 open-record
    // desugar wrote through to the memoized AST.
    const moduleRawModules: RawModule[] = cloneRawModulesForBuild(parseResult.value);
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
      if (!this.retainUnusedWarning(be.code, be.span)) {
        continue;
      }
      this.engine.emit(
        makeDiagnostic(
          severityForCode(be.code),
          be.code,
          be.message,
          be.span,
          makeModuleId(moduleId),
          bodyTypeErrorRelated(be),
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
    this.registerPackageScope(firstSeg, surface.moduleScope, modEntry.namespace);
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
    // Dependencies with a validated AMU are primed from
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
    // TypeAlias declarations are included: `@derive(Copy)` on a generic
    // opaque handle (e.g. `core.meta_ast`'s `AstList[T]`) must reach the
    // witness pipeline as a synthesized ConformDecl, not flow through the
    // Phase 8 attribute scan alone.
    for (const rawMod of surface.rawModules) {
      for (const decl of rawMod.decls) {
        if (
          decl.kind === "Struct" ||
          decl.kind === "Enum" ||
          decl.kind === "Union" ||
          decl.kind === "TypeAlias"
        ) {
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
   * (Master Plan §12.2.1).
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
        // Plan §5: a failed demand halts dependent computations — the
        // previous fire-and-discarded demand continued into argument
        // preparation against a poison Signature.
        const metaSigDemand = await ctx.demand<number, Signature>(
          "signature_of",
          calleeDefIdRes.value,
        );
        if (!metaSigDemand.ok) {
          return err<readonly Diagnostic[], readonly Decl[]>(metaSigDemand.error);
        }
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
      // E0428: result-shape failure of a top-level unquote — outside the
      // Plan-assigned E0400-E0405 meanings (E0403 is exclusively "meta
      // function cannot call non-const runtime function"), non-colliding.
      const diag: Diagnostic = makeDiagnostic(
        "error",
        "E0428",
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
  /**
   * Merge the conformance witnesses of every TRANSITIVE dependency
   * package's modules into a resolved module's Σ (Spec §11.4).
   *
   * Per the ConformanceEnv contract, a module's Σ holds its local
   * `conform` blocks plus the conformances "transitively imported via
   * `use`". The source binder registers only the LOCAL witnesses;
   * dependency witnesses reached body checking only through the
   * BodyChecker's global union, which Phase 9's per-module
   * {@link LswrResolver} / {@link Monomorphizer} never consult — a
   * where-bound or witness-selection query during monomorphization
   * failed for witnesses declared in transitive dependency packages.
   * This merge makes the module's own env lexically complete at
   * resolve time so every consumer (Phase 7 BodyContext, Phase 8,
   * Phase 9 stamping) observes the same Σ.
   *
   * Diamond dependencies are safe: `ConformanceEnv.register` dedupes
   * by the witness's stable `WitnessId`, so the same `conform` block
   * arriving via two dependency paths registers once.
   *
   * @param moduleId - The resolved module's ID.
   * @param env      - The module's Σ (mutated in place).
   * @param ctx      - The query context (demands dependency resolution
   *                   so late-loading dependency modules contribute
   *                   their witnesses before any consumer runs).
   */
  private async mergeTransitiveDependencyConformances(
    moduleId: number,
    env: ConformanceEnv,
    ctx: QueryContext,
  ): Promise<void> {
    await Promise.resolve();
    const modEntry = this.workspace.getModule(makeModuleId(moduleId));
    if (modEntry === undefined) {
      return;
    }
    // BFS over the package dependency DAG collecting every package in
    // the transitive dependency closure of the module's owning package.
    // The graph is acyclic (E0302 rejects circular package dependencies),
    // so the visited set only guards diamond re-entry.
    const visited: Set<string> = new Set([modEntry.packageName]);
    const queue: string[] = [];
    const ownPkg = this.workspace.getPackage(modEntry.packageName);
    if (ownPkg !== undefined) {
      for (const depName of ownPkg.manifest.dependencies.keys()) {
        queue.push(depName);
      }
    }
    while (queue.length > 0) {
      const name: string | undefined = queue.shift();
      if (name === undefined || visited.has(name)) {
        continue;
      }
      visited.add(name);
      const pkg = this.workspace.getPackage(name);
      if (pkg === undefined) {
        continue;
      }
      for (const depName of pkg.manifest.dependencies.keys()) {
        queue.push(depName);
      }
      for (const depModuleId of this.orderedModuleIdsForResolution({
        name,
        moduleIds: pkg.moduleIds,
      })) {
        const depResolvedRes = await ctx.demand<number, ResolvedModule>(
          "resolve_module",
          depModuleId,
        );
        if (!depResolvedRes.ok) {
          continue;
        }
        for (const witness of depResolvedRes.value.conformanceEnv.all) {
          env.register(witness);
        }
      }
    }
  }

  /**
   * Demand-ordered module resolution within a package.
   *
   * SOURCE-path qualified cross-module references (`use fixdep.impls.{Shape}`
   * in `fixdep.aster`, `core.MutBypass.new` in std) resolve the referenced
   * module's NAMESPACE through `defTable.lookupModuleNamespace`, which
   * `NameBinder.buildSurfaceDefTable` registers only at that module's own
   * resolve time — AFTER its import pass has already consumed sibling
   * namespaces. When the resolver walks a package's modules in MANIFEST
   * order, a referencing module that resolves before the module owning the
   * referenced item fails its import (E0310) or reference (E0620) — the
   * build's success depended on the manifest author listing modules in
   * dependency order.
   *
   * The fix is demand-ordered resolution (Master Plan §14.1): derive each
   * module's intra-package import edges from its raw `use` paths (a cheap
   * line-anchored lexical scan of the source text — no parse; a missed or
   * spurious edge can only degrade to the manifest order, never to a wrong
   * result) and topologically sort with the manifest order as the stable
   * tie-break among independents. A cycle in the intra-package import
   * graph cannot be satisfied in ANY order — it fails loudly (E0401) and
   * falls back to the manifest order so the binder's own diagnostics
   * pinpoint the offending imports.
   *
   * @param pkg - The package whose module resolution order is needed
   *                (any shape with a name and module id list).
   * @returns The module ids in demand order (topological; manifest order
   *          on any cycle, after a loud diagnostic).
   */
  private orderedModuleIdsForResolution(pkg: {
    readonly name: string;
    readonly moduleIds: readonly ModuleId[];
  }): readonly ModuleId[] {
    const cached: readonly ModuleId[] | undefined = this.moduleResolutionOrderCache.get(pkg.name);
    if (cached !== undefined) {
      return cached;
    }
    const manifestOrder: readonly ModuleId[] = pkg.moduleIds;
    // Lexically extract each module's `use` paths from its raw file texts.
    // Line-anchored: Aster imports are top-level statements (§6.2), so a
    // leading `use` on its own line is an import; `use` inside string
    // literals never begins a line. `//` comments are stripped per line.
    const usePathsByModule: Map<ModuleId, string[]> = new Map();
    for (const mid of manifestOrder) {
      const modEntry = this.workspace.getModule(mid);
      const paths: string[] = [];
      if (modEntry !== undefined) {
        for (const fid of modEntry.fileIds) {
          const fileEntry = this.workspace.getFile(fid);
          if (fileEntry === undefined) {
            continue;
          }
          for (const rawLine of fileEntry.text.split("\n")) {
            const line: string = rawLine.includes("//")
              ? rawLine.slice(0, rawLine.indexOf("//"))
              : rawLine;
            const m: RegExpMatchArray | null = line.match(
              /^\s*use\s+([A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*)/,
            );
            if (m !== null && m[1] !== undefined) {
              paths.push(m[1]);
            }
          }
        }
      }
      usePathsByModule.set(mid, paths);
    }
    const namespaceByModule: Map<ModuleId, string> = new Map();
    for (const mid of manifestOrder) {
      const modEntry = this.workspace.getModule(mid);
      namespaceByModule.set(mid, modEntry !== undefined ? modEntry.namespace : "");
    }
    // Intra-package edges: X depends on Y when a `use` path in X names Y's
    // namespace (exactly or as a dotted prefix). Self-edges are skipped.
    const dependenciesOf: Map<ModuleId, Set<ModuleId>> = new Map();
    for (const mid of manifestOrder) {
      dependenciesOf.set(mid, new Set());
    }
    for (const mid of manifestOrder) {
      for (const p of usePathsByModule.get(mid) ?? []) {
        for (const other of manifestOrder) {
          if (other === mid) {
            continue;
          }
          const nsOther: string = namespaceByModule.get(other) ?? "";
          if (nsOther.length === 0) {
            continue;
          }
          if (p === nsOther || p.startsWith(nsOther + ".")) {
            dependenciesOf.get(mid)!.add(other);
          }
        }
      }
    }
    // Kahn's algorithm; the ready set is scanned in manifest order so
    // independents keep their listed relative order (deterministic).
    const indegree: Map<ModuleId, number> = new Map();
    for (const mid of manifestOrder) {
      indegree.set(mid, dependenciesOf.get(mid)!.size);
    }
    const dependentsOf: Map<ModuleId, ModuleId[]> = new Map();
    for (const mid of manifestOrder) {
      for (const dep of dependenciesOf.get(mid)!) {
        const list: ModuleId[] | undefined = dependentsOf.get(dep);
        if (list === undefined) {
          dependentsOf.set(dep, [mid]);
        } else {
          list.push(mid);
        }
      }
    }
    const ordered: ModuleId[] = [];
    const remaining: Set<ModuleId> = new Set(manifestOrder);
    while (remaining.size > 0) {
      let progressed: boolean = false;
      for (const mid of manifestOrder) {
        if (!remaining.has(mid)) {
          continue;
        }
        if ((indegree.get(mid) ?? 0) === 0) {
          ordered.push(mid);
          remaining.delete(mid);
          progressed = true;
          for (const dependent of dependentsOf.get(mid) ?? []) {
            const d: number = (indegree.get(dependent) ?? 0) - 1;
            indegree.set(dependent, d);
          }
          break;
        }
      }
      if (!progressed) {
        // A cycle among the remaining modules: no resolution order can
        // satisfy it. Fail loudly and fall back to the manifest order —
        // the binder's import diagnostics then pinpoint the offending
        // `use` statements. Never silently guess an order.
        const cycleMembers: string[] = manifestOrder
          .filter((mid: ModuleId): boolean => remaining.has(mid))
          .map((mid: ModuleId): string => namespaceByModule.get(mid) ?? `module#${mid as number}`);
        this.engine.emit(
          makeDiagnostic(
            "error",
            "E0401",
            `circular module import dependency within package "${pkg.name}": ${cycleMembers.join(" <-> ")} — no module resolution order satisfies it; resolve the circular import relationships`,
            SYNTHETIC_SPAN,
            manifestOrder.length > 0 ? manifestOrder[0]! : makeModuleId(0),
          ),
        );
        this.moduleResolutionOrderCache.set(pkg.name, manifestOrder);
        return manifestOrder;
      }
    }
    this.moduleResolutionOrderCache.set(pkg.name, ordered);
    return ordered;
  }

  private readonly moduleResolutionOrderCache: Map<string, readonly ModuleId[]> = new Map();

  private readonly resolveModuleProvider = async (
    moduleId: number,
    ctx: QueryContext,
  ): Promise<Result<ResolvedModule, readonly Diagnostic[]>> => {
    await Promise.resolve();
    // Phase 8: AMU-only modules are fully primed from Sec3 — no source resolve.
    if (!this.isModuleSourceAvailable(moduleId)) {
      // The module has no source: it is served entirely from its AMU
      // (§18.5). Count the resolve intercept here — genuinely AMU-backed.
      this.driver.cacheManager.recordIntercept("resolve");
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
      // Dependency witnesses join the primed module's Σ before
      // any consumer observes it (same contract as the source path).
      await this.mergeTransitiveDependencyConformances(moduleId, resolved.conformanceEnv, ctx);
      this.tryResolveModuleAmuIntercept(moduleId);
      return ok<ResolvedModule, readonly Diagnostic[]>(resolved);
    }
    // Per Master Plan §18.5, for every dependency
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
        // Dependency witnesses join the primed module's Σ
        // before any consumer observes it (same contract as the source
        // path).
        await this.mergeTransitiveDependencyConformances(
          moduleId,
          primedResult.value.conformanceEnv,
          ctx,
        );
        return primedResult;
      }
      // AMU prime failed — fall through to source (missing/dirty per §18.5).
    }
    // Master Plan §5: `resolve_module` demands `parse_file`.
    // Allocate a *new* declaration array for macro insertion (§12.2.1);
    // never splice the memoized `parse_file` result in place.
    const parseResult = await ctx.demand<number, readonly RawModule[]>("parse_file", moduleId);
    if (!parseResult.ok) {
      return err<readonly Diagnostic[], ResolvedModule>(parseResult.error);
    }
    const clonedParseDecls: RawModule[] = cloneRawModulesForBuild(parseResult.value);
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
      if (!this.retainUnusedWarning(be.code, be.span)) {
        continue;
      }
      this.engine.emit(
        makeDiagnostic(
          severityForCode(be.code),
          be.code,
          be.message,
          be.span,
          makeModuleId(moduleId),
          bodyTypeErrorRelated(be),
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
    // Delegation synthesis may have run against this module's SURFACE
    // environment (analysis registration precedes resolution on the query
    // timeline); re-apply the persistent registration registry to the
    // final environment so the synthesized methods are present before any
    // downstream demand observes it.
    this.expandDelegationsIntoEnvs();
    const firstSeg: string = modEntry.namespace.split(".", 1)[0] ?? modEntry.namespace;
    this.registerPackageScope(firstSeg, resolved.moduleScope, modEntry.namespace);
    // Refresh query-driven Decl indices with finalized AST (includes macros).
    this.indexSurfaceDeclsForQueries(resolved);
    // Merge the transitive dependency packages' conformance
    // witnesses into this module's Σ. The binder registered only local
    // `conform` blocks; per Spec §11.4 the module's Σ also holds the
    // conformances transitively imported via `use`. Dependency modules
    // have completed resolution by now (their scopes were demanded
    // during binding); the demand inside the merge guarantees it.
    await this.mergeTransitiveDependencyConformances(moduleId, resolved.conformanceEnv, ctx);
    // §18.5 resolve_module AMU intercept: after source resolve, if a
    // package AMU is present, validate Sec2 SRI locks and load Sec1.
    this.tryResolveModuleAmuIntercept(moduleId);
    return ok<ResolvedModule, readonly Diagnostic[]>(resolved);
  };

  /**
   * The `parse_and_bind_module` query provider (Phases 2–4).
   *
   * This is now a compatibility wrapper that demands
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
    // parse_and_bind_module is now a compatibility wrapper that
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
    // Per Master Plan §18.5: when a dependency has a
    // validated AMU, signature_of must be served from Sections 3–4 without
    // recomputing signatures from source. With the resolve_module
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
      // Count source-path signature resolution for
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
   * call stack (Master Plan §5). Nested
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
   * Interned keys of "quiet" `ctfe_eval` demands: the CTFE fold of
   * runtime `const fun` call sites.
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
   *.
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
        // E0431: the const-eval target's MIR is unavailable (e.g. an
        // AMU-backed body the producer selectively did not serialize) —
        // outside the Plan-assigned E0400-E0405 meanings, non-colliding.
        const diag: Diagnostic = makeDiagnostic(
          "error",
          "E0431",
          `ctfe_eval: MIR unavailable for DefId ${mirDefId} (body not lowered or not serialized)`,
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
        if (
          constDecl !== undefined ||
          staticDecl !== undefined ||
          this.isAmuBackedConstStatic(targetDefId)
        ) {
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
      // Quiet demands (the const-fun fold) fall back to the
      // runtime call on CTFE failure without user-facing diagnostics:
      // the runtime call is the correct output, and a fold failure is a
      // quality-of-implementation event, not a program error.
      if (!this.quietCtfeKeys.has(interned)) {
        for (const e of evalResult.error) {
          const ctfeName: string | undefined =
            e.defId !== null ? this.defTable.lookup(e.defId)?.name : undefined;
          const ctfeWho: string =
            ctfeName !== undefined && ctfeName.length > 0
              ? `"${ctfeName}"`
              : `DefId ${e.defId ?? "?"}`;
          this.engine.emit(
            makeDiagnostic(
              "error",
              e.code,
              `CTFE: ${e.message} (${ctfeWho})`,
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
    // Per Master Plan §18.5: when a dependency has a
    // validated AMU and Section 5 contains an IR block for the demanded
    // DefId, mir_of must be served from that block without source
    // lowering. With the resolve_module intercept in place,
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
        // Placeholder widening: defs that legitimately have NO MIR body
        // in ANY mode must get the same bodyless placeholder the source
        // path produces, not a source-free failure. An interface method
        // (Add::add) is never a Sec3 export and never has a body: the
        // widened `T: Add[T]` bound desugars `t + t` in the AMU-primed
        // template to a Call on that handle, and the nested-generic-call
        // demand path reaches mir_of for it. Same for @intrinsic
        // methods (no body by definition). Anything else still fails
        // closed below.
        const bodylessEntry: SymbolEntry | undefined = this.defTable.lookup(defId as DefId);
        let isBodyless: boolean = false;
        if (bodylessEntry !== undefined && bodylessEntry.parentModule !== null) {
          const parentSig: Signature | null =
            this.checker?.signatureOf(bodylessEntry.parentModule) ?? null;
          if (parentSig !== null && parentSig.kind === "interface") {
            isBodyless = true;
          }
        }
        if (!isBodyless && this.checker !== null) {
          const defSigRes: Signature = this.checker.signatureOf(defId as DefId);
          if (
            defSigRes.kind === "function" &&
            defSigRes.attributes.some((a) => a.name === "intrinsic")
          ) {
            isBodyless = true;
          }
        }
        if (!isBodyless) {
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
        // Bodyless placeholder, identical shape to the source path's
        // result for a bodyless def (interface methods / intrinsics).
        const sig: Signature | null = this.checker?.signatureOf(defId as DefId) ?? null;
        const sigType: TypeId =
          sig !== null
            ? this.interner.intern(sig.selfType)
            : this.interner.intern({ kind: "Void" });
        return ok<MirOfResult, readonly Diagnostic[]>({
          defId: defId as DefId,
          mir: { defId: defId as DefId, signatureType: sigType, body: null },
          blockCount: 0,
          instrCount: 0,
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
        });
      }
      // For dependencies with a valid AMU, reaching
      // the source-lowering path after a Sec5 intercept miss is expected
      // only for functions without a serialized IR block (non-const,
      // non-meta, non-generic, non-@inline). Track it for diagnostics.
      if (ownerMir !== undefined && this.isDependencyWithValidAmu(ownerMir)) {
        this.sourceFreeGuards.mirSourceLower += 1;
      }
    }
    this.borrowChecker.uncacheMir(defId as DefId);
    // Demand typecheck_body first so Phase 7 results are available.
    // Plan §5: a failed demand halts dependent computations — the
    // previous fire-and-discarded demand let mir_of run a borrow check
    // over an un-typechecked body and mis-attribute the failure to the
    // lowering instead of the diagnosed Phase 7 errors.
    const bodyDemand = await ctx.demand<number, { exprCount: number; stmtCount: number }>(
      "typecheck_body",
      defId,
    );
    if (!bodyDemand.ok) {
      return err<readonly Diagnostic[], MirOfResult>(bodyDemand.error);
    }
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
        // A body that failed typechecking is refused as a null MIR body
        // on purpose (`poisonedBody`). Phase 7 already recorded the
        // source diagnostic, or the borrow checker recorded E0400 for a
        // poison leak. Reporting that as a fatal with no source location
        // hides the actual error.
        if (result.poisonedBody === true) {
          return err<readonly Diagnostic[], MirOfResult>([]);
        }
        // An AST body exists but lowering produced no MIR body —
        // an internal invariant violation (missing module scope, or a
        // re-entrant demand). Point at the function declaration.
        const sym = this.defTable.lookup(defId as DefId);
        const diag: Diagnostic = makeDiagnostic(
          "fatal",
          "F0014",
          `mir_of: lowering produced no MIR body for "${sym?.name ?? String(defId)}" despite a non-empty AST body`,
          decl.span,
          this.defIdToModuleId.get(defId) ?? makeModuleId(0),
        );
        this.engine.emit(diag);
        return err<readonly Diagnostic[], MirOfResult>([diag]);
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
      await this.demandConstStaticInitializer(ctx, exportDefId);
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
        const defId: DefId | null = this.lookupDefIdForDecl(resolved, decl, funName);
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
    // The package AMU is rewritten after every module, so each write must
    // carry the same const/static initializer IR: lower the sibling modules'
    // items first (memoized; the sibling's own provider reuses the result).
    for (const siblingId of pkg.moduleIds) {
      const sibling: ResolvedModule | undefined = this.resolvedModules.get(siblingId);
      if (siblingId === moduleId || sibling === undefined) {
        continue;
      }
      for (const siblingDefId of sibling.topLevelDefIds) {
        await this.demandConstStaticInitializer(ctx, siblingDefId);
      }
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
   * Demand `ctfe_eval` for a source-declared top-level `const` / `static`
   * item so its initializer MIR exists for the AMU Section 5 writer
   * (Master Plan §18.2). A DefId that is not such an item returns without
   * a demand.
   *
   * @param ctx       - The query context.
   * @param itemDefId - The candidate item DefId.
   */
  private async demandConstStaticInitializer(ctx: QueryContext, itemDefId: DefId): Promise<void> {
    const entry: SymbolEntry | undefined = this.defTable.lookup(itemDefId);
    if (entry === undefined) {
      return;
    }
    const isConstItem: boolean =
      entry.kind === "constant" &&
      (this.constDeclByDefId.has(itemDefId) || this.ephemeralUnquoteExprs.has(itemDefId));
    const isStaticItem: boolean = entry.kind === "static" && this.staticDeclByDefId.has(itemDefId);
    if (isConstItem || isStaticItem) {
      await this.demandCtfeEvalKey(ctx, itemDefId);
    }
  }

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
      // Demand (topological) order, not manifest order — a
      // referencing module must resolve after the module owning the
      // referenced item's namespace registration.
      for (const moduleId of this.orderedModuleIdsForResolution(pkg)) {
        await ctx.demand<number, ResolvedModule>("resolve_module", moduleId);
      }
    }
    this.propagateTaint();
    this.ensureQueryDrivenAnalysis();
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
    // Master Plan §18.5 item 5: compute the validated reusable dependency
    // packages BEFORE any resolve demand, so the interception decision the
    // gate makes lazily is the same decision Phase 10 (translation-unit
    // skip) and the linker (recorded `.o` substitution) act on.
    this.collectReusablePackageArtifacts(dag);

    registerIntrinsics(this.defTable);
    this.ensureCrossResolver();
    for (const pkg of dag.packages) {
      // Phase 8: AMU-only dependency packages are primed from Sec3 at load
      // time; never demand parse / surface / resolve from source.
      if (pkg.sourceAvailable === false) {
        continue;
      }
      // Demand (topological) order, not manifest order — a
      // referencing module must resolve after the module owning the
      // referenced item's namespace registration.
      for (const moduleId of this.orderedModuleIdsForResolution(pkg)) {
        await ctx.demand<number, ResolvedModule>("resolve_module", moduleId);
      }
    }

    this.ensureQueryDrivenAnalysis();

    // Always-on AMU (Master Plan §14.10): `mir_of_module` is the
    // only enumerator of every exportable item. Nested `mir_of` demands
    // `typecheck_body` → `signature_of` / `ctfe_eval` as encountered.
    await this.demandMirOfModules(ctx);
    this.emitSignatureDiagnostics();
    this.emitBodyDiagnostics();
    this.emitBorrowDiagnostics();
    this.propagateTaint();

    if (this.config.emit === "amu") {
      const summary: string = this.buildSummary(
        null,
        this.engine.hasErrors() ? "build incomplete" : "amu emit ok",
      );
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
        false,
        // The const-static collection codegen never emits translation
        // units, so no package is reused in it.
        new Map(),
        // The panic strategy is a whole-program property: the const-static
        // collection codegen must agree with the real emission codegen.
        this.config.panic,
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
    // Selective-IR satisfiability: a `--emit bin` build
    // with `--deny-dependency-source` is only satisfiable when every
    // source-denied dependency's ordinary bodies are available as
    // validated recorded objects. Section 18.5 stores only
    // const/meta/generic/@inline MIR in the AMU — ordinary bodies ride
    // the artifact layer. When a source-denied dependency has a valid
    // AMU but NO validated recorded objects, its ordinary-body symbols
    // are defined NOWHERE in the link inputs and the build fails at the
    // system linker with raw `undefined reference` errors. Check the
    // satisfiability BEFORE codegen invokes the host compiler and fail
    // with a package-level diagnostic naming the unsatisfiable
    // dependency.
    if (this.config.emit === "bin") {
      const satisfiable: boolean = this.checkSourceDeniedArtifactSatisfiability(dag);
      if (!satisfiable) {
        this.discardWrittenAmuFiles();
        const summary: string = this.buildSummary(null);
        return ok<BuildResult, readonly Diagnostic[]>({
          codegenOutput: null,
          stdoutPayload: null,
          summary,
          exitCode: 1,
        });
      }
    }
    // `--emit obj` / `--emit bin` (Master Plan §6.2.1 + Spec executable
    // packages): after writing `.c` files, invoke the host C compiler
    // (`--cc`, default `clang`) to produce native object files. Always
    // pass `-fno-strict-aliasing` so interior mutability does not
    // trigger TBAA UB (§17.17). `--emit bin` then links `.o` files into
    // a runnable native binary. Reused packages' recorded objects
    // (§18.5 item 5) are merged into the link inputs by
    // `linkEmittedObjects`.
    if (this.config.emit === "obj" || this.config.emit === "bin") {
      this.compileEmittedCToObjects(codegenOutput);
      if (this.config.emit === "bin" && !this.engine.hasErrors()) {
        this.linkEmittedObjects(codegenOutput);
      }
    }
    // Master Plan §18.5 item 5: persist the artifact manifest for the
    // next build's reuse validation — only after a fully successful
    // C-emitting build (no error diagnostics; codegen ICEs already
    // returned above and discarded the written AMUs).
    if (
      !this.engine.hasErrors() &&
      (this.config.emit === "c" || this.config.emit === "obj" || this.config.emit === "bin")
    ) {
      this.recordArtifactManifest(dag, codegenOutput);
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
      // Demand (topological) order, not manifest order — a
      // referencing module must resolve after the module owning the
      // referenced item's namespace registration.
      for (const moduleId of this.orderedModuleIdsForResolution(pkg)) {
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
   * turn until a binding is found. Each entry carries the module's FULL
   * namespace so cross-module resolutions expose the defining module's
   * identity to the §6.1 Namespace Firewall gate.
   */
  private readonly packageScopes: Map<string, PackageScopeEntry[]> = new Map();

  /**
   * §6.1 import-visibility tier per AMU-primed export DefId.
   * Decoded from each Sec-3 contract's visibility tag during priming;
   * consulted by the cross-module static-method gate for primed methods
   * (whose FunDecl AST does not exist on the replay side).
   */
  private readonly amuPrimedExportTiers: Map<number, DeclVisibilityTier> = new Map();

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
          case "Float":
            return Object.is(a.value, -0) ? "F:-0" : `F:${a.value.toString()}`;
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
   * into the query-owned DefId maps (Master Plan §14).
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
        // §7.6 FFI extern blocks: the block itself binds no name, but each
        // inner `pub fun` is a module-namespace value declaration (bound by
        // the declaration pass's extern recursion). Index the INNER decls so
        // DefId→Decl lookups (AMU visibility classification) see
        // them — an extern member unindexed here was fail-closed classified
        // `non_importable`, refusing cross-package imports of `pub` FFI
        // declarations that the source path correctly permits.
        if (decl.kind === "Extern") {
          for (const inner of decl.decls) {
            this.indexSingleDecl(resolved, inner, declByDefId);
          }
          continue;
        }
        this.indexSingleDecl(resolved, decl, declByDefId);
      }
    }
  }

  /**
   * Index one top-level declaration into the DefId→Decl map when it has a
   * module-namespace binding.
   *
   * @param resolved    - The resolved module (for scope lookups).
   * @param decl        - The declaration.
   * @param declByDefId - Destination map.
   */
  private indexSingleDecl(
    resolved: ResolvedModule,
    decl: Decl,
    declByDefId: Map<number, Decl>,
  ): void {
    const nameRes: LookupResult<string> = extractDeclName(decl);
    if (!nameRes.ok) {
      return;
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
    // Spec §6.2 file-scoped imports: the declaring file's import scope is
    // the resolution root (its chain reaches the module scope), so an
    // imported `@implicit_unquote` macro like `use std.{println}` is
    // recognized for wrapping in THIS file's bodies.
    const moduleScope: Scope = this.rootScopeForDecl(env, funDecl);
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
      env.moduleScope,
      env.conformanceEnv,
      env.extendStaticMethods,
      env.extendInstanceMethods,
      env.moduleDefId,
      this.rootScopeForDecl(env, funDecl),
    );
    if (this.borrowChecker !== null) {
      this.borrowChecker.registerFunDecl(
        defId,
        updated,
        moduleScope,
        env.extendStaticMethods,
        env.extendInstanceMethods,
        this.rootScopeForDecl(env, funDecl),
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
      // E0429: expression unquote evaluated to nothing — outside the
      // Plan-assigned E0400-E0405 meanings, non-colliding.
      const diag: Diagnostic = makeDiagnostic(
        "error",
        "E0429",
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
      // E0430: expression unquote produced a non-Expr AST handle —
      // outside the Plan-assigned E0400-E0405 meanings, non-colliding.
      const diag: Diagnostic = makeDiagnostic(
        "error",
        "E0430",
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
    if (sym === undefined || sym.name !== "Expr") {
      return false;
    }
    // The previous bare-name match (`sym.name === "Expr"`)
    // confused ANY user-declared type named `Expr` with the compile-time
    // AST handle — a user `pub opaque type Expr` in their own module
    // would have had its meta-fun parameters silently quoted. Identity
    // is now structural: in workspace mode the AST Expr is the one whose
    // declaring module's namespace is `core.meta_ast`.
    if (sym.parentModule !== null) {
      const moduleSym = this.checker?.defTableRef.lookup(sym.parentModule);
      return moduleSym !== undefined && moduleSym.name === "core.meta_ast";
    }
    // Source-free/warm-cache AMU mode: exports carry bare names and a
    // null parent module, so the workspace-mode module-chain identity
    // cannot apply. Identity comes from the load-time record the AMU
    // Sec3 export binding maintains (module namespace `core.meta_ast` +
    // bare name `Expr` → DefId).
    return this.metaAstExprDefIds.has(ty.defId);
  }

  /**
   * Structural identity for the core `Text` type's DefId.
   *
   * Used by the CTFE intrinsic dispatch to recognize `Text.as_slice`
   * without confusing a user-declared `as_slice` method on their own type
   * with the compiler's Text view-conversion intrinsic.
   *
   * @param typeDefId - The candidate owner-type DefId.
   * @returns `true` when the symbol is `Text` declared by module `core`.
   */
  private isCoreTextDefId(typeDefId: DefId): boolean {
    const sym = this.checker?.defTableRef.lookup(typeDefId);
    if (sym === undefined || sym.name !== "Text") {
      return false;
    }
    if (sym.parentModule !== null) {
      const moduleSym = this.checker?.defTableRef.lookup(sym.parentModule);
      return moduleSym !== undefined && moduleSym.name === "core";
    }
    return false;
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
        env.moduleDefId,
        this.rootScopeForDecl(env, synthFun),
      );
    }
    if (this.borrowChecker !== null) {
      this.borrowChecker.registerFunDecl(
        defId,
        synthFun,
        env.moduleScope,
        env.extendStaticMethods,
        env.extendInstanceMethods,
        this.rootScopeForDecl(env, synthFun),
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
        // Spec §6.2 file-scoped imports: a file's declarations resolve
        // imported names through THAT FILE's import scope (whose parent
        // chain reaches the module scope).
        this.checker.registerModule(
          rawMod,
          resolved.fileImportScopes.get(rawMod.fileId) ?? resolved.moduleScope,
        );
      }
      this.checker.registerExtendStaticMethods(
        resolved.extendStaticMethodDecls,
        resolved.moduleScope,
        resolved.fileImportScopes,
      );
      this.checker.registerExtendInstanceMethods(
        resolved.extendInstanceMethodDecls,
        resolved.moduleScope,
        resolved.fileImportScopes,
      );
      this.checker.registerExtendMethodToType(resolved.extendMethodToType);
      this.checker.registerExtendInstanceMethodToType(resolved.extendInstanceMethodToType);
      this.checker.registerExtendMethodWhereClauses(resolved.extendMethodWhereClauses);
    }
    // Master Plan §11.4.1 item 3: delegation synthesis registers every
    // forwarding method in its module's DefTable. Expansion is lazy (it
    // runs inside the SignatureChecker on `signature_of` demand), so the
    // query orchestrator drains the resulting registrations here — AFTER
    // all modules' extend/conform methods are registered on the checker
    // (the forwarder target lookup needs them) and BEFORE the Body/Borrow
    // checkers are set up, which read the same `ResolvedModule` maps. Each
    // synthesized method thereby joins its module's dispatch tables and is
    // discovered by every downstream phase exactly like a handwritten
    // extend/conform method.
    this.expandDelegationsIntoEnvs();
  }

  /**
   * Expand all delegation blocks and merge the synthesized forwarding
   * methods into their owning modules' `ResolvedModule` environments.
   *
   * Per registration, each synthesized method is added to:
   *  - `extendInstanceMethodDecls` — Phase 5 signature resolution, Phase 7
   *    body registration, and {@link moduleFunctionDefIds} (MIR/codegen
   *    discovery);
   *  - `extendInstanceMethods` — the `${Type}::${method}` Tier 1 dispatch
   *    key consumed by Phase 7 method resolution and the Phase 10 vtable
   *    builder's trampoline target lookup;
   *  - `extendInstanceMethodToType` — the C mangling receiver qualifier;
   *  - `conformanceMethodDefIds` / `conformanceMethodToInterface` (conform
   *    form) — interface-qualified mangling and witness membership;
   *  - `emitCapableExtendInstanceMethodDefIds` (extend form) — emission
   *    eligibility, mirroring the handwritten extend-method rule;
   *  - `topLevelDefIds` — the module's top-level function list.
   *
   * The maps held by a `ResolvedModule` are the NameBinder's live
   * instances, so these merges are visible to every holder of the module
   * environment (query cache, `this.resolvedModules`, surface results).
   * The `topLevelDefIds` snapshot array is replaced in place on the same
   * environment object.
   *
   * A synthesized method whose `${Type}::${method}` key already maps to a
   * DIFFERENT, non-delegated method is a name collision under Master Plan
   * §11.4.2: E0306 is emitted and the colliding merge is skipped (the
   * delegation is not silently overriding an explicit method). A collision
   * against the same delegation's earlier registration is the idempotent
   * re-resolution path and merges silently.
   */
  private expandDelegationsIntoEnvs(): void {
    if (this.checker === null) {
      return;
    }
    this.checker.prepareDelegationExpansion();
    const registrations: readonly DelegatedMethodRegistration[] =
      this.checker.delegatedMethodRegistrations();
    if (registrations.length === 0) {
      return;
    }
    const modules: readonly ResolvedModule[] = this.analysisModules();
    for (const rec of registrations) {
      // The registration's captured `moduleScope` can be orphaned by the
      // surface→final environment replacement: delegation blocks are
      // registered while the surface env's scope object is live, and the
      // final resolve pass re-binds the module with a fresh scope, so
      // object identity matches NO environment and the synthesized
      // method never joins its module's dispatch/emission tables (the
      // vtable trampoline then references a function no phase ever
      // emits). Recover the owner module from the TARGET type's DefId —
      // a stable identity that survives re-binding — and keep the scope
      // match as a fallback.
      const ownerModuleId: ModuleId | undefined = this.defIdToModuleId.get(rec.targetDefId);
      for (const env of modules) {
        const matches: boolean =
          (ownerModuleId !== undefined && env.moduleId === ownerModuleId) ||
          env.moduleScope === rec.moduleScope;
        if (!matches) {
          continue;
        }
        this.mergeDelegatedRegistrationIntoEnv(rec, env);
      }
    }
  }

  /**
   * Idempotently apply one delegation registration to one module
   * environment. Called for every (registration, environment) pair whose
   * module scopes match, on every delegation-merge pass — the operation
   * is a no-op once applied (same DefId re-set into the same maps; the
   * `topLevelDefIds` includes-guard skips the array replacement).
   *
   * @param rec - The synthesized-method registration.
   * @param env - The owning module's environment.
   */
  private mergeDelegatedRegistrationIntoEnv(
    rec: DelegatedMethodRegistration,
    env: ResolvedModule,
  ): void {
    const key: string = `${rec.targetDefId as number}::${rec.name}`;
    const existing: DefId | undefined = env.extendInstanceMethods.get(key);
    if (existing !== undefined && existing !== rec.defId) {
      const isEarlierDelegation: boolean = this.checker!.isDelegatedMethodDefId(existing);
      const collisionKey: string = `${key}@${env.moduleId}`;
      if (!isEarlierDelegation && !this.reportedDelegationCollisions.has(collisionKey)) {
        this.reportedDelegationCollisions.add(collisionKey);
        this.engine.emit(
          makeDiagnostic(
            "error",
            "E0306",
            `Redundant or conflicting delegated method signature "${rec.name}"`,
            rec.decl.span,
            env.moduleId,
          ),
        );
      }
      if (!isEarlierDelegation) {
        return;
      }
    }
    (env.extendInstanceMethodDecls as Map<DefId, FunDecl>).set(rec.defId, rec.decl);
    (env.extendInstanceMethods as Map<string, DefId>).set(key, rec.defId);
    (env.extendInstanceMethodToType as Map<number, DefId>).set(rec.defId, rec.targetDefId);
    if (rec.kind === "conform") {
      (env.conformanceMethodDefIds as unknown as Set<DefId>).add(rec.defId);
      if (rec.interfaceQualifier !== null) {
        (env.conformanceMethodToInterface as unknown as Map<number, string>).set(
          rec.defId,
          rec.interfaceQualifier,
        );
      }
    } else {
      (env.emitCapableExtendInstanceMethodDefIds as unknown as Set<DefId>).add(rec.defId);
    }
    if (!env.topLevelDefIds.includes(rec.defId)) {
      (env as unknown as { topLevelDefIds: DefId[] }).topLevelDefIds = [
        ...env.topLevelDefIds,
        rec.defId,
      ];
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
      // Master Plan §15.1 #4 / Spec §11.4.2 #4: register the module's
      // per-declaration `using conform` directives so body typechecking
      // replays the declaration site's lexical masks.
      this.bodyChecker.registerModuleUsingConformMasks(resolved.usingConformMasksByDef);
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
          const defId: DefId | null = this.lookupDefIdForDecl(resolved, decl, funName);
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
                resolved.moduleDefId,
                this.rootScopeForDecl(resolved, funDeclToRegister),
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
          resolved.moduleDefId,
          this.rootScopeForDecl(resolved, extDecl),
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
            resolved.moduleDefId,
            this.rootScopeForDecl(resolved, instDecl),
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
          const defId: DefId | null = this.lookupDefIdForDecl(resolved, decl, funName);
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
              this.rootScopeForDecl(resolved, funDeclToRegister),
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
          this.rootScopeForDecl(resolved, extDecl),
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
            this.rootScopeForDecl(resolved, instDecl),
          );
        }
      }
    }
  }

  /**
   * Root scope for a function's Phase 7 body scope chain (Spec §6.2
   * file-scoped imports). A function resolves imported names through
   * the import scope of the FILE that declared it — the scope's parent
   * chain continues into the module scope for module-top declarations.
   * Falls back to the module scope for synthetic/AMU-primed decls whose
   * spans carry no source file.
   *
   * @param resolved - The declaring module's resolved environment.
   * @param decl     - The function declaration (its span carries the file).
   * @returns The root scope for the body scope chain.
   */
  private rootScopeForDecl(resolved: ResolvedModule, decl: FunDecl): Scope {
    const fileScope: Scope | undefined = resolved.fileImportScopes.get(decl.span.file);
    return fileScope ?? resolved.moduleScope;
  }

  /**
   * Construct the cross-module resolver callback.
   *
   * The callback returns the full {@link CrossModuleResolution}
   * identity (defId + §6.1 visibility tier + defining namespace) so the
   * CONSUMING site — import binding, qualified path, static-method lookup,
   * or the SignatureChecker wrapper — can enforce the Namespace Firewall
   * with its own consumer context. This raw resolver applies no gate
   * itself; every consumer must route through `enforceFirewall`.
   *
   * @returns The cross-module resolver.
   */
  private makeCrossResolver(): CrossModuleResolver {
    return (
      packageName: string,
      itemName: string,
      namespace: Namespace,
    ): CrossModuleResolution | null => {
      // §1.3/§3.3: Build a `LookupResult<DefId>` internally and bridge back to
      // `CrossModuleResolution | null` at the boundary so the callback still matches the
      // (not-yet-converted) `CrossModuleResolver` interface while eliminating
      // the `const absent: DefId | null = null; return absent;` eslint evasion.
      const r: LookupResult<CrossModuleResolution> = (() => {
        const entries: readonly PackageScopeEntry[] | undefined =
          this.packageScopes.get(packageName);
        if (entries === undefined) {
          return notFound<CrossModuleResolution>();
        }
        for (const entry of entries) {
          const binding: ScopeBinding | null = entry.scope.lookupLocal(namespace, itemName);
          if (binding !== null) {
            return ok<CrossModuleResolution, NotFound>({
              defId: binding.defId,
              // Fail closed: a module-scope binding without a recorded
              // tier is a wiring bug, treated as private.
              visibility: binding.visibility ?? "private",
              definingNamespace: entry.namespace,
            });
          }
        }
        return notFound<CrossModuleResolution>();
      })();
      const out: CrossModuleResolution | null = r.ok ? r.value : null;
      return out;
    };
  }

  /**
   * §6.1 Namespace Firewall gate shared by every cross-module consumer.
   * `consumerNamespace` is the FULL namespace of the module
   * performing the resolution; `definingPackage` is the package the
   * lookup path named. Refusals are reported as E0313 naming the item,
   * its defining module, and the visibility tier that refused.
   *
   * @param res               - The resolution to test.
   * @param consumerNamespace - Full namespace of the consuming module.
   * @param definingPackage   - Package the lookup path named.
   * @param itemName          - Item name (for the diagnostic).
   * @param span              - Access-site span (SYNTHETIC when unknown).
   * @returns `true` when the access is permitted.
   */
  private enforceFirewall(
    res: CrossModuleResolution,
    consumerNamespace: string,
    definingPackage: string,
    itemName: string,
    span: SourceSpan,
  ): boolean {
    if (res.visibility === "public") {
      return true;
    }
    // An empty consumer namespace (no current declaration context) fails
    // closed: no package/module identity matches, so non-public tiers are
    // refused with the precise diagnostic.
    const consumerPackage: string = consumerNamespace.split(".")[0] ?? consumerNamespace;
    if (res.visibility === "package") {
      if (consumerPackage === (definingPackage || res.definingNamespace.split(".")[0])) {
        return true;
      }
    } else if (consumerNamespace === res.definingNamespace) {
      return true;
    }
    const reason: string =
      res.visibility === "package"
        ? `it is pub(package)-scoped to package "${res.definingNamespace.split(".")[0]}" and not visible outside it`
        : `it is private to module "${res.definingNamespace}"`;
    this.engine.emit(
      makeDiagnostic(
        "error",
        E0313_NON_PUB_IMPORT,
        `Cannot reference "${itemName}" from package "${definingPackage}": ${reason} (Spec §6.1)`,
        span,
        makeModuleId(0),
      ),
    );
    return false;
  }

  /**
   * Register a module's scope under its package's first namespace
   * segment so subsequent downstream packages can resolve imports.
   *
   * @param firstSeg  - The first namespace segment (package name).
   * @param scope     - The module's top-level scope.
   * @param namespace - The module's full namespace identity.
   */
  private registerPackageScope(firstSeg: string, scope: Scope, namespace: string): void {
    const entry: PackageScopeEntry = { scope, namespace };
    const existing: PackageScopeEntry[] | undefined = this.packageScopes.get(firstSeg);
    if (existing === undefined) {
      this.packageScopes.set(firstSeg, [entry]);
    } else {
      existing.push(entry);
    }
  }

  /**
   * Set up the SignatureChecker and register all analysis modules.
   * Idempotent: reuses an existing checker and refreshes registrations
   * from {@link analysisModules}.
   */
  private setupSignatureChecker(): void {
    if (this.checker === null) {
      const rawRes: CrossModuleResolver = this.crossResolver ?? this.makeCrossResolver();
      this.crossResolver = rawRes;
      // The SignatureChecker resolves qualified type paths
      // WITHOUT knowing the consuming module; the wrapper derives the
      // consumer from the checker's current declaration and applies the
      // §6.1 Namespace Firewall gate. Refusals report E0313 and resolve
      // as unresolved type paths.
      const gatedRes: CrossModuleResolver = (
        packageName: string,
        itemName: string,
        namespace: Namespace,
      ): CrossModuleResolution | null => {
        const res: CrossModuleResolution | null = rawRes(packageName, itemName, namespace);
        if (res === null) {
          const absent: CrossModuleResolution | null = null;
          return absent;
        }
        if (
          !this.enforceFirewall(
            res,
            this.currentConsumerNamespace(),
            packageName,
            itemName,
            SYNTHETIC_SPAN,
          )
        ) {
          const refused: CrossModuleResolution | null = null;
          return refused;
        }
        return res;
      };
      this.checker = new SignatureChecker(this.defTable, this.interner, gatedRes);
    }
    if (this.lastSigRegEpoch !== this.registrationEpoch) {
      this.registerAnalysisModulesOnSignatureChecker();
      this.lastSigRegEpoch = this.registrationEpoch;
    }
  }

  /**
   * Wire the SignatureChecker's type-level unquote evaluator hook to
   * `ctfe_eval` (§11.1).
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
    // C-true reflection: the reflected size/align must be the
    // C layout of the ACTUAL type the meta program is reflecting on, not
    // the generic TEMPLATE's Phase-5 numbers (computed on unsubstituted
    // TypeVars — size 0). For concrete self types (no free TypeVars),
    // route through the same CTypeLayout the CTFE layout oracle uses, so
    // reflection, the memcpy/spawn byte extents, and the emitted C all
    // agree by construction. Generic templates keep the template-level
    // numbers (there is no single C layout for an uninstantiated
    // generic).
    let size: number = sig.layout?.size ?? 0;
    let align: number = sig.layout?.align ?? 1;
    if (!isGenericInstantiation && this.checker !== null) {
      const layout: CTypeLayout = new CTypeLayout(this.interner, this.checker, this.defTable);
      if (!layout.isUnsubstitutedHole(typeId)) {
        const record: CTypeRecord = layout.layoutOf(typeId);
        size = record.sizeOf;
        align = record.alignOf;
      }
    }
    // Bounds / where-clause count is reflected via size/align layout only
    // (read-only privacy: no foreign private mutability projection).
    return {
      name,
      typeId,
      size,
      align,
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
          // Spec §13.2: the meta-package exemption for unknown attributes
          // resolves the name in the owning module's macro namespace
          // (imported `meta fun` declarations), via the scope chain.
          const macroScope: Scope | undefined = resolved.moduleScope;
          const attrEval: AttributeEval = new AttributeEval(
            checker.errorsRef as unknown as import("../phase5_signature_type/SignatureCheck").SignatureError[],
            defId as unknown as bigint,
            macroScope === undefined
              ? undefined
              : (attrName: string): boolean =>
                  lookupInScopeChain(macroScope, "macro", attrName) !== null,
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
      this.engine.emit(
        makeDiagnostic(severityForCode(se.code), se.code, se.message, se.span, makeModuleId(0)),
      );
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
      // An AMU-backed const/static item executes its initializer IR block
      // directly; that body is compile-time code by definition (§6.3).
      const itemKind: SymbolEntry["kind"] | undefined = this.defTable.lookup(id)?.kind;
      if (itemKind === "constant" || itemKind === "static") {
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
        // The previous bare-name match (`decl.name === "as_slice"`)
        // intercepted ANY user method with that name as the core Text
        // intrinsic. Identity is now structural: the method must be
        // registered as an instance method of the CORE Text type (owner
        // chain: extendMethodToType → Text's DefId → parent module
        // namespace `core`).
        const declNameRes: LookupResult<string> = extractDeclName(decl);
        if (declNameRes.ok && declNameRes.value === "as_slice") {
          const ownerTypeId: DefId | undefined = this.checker?.extendMethodToTypeMap.get(id);
          if (ownerTypeId !== undefined && this.isCoreTextDefId(ownerTypeId)) {
            return ok<string, NotFound>("as_slice");
          }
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
    // Spec §11.5 (type-as-value): wire the DefId → nominal-type-name
    // provider so a MIR `GlobalRef` operand naming a type in value
    // position (a `type T` meta-call argument) synthesizes a TypeHandle
    // in the MetaVm instead of evaluating to `Unit`. §1.3/§3.3: build a
    // `LookupResult<string>` internally and bridge to `string | null` at
    // the boundary so the callback matches the `setTypeEntryNameProvider`
    // parameter type without a bare `return null` error sentinel.
    this.ctfe.setValueNameProvider((defId: DefId): string | null => {
      const r: LookupResult<string> = (() => {
        const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
        if (entry === undefined || entry.name.length === 0) {
          return notFound<string>();
        }
        return ok<string, NotFound>(entry.name);
      })();
      const out: string | null = r.ok ? r.value : null;
      return out;
    });
    this.ctfe.setTypeEntryNameProvider((defId: DefId): string | null => {
      const r: LookupResult<string> = (() => {
        const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
        if (entry === undefined) {
          return notFound<string>();
        }
        const isNominalType: boolean =
          entry.kind === "struct" ||
          entry.kind === "enum" ||
          entry.kind === "union" ||
          entry.kind === "interface" ||
          entry.kind === "typeAlias" ||
          entry.kind === "opaqueType";
        if (!isNominalType) {
          return notFound<string>();
        }
        return ok<string, NotFound>(entry.name);
      })();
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
    // Master Plan §17.24 / Spec §7.2.1: wire the enum variant-index resolver
    // so CTFE Aggregate construction tags enum/Maybe values with their
    // declaration-order variant index — the same index the match lowering
    // compares via `Discriminant` and the C codegen stores in the enum's
    // `._tag` field. Without it, a folded `match` on an enum value inside a
    // `meta fun` cannot dispatch to the correct arm.
    // §1.3/§3.3: build a `LookupResult<number>` internally and bridge to
    // `number | null` at the boundary so the callback matches the resolver's
    // nullable shape without a bare `return null` error sentinel.
    this.ctfe.setEnumVariantIndexResolver(
      (enumDefId: DefId, variantName: string): number | null => {
        const r: LookupResult<number> = (() => {
          const checker: SignatureChecker | null = this.checker;
          if (checker === null) {
            return notFound<number>();
          }
          const sig: Signature = checker.signatureOf(enumDefId);
          const idx: number = sig.fields.findIndex((fi) => fi.name === variantName);
          if (idx < 0) {
            return notFound<number>();
          }
          return ok<number, NotFound>(idx);
        })();
        const out: number | null = r.ok ? r.value : null;
        return out;
      },
    );
    // Spec §2.1 line 52 / §6.3: wire the static type-layout oracle so CTFE
    // `size_of(value)` / `align_of(value)` evaluate the operand's TYPE —
    // the same quantity the C codegen emits as `sizeof(...)` /
    // `_Alignof(...)`. Layout is computed lazily through Phase 10's
    // CTypeLayout over the orchestrator's interner / checker / DefTable.
    // §1.3/§3.3: the fallible walk returns a `LookupResult<CTypeLayoutInfo>`
    // internally and bridges to the `TypeLayoutProvider`'s nullable shape at
    // the boundary (no bare `return null` error sentinels).
    const typeLayoutProvider: TypeLayoutProvider = (
      baseType: TypeId,
      projections: readonly Projection[],
    ): { readonly size: number; readonly align: number } | null => {
      const r: LookupResult<{ readonly size: number; readonly align: number }> = (() => {
        if (this.interner === null || this.checker === null) {
          return notFound<{ readonly size: number; readonly align: number }>();
        }
        let current: TypeId = baseType;
        for (const proj of projections) {
          const repr: TypeRepr = this.interner.resolve(current);
          if (proj.kind === "Deref") {
            if (repr.kind === "Ref" || repr.kind === "Ptr" || repr.kind === "MutBypass") {
              current = repr.inner;
              continue;
            }
            return notFound<{ readonly size: number; readonly align: number }>();
          }
          if (proj.kind === "Index") {
            if (repr.kind === "Span" || repr.kind === "Array") {
              current = repr.elem;
              continue;
            }
            return notFound<{ readonly size: number; readonly align: number }>();
          }
          // Field / Subslice / Downcast require signature/layout queries
          // that are not statically resolvable without the def table
          // context of the defining module; treat as unknown.
          return notFound<{ readonly size: number; readonly align: number }>();
        }
        const layout: CTypeLayout = new CTypeLayout(this.interner, this.checker, this.defTable);
        const record: CTypeRecord = layout.layoutOf(current);
        return ok<{ readonly size: number; readonly align: number }, NotFound>({
          size: record.sizeOf,
          align: record.alignOf,
        });
      })();
      const out: { readonly size: number; readonly align: number } | null = r.ok ? r.value : null;
      return out;
    };
    this.ctfe.setTypeLayoutProvider(typeLayoutProvider);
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
    //. Without this, an initializer like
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
        if (
          !this.constDeclByDefId.has(defId) &&
          !this.staticDeclByDefId.has(defId) &&
          !this.isAmuBackedConstStatic(defId)
        ) {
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
      ): DefId | null => {
        const res: CrossModuleResolution | null = (this.crossResolver ?? this.makeCrossResolver())(
          packageName,
          typeName,
          "type",
        );
        if (res === null) {
          const absent: DefId | null = null;
          return absent;
        }
        // Qualified type paths resolved by the body checker pass
        // the §6.1 gate with the module currently being typechecked.
        if (
          !this.enforceFirewall(
            res,
            this.currentConsumerNamespace(),
            packageName,
            typeName,
            SYNTHETIC_SPAN,
          )
        ) {
          const refused: DefId | null = null;
          return refused;
        }
        return res.defId;
      };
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
  /**
   * Keep a Spec §14.5.2 W0015 unused-name warning only when its span
   * lies in the package under compilation.
   *
   * Dependency sources are typechecked with the root, but their unused
   * imports and bindings are that package's own facts. Re-reporting them
   * would make every dependent build fail a clean diagnostic list.
   * Compiling the dependency as the root still reports them.
   *
   * @param code - Diagnostic code.
   * @param span - Diagnostic span.
   * @returns `false` when this warning must be dropped.
   */
  private retainUnusedWarning(code: string, span: SourceSpan): boolean {
    if (code !== "W0015") {
      return true;
    }
    return this.spanBelongsToRootPackage(span);
  }

  /**
   * Whether a source span belongs to the workspace root package.
   *
   * A missing workspace (direct in-process checks with no package dag)
   * keeps the warning. Paths are compared with forward slashes so a
   * Windows root directory still matches the span's file.
   *
   * @param span - Diagnostic span.
   * @returns `true` when the span's file is inside the root package directory.
   */
  private spanBelongsToRootPackage(span: SourceSpan): boolean {
    const dag = this.workspaceDag;
    if (dag === null) {
      return true;
    }
    const root = dag.packages.find((p) => p.name === dag.rootPackage);
    if (root === undefined) {
      return true;
    }
    const resolved: string = this.workspace.resolveFilePath(span.file);
    if (resolved === "<unknown>") {
      return true;
    }
    const file: string = resolved.replace(/\\/g, "/");
    const rootDir: string = root.rootDir.replace(/\\/g, "/").replace(/\/$/, "");
    return file === rootDir || file.startsWith(`${rootDir}/`);
  }

  private emitBodyDiagnostics(): void {
    if (this.bodyChecker === null) {
      return;
    }
    for (const be of this.bodyChecker.diagnosticsRef) {
      if (!this.retainUnusedWarning(be.code, be.span)) {
        continue;
      }
      this.engine.emit(
        makeDiagnostic(
          severityForCode(be.code),
          be.code,
          be.message,
          be.span,
          makeModuleId(0),
          bodyTypeErrorRelated(be),
        ),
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
            const defId: DefId | null = this.lookupDefIdForDecl(resolved, decl, funName);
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
   * Growth guard (recursion-guard half): a generic whose body
   * instantiates itself at a NEW type each level (`f<Box<T>>` calling
   * `f<Box<Box<T>>>` …) produces unbounded monomorphization growth — the
   * demand chain grows without reaching a fixed point and would hang the
   * compiler or exhaust memory. Because the demand DB memoizes by key, a
   * fixed point is the ONLY correct outcome for a finite program; growth
   * past these budgets is therefore never a "wait longer" condition but a
   * compiler-level defect in the demand graph, and fails LOUDLY with
   * fatal F0011. The budgets sit far beyond every real program
   * (nesting depth ≈ generic-type nesting; distinct instantiations are
   * bounded by the program's call graph × type lattice) so they can only
   * fire on genuine non-termination.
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
    const inFlightMonoDepth: number = ctx.callStack.filter((k: string): boolean =>
      k.startsWith("monomorphize:"),
    ).length;
    if (
      inFlightMonoDepth >= MONO_DEPTH_BUDGET ||
      this.demandedMonoInternKeys.size >= MONO_INSTANTIATION_BUDGET
    ) {
      const which: string =
        inFlightMonoDepth >= MONO_DEPTH_BUDGET
          ? `in-flight monomorphization depth ${inFlightMonoDepth} ≥ budget ${MONO_DEPTH_BUDGET}`
          : `distinct demanded instantiations ${this.demandedMonoInternKeys.size} ≥ budget ${MONO_INSTANTIATION_BUDGET}`;
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0011",
        `monomorphization growth budget exhausted (${which}) while instantiating ` +
          `DefId ${key.defId} — the demand ` +
          `chain never reaches a fixed point (recursive generic instantiation at novel types)`,
        SYNTHETIC_SPAN,
        null,
      );
      this.engine.emit(diag);
      return err<readonly Diagnostic[], MonoResult>([diag]);
    }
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
   * (Master Plan §5). Executable packages start at `main`;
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
    if (this.checker === null || this.borrowChecker === null || this.bodyChecker === null) {
      return notFound<Monomorphizer>();
    }
    const bodyChecker: BodyChecker = this.bodyChecker;
    const resolved: ResolvedModule | undefined = this.resolvedModules.get(moduleId);
    if (resolved === undefined) {
      return notFound<Monomorphizer>();
    }
    const lswrResolver: LswrResolver = new LswrResolver(resolved.conformanceEnv);
    this.lswrResolverByModule.set(moduleId, lswrResolver);
    const sharedStamper: WitnessStamper = new WitnessStamper(
      this.interner,
      (id: DefId): SymbolEntry | undefined => this.defTable.lookup(id),
    );
    const monomorphizer: Monomorphizer = new Monomorphizer(
      this.interner,
      this.checker,
      this.borrowChecker,
      lswrResolver,
      sharedStamper,
      resolved.conformanceEnv,
      this.driver.cacheManager,
      resolved.usingConformMasksByDef,
      // Spec §11.4.6 #4: deferred `using conform from m` carried-witness
      // extractions registered by Phase 7 body checking, resolved and
      // pinned per instantiation at stamp time.
      bodyChecker.carriedWitnessExtractionsRef,
    );
    monomorphizer.setAmuCache(
      this.driver.cacheManager,
      (d: DefId): { readonly hash: bigint; readonly amuBacked: boolean } | null => {
        // Backedness first: a DefId imported from an AMU Sec3 row is
        // AMU-backed — its reader/export MUST exist.
        const backed: bigint | undefined = this.amuBackedDefIdPackageHash.get(d);
        if (backed !== undefined) {
          // A def in the package currently being compiled from source is
          // stamped during the AMU write, before a reader necessarily
          // exists. That is not an imported AMU dependency: a missing
          // cache entry must fall through to source instead of E0902.
          return { hash: backed, amuBacked: !this.defHasLoadableSource(d) };
        }
        const res: LookupResult<bigint> = this.packageHashForDefId(d);
        return res.ok ? { hash: res.value, amuBacked: false } : null;
      },
      (d: DefId, detail: string): void => {
        const ownerAmu2: ModuleId | undefined = this.defIdToModuleId.get(d);
        this.engine.emit(
          makeDiagnostic("error", "E0902", detail, SYNTHETIC_SPAN, ownerAmu2 ?? null),
        );
      },
    );
    monomorphizer.setTypeRemapper(
      (
        mir: MirFunction,
        types: readonly AmuTypeNode[],
        liveDefId: DefId,
        reader?: AmuReader | null,
      ): MirFunction => {
        // Canonical-ID resolution needs the owning package's identity: the
        // reader alone is ambiguous across packages.
        const pkgHashRes: LookupResult<bigint> = this.packageHashForDefId(liveDefId);
        const pkgHash: bigint | null = pkgHashRes.ok ? pkgHashRes.value : null;
        let selfCanon: number | null = null;
        if (reader !== undefined && reader !== null && pkgHash !== null) {
          const expRes: LookupResult<AmuExportEntry> = this.findAmuExportForDef(reader, liveDefId);
          if (expRes.ok && isLocalCanonicalId(expRes.value.canonicalId)) {
            selfCanon = expRes.value.canonicalId >>> 0;
          }
        }
        return this.remapPortableMir(
          mir,
          types,
          liveDefId,
          this.interner,
          reader ?? null,
          pkgHash,
          selfCanon,
        );
      },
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
    // §14.10 item 3: a package whose OWN modules are tainted (it, or one
    // of its dependencies, produced an error) must never SERIALIZE. The
    // MIR-collection demands below still run — they surface diagnostics
    // for the package's own items — but the write is skipped.
    let packageTainted: boolean = false;
    for (const mid of pkg.moduleIds) {
      if (this.engine.taintRegistry.isTainted(mid)) {
        packageTainted = true;
        break;
      }
    }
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
    // Collect selective IR blocks (const/meta/generic/@inline functions and
    // const/static initializers only) while
    // still consulting mirOf for ordinary functions for in-memory use.
    // Convert to portable MIR (dense type-table indices) before AMU write.
    // Phase 7: collect session MIR first; portable Canonical-ID remapping
    // happens inside buildMirModuleForPackage once Sec3/Sec2b indices exist.
    const selectiveSessionMir: MirFunction[] = [];
    const selectiveIrSessionDefIds: DefId[] = [];
    const selectiveClosureSites: MirOfResult["closureSites"][] = [];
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
          const defId: DefId | null = this.lookupDefIdForDecl(resolved, decl, funName);
          if (defId === null) {
            continue;
          }
          const mirResult: MirOfResult = this.borrowChecker.mirOf(defId);
          if (mirResult.mir.body !== null && this.shouldEmitIrBlock(defId, decl)) {
            selectiveSessionMir.push(mirResult.mir);
            selectiveIrSessionDefIds.push(defId);
            selectiveClosureSites.push(mirResult.closureSites);
          }
        }
      }
      for (const [extDefId, extDecl] of resolved.extendStaticMethodDecls) {
        const mirResult: MirOfResult = this.borrowChecker.mirOf(extDefId);
        if (mirResult.mir.body !== null && this.shouldEmitIrBlock(extDefId, extDecl)) {
          selectiveSessionMir.push(mirResult.mir);
          selectiveIrSessionDefIds.push(extDefId);
          selectiveClosureSites.push(mirResult.closureSites);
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
          selectiveClosureSites.push(mirResult.closureSites);
        }
      }
      // Every const/static item carries its initializer IR (§18.2 Section 5):
      // downstream `ctfe_eval` of the item has no source to lower. The block is
      // the ephemeral body `ctfe_eval` executes, re-bound to the item's own DefId.
      for (const itemDefId of resolved.topLevelDefIds) {
        const itemKind: SymbolEntry["kind"] | undefined = this.defTable.lookup(itemDefId)?.kind;
        if (itemKind !== "constant" && itemKind !== "static") {
          continue;
        }
        const initBodyDefId: DefId | undefined = this.constInitEphemeralDefId.get(itemDefId);
        if (initBodyDefId === undefined) {
          continue;
        }
        const initMir: MirOfResult = this.borrowChecker.mirOf(initBodyDefId);
        if (initMir.mir.body !== null) {
          selectiveSessionMir.push({
            defId: itemDefId,
            signatureType: initMir.mir.signatureType,
            body: initMir.mir.body,
          });
          selectiveIrSessionDefIds.push(itemDefId);
          selectiveClosureSites.push([]);
        }
      }
    }
    const module: MirModule | null = this.buildMirModuleForPackage(
      pkg,
      selectiveSessionMir,
      selectiveIrSessionDefIds,
      selectiveClosureSites,
    );
    // Phase 7 item 9 / Phase 8 item 10: refuse to cache an empty or
    // linkage-failed module (Taint Barrier). Never write poison AMU bytes.
    // §14.10 item 3: also refuse when any module of the package is
    // tainted (dependency taint included) — the poisoned structures are
    // never serialized.
    if (module === null || packageTainted) {
      return { written: false, exportCount: 0, irBlockCount: 0 };
    }
    const moduleIdForCache = pkg.moduleIds[0] ?? (0 as ModuleId);
    // Pass the package's source file IDs to CacheManager.writeAmu so the
    // single cohesive Taint Barrier can perform the file-level check
    // (§14.2 / §14.10). This replaces the former dual-system approach
    // (verifiedClean bypass + module-level isTainted check) with a
    // unified gate inside CacheManager.writeAmu itself.
    const outcome: AmuWriteOutcome = cache.writeAmu(
      moduleIdForCache,
      module,
      packageHash,
      packageSourceFileIds,
    );
    // A failed rename leaves no new artifact. Do not run the
    // signature-diff path, which would treat the previous file as the
    // result of this compile.
    const written: boolean = outcome.status === "written";
    if (outcome.status === "failed" || outcome.status === "blocked") {
      return {
        written: false,
        exportCount: module.exports.length,
        irBlockCount: module.irBlocks.length,
      };
    }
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
   * invalidated. Driver memo is the cache; these maps must not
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
   * const/meta/generic/`@inline` functions and const/static item
   * initializers (§14.3.1 Section 5).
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
    sessionClosureSites: readonly MirOfResult["closureSites"][],
  ): MirModule | null {
    const moduleHash: bigint = this.parsePackageHash(pkg);
    const stringSet: Set<string> = new Set();
    stringSet.add(pkg.name);
    const localDefIds: Set<number> = new Set();
    // Every export candidate carries its DECLARING module — the
    // identity input for the v7 Sec3 `moduleNamespaceStringIndex` field and
    // the signature contract's module path. A def whose declaring module
    // cannot be determined fails the AMU write loudly (E0902): a wrong
    // namespace attribution would mangle every warm-consumer call symbol
    // with a prefix no defining TU emits.
    const exportCandidates: Array<{
      defId: DefId;
      name: string;
      kind: AmuItemKind;
      moduleId: ModuleId | undefined;
    }> = [];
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
        // TRUE attribution: the walk is per-module, so moduleIdNum is the
        // declaring module.
        exportCandidates.push({
          defId,
          name: exportName,
          kind: itemKind,
          moduleId: makeModuleId(moduleIdNum),
        });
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
        exportCandidates.push({
          defId: extDefId,
          name: exportName,
          kind: "function",
          moduleId: makeModuleId(moduleIdNum),
        });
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
        exportCandidates.push({
          defId: extDefId,
          name: exportName,
          kind: "function",
          moduleId: makeModuleId(moduleIdNum),
        });
      }
    }
    for (const defId of irSessionDefIds) {
      stringSet.add(`fn#${defId as number}`);
    }
    // Interface associated types are Section 3 exports too: MIR type tables
    // and signature contracts reference them, so they need package-local
    // Canonical identity (Phase 7 item 8). Without this, associated-type
    // references fall outside Canonical-ID space and a reading compiler
    // could only resolve them by ambiguous name matching.
    for (const ifaceCand of [...exportCandidates]) {
      if (ifaceCand.kind !== "interface") {
        continue;
      }
      const assocIds: readonly DefId[] =
        this.checker !== null ? this.checker.associatedTypeDefIds(ifaceCand.defId) : [];
      for (const assocDefId of assocIds) {
        if (localDefIds.has(assocDefId)) {
          continue;
        }
        const assocEntry = this.defTable.lookup(assocDefId);
        if (assocEntry === undefined) {
          continue;
        }
        localDefIds.add(assocDefId);
        stringSet.add(assocEntry.name);
        // An associated type is declared in its interface's module —
        // inherit the interface candidate's attribution.
        exportCandidates.push({
          defId: assocDefId,
          name: assocEntry.name,
          kind: "associatedType",
          moduleId: ifaceCand.moduleId,
        });
        if (!this.defIdToModuleId.has(assocDefId) && ifaceCand.moduleId !== undefined) {
          this.defIdToModuleId.set(assocDefId, ifaceCand.moduleId);
        }
      }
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
      exportCandidates.push({
        defId,
        name: exportName,
        kind: itemKind,
        moduleId: this.defIdToModuleId.get(defId),
      });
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
        exportCandidates.push({
          defId: id,
          name: exportName,
          kind: itemKind,
          moduleId: this.defIdToModuleId.get(id),
        });
        // Record module ownership for nested helpers so packageForDefId /
        // packageHashForDefId remain stable for intercepts and Sec2b harvest.
        if (!this.defIdToModuleId.has(id) && pkg.moduleIds.length > 0) {
          this.defIdToModuleId.set(id, pkg.moduleIds[0]!);
        }
      });
    }
    // Promote same-package conformance targets/interfaces into
    // Sec3 before finalizing Sec3 order. Section 4 serializes every Σ
    // witness's target/interface as partitioned Canonical IDs; a
    // same-package target that never became a Sec3 export row (e.g. a
    // non-pub struct conformed internally) would fail closed at encode
    // time with E0902 on a legitimate AMU. Promotion mirrors the Sec5
    // helper pass above. Foreign targets/interfaces are harvested into
    // Sec2b after the Sec3 index map exists (see below).
    for (const moduleIdNum of pkg.moduleIds) {
      const resolvedForConform = this.resolvedModules.get(moduleIdNum);
      if (resolvedForConform === undefined) {
        continue;
      }
      for (const w of resolvedForConform.conformanceEnv.all) {
        for (const defId of [w.targetType, w.interfaceType] as const) {
          const n: number = defId;
          if (n < 0 || localDefIds.has(n)) {
            continue;
          }
          if (isBuiltinDefId(defId) || defId === AST_ARENA_CONSTRUCT_DEFID) {
            continue;
          }
          const homePkgRes: LookupResult<WorkspaceDagPackage> = this.packageForDefId(defId);
          if (!homePkgRes.ok || homePkgRes.value.name !== pkg.name) {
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
          localDefIds.add(defId);
          const exportNameRes: LookupResult<string> = this.amuExportNameForDef(defId);
          const exportName: string = exportNameRes.ok ? exportNameRes.value : entry.name;
          stringSet.add(exportName);
          exportCandidates.push({
            defId,
            name: exportName,
            kind: itemKindRes.value,
            moduleId: this.defIdToModuleId.get(defId),
          });
          if (!this.defIdToModuleId.has(defId) && pkg.moduleIds.length > 0) {
            this.defIdToModuleId.set(defId, pkg.moduleIds[0]!);
          }
        }
      }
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
    // Phase 7 items 3 / 7: Foreign Sec2b harvest runs BEFORE contract
    // encoding so that nominal references inside signature contracts can
    // be canonicalized (Local or Foreign space) — never raw session
    // DefIds, which are meaningless in a reading compiler and would force
    // ambiguous name-based remapping.
    for (const cand of exportCandidates) {
      const sig: Signature =
        this.checker !== null
          ? this.checker.signatureOf(cand.defId)
          : this.placeholderSignatureForAmu(cand.defId, cand.kind);
      this.collectForeignDefIdsFromType(sig.selfType, noteForeign);
      for (const f of sig.fields) {
        this.collectForeignDefIdsFromType(f.ty, noteForeign);
      }
      for (const p of sig.params) {
        this.collectForeignDefIdsFromType(p.ty, noteForeign);
      }
      if (sig.returnType !== null) {
        this.collectForeignDefIdsFromType(sig.returnType, noteForeign);
      }
      for (const r of sig.raises) {
        this.collectForeignDefIdsFromType(r, noteForeign);
      }
      // §11.2 / Phase 7 item 9: where-clause type positions are part of
      // the signature contract (encoded via resolvedWhereClauseToAmu →
      // mapSessionToCanonical), so their nominal references must be
      // harvested into Sec2b too. A clause bound to a dependency-local
      // interface (`T: Add[T]` on Add in core) is Foreign Space — an
      // unharvested reference fails closed at encoding time with E0902.
      for (const rc of sig.resolvedWhereClauses ?? []) {
        if (rc.kind === "Bound" || rc.kind === "Equality") {
          this.collectForeignDefIdsFromType(this.interner.resolve(rc.lhs), noteForeign);
          this.collectForeignDefIdsFromType(this.interner.resolve(rc.rhs), noteForeign);
        }
      }
    }
    const noteSessionDef = (id: DefId): void => {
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
    };
    for (const mir of sessionIrBlocks) {
      this.collectSessionMirDefIds(mir, noteSessionDef);
    }
    // Closure bodies are not part of the enclosing MirFunction. Their
    // callees still need Sec2b rows or the write fails closed.
    const harvestClosureSites = (sites: MirOfResult["closureSites"]): void => {
      for (const site of sites) {
        this.collectSessionMirDefIds(
          { defId: -1 as DefId, signatureType: site.returnTypeId, body: site.bodyMir },
          noteSessionDef,
        );
        const noteType = (tid: TypeId): void => {
          this.collectForeignDefIdsFromType(this.interner.resolve(tid), (n: number): void => {
            noteSessionDef(n as DefId);
          });
        };
        for (const cap of site.captures) {
          noteType(cap.typeId);
        }
        for (const tid of site.paramTypeIds) {
          noteType(tid);
        }
        for (const tid of site.raisesTypeIds) {
          noteType(tid);
        }
        harvestClosureSites(site.nestedClosureSites);
      }
    };
    for (const sites of sessionClosureSites) {
      harvestClosureSites(sites);
    }
    // Harvest conformance targets/interfaces bound to DEPENDENCY
    // defs into Sec2b (same-package ones were promoted to Sec3 above;
    // builtins encode via Intrinsic Space). Without this, a witness such
    // as std's `conform Heap to Finalizer` (Finalizer ∈ core.ops.impls)
    // has no Foreign row and the Sec-4 encode fails closed on a
    // legitimate AMU.
    for (const moduleIdNum of pkg.moduleIds) {
      const resolvedForConform = this.resolvedModules.get(moduleIdNum);
      if (resolvedForConform === undefined) {
        continue;
      }
      for (const w of resolvedForConform.conformanceEnv.all) {
        for (const defId of [w.targetType, w.interfaceType] as const) {
          const n: number = defId;
          if (n < 0 || localDefIds.has(n) || sec3IndexBySessionDefId.has(n)) {
            continue;
          }
          if (isBuiltinDefId(defId) || defId === AST_ARENA_CONSTRUCT_DEFID) {
            continue;
          }
          noteForeign(n);
        }
      }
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
      const kind: string = this.defTable.lookup(id)?.kind ?? "unknown";
      unresolvedLinkage.push(`${nm}#${n}(${kind})`);
      return makeDefId(0);
    };
    // Emit Sec3 and bind Local Canonical IDs (Phase 7 items 3 / 8; Edit 4).
    // Signature contracts encode nominal type references as partitioned
    // Canonical IDs (Local / Foreign / Intrinsic) so a reading compiler
    // resolves them by identity via `resolveCanonicalIdToSession` — never
    // by ambiguous name matching.
    for (const cand of exportCandidates) {
      const sig: Signature =
        this.checker !== null
          ? this.checker.signatureOf(cand.defId)
          : this.placeholderSignatureForAmu(cand.defId, cand.kind);
      // The declaring module is the candidate's TRUE attribution
      // (per-module walk) — `defIdToModuleId` is only the fallback for
      // promoted helpers. An unresolvable namespace fails the whole AMU
      // write loudly (E0902, same unresolved-linkage discipline): writing
      // index 0 ("the first pool string") or a guessed module would mangle
      // every warm-consumer call symbol with a prefix no defining TU
      // emits. Note `modulePathIdx` feeds BOTH the signature contract and
      // the v7 Sec3 `moduleNamespaceStringIndex` row field.
      const ownerMid: ModuleId | undefined = cand.moduleId ?? this.defIdToModuleId.get(cand.defId);
      let modulePathIdx: number = -1;
      if (ownerMid !== undefined) {
        const modEntry = this.workspace.getModule(ownerMid);
        if (modEntry !== undefined) {
          const idx: number = stringsFinal.indexOf(modEntry.namespace);
          if (idx >= 0) {
            modulePathIdx = idx;
          }
        }
      }
      if (modulePathIdx < 0) {
        unresolvedLinkage.push(
          `export ${cand.name}#DefId(${cand.defId as number}) has no declaring-module namespace attribution`,
        );
        continue;
      }
      const contract: AmuSignatureContract = this.signatureToAmuContract(
        sig,
        cand.name,
        cand.kind,
        modulePathIdx,
        mapSessionToCanonical,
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
      if (nameStringIndex < 0) {
        unresolvedLinkage.push(
          `export ${cand.name}#DefId(${cand.defId as number}) name missing from Sec1 pool`,
        );
        continue;
      }
      exports.push({
        canonicalId: localCanon,
        itemKind: cand.kind,
        nameStringIndex,
        moduleNamespaceStringIndex: modulePathIdx,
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
    for (let i: number = 0; i < sessionIrBlocks.length; i++) {
      const sessionMir: MirFunction = sessionIrBlocks[i]!;
      const sites = sessionClosureSites[i] ?? [];
      const withClosures: MirFunction =
        sites.length === 0
          ? sessionMir
          : { ...sessionMir, closures: amuRecordsFromClosureSites(sites) };
      const portable: { fn: MirFunction; types: AmuTypeNode[] } = this.toPortableMirCanonical(
        withClosures,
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
    const packageStamper: WitnessStamper = new WitnessStamper(
      this.interner,
      (id: DefId): SymbolEntry | undefined => this.defTable.lookup(id),
    );
    // §18.2 Sec 4: per-witness IR hash — a deterministic hash
    // over each conformance member's lowered MIR body (encoded exactly
    // as Section 5 encodes bodies), folded in the conform block's source
    // member order. Spec §11.4.5 grounds witness identity in the
    // conform block's content; before this, every conformance
    // serialized `irHash: 0n`, so `CacheManager.diffConformances` never
    // observed a conform-body edit and such edits invalidated nothing
    // downstream in source-free consumers.
    // The member key is hashed via its CANONICAL
    // reference (declaring-module namespace + source name), never the
    // raw session DefId numeral — numerals renumber when any upstream
    // declaration is added, which would make every warm rebuild observe
    // a spurious irHash change and over-invalidate.
    const witnessMemberRefLookup = (id: DefId): SymbolEntry | undefined => this.defTable.lookup(id);
    const witnessIrHashes: Map<string, bigint> = new Map();
    for (const moduleIdNum of pkg.moduleIds) {
      const resolved = this.resolvedModules.get(moduleIdNum);
      if (resolved === undefined) {
        continue;
      }
      for (const w of resolved.conformanceEnv.all) {
        packageStamper.stamp(w.targetType, [], w.interfaceType, w.id);
        const hasher = createHash("sha256");
        for (const m of w.decl.members) {
          if (m.kind !== "Fun") {
            continue;
          }
          const memberNameRes: LookupResult<string> = extractDeclName(m);
          if (!memberNameRes.ok) {
            continue;
          }
          hasher.update(memberNameRes.value, "utf8");
          hasher.update("\u0000");
          const memberKey: string = `${w.targetType as number}::${memberNameRes.value}`;
          const memberDefIdRes: LookupResult<DefId> = resolved.extendInstanceMethods.get(memberKey)
            ? ok<DefId, NotFound>(resolved.extendInstanceMethods.get(memberKey)!)
            : notFound<DefId>();
          if (!memberDefIdRes.ok) {
            // The member never resolved (the conform block is broken);
            // the package is tainted in that case, so the AMU is not
            // written — but keep the hash well-defined regardless.
            hasher.update("\u0001unresolved\u0000", "utf8");
            continue;
          }
          hasher.update(canonicalDefRef(memberDefIdRes.value, witnessMemberRefLookup), "utf8");
          hasher.update("\u0000");
          const memberMir: MirOfResult = this.borrowChecker!.mirOf(memberDefIdRes.value);
          if (memberMir.mir.body === null) {
            hasher.update("\u0001nobody\u0000", "utf8");
            continue;
          }
          const bodyHash: bigint = computeIdentityBodyIrHash(memberMir.mir, {
            defLookup: witnessMemberRefLookup,
            typeResolve: (id: TypeId): TypeRepr => this.interner.resolve(id),
          });
          hasher.update(bodyHash.toString(16), "utf8");
          hasher.update("\u0000");
        }
        const witnessDigest: Buffer = hasher.digest();
        witnessIrHashes.set(String(w.id), witnessDigest.readBigUInt64LE(witnessDigest.length - 8));
      }
    }
    const conformances: AmuConformanceEntry[] = packageStamper.allInstances.map(
      (inst: StampedInstance): AmuConformanceEntry => {
        return {
          // Serialize conformance target/interface as PARTITIONED
          // Canonical IDs via the same mapper the rest of the AMU uses —
          // Local Space (this Sec3), Foreign Space (this Sec2b, for
          // dependency-owned interfaces like core's Finalizer in std's AMU),
          // or Intrinsic Space (builtin primitives like Text). The previous
          // encoding used `defIdToAmuLocalCanon`, which (a) mapped FOREIGN
          // defs through their OWNING package's Sec3 index with no package
          // qualifier — a reading compiler resolved the id against THIS
          // AMU's Sec3 and silently reinterpreted core's Finalizer as a
          // same-index std def (a meta function!) — and (b) fell back to raw
          // session DefIds for builtins, which no reader could resolve.
          // Unresolvable ids push into `unresolvedLinkage` and the write is
          // refused below (Phase 7 item 9, fail closed).
          targetTypeId: mapSessionToCanonical(inst.baseType),
          interfaceId: mapSessionToCanonical(inst.iface),
          // Spec §11.4.5: "Every conform block parsed by the compiler is
          // assigned a deterministic UUID derived from a cryptographic hash
          // of its AST, its module path, and its constraints." The
          // WitnessId (from `computeWitnessId` in ConformanceEnv.ts) is
          // derived from `moduleNamespace + targetType + interfaceType +
          // whereClauses + typeNodes + canonical member signatures` —
          // exactly the conformance block's identity. Use it as the AMU
          // witnessUuid instead of the instantiation stamp (which is
          // derived from the 4-tuple `(baseType, args, iface, witness)`
          // and would not change when the conform block's body is
          // modified without changing its type signature).
          witnessUuid: witnessIdToUuidBytes(inst.witness),
          irHash:
            witnessIrHashes.get(String(inst.witness)) ??
            (() => {
              this.engine.emit(
                makeDiagnostic(
                  "fatal",
                  "F0903",
                  `internal compiler error: conformance instance has no witness IR hash (target=${inst.baseType as number}, iface=${inst.iface as number})`,
                  SYNTHETIC_SPAN,
                  makeModuleId(pkg.moduleIds[0] ?? 0),
                ),
              );
              return 0n;
            })(),
          // Master Plan §18.4: conformances carry no
          // dedicated Section 5 signature blob in the current writer layout;
          // the `signatureOffset` field must serialize as the
          // `AMU_IR_BLOCK_SENTINEL` sentinel (never `0`, which the AmuWriter
          // would otherwise treat as a valid index into `signatureBlobs` and
          // patch to the first export's signature offset).
          signatureOffset: AMU_IR_BLOCK_SENTINEL,
          irBlockOffset: AMU_IR_BLOCK_SENTINEL,
        };
      },
    );
    // The Sec-4 encode above runs through `mapSessionToCanonical`
    // AFTER the Section-5 unresolved-linkage gate, so a conformance whose
    // target/interface cannot be encoded (dependency not yet bound in
    // Sec2b/Sec3, ephemeral id, …) must refuse the write HERE — never emit
    // poison Section-4 IDs into a cacheable AMU (Phase 7 item 9).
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
    // Master Plan §18.4: every query-dependency edge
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
      // Intrinsic / unmapped IDs are forbidden.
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
      // Demand (topological) order, not manifest order — a
      // referencing module must resolve after the module owning the
      // referenced item's namespace registration.
      for (const moduleId of this.orderedModuleIdsForResolution(pkg)) {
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
      // Prune function definitions to the runtime closure of
      // `main` only for self-contained binaries. `--emit c` / `obj` are
      // deliverables external consumers may link against, so they keep
      // whole-module emission.
      this.config.emit === "bin",
      // §18.5 item 5: validated reusable dependency packages — their
      // translation units are the recorded artifacts, not fresh emission.
      this.reusedPackagesForCodegen(),
      // `--panic abort|unwind` now reaches the codegen — it
      // drives CPanicUnwind's setjmp-frame emission and the prelude's
      // panic runtime (Spec §7.6.1).
      this.config.panic,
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
    // CTFE-fold `const fun` calls with all-compile-time-known arguments
    // at runtime call sites, iterating to a fixpoint so chains fold:
    // each round collects candidates from the bodies Phase 10 is about
    // to emit (through the per-block constant environment, which
    // substitutes already-folded call results for chain arguments),
    // evaluates each unique (callee, args) key ONCE through the normal
    // `ctfe_eval` query (quietly — a fold failure keeps the runtime
    // call and must not surface diagnostics), and installs the folded
    // rvalues. The loop terminates: every key is evaluated at most
    // once, and new keys only appear from constants that exist in the
    // emitted bodies (a folded value substitutes into an existing call
    // site's argument; it is never invented). The round cap is a
    // defensive bound, not an expected path — exceeding it simply stops
    // folding (the runtime call remains the correct output).
    const foldResults: Map<string, FoldedCallValue> = new Map<string, FoldedCallValue>();
    const foldConstants: Map<string, Constant> = new Map<string, Constant>();
    const evaluatedKeys: Set<string> = new Set<string>();
    const floatTypeIsF32 = (typeId: TypeId): boolean => {
      const repr: TypeRepr = this.interner.resolve(typeId);
      return repr.kind === "Primitive" && repr.prim === "F32";
    };
    const evaluateFoldCandidate = async (candidate: ConstFunFoldCandidate): Promise<void> => {
      const key: string = constFunFoldKey(candidate.calleeDefId, candidate.args);
      if (evaluatedKeys.has(key)) {
        return;
      }
      evaluatedKeys.add(key);
      const metaArgs: MetaValue[] = [];
      for (const arg of candidate.args) {
        if (arg.kind === "GlobalRef") {
          // Immutable top-level `const` item (the collector's
          // classifier guarantees the kind): the runtime call passes
          // the const's compile-time value, so resolve it through the
          // same `ctfe_eval` path the interpreter's
          // `preResolveGlobalRefs` uses. Mutable `var static` storage,
          // function items, and type references never reach this
          // branch.
          const constRes: Result<MetaValue | null, readonly Diagnostic[]> =
            await this.demandCtfeEvalKey(ctx, arg.defId, [], null, "", true);
          if (!constRes.ok || constRes.value === null) {
            return;
          }
          metaArgs.push(constRes.value);
          continue;
        }
        const mvRes: Result<MetaValue, string> = constArgToMetaValue(arg, floatTypeIsF32);
        if (!mvRes.ok) {
          return;
        }
        metaArgs.push(mvRes.value);
      }
      const evalRes: Result<MetaValue | null, readonly Diagnostic[]> = await this.demandCtfeEvalKey(
        ctx,
        candidate.calleeDefId,
        metaArgs,
        null,
        "",
        true,
      );
      if (!evalRes.ok || evalRes.value === null) {
        return;
      }
      const calleeSig: Signature = this.checker!.signatureOf(candidate.calleeDefId);
      const retRepr: TypeRepr = calleeSig.returnType ?? { kind: "Void" };
      const foldedRes: Result<FoldedCallValue, string> = metaValueToFoldedConst(
        evalRes.value,
        this.interner.intern(retRepr),
        this.interner,
      );
      if (!foldedRes.ok) {
        return;
      }
      foldResults.set(key, foldedRes.value);
      // Scalar folds also record their constant so the per-block
      // constant environment can propagate chain arguments; an
      // `Aggregate` rvalue (fixed-array fold) cannot serve as a call
      // argument and is absent from the chain map.
      const foldedRv: Rvalue = foldedRes.value.rvalue;
      if (foldedRv.kind === "Use" && foldedRv.operand.kind === "Const") {
        foldConstants.set(key, foldedRv.operand.value);
      }
    };
    const MAX_FOLD_ROUNDS: number = 32;
    for (let round: number = 0; round < MAX_FOLD_ROUNDS; round += 1) {
      const beforeRound: number = foldResults.size;
      const foldCandidates: readonly ConstFunFoldCandidate[] =
        codegen.collectConstFunFoldCandidates();
      for (const candidate of foldCandidates) {
        await evaluateFoldCandidate(candidate);
      }
      if (foldResults.size === beforeRound) {
        break;
      }
      codegen.setConstFunFoldResults(foldResults);
      codegen.setConstFunFoldConstants(foldConstants);
    }
    if (foldResults.size > 0) {
      codegen.setConstFunFoldResults(foldResults);
      codegen.setConstFunFoldConstants(foldConstants);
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
   * other mode keeps the unoptimized invocation. This changes
   * only the host toolchain flags — never the emitted C text and never
   * Aster semantics.
   *
   * @returns The `-O` level string (e.g. `"2"`, `"s"`), never `null`.
   */
  private effectiveCOptLevel(): string {
    return this.config.cOpt ?? (this.config.emit === "bin" ? DEFAULT_BIN_C_OPT_LEVEL : "0");
  }

  /**
   * The host C compiler family a configured `--cc` value belongs to
   * (Master Plan §6.2.1: `--cc` selects `gcc`, `clang`, or `msvc`).
   *
   * The GCC/Clang family (including MinGW ports) shares GNU-style flag
   * syntax; the MSVC driver `cl.exe` uses its own flag syntax. Family
   * detection therefore drives both the flag builders and the candidate
   * fallback policy: falling back from `cl` to `gcc` (or the reverse)
   * would feed one family's flags to the other, so no cross-family
   * fallback ever happens.
   *
   * @param configured - The `--cc` value, or the default.
   * @returns `"msvc"` when the command names the MSVC driver, `"gcc"`
   *          for the GCC/Clang family.
   */
  private hostCompilerFamily(configured: string): "gcc" | "msvc" {
    const base: string = basename(configured)
      .toLowerCase()
      .replace(/\.exe$/, "");
    return base === "msvc" || base === "cl" ? "msvc" : "gcc";
  }

  /**
   * Candidate command names for the host C compiler, most-preferred
   * first.
   *
   * An explicitly configured path (containing a directory separator) is
   * honored verbatim with no fallback: the user pointed at a specific
   * binary. A bare command name falls back across the GCC/Clang family
   * and the POSIX `cc` symlink so a host without the first choice (for
   * instance a GCC-only Linux box under the default `clang`) still
   * builds instead of failing with F0013. Within the MSVC family the
   * only candidate is the `cl` driver (`--cc msvc` names the family,
   * not a binary) and there is deliberately no cross-family fallback.
   *
   * @param configured - The `--cc` value, or the default.
   * @returns Candidate command names to try in order.
   */
  private hostCompilerCandidates(configured: string): readonly string[] {
    if (configured.includes("/") || configured.includes("\\")) {
      return [configured];
    }
    if (this.hostCompilerFamily(configured) === "msvc") {
      const base: string = configured.toLowerCase().replace(/\.exe$/, "");
      return [base === "msvc" ? "cl" : configured];
    }
    const family: readonly string[] = ["clang", "gcc", "cc"];
    return [configured, ...family.filter((name: string) => name !== configured)];
  }

  /**
   * Object-file path for an emitted `.c` file under the configured host
   * compiler family: `.o` for the GCC/Clang family, `.obj` for MSVC
   * (`cl /c` writes its output through `/Fo`, and `.obj` is the MSVC
   * linker's conventional object extension). The compile and link steps
   * must agree on the extension, so both derive it through this helper.
   *
   * @param cFile - The emitted `.c` file path.
   * @returns The object-file path with the family-appropriate extension.
   */
  private hostObjectPath(cFile: string): string {
    const family: "gcc" | "msvc" = this.hostCompilerFamily(this.config.cc ?? "clang");
    const extension: string = family === "msvc" ? ".obj" : ".o";
    return cFile.replace(/\.c$/i, extension);
  }

  /**
   * Compile-step argument vector for one emitted `.c` file under the
   * configured host compiler family.
   *
   * The GCC/Clang family receives `-std=c11` (the runtime headers are
   * C11: `_Atomic`, `_Thread_local`) and `-fno-strict-aliasing` so
   * MutBypass / interior mutability is defined under C TBAA (§17.17).
   * MSVC receives `/std:c11` and `/utf-8` (the emitted C sources and
   * runtime headers are UTF-8); `-fno-strict-aliasing` has no MSVC
   * counterpart because MSVC does not perform TBAA-based reordering,
   * and the optimization level maps onto MSVC's two optimization
   * switches (`0` → none, `s`/`1` → `/O1`, `2` and above → `/O2`).
   *
   * @param family - The host compiler family (see {@link hostCompilerFamily}).
   * @param optLevel - The resolved `-O` level (see {@link effectiveCOptLevel}).
   * @param outputDir - The directory holding the emitted runtime headers.
   * @param objPath - The object-file output path (see {@link hostObjectPath}).
   * @param cFile - The emitted `.c` file to compile.
   * @returns The full argument vector, excluding the program name.
   */
  private hostCompileArgs(
    family: "gcc" | "msvc",
    optLevel: string,
    outputDir: string,
    objPath: string,
    cFile: string,
  ): readonly string[] {
    if (family === "msvc") {
      const msvcOpt: readonly string[] =
        optLevel === "0" ? [] : [optLevel === "s" || optLevel === "1" ? "/O1" : "/O2"];
      return [
        "/nologo",
        "/c",
        "/std:c11",
        "/utf-8",
        ...msvcOpt,
        `/I${outputDir}`,
        `/Fo${objPath}`,
        cFile,
      ];
    }
    return [
      "-c",
      "-std=c11",
      "-fno-strict-aliasing",
      `-O${optLevel}`,
      `-I${outputDir}`,
      "-o",
      objPath,
      cFile,
    ];
  }

  /**
   * Link-step argument vector for the configured host compiler family.
   *
   * The GCC/Clang family keeps the platform flag policy: `-static`
   * applies only on Linux (a fully static userspace link cannot succeed
   * on macOS, and the flag is meaningless to non-link drivers);
   * `-pthread` applies on every POSIX host because glibc < 2.34 needs it
   * to resolve `pthread_create`. MSVC links through the `cl` driver
   * (start files and default libraries then match the objects' embedded
   * CRT selection); the Win32 APIs the runtime uses (SRWLOCK,
   * `CONDITION_VARIABLE`, `Interlocked*`, `Sleep`) live in kernel32,
   * which the MSVC linker searches by default.
   *
   * @param family - The host compiler family (see {@link hostCompilerFamily}).
   * @param binPath - The output binary path (with `.exe` on Windows).
   * @param objFiles - The object files to link (see {@link hostObjectPath}).
   * @returns The full argument vector, excluding the program name.
   */
  private hostLinkArgs(
    family: "gcc" | "msvc",
    binPath: string,
    objFiles: readonly string[],
  ): readonly string[] {
    if (family === "msvc") {
      return ["/nologo", ...objFiles, `/Fe${binPath}`];
    }
    const platformFlags: readonly string[] =
      platform() === "linux" ? ["-static", "-pthread"] : platform() === "win32" ? [] : ["-pthread"];
    return [
      "-fno-strict-aliasing",
      `-O${this.effectiveCOptLevel()}`,
      ...platformFlags,
      "-o",
      binPath,
      ...objFiles,
    ];
  }

  /**
   * Run the host C compiler once, trying each candidate command in turn
   * while the failure is "command not installed" (spawn ENOENT).
   *
   * A candidate that exists but fails on its input is reported
   * immediately — a working compiler's failure is a real build error,
   * not a reason to try another compiler.
   *
   * @param args - The full argument vector, excluding the program name.
   * @returns `ok` with the winning command name and its spawn result,
   *          or `err` naming the failing command and the failure detail
   *          for the caller's F0013 diagnostic.
   */
  private runHostCompiler(
    args: readonly string[],
  ): Result<{ cc: string; result: SpawnSyncReturns<string> }, { cc: string; detail: string }> {
    const configured: string = this.config.cc ?? "clang";
    const candidates: readonly string[] = this.hostCompilerCandidates(configured);
    let notFoundDetail: string = `no usable host C compiler (tried ${candidates.map((c: string) => `"${c}"`).join(", ")})`;
    for (const candidate of candidates) {
      const result: SpawnSyncReturns<string> = spawnSync(candidate, [...args], {
        encoding: "utf8",
      });
      if (result.error !== undefined && (result.error as NodeJS.ErrnoException).code === "ENOENT") {
        notFoundDetail = result.error.message;
        continue;
      }
      if (result.error === undefined && result.status === 0) {
        return ok<{ cc: string; result: SpawnSyncReturns<string> }, { cc: string; detail: string }>(
          {
            cc: candidate,
            result,
          },
        );
      }
      const detail: string =
        result.error !== undefined
          ? result.error.message
          : (result.stderr ?? "").trim() || `exit status ${String(result.status)}`;
      return err<{ cc: string; detail: string }, { cc: string; result: SpawnSyncReturns<string> }>({
        cc: candidate,
        detail,
      });
    }
    return err<{ cc: string; detail: string }, { cc: string; result: SpawnSyncReturns<string> }>({
      cc: configured,
      detail: notFoundDetail,
    });
  }

  /**
   * Invoke the host C compiler on every emitted `.c` file (`--emit obj` /
   * `--emit bin`, Master Plan §6.2.1).
   *
   * Uses `config.cc` when set, otherwise `clang`, with GCC-family
   * fallback per {@link hostCompilerCandidates}. The flag syntax is
   * chosen per {@link hostCompilerFamily}: GCC/Clang receives
   * `-fno-strict-aliasing` so MutBypass / interior mutability is
   * defined under C TBAA (§17.17) and `-std=c11` because the runtime
   * headers are C11 (`_Atomic`, `_Thread_local`); MSVC receives the
   * `/std:c11` + `/utf-8` form per {@link hostCompileArgs}. `-static`
   * is a link-time-only concern and is deliberately absent from
   * compile steps. Failures emit `F0013`.
   *
   * @param codegenOutput - The Phase 10 codegen output (paths of `.c` files).
   */
  private compileEmittedCToObjects(codegenOutput: CCodegenOutput): void {
    const optLevel: string = this.effectiveCOptLevel();
    const family: "gcc" | "msvc" = this.hostCompilerFamily(this.config.cc ?? "clang");
    // Phase 10 always runs after `load_workspace`; the DAG is present.
    const outputDir: string = this.defaultOutputDir(this.workspaceDag!);
    for (const cFile of codegenOutput.cFiles) {
      const objPath: string = this.hostObjectPath(cFile);
      const args: readonly string[] = this.hostCompileArgs(
        family,
        optLevel,
        outputDir,
        objPath,
        cFile,
      );
      const run: Result<
        { cc: string; result: SpawnSyncReturns<string> },
        { cc: string; detail: string }
      > = this.runHostCompiler(args);
      if (!run.ok) {
        const diag: Diagnostic = makeDiagnostic(
          "fatal",
          "F0013",
          `--emit ${this.config.emit}: host C compiler "${run.error.cc}" failed for "${cFile}": ${run.error.detail}`,
          SYNTHETIC_SPAN,
          null,
        );
        this.engine.emit(diag);
        return;
      }
    }
  }

  /**
   * Link all emitted object files into a native binary (`--emit bin`).
   *
   * Spec `target: executable` packages must produce a runnable binary.
   * The output name is the root package's manifest name (with `.exe` on
   * Windows). The linker invocation is chosen per
   * {@link hostCompilerFamily}: the GCC/Clang family keeps the platform
   * flag policy (`-static` only on Linux, `-pthread` on every POSIX
   * host, per {@link hostLinkArgs}); MSVC links through the `cl` driver
   * against `.obj` files. Failures emit `F0013`.
   *
   * @param codegenOutput - The Phase 10 codegen output (paths of `.c` files).
   */
  private linkEmittedObjects(codegenOutput: CCodegenOutput): void {
    const outputDir: string = this.defaultOutputDir(this.workspaceDag!);
    const objFiles: string[] = codegenOutput.cFiles.map((c: string): string =>
      this.hostObjectPath(c),
    );
    // Master Plan §18.5 item 5: merge the validated reused packages'
    // recorded objects into the link inputs — the system linker is the
    // only reuse boundary, exactly as the Plan prescribes.
    objFiles.push(...this.reusedObjectPaths());
    const rootName: string = this.workspaceDag !== null ? this.workspaceDag.rootPackage : "a.out";
    const binName: string = platform() === "win32" ? `${rootName}.exe` : rootName;
    const binPath: string = join(outputDir, binName);
    const family: "gcc" | "msvc" = this.hostCompilerFamily(this.config.cc ?? "clang");
    const args: readonly string[] = this.hostLinkArgs(family, binPath, objFiles);
    const run: Result<
      { cc: string; result: SpawnSyncReturns<string> },
      { cc: string; detail: string }
    > = this.runHostCompiler(args);
    if (!run.ok) {
      const diag: Diagnostic = makeDiagnostic(
        "fatal",
        "F0013",
        `--emit bin: host linker "${run.error.cc}" failed for "${binPath}": ${run.error.detail}`,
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
  private buildSummary(
    codegenOutput: CCodegenOutput | null,
    // Honest status label for the null-codegen branch. The failure paths
    // keep the default ("build incomplete" is accurate there); an emit
    // mode whose whole purpose completed without codegen (e.g. `--emit
    // amu`) passes its own label so a successful run no longer describes
    // itself as incomplete.
    statusLabel: string = "build incomplete",
  ): string {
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
    // §18.5 item 5: honest artifact-reuse accounting for C-emitting builds.
    const artifactReusedCount: number =
      this.config.emit === "c" || this.config.emit === "obj" || this.config.emit === "bin"
        ? this.sessionReusableArtifacts.size
        : 0;
    if (codegenOutput === null) {
      return [
        `E9009: ${statusLabel} — ${targetLabel}`,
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
      `  artifacts: ${artifactReusedCount} package(s) linked from validated recorded objects, ${codegenOutput.packageArtifacts.filter((a): boolean => a.cFiles.length > 0).length} package(s) emitted fresh`,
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
    const rawCanon: number = exportEntry.canonicalId >>> 0;
    // Input-space validation: a Sec3 canonical ID is either already
    // Local-space or a bare (untagged) Section 3 index that re-encodes
    // into Local space. Foreign-space (and any other tagged) IDs must
    // NOT be silently re-encoded as Local exports — that failure mode
    // previously hid behind a dead guard (encodeLocalCanonicalId always
    // sets the Local tag, so the old both-disjuncts-unreachable check
    // could never fire). Fail closed to the caller's E0902 path.
    if ((rawCanon & 0xc000_0000) !== 0x0000_0000 && !isLocalCanonicalId(rawCanon)) {
      const rejected: DefId | null = null;
      return rejected;
    }
    const localCanon: number = isLocalCanonicalId(rawCanon)
      ? rawCanon
      : encodeLocalCanonicalId(canonicalPayload(rawCanon));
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
        const sig: Signature = this.amuContractToSignature(
          contract,
          fresh,
          reader,
          packageHash,
          localCanon >>> 0,
        );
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
      // FAIL CLOSED: a non-builtin, non-ephemeral DefId with NO
      // home package has no integrity provenance at all. The previous
      // behaviour returned `true` under a comment saying "deny" — the
      // gate failed open and unvalidated MIR could execute. Deny loudly
      // instead; every legitimate DefId must have a home (workspace
      // package, AMU-backed hash map, builtin, or query-local).
      this.engine.emit(
        makeDiagnostic(
          "fatal",
          "E0305",
          `dependency meta MIR execution denied: DefId ${defId as number} has no resolvable home package for SRI validation (Master Plan §14.6.5 / §17.19)`,
          SYNTHETIC_SPAN,
          null,
        ),
      );
      return false;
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
        // A Sec-2 entry absent from the workspace DAG is an
        // integrity failure, not a skip — the AMU was produced against
        // a dependency surface the current workspace does not declare.
        mismatch.name = depName;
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
   * Whether a missing AMU reader for `defId` is a hard error.
   *
   * Imported source-free defs must have a reader. Defs whose owning
   * module still has source are compiled from that source when the
   * cache entry is absent (the in-progress package write stamps them
   * before the file exists).
   *
   * @param defId - DefId whose Sec5 intercept missed.
   * @returns `true` when the miss should be reported as E0902.
   */
  private shouldReportMissingAmu(defId: DefId): boolean {
    if (!this.amuBackedDefIdPackageHash.has(defId)) {
      return false;
    }
    return !this.defHasLoadableSource(defId);
  }

  /**
   * Whether `defId`'s owning module has `.aster` source in this session.
   *
   * @param defId - Any session DefId.
   * @returns `true` when source lowering is a valid fallback.
   */
  private defHasLoadableSource(defId: DefId): boolean {
    const owner: ModuleId | undefined = this.defIdToModuleId.get(defId);
    if (owner === undefined) {
      return false;
    }
    return this.isModuleSourceAvailable(owner);
  }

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
          E0308_DEP_NOT_FOUND,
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
    //
    // Every Sec3 row records its DECLARING module's
    // namespace, so exports are partitioned into PER-MODULE scopes and
    // top-level def lists — exactly mirroring what the source path does
    // (each resolved module owns its own members and registers its own
    // namespace). Package-wide attribution (all defs in every module's
    // list, last-write-wins in the codegen namespace index) made every
    // primed def's C symbol prefix depend on module iteration order and
    // broke `resolveConcreteShadowTypeDefId`-class lookups in warm builds.
    const namespaceToModuleId: Map<string, ModuleId> = new Map();
    for (const moduleIdNum of pkg.moduleIds) {
      const modEntry = this.workspace.getModule(makeModuleId(moduleIdNum));
      if (modEntry !== undefined) {
        namespaceToModuleId.set(modEntry.namespace, makeModuleId(moduleIdNum));
      }
    }
    const moduleScopes: Map<number, Scope> = new Map();
    const topLevelByModule: Map<number, DefId[]> = new Map();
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
      // Resolve the export's DECLARING module from the v7 Sec3
      // namespace record. An unresolvable namespace (string missing from
      // Sec1, or not one of this package's module namespaces) fails LOUD
      // (E0902) and the export is not bound anywhere — never attributed to
      // a guessed module (the old `pkg.moduleIds[0]` default), which would
      // mangle warm-consumer call symbols with a prefix no defining TU
      // emits.
      const modNs: string = reader.readStringAt(exportEntry.moduleNamespaceStringIndex);
      const homeModuleId: ModuleId | undefined =
        modNs.length > 0 ? namespaceToModuleId.get(modNs) : undefined;
      if (homeModuleId === undefined) {
        const rawNs: string = modNs.length > 0 ? modNs : "<unreadable>";
        this.engine.emit(
          makeDiagnostic(
            "error",
            "E0902",
            `AMU Sec3 export "${exportName}" declares unknown module namespace "${rawNs}" — not one of package "${pkg.name}"'s modules`,
            SYNTHETIC_SPAN,
            makeModuleId(0),
          ),
        );
        return;
      }
      const homeModuleNum: number = homeModuleId;
      let moduleScope: Scope | undefined = moduleScopes.get(homeModuleNum);
      if (moduleScope === undefined) {
        moduleScope = new Scope(null);
        moduleScopes.set(homeModuleNum, moduleScope);
        topLevelByModule.set(homeModuleNum, []);
      }
      const moduleTopLevelDefIds: DefId[] = topLevelByModule.get(homeModuleNum)!;
      moduleTopLevelDefIds.push(handle);
      // Record in amuBackedDefIdPackageHash so that mirOfModuleProvider
      // (the read-side of Phase 8 item 1) can identify this DefId as
      // AMU-backed and demand mir_of for it, exercising
      // tryMirOfAmuIntercept and incrementing intercepts.mir.
      this.amuBackedDefIdPackageHash.set(handle, packageHash);
      // Record the compile-time AST `Expr` handle's DefId so
      // `isAstExprTypeRepr` can identify it structurally in AMU mode
      // (the remapped symbol has a null parent module, so the
      // workspace-mode module-chain identity cannot see it).
      if (modNs === "core.meta_ast" && bareName === "Expr") {
        this.metaAstExprDefIds.add(handle);
        this.metaAstExprDefIds.add(liveSelf);
      }
      // Decode the contract's §6.1 import-visibility tag for
      // EVERY export (independent of signature priming). Only `public`
      // exports are importable as module-namespace names by downstream
      // packages; `non_importable` rows exist solely for Local-Space
      // Canonical ID addressing. The tier is recorded on the primed
      // scope binding and in `amuPrimedExportTiers` so the cross-module
      // gates refuse non-pub imports with the SAME identity the source
      // path refuses them (cold/warm parity).
      let primedTier: DeclVisibilityTier = "private";
      if (exportEntry.signatureOffset > 0) {
        const visContractRes: LookupResult<AmuSignatureContract> = reader.readSignaturePayloadAt(
          exportEntry.signatureOffset,
        );
        if (visContractRes.ok) {
          primedTier =
            visContractRes.value.visibility === "public"
              ? "public"
              : visContractRes.value.visibility === "package"
                ? "package"
                : "private";
        }
      }
      this.amuPrimedExportTiers.set(handle, primedTier);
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
          const sig: Signature = this.amuContractToSignature(
            contract,
            handle,
            reader,
            packageHash,
            isLocalCanonicalId(exportEntry.canonicalId) ? exportEntry.canonicalId >>> 0 : null,
          );
          this.checker.primeSignature(sig, contract.isVariadic, contract.funKind);
        }
      }
      // Bind the def to its DECLARING module (v7 Sec3 attribution) so
      // package/module lookups (`packageForModuleId` family, contract
      // module paths on re-export) derive the true home — not
      // `pkg.moduleIds[0]`.
      this.defIdToModuleId.set(handle, homeModuleId);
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
          // Intrinsic-repr builtins: `Task`, `Maybe`, `Span`, and
          // `MutBypass` have DEDICATED TypeRepr variants — a consumer's
          // values of these types carry the INTRINSIC repr (kind
          // "Task"/"Maybe"/…), and Phase 7's `typeDefIdOfRepr` maps that
          // repr to the BUILTIN's reserved DefId, never to the
          // dependency's AMU type-export handle (core declares
          // `pub struct Task[T]`, so the AMU exports "Task" as an
          // ordinary type). Registering `Task.cancel` under the AMU
          // handle would leave Tier 1's `${builtinTaskDefId}::cancel`
          // lookup empty in source-free mode — previously silent (the
          // Phase 7 terminal fallback faked the receiver type), now a
          // loud E0421. Register intrinsic-repr owners under the
          // BUILTIN DefId, matching the receiver side exactly.
          if (ownerDefId !== undefined) {
            const intrinsicBuiltin: BuiltinEntry | undefined = INTRINSIC_REPR_BUILTIN_NAMES.has(
              ownerTypeName,
            )
              ? BUILTINS_BY_NAME.get(ownerTypeName)
              : undefined;
            if (intrinsicBuiltin !== undefined) {
              ownerDefId = intrinsicBuiltin.defId;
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
            // Intrinsic-repr owners need BOTH keys: method-call
            // receivers (`task.cancel()`) resolve the owner through the
            // builtin DefId (`typeDefIdOfRepr` on the intrinsic repr),
            // while QUALIFIED static calls (`core.MutBypass.new(...)`)
            // resolve the owner through the module namespace, which
            // names the AMU type-export handle. Registering only one
            // side leaves the other call form unresolved.
            const amuOwner: DefId | undefined = typeExportDefIds.get(ownerTypeName);
            const isIntrinsicOwner: boolean =
              INTRINSIC_REPR_BUILTIN_NAMES.has(ownerTypeName) &&
              BUILTINS_BY_NAME.has(ownerTypeName);
            if (
              isIntrinsicOwner &&
              amuOwner !== undefined &&
              (amuOwner as number) !== (ownerDefId as number)
            ) {
              const amuKey: string = `${amuOwner as number}::${methodName}`;
              extendStaticMethods.set(amuKey, handle);
              extendInstanceMethods.set(amuKey, handle);
              extendInstanceMethodToType.set(handle, amuOwner);
            }
          }
        }
      }
      // Bind into the DECLARING module's own scope (v7 attribution) with
      // the §6.1 tier from the contract. Dotted method exports
      // ("Type.method") are NOT module-namespace names — the source path
      // never binds them into the module scope (they live in the
      // extend/conform method tables registered above) — so priming must
      // not bind them either (parity), otherwise a bare name like `fmt`
      // would resolve cross-package warm but not cold.
      if (!exportName.includes(".")) {
        moduleScope.overwrite(
          ns,
          bareName,
          handle,
          SYNTHETIC_SPAN,
          undefined,
          undefined,
          primedTier,
        );
        // Meta functions also appear in value namespace for some resolvers.
        if (ns === "macro") {
          moduleScope.overwrite(
            "value",
            bareName,
            handle,
            SYNTHETIC_SPAN,
            undefined,
            undefined,
            primedTier,
          );
        }
      }
    });
    // Restore the source-path interface-method identity invariant on
    // primed entries (source-free F0907 on `ref Self` layout): in source
    // mode, `SignatureCheck.lookupInterfaceMethod` allocates every
    // interface method's SymbolEntry with `parentModule` = the INTERFACE's
    // DefId, and Phase 9's `rewriteInterfaceCallsToWitnesses` relies on
    // that parent relationship (`parent.kind === "interface"`) to rebind
    // an interface-method callee to the concrete witness method during
    // monomorphization. The Sec-3 replay allocates dotted method exports
    // with `parentModule = null`, so an AMU-primed generic body's
    // `Iface.method(...)` call survived the rewrite unbound and codegen
    // laid out the UNSUBSTITUTED `ref Self` receiver (fatal F0907) —
    // A/B-proven on a two-module conform/generic probe. After the export
    // walk, `extendInstanceMethodToType` knows each method handle's owner;
    // when that owner is an interface-kind export, the method entry is
    // re-registered with the interface DefId as its parent — the same
    // identity the source path records, so the replay behaves identically
    // to source binding. Methods whose owner is an extend-target type
    // (struct) keep the source-path shape for those too (extend methods
    // have no interface parent; their Tier 1 dispatch keys already carry
    // the owner).
    for (const [methodHandle, ownerHandle] of extendInstanceMethodToType) {
      const ownerEntry: SymbolEntry | undefined = this.defTable.lookup(ownerHandle);
      if (ownerEntry === undefined || ownerEntry.kind !== "interface") {
        continue;
      }
      const methodEntry: SymbolEntry | undefined = this.defTable.lookup(methodHandle);
      if (methodEntry === undefined || methodEntry.parentModule !== null) {
        continue;
      }
      this.defTable.registerPreallocated({ ...methodEntry, parentModule: ownerHandle });
    }
    // Load AMU Section 4 conformances and register in conformanceEnv
    // so that Tier 1.5 conformance-based method resolution works in
    // source-free mode (Spec §6.10, §8.4).
    const conformanceEnv: ConformanceEnv = new ConformanceEnv();
    // Master Plan §18.4: zero-allocation production
    // path. Walk Section 4 via `forEachConformance` instead of
    // materializing `readConformances()`.
    reader.forEachConformance((_index: number, conf: AmuConformanceEntry): void => {
      // Resolve the stored partitioned Canonical IDs via the
      // identity-based decoder the rest of the AMU uses — Local Space
      // through this AMU's Sec3 rows, Foreign Space through Sec2b → the
      // DEPENDENCY AMU's Sec3 (a conformance may be bound to a
      // dependency-owned interface, e.g. std's `conform Heap to
      // Finalizer` with Finalizer ∈ core.ops.impls), Intrinsic Space
      // through the builtin table. The previous lookup keyed a
      // package-local map with an unqualified id, so a Foreign-space or
      // unqualified cross-package id silently resolved to (or silently
      // dropped) the WRONG def. The resolver fails LOUD (E0902) — the
      // witness is then skipped fail-closed, never misregistered.
      const inputTargetCanon: DefId = makeDefId(conf.targetTypeId >>> 0);
      const inputIfaceCanon: DefId = makeDefId(conf.interfaceId >>> 0);
      const targetSessionDefId: DefId = this.resolveCanonicalIdToSession(
        inputTargetCanon,
        reader,
        makeDefId(0),
        packageHash,
        null,
      );
      const interfaceSessionDefId: DefId = this.resolveCanonicalIdToSession(
        inputIfaceCanon,
        reader,
        makeDefId(0),
        packageHash,
        null,
      );
      // The resolver returns the input unchanged ONLY on a failure path
      // (where it has already emitted E0902 loudly); a resolved pair must
      // have changed at least the target or the interface id.
      const targetResolved: boolean =
        (targetSessionDefId as number) !== (inputTargetCanon as number);
      const ifaceResolved: boolean =
        (interfaceSessionDefId as number) !== (inputIfaceCanon as number);
      if (!targetResolved || !ifaceResolved) {
        return;
      }
      // Create a synthetic witness carrying the PRODUCER's recorded
      // WitnessId. Sec-4 producer/consumer UUID
      // agreement: the UUID bytes in this row were derived by the
      // writing compiler from the conform block's full identity (module
      // namespace + canonical type refs + where clauses + type nodes +
      // canonical member signatures, §11.4.5). The replay side has NO
      // conform AST, NO declaring-module namespace, and NO where clauses
      // — re-deriving here from `pkg.name` + empty clauses produced a
      // DIFFERENT identity than the source-side registration, so witness
      // stamps and carried-witness equality disagreed between cold and
      // warm builds. Decode the recorded bytes instead; the only failure
      // mode is a poison all-zero row (never a real digest), which fails
      // closed loudly.
      if (isZeroWitnessUuid(conf.witnessUuid)) {
        this.engine.emit(
          makeDiagnostic(
            "fatal",
            "E0902",
            `AMU Section 4 conformance at index ${_index} carries an all-zero witness UUID (poison row; the writer must record the §11.4.5 identity digest)`,
            SYNTHETIC_SPAN,
            makeModuleId(pkg.moduleIds[0] ?? 0),
          ),
        );
        return;
      }
      const witnessId: WitnessId = uuidBytesToWitnessId(conf.witnessUuid);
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
        // Canonical-ID resolver for nominal references inside the
        // interface contract (selfType / method signatures) — identity
        // based, never name matching (Master Plan §14.3.1).
        const resolveIfaceCanon = (d: DefId): DefId =>
          this.resolveCanonicalIdToSession(d, reader, ifaceDefId, packageHash, null);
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
          const fnTyNode: Extract<AmuTypeNode, { readonly kind: "Fn" }> = field.ty;
          const fnTyParams: readonly AmuTypeNode[] = fnTyNode.params;
          const fnTyRet: AmuTypeNode = fnTyNode.ret;
          const fnTyRaises: readonly AmuTypeNode[] = fnTyNode.raises;
          // Method-level generic parameters (AMU format v3): allocate a
          // fresh parameter DefId per entry and seed a decode-scope remap
          // so the method's TypeVar references resolve by identity. The
          // method's signature carries interface params ++ its own params
          // (mirroring the source-mode AST walk in
          // SignatureCheck.lookupInterfaceMethod).
          const methodGpIds: DefId[] = [];
          const methodRemap: Map<number, DefId> = new Map(typeVarRemap);
          for (const gp of fnTyNode.genericParams) {
            const fresh: DefId = this.liveAmuGenericParam(packageHash, gp.id, gp.name, ifaceDefId);
            methodGpIds.push(fresh);
            methodRemap.set(gp.id, fresh);
          }
          const methodSig: Signature = {
            defId: methodHandle,
            kind: "function",
            selfType: this.amuTypeNodeToTypeReprCanonical(
              ifaceContract.selfType,
              this.interner,
              typeVarRemap,
              resolveIfaceCanon,
            ),
            fields: [],
            params: fnTyParams.map((p, i) => ({
              // Interface methods always take `self` first (Spec §8.4).
              name: i === 0 ? "self" : `p${i}`,
              ty: this.amuTypeNodeToTypeReprCanonical(
                p,
                this.interner,
                methodRemap,
                resolveIfaceCanon,
              ),
              hasDefault: false,
              isTypeParam: false,
              isConst: false,
              span: SYNTHETIC_SPAN,
            })),
            returnType: this.amuTypeNodeToTypeReprCanonical(
              fnTyRet,
              this.interner,
              methodRemap,
              resolveIfaceCanon,
            ),
            raises: fnTyRaises.map((r) =>
              this.amuTypeNodeToTypeReprCanonical(r, this.interner, methodRemap, resolveIfaceCanon),
            ),
            genericParams: [...liveIfaceSig.genericParams, ...methodGpIds],
            whereClauses: [],
            attributes: [],
            layout: null,
          };
          checker.primeSignature(methodSig, false, "ordinary");
          checker.primeInterfaceMethod(ifaceDefId, field.name, methodSig);
        }
      });
    }
    // Recover the conformance-method interface qualifiers for
    // the replayed handles. Source-resolved modules record
    // `conformanceMethodToInterface` during binding (NameBinder); the
    // AMU replay must recover the same mapping from the replayed Σ
    // (target, interface) pairs plus each interface's replayed method
    // names. Without it, interface-method call sites in THIS primed
    // module mangle callee names WITHOUT the qualifier
    // (`Type__method`) while the defining module's TU defines the
    // qualified `Type__method__Interface` symbol — an undefined
    // reference at link time whose direction depends on which module
    // resolved from source.
    const conformanceMethodToInterface: Map<DefId, string> = new Map();
    if (this.checker !== null) {
      for (const w of conformanceEnv.all) {
        const ifaceEntry: SymbolEntry | undefined = this.defTable.lookup(w.interfaceType);
        if (ifaceEntry === undefined) {
          continue;
        }
        const ifaceSig: Signature = this.checker.signatureOf(w.interfaceType);
        for (const field of ifaceSig.fields) {
          if (field.ty.kind !== "Fn") {
            continue;
          }
          const methodDefId: DefId | undefined = extendInstanceMethods.get(
            `${w.targetType as number}::${field.name}`,
          );
          if (methodDefId !== undefined) {
            conformanceMethodToInterface.set(methodDefId, ifaceEntry.name);
          }
        }
      }
    }
    // Register each primed module exactly the way the SOURCE
    // path registers a resolved module — its own scope under the package
    // name (+ first namespace segment) via `registerPackageScope`, and
    // its namespace → scope binding in the DefTable's
    // `moduleScopesByNamespace` (the same registration
    // NameBinder.buildSurfaceDefTable performs for source modules).
    // With the v7 per-export home-module attribution, this is identity-
    // sound: `resolveConcreteShadowTypeDefId("Task")` now finds core's
    // OWN `Task` export (namespace `core`), so `makeTaskType` produces
    // the concrete struct encoding matching the Finalizer method's
    // `mut Self` and the defining TU's symbols — instead of drifting
    // onto the builtin repr (the warm divergence this fixes). The
    // earlier attempt registered namespaces
    // WITHOUT per-export attribution, so it minted wrong-namespace
    // merged-copy symbols; that root cause is gone.
    for (const moduleId of pkg.moduleIds) {
      const modEntry = this.workspace.getModule(moduleId);
      const namespace: string =
        modEntry !== undefined ? modEntry.namespace : (pkg.modules[0] ?? pkg.name);
      const moduleIdNum: number = moduleId;
      let moduleScope: Scope | undefined = moduleScopes.get(moduleIdNum);
      if (moduleScope === undefined) {
        moduleScope = new Scope(null);
        moduleScopes.set(moduleIdNum, moduleScope);
      }
      let moduleTopLevelDefIds: DefId[] | undefined = topLevelByModule.get(moduleIdNum);
      if (moduleTopLevelDefIds === undefined) {
        moduleTopLevelDefIds = [];
        topLevelByModule.set(moduleIdNum, moduleTopLevelDefIds);
      }
      this.registerPackageScope(pkg.name, moduleScope, namespace);
      const firstSeg: string = namespace.split(".", 1)[0] ?? namespace;
      if (firstSeg !== pkg.name) {
        this.registerPackageScope(firstSeg, moduleScope, namespace);
      }
      // Namespace parity with the source path (NameBinder
      // buildSurfaceDefTable): enables qualified-path resolution
      // (`resolveCrossModulePath`) and prelude-shadow concrete lookups
      // (`resolveConcreteShadowTypeDefId`) against the primed module's
      // OWN scope.
      this.defTable.registerModuleNamespace(namespace, moduleScope);
      const surface: ResolvedModule = this.makeAmuPrimedResolvedModule(
        moduleIdNum,
        namespace,
        moduleScope,
        moduleTopLevelDefIds,
        extendStaticMethods,
        extendStaticMethodDecls,
        extendInstanceMethods,
        extendInstanceMethodToType,
        conformanceMethodDefIds,
        conformanceMethodToInterface,
        conformanceEnv,
      );
      const result: SurfaceDefTableResult = {
        moduleId: moduleIdNum,
        rawModules: [],
        topLevelDefIds: moduleTopLevelDefIds,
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
      kind === "opaqueType" ||
      kind === "associatedType"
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
   * @param conformanceMethodToInterface - Conform-method handle → interface
   *   qualifier, recovered from the replayed Σ.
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
    conformanceMethodToInterface: ReadonlyMap<DefId, string>,
    conformanceEnv: ConformanceEnv,
  ): ResolvedModule {
    return {
      moduleId: makeModuleId(moduleId),
      namespace,
      // AMU-primed modules have no source AST: no module symbol DefId
      // exists and no Phase 7 body binding will run for them.
      moduleDefId: null,
      rawModules: [],
      moduleScope: scope,
      fileScopes: [],
      fileImportScopes: new Map<number, Scope>(),
      conformanceEnv,
      topLevelDefIds: [...topLevelDefIds],
      extendStaticMethods,
      extendStaticMethodDecls,
      extendMethodToType: new Map(),
      extendInstanceMethods,
      extendInstanceMethodDecls: new Map(),
      extendInstanceMethodToType,
      extendMethodWhereClauses: new Map(),
      conformanceMethodDefIds,
      conformanceMethodToInterface,
      emitCapableExtendInstanceMethodDefIds: new Set(),
      desugaredOpenRecords: [],
      usingConformMasksByDef: new Map(),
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
      new Map(),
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
    // §18.5 duty: verify the package AMU's Section 2 dependency SRI
    // locks (E0305 on mismatch) — a verification pass, NOT an intercept.
    // This method deliberately does NOT touch the intercept counters:
    // it runs even after a pure SOURCE resolve (when a reader merely
    // exists because this process wrote the package's AMU), and
    // counting there over-claimed `resolve=N` while the module was
    // parsed from source. The counter records only at the
    // genuine AMU-primed resolve sites (resolveModuleProvider's
    // source-free and dependency-prime branches).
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
        // A Sec-2 entry absent from the workspace DAG is an
        // integrity failure, not a skip — the AMU was produced against
        // a dependency surface the current workspace does not declare.
        mismatch.name = depName;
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
        // A Sec-2 entry absent from the workspace DAG is an
        // integrity failure, not a skip — the AMU was produced against
        // a dependency surface the current workspace does not declare,
        // so the package is dirty and must take the source path.
        sriMismatch = true;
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
   *     never intercepted: parse/bind/typecheck bypass is specified
   *     for cached dependencies, not as a requirement that the root
   *     package skip its own parse/bind by reading its own AMU.).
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
    // Source-denied packages are already handled by primeAmuOnlyPackages.
    // Only intercept dependencies that have source available, so the
    // AMU-backed surface never hides a missing or unloadable source tree.
    if (pkg.sourceAvailable !== true) {
      return false;
    }
    // AST and IR dumps describe the package under compilation. A
    // validated root AMU has no source AST and no scope-resolved
    // `where` clauses, so those emit modes keep the root on the
    // source path. C-emitting modes still consume a validated root
    // AMU when its recorded artifacts match.
    if (
      pkg.name === dag.rootPackage &&
      (this.config.emit === "ast-json" || this.config.emit === "ir-json")
    ) {
      return false;
    }
    // §18.5 item 5 (artifact-reuse layer): for the three C-emitting
    // modes, resolve_module IS intercepted from the AMU — but only when
    // the package's codegen deliverable is proven available as a
    // validated artifact. AMU Section 5 only stores MIR for
    // const/meta/generic/@inline functions; ordinary runtime functions
    // have no IR block in the AMU (the sentinel rule), so an intercepted
    // package cannot have its C re-emitted. The artifact manifest closes
    // that gap the Plan-conformant way: when the manifest proves the
    // package's previously emitted `.c`/`.o` files are the exact output
    // of compiling the package's current AMU bytes with this compiler
    // generation and host toolchain, the package is intercepted and its
    // recorded artifacts feed the deliverable (link inputs for obj/bin,
    // verified on-disk C text for c). When ANY check fails, the package
    // compiles fully from source exactly as before — fail-closed, never
    // reusing on doubt. Signature/mir intercepts
    // (trySignatureOfAmuIntercept / tryMirOfAmuIntercept) are NOT
    // affected — they fire inside the per-query providers regardless of
    // whether resolve was intercepted.
    if (this.config.emit === "c" || this.config.emit === "obj" || this.config.emit === "bin") {
      return this.isDependencyPackageWithValidAmu(pkg) && this.isPackageArtifactReusable(pkg);
    }
    return this.isDependencyPackageWithValidAmu(pkg);
  }

  /**
   * Whether the package's codegen deliverable is proven available as a
   * validated recorded artifact (Master Plan §18.5 item 5).
   *
   * Memoized per package for the process lifetime (see the
   * {@link artifactReuseMemo} field doc for the soundness argument).
   *
   * @param pkg - The workspace DAG package.
   * @returns `true` only when every fail-closed validation check passes.
   */
  private isPackageArtifactReusable(pkg: WorkspaceDagPackage): boolean {
    return this.reusableArtifactForPackage(pkg).ok;
  }

  /**
   * Validate the package's recorded artifacts for reuse in this build.
   *
   * Checks (all fail-closed — any anomaly means `notFound`):
   *
   *  1. the artifact manifest in the output directory is readable and
   *     structurally valid;
   *  2. an entry exists for the package's canonical cache key;
   *  3. the entry was produced by the running compiler generation
   *     (`compilerBuildStamp`);
   *  4. the entry's host toolchain fingerprint matches the configured
   *     `--cc` / family / effective `-O` level;
   *  5. the entry's emit mode equals the running mode (`--emit bin`
   *     prunes to `main`'s runtime closure, so its artifacts are not
   *     whole-module `c`/`obj` deliverables and vice versa);
   *  6. the on-disk `module.amu` bytes hash to the recorded value —
   *     content identity of the resolve output the artifacts came from;
   *  7. every artifact file this mode consumes exists and hashes to the
   *     recorded value (`c` text for `--emit c`; objects for obj/bin).
   *
   * @param pkg - The workspace DAG package.
   * @returns `ok(artifact)` when reusable; `err(notFound)` otherwise.
   */
  private reusableArtifactForPackage(
    pkg: WorkspaceDagPackage,
  ): LookupResult<ReusablePackageArtifact> {
    if (this.config.emit !== "c" && this.config.emit !== "obj" && this.config.emit !== "bin") {
      return notFound<ReusablePackageArtifact>();
    }
    const dag: WorkspaceDag | null = this.workspaceDag;
    if (dag === null) {
      return notFound<ReusablePackageArtifact>();
    }
    const packageHash: bigint = this.parsePackageHash(pkg);
    const cache: CacheManager = this.driver.cacheManager;
    const cacheKey: string = cache.cacheKeyFor(packageHash);
    const memo: LookupResult<ReusablePackageArtifact> | undefined =
      this.artifactReuseMemo.get(cacheKey);
    if (memo !== undefined) {
      return memo;
    }
    const result: LookupResult<ReusablePackageArtifact> = this.validatePackageArtifacts(
      packageHash,
      cacheKey,
    );
    this.artifactReuseMemo.set(cacheKey, result);
    return result;
  }

  /**
   * The uncached §18.5 item 5 validation for one package (see
   * {@link reusableArtifactForPackage} for the check list).
   */
  private validatePackageArtifacts(
    packageHash: bigint,
    cacheKey: string,
  ): LookupResult<ReusablePackageArtifact> {
    const outputDir: string = this.defaultOutputDir(this.workspaceDag!);
    const manifestRes: LookupResult<ArtifactManifestFile> = readArtifactManifest(outputDir);
    if (!manifestRes.ok) {
      return notFound<ReusablePackageArtifact>();
    }
    const entry: ArtifactPackageEntry | undefined = manifestRes.value.packages[cacheKey];
    if (entry === undefined) {
      return notFound<ReusablePackageArtifact>();
    }
    const amuPathRes: LookupResult<string> = this.driver.cacheManager.amuFileForHash(packageHash);
    if (!amuPathRes.ok) {
      return notFound<ReusablePackageArtifact>();
    }
    const reusable: boolean = isPackageArtifactEntryReusable(
      outputDir,
      entry,
      amuPathRes.value,
      this.config.emit as "c" | "obj" | "bin",
      this.hostToolchainFingerprint(),
      compilerBuildStamp(),
      this.artifactConsumedRoles(),
    );
    if (!reusable) {
      return notFound<ReusablePackageArtifact>();
    }
    return ok<ReusablePackageArtifact, NotFound>({
      cacheKey,
      entry,
      manifestDir: outputDir,
    });
  }

  /**
   * The host toolchain fingerprint recorded with (and validated against)
   * artifact manifest entries: the configured `--cc` verbatim, its
   * family, and the effective `-O` level.
   */
  private hostToolchainFingerprint(): ArtifactHostFingerprint {
    const cc: string = this.config.cc ?? "clang";
    return {
      cc,
      family: this.hostCompilerFamily(cc),
      optLevel: this.effectiveCOptLevel(),
    };
  }

  /**
   * Which artifact file roles the running emit mode consumes:
   * the C text is the deliverable for `--emit c`; the objects are the
   * link inputs for `--emit obj` / `--emit bin`.
   */
  private artifactConsumedRoles(): readonly ("c" | "o")[] {
    return this.config.emit === "c" ? ["c"] : ["o"];
  }

  /**
   * Compute the validated reusable dependency packages for the running
   * build (once, right after `load_workspace`).
   *
   * Mirrors {@link isDependencyWithValidAmu} exactly — a package enters
   * the reuse set iff the gate will intercept it — so Phase 10's
   * translation-unit skip can never disagree with the interception
   * decision made during resolution.
   *
   * @param dag - The loaded workspace DAG.
   */
  private collectReusablePackageArtifacts(dag: WorkspaceDag): void {
    const reused: Map<string, ReusablePackageArtifact> = new Map();
    for (const pkg of dag.packages) {
      if (pkg.name === dag.rootPackage) {
        continue;
      }
      if (this.config.emit !== "c" && this.config.emit !== "obj" && this.config.emit !== "bin") {
        continue;
      }
      // Source-denied packages are primed from AMU regardless of mode
      // (primeAmuOnlyPackages); their translation units can only come
      // from validated artifacts.
      if (pkg.sourceAvailable !== true) {
        if (this.isDependencyPackageWithValidAmu(pkg)) {
          const artifact: LookupResult<ReusablePackageArtifact> =
            this.reusableArtifactForPackage(pkg);
          if (artifact.ok) {
            reused.set(pkg.name, artifact.value);
          }
        }
        continue;
      }
      if (this.isDependencyPackageWithValidAmu(pkg) && this.isPackageArtifactReusable(pkg)) {
        const artifact: LookupResult<ReusablePackageArtifact> =
          this.reusableArtifactForPackage(pkg);
        if (artifact.ok) {
          reused.set(pkg.name, artifact.value);
        }
      }
    }
    this.sessionReusableArtifacts = reused;
  }

  /**
   * Persist the §18.5 item 5 artifact manifest after a fully successful
   * `--emit c|obj|bin` build.
   *
   * For every package: record the on-disk AMU's content hash (the
   * content identity of the resolve output the artifacts were compiled
   * from), the emitting generation, the host toolchain, the emit mode,
   * the package's emitted files with content hashes, and the
   * monomorphized / vtable instance symbols its translation units
   * define (the specialization-routing knowledge a reuse build needs).
   *
   * The caller guarantees no error diagnostics are present, so every
   * recorded AMU is a fresh, untainted serialization (taint barrier).
   *
   * @param dag           - The workspace DAG.
   * @param codegenOutput - The Phase 10 output (per-package metadata).
   */
  private recordArtifactManifest(dag: WorkspaceDag, codegenOutput: CCodegenOutput): void {
    const outputDir: string = this.defaultOutputDir(dag);
    const cache: CacheManager = this.driver.cacheManager;
    const host: ArtifactHostFingerprint = this.hostToolchainFingerprint();
    const stamp: string = compilerBuildStamp();
    const packages: Record<string, ArtifactPackageEntry> = {};
    for (const pkg of dag.packages) {
      const packageHash: bigint = this.parsePackageHash(pkg);
      const cacheKey: string = cache.cacheKeyFor(packageHash);
      // §18.5 item 5: a package reused this build produced NO fresh
      // artifacts — its validated manifest entry (files, hashes, defined
      // symbols) is carried forward verbatim so the next build's reuse
      // validation still sees them. Rebuilding the entry from the fresh
      // codegen output here would erase the recorded knowledge and break
      // the reuse chain after one warm build.
      const reused: LookupResult<ReusablePackageArtifact> = this.reusableArtifactForPackage(pkg);
      if (reused.ok && reused.value.cacheKey === cacheKey) {
        packages[cacheKey] = reused.value.entry;
        continue;
      }
      const amuPathRes: LookupResult<string> = cache.amuFileForHash(packageHash);
      if (!amuPathRes.ok) {
        // No AMU on disk → no content identity → no entry (fail-closed).
        continue;
      }
      const amuSha256Res: LookupResult<string> = sha256File(amuPathRes.value);
      if (!amuSha256Res.ok) {
        continue;
      }
      const emitted: CCodegenOutput["packageArtifacts"][number] | undefined =
        codegenOutput.packageArtifacts.find((a): boolean => a.packageName === pkg.name);
      const files: { path: string; role: "c" | "o"; sha256: string }[] = [];
      if (emitted !== undefined) {
        for (const cFile of emitted.cFiles) {
          const cHash: LookupResult<string> = sha256File(cFile);
          if (cHash.ok) {
            files.push({
              path: this.artifactRelativePath(outputDir, cFile),
              role: "c",
              sha256: cHash.value,
            });
          }
          if (this.config.emit === "obj" || this.config.emit === "bin") {
            const objPath: string = this.hostObjectPath(cFile);
            const objHash: LookupResult<string> = sha256File(objPath);
            if (objHash.ok) {
              files.push({
                path: this.artifactRelativePath(outputDir, objPath),
                role: "o",
                sha256: objHash.value,
              });
            }
          }
        }
      }
      packages[cacheKey] = {
        version: ARTIFACT_MANIFEST_VERSION,
        emitMode: this.config.emit as "c" | "obj" | "bin",
        amuSha256: amuSha256Res.value,
        compilerStamp: stamp,
        host,
        files,
        monoSymbols: emitted !== undefined ? [...emitted.monoSymbols] : [],
        vtableSymbols: emitted !== undefined ? [...emitted.vtableSymbols] : [],
      };
    }
    writeArtifactManifestAtomic(outputDir, { version: ARTIFACT_MANIFEST_VERSION, packages });
  }

  /**
   * Render an absolute artifact path relative to the manifest directory
   * (POSIX separators) so the manifest survives directory moves.
   *
   * @param manifestDir - The manifest (output) directory.
   * @param absolute    - The absolute artifact path.
   * @returns The manifest-relative path.
   */
  private artifactRelativePath(manifestDir: string, absolute: string): string {
    const resolvedDir: string = resolve(manifestDir);
    const resolvedAbs: string = resolve(absolute);
    if (resolvedAbs.startsWith(`${resolvedDir}/`)) {
      return resolvedAbs
        .slice(resolvedDir.length + 1)
        .split("\\")
        .join("/");
    }
    // Outside the manifest dir (should not happen — all emission goes to
    // the output dir): store the absolute path so validation still works.
    return resolvedAbs.split("\\").join("/");
  }

  /**
   * The Phase 10 view of the validated reusable packages: per package,
   * the §19 specialization symbols and §17.8 vtable-instance symbols its
   * recorded translation units define (duplicate-definition routing).
   */
  private reusedPackagesForCodegen(): ReadonlyMap<string, ReusedPackageArtifact> {
    const out: Map<string, ReusedPackageArtifact> = new Map();
    for (const [name, artifact] of this.sessionReusableArtifacts) {
      out.set(name, {
        monoSymbols: new Set<string>(artifact.entry.monoSymbols),
        vtableSymbols: new Set<string>(artifact.entry.vtableSymbols),
      });
    }
    return out;
  }

  /**
   * The absolute object-file paths of every validated reused package's
   * recorded `o`-role artifacts — the §18.5 item 5 link-input
   * substitution: the system linker merges the reused objects with the
   * freshly compiled ones.
   *
   * @returns The reused object paths (validated on disk at gate time).
   */
  private reusedObjectPaths(): readonly string[] {
    const paths: string[] = [];
    for (const artifact of this.sessionReusableArtifacts.values()) {
      for (const file of artifact.entry.files) {
        if (file.role !== "o") {
          continue;
        }
        paths.push(join(artifact.manifestDir, ...file.path.split("/")));
      }
    }
    return paths;
  }

  /**
   * Source-denied satisfiability precheck for `--emit bin`.
   *
   * Every dependency package whose source is DENIED (`sourceAvailable
   * === false`) contributes its ordinary function bodies to the final
   * link ONLY through §18.5 item 5's validated recorded objects — the
   * AMU itself deliberately carries no ordinary MIR (§18.5
   * selective-IR policy). A source-denied dependency without validated
   * recorded objects is therefore architecturally unsatisfiable: the
   * link cannot succeed. This precheck names every such dependency
   * with a package-level E0902-family fatal BEFORE codegen invokes the
   * host compiler, replacing the previous late raw `undefined
   * reference` linker errors.
   *
   * Dependencies WITH available source are always satisfiable (fresh
   * compilation emits their bodies). The source-denied + no-valid-AMU
   * shape is already a loud E0902 at prime time and is not re-checked
   * here.
   *
   * @param dag - The workspace DAG.
   * @returns `true` when the build is satisfiable; `false` after
   *          emitting a fatal diagnostic for each unsatisfiable
   *          dependency.
   */
  private checkSourceDeniedArtifactSatisfiability(dag: WorkspaceDag): boolean {
    let satisfiable: boolean = true;
    for (const pkg of dag.packages) {
      if (pkg.sourceAvailable !== false) {
        continue;
      }
      // A source-denied package with a valid AMU has already been
      // primed by this point; its bodies need recorded objects. The
      // `reusableArtifactForPackage` gate validates the manifest entry,
      // the AMU content identity, the host toolchain provenance, AND
      // every consumed file's on-disk existence + content hash.
      const artifact: LookupResult<ReusablePackageArtifact> = this.reusableArtifactForPackage(pkg);
      if (!artifact.ok) {
        satisfiable = false;
        this.engine.emit(
          makeDiagnostic(
            "fatal",
            "E0902",
            `unsatisfiable source-denied dependency "${pkg.name}": source denied + no recorded objects; ordinary bodies unavailable (§18.5 selective-IR stores only const/meta/generic/@inline function MIR and const/static initializer MIR in the AMU — build the dependency with source available once to record its artifacts, or grant source access)`,
            SYNTHETIC_SPAN,
            pkg.moduleIds.length > 0 ? makeModuleId(pkg.moduleIds[0]!) : null,
          ),
        );
      }
    }
    return satisfiable;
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
        E0308_DEP_NOT_FOUND,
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
    const sig: Signature = this.amuContractToSignature(
      contract,
      defId,
      readerResult.value,
      packageHash,
      isLocalCanonicalId(exportEntry.canonicalId) ? exportEntry.canonicalId >>> 0 : null,
    );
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
    const ownerAmu: ModuleId | undefined = this.defIdToModuleId.get(defId);
    const ownerModule: ModuleId | null = ownerAmu ?? null;
    const packageHashRes: LookupResult<bigint> = this.packageHashForDefId(defId);
    if (!packageHashRes.ok) {
      return notFound<MirOfResult>();
    }
    const packageHash: bigint = packageHashRes.value;
    const readerResult: Result<AmuReader, AmuReaderLookupError> =
      this.readerForAmuIdentity(packageHash);
    if (!readerResult.ok) {
      // AMU intercept: for a DefId the session imported
      // FROM an AMU (`amuBackedDefIdPackageHash`), the reader must exist.
      // Missing/invalid-header data means the package's cache entry is
      // absent or corrupt — silently falling through would diverge the
      // build from the AMU contract (and for source-free packages there
      // IS no source fallback downstream, so the miss would resurface as
      // a confusing unrelated failure). Report E0902 loudly, then fall
      // through; the error diagnostic fails the build either way.
      // Source-available defs are excluded: the package being compiled
      // stamps its own DefIds before the cache file exists.
      if (this.shouldReportMissingAmu(defId)) {
        this.engine.emit(
          makeDiagnostic(
            "error",
            "E0902",
            `AMU-backed DefId ${defId as number}: package reader unavailable for hash ` +
              `0x${packageHash.toString(16)} (${readerResult.error}) — AMU cache entry ` +
              `missing or corrupt`,
            SYNTHETIC_SPAN,
            ownerModule,
          ),
        );
      }
      return notFound<MirOfResult>();
    }
    const exportEntryRes: LookupResult<AmuExportEntry> = this.findAmuExportForDef(
      readerResult.value,
      defId,
    );
    if (!exportEntryRes.ok) {
      // Same discipline: an AMU-backed DefId always has a Sec3 export row
      // (the producer writes the row and the backed-hash map together), so
      // a miss is corrupt/truncated AMU data, never a legitimate miss.
      if (this.shouldReportMissingAmu(defId)) {
        this.engine.emit(
          makeDiagnostic(
            "error",
            "E0902",
            `AMU-backed DefId ${defId as number}: no Sec3 export row in the package AMU ` +
              `for hash 0x${packageHash.toString(16)} — corrupt or incomplete AMU`,
            SYNTHETIC_SPAN,
            ownerModule,
          ),
        );
      }
      return notFound<MirOfResult>();
    }
    if (exportEntryRes.value.irBlockOffset === AMU_IR_BLOCK_SENTINEL) {
      // Sentinel = the producer selectively did not serialize this body's
      // IR for this session (CacheManager hash-compare skips sentinels for
      // the same reason): the designed fall-through to source MIR.
      return notFound<MirOfResult>();
    }
    const exportEntry: AmuExportEntry = exportEntryRes.value;
    const decodedRes: LookupResult<{ mir: MirFunction; types: AmuTypeNode[] }> =
      readerResult.value.readIrBlockAt(exportEntry.irBlockOffset);
    if (!decodedRes.ok) {
      // A non-sentinel offset that fails to decode is genuine AMU
      // corruption (offset out of range, wrong section kind, or a
      // structurally invalid payload within THIS file's own section
      // table) — loud regardless of backedness.
      this.engine.emit(
        makeDiagnostic(
          "error",
          "E0902",
          `AMU IR block for DefId ${defId as number} unreadable at offset ` +
            `${exportEntry.irBlockOffset} (hash 0x${packageHash.toString(16)}): ` +
            `offset out of range, wrong section kind, or structurally invalid payload — ` +
            `corrupt AMU`,
          SYNTHETIC_SPAN,
          ownerModule,
        ),
      );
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
      closureSites: closureSitesFromAmuRecords(mir.closures ?? []),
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
   * Whether `defId` is a top-level `const` or `static` item primed from a
   * dependency AMU (no AST declaration exists for it in this session).
   *
   * Such an item is evaluated by `ctfe_eval` from its Section 5 initializer
   * IR block (Master Plan §18.2), not from a source declaration.
   *
   * @param defId - The DefId to classify.
   * @returns `true` when the DefId is an AMU-backed const/static item.
   */
  private isAmuBackedConstStatic(defId: DefId): boolean {
    if (!this.amuBackedDefIdPackageHash.has(defId)) {
      return false;
    }
    const kind: SymbolEntry["kind"] | undefined = this.defTable.lookup(defId)?.kind;
    return kind === "constant" || kind === "static";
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
    genericParamIds?: ReadonlySet<number>,
  ): AmuTypeNode {
    const nest = (tid: TypeId): AmuTypeNode =>
      this.typeReprToAmuTypeNode(interner.resolve(tid), interner, mapDef, genericParamIds);
    // A generic parameter may surface as a nominal `Opaque` repr (e.g. an
    // associated type like `Iterator::Item` used in a parameter position).
    // Encode it as a `TypeVar` node so the reading compiler unifies it
    // with the contract's `genericParams` via `typeVarRemap` — the
    // semantically correct identity for a parameter, not a nominal one.
    // (Checked inline in each nominal case below.)
    switch (repr.kind) {
      case "Primitive":
        return { kind: "Primitive", prim: repr.prim };
      case "Struct": {
        if (genericParamIds !== undefined && genericParamIds.has(repr.defId)) {
          return { kind: "TypeVar", id: repr.defId, name: this.defName(repr.defId) };
        }
        return {
          kind: "Struct",
          defId: mapDef(repr.defId),
          name: this.defName(repr.defId),
          args: repr.args.map((a) => nest(a)),
        };
      }
      case "Enum": {
        if (genericParamIds !== undefined && genericParamIds.has(repr.defId)) {
          return { kind: "TypeVar", id: repr.defId, name: this.defName(repr.defId) };
        }
        return {
          kind: "Enum",
          defId: mapDef(repr.defId),
          name: this.defName(repr.defId),
          args: repr.args.map((a) => nest(a)),
        };
      }
      case "Union": {
        if (genericParamIds !== undefined && genericParamIds.has(repr.defId)) {
          return { kind: "TypeVar", id: repr.defId, name: this.defName(repr.defId) };
        }
        return {
          kind: "Union",
          defId: mapDef(repr.defId),
          name: this.defName(repr.defId),
          args: repr.args.map((a) => nest(a)),
        };
      }
      case "Opaque": {
        if (genericParamIds !== undefined && genericParamIds.has(repr.defId)) {
          return { kind: "TypeVar", id: repr.defId, name: this.defName(repr.defId) };
        }
        return {
          kind: "Opaque",
          defId: mapDef(repr.defId),
          name: this.defName(repr.defId),
          args: repr.args.map((a) => nest(a)),
        };
      }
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
          // Method-level generic parameters are attached by the caller
          // (signatureToAmuContract) when the Fn encodes an interface
          // method — the bare Fn TypeRepr does not carry them. Default
          // is the empty list; the writer-side containment audit below
          // fails the compile loudly if a Fn body then references a
          // TypeVar outside the contract's reach.
          genericParams: [],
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
          // Scope note: the §14.3 AmuTypeNode schema
          // has no assocBounds field, so the remap cannot carry bounds it
          // never decoded; bounded existentials are an in-session type-
          // system quantity (the §14.3.2 canonical-type-text fingerprint
          // DOES include bounds, so signature hashes stay bound-sensitive).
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
   * This is the **legacy fallback** for AMU contracts that predate
   * Canonical-ID nominal references. Identity-based resolution
   * (`resolveCanonicalIdToSession`) always runs first. Because a
   * name-only match can be ambiguous when multiple packages export the
   * same name (e.g. two packages each exporting `struct Target`), an
   * ambiguous lookup is a hard, loud failure — it must never silently
   * bind the first match, which would corrupt cross-package types.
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
    const kindMatches: DefId[] = [];
    const anyMatches: DefId[] = [];
    for (const e of this.defTable.allEntries) {
      if (e.name !== name) {
        continue;
      }
      if (kinds.includes(e.kind)) {
        kindMatches.push(e.defId);
      } else {
        anyMatches.push(e.defId);
      }
    }
    const candidates: readonly DefId[] = kindMatches.length > 0 ? kindMatches : anyMatches;
    if (candidates.length > 1) {
      // Ambiguous name-only remap: the contract lacks identity
      // information for this reference. Fail loudly — silently choosing
      // one candidate would bind the wrong declaration and corrupt
      // every downstream type that mentions it.
      this.engine.emit(
        makeDiagnostic(
          "fatal",
          "E0902",
          `AMU nominal reference "${name}" (stored DefId ${storedId}) is ambiguous: ` +
            `${candidates.length} live declarations share the name ` +
            `(DefIds ${candidates
              .slice(0, 8)
              .map((d) => String(d))
              .join(", ")}). ` +
            `The AMU predates Canonical-ID nominal references — clear the cache and rebuild.`,
          SYNTHETIC_SPAN,
          makeModuleId(0),
        ),
      );
      return storedId as DefId;
    }
    if (candidates.length === 1) {
      return candidates[0]!;
    }
    return storedId as DefId;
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
    mapDef: (id: DefId) => DefId = (d: DefId): DefId => d,
  ): AmuSignatureContract {
    // This signature's own generic parameters: nominal-looking reprs that
    // reference them encode as TypeVar nodes (see typeReprToAmuTypeNode).
    const genericParamIds: ReadonlySet<number> = new Set<number>(
      sig.genericParams.map((g) => g as number),
    );
    const layout: AmuSigLayout | null =
      sig.layout === null
        ? null
        : {
            size: sig.layout.size,
            align: sig.layout.align,
            reprKind: sig.layout.repr.kind,
            alignN: sig.layout.repr.kind === "Align" ? sig.layout.repr.n : 0,
          };
    // Where clauses are encoded from the RESOLVED form captured at
    // signature-resolution time (type positions resolved in the
    // declaring scope, generic parameters bound). Resolving the raw AST
    // here instead — outside the declaration's scope — cannot recover
    // the generic-parameter identity and degrades to first-name-match
    // over the whole DefTable, which is ambiguous and silently wrong.
    // A source-resolved signature with type-carrying clauses but no
    // resolved form is a resolution-contract violation: fail loudly.
    const whereClauses: AmuWhereClause[] = [];
    if (sig.resolvedWhereClauses !== undefined) {
      for (const rc of sig.resolvedWhereClauses) {
        const encoded: AmuWhereClause | null = this.resolvedWhereClauseToAmu(
          rc,
          mapDef,
          genericParamIds,
        );
        if (encoded !== null) {
          whereClauses.push(encoded);
        }
      }
    } else {
      for (const wc of sig.whereClauses) {
        if (wc.kind === "Bound" || wc.kind === "Equality") {
          this.engine.emit(
            makeDiagnostic(
              "fatal",
              "E0902",
              `AMU contract "${name}" (${kind}): where clause of kind ${wc.kind} has no ` +
                `scope-resolved form — it cannot be encoded with portable type identity ` +
                `(the signature must be resolved from source, not synthesized)`,
              SYNTHETIC_SPAN,
              makeModuleId(0),
            ),
          );
          continue;
        }
        const encoded: AmuWhereClause | null = this.whereClauseToAmu(wc);
        if (encoded !== null) {
          whereClauses.push(encoded);
        }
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
    let contract: AmuSignatureContract = {
      defId: sig.defId,
      itemKind: kind,
      signatureKind: sig.kind,
      name,
      selfType: this.typeReprToAmuTypeNode(sig.selfType, this.interner, mapDef, genericParamIds),
      fields: sig.fields.map((f) => ({
        name: f.name,
        ty: this.typeReprToAmuTypeNode(f.ty, this.interner, mapDef, genericParamIds),
        offset: f.offset,
        hasDefault: f.hasDefault,
        isPublic: f.isPublic,
      })),
      params: sig.params.map((p) => ({
        name: p.name,
        ty: this.typeReprToAmuTypeNode(p.ty, this.interner, mapDef, genericParamIds),
        hasDefault: p.hasDefault,
      })),
      returnType:
        sig.returnType === null
          ? null
          : this.typeReprToAmuTypeNode(sig.returnType, this.interner, mapDef, genericParamIds),
      raises: sig.raises.map((r) =>
        this.typeReprToAmuTypeNode(r, this.interner, mapDef, genericParamIds),
      ),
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
    // Interface contracts: attach each method's own generic parameters to
    // its Fn-typed field so a reading compiler can resolve the method's
    // TypeVar references by identity (AMU format v3). The method-level
    // parameters are derived structurally from the resolved field type —
    // the TypeVars reachable from the method's signature that are not the
    // interface's own parameters (Spec §6.10 permits methods to declare
    // additional params). This is the exact dual of the reader-side
    // derivation and never re-walks the interface AST with an incomplete
    // method scope.
    if (kind === "interface") {
      const ifaceParamIds: ReadonlySet<number> = new Set<number>(
        sig.genericParams.map((g) => g as number),
      );
      const withMethodParams: AmuSigField[] = contract.fields.map((field, fi) => {
        const sigField: FieldInfo | undefined = sig.fields[fi];
        if (sigField === undefined || sigField.ty.kind !== "Fn" || field.ty.kind !== "Fn") {
          return field;
        }
        const methodLevelIds: number[] = [];
        const seenIds: Set<number> = new Set<number>();
        const collect = (tid: TypeId): void => {
          const repr: TypeRepr = this.interner.resolve(tid);
          switch (repr.kind) {
            case "TypeVar":
              if (!seenIds.has(repr.id)) {
                seenIds.add(repr.id);
                if (!ifaceParamIds.has(repr.id)) {
                  methodLevelIds.push(repr.id);
                }
              }
              break;
            case "Struct":
            case "Enum":
            case "Union":
            case "Opaque":
            case "EnumVariant":
              for (const a of repr.args) collect(a);
              break;
            case "Ref":
            case "Ptr":
            case "MutBypass":
            case "Maybe":
              collect(repr.inner);
              break;
            case "Tuple":
              for (const e of repr.elems) collect(e);
              break;
            case "Array":
            case "Span":
              collect(repr.elem);
              break;
            case "Fn":
              for (const p of repr.params) collect(p);
              collect(repr.ret);
              for (const r of repr.raises) collect(r);
              break;
            case "Sum":
              for (const a of repr.arms) collect(a);
              break;
            case "Task":
              collect(repr.result);
              break;
            case "Any":
              for (const i of repr.interfaces) {
                for (const a of i.args) collect(a);
              }
              break;
            case "StructRecord":
              for (const [, fty] of repr.fields) collect(fty);
              break;
            case "Primitive":
            case "Never":
            case "Void":
            case "Error":
              break;
          }
        };
        for (const p of sigField.ty.params) collect(p);
        collect(sigField.ty.ret);
        for (const r of sigField.ty.raises) collect(r);
        return {
          ...field,
          ty: {
            ...field.ty,
            genericParams: methodLevelIds.map((id) => ({
              id,
              name: this.defName(id as DefId),
            })),
          },
        };
      });
      contract = { ...contract, fields: withMethodParams };
    }
    // Fail-closed containment invariant: every TypeVar reachable from this
    // contract must resolve through the contract's own genericParams or a
    // Fn field's method-level genericParams. An unresolvable TypeVar would
    // force the reading compiler into name matching — which is ambiguous
    // for common parameter names (e.g. "T") and silently corrupts types.
    {
      const gpIds: Set<number> = new Set(contract.genericParams.map((g) => g.id));
      const tvIds: Set<number> = new Set();
      const walk = (n: AmuTypeNode): void => {
        switch (n.kind) {
          case "TypeVar":
            tvIds.add(n.id);
            break;
          case "Struct":
          case "Enum":
          case "Union":
          case "Opaque":
          case "EnumVariant":
            for (const a of n.args) walk(a);
            break;
          case "Ref":
          case "Ptr":
          case "MutBypass":
          case "Maybe":
            walk(n.inner);
            break;
          case "Tuple":
            for (const e of n.elems) walk(e);
            break;
          case "Task":
            walk(n.result);
            break;
          case "Span":
          case "Array":
            walk(n.elem);
            break;
          case "Fn":
            for (const p of n.params) walk(p);
            walk(n.ret);
            for (const r of n.raises) walk(r);
            for (const gp of n.genericParams) {
              // Fn-level parameters are part of the contract's resolvable
              // identity space (matched blob-locally by the reader).
              gpIds.add(gp.id);
            }
            break;
          case "Sum":
            for (const a of n.arms) walk(a);
            break;
          case "Any":
            for (const i of n.interfaces) for (const a of i.args) walk(a);
            break;
          case "StructRecord":
            for (const f of n.fields) walk(f.ty);
            break;
          case "Primitive":
          case "Never":
          case "Void":
          case "Error":
            break;
        }
      };
      walk(contract.selfType);
      for (const f of contract.fields) walk(f.ty);
      for (const p of contract.params) walk(p.ty);
      if (contract.returnType !== null) {
        walk(contract.returnType);
      }
      for (const r of contract.raises) walk(r);
      for (const wc of contract.whereClauses) {
        if (wc.kind === "ReturnDepends") {
          continue;
        }
        walk(wc.lhs);
        walk(wc.rhs);
      }
      for (const id of tvIds) {
        if (!gpIds.has(id)) {
          const entry: SymbolEntry | undefined = this.defTable.lookup(id as DefId);
          // Fail the compile loudly: an escaping TypeVar would decode as an
          // ambiguous name reference in the reading compiler.
          this.engine.emit(
            makeDiagnostic(
              "fatal",
              "E0902",
              `AMU contract "${name}" (${kind}) references TypeVar id=${id} ` +
                `(${entry ? `${entry.kind} "${entry.name}"` : "no DefTable entry"}) that is not ` +
                `covered by the contract's generic parameters or any method-level Fn parameter — ` +
                `the reference could not be encoded with portable identity`,
              SYNTHETIC_SPAN,
              makeModuleId(0),
            ),
          );
        }
      }
    }
    return contract;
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
   * The tag means "importable as a module-namespace name from another
   * package": only a declaration whose own §6.1 tier is `pub` qualifies.
   * Non-`pub` helpers still receive Section 3 records solely for
   * Local-Space Canonical ID addressing.
   *
   * - Extend/conform static+instance methods (dotted `Type.method`
   *   exports): the tier is the METHOD declaration's own `pub` modifier
   *   for extend methods — they are reachable only via the owner type,
   *   never as a module-namespace name. Conform methods implement
   *   interface members; their reachability is governed by the interface
   *   (which is gated separately), so they are recorded importable.
   * - Top-level module-namespace declarations: the tier is the
   *   declaration's own §6.1 visibility; `pub(...)` and unmodified
   *   declarations are NOT importable cross-package.
   * - Everything else (nested/local helpers, macro internals):
   *   `non_importable`.
   *
   * A missing declaration AST fails closed (`non_importable`).
   *
   * @param defId - Item DefId.
   * @returns Visibility tag.
   */
  private classifyAmuVisibility(defId: DefId): AmuVisibility {
    const entry = this.defTable.lookup(defId);
    if (entry === undefined) {
      return "non_importable";
    }
    // Extend-block methods carry their FunDecl on the resolved surface.
    const methodDecl: FunDecl | null = this.lookupExtendMethodDeclForAmu(defId);
    if (methodDecl !== null) {
      return declVisibilityTierOf(methodDecl.modifiers) === "public" ? "public" : "non_importable";
    }
    // Interface members (dotted "Display.fmt" exports): the method DefId's
    // parent is the INTERFACE (the source-path identity invariant), so its
    // reachability is governed by the interface — which the consuming gate
    // checks separately — never by a module-namespace import.
    if (entry.parentModule !== null) {
      const parentEntry = this.defTable.lookup(entry.parentModule);
      if (parentEntry !== undefined && parentEntry.kind === "interface") {
        return "public";
      }
    }
    // Conform methods implement interface members — reachability follows
    // the interface, never a module-namespace import.
    for (const resolved of this.resolvedModules.values()) {
      if (resolved.conformanceMethodDefIds.has(defId)) {
        return "public";
      }
    }
    // Top-level package exports: public only when the declaration itself
    // is `pub`; `pub(...)` is package-scoped and private is module-scoped
    // (Spec §6.1) — neither is importable from ANOTHER package, and AMU
    // consumers are always other packages.
    let isTopLevel = false;
    for (const resolved of this.resolvedModules.values()) {
      if (resolved.topLevelDefIds.includes(defId)) {
        isTopLevel = true;
        break;
      }
    }
    if (!isTopLevel) {
      return "non_importable";
    }
    const decl = this.lookupDeclByDefId(defId);
    if (decl === undefined) {
      // Fail closed: a top-level def with no declaration AST must not be
      // recorded importable.
      return "non_importable";
    }
    if (!("modifiers" in decl) || !Array.isArray(decl.modifiers)) {
      return "non_importable";
    }
    const tier: DeclVisibilityTier = declVisibilityTierOf(decl.modifiers);
    if (tier === "public") {
      return "public";
    }
    // `pub(...)` keeps its distinct tier on the wire (v8) so a warm
    // consumer's refusal diagnostic names `pub(package)` exactly like the
    // cold path; it is still NOT importable cross-package.
    return tier === "package" ? "package" : "non_importable";
  }

  /**
   * Find the FunDecl of an extend-block static/instance method by DefId
   * across all resolved surfaces (visibility classification).
   *
   * @param defId - Candidate method DefId.
   * @returns The FunDecl, or `null` when the DefId is not an extend method.
   */
  private lookupExtendMethodDeclForAmu(defId: DefId): FunDecl | null {
    for (const resolved of this.resolvedModules.values()) {
      const staticDecl: FunDecl | undefined = resolved.extendStaticMethodDecls.get(defId);
      if (staticDecl !== undefined) {
        return staticDecl;
      }
      const instanceDecl: FunDecl | undefined = resolved.extendInstanceMethodDecls.get(defId);
      if (instanceDecl !== undefined) {
        return instanceDecl;
      }
    }
    const missing: FunDecl | null = null;
    return missing;
  }

  /**
   * Live DefId for an encoded generic parameter inside one package.
   *
   * The same encoded id always returns the same DefId so a nominal type
   * and an extend method that inherited that parameter stay one TypeVar
   * (Spec §6.10). A null package hash has no stable id space and allocates
   * a fresh parameter.
   *
   * @param packageHash - Package identity hash, or `null`.
   * @param encodedId   - Generic-parameter id stored in the AMU.
   * @param name        - Source name of the parameter.
   * @param owner       - DefId that owns the parameter if it is allocated now.
   * @returns The live generic-parameter DefId.
   */
  private liveAmuGenericParam(
    packageHash: bigint | null,
    encodedId: number,
    name: string,
    owner: DefId,
  ): DefId {
    if (packageHash === null) {
      return this.defTable.allocDefId("genericParam", name, SYNTHETIC_SPAN, owner);
    }
    const key: string = `${packageHash.toString()}:${String(encodedId)}`;
    const existing: DefId | undefined = this.amuGenericParamByPackage.get(key);
    if (existing !== undefined) {
      return existing;
    }
    const fresh: DefId = this.defTable.allocDefId("genericParam", name, SYNTHETIC_SPAN, owner);
    this.amuGenericParamByPackage.set(key, fresh);
    return fresh;
  }

  /**
   * Reconstruct a {@link Signature} from an AMU contract for intercept priming.
   *
   * Nominal type references inside the contract are resolved by
   * **identity** (partitioned Canonical IDs via
   * {@link resolveCanonicalIdToSession}) — never by name matching —
   * whenever the caller can supply the owning AMU reader and package
   * hash. Contracts written before canonicalization carry raw session
   * DefIds; those fall back to `remapNominalDefId`, which now fails
   * loudly on ambiguous names.
   *
   * @param contract  - The decoded AMU signature contract.
   * @param liveDefId - The live DefId being demanded (not the encode-time id).
   * @param reader - AMU reader owning the Local/Foreign tables (identity
   *   resolution; `null` keeps the legacy name-based path).
   * @param packageHash - Identity hash of `reader`'s package.
   * @param selfLocalCanonicalId - Local Canonical ID of `liveDefId` (self-reference support).
   * @returns The compiler signature.
   */
  private amuContractToSignature(
    contract: AmuSignatureContract,
    liveDefId: DefId,
    reader: AmuReader | null = null,
    packageHash: bigint | null = null,
    selfLocalCanonicalId: number | null = null,
  ): Signature {
    const resolveCanon =
      reader === null || packageHash === null
        ? (d: DefId): DefId => d
        : (d: DefId): DefId =>
            this.resolveCanonicalIdToSession(
              d,
              reader,
              liveDefId,
              packageHash,
              selfLocalCanonicalId,
            );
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
      const fresh: DefId = this.liveAmuGenericParam(packageHash, g.id, g.name, liveDefId);
      typeVarRemap.set(g.id, fresh);
      genericParams.push(fresh);
    }
    // Interface contracts: method-level generic parameters travel on each
    // Fn-typed field (AMU format v3). Seed their identity entries before
    // decoding so a method's TypeVar references resolve to fresh parameter
    // DefIds — never to ambiguous name matching.
    if (contract.signatureKind === "interface") {
      for (const field of contract.fields) {
        if (field.ty.kind !== "Fn") {
          continue;
        }
        for (const gp of field.ty.genericParams) {
          const fresh: DefId = this.liveAmuGenericParam(packageHash, gp.id, gp.name, liveDefId);
          typeVarRemap.set(gp.id, fresh);
        }
      }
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
      selfType: this.amuTypeNodeToTypeReprCanonical(
        contract.selfType,
        this.interner,
        typeVarRemap,
        resolveCanon,
      ),
      fields: contract.fields.map((f) => ({
        name: f.name,
        ty: this.amuTypeNodeToTypeReprCanonical(f.ty, this.interner, typeVarRemap, resolveCanon),
        offset: f.offset,
        span: SYNTHETIC_SPAN,
        hasDefault: f.hasDefault,
        isPublic: f.isPublic,
      })),
      params: contract.params.map((p) => ({
        name: p.name,
        ty: this.amuTypeNodeToTypeReprCanonical(p.ty, this.interner, typeVarRemap, resolveCanon),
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
          : this.amuTypeNodeToTypeReprCanonical(
              contract.returnType,
              this.interner,
              typeVarRemap,
              resolveCanon,
            ),
      raises: contract.raises.map((r) =>
        this.amuTypeNodeToTypeReprCanonical(r, this.interner, typeVarRemap, resolveCanon),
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
          for (const a of i.args) {
            this.collectForeignDefIdsFromType(this.interner.resolve(a), note);
          }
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
          // Package-qualified free function (`core::open`). The
          // §6.1 gate applies to qualified FREE-function calls exactly as
          // to imports; the consumer is the module currently compiling
          // (derivable from the checker's current declaration).
          const fnRes: CrossModuleResolution | null = (
            this.crossResolver ?? this.makeCrossResolver()
          )(packageName, methodName, "value");
          if (fnRes === null) {
            return notFound<DefId>();
          }
          if (
            !this.enforceFirewall(
              fnRes,
              this.currentConsumerNamespace(),
              packageName,
              methodName,
              SYNTHETIC_SPAN,
            )
          ) {
            return notFound<DefId>();
          }
          return ok<DefId, NotFound>(fnRes.defId);
        }
        const typeRes: CrossModuleResolution | null = (
          this.crossResolver ?? this.makeCrossResolver()
        )(packageName, typeName, "type");
        if (typeRes === null) {
          return notFound<DefId>();
        }
        // The owner type itself must be visible to this
        // consumer before any of its methods can be referenced.
        if (
          !this.enforceFirewall(
            typeRes,
            this.currentConsumerNamespace(),
            packageName,
            typeName,
            SYNTHETIC_SPAN,
          )
        ) {
          return notFound<DefId>();
        }
        const typeDefId: DefId = typeRes.defId;
        const lookupKey: string = `${typeDefId as number}::${methodName}`;
        for (const [, resolved] of this.resolvedModules) {
          const staticMethodDefId: DefId | undefined = resolved.extendStaticMethods.get(lookupKey);
          if (staticMethodDefId !== undefined) {
            if (!this.methodVisibleToCurrentConsumer(staticMethodDefId, packageName, methodName)) {
              return notFound<DefId>();
            }
            return ok<DefId, NotFound>(staticMethodDefId);
          }
          // Instance/conform methods on the type (e.g. U32::fmt via Display).
          const instanceMethodDefId: DefId | undefined =
            resolved.extendInstanceMethods.get(lookupKey);
          if (instanceMethodDefId !== undefined) {
            if (
              !this.methodVisibleToCurrentConsumer(instanceMethodDefId, packageName, methodName)
            ) {
              return notFound<DefId>();
            }
            return ok<DefId, NotFound>(instanceMethodDefId);
          }
        }
        // Interface type: bind the interface method DefId so MIR Call sites
        // such as `std::Display::fmt(...)` never lower to Const(Null).
        // Interface members' reachability follows the (already-gated)
        // interface — no per-method tier applies.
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
   * The FULL namespace of the module whose declaration is currently being
   * resolved/typechecked (Namespace Firewall consumer identity), or the
   * empty string when no declaration context is active. Derived from the
   * SignatureChecker's current declaration DefId; the empty string makes
   * the gate fail closed for non-public tiers (no package/module matches).
   *
   * @returns The consumer namespace, or `""` when unknown.
   */
  private currentConsumerNamespace(): string {
    if (this.checker === null) {
      return "";
    }
    const cur: DefId | null = this.checker.currentDefId;
    if (cur === null) {
      return "";
    }
    const moduleId: ModuleId | undefined = this.defIdToModuleId.get(cur);
    if (moduleId === undefined) {
      return "";
    }
    const modEntry = this.workspace.getModule(moduleId);
    return modEntry !== undefined ? modEntry.namespace : "";
  }

  /**
   * §6.1 visibility of a method under qualified `pkg.Type.method(...)`
   * call resolution. Extend methods carry their FunDecl on a
   * resolved surface (source) or a decoded AMU tier (primed); methods
   * with NO determinable tier (interface/conform members resolved via
   * these tables) are governed by their owner type/interface — which the
   * caller has already gated — and are permitted.
   *
   * @param methodDefId - The method DefId.
   * @param packageName - Package the call path named.
   * @param methodName  - Method name (for the diagnostic).
   * @returns `true` when the reference is permitted.
   */
  private methodVisibleToCurrentConsumer(
    methodDefId: DefId,
    packageName: string,
    methodName: string,
  ): boolean {
    let tier: DeclVisibilityTier | null = null;
    for (const resolved of this.resolvedModules.values()) {
      const staticDecl: FunDecl | undefined = resolved.extendStaticMethodDecls.get(methodDefId);
      if (staticDecl !== undefined) {
        tier = declVisibilityTierOf(staticDecl.modifiers);
        break;
      }
      const instanceDecl: FunDecl | undefined = resolved.extendInstanceMethodDecls.get(methodDefId);
      if (instanceDecl !== undefined) {
        tier = declVisibilityTierOf(instanceDecl.modifiers);
        break;
      }
    }
    if (tier === null) {
      const primed: DeclVisibilityTier | undefined = this.amuPrimedExportTiers.get(methodDefId);
      if (primed !== undefined) {
        tier = primed;
      }
    }
    if (tier === null || tier === "public") {
      // Interface/conform members (no decl, no primed row) follow the
      // already-gated owner; `pub` methods are globally visible.
      return true;
    }
    const consumerNamespace: string = this.currentConsumerNamespace();
    const consumerPackage: string = consumerNamespace.split(".")[0] ?? consumerNamespace;
    const ownerModuleId: ModuleId | undefined = this.defIdToModuleId.get(methodDefId);
    const ownerNs: string =
      ownerModuleId !== undefined
        ? (this.workspace.getModule(ownerModuleId)?.namespace ?? packageName)
        : packageName;
    if (tier === "package" && consumerPackage === (ownerNs.split(".")[0] ?? ownerNs)) {
      return true;
    }
    if (tier === "private" && consumerNamespace === ownerNs) {
      return true;
    }
    const reason: string =
      tier === "package"
        ? `it is pub(package)-scoped to package "${ownerNs.split(".")[0] ?? ownerNs}" and not visible outside it`
        : `it is private to module "${ownerNs}"`;
    this.engine.emit(
      makeDiagnostic(
        "error",
        E0313_NON_PUB_IMPORT,
        `Cannot reference "${methodName}" from package "${packageName}": ${reason} (Spec §6.1)`,
        SYNTHETIC_SPAN,
        makeModuleId(0),
      ),
    );
    return false;
  }

  /**
   * Resolve a declaration's DefId through the namespace the declaration
   * actually binds into.
   *
   * A bare name-first lookup (the previous behavior at every Fun call
   * site) consulted the type namespace first, so when a legal same-named
   * type coexists with the function (Spec §4.6: a name may exist in
   * multiple namespaces simultaneously), the type's DefId hijacked the
   * Fun's identity: `mir_of_module` demanded the STRUCT's body (E0001
   * "no FunDecl registered") and the function itself was never lowered.
   * `resolveDeclBindingDefId` carries the canonical precedence (Fun →
   * value, `meta fun` → macro, Const/Static → value, nominal types →
   * type).
   *
   * @param resolved - The resolved module (for scope lookups).
   * @param decl     - The declaration whose DefId is being resolved.
   * @param name     - The declaration's source name.
   * @returns The declaration's DefId, or `null` when unbound.
   */
  private lookupDefIdForDecl(resolved: ResolvedModule, decl: Decl, name: string): DefId | null {
    const typeBinding = resolved.moduleScope.lookupLocal("type", name);
    const valueBinding = resolved.moduleScope.lookupLocal("value", name);
    const macroBinding = resolved.moduleScope.lookupLocal("macro", name);
    const defIdRes: LookupResult<DefId> = resolveDeclBindingDefId(
      decl,
      typeBinding,
      valueBinding,
      macroBinding,
    );
    return defIdRes.ok ? defIdRes.value : null;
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
   * Remap every TypeId in a closure record, including its body and nested sites.
   *
   * @param record - Closure record.
   * @param mapId - TypeId mapper (session→portable index, or portable index→session).
   * @param mapDef - DefId mapper.
   * @param readStrByIndex - String-pool reader used while remapping the body.
   * @param decodeStr - Whether Str constants are pool indices to decode.
   * @param stringPool - Pool used when encoding Str constants.
   * @returns The remapped record.
   */
  private remapClosureRecord(
    record: AmuClosureRecord,
    mapId: (tid: TypeId) => TypeId,
    mapDef: (id: DefId) => DefId,
    readStrByIndex: (index: number) => string | null,
    decodeStr: boolean,
    stringPool: readonly string[],
  ): AmuClosureRecord {
    return {
      closureIndex: record.closureIndex,
      closureLocalId: record.closureLocalId,
      moveCapture: record.moveCapture,
      paramTypeIds: record.paramTypeIds.map((tid: number): number => mapId(makeTypeId(tid))),
      returnTypeId: mapId(makeTypeId(record.returnTypeId)),
      raisesTypeIds: record.raisesTypeIds.map((tid: number): number => mapId(makeTypeId(tid))),
      captures: record.captures.map((cap) => ({
        ...cap,
        typeId: mapId(makeTypeId(cap.typeId)),
      })),
      body: this.remapMirBodyTypesPortable(
        record.body,
        mapId,
        mapDef,
        readStrByIndex,
        decodeStr,
        stringPool,
      ),
      nested: record.nested.map((nested: AmuClosureRecord): AmuClosureRecord =>
        this.remapClosureRecord(nested, mapId, mapDef, readStrByIndex, decodeStr, stringPool),
      ),
    };
  }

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
    const mapStr = (idx: number): string | null =>
      idx >= 0 && idx < stringPool.length ? (stringPool[idx] as string) : null;
    const body: MirBody | null =
      fn.body === null
        ? null
        : this.remapMirBodyTypesPortable(
            fn.body,
            internPortable,
            mapDefAndStr,
            mapStr,
            false,
            stringPool,
          );
    const closures: AmuClosureRecord[] | undefined =
      fn.closures === undefined
        ? undefined
        : fn.closures.map((record: AmuClosureRecord): AmuClosureRecord =>
            this.remapClosureRecord(
              record,
              internPortable,
              mapDefAndStr,
              mapStr,
              false,
              stringPool,
            ),
          );
    return {
      fn: {
        defId: portableDefId,
        signatureType,
        body,
        ...(closures !== undefined ? { closures } : {}),
      },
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
          if (gpEntry !== undefined && !gpsByName.has(gpEntry.name)) {
            gpsByName.set(gpEntry.name, gp);
          }
        }
      }
      const collectTypeVars = (node: AmuTypeNode): void => {
        if (node.kind === "TypeVar") {
          // Prefer the package-scoped identity allocated with the
          // signature contracts. Name matching is only the fallback,
          // and a function parameter wins over an extended type's
          // same-named parameter: monomorphization substitutes the
          // function's genericParams.
          if (packageHash !== null) {
            const shared: DefId | undefined = this.amuGenericParamByPackage.get(
              `${packageHash.toString()}:${String(node.id)}`,
            );
            if (shared !== undefined) {
              typeVarRemap.set(node.id, shared);
              return;
            }
          }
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
    const closures: AmuClosureRecord[] | undefined =
      mir.closures === undefined
        ? undefined
        : mir.closures.map((record: AmuClosureRecord): AmuClosureRecord =>
            this.remapClosureRecord(record, mapId, mapDef, readStrByIndex, true, []),
          );
    return {
      defId: liveDefId,
      signatureType: mapId(mir.signatureType),
      body,
      ...(closures !== undefined ? { closures } : {}),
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
      // Unknown intrinsic: hard fail closed (Phase 7 item 9) — LOUD, never a
      // silent return of the poison id.
      this.engine.emit(
        makeDiagnostic(
          "error",
          "E0902",
          `AMU Intrinsic Canonical ID 0x${raw.toString(16)}: unknown intrinsic payload ${payload} (Phase 7 item 9)`,
          SYNTHETIC_SPAN,
          makeModuleId(0),
        ),
      );
      return canon;
    }
    if (isLocalCanonicalId(raw)) {
      if (reader === null || packageHash === null) {
        this.engine.emit(
          makeDiagnostic(
            "error",
            "E0902",
            `AMU Local Canonical ID 0x${raw.toString(16)} cannot be resolved: no AMU reader/package hash context supplied [${new Error().stack?.split("\n").slice(1, 5).join(" | ")}]`,
            SYNTHETIC_SPAN,
            makeModuleId(0),
          ),
        );
        return canon;
      }
      const idx: number = canonicalPayload(raw);
      // Master Plan §18.4: zero-allocation production
      // path. Read the single Section 3 entry by index instead of
      // materializing `readExports()`.
      const exportEntryRes: LookupResult<AmuExportEntry> = reader.readExportAt(idx);
      if (!exportEntryRes.ok) {
        this.engine.emit(
          makeDiagnostic(
            "error",
            "E0902",
            `AMU Local Canonical ID 0x${raw.toString(16)}: Section 3 index ${idx} is missing (exportCount=${reader.exportCount})`,
            SYNTHETIC_SPAN,
            makeModuleId(0),
          ),
        );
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
        this.engine.emit(
          makeDiagnostic(
            "error",
            "E0902",
            `AMU Local Canonical ID 0x${raw.toString(16)}: Section 3 index ${idx} is malformed`,
            SYNTHETIC_SPAN,
            makeModuleId(0),
          ),
        );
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
    // Non-partitioned IDs are not valid portable Canonical IDs — LOUD,
    // never a silent return of the poison id (Phase 7 item 9).
    this.engine.emit(
      makeDiagnostic(
        "error",
        "E0902",
        `AMU Canonical ID 0x${raw.toString(16)} is not a partitioned Local/Foreign/Intrinsic ID (Phase 7 item 9)`,
        SYNTHETIC_SPAN,
        makeModuleId(0),
      ),
    );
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
  /**
   * Encode a **scope-resolved** where clause into its AMU form. Type
   * positions are canonical {@link TypeId}s resolved in the declaring
   * scope, so they encode through {@link typeReprToAmuTypeNode} with the
   * contract's generic-parameter identity set — the generic parameters
   * become `TypeVar` nodes matched blob-locally by the reader.
   *
   * @param rc              - The resolved where-clause.
   * @param mapDef          - Session DefId → Canonical ID mapping.
   * @param genericParamIds - The contract's own generic parameter DefIds.
   * @returns The AMU clause, or `null` when the clause has no AMU encoding.
   */
  private resolvedWhereClauseToAmu(
    rc: ResolvedWhereClause,
    mapDef: (id: DefId) => DefId,
    genericParamIds: ReadonlySet<number>,
  ): AmuWhereClause | null {
    switch (rc.kind) {
      case "Bound":
        return {
          kind: "Bound",
          lhs: this.typeReprToAmuTypeNode(
            this.interner.resolve(rc.lhs),
            this.interner,
            mapDef,
            genericParamIds,
          ),
          rhs: this.typeReprToAmuTypeNode(
            this.interner.resolve(rc.rhs),
            this.interner,
            mapDef,
            genericParamIds,
          ),
        };
      case "Equality":
        return {
          kind: "Equality",
          lhs: this.typeReprToAmuTypeNode(
            this.interner.resolve(rc.lhs),
            this.interner,
            mapDef,
            genericParamIds,
          ),
          rhs: this.typeReprToAmuTypeNode(
            this.interner.resolve(rc.rhs),
            this.interner,
            mapDef,
            genericParamIds,
          ),
        };
      case "ReturnDepends":
        return { kind: "ReturnDepends", names: [...rc.names] };
    }
  }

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
          genericParams: [],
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
 * Clone one declaration (and the signature-level
 * containers the Phase 4 open-record desugar rewrites) into a
 * build-private object.
 *
 * The memoized `parse_file` result is shared by every consumer in the
 * process; §12.2.1's own contract is "never mutate the memoized
 * `parse_file` result". The previous array-only clone still shared every
 * DECL object, so the desugar's writes (`p.ty`, `generics.params`,
 * `whereClauses`) and any property stamp landed on the memoized AST and
 * leaked into `--emit ast-json` and any re-parse observer. The clone
 * covers exactly the containers those writes touch — function parameter
 * objects, generic-parameter arrays, and the nested Fun members of
 * Extern / Extend / Conform / Interface declarations — and stops there:
 * bodies are never rewritten, so they stay shared (the DefId identity
 * they need lives in the DefTable's WeakMap side table, not on the
 * nodes).
 *
 * @param decl - The declaration to clone.
 * @returns A build-private shallow clone with cloned signature containers.
 */
function cloneDeclForBuild(decl: Decl): Decl {
  const copy: Decl = { ...decl };
  if (copy.kind === "Fun") {
    const fun: FunDecl = copy;
    // The AST nodes declare these containers readonly; the Phase 4
    // desugar writes them through the same cast style, so the clone
    // replaces them the same way — on the private copy only.
    (fun as { params: FunDecl["params"] }).params = {
      ...fun.params,
      params: fun.params.params.map((p) => ({ ...p })),
    };
    if (fun.generics !== null) {
      (fun as { generics: FunDecl["generics"] }).generics = {
        ...fun.generics,
        params: [...fun.generics.params],
      };
    }
  } else if (copy.kind === "Extern") {
    (copy as unknown as { decls: Decl[] }).decls = copy.decls.map(cloneDeclForBuild);
  } else if (copy.kind === "Extend" || copy.kind === "Conform" || copy.kind === "Interface") {
    (copy as unknown as { members: readonly unknown[] }).members = copy.members.map((m) =>
      m.kind === "Fun" ? cloneDeclForBuild(m) : m,
    );
  }
  return copy;
}

/**
 * Clone a memoized parse result's raw modules into build-private objects
 * (see {@link cloneDeclForBuild} for the mutation-channel rationale).
 *
 * @param modules - The memoized `parse_file` value.
 * @returns Raw modules whose decl arrays AND decl objects are private.
 */
function cloneRawModulesForBuild(modules: readonly RawModule[]): RawModule[] {
  return modules.map((mod: RawModule): RawModule => ({
    ...mod,
    decls: mod.decls.map(cloneDeclForBuild),
  }));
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
function buildTargetType(decl: StructDecl | EnumDecl | UnionDecl | TypeAliasDecl): TypeNode {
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
 * Collect the `Decl` nodes carried by a {@link MetaValue}.
 *
 * Declaration handles (and handle lists) reference AST declarations that
 * were interned during expansion; `collectDecls` dereferences them via
 * the CTFE interpreter so the declarations can be spliced into the
 * enclosing module's binding structures.
 *
 * @param mv   - The meta value to collect from.
 * @param ctfe - The CTFE interpreter used to dereference AST handles.
 * @returns The collected declarations (empty for non-handle values).
 */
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
