/**
 * @file Monomorphizer.ts
 * @module asterc.phase9_mono.monomorphizer
 *
 * The Monomorphization query — Master Plan §15.4, Spec §11.4.
 *
 * ## Demand-Driven Query (§14.1, §14.2)
 *
 * For each generic function call site with a resolved witness, the query
 * engine demands `monomorphize(DefId, Substs)`:
 *  - Substitute all type parameters with their concrete `TypeId`s.
 *  - Substitute all const parameters.
 *  - Inline associated type projections.
 *  - Generate a mangled name (see §19, implemented in Phase 10).
 *
 * Memoization lives in the Driver query database for
 * `monomorphize(DefId, Substs)` (Master Plan §3.2.1 / §15.4). This
 * class performs substitution, AMU Section 5 intercept, and witness
 * stamping; it does not memoize instantiations in a private `Map`.
 *
 * ## Cache Key Interning (§3.2.1)
 *
 * Query keys are formatted as `"${DefId}:${typeId},..."` (plus const
 * and witness stamps) via {@link internMonomorphizePayload} so the
 * Driver registers cache hits for structurally identical `Substs`.
 *
 * ## AMU Intercept (§14.3.1)
 *
 * If the function being monomorphized resides in an external library,
 * `monomorphize` queries the `AmuReader` for the target's IR Block
 * Offset (Section 5) to deserialize the generic execution logic or
 * `@inline` functions directly into the local MIR graph. A non-sentinel
 * Section 5 offset is served from the reader without re-lowering source.
 *
 * ## Witness Stamping Integration (§11.4.4)
 *
 * Each monomorphized generic instantiation records the UUID of the
 * witness used (via the `WitnessStamper`). Two instantiations of the
 * same generic type with different witnesses are distinct types:
 * `HashMap<String, HashA>` ≠ `HashMap<String, HashB>`.
 *
 * ## Closures (§15.4 last paragraph)
 *
 * Each closure definition generates an anonymous struct type and a
 * monomorphized `call` function. The environment struct contains all
 * captured variables with their binding modes. Closure monomorphization
 * is exercised when the `Closure` expression appears inside a generic
 * function body; the closure's environment struct is substituted along
 * with the enclosing function's type parameters.
 */

import type { DefId, SymbolEntry } from "../common/Symbol";
import type { TypeId, TypeRepr, TypeInterner } from "../common/Types";
import { voidType } from "../common/Types";
import type {
  SignatureChecker,
  Signature,
  ResolvedWhereClause,
} from "../phase5_signature_type/SignatureCheck";
import type { WhereClause } from "../phase3_parser/AstNodes";
import type { BorrowChecker, MirOfResult } from "../phase8_borrow/BorrowChecker";
import type {
  MirFunction,
  MirBody,
  MirInstr,
  BasicBlock,
  BlockId,
  LocalDecl,
  Operand,
  Rvalue,
  Place,
  Projection,
  Constant,
} from "../mir/MirNodes";
import type {
  ClosureCaptureMetadata,
  ClosureSiteMetadata,
  AsyncBlockSiteMetadata,
} from "../phase8_borrow/CfgBuilder";
import { closureSitesFromAmuRecords } from "../phase8_borrow/CfgBuilder";
import type { ConformanceEnv, WitnessId } from "../phase4_resolve/ConformanceEnv";
import type {
  UsingConformDirective,
  CarriedWitnessExtraction,
} from "../phase4_resolve/UsingConformMasks";
import type { SourceSpan } from "../common/Span";
import { SYNTHETIC_SPAN } from "../common/Span";
import type { LswrResolver, LswrResolution, LswrQuery } from "./LswrResolver";
import type { WitnessStamper, StampedInstance } from "./WitnessStamper";
import { ERROR_WITNESS_STAMP, type WitnessStamp } from "./WitnessStamper";
import type { CacheManager } from "../driver/CacheManager";
import { internMonomorphizePayload, makeMonomorphizeKey } from "../driver/MonomorphizeKey";
import { AMU_IR_BLOCK_SENTINEL, type AmuExportEntry, type AmuTypeNode } from "../amu/AmuFormat";
import type { AmuReader } from "../amu/AmuReader";
import { ok, notFound, type Result, type NotFound, type LookupResult } from "../common/Result";
import type { AmuReaderLookupError } from "../driver/CacheManager";

/**
 * A type substitution: maps `TypeVar.id` (which is the generic param's
 * `DefId`) to the concrete `TypeId` that replaces it.
 */
export type TypeSubst = Map<number, TypeId>;

/**
 * A const substitution: maps a const generic param's `DefId` to the
 * compile-time constant value that replaces it.
 */
export type ConstSubst = Map<number, Constant>;

/**
 * A witness substitution: maps an interface's `DefId` to the resolved
 * `WitnessId` (when LSWR resolved a `(T, I)` query for the generic
 * instantiation).
 */
export type WitnessSubst = Map<number, WitnessId>;

/**
 * The combined substitution map for `monomorphize(DefId, Substs)`.
 */
export interface Substs {
  /** Type-parameter substitutions. */
  readonly types: TypeSubst;
  /** Const-parameter substitutions. */
  readonly consts: ConstSubst;
  /** Witness substitutions (one per interface bound on the generic). */
  readonly witnesses: WitnessSubst;
}

/**
 * An empty `Substs` (no substitutions). Returned when call-site
 * inference cannot bind type / const / witness arguments.
 */
export function emptySubsts(): Substs {
  return { types: new Map(), consts: new Map(), witnesses: new Map() };
}

/**
 * A deterministic cache key for `monomorphize(DefId, Substs)`.
 *
 * Per §3.2.1, the key is formatted as a deterministic string so that
 * Node.js correctly registers cache hits for array-based arguments.
 */
export type MonoKey = string & { readonly __brand: "MonoKey" };

/**
 * The result of a `monomorphize` query.
 */
export interface MonoResult {
  /** The source (generic) DefId that was monomorphized. */
  readonly sourceDefId: DefId;
  /** The substitution map applied. */
  readonly substs: Substs;
  /** The substituted (concrete) MIR. */
  readonly mir: MirFunction;
  /** The deterministic cache key. */
  readonly key: MonoKey;
  /** The witness stamp (if any interface conformance was bound). */
  readonly stamp: WitnessStamp | null;
  /** Whether the MIR was deserialized from an upstream AMU (§14.3.1). */
  readonly amuIntercepted: boolean;
  /** The number of control-flow blocks in the substituted MIR. */
  readonly blockCount: number;
  /** The number of instructions in the substituted MIR. */
  readonly instrCount: number;
  /** The number of nested generic call sites detected in the substituted MIR. */
  readonly nestedGenericCallCount: number;
  /**
   * Closure sites discovered during MIR construction (CfgBuilder).
   * TypeIds within each site's metadata are already substituted to
   * their concrete forms (matching the mono's substitution map).
   */
  readonly closureSites: readonly ClosureSiteMetadata[];
  /**
   * `async do` sites from the source MIR, with TypeIds substituted
   * to the instantiation's concrete types (Master Plan §17.13).
   */
  readonly asyncBlockSites: readonly AsyncBlockSiteMetadata[];
}

/**
 * A single detected generic call site (a `Call` instruction whose callee
 * has generic parameters).
 *
 * The `blockId` and `instrIdx` fields uniquely identify the exact `Call`
 * instruction within the caller's MIR body. This is critical for correctness:
 * a single caller may invoke the same generic callee with different type
 * arguments at multiple sites (e.g. `foo[i32]()` at one site and
 * `foo[String]()` at another). Without a per-call-site locator,
 * `inferSubstsFromCallSite` would bind every site's type arguments from the
 * first matching call, producing wrong specializations.
 */
export interface GenericCallSite {
  /** The DefId of the caller (the function containing the call site). */
  readonly callerDefId: DefId;
  /** The DefId of the callee (the generic function being called). */
  readonly calleeDefId: DefId;
  /** The callee's generic parameter DefIds (in declaration order). */
  readonly calleeGenericParams: readonly DefId[];
  /** The source span of the call site (synthetic if not recoverable). */
  readonly span: SourceSpan;
  /**
   * The {@link BlockId} of the control-flow block within the caller's MIR body
   * that contains this call site. Used together with {@link instrIdx} to
   * locate the exact `Call` instruction when inferring type arguments.
   */
  readonly blockId: BlockId;
  /**
   * The index of the `Call` instruction within its control-flow block's
   * `instructions` array. Used together with {@link blockId} to locate
   * the exact call site when inferring type arguments.
   */
  readonly instrIdx: number;
}

/**
 * The Phase 9 Monomorphizer. Implements substitution for the
 * demand-driven `monomorphize(DefId, Substs)` Driver query.
 *
 * Constructed once per compilation. Holds references to the
 * `BorrowChecker` (for source MIR), the `SignatureChecker` (for
 * resolving callee signatures), the `TypeInterner` (for type
 * substitution), the `LswrResolver` (for interface conformance
 * resolution), and the `WitnessStamper` (for stamping generic
 * instantiations). Instantiation memoization is the Driver's, not a
 * private map on this object.
 */
export class Monomorphizer {
  /** The type interner. */
  private readonly interner: TypeInterner;
  /** The signature checker. */
  private readonly signatureChecker: SignatureChecker;
  /** The borrow checker (for source MIR). */
  private readonly borrowChecker: BorrowChecker;
  /** The LSWR resolver (for interface conformance queries). */
  private readonly lswrResolver: LswrResolver;
  /** The witness stamper. */
  private readonly witnessStamper: WitnessStamper;
  /** The conformance environment (for enumerating witnesses). */
  private readonly conformanceEnv: ConformanceEnv;
  /**
   * Session index of specializations computed by {@link specialize}
   * (codegen / ir-json consumption). Not a memo table: lookup never
   * short-circuits {@link specialize}; the Driver query database is
   * the cache.
   */
  private readonly sessionResultsByKey: Map<string, MonoResult> = new Map();
  /** The accumulated generic-call-site records. */
  private readonly callSites: GenericCallSite[] = [];
  /** The accumulated monomorphization diagnostics. */
  private readonly diagnostics: MonoDiagnostic[] = [];
  /** Statistics: total number of AMU intercepts. */
  private amuInterceptCount: number;
  /**
   * Optional AMU cache for §14.3.1 monomorphize intercepts (set by the
   * orchestrator after construction).
   */
  private amuCache: CacheManager | null;
  /** The DefId of the specialization currently in flight. */
  private inFlightDefId: DefId | null;
  /**
   * Optional lookup: DefId → home package identity hash + whether the
   * DefId is AMU-backed (imported from the package's AMU Sec3, so the
   * reader/export MUST exist).
   */
  private packageHashForDef:
    ((defId: DefId) => { readonly hash: bigint; readonly amuBacked: boolean } | null) | null;
  /**
   * Optional loud-failure reporter for AMU intercept data faults,
   * wired by the orchestrator to the diagnostic engine. A
   * corrupt AMU must never silently fall through to source MIR.
   */
  private amuFailureReporter: ((defId: DefId, detail: string) => void) | null;
  /**
   * Optional remapper: portable AMU MIR + type table + Canonical IDs → session MIR.
   * Phase 7 item 5: no DefId-name tables; `reader` resolves Local/Foreign
   * Canonical IDs via Sec3 / Sec2b only.
   */
  private typeRemapper:
    | ((
        mir: MirFunction,
        types: readonly AmuTypeNode[],
        liveDefId: DefId,
        reader?: AmuReader | null,
      ) => MirFunction)
    | null;
  /**
   * Optional Sec3 export locator (qualified-name lookup; avoids unstable
   * live DefId → dependency Local Canonical ID via the AMU reader).
   */
  private exportFinder: ((reader: AmuReader, defId: DefId) => AmuExportEntry | null) | null;
  /**
   * Module-level `using conform` directives lexically active at each
   * declaration of this module (Master Plan §15.1 #4 / Spec §11.4.2 #4,
   * from `ResolvedModule.usingConformMasksByDef`).
   * {@link doMonomorphize} pushes the directives of the function being
   * monomorphized onto the {@link LswrResolver} mask stack around
   * `stampInstantiation`, so `where`-bound LSWR queries resolve under
   * the same lexical masks the declaration site sees.
   */
  private readonly usingConformMasksByDef: ReadonlyMap<DefId, readonly UsingConformDirective[]>;

  /**
   * Deferred `using conform from m` extractions per enclosing declaration
   * (Spec §11.4.6 #4, registered by Phase 7). At stamp time each
   * extraction's generic parameter is substituted to its concrete type,
   * the carried witness is resolved through LSWR under the
   * declaration-site masks, and the resulting witness is pinned by a
   * span-scoped mask covering the directive's block for the rest of the
   * module's monomorphization session (demand-driven queries textually
   * inside the block — e.g. a nested generic call's where-bound —
   * resolve under the carried witness; queries outside it are
   * unaffected).
   */
  private readonly carriedWitnessExtractionsByDef: ReadonlyMap<
    DefId,
    readonly CarriedWitnessExtraction[]
  >;

  /**
   * Dedupe set for extraction-failure diagnostics: a directive whose
   * carried witness fails to resolve (E0801/E0802) reports ONCE per
   * failure shape, not once per stamping of the enclosing generic.
   */
  private readonly reportedExtractionFailures: Set<string> = new Set();

  /**
   * Extraction shapes that resolved to a Unique witness and are already
   * pinned by a mask (dedupe for repeated stampings).
   */
  private readonly resolvedExtractionKeys: Set<string> = new Set();

  /**
   * Construct a `Monomorphizer`.
   *
   * @param interner         - The type interner.
   * @param signatureChecker - The signature checker.
   * @param borrowChecker    - The borrow checker (Phase 8).
   * @param lswrResolver     - The LSWR resolver.
   * @param witnessStamper   - The witness stamper.
   * @param conformanceEnv   - The module's conformance environment Σ.
   * @param amuCache         - Optional {@link CacheManager} for AMU intercepts.
   * @param usingConformMasksByDef - Optional map of module-level `using
   *        conform` directives per declaration (Spec §11.4.2 #4).
   * @param carriedWitnessExtractionsByDef - Optional map of deferred
   *        `using conform from m` extractions per declaration (Spec
   *        §11.4.6 #4), registered by Phase 7 body checking.
   */
  public constructor(
    interner: TypeInterner,
    signatureChecker: SignatureChecker,
    borrowChecker: BorrowChecker,
    lswrResolver: LswrResolver,
    witnessStamper: WitnessStamper,
    conformanceEnv: ConformanceEnv,
    amuCache?: CacheManager,
    usingConformMasksByDef?: ReadonlyMap<DefId, readonly UsingConformDirective[]>,
    carriedWitnessExtractionsByDef?: ReadonlyMap<DefId, readonly CarriedWitnessExtraction[]>,
  ) {
    this.interner = interner;
    this.signatureChecker = signatureChecker;
    this.borrowChecker = borrowChecker;
    this.lswrResolver = lswrResolver;
    this.witnessStamper = witnessStamper;
    this.conformanceEnv = conformanceEnv;
    this.amuInterceptCount = 0;
    this.amuCache = amuCache ?? null;
    this.inFlightDefId = null;
    this.packageHashForDef = null;
    this.amuFailureReporter = null;
    this.typeRemapper = null;
    this.exportFinder = null;
    this.usingConformMasksByDef = usingConformMasksByDef ?? new Map();
    this.carriedWitnessExtractionsByDef = carriedWitnessExtractionsByDef ?? new Map();
  }

  /**
   * Attach the session {@link CacheManager} (and optional DefId→package
   * lookup) so {@link tryAmuIntercept} can serve generic/`@inline` MIR from
   * AMU Section 5 (§14.3.1 / §18.5).
   *
   * @param cache - The cache manager owning hot/disk AMU readers.
   * @param packageHashForDef - Maps a DefId to its home package identity
   *        hash plus backedness: `amuBacked` is true when the DefId was
   *        imported from the package's AMU Sec3 (its reader/export row
   *        must exist — a miss is corrupt data, not a legitimate miss).
   * @param amuFailureReporter - Optional loud-failure channel for AMU
   *        data faults; the orchestrator wires it to the
   *        diagnostic engine so intercept corruption is never silent.
   */
  public setAmuCache(
    cache: CacheManager,
    packageHashForDef?: (
      defId: DefId,
    ) => { readonly hash: bigint; readonly amuBacked: boolean } | null,
    amuFailureReporter?: (defId: DefId, detail: string) => void,
  ): void {
    this.amuCache = cache;
    this.packageHashForDef = packageHashForDef ?? null;
    this.amuFailureReporter = amuFailureReporter ?? null;
  }

  /**
   * Install a remapper that converts portable AMU MIR (TypeIds = table
   * indices; DefIds = partitioned Canonical IDs) into session-interned MIR.
   *
   * @param remapper - `(mir, types, liveDefId, reader?) => session MirFunction`.
   */
  public setTypeRemapper(
    remapper: (
      mir: MirFunction,
      types: readonly AmuTypeNode[],
      liveDefId: DefId,
      reader?: AmuReader | null,
    ) => MirFunction,
  ): void {
    this.typeRemapper = remapper;
  }

  /**
   * Install a Sec3 export finder that resolves live DefIds to AMU exports
   * by stable qualified name.
   *
   * @param finder - `(reader, defId) => export | null`.
   */
  public setExportFinder(finder: (reader: AmuReader, defId: DefId) => AmuExportEntry | null): void {
    this.exportFinder = finder;
  }

  /**
   * Specialize `(defId, substs)` by substituting MIR. Always computes;
   * callers that need memoization must `ctx.demand("monomorphize", key)`
   * so the Driver query database is the cache (Master Plan §3.2.1).
   *
   * @param defId    - The DefId of the function to monomorphize.
   * @param substs   - The substitution map.
   * @param callSpan - The originating call-site's SourceSpan (if available).
   * @returns The `MonoResult`.
   */
  public specialize(defId: DefId, substs: Substs, callSpan?: SourceSpan): MonoResult {
    const key: MonoKey = this.computeKey(defId, substs);
    const result: MonoResult = this.doMonomorphize(defId, substs, key, callSpan);
    this.sessionResultsByKey.set(key, result);
    return result;
  }

  /**
   * Compute the deterministic intern payload for `(defId, substs)`
   * (Master Plan §3.2.1).
   *
   * @param defId  - The DefId.
   * @param substs - The substitution map.
   * @returns The branded cache key.
   */
  public computeKey(defId: DefId, substs: Substs): MonoKey {
    return internMonomorphizePayload(makeMonomorphizeKey(defId, substs)) as MonoKey;
  }

  /**
   * Perform the actual monomorphization: AMU intercept, source MIR
   * retrieval, type substitution, witness stamping, nested call-site
   * detection.
   *
   * @param defId  - The DefId to monomorphize.
   * @param substs   - The substitution map.
   * @param key      - The cache key.
   * @param callSpan - The originating call-site's SourceSpan (if available).
   * @returns The `MonoResult`.
   */
  private doMonomorphize(
    defId: DefId,
    substs: Substs,
    key: MonoKey,
    callSpan?: SourceSpan,
  ): MonoResult {
    // The in-flight specialization's DefId, attached to any
    // associated-type projection diagnostics emitted while substituting
    // this body (and its nested closure/async site bodies).
    this.inFlightDefId = defId;
    // Step 1: AMU intercept (§14.3.1). For cached dependency packages with a
    // non-sentinel IR block, deserialize MIR from Section 5 and prime Phase 8.
    const amuIntercepted: boolean = this.tryAmuIntercept(defId);
    // Step 2: Demand the source MIR from Phase 8's BorrowChecker.
    const sourceMir: MirOfResult = this.borrowChecker.mirOf(defId);
    // Step 3: If the source has no body (extern / abstract / builtin),
    // return a placeholder result.
    if (sourceMir.mir.body === null) {
      return {
        sourceDefId: defId,
        substs,
        mir: sourceMir.mir,
        key,
        stamp: null,
        amuIntercepted,
        blockCount: 0,
        instrCount: 0,
        nestedGenericCallCount: 0,
        closureSites: [],
        asyncBlockSites: [],
      };
    }
    // Step 4: Substitute types in the MIR body.
    const substitutedBody: MirBody = this.substituteMirBody(sourceMir.mir.body, substs);
    // Step 4b: Rewrite interface-method Calls to concrete conformance
    // methods once Self (and other type params) are concrete — required
    // for `extend Iface` default methods (Spec §6.9 / §8.4, Master Plan
    // §15.4 LSWR witness binding of interface method DefIds).
    const rewrittenBody: MirBody = this.rewriteInterfaceCallsToWitnesses(
      substitutedBody,
      defId,
      substs,
    );
    // Step 5: Stamp with the resolved witness (if any interface bound).
    // Master Plan §15.1 #4 / Spec §11.4.2 #4: push the module-level
    // `using conform` directives lexically active at this function's
    // declaration first, so its `where`-bound LSWR queries resolve
    // under the declaration site's lexical masks; pop them after.
    const activeUsingConformMasks: readonly UsingConformDirective[] =
      this.usingConformMasksByDef.get(defId) ?? [];
    for (const directive of activeUsingConformMasks) {
      // A directive whose witness never resolved already failed loudly at
      // its own site (E0801/E0802 in the binding pass); it masks nothing.
      if (directive.witnessId === "") {
        continue;
      }
      this.lswrResolver.pushMask(directive.target, directive.iface, directive.witnessId, false);
    }
    // Spec §11.4.6 #4: resolve this instantiation's deferred
    // `using conform from m` extractions (registered by Phase 7) and pin
    // each carried witness with a span-scoped mask. The resolution runs
    // UNDER the declaration-site module masks (pushed above) so the
    // carried witness for the bound is exactly the witness the
    // where-bound stamp query binds — never a guessed alternative. The
    // masks persist for the monomorphization session (demand-driven
    // nested-call stampings textually inside the directive's block must
    // see them); lexical precision is enforced by the masks' span-range
    // filtering in `LswrResolver.findActiveMask`, so a mask never
    // governs queries outside its directive's block.
    this.applyCarriedWitnessExtractions(defId, substs);
    const stamp: WitnessStamp | null = this.stampInstantiation(defId, substs, callSpan);
    let pushedMaskCount: number = 0;
    for (const directive of activeUsingConformMasks) {
      if (directive.witnessId !== "") {
        pushedMaskCount += 1;
      }
    }
    for (let i: number = 0; i < pushedMaskCount; i++) {
      this.lswrResolver.popMask();
    }
    if (stamp !== null && this.amuCache !== null) {
      this.amuCache.recordWitnessStamp(witnessStampToUuidBytes(stamp), defId);
    }
    // Step 6: Detect nested generic call sites.
    const nestedCallCount: number = this.detectNestedGenericCallSites(defId, rewrittenBody);
    // Step 7: Construct the substituted MirFunction.
    const sig: Signature = this.signatureChecker.signatureOf(defId);
    const sigType: TypeId = this.interner.intern(sig.selfType);
    const substitutedMir: MirFunction = {
      defId,
      signatureType: sigType,
      body: rewrittenBody,
    };
    let instrCount: number = 0;
    for (const block of rewrittenBody.blocks) {
      instrCount += block.instructions.length;
    }
    // Step 8: Substitute closure sites. Each closure's TypeIds
    // (param types, return type, raises types, capture types) and its
    // body MIR reference the source function's generic params. Apply
    // the same substitution so the C codegen sees concrete types.
    const substitutedClosureSites: readonly ClosureSiteMetadata[] = sourceMir.closureSites.map(
      (site: ClosureSiteMetadata): ClosureSiteMetadata => this.substituteClosureSite(site, substs),
    );
    const substitutedAsyncBlockSites: readonly AsyncBlockSiteMetadata[] =
      sourceMir.asyncBlockSites.map((site: AsyncBlockSiteMetadata): AsyncBlockSiteMetadata => {
        const substBodyMir: MirBody = this.substituteMirBody(site.bodyMir, substs);
        return {
          ...site,
          captures: site.captures.map((cap: ClosureCaptureMetadata): ClosureCaptureMetadata => ({
            ...cap,
            typeId: this.substituteType(cap.typeId, substs),
          })),
          resultTypeId: this.substituteType(site.resultTypeId, substs),
          taskTypeId: this.substituteType(site.taskTypeId, substs),
          bodyMir: substBodyMir,
        };
      });
    return {
      sourceDefId: defId,
      substs,
      mir: substitutedMir,
      key,
      stamp,
      amuIntercepted,
      blockCount: rewrittenBody.blocks.length,
      instrCount,
      nestedGenericCallCount: nestedCallCount,
      closureSites: substitutedClosureSites,
      asyncBlockSites: substitutedAsyncBlockSites,
    };
  }

  /**
   * Report an AMU intercept DATA fault through the orchestrator-wired
   * loud channel. Data faults are never
   * silent: the caller still falls through to source MIR where that is
   * possible, but the emitted error diagnostic fails the build either
   * way, so a corrupt/missing AMU can never quietly change what a build
   * compiles from.
   *
   * @param defId  - The DefId whose AMU data was found unusable.
   * @param detail - Specific fault description (already self-contained).
   */
  private reportAmuDataFault(defId: DefId, detail: string): void {
    if (this.amuFailureReporter !== null) {
      this.amuFailureReporter(
        defId,
        `AMU intercept data fault for DefId ${defId as number}: ${detail}`,
      );
    }
  }

  /**
   * Attempt to intercept monomorphization via the AMU reader (§14.3.1).
   *
   * Looks up the package AMU for `defId`'s home module; if the export has a
   * non-sentinel `irBlockOffset`, deserializes the MIR block, primes the
   * borrow checker, and records a `mono` intercept.
   *
   * @param defId - The DefId being monomorphized.
   * @returns `true` iff an AMU IR block was loaded and primed.
   */
  private tryAmuIntercept(defId: DefId): boolean {
    if (this.amuCache === null) {
      return false;
    }
    const packageInfo: { readonly hash: bigint; readonly amuBacked: boolean } | null =
      this.packageHashForDef !== null ? this.packageHashForDef(defId) : null;
    if (packageInfo === null) {
      return false;
    }
    const packageHash: bigint = packageInfo.hash;
    const amuBacked: boolean = packageInfo.amuBacked;
    const readerResult: Result<AmuReader, AmuReaderLookupError> =
      this.amuCache.getReaderForPackage(packageHash);
    if (!readerResult.ok) {
      // AMU intercept: for an AMU-backed DefId the reader
      // must exist — missing/invalid-header data means the package's cache
      // entry is absent or corrupt. Report loudly (never silent), then
      // fall through; the emitted error diagnostic fails the build.
      if (amuBacked) {
        this.reportAmuDataFault(
          defId,
          `package reader unavailable for hash 0x${packageHash.toString(16)} ` +
            `(${readerResult.error}) — AMU cache entry missing or corrupt`,
        );
      }
      return false;
    }
    const finder: ((reader: AmuReader, defId: DefId) => AmuExportEntry | null) | null =
      this.exportFinder;
    const exportEntryRes: LookupResult<AmuExportEntry> =
      finder !== null
        ? (() => {
            const found: AmuExportEntry | null = finder(readerResult.value, defId);
            return found !== null
              ? ok<AmuExportEntry, NotFound>(found)
              : notFound<AmuExportEntry>();
          })()
        : readerResult.value.findExportByCanonicalId(defId);
    if (!exportEntryRes.ok) {
      // Same discipline: an AMU-backed DefId always has a Sec3 export row
      // (the producer writes the row and the backed-hash map together), so
      // a miss is corrupt/truncated AMU data, never a legitimate miss.
      if (amuBacked) {
        this.reportAmuDataFault(
          defId,
          `no Sec3 export row in the package AMU for hash 0x${packageHash.toString(16)} ` +
            `— corrupt or incomplete AMU`,
        );
      }
      return false;
    }
    if (exportEntryRes.value.irBlockOffset === AMU_IR_BLOCK_SENTINEL) {
      // Sentinel = the producer selectively did not serialize this body's
      // IR for this session: the designed fall-through to source MIR.
      return false;
    }
    const exportEntry: AmuExportEntry = exportEntryRes.value;
    const decodedRes: LookupResult<{ mir: MirFunction; types: AmuTypeNode[] }> =
      readerResult.value.readIrBlockAt(exportEntry.irBlockOffset);
    if (!decodedRes.ok) {
      // A non-sentinel offset that fails to decode is genuine AMU
      // corruption (offset out of range, wrong section kind, or a
      // structurally invalid payload within THIS file's own section
      // table) — loud regardless of backedness.
      this.reportAmuDataFault(
        defId,
        `IR block unreadable at offset ${exportEntry.irBlockOffset} ` +
          `(hash 0x${packageHash.toString(16)}) — offset out of range, wrong section ` +
          `kind, or structurally invalid payload — corrupt AMU`,
      );
      return false;
    }
    const decoded = decodedRes.value;
    const mir: MirFunction =
      this.typeRemapper !== null
        ? this.typeRemapper(decoded.mir, decoded.types, defId, readerResult.value)
        : decoded.mir;
    if (mir.body !== null) {
      for (const block of mir.body.blocks) {
        for (const instr of block.instructions) {
          if (instr.kind === "Suspend") {
            this.signatureChecker.markAsyncFunction(defId);
            break;
          }
        }
      }
    }
    // Phase 7 item 9: refuse to prime MIR that still carries unresolved
    // Foreign Canonical IDs (poison payload 0x3fff_ffff). Fall through to
    // source MIR so codegen never sees unlinkable GlobalRefs.
    if (this.mirContainsUnresolvedCanonicalCallee(mir)) {
      return false;
    }
    let blockCount: number = 0;
    let instrCount: number = 0;
    if (mir.body !== null) {
      blockCount = mir.body.blocks.length;
      for (const block of mir.body.blocks) {
        instrCount += block.instructions.length;
      }
    }
    const primed: MirOfResult = {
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
      closureSites: closureSitesFromAmuRecords(mir.closures ?? []),
      asyncBlockSites: [],
    };
    this.borrowChecker.primeMir(primed);
    this.amuCache.recordIntercept("mono");
    this.amuInterceptCount += 1;
    return true;
  }

  /**
   * Whether AMU-loaded MIR still contains poison Foreign Canonical IDs
   * (`0xBFFFFFFF` = Foreign space + payload `0x3fff_ffff`).
   *
   * @param mir - Candidate MIR after type remapping.
   * @returns `true` when any Call/GlobalRef is an unresolved foreign ID.
   */
  private mirContainsUnresolvedCanonicalCallee(mir: MirFunction): boolean {
    const poison: number = 0xbfff_ffff >>> 0;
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
          if ((func.value.defId as number) >>> 0 === poison) {
            return true;
          }
        }
      }
    }
    return false;
  }

  /**
   * Substitute all `TypeVar` references in a `MirBody` with their
   * concrete `TypeId`s from the substitution map.
   *
   * This walks every `LocalDecl.type`, every `Rvalue.type`, every
   * `Constant.type`, and every `Operand.Const.value.type` in the body,
   * producing a new `MirBody` with all generic types instantiated.
   *
   * @param body   - The source MIR body.
   * @param substs - The substitution map.
   * @returns A new `MirBody` with substituted types.
   */
  private substituteMirBody(body: MirBody, substs: Substs): MirBody {
    const newLocals: LocalDecl[] = body.locals.map((l: LocalDecl) => ({
      id: l.id,
      type: this.substituteType(l.type, substs),
      mutable: l.mutable,
      ...(l.span !== undefined ? { span: l.span } : {}),
      ...(l.globalDefId !== undefined ? { globalDefId: l.globalDefId } : {}),
      // Closure bodies address captures through this mapping. Dropping it
      // makes a specialized generic closure emit an uninitialized `_lN`
      // and a stray deref instead of `_c->_cap_<name>`.
      ...(l.envMapping !== undefined ? { envMapping: l.envMapping } : {}),
    }));
    // Witness-aware associated-type projection over the
    // SPECIALIZED body. A template MIR call destination may still carry
    // the interface's ABSTRACT associated type (`Opaque(Output, [])`,
    // e.g. a `T + T` desugar through a `T: Add[T]` bound whose concrete
    // `add` returns the interface's `Output`): the TypeVar substitution
    // above cannot resolve it (an associated type is not a TypeVar).
    // With the receiver now substituted to its CONCRETE type, the
    // projection is decidable — and MUST be decided here: a surviving
    // raw associated-type position reaches C layout as F0907.
    // Unprojectable survivors (no witness, ambiguous witnesses, missing
    // bindings, generic-bindings) are loud mono diagnostics, never
    // silent raw types.
    const assocProjections: ReadonlyMap<number, TypeId> = this.projectAssocOpaquesInLocals(
      newLocals,
      body,
    );
    // Apply the projections (LocalDecl.type is readonly — rebuild the
    // affected entries).
    const finalLocals: LocalDecl[] =
      assocProjections.size > 0
        ? newLocals.map((l: LocalDecl): LocalDecl => {
            const projected: TypeId | undefined = assocProjections.get(l.id);
            return projected !== undefined ? { ...l, type: projected } : l;
          })
        : newLocals;
    // Deferred field projections (Spec §4.5 open-record generic bounds)
    // carry the SOURCE field name; their `index` is the bound record's
    // canonical placeholder. With the receiver's TypeVar now substituted,
    // the concrete index is computable — rewrite every place accordingly.
    const localTypes: Map<number, TypeId> = new Map(
      finalLocals.map((l: LocalDecl): [number, TypeId] => [l.id, l.type]),
    );
    const newBlocks: BasicBlock[] = body.blocks.map((b: BasicBlock) => ({
      id: b.id,
      instructions: b.instructions.map((instr: MirInstr) =>
        this.rewriteDeferredProjections(this.substituteInstr(instr, substs), localTypes),
      ),
    }));
    // Preserve the async `defer`-site registry (Spec §7.4 / Master Plan
    // §17.14) so deferred cleanup survives monomorphization. Dropping it
    // would silently strip `defer` semantics from every specialized copy
    // of a generic async function.
    if (body.deferSites !== undefined) {
      return {
        locals: finalLocals,
        argCount: body.argCount,
        blocks: newBlocks,
        deferSites: body.deferSites,
      };
    }
    return {
      locals: finalLocals,
      argCount: body.argCount,
      blocks: newBlocks,
    };
  }

  /**
   * Project every abstract associated-type position out of the
   * SPECIALIZED body's local types.
   *
   * A template `Call` whose destination local carries the interface's
   * abstract associated type (`Opaque(Output, [])` — the raw declared
   * return of e.g. `Add::add`) becomes decidable once the receiver is
   * substituted: the receiver's concrete type selects the witness, the
   * witness binds the associated type. Any dest local whose type
   * mentions an associated-type position is re-projected here; a
   * survivor that cannot be projected is a loud mono diagnostic
   * (fail-closed), never a silent raw type into C layout.
   *
   * @param locals     - The substituted local declarations (read for
   *                     their types; not mutated).
   * @param sourceBody - The TEMPLATE body (instruction structure is
   *                     identical; used to locate each dest local's
   *                     Call and its receiver operand).
   */
  private projectAssocOpaquesInLocals(
    locals: LocalDecl[],
    sourceBody: MirBody,
  ): ReadonlyMap<number, TypeId> {
    const byId: Map<number, LocalDecl> = new Map(locals.map((l) => [l.id, l]));
    const projectedTypes: Map<number, TypeId> = new Map();
    for (const block of sourceBody.blocks) {
      for (const instr of block.instructions) {
        if (instr.kind !== "Call") {
          continue;
        }
        const destDecl: LocalDecl | undefined = byId.get(instr.dest.local);
        if (destDecl === undefined) {
          continue;
        }
        const destRepr: TypeRepr = this.interner.resolve(destDecl.type);
        if (!this.reprMentionsAssocOpaque(destRepr)) {
          continue;
        }
        // The receiver: the call's first operand (self), substituted.
        const recvOperand: Operand | undefined = instr.args[0];
        const recvLocalId: number | undefined =
          recvOperand !== undefined && recvOperand.kind === "Use"
            ? recvOperand.place.local
            : undefined;
        const recvDecl: LocalDecl | undefined =
          recvLocalId !== undefined ? byId.get(recvLocalId) : undefined;
        if (recvDecl === undefined) {
          this.diagnostics.push({
            code: "E0902",
            message: `internal compiler error: specialized call destination carries an unprojected associated type (${this.formatMonoRepr(destRepr)}) and the call's receiver operand is not a place; cannot select a witness`,
            span: instr.span ?? SYNTHETIC_SPAN,
            defId: this.inFlightDefId ?? (0 as DefId),
          });
          continue;
        }
        const recvRepr: TypeRepr = this.interner.resolve(recvDecl.type);
        const projected = this.signatureChecker.projectAssociatedTypeOpaques(
          destRepr,
          recvRepr,
          this.conformanceEnv,
          instr.span ?? SYNTHETIC_SPAN,
          `monomorphized call destination`,
          (code: string, message: string): void => {
            this.diagnostics.push({
              code,
              message,
              span: instr.span ?? SYNTHETIC_SPAN,
              defId: this.inFlightDefId ?? (0 as DefId),
            });
          },
        );
        const projectedType: TypeId = this.interner.intern(projected.repr);
        projectedTypes.set(destDecl.id, projectedType);
      }
    }
    return projectedTypes;
  }

  /**
   * Whether a repr mentions an associated-type position — an
   * `Opaque` whose DefId is a `SymbolKind == "associatedType"` entry.
   */
  private reprMentionsAssocOpaque(repr: TypeRepr): boolean {
    switch (repr.kind) {
      case "Opaque": {
        const entry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(repr.defId);
        if (entry !== undefined && entry.kind === "associatedType") {
          return true;
        }
        return repr.args.some((t: TypeId) =>
          this.reprMentionsAssocOpaque(this.interner.resolve(t)),
        );
      }
      case "Struct":
      case "Enum":
      case "Union":
        return repr.args.some((t: TypeId) =>
          this.reprMentionsAssocOpaque(this.interner.resolve(t)),
        );
      case "Ref":
      case "Ptr":
      case "MutBypass":
      case "Maybe":
        return this.reprMentionsAssocOpaque(this.interner.resolve(repr.inner));
      case "Span":
        return this.reprMentionsAssocOpaque(this.interner.resolve(repr.elem));
      case "Task":
        return this.reprMentionsAssocOpaque(this.interner.resolve(repr.result));
      case "Array":
        return this.reprMentionsAssocOpaque(this.interner.resolve(repr.elem));
      case "Tuple":
        return repr.elems.some((t: TypeId) =>
          this.reprMentionsAssocOpaque(this.interner.resolve(t)),
        );
      case "Fn":
        return (
          repr.params.some((t: TypeId) => this.reprMentionsAssocOpaque(this.interner.resolve(t))) ||
          this.reprMentionsAssocOpaque(this.interner.resolve(repr.ret)) ||
          repr.raises.some((t: TypeId) => this.reprMentionsAssocOpaque(this.interner.resolve(t)))
        );
      case "Sum":
        return repr.arms.some((t: TypeId) =>
          this.reprMentionsAssocOpaque(this.interner.resolve(t)),
        );
      case "EnumVariant":
        return repr.args.some((t: TypeId) =>
          this.reprMentionsAssocOpaque(this.interner.resolve(t)),
        );
      case "Primitive":
      case "Never":
      case "Void":
      case "TypeVar":
      case "Error":
      case "Any":
      case "StructRecord":
        return false;
    }
  }

  /**
   * Compact repr formatter for mono projection diagnostics.
   */
  private formatMonoRepr(repr: TypeRepr): string {
    if (repr.kind === "Opaque") {
      const entry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(repr.defId);
      return entry !== undefined ? `Opaque(${entry.name})` : `Opaque#${repr.defId as number}`;
    }
    if (repr.kind === "TypeVar") {
      return `T#${repr.id}`;
    }
    return repr.kind;
  }

  /**
   * Rewrite deferred field projections (Spec §4.5 open-record generic
   * bounds) in every place of an instruction, recomputing each
   * `deferredName` projection's index against the SUBSTITUTED type at
   * that point of the place chain.
   *
   * Nominal structs lay fields out in declaration order and structural
   * records in canonical (alphabetical) order — the template's
   * record-relative index is valid only for a record layout, so after
   * the TypeVar is substituted with a concrete type the index MUST be
   * recomputed by name. A projection whose field cannot be found on the
   * substituted type keeps its deferred form — visibly unresolvable to
   * every subsequent phase rather than silently mis-projected.
   *
   * @param instr      - The (already type-substituted) instruction.
   * @param localTypes - The substituted type of each local.
   * @returns The instruction with deferred projections resolved.
   */
  private rewriteDeferredProjections(
    instr: MirInstr,
    localTypes: ReadonlyMap<number, TypeId>,
  ): MirInstr {
    const rewrite = (p: Place): Place => this.substitutePlaceProjections(p, localTypes);
    if (instr.kind === "Assign") {
      const rvalue = instr.rvalue;
      const rewriteOperand = (op: Operand): Operand =>
        op.kind === "Use" ? { ...op, place: rewrite(op.place) } : op;
      const rewrittenRvalue: Rvalue = (() => {
        switch (rvalue.kind) {
          case "Use":
            return { kind: "Use", operand: rewriteOperand(rvalue.operand) };
          case "Ref":
            return { kind: "Ref", place: rewrite(rvalue.place), mutable: rvalue.mutable };
          case "Ptr":
            return { kind: "Ptr", place: rewrite(rvalue.place) };
          case "BinOp":
            return { ...rvalue, lhs: rewriteOperand(rvalue.lhs), rhs: rewriteOperand(rvalue.rhs) };
          case "UnaryOp":
            return { ...rvalue, operand: rewriteOperand(rvalue.operand) };
          case "Cast":
            return { ...rvalue, operand: rewriteOperand(rvalue.operand) };
          case "Len":
            return { ...rvalue, operand: rewriteOperand(rvalue.operand) };
          case "Discriminant":
            return { ...rvalue, operand: rewriteOperand(rvalue.operand) };
          case "Aggregate":
            return { ...rvalue, fields: rvalue.fields.map(rewriteOperand) };
          case "Repeat":
            return { ...rvalue, operand: rewriteOperand(rvalue.operand) };
          case "Null":
            return rvalue;
          default: {
            const _exhaustive: never = rvalue;
            return _exhaustive;
          }
        }
      })();
      return { ...instr, place: rewrite(instr.place), rvalue: rewrittenRvalue };
    }
    if (instr.kind === "Borrow") {
      return { ...instr, place: rewrite(instr.place) };
    }
    if (instr.kind === "Drop") {
      return { ...instr, place: rewrite(instr.place) };
    }
    if (instr.kind === "Move") {
      return { ...instr, src: rewrite(instr.src) };
    }
    if (instr.kind === "Copy") {
      return { ...instr, src: rewrite(instr.src) };
    }
    if (instr.kind === "Call") {
      return {
        ...instr,
        args: instr.args.map((a: Operand) =>
          a.kind === "Use" ? { ...a, place: rewrite(a.place) } : a,
        ),
      };
    }
    if (instr.kind === "Return") {
      return {
        ...instr,
        value:
          instr.value.kind === "Use"
            ? { ...instr.value, place: rewrite(instr.value.place) }
            : instr.value,
      };
    }
    return instr;
  }

  /**
   * Rewrite one place's projection chain, stepping the substituted type
   * through each projection so chained deferred fields
   * (`r.a.b` on `r: T`) each resolve against the correct intermediate
   * type.
   *
   * @param p          - The place to rewrite.
   * @param localTypes - The substituted type of each local.
   * @returns The rewritten place (or `p` when it has no deferred fields).
   */
  private substitutePlaceProjections(p: Place, localTypes: ReadonlyMap<number, TypeId>): Place {
    const hasDeferred: boolean = p.projections.some(
      (pr: Projection): boolean => pr.kind === "Field" && pr.deferredName !== undefined,
    );
    if (!hasDeferred) {
      return p;
    }
    const baseType: TypeId | undefined = localTypes.get(p.local);
    if (baseType === undefined) {
      return p;
    }
    let cur: TypeId = baseType;
    const projections: Projection[] = [];
    for (const proj of p.projections) {
      if (proj.kind === "Field" && proj.deferredName !== undefined) {
        const resolved: LookupResult<{ index: number; fieldType: TypeId }> =
          this.resolveDeferredField(cur, proj.deferredName);
        if (resolved.ok) {
          projections.push({ kind: "Field", index: resolved.value.index });
          cur = resolved.value.fieldType;
          continue;
        }
        projections.push(proj);
        continue;
      }
      projections.push(proj);
      cur = this.stepProjectionType(cur, proj);
    }
    return { local: p.local, projections };
  }

  /**
   * Resolve a deferred field's concrete index and type on a substituted
   * type (nominal aggregate: declaration order; structural record:
   * canonical alphabetical order).
   *
   * @param typeId    - The (substituted) receiver type.
   * @param fieldName - The deferred field's source name.
   * @returns The index and field type, or `null` when unresolvable.
   */
  private resolveDeferredField(
    typeId: TypeId,
    fieldName: string,
  ): LookupResult<{ index: number; fieldType: TypeId }> {
    let repr: TypeRepr = this.interner.resolve(typeId);
    while (repr.kind === "Ref" || repr.kind === "Ptr") {
      repr = this.interner.resolve(repr.inner);
    }
    if (
      repr.kind === "Struct" ||
      repr.kind === "Enum" ||
      repr.kind === "Union" ||
      repr.kind === "Opaque"
    ) {
      const sig: Signature = this.signatureChecker.signatureOf(repr.defId);
      const index: number = sig.fields.findIndex((fi) => fi.name === fieldName);
      if (index < 0) {
        return notFound<{ index: number; fieldType: TypeId }>();
      }
      let fieldTy: TypeRepr = sig.fields[index]!.ty;
      if (repr.args.length > 0 && sig.genericParams.length > 0) {
        fieldTy = this.substituteTypeRepr(fieldTy, {
          types: new Map(
            sig.genericParams.map((gp: DefId, i: number): [DefId, TypeId] => [gp, repr.args[i]!]),
          ),
          consts: new Map(),
          witnesses: new Map(),
        });
      }
      return ok<{ index: number; fieldType: TypeId }, NotFound>({
        index,
        fieldType: this.interner.intern(fieldTy),
      });
    }
    if (repr.kind === "StructRecord") {
      const sortedNames: string[] = Array.from(repr.fields.keys()).sort();
      const index: number = sortedNames.indexOf(fieldName);
      if (index < 0) {
        return notFound<{ index: number; fieldType: TypeId }>();
      }
      const fieldTy: TypeId | undefined = repr.fields.get(fieldName);
      if (fieldTy === undefined) {
        return notFound<{ index: number; fieldType: TypeId }>();
      }
      return ok<{ index: number; fieldType: TypeId }, NotFound>({ index, fieldType: fieldTy });
    }
    return notFound<{ index: number; fieldType: TypeId }>();
  }

  /**
   * Step the walked type through a non-deferred projection (Deref, Index,
   * Subslice, concrete Field, Downcast) so chained deferred fields
   * resolve against the correct intermediate type. Unsteppable
   * projections leave the type unchanged (their deferred successors then
   * stay deferred — fail-visible, never silently mis-projected).
   *
   * @param typeId - The current type.
   * @param proj   - The projection to step through.
   * @returns The stepped type (or `typeId` when unsteppable).
   */
  private stepProjectionType(typeId: TypeId, proj: Projection): TypeId {
    const strip = (t: TypeId): TypeRepr => {
      let r: TypeRepr = this.interner.resolve(t);
      while (r.kind === "Ref" || r.kind === "Ptr") {
        r = this.interner.resolve(r.inner);
      }
      return r;
    };
    if (proj.kind === "Deref") {
      const repr: TypeRepr = this.interner.resolve(typeId);
      if (repr.kind === "Ref" || repr.kind === "Ptr") {
        return repr.inner;
      }
      return typeId;
    }
    if (proj.kind === "Field") {
      // For a concrete (non-deferred) Field the index is authoritative.
      const repr: TypeRepr = strip(typeId);
      if (
        repr.kind === "Struct" ||
        repr.kind === "Enum" ||
        repr.kind === "Union" ||
        repr.kind === "Opaque"
      ) {
        const sig: Signature = this.signatureChecker.signatureOf(repr.defId);
        if (proj.index >= 0 && proj.index < sig.fields.length) {
          let fieldTy: TypeRepr = sig.fields[proj.index]!.ty;
          if (repr.args.length > 0 && sig.genericParams.length > 0) {
            fieldTy = this.substituteTypeRepr(fieldTy, {
              types: new Map(
                sig.genericParams.map((gp: DefId, i: number): [DefId, TypeId] => [
                  gp,
                  repr.args[i]!,
                ]),
              ),
              consts: new Map(),
              witnesses: new Map(),
            });
          }
          return this.interner.intern(fieldTy);
        }
        return typeId;
      }
      if (repr.kind === "StructRecord") {
        const sortedNames: string[] = Array.from(repr.fields.keys()).sort();
        if (proj.index >= 0 && proj.index < sortedNames.length) {
          const fieldTy: TypeId | undefined = repr.fields.get(sortedNames[proj.index]!);
          if (fieldTy !== undefined) {
            return fieldTy;
          }
        }
        return typeId;
      }
      return typeId;
    }
    if (proj.kind === "Index") {
      const repr: TypeRepr = strip(typeId);
      if (repr.kind === "Array") {
        return repr.elem;
      }
      if (repr.kind === "Span") {
        return repr.elem;
      }
      return typeId;
    }
    if (proj.kind === "Subslice") {
      const repr: TypeRepr = strip(typeId);
      if (repr.kind === "Array" || repr.kind === "Span") {
        return this.interner.intern({ kind: "Span", elem: repr.elem });
      }
      return typeId;
    }
    // Downcast: the payload type requires the enum's variant table; a
    // deferred field after a Downcast stays deferred (fail-visible).
    return typeId;
  }

  /**
   * Substitute types in a single `MirInstr`.
   *
   * @param instr  - The source instruction.
   * @param substs - The substitution map.
   * @returns A new instruction with substituted types.
   */
  private substituteInstr(instr: MirInstr, substs: Substs): MirInstr {
    const result = (() => {
      if (instr.kind === "Assign") {
        return {
          kind: "Assign",
          place: instr.place,
          rvalue: this.substituteRvalue(instr.rvalue, substs),
        };
      }
      if (instr.kind === "Borrow") {
        return {
          kind: "Borrow",
          dest: instr.dest,
          place: instr.place,
          mode: instr.mode,
        };
      }
      if (instr.kind === "Move") {
        return { kind: "Move", dest: instr.dest, src: instr.src };
      }
      if (instr.kind === "Copy") {
        return { kind: "Copy", dest: instr.dest, src: instr.src };
      }
      if (instr.kind === "Drop") {
        // Preserve the drop-elaboration guards: the C
        // lowering skips the finalizer when the moved guard holds, so a
        // substitution that dropped them would finalize moved-from
        // storage (and lose the drop-of-old initialization guards).
        return {
          kind: "Drop",
          place: instr.place,
          ...(instr.guard !== undefined ? { guard: instr.guard } : {}),
          ...(instr.guardInitialized !== undefined
            ? { guardInitialized: instr.guardInitialized }
            : {}),
        };
      }
      if (instr.kind === "Call") {
        return {
          kind: "Call",
          dest: instr.dest,
          func: this.substituteOperand(instr.func, substs),
          args: instr.args.map((a: Operand) => this.substituteOperand(a, substs)),
          next: instr.next,
          unwind: instr.unwind,
        };
      }
      if (instr.kind === "Goto") {
        return { kind: "Goto", target: instr.target };
      }
      if (instr.kind === "Branch") {
        return {
          kind: "Branch",
          cond: instr.cond,
          then: instr.then,
          else: instr.else,
        };
      }
      if (instr.kind === "Suspend") {
        // Preserve the cancellation-shielding flag (Spec §12.3) across
        // generic substitution; dropping it would unshield awaited
        // regions in every monomorphized copy of an async function.
        return instr.shielded === true
          ? { kind: "Suspend", resumeBlock: instr.resumeBlock, shielded: true }
          : { kind: "Suspend", resumeBlock: instr.resumeBlock };
      }
      if (instr.kind === "Return") {
        return {
          kind: "Return",
          value: this.substituteOperand(instr.value, substs),
        };
      }
      // Exhaustiveness check: all MirInstr variants are handled above.
      // At this point, `instr` is statically `never`.
      const _exhaustiveInstr: never = instr;
      return _exhaustiveInstr;
    })();

    return {
      ...result,
      ...(instr.span !== undefined ? { span: instr.span } : {}),
    } as MirInstr;
  }

  /**
   * Substitute types in an `Rvalue`.
   *
   * @param rv     - The source rvalue.
   * @param substs - The substitution map.
   * @returns A new rvalue with substituted types.
   */
  private substituteRvalue(rv: Rvalue, substs: Substs): Rvalue {
    if (rv.kind === "Use") {
      return {
        kind: "Use",
        operand: this.substituteOperand(rv.operand, substs),
      };
    }
    if (rv.kind === "BinOp") {
      return {
        kind: "BinOp",
        op: rv.op,
        lhs: this.substituteOperand(rv.lhs, substs),
        rhs: this.substituteOperand(rv.rhs, substs),
        type: this.substituteType(rv.type, substs),
      };
    }
    if (rv.kind === "UnaryOp") {
      return {
        kind: "UnaryOp",
        op: rv.op,
        operand: this.substituteOperand(rv.operand, substs),
        type: this.substituteType(rv.type, substs),
      };
    }
    if (rv.kind === "Cast") {
      return {
        kind: "Cast",
        operand: this.substituteOperand(rv.operand, substs),
        type: this.substituteType(rv.type, substs),
      };
    }
    if (rv.kind === "Ref") {
      return { kind: "Ref", place: rv.place, mutable: rv.mutable };
    }
    if (rv.kind === "Ptr") {
      return { kind: "Ptr", place: rv.place };
    }
    if (rv.kind === "Len" || rv.kind === "Discriminant") {
      return {
        kind: rv.kind,
        operand: this.substituteOperand(rv.operand, substs),
      };
    }
    if (rv.kind === "Aggregate") {
      return {
        kind: "Aggregate",
        ty: this.substituteType(rv.ty, substs),
        fields: rv.fields.map((f: Operand) => this.substituteOperand(f, substs)),
      };
    }
    if (rv.kind === "Repeat") {
      return {
        kind: "Repeat",
        operand: this.substituteOperand(rv.operand, substs),
        count: rv.count,
        type: this.substituteType(rv.type, substs),
      };
    }
    if (rv.kind === "Null") {
      return {
        kind: "Null",
        type: this.substituteType(rv.type, substs),
      };
    }
    // Exhaustiveness check: all Rvalue variants are handled above.
    // At this point, `rv` is statically `never`.
    const _exhaustiveRv: never = rv;
    return _exhaustiveRv;
  }

  /**
   * Rewrite Call callees that still reference interface method DefIds
   * to the concrete conformance / extend bodies for the substituted
   * Self type (Master Plan §15.4, Spec §8.4 Tier 1.5 / LSWR).
   *
   * @param body         - MIR body after type substitution.
   * @param sourceDefId  - Generic function being monomorphized.
   * @param substs       - Concrete substitutions (must bind Self).
   * @returns Rewritten MIR body.
   */
  private rewriteInterfaceCallsToWitnesses(
    body: MirBody,
    sourceDefId: DefId,
    substs: Substs,
  ): MirBody {
    // Collect every concrete nominal type from Self and all type substs
    // (e.g. `process_generic_stream[T]` binds `T = FileLogger` with no
    // Self param — Master Plan §15.4 / Spec §8.4 Tier 3).
    const concreteDefIds: DefId[] = [];
    const selfTypeId: LookupResult<TypeId> = this.selfTypeFromSubsts(sourceDefId, substs);
    if (selfTypeId.ok) {
      const selfDef: LookupResult<DefId> = this.typeDefIdOf(selfTypeId.value);
      if (selfDef.ok) {
        concreteDefIds.push(selfDef.value);
      }
    }
    for (const tid of substs.types.values()) {
      const d: LookupResult<DefId> = this.typeDefIdOf(tid);
      if (d.ok && !concreteDefIds.includes(d.value)) {
        concreteDefIds.push(d.value);
      }
    }
    for (const local of body.locals) {
      const d: LookupResult<DefId> = this.typeDefIdOf(local.type);
      if (d.ok && !concreteDefIds.includes(d.value)) {
        concreteDefIds.push(d.value);
      }
    }
    if (concreteDefIds.length === 0) {
      return body;
    }
    const extendMethods: ReadonlyMap<string, DefId> = this.borrowChecker.extendInstanceMethodsRef;
    const newBlocks: BasicBlock[] = body.blocks.map((b: BasicBlock) => ({
      id: b.id,
      instructions: b.instructions.map((instr: MirInstr) => {
        if (instr.kind !== "Call") {
          return instr;
        }
        const calleeDefId: DefId | null = this.extractCalleeDefId(instr.func);
        if (calleeDefId === null) {
          return instr;
        }
        let concreteCallee: DefId | null = null;
        for (const concreteDefId of concreteDefIds) {
          const r: LookupResult<DefId> = this.resolveWitnessMethod(
            calleeDefId,
            concreteDefId,
            extendMethods,
          );
          if (r.ok && r.value !== calleeDefId) {
            concreteCallee = r.value;
            break;
          }
        }
        if (concreteCallee === null || concreteCallee === calleeDefId) {
          return instr;
        }
        return {
          ...instr,
          func: {
            kind: "Const",
            value: {
              kind: "GlobalRef",
              defId: concreteCallee,
              type: this.interner.intern(voidType()),
            },
          },
        };
      }),
    }));
    // Preserve the async `defer`-site registry (Spec §7.4 / Master Plan
    // §17.14) across witness-method binding, matching substituteMirBody.
    if (body.deferSites !== undefined) {
      return {
        locals: body.locals,
        argCount: body.argCount,
        blocks: newBlocks,
        deferSites: body.deferSites,
      };
    }
    return {
      locals: body.locals,
      argCount: body.argCount,
      blocks: newBlocks,
    };
  }

  /**
   * Apply a monomorphization substitution to one closure site and its
   * nested sites (Master Plan §17.7).
   *
   * @param site   - Source closure site.
   * @param substs - The instantiation's substitutions.
   * @returns The site with concrete TypeIds and a substituted body.
   */
  private substituteClosureSite(site: ClosureSiteMetadata, substs: Substs): ClosureSiteMetadata {
    return {
      ...site,
      captures: site.captures.map((cap: ClosureCaptureMetadata): ClosureCaptureMetadata => ({
        ...cap,
        typeId: this.substituteType(cap.typeId, substs),
      })),
      paramTypeIds: site.paramTypeIds.map((tid: TypeId): TypeId =>
        this.substituteType(tid, substs),
      ),
      returnTypeId: this.substituteType(site.returnTypeId, substs),
      raisesTypeIds: site.raisesTypeIds.map((tid: TypeId): TypeId =>
        this.substituteType(tid, substs),
      ),
      bodyMir: this.substituteMirBody(site.bodyMir, substs),
      nestedClosureSites: site.nestedClosureSites.map(
        (nested: ClosureSiteMetadata): ClosureSiteMetadata =>
          this.substituteClosureSite(nested, substs),
      ),
    };
  }

  /**
   * Resolve `Self`'s concrete TypeId from the substitution map.
   *
   * @param sourceDefId - Generic function DefId.
   * @param substs      - Substitutions.
   * @returns Concrete Self TypeId, or null.
   */
  private selfTypeFromSubsts(sourceDefId: DefId, substs: Substs): LookupResult<TypeId> {
    const sig: Signature = this.signatureChecker.signatureOf(sourceDefId);
    for (const gp of sig.genericParams) {
      const entry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(gp);
      if (entry !== undefined && entry.name === "Self") {
        const bound: TypeId | undefined = substs.types.get(gp);
        if (bound !== undefined) {
          return ok<TypeId, NotFound>(bound);
        }
        return notFound<TypeId>();
      }
    }
    // Fall back: first type substitution (common for single-param generics).
    if (substs.types.size === 1) {
      const only: TypeId | undefined = substs.types.values().next().value;
      if (only !== undefined) {
        return ok<TypeId, NotFound>(only);
      }
    }
    return notFound<TypeId>();
  }

  /**
   * Map a concrete TypeId to its nominal type DefId (Struct/Enum/…).
   *
   * @param typeId - Concrete type.
   * @returns DefId or null.
   */
  private typeDefIdOf(typeId: TypeId): LookupResult<DefId> {
    let repr: TypeRepr = this.interner.resolve(typeId);
    while (repr.kind === "Ref" || repr.kind === "Ptr" || repr.kind === "MutBypass") {
      repr = this.interner.resolve(repr.inner);
    }
    if (
      repr.kind === "Struct" ||
      repr.kind === "Enum" ||
      repr.kind === "Union" ||
      repr.kind === "Opaque"
    ) {
      return ok<DefId, NotFound>(repr.defId);
    }
    return notFound<DefId>();
  }

  /**
   * If `calleeDefId` is an interface method, resolve the concrete
   * `${concreteType}::${methodName}` body via Σ / extendInstanceMethods.
   *
   * Name-derived-callee audit: the rewrite is gated on an
   * identity check BEFORE the method-name lookup — Σ must hold a witness
   * for `(concreteDefId, callee's owning interface)` (Spec §11.4.1: Σ is
   * keyed by the `(target, interface)` DefId pair, never by name).
   * Without this gate, a body generic over TWO parameters conforming to
   * two DIFFERENT interfaces that both declare a same-named method
   * (`IfaceX.draw` for T=A, `IfaceY.draw` for U=B) dispatched BOTH callees
   * to whichever concrete type's `draw` the iteration found first — a
   * silent wrong-callee rewrite keyed purely by method name.
   *
   * @param calleeDefId    - Current Call callee.
   * @param concreteDefId  - Implementing type DefId (Self).
   * @param extendMethods  - Global instance-method map.
   * @returns Concrete method DefId, or null if not an interface call.
   */
  private resolveWitnessMethod(
    calleeDefId: DefId,
    concreteDefId: DefId,
    extendMethods: ReadonlyMap<string, DefId>,
  ): LookupResult<DefId> {
    const entry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(calleeDefId);
    if (entry === undefined || entry.parentModule === null) {
      return notFound<DefId>();
    }
    const parent: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(
      entry.parentModule,
    );
    if (parent === undefined || parent.kind !== "interface") {
      return notFound<DefId>();
    }
    // Identity gate: the concrete type must actually satisfy the callee's
    // OWN interface per Σ before any name-keyed method lookup happens.
    if (this.conformanceEnv.query(concreteDefId, entry.parentModule).length === 0) {
      return notFound<DefId>();
    }
    const key: string = `${concreteDefId as number}::${entry.name}`;
    const concrete: DefId | undefined = extendMethods.get(key);
    if (concrete !== undefined) {
      return ok<DefId, NotFound>(concrete);
    }
    return notFound<DefId>();
  }

  /**
   * Substitute types in an `Operand`.
   *
   * @param op     - The source operand.
   * @param substs - The substitution map.
   * @returns A new operand with substituted types.
   */
  private substituteOperand(op: Operand, substs: Substs): Operand {
    if (op.kind === "Use") {
      return { ...op };
    }
    // op.kind === "Const"
    return {
      kind: "Const",
      value: this.substituteConstant(op.value, substs),
    };
  }

  /**
   * Substitute types in a `Constant`.
   *
   * @param c      - The source constant.
   * @param substs - The substitution map.
   * @returns A new constant with substituted types.
   */
  private substituteConstant(c: Constant, substs: Substs): Constant {
    if (c.kind === "GlobalRef") {
      const constVal: Constant | undefined = substs.consts.get(c.defId);
      if (constVal !== undefined) {
        return constVal;
      }
      return { ...c, type: this.substituteType(c.type, substs) };
    }
    if (c.kind === "Int" || c.kind === "Float" || c.kind === "Null") {
      if (c.kind === "Int") {
        const typeRepr: TypeRepr = this.interner.resolve(c.type);
        if (typeRepr.kind === "TypeVar") {
          const constVal: Constant | undefined = substs.consts.get(typeRepr.id);
          if (constVal !== undefined) {
            return constVal;
          }
        }
      }
      return { ...c, type: this.substituteType(c.type, substs) };
    }
    return { ...c };
  }

  /**
   * Substitute `TypeVar` references in a `TypeId` with their concrete
   * `TypeId`s from the substitution map.
   *
   * This recursively walks the underlying `TypeRepr`, replacing any
   * `TypeVar` whose `id` matches a key in `substs.types` with the
   * corresponding concrete `TypeId`. The result is re-interned to
   * preserve canonical `TypeId` identity.
   *
   * @param typeId - The source TypeId.
   * @param substs - The substitution map.
   * @returns The substituted TypeId.
   */
  private substituteType(typeId: TypeId, substs: Substs): TypeId {
    const repr: TypeRepr = this.interner.resolve(typeId);
    const newRepr: TypeRepr = this.substituteTypeRepr(repr, substs);
    if (newRepr === repr) {
      return typeId;
    }
    return this.interner.intern(newRepr);
  }

  /**
   * Substitute `TypeVar` references in a `TypeRepr`.
   *
   * @param repr   - The source TypeRepr.
   * @param substs - The substitution map.
   * @returns The substituted TypeRepr (or the same object if no substitution occurred).
   */
  private substituteTypeRepr(repr: TypeRepr, substs: Substs): TypeRepr {
    if (repr.kind === "TypeVar") {
      const replacement: TypeId | undefined = substs.types.get(repr.id);
      if (replacement !== undefined) {
        return this.interner.resolve(replacement);
      }
      return repr;
    }
    if (repr.kind === "Ref") {
      const newInner: TypeId = this.substituteType(repr.inner, substs);
      if (newInner === repr.inner) {
        return repr;
      }
      return { kind: "Ref", inner: newInner, mutable: repr.mutable };
    }
    if (repr.kind === "Ptr") {
      const newInner: TypeId = this.substituteType(repr.inner, substs);
      if (newInner === repr.inner) {
        return repr;
      }
      return { kind: "Ptr", inner: newInner };
    }
    if (repr.kind === "Tuple") {
      const newElems: TypeId[] = repr.elems.map((t: TypeId) => this.substituteType(t, substs));
      const changed: boolean = newElems.some((t: TypeId, i: number) => t !== repr.elems[i]);
      if (!changed) {
        return repr;
      }
      return { kind: "Tuple", elems: newElems };
    }
    if (repr.kind === "Array") {
      const newElem: TypeId = this.substituteType(repr.elem, substs);
      if (newElem === repr.elem) {
        return repr;
      }
      return { kind: "Array", elem: newElem, length: repr.length };
    }
    if (repr.kind === "Span") {
      const newElem: TypeId = this.substituteType(repr.elem, substs);
      if (newElem === repr.elem) {
        return repr;
      }
      return { kind: "Span", elem: newElem };
    }
    if (repr.kind === "Fn") {
      const newParams: TypeId[] = repr.params.map((t: TypeId) => this.substituteType(t, substs));
      const newRet: TypeId = this.substituteType(repr.ret, substs);
      const newRaises: TypeId[] = repr.raises.map((t: TypeId) => this.substituteType(t, substs));
      const changed: boolean =
        newRet !== repr.ret ||
        newParams.some((t: TypeId, i: number) => t !== repr.params[i]) ||
        newRaises.some((t: TypeId, i: number) => t !== repr.raises[i]);
      if (!changed) {
        return repr;
      }
      return { kind: "Fn", params: newParams, ret: newRet, raises: newRaises };
    }
    if (repr.kind === "Sum") {
      const newArms: TypeId[] = repr.arms.map((t: TypeId) => this.substituteType(t, substs));
      const changed: boolean = newArms.some((t: TypeId, i: number) => t !== repr.arms[i]);
      if (!changed) {
        return repr;
      }
      return { kind: "Sum", arms: newArms };
    }
    if (
      repr.kind === "Struct" ||
      repr.kind === "Enum" ||
      repr.kind === "Union" ||
      repr.kind === "Opaque"
    ) {
      const newArgs: TypeId[] = repr.args.map((t: TypeId) => this.substituteType(t, substs));
      const changed: boolean = newArgs.some((t: TypeId, i: number) => t !== repr.args[i]);
      if (!changed) {
        return repr;
      }
      return { kind: repr.kind, defId: repr.defId, args: newArgs };
    }
    if (repr.kind === "StructRecord") {
      const newFields: Map<string, TypeId> = new Map();
      let changed: boolean = false;
      for (const [n, t] of repr.fields) {
        const newT: TypeId = this.substituteType(t, substs);
        if (newT !== t) {
          changed = true;
        }
        newFields.set(n, newT);
      }
      if (!changed) {
        return repr;
      }
      return { kind: "StructRecord", fields: newFields, open: repr.open };
    }
    if (repr.kind === "EnumVariant") {
      // An isolated variant carries the parent enum's type arguments
      // (Spec §6.6); a polymorphic body (`return Shape.circle(v)` in
      // `wrap[T]`) mints EnumVariant reprs whose args mention the
      // function's own generic parameters. Skipping substitution left
      // template TypeVars in the monomorphized copy's local types —
      // a fail-closed F0907 at codegen.
      const newArgs: TypeId[] = repr.args.map((t: TypeId) => this.substituteType(t, substs));
      const changed: boolean = newArgs.some((t: TypeId, i: number) => t !== repr.args[i]);
      if (!changed) {
        return repr;
      }
      return {
        kind: "EnumVariant",
        enumDefId: repr.enumDefId,
        variantName: repr.variantName,
        args: newArgs,
      };
    }
    if (repr.kind === "Any") {
      // Any's interface instances carry TypeId args that may need substitution.
      return repr;
    }
    if (repr.kind === "Task") {
      const newResult: TypeId = this.substituteType(repr.result, substs);
      if (newResult === repr.result) {
        return repr;
      }
      return { kind: "Task", result: newResult };
    }
    if (repr.kind === "MutBypass") {
      const newInner: TypeId = this.substituteType(repr.inner, substs);
      if (newInner === repr.inner) {
        return repr;
      }
      return { kind: "MutBypass", inner: newInner };
    }
    if (repr.kind === "Maybe") {
      const newInner: TypeId = this.substituteType(repr.inner, substs);
      if (newInner === repr.inner) {
        return repr;
      }
      return { kind: "Maybe", inner: newInner };
    }
    return repr;
  }

  /**
   * LSWR queries required to stamp this instantiation (Master Plan §15.1).
   * The Driver provider `ctx.demand`s `lswr_resolve` for each query at
   * generic call sites that bind a `(T, Interface)` witness — not for
   * every `conform` in Σ.
   *
   * @param defId    - Function being specialized.
   * @param substs   - Concrete substitutions.
   * @param callSpan - Originating call-site span.
   * @returns Queries (and stamp type-args) to demand; empty when no bound applies.
   */
  public lswrQueriesForInstantiation(
    defId: DefId,
    substs: Substs,
    callSpan?: SourceSpan,
  ): readonly { readonly query: LswrQuery; readonly typeArgs: readonly TypeId[] }[] {
    const sig: Signature = this.signatureChecker.signatureOf(defId);
    const queries: { readonly query: LswrQuery; readonly typeArgs: readonly TypeId[] }[] = [];
    const span: SourceSpan = callSpan ?? SYNTHETIC_SPAN;
    // Name-derived-callee audit — identity-first clause
    // resolution. `resolvedWhereClauses` carry the declaring-scope TypeIds
    // for BOTH positions (Phase 5 `resolveWhereClausesInCurrentScope`), so
    // the generic-parameter LHS is substituted by identity and the bound
    // interface RHS is peeled by identity: no Σ name search participates
    // in target/iface selection at all. The parallel AST Bound clause
    // (aligned by Bound order on both sides — Bound maps 1:1 and in order
    // onto the resolved form; `Expr` clauses are dropped by both) is kept
    // only as `ifaceTypeNode`, which parameterized-interface witness
    // matching needs for argument discrimination. Signatures without the
    // resolved form (AMU-primed) keep the hardened node fallback below.
    const resolvedClauses: readonly ResolvedWhereClause[] = sig.resolvedWhereClauses ?? [];
    if (resolvedClauses.length > 0) {
      const astBoundClauses: Extract<WhereClause, { kind: "Bound" }>[] = [];
      for (const wc of sig.whereClauses) {
        if (wc.kind === "Bound") {
          astBoundClauses.push(wc);
        }
      }
      let boundIdx: number = 0;
      for (const clause of resolvedClauses) {
        if (clause.kind !== "Bound") {
          continue;
        }
        const astClause: Extract<WhereClause, { kind: "Bound" }> | undefined =
          astBoundClauses[boundIdx];
        boundIdx += 1;
        // The only shape the previous path ever served: a generic
        // parameter LHS bound at this instantiation. A concrete LHS
        // (`Money: Greet`) was skipped by the substs lookup before any
        // query fired — preserve that exactly (an uninstantiated
        // declaration-site bound is an obligation on further
        // instantiation, Spec §11.2, not a provable Σ query here).
        const lhsRepr: TypeRepr = this.interner.resolve(clause.lhs);
        if (lhsRepr.kind !== "TypeVar") {
          continue;
        }
        const lhsConcrete: TypeId = this.substituteType(clause.lhs, substs);
        if (lhsConcrete === clause.lhs) {
          continue;
        }
        const targetDefId: DefId = this.typeIdToDefId(lhsConcrete);
        if ((targetDefId as number) === 0) {
          continue;
        }
        const ifaceDefId: DefId = this.typeIdToDefId(clause.rhs);
        if ((ifaceDefId as number) === 0) {
          continue;
        }
        // The bound must name a real interface (the resolved RHS is
        // `Opaque{defId}` for interface names; a non-interface RHS never
        // produced a query on the old path and must not start to).
        const ifaceEntry: SymbolEntry | undefined =
          this.signatureChecker.defTableRef.lookup(ifaceDefId);
        if (ifaceEntry === undefined || ifaceEntry.kind !== "interface") {
          continue;
        }
        queries.push({
          query: {
            target: targetDefId,
            iface: ifaceDefId,
            span,
            ...(astClause !== undefined ? { ifaceTypeNode: astClause.rhs } : {}),
          },
          typeArgs: [lhsConcrete],
        });
      }
      return queries;
    }
    for (const clause of sig.whereClauses) {
      if (clause.kind !== "Bound") {
        continue;
      }
      // Clause LHS: a generic parameter (`T: I`) resolves through the
      // callee's own generic-parameter list — the canonical DefIds live
      // there, and Σ name search cannot see a type literally named "T".
      // A concrete LHS (`Money: Greet`) keeps the Σ target-name search.
      const genericParamRes: LookupResult<DefId> = this.genericParamDefIdForNode(sig, clause.lhs);
      const targetDefIdRes: LookupResult<DefId> = genericParamRes.ok
        ? genericParamRes
        : this.resolveTypeNodeToDefId(clause.lhs);
      if (!targetDefIdRes.ok) {
        continue;
      }
      const targetDefId: DefId = targetDefIdRes.value;
      // Clause RHS: the bound INTERFACE's identity. Σ witnesses pin
      // interface DefIds by name (any witness for a transitively
      // imported interface proves the name's identity — and the bound
      // requires such a witness to exist for the bound to be
      // satisfiable). The previous code searched witness TARGET names
      // for the RHS, which could only resolve by coincidence.
      const ifaceDefIdRes: LookupResult<DefId> = this.interfaceDefIdForNodeName(clause.rhs);
      if (!ifaceDefIdRes.ok) {
        continue;
      }
      const ifaceDefId: DefId = ifaceDefIdRes.value;
      // The concrete instantiation supplies the target's identity. An
      // unsubstituted generic parameter is an obligation on
      // instantiations, not a provable witness query here (Spec §11.2)
      // — skip rather than query Σ for the generic param's own DefId.
      const concreteTypeId: TypeId | undefined = substs.types.get(targetDefId);
      if (concreteTypeId === undefined) {
        continue;
      }
      const concreteTargetDefId: DefId = this.typeIdToDefId(concreteTypeId);
      if ((concreteTargetDefId as number) === 0) {
        continue;
      }
      queries.push({
        query: {
          target: concreteTargetDefId,
          iface: ifaceDefId,
          span,
          ifaceTypeNode: clause.rhs,
        },
        typeArgs: [concreteTypeId],
      });
    }
    return queries;
  }

  /**
   * Resolve a where-clause LHS naming a generic parameter of the callee
   * (`T` in `T: I`) to that parameter's canonical DefId.
   *
   * The generic parameter's DefId is recorded in the signature's
   * `genericParams`; the defTable entry carries the parameter's source
   * name. Name matching is safe here because the candidate set is the
   * callee's OWN parameter list (not a global namespace).
   *
   * @param sig - The callee's signature.
   * @param ty  - The clause LHS type node.
   * @returns The generic parameter's DefId, or `NotFound`.
   */
  private genericParamDefIdForNode(
    sig: Signature,
    ty: import("../phase3_parser/AstNodes").TypeNode,
  ): LookupResult<DefId> {
    if (ty.kind !== "Path" || ty.path.segments.length !== 1) {
      return notFound<DefId>();
    }
    const name: string = ty.path.segments[0]!.name;
    for (const gp of sig.genericParams) {
      const entry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(gp);
      if (entry !== undefined && entry.name === name) {
        return ok<DefId, NotFound>(gp);
      }
    }
    return notFound<DefId>();
  }

  /**
   * Resolve a where-clause RHS naming a bound interface (`I` in `T: I`,
   * with optional type arguments) to that interface's DefId.
   *
   * The interface identity is pinned through the conformance
   * environment: a witness whose interface's source name matches proves
   * the name's DefId (the clause is only meaningful when such a
   * conformance exists — the bound's whole purpose is to require one).
   * With the transitive Σ merge the environment holds every
   * transitively imported interface's witnesses, so cross-package
   * bounds resolve here too. Distinct interface DefIds sharing one
   * source name are ambiguous — `null` (fail-closed), never a guess.
   *
   * @param ty - The clause RHS type node.
   * @returns The interface's DefId, or `NotFound`.
   */
  private interfaceDefIdForNodeName(
    ty: import("../phase3_parser/AstNodes").TypeNode,
  ): LookupResult<DefId> {
    if (ty.kind !== "Path" || ty.path.segments.length === 0) {
      return notFound<DefId>();
    }
    const name: string = ty.path.segments[ty.path.segments.length - 1]!.name;
    let found: DefId | undefined;
    for (const witness of this.conformanceEnv.all) {
      const entry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(
        witness.interfaceType,
      );
      if (entry === undefined || entry.name !== name) {
        continue;
      }
      if (found !== undefined && found !== witness.interfaceType) {
        // Two distinct interfaces share this source name in scope —
        // the bound is ambiguous; do not guess.
        return notFound<DefId>();
      }
      found = witness.interfaceType;
    }
    if (found === undefined) {
      return notFound<DefId>();
    }
    return ok<DefId, NotFound>(found);
  }

  /**
   * Resolve the deferred `using conform from m` extractions registered
   * for `defId` (Spec §11.4.6 #4) against THIS instantiation's concrete
   * substitutions, and pin each resolved carried witness with a
   * span-scoped LSWR mask.
   *
   * For each extraction `(K, I)`:
   *  1. Substitute `K` → its concrete type argument. An unsubstituted
   *     parameter (further-instantiation obligation, Spec §11.2) is
   *     skipped — the same discipline as the where-bound stamp queries.
   *  2. Resolve `(concrete K, I)` through LSWR under the declaration
   *     site's masks, narrowed by the bound's own type node exactly
   *     like the where-bound query. This resolution IS the carried
   *     witness: the existential the enclosing declaration received
   *     for the bound (§11.4.6 #1 opaque acceptance) — the instance's
   *     stamp was constructed from it.
   *  3. On `Unique`, register the instance's stamp via the
   *     `WitnessStamper` (the extraction materializes the instance's
   *     carried-stamp identity) and push a mask restricted to the
   *     directive's textual block range. On `Ambiguous`/`None` the
   *     resolver's loud `E0801`/`E0802` at the directive's span is the
   *     failure — the directive cannot bind a witness that Σ cannot
   *     name, and a silent unbound disambiguation is forbidden
   *     (§11.4.2 #3).
   *
   * @param defId  - The generic declaration being stamped.
   * @param substs - This instantiation's concrete substitutions.
   */
  private applyCarriedWitnessExtractions(defId: DefId, substs: Substs): void {
    const extractions: readonly CarriedWitnessExtraction[] =
      this.carriedWitnessExtractionsByDef.get(defId) ?? [];
    for (const extraction of extractions) {
      const concreteType: TypeId | undefined = substs.types.get(extraction.paramDefId);
      if (concreteType === undefined) {
        // Unsubstituted parameter: the bound is an obligation on
        // further instantiation, not a provable query here.
        continue;
      }
      const targetDefId: DefId = this.typeIdToDefId(concreteType);
      if ((targetDefId as number) === 0) {
        // Non-nominal concrete argument: the same shape the where-bound
        // stamp query skips (no Σ key exists for it).
        continue;
      }
      const extractionKey: string = `${defId as number}|${extraction.paramDefId as number}|${extraction.ifaceDefId as number}|${targetDefId as number}`;
      // The resolution is deterministic (fixed Σ + declaration-site
      // masks): a shape that already failed stays failed, a shape that
      // already resolved is already pinned — neither re-resolves, so
      // repeated stampings of the enclosing generic never multiply
      // diagnostics or masks.
      if (
        this.reportedExtractionFailures.has(extractionKey) ||
        this.resolvedExtractionKeys.has(extractionKey)
      ) {
        continue;
      }
      const resolution: LswrResolution = this.lswrResolver.resolve({
        target: targetDefId,
        iface: extraction.ifaceDefId,
        span: extraction.directiveSpan,
        ifaceTypeNode: extraction.ifaceTypeNode,
      });
      if (resolution.kind === "Unique") {
        // Materialize the instance's carried stamp (§11.4.4): the
        // extraction pins the (concrete target, witness) pair that the
        // instance's construction stamp was derived from.
        this.witnessStamper.stamp(
          targetDefId,
          [concreteType],
          extraction.ifaceDefId,
          resolution.witness.id,
        );
        this.lswrResolver.pushMask(
          targetDefId,
          extraction.ifaceDefId,
          resolution.witness.id,
          true,
          {
            file: extraction.directiveSpan.file,
            startLine: extraction.directiveSpan.line,
            startColumn: extraction.directiveSpan.column,
            endLine: extraction.listEndLine,
            endColumn: extraction.listEndColumn,
          },
        );
        this.resolvedExtractionKeys.add(extractionKey);
        continue;
      }
      // Ambiguous / None: the resolver already emitted the loud E0801 /
      // E0802 at the directive's span — the directive cannot bind a
      // witness Σ cannot name, and an unbound disambiguation is
      // forbidden (§11.4.2 #3). Record the failure so subsequent stampings
      // do not repeat it.
      this.reportedExtractionFailures.add(extractionKey);
    }
  }

  /**
   * Stamp the instantiation with the resolved witness (if any interface
   * bound is declared on the generic function).
   *
   * Per §11.4.4, each monomorphized generic instantiation records the
   * UUID of the witness used. This is what enables `HashMap[String]<HashA>`
   * to be a different type from `HashMap[String]<HashB>`.
   *
   * @param defId    - The DefId of the function being monomorphized.
   * @param substs   - The substitution map.
   * @param callSpan - The originating call-site's SourceSpan (if available).
   * @returns The `WitnessStamp`, or `null` if no interface bound applies.
   */
  private stampInstantiation(
    defId: DefId,
    substs: Substs,
    callSpan?: SourceSpan,
  ): WitnessStamp | null {
    let resolvedStamp: WitnessStamp | null = null;
    for (const entry of this.lswrQueriesForInstantiation(defId, substs, callSpan)) {
      const resolution: LswrResolution = this.lswrResolver.resolve(entry.query);
      if (resolution.kind === "Unique") {
        const stamped: StampedInstance = this.witnessStamper.stamp(
          entry.query.target,
          [...entry.typeArgs],
          entry.query.iface,
          resolution.witness.id,
        );
        resolvedStamp = stamped.stamp;
      } else if (resolution.kind === "Ambiguous" || resolution.kind === "None") {
        resolvedStamp = ERROR_WITNESS_STAMP;
      }
    }
    return resolvedStamp;
  }

  /**
   * Resolve a `TypeNode` (from a `where` clause) to its `DefId`, if it
   * is a path type whose first segment resolves to a top-level
   * declaration. Returns `NotFound` for non-path types or unresolved
   * paths.
   *
   * @param ty - The type node.
   * @returns The DefId, or `NotFound`.
   */
  private resolveTypeNodeToDefId(
    ty: import("../phase3_parser/AstNodes").TypeNode,
  ): LookupResult<DefId> {
    if (ty.kind !== "Path") {
      return notFound<DefId>();
    }
    if (ty.path.segments.length === 0) {
      return notFound<DefId>();
    }
    // Name-derived-callee audit: this node-based fallback is
    // the LAST resort for signatures that carry no resolved clause form
    // (AMU-primed). Even so, first-match-wins over Σ is not acceptable:
    // two distinct nominal types sharing one source name (different
    // modules) must never be disambiguated by iteration order. Collect
    // every distinct target DefId whose name matches; >1 distinct match
    // is ambiguous — fail closed, never guess (the same discipline as
    // `interfaceDefIdForNodeName`).
    const firstName: string = ty.path.segments[0]!.name;
    let found: DefId | undefined;
    for (const witness of this.conformanceEnv.all) {
      const symEntry = this.signatureChecker.defTableRef.lookup(witness.targetType);
      if (symEntry === undefined || symEntry.name !== firstName) {
        continue;
      }
      if (found !== undefined && found !== witness.targetType) {
        // Two distinct target types share this source name in scope —
        // the clause LHS is ambiguous; do not guess.
        return notFound<DefId>();
      }
      found = witness.targetType;
    }
    if (found === undefined) {
      return notFound<DefId>();
    }
    return ok<DefId, NotFound>(found);
  }

  /**
   * Map a `TypeId` to its nominal `DefId`, if the underlying `TypeRepr`
   * is a Struct / Enum / Union / Opaque type. Returns the `Error` DefId
   * sentinel (0) for non-nominal types.
   *
   * @param typeId - The TypeId.
   * @returns The DefId, or `0` for non-nominal types.
   */
  private typeIdToDefId(typeId: TypeId): DefId {
    const repr: TypeRepr = this.interner.resolve(typeId);
    if (
      repr.kind === "Struct" ||
      repr.kind === "Enum" ||
      repr.kind === "Union" ||
      repr.kind === "Opaque"
    ) {
      return repr.defId;
    }
    return 0 as DefId;
  }

  /**
   * Detect nested generic call sites in a substituted MIR body. A
   * generic call site is a `Call` instruction whose callee (encoded as
   * a `Const` operand of kind `Int`) has generic parameters in its
   * signature.
   *
   * Each detected call site is recorded in `this.callSites` so the
   * driver can demand monomorphization for it.
   *
   * @param callerDefId - The DefId of the function containing the calls.
   * @param body        - The substituted MIR body to scan.
   * @returns The number of nested generic call sites detected.
   */
  private detectNestedGenericCallSites(callerDefId: DefId, body: MirBody): number {
    let count: number = 0;
    for (const block of body.blocks) {
      for (let instrIdx: number = 0; instrIdx < block.instructions.length; instrIdx += 1) {
        const instr: MirInstr = block.instructions[instrIdx]!;
        if (instr.kind !== "Call") {
          continue;
        }
        const calleeDefId: DefId | null = this.extractCalleeDefId(instr.func);
        if (calleeDefId === null) {
          continue;
        }
        const calleeSig: Signature = this.signatureChecker.signatureOf(calleeDefId);
        if (calleeSig.genericParams.length === 0) {
          continue;
        }
        // Spec §6.9.1 / Master Plan §17.8: an interface-method call whose
        // receiver is an EXISTENTIAL (`any I`) dispatches dynamically
        // through the conformance vtable. The callee is the interface
        // method's stub DefId, whose signature carries the interface's
        // generic params — so a generic-interface method's stub
        // (`Producer[T]::produce`) looks exactly like a generic callee
        // here. Recording the site demands `monomorphize(stub, …)` →
        // `mir_of(stub)` → E0001 "no FunDecl registered": the stub has
        // no body, and no static specialization of it exists (the
        // receiver's concrete type is erased). Existential dispatch
        // lowers at C codegen (`lowerCall`'s vtable route with
        // type-erased `void*` slots), so the site must not be recorded.
        if (this.isExistentialDispatchSite(calleeDefId, instr, body)) {
          continue;
        }
        count += 1;
        this.callSites.push({
          callerDefId,
          calleeDefId,
          calleeGenericParams: calleeSig.genericParams,
          span: instr.span ?? SYNTHETIC_SPAN,
          blockId: block.id,
          instrIdx,
        });
      }
    }
    return count;
  }

  /**
   * Whether a `Call` is an existential (Spec §6.9.1) vtable dispatch.
   *
   * The call is an existential dispatch iff the callee is an interface
   * method (its `SymbolEntry.parentModule` resolves to an interface —
   * the same parent-link contract C codegen's `lowerCall` uses to
   * select the vtable route) AND the receiver operand's type strips
   * (Ref / Ptr / MutBypass) to an `Any` existential.
   *
   * @param calleeDefId - The Call's resolved callee DefId.
   * @param instr       - The Call instruction.
   * @param body        - The enclosing MIR body (receiver type lookup).
   * @returns `true` when the call dispatches dynamically.
   */
  private isExistentialDispatchSite(
    calleeDefId: DefId,
    instr: Extract<MirInstr, { kind: "Call" }>,
    body: MirBody,
  ): boolean {
    const entry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(calleeDefId);
    if (entry === undefined || entry.parentModule === null) {
      return false;
    }
    const parent: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(
      entry.parentModule,
    );
    if (parent === undefined || parent.kind !== "interface") {
      return false;
    }
    if (instr.args.length === 0) {
      return false;
    }
    const recvTypeId: TypeId = this.operandTypeId(instr.args[0]!, body);
    const stripped: TypeId = this.stripWrappers(recvTypeId);
    return this.interner.resolve(stripped).kind === "Any";
  }

  /**
   * Extract a callee's `DefId` from a `Call` instruction's `func`
   * operand. Per `CfgBuilder.lowerCallExpr`, the callee DefId is
   * encoded as a `Const` operand of kind `GlobalRef` (or legacy `Int`).
   *
   * @param func - The `func` operand.
   * @returns The DefId, or `null` if the operand is not a static callee.
   */
  private extractCalleeDefId(func: Operand): DefId | null {
    if (func.kind !== "Const") {
      const value: DefId | null = null;
      return value;
    }
    if (func.value.kind === "GlobalRef") {
      return func.value.defId;
    }
    if (func.value.kind !== "Int") {
      const value: DefId | null = null;
      return value;
    }
    // Legacy Int encoding: CfgBuilder may still produce Int for
    // some paths (e.g. AMU-loaded MIR). Normalize for DefTable.
    const n: number = Number(func.value.value);
    if (!Number.isSafeInteger(n) || n < 0) {
      const value: DefId | null = null;
      return value;
    }
    return n as DefId;
  }

  /**
   * Collect generic `Call` sites in `body` (Master Plan §15.4). The
   * Driver query provider demands `monomorphize` for each site; this
   * method does not specialize.
   *
   * @param callerDefId - Function containing the calls.
   * @param body        - MIR body to scan (source or already substituted).
   * @returns Newly detected sites in this scan.
   */
  public collectGenericCallSites(callerDefId: DefId, body: MirBody): readonly GenericCallSite[] {
    const before: number = this.callSites.length;
    this.detectNestedGenericCallSites(callerDefId, body);
    return this.callSites.slice(before);
  }

  /**
   * Infer the substitution map for a generic call site by binding
   * the callee's generic parameters to concrete argument types.
   *
   * `Self` (Spec §6.9) is taken from the receiver (first argument)
   * after stripping Ref/Ptr/MutBypass wrappers. Remaining type
   * parameters are unified from each parameter TypeRepr against the
   * corresponding argument type. Where-clause `Self: Iface` bounds
   * populate the witness substitution via Σ (Master Plan §15.1 / §15.4).
   *
   * @param site       - The generic call site.
   * @param sourceBody - Optional MIR body to read argument types from
   *                     (substituted MonoIr). Defaults to source `mir_of`.
   * @returns The inferred substitution map.
   */
  public inferSubstsFromCallSite(site: GenericCallSite, sourceBody?: MirBody): Substs {
    let body: MirBody | null = sourceBody ?? null;
    if (body === null) {
      const callerMir: MirOfResult = this.borrowChecker.mirOf(site.callerDefId);
      if (callerMir.mir.body === null) {
        return emptySubsts();
      }
      body = callerMir.mir.body;
    }
    const callerBody: MirBody = body;
    // Locate the EXACT call site by (blockId, instrIdx) rather than scanning
    // for the first matching callee. A single caller may invoke the same
    // generic callee with different type arguments at multiple sites; the
    // first-match scan would silently bind every site's type arguments
    // from the first call, producing wrong specializations.
    const block: BasicBlock | undefined = callerBody.blocks.find(
      (b: BasicBlock) => b.id === site.blockId,
    );
    let argTypes: TypeId[] = [];
    let resultTypeId: TypeId | undefined = undefined;
    let calleeFnType: TypeId | undefined = undefined;
    if (block !== undefined && site.instrIdx < block.instructions.length) {
      const instr: MirInstr = block.instructions[site.instrIdx]!;
      if (instr.kind === "Call") {
        const callee: DefId | null = this.extractCalleeDefId(instr.func);
        if (callee === site.calleeDefId) {
          argTypes = instr.args.map((op: Operand) => this.operandTypeId(op, callerBody));
          resultTypeId = this.localTypeId(instr.dest.local, callerBody);
          const fnTypeRes: LookupResult<TypeId> = this.globalRefTypeOf(instr.func);
          if (fnTypeRes.ok) {
            calleeFnType = fnTypeRes.value;
          }
        }
      }
    }
    // Defensive fallback: if the recorded locator no longer resolves (e.g.
    // the caller's MIR was re-lowered after the call site was detected),
    // fall back to the first-match scan so we still produce SOME
    // substitution rather than an empty one.
    if (argTypes.length === 0 && calleeFnType === undefined) {
      for (const fb of callerBody.blocks) {
        let found: boolean = false;
        for (const instr of fb.instructions) {
          if (instr.kind !== "Call") {
            continue;
          }
          const callee: DefId | null = this.extractCalleeDefId(instr.func);
          if (callee === site.calleeDefId) {
            argTypes = instr.args.map((op: Operand) => this.operandTypeId(op, callerBody));
            resultTypeId = this.localTypeId(instr.dest.local, callerBody);
            const fnTypeRes: LookupResult<TypeId> = this.globalRefTypeOf(instr.func);
            if (fnTypeRes.ok) {
              calleeFnType = fnTypeRes.value;
            }
            found = true;
            break;
          }
        }
        if (found) {
          break;
        }
      }
    }
    return this.inferSubstsFromArgTypes(
      site.calleeDefId,
      argTypes,
      site.calleeGenericParams,
      resultTypeId,
      calleeFnType,
    );
  }

  /**
   * TypeId carried on a `GlobalRef` func operand.
   *
   * @param func - Call `func` operand.
   * @returns The GlobalRef type, or `NotFound` when the operand is not a GlobalRef.
   */
  private globalRefTypeOf(func: Operand): LookupResult<TypeId> {
    if (func.kind === "Const" && func.value.kind === "GlobalRef") {
      return ok(func.value.type);
    }
    return notFound<TypeId>();
  }

  /**
   * Infer `Substs` for `monomorphize(DefId, Substs)` from concrete
   * argument TypeIds (Master Plan §15.4). Used by Phase 10 when
   * demanding specializations at call sites.
   *
   * @param calleeDefId    - Generic callee DefId.
   * @param argTypes       - Concrete argument types (receiver first).
   * @param genericParams  - Optional explicit generic param list
   *                         (defaults to the callee signature's).
   * @param resultTypeId   - Optional call destination type.
   * @param calleeFnType   - Optional `GlobalRef.type` encoding explicit
   *                         generic args from the MIR Call func operand.
   * @returns Inferred substitution map.
   */
  public inferSubstsFromArgTypes(
    calleeDefId: DefId,
    argTypes: readonly TypeId[],
    genericParams?: readonly DefId[],
    resultTypeId?: TypeId,
    calleeFnType?: TypeId,
  ): Substs {
    const types: TypeSubst = new Map();
    const consts: ConstSubst = new Map();
    const witnesses: WitnessSubst = new Map();
    const calleeSig: Signature = this.signatureChecker.signatureOf(calleeDefId);
    const gps: readonly DefId[] = genericParams ?? calleeSig.genericParams;
    for (const gp of gps) {
      const entry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(gp);
      if (entry !== undefined && entry.name === "Self" && argTypes.length > 0) {
        types.set(gp, this.stripWrappers(argTypes[0]!));
      }
    }
    for (let i: number = 0; i < calleeSig.params.length && i < argTypes.length; i += 1) {
      this.unifyTypeVarsInto(calleeSig.params[i]!.ty, this.interner.resolve(argTypes[i]!), types);
    }
    // Also unify the declared return type against the call's destination
    // type — required when type params appear only in the result
    // (e.g. `with_c_path[R](...)` where R is not recoverable from a
    // closure argument whose MIR type is still Error / opaque).
    if (resultTypeId !== undefined && calleeSig.returnType !== null) {
      let destRepr: TypeRepr = this.interner.resolve(resultTypeId);
      // `async fun f[T]() -> T` is declared with return `T` but a
      // `spawn`/`await` dest local is `Task[T]` (builtin or `struct Task`).
      // Bind `T` to the payload, not the Task wrapper.
      if (calleeSig.returnType.kind === "TypeVar") {
        if (destRepr.kind === "Task") {
          destRepr = this.interner.resolve(destRepr.result);
        } else if (
          (destRepr.kind === "Struct" || destRepr.kind === "Opaque") &&
          destRepr.args.length > 0
        ) {
          const destEntry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(
            destRepr.defId,
          );
          if (destEntry !== undefined && destEntry.name === "Task") {
            destRepr = this.interner.resolve(destRepr.args[0]!);
          }
        }
      }
      this.unifyTypeVarsInto(calleeSig.returnType, destRepr, types);
    }
    const extendTarget: DefId | undefined =
      this.signatureChecker.extendMethodToTypeMap.get(calleeDefId);
    if (extendTarget !== undefined) {
      const targetSig: Signature = this.signatureChecker.signatureOf(extendTarget);
      // Bind the extended type's generic params from the receiver's
      // concrete type args (e.g. Drop of `Heap[i32]` → T=i32 for
      // `conform Heap to Finalizer::finalize`).
      if (argTypes.length > 0 && targetSig.genericParams.length > 0) {
        const recvRepr: TypeRepr = this.interner.resolve(this.stripWrappers(argTypes[0]!));
        if (
          (recvRepr.kind === "Struct" ||
            recvRepr.kind === "Enum" ||
            recvRepr.kind === "Union" ||
            recvRepr.kind === "Opaque") &&
          recvRepr.defId === extendTarget
        ) {
          const n: number = Math.min(targetSig.genericParams.length, recvRepr.args.length);
          for (let i: number = 0; i < n; i += 1) {
            const gp: DefId = targetSig.genericParams[i]!;
            if (!types.has(gp)) {
              types.set(gp, recvRepr.args[i]!);
            }
          }
        } else {
          this.bindIntrinsicTypeArgs(extendTarget, targetSig, recvRepr, types);
        }
      }
      if (targetSig.kind === "interface") {
        let selfTid: TypeId | undefined = undefined;
        for (const gp of gps) {
          const entry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(gp);
          if (entry !== undefined && entry.name === "Self") {
            selfTid = types.get(gp);
            break;
          }
        }
        if (selfTid !== undefined) {
          const concreteDefId: LookupResult<DefId> = this.typeDefIdOf(selfTid);
          if (concreteDefId.ok) {
            for (const w of this.conformanceEnv.all) {
              if (w.targetType === concreteDefId.value && w.interfaceType === extendTarget) {
                witnesses.set(w.interfaceType, w.id);
                break;
              }
            }
          }
        }
      }
    }
    if (calleeFnType !== undefined) {
      this.bindGenericArgsFromFnType(gps, calleeFnType, types, consts);
    }
    return { types, consts, witnesses };
  }

  /**
   * Recover explicit type / const generic arguments encoded on a Call
   * func `GlobalRef.type` (CfgBuilder `calleeInstantiationFnType`).
   *
   * An `Array` encoding is a const-generic integer (or bool 0/1) whose
   * value is `length`. Other TypeIds bind type parameters.
   *
   * @param gps    - Callee generic params in declaration order.
   * @param fnType - Encoded GlobalRef type.
   * @param types  - Type subst accumulator.
   * @param consts - Const subst accumulator.
   */
  private bindGenericArgsFromFnType(
    gps: readonly DefId[],
    fnType: TypeId,
    types: TypeSubst,
    consts: ConstSubst,
  ): void {
    const repr: TypeRepr = this.interner.resolve(fnType);
    if (repr.kind === "Void" || repr.kind === "Error") {
      return;
    }
    const slots: TypeId[] = repr.kind === "Tuple" ? [...repr.elems] : [fnType];
    const n: number = Math.min(gps.length, slots.length);
    for (let i: number = 0; i < n; i += 1) {
      const gp: DefId = gps[i]!;
      const slot: TypeId = slots[i]!;
      const slotRepr: TypeRepr = this.interner.resolve(slot);
      if (slotRepr.kind === "Void" || slotRepr.kind === "Error") {
        continue;
      }
      if (slotRepr.kind === "Array") {
        const elemRepr: TypeRepr = this.interner.resolve(slotRepr.elem);
        if (elemRepr.kind === "Primitive" && elemRepr.prim === "Bool") {
          consts.set(gp, { kind: "Bool", value: slotRepr.length !== 0n });
        } else {
          consts.set(gp, {
            kind: "Int",
            value: slotRepr.length,
            type: slotRepr.elem,
          });
        }
        continue;
      }
      if (!types.has(gp)) {
        types.set(gp, slot);
      }
    }
  }

  /**
   * Bind an extended type's generic params from a builtin intrinsic
   * receiver (`Task[T]`, `MutBypass[T]`, `Maybe[T]`, `Span[T]`).
   *
   * `conform Task to Finalizer` methods take `self: mut Self` where
   * `Self` is the builtin `Task` TypeRepr, not `struct Task[T]` with
   * populated `args`. Without this, `T` is missing from substs and
   * `Task[U32]::finalize` is reused for `Task[U64]` (Master Plan §15.4).
   *
   * @param extendTarget - DefId of the extended type.
   * @param targetSig    - Signature of the extended type.
   * @param recvRepr     - Unwrapped receiver type.
   * @param types        - Type subst accumulator.
   */
  private bindIntrinsicTypeArgs(
    extendTarget: DefId,
    targetSig: Signature,
    recvRepr: TypeRepr,
    types: TypeSubst,
  ): void {
    const entry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(extendTarget);
    if (entry === undefined || targetSig.genericParams.length === 0) {
      return;
    }
    const gp: DefId = targetSig.genericParams[0]!;
    if (types.has(gp)) {
      return;
    }
    if (entry.name === "Task" && recvRepr.kind === "Task") {
      types.set(gp, recvRepr.result);
      return;
    }
    if (entry.name === "MutBypass" && recvRepr.kind === "MutBypass") {
      types.set(gp, recvRepr.inner);
      return;
    }
    if (entry.name === "Maybe" && recvRepr.kind === "Maybe") {
      types.set(gp, recvRepr.inner);
      return;
    }
    if (entry.name === "Span" && recvRepr.kind === "Span") {
      types.set(gp, recvRepr.elem);
    }
  }

  /**
   * Strip Ref / Ptr / MutBypass wrappers, returning the inner TypeId.
   *
   * @param typeId - Possibly wrapped type.
   * @returns Innermost TypeId.
   */
  private stripWrappers(typeId: TypeId): TypeId {
    let cur: TypeId = typeId;
    let repr: TypeRepr = this.interner.resolve(cur);
    while (repr.kind === "Ref" || repr.kind === "Ptr" || repr.kind === "MutBypass") {
      cur = repr.inner;
      repr = this.interner.resolve(cur);
    }
    return cur;
  }

  /**
   * Unify TypeVars appearing in `paramRepr` against `argRepr`, writing
   * bindings into `types`.
   *
   * @param paramRepr - Parameter type (may contain TypeVars).
   * @param argRepr   - Concrete argument type.
   * @param types     - Substitution accumulator.
   */
  private unifyTypeVarsInto(paramRepr: TypeRepr, argRepr: TypeRepr, types: TypeSubst): void {
    if (paramRepr.kind === "Error" || argRepr.kind === "Error") {
      return;
    }
    if (paramRepr.kind === "TypeVar") {
      if (!types.has(paramRepr.id)) {
        // `stripWrappersRepr` already returns an interned TypeId.
        types.set(paramRepr.id, this.stripWrappersRepr(argRepr));
      }
      return;
    }
    // Unwrap MutBypass on the parameter side before Ref/Ptr auto-deref so
    // Self / type-arg inference sees the inner payload type.
    if (paramRepr.kind === "MutBypass") {
      const paramInner: TypeRepr = this.interner.resolve(paramRepr.inner);
      if (argRepr.kind === "MutBypass" || argRepr.kind === "Ref" || argRepr.kind === "Ptr") {
        this.unifyTypeVarsInto(paramInner, this.interner.resolve(argRepr.inner), types);
      } else {
        this.unifyTypeVarsInto(paramInner, argRepr, types);
      }
      return;
    }
    // Auto-deref through Ref/Ptr on either side (method receivers).
    if (paramRepr.kind === "Ref" || paramRepr.kind === "Ptr") {
      const paramInner: TypeRepr = this.interner.resolve(paramRepr.inner);
      if (argRepr.kind === "Ref" || argRepr.kind === "Ptr" || argRepr.kind === "MutBypass") {
        this.unifyTypeVarsInto(paramInner, this.interner.resolve(argRepr.inner), types);
      } else {
        this.unifyTypeVarsInto(paramInner, argRepr, types);
      }
      return;
    }
    if (argRepr.kind === "Ref" || argRepr.kind === "Ptr" || argRepr.kind === "MutBypass") {
      this.unifyTypeVarsInto(paramRepr, this.interner.resolve(argRepr.inner), types);
      return;
    }
    if (paramRepr.kind === "Maybe" && argRepr.kind === "Maybe") {
      this.unifyTypeVarsInto(
        this.interner.resolve(paramRepr.inner),
        this.interner.resolve(argRepr.inner),
        types,
      );
      return;
    }
    if (paramRepr.kind === "Span" && argRepr.kind === "Span") {
      this.unifyTypeVarsInto(
        this.interner.resolve(paramRepr.elem),
        this.interner.resolve(argRepr.elem),
        types,
      );
      return;
    }
    if (paramRepr.kind === "Task" && argRepr.kind === "Task") {
      this.unifyTypeVarsInto(
        this.interner.resolve(paramRepr.result),
        this.interner.resolve(argRepr.result),
        types,
      );
      return;
    }
    // Cross-unify user `struct Task[T]` / `Maybe[T]` / … with the
    // intrinsic TypeRepr variants produced by spawn / failable ops
    // (Master Plan §15.4 subst inference).
    if (this.unifyNominalIntrinsic(paramRepr, argRepr, types)) {
      return;
    }
    if (paramRepr.kind === "Fn" && argRepr.kind === "Fn") {
      const n: number = Math.min(paramRepr.params.length, argRepr.params.length);
      for (let i: number = 0; i < n; i += 1) {
        this.unifyTypeVarsInto(
          this.interner.resolve(paramRepr.params[i]!),
          this.interner.resolve(argRepr.params[i]!),
          types,
        );
      }
      this.unifyTypeVarsInto(
        this.interner.resolve(paramRepr.ret),
        this.interner.resolve(argRepr.ret),
        types,
      );
      const rn: number = Math.min(paramRepr.raises.length, argRepr.raises.length);
      for (let i: number = 0; i < rn; i += 1) {
        this.unifyTypeVarsInto(
          this.interner.resolve(paramRepr.raises[i]!),
          this.interner.resolve(argRepr.raises[i]!),
          types,
        );
      }
      return;
    }
    if (paramRepr.kind === "Array" && argRepr.kind === "Array") {
      this.unifyTypeVarsInto(
        this.interner.resolve(paramRepr.elem),
        this.interner.resolve(argRepr.elem),
        types,
      );
      return;
    }
    if (
      (paramRepr.kind === "Struct" ||
        paramRepr.kind === "Enum" ||
        paramRepr.kind === "Union" ||
        paramRepr.kind === "Opaque") &&
      argRepr.kind === paramRepr.kind &&
      paramRepr.defId === argRepr.defId
    ) {
      const n: number = Math.min(paramRepr.args.length, argRepr.args.length);
      for (let i: number = 0; i < n; i += 1) {
        this.unifyTypeVarsInto(
          this.interner.resolve(paramRepr.args[i]!),
          this.interner.resolve(argRepr.args[i]!),
          types,
        );
      }
    }
  }

  /**
   * Unify a nominal aggregate (`struct Task[T]`, `Maybe`, …) against the
   * matching intrinsic TypeRepr (`Task` / `Maybe` / `Span` / `MutBypass`)
   * so monomorphization can bind `T` when spawn / failable ops produce
   * intrinsics while method signatures use the user/core struct form.
   *
   * @param paramRepr - Parameter type.
   * @param argRepr   - Argument type.
   * @param types     - Substitution accumulator.
   * @returns `true` when a cross-form unification was performed.
   */
  private unifyNominalIntrinsic(paramRepr: TypeRepr, argRepr: TypeRepr, types: TypeSubst): boolean {
    const pair = (nominal: TypeRepr, intrinsic: TypeRepr): boolean => {
      if (
        (nominal.kind !== "Struct" &&
          nominal.kind !== "Enum" &&
          nominal.kind !== "Union" &&
          nominal.kind !== "Opaque") ||
        nominal.args.length === 0
      ) {
        return false;
      }
      const entry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(
        nominal.defId,
      );
      if (entry === undefined) {
        return false;
      }
      if (entry.name === "Task" && intrinsic.kind === "Task") {
        this.unifyTypeVarsInto(
          this.interner.resolve(nominal.args[0]!),
          this.interner.resolve(intrinsic.result),
          types,
        );
        return true;
      }
      if (entry.name === "Maybe" && intrinsic.kind === "Maybe") {
        this.unifyTypeVarsInto(
          this.interner.resolve(nominal.args[0]!),
          this.interner.resolve(intrinsic.inner),
          types,
        );
        return true;
      }
      if (entry.name === "Span" && intrinsic.kind === "Span") {
        this.unifyTypeVarsInto(
          this.interner.resolve(nominal.args[0]!),
          this.interner.resolve(intrinsic.elem),
          types,
        );
        return true;
      }
      if (entry.name === "MutBypass" && intrinsic.kind === "MutBypass") {
        this.unifyTypeVarsInto(
          this.interner.resolve(nominal.args[0]!),
          this.interner.resolve(intrinsic.inner),
          types,
        );
        return true;
      }
      return false;
    };
    if (pair(paramRepr, argRepr) || pair(argRepr, paramRepr)) {
      return true;
    }
    return false;
  }

  /**
   * Strip Ref/Ptr/MutBypass from a TypeRepr, returning the inner TypeId
   * (or the original repr re-interned).
   *
   * @param repr - Possibly wrapped type.
   * @returns Innermost TypeId.
   */
  private stripWrappersRepr(repr: TypeRepr): TypeId {
    let cur: TypeRepr = repr;
    while (cur.kind === "Ref" || cur.kind === "Ptr" || cur.kind === "MutBypass") {
      cur = this.interner.resolve(cur.inner);
    }
    return this.interner.intern(cur);
  }

  /**
   * Type of a MIR local (Master Plan §15.4 dest-type subst inference).
   *
   * @param localId - Place local id.
   * @param body    - Enclosing MIR body.
   * @returns The local's TypeId, or `{ kind: "Error" }` if missing.
   */
  private localTypeId(localId: number, body: MirBody): TypeId {
    for (const local of body.locals) {
      if (local.id === localId) {
        return local.type;
      }
    }
    return this.interner.intern({ kind: "Error" });
  }

  /**
   * Resolve the `TypeId` of an `Operand` using the enclosing MIR body's
   * local declarations (Master Plan §15.4 subst inference).
   *
   * @param op   - The operand.
   * @param body - Enclosing MIR body.
   * @returns The TypeId, or the `Error` type if not resolvable.
   */
  private operandTypeId(op: Operand, body: MirBody): TypeId {
    if (op.kind === "Const") {
      if (op.value.kind === "Int" || op.value.kind === "Float" || op.value.kind === "Null") {
        return op.value.type;
      }
      if (op.value.kind === "GlobalRef") {
        return op.value.type;
      }
      return this.interner.intern({ kind: "Error" });
    }
    const localId: number = op.place.local;
    for (const local of body.locals) {
      if (local.id === localId) {
        return local.type;
      }
    }
    return this.interner.intern({ kind: "Error" });
  }

  /**
   * All cached monomorphization results (Master Plan §16 MonoIr input).
   */
  public get allResults(): readonly MonoResult[] {
    return Array.from(this.sessionResultsByKey.values());
  }

  /**
   * Whether `substs` carries any type / const / witness bindings
   * (i.e. a true specialization, not an empty identity mono).
   *
   * @param substs - Substitution map.
   * @returns `true` when specialized.
   */
  public static isSpecialized(substs: Substs): boolean {
    return substs.types.size > 0 || substs.consts.size > 0 || substs.witnesses.size > 0;
  }

  /**
   * All monomorphization diagnostics detected so far.
   */
  public get diagnosticsRef(): readonly MonoDiagnostic[] {
    return this.diagnostics;
  }

  /**
   * All detected generic call sites.
   */
  public get callSitesRef(): readonly GenericCallSite[] {
    return this.callSites;
  }

  /**
   * Drop a session specialization index entry so `monomorphize` recomputes
   * after {@link Driver.invalidateKeysForCanonicalIds}.
   *
   * @param key - Interned `monomorphize` payload from {@link computeKey}.
   */
  public uncacheSpecialization(key: string): void {
    this.sessionResultsByKey.delete(key);
  }

  /**
   * Drop every session specialization of `defId`.
   *
   * @param defId - Source function DefId.
   */
  public uncacheSpecializationsForDefId(defId: DefId): void {
    const prefix: string = `${defId as number}:`;
    for (const key of [...this.sessionResultsByKey.keys()]) {
      if (key.startsWith(prefix)) {
        this.sessionResultsByKey.delete(key);
      }
    }
  }

  /**
   * The number of distinct specializations indexed this session
   * (Driver memo is the query cache; this is not a hit counter).
   */
  public get cachedCount(): number {
    return this.sessionResultsByKey.size;
  }

  /**
   * The number of AMU intercepts served from Section 5 IR blocks.
   */
  public get amuInterceptCountRef(): number {
    return this.amuInterceptCount;
  }

  /**
   * The number of distinct witnesses stamped.
   */
  public get stampedCount(): number {
    return this.witnessStamper.size;
  }
}

/**
 * Convert a {@link WitnessStamp} (`0x` + 32 hex chars) into the 16-byte
 * Witness UUID used by {@link CacheManager.recordWitnessStamp}.
 *
 * @param stamp - The deterministic witness stamp.
 * @returns A 16-byte UUID buffer.
 */
function witnessStampToUuidBytes(stamp: WitnessStamp): Uint8Array {
  const hex: string = stamp.startsWith("0x") ? stamp.slice(2) : stamp;
  const bytes: Uint8Array = new Uint8Array(16);
  for (let i: number = 0; i < 16; i++) {
    bytes[i] = Number.parseInt(hex.slice(i * 2, i * 2 + 2), 16) || 0;
  }
  return bytes;
}

/**
 * A single monomorphization diagnostic.
 */
export interface MonoDiagnostic {
  /** The diagnostic code. */
  readonly code: string;
  /** Human-readable message. */
  readonly message: string;
  /** The source span. */
  readonly span: SourceSpan;
  /** The DefId of the function being monomorphized when the error was detected. */
  readonly defId: DefId;
}
