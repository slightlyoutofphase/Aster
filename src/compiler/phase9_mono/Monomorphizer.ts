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
import type { SignatureChecker, Signature } from "../phase5_signature_type/SignatureCheck";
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
  Constant,
} from "../mir/MirNodes";
import type {
  ClosureCaptureMetadata,
  ClosureSiteMetadata,
  AsyncBlockSiteMetadata,
} from "../phase8_borrow/CfgBuilder";
import type { ConformanceEnv, WitnessId } from "../phase4_resolve/ConformanceEnv";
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
  /**
   * Optional lookup: DefId → home package identity hash for AMU reader
   * selection.
   */
  private packageHashForDef: ((defId: DefId) => bigint | null) | null;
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
   * Construct a `Monomorphizer`.
   *
   * @param interner         - The type interner.
   * @param signatureChecker - The signature checker.
   * @param borrowChecker    - The borrow checker (Phase 8).
   * @param lswrResolver     - The LSWR resolver.
   * @param witnessStamper   - The witness stamper.
   * @param conformanceEnv   - The module's conformance environment Σ.
   * @param amuCache         - Optional {@link CacheManager} for AMU intercepts.
   */
  public constructor(
    interner: TypeInterner,
    signatureChecker: SignatureChecker,
    borrowChecker: BorrowChecker,
    lswrResolver: LswrResolver,
    witnessStamper: WitnessStamper,
    conformanceEnv: ConformanceEnv,
    amuCache?: CacheManager,
  ) {
    this.interner = interner;
    this.signatureChecker = signatureChecker;
    this.borrowChecker = borrowChecker;
    this.lswrResolver = lswrResolver;
    this.witnessStamper = witnessStamper;
    this.conformanceEnv = conformanceEnv;
    this.amuInterceptCount = 0;
    this.amuCache = amuCache ?? null;
    this.packageHashForDef = null;
    this.typeRemapper = null;
    this.exportFinder = null;
  }

  /**
   * Attach the session {@link CacheManager} (and optional DefId→package-hash
   * lookup) so {@link tryAmuIntercept} can serve generic/`@inline` MIR from
   * AMU Section 5 (§14.3.1 / §18.5).
   *
   * @param cache - The cache manager owning hot/disk AMU readers.
   * @param packageHashForDef - Maps a DefId to its home package identity hash.
   */
  public setAmuCache(
    cache: CacheManager,
    packageHashForDef?: (defId: DefId) => bigint | null,
  ): void {
    this.amuCache = cache;
    this.packageHashForDef = packageHashForDef ?? null;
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
    const stamp: WitnessStamp | null = this.stampInstantiation(defId, substs, callSpan);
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
      (site: ClosureSiteMetadata): ClosureSiteMetadata => {
        const substBodyMir: MirBody = this.substituteMirBody(site.bodyMir, substs);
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
          bodyMir: substBodyMir,
        };
      },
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
    const packageHash: bigint | null =
      this.packageHashForDef !== null ? this.packageHashForDef(defId) : null;
    if (packageHash === null) {
      return false;
    }
    const readerResult: Result<AmuReader, AmuReaderLookupError> =
      this.amuCache.getReaderForPackage(packageHash);
    if (!readerResult.ok) {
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
    if (!exportEntryRes.ok || exportEntryRes.value.irBlockOffset === AMU_IR_BLOCK_SENTINEL) {
      return false;
    }
    const exportEntry: AmuExportEntry = exportEntryRes.value;
    const decodedRes: LookupResult<{ mir: MirFunction; types: AmuTypeNode[] }> =
      readerResult.value.readIrBlockAt(exportEntry.irBlockOffset);
    if (!decodedRes.ok) {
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
      closureSites: [],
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
    }));
    const newBlocks: BasicBlock[] = body.blocks.map((b: BasicBlock) => ({
      id: b.id,
      instructions: b.instructions.map((instr: MirInstr) => this.substituteInstr(instr, substs)),
    }));
    // Preserve the async `defer`-site registry (Spec §7.4 / Master Plan
    // §17.14) so deferred cleanup survives monomorphization. Dropping it
    // would silently strip `defer` semantics from every specialized copy
    // of a generic async function.
    if (body.deferSites !== undefined) {
      return {
        locals: newLocals,
        argCount: body.argCount,
        blocks: newBlocks,
        deferSites: body.deferSites,
      };
    }
    return {
      locals: newLocals,
      argCount: body.argCount,
      blocks: newBlocks,
    };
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
        return { kind: "Drop", place: instr.place };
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
    for (const clause of sig.whereClauses) {
      if (clause.kind !== "Bound") {
        continue;
      }
      const targetDefId: DefId | null = this.resolveTypeNodeToDefId(clause.lhs);
      const ifaceDefId: DefId | null = this.resolveTypeNodeToDefId(clause.rhs);
      if (targetDefId === null || ifaceDefId === null) {
        continue;
      }
      const concreteTypeId: TypeId | undefined = substs.types.get(targetDefId);
      const concreteTargetDefId: DefId =
        concreteTypeId !== undefined ? this.typeIdToDefId(concreteTypeId) : targetDefId;
      queries.push({
        query: {
          target: concreteTargetDefId,
          iface: ifaceDefId,
          span,
          ifaceTypeNode: clause.rhs,
        },
        typeArgs: concreteTypeId !== undefined ? [concreteTypeId] : [],
      });
    }
    return queries;
  }

  /**
   * Stamp the instantiation with the resolved witness (if any interface
   * bound is declared on the generic function).
   *
   * Per §11.4.4, each monomorphized generic instantiation records the
   * UUID of the witness used. This is what enables `HashMap[String]<HashA>`
   * to be a different type from `HashMap[String]<HashB>`.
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
   * declaration. Returns `null` for non-path types or unresolved paths.
   *
   * @param ty - The type node.
   * @returns The DefId, or `null`.
   */
  private resolveTypeNodeToDefId(ty: import("../phase3_parser/AstNodes").TypeNode): DefId | null {
    if (ty.kind !== "Path") {
      const value: DefId | null = null;
      return value;
    }
    if (ty.path.segments.length === 0) {
      const value: DefId | null = null;
      return value;
    }
    // For TypeNode paths in where clauses, we don't have direct access
    // to the binder's resolution here. We return the type's name-based
    // DefId via the signature checker's defTable (this is a best-effort
    // resolution; the LswrResolver's conformance env has the actual
    // registered witnesses).
    const firstName: string = ty.path.segments[0]!.name;
    // The conformance env's witnesses carry the actual target/interface
    // DefIds. We search the env for a witness whose target type's name
    // matches.
    for (const witness of this.conformanceEnv.all) {
      const symEntry = this.signatureChecker.defTableRef.lookup(witness.targetType);
      if (symEntry !== undefined && symEntry.name === firstName) {
        return witness.targetType;
      }
    }
    const value: DefId | null = null;
    return value;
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
   * after {@link Driver.invalidateKeysForCanonicalIds} (Issue 1).
   *
   * @param key - Interned `monomorphize` payload from {@link computeKey}.
   */
  public uncacheSpecialization(key: string): void {
    this.sessionResultsByKey.delete(key);
  }

  /**
   * Drop every session specialization of `defId` (Issue 1).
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
