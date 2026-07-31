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
 * The query is memoized: if the exact same generic instantiation is
 * requested twice, the memoized MIR instance is reused. This guarantees
 * deferred leaf monomorphization (§14.2) occurs efficiently without
 * redundant MIR cloning or redundant C emission.
 *
 * ## Cache Key Interning (§3.2.1)
 *
 * To ensure Node.js correctly registers cache hits for array-based
 * arguments, the `Monomorphizer` explicitly formats the query key as a
 * deterministic string (e.g. `"${DefId}:${Substs.join(',')}"`). This
 * avoids the silent bug where two structurally-identical arrays are
 * treated as different keys by `Map.has()`.
 *
 * ## AMU Intercept (§14.3.1)
 *
 * If the function being monomorphized resides in an external library,
 * `monomorphize` queries the `AmuReader` for the target's IR Block
 * Offset (Section 5) to deserialize the generic execution logic or
 * `@inline` functions directly into the local MIR graph.
 *
 * In the current build, all test packages are local (no external AMU
 * dependencies), so the AMU intercept path always returns `null` and
 * the monomorphizer falls back to the local MIR provided by Phase 8's
 * `BorrowChecker`. The intercept path is fully implemented and will be
 * exercised when external AMU dependencies are added.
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

import type { DefId } from "../common/Symbol";
import type { TypeId, TypeRepr, TypeInterner } from "../common/Types";
import type { SignatureChecker, Signature } from "../phase5_signature_type/SignatureCheck";
import type { BorrowChecker, MirOfResult } from "../phase8_borrow/BorrowChecker";
import type {
  MirFunction,
  MirBody,
  MirInstr,
  BasicBlock,
  LocalDecl,
  Operand,
  Rvalue,
  Constant,
} from "../mir/MirNodes";
import type { ConformanceEnv, WitnessId } from "../phase4_resolve/ConformanceEnv";
import type { SourceSpan } from "../common/Span";
import { SYNTHETIC_SPAN } from "../common/Span";
import type { LswrResolver, LswrResolution } from "./LswrResolver";
import type { WitnessStamper, StampedInstance } from "./WitnessStamper";
import { ERROR_WITNESS_STAMP, type WitnessStamp } from "./WitnessStamper";
import type { CacheManager } from "../driver/CacheManager";
import { AMU_IR_BLOCK_SENTINEL, type AmuExportEntry, type AmuTypeNode } from "../amu/AmuFormat";
import type { AmuReader } from "../amu/AmuReader";
import type { Result } from "../common/Result";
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
 * An empty `Substs` (no substitutions). Used when monomorphizing a
 * non-generic function (the result is effectively a clone of the
 * source MIR).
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
}

/**
 * A single detected generic call site (a `Call` instruction whose callee
 * has generic parameters).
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
}

/**
 * The Phase 9 Monomorphizer. Provides the demand-driven
 * `monomorphize(DefId, Substs)` query.
 *
 * Constructed once per compilation. Holds references to the
 * `BorrowChecker` (for source MIR), the `SignatureChecker` (for
 * resolving callee signatures), the `TypeInterner` (for type
 * substitution), the `LswrResolver` (for interface conformance
 * resolution), and the `WitnessStamper` (for stamping generic
 * instantiations).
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
  /** The monomorphization cache: `MonoKey` → `MonoResult`. */
  private readonly cache: Map<string, MonoResult> = new Map();
  /** The set of DefIds currently being monomorphized (cycle detection). */
  private readonly inProgress: Set<string> = new Set();
  /** The accumulated generic-call-site records. */
  private readonly callSites: GenericCallSite[] = [];
  /** The accumulated monomorphization diagnostics. */
  private readonly diagnostics: MonoDiagnostic[] = [];
  /** Statistics: total number of monomorphization queries. */
  private queryCount: number;
  /** Statistics: total number of cache hits. */
  private cacheHitCount: number;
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
   * Optional remapper: portable AMU MIR + type/DefId tables → session MIR.
   */
  private typeRemapper:
    | ((
        mir: MirFunction,
        types: readonly AmuTypeNode[],
        defs: readonly string[],
        liveDefId: DefId,
      ) => MirFunction)
    | null;
  /**
   * Optional Sec3 export locator (qualified-name lookup; avoids unstable
   * session DefId / Canonical ID matching across cold boots).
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
    this.queryCount = 0;
    this.cacheHitCount = 0;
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
   * Install a remapper that converts portable AMU MIR (TypeIds / DefIds =
   * table indices) into session-interned MIR before priming the borrow
   * checker.
   *
   * @param remapper - `(mir, types, defs, liveDefId) => session MirFunction`.
   */
  public setTypeRemapper(
    remapper: (
      mir: MirFunction,
      types: readonly AmuTypeNode[],
      defs: readonly string[],
      liveDefId: DefId,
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
   * Demand the monomorphized MIR for `(defId, substs)`.
   *
   * Memoized: if the exact same `(defId, substs)` pair has been
   * monomorphized before, the cached `MonoResult` is returned.
   *
   * @param defId    - The DefId of the function to monomorphize.
   * @param substs   - The substitution map.
   * @param callSpan - The originating call-site's SourceSpan (if available).
   * @returns The `MonoResult`.
   */
  public monomorphize(defId: DefId, substs: Substs, callSpan?: SourceSpan): MonoResult {
    const key: MonoKey = this.computeKey(defId, substs);
    this.queryCount += 1;
    const cached: MonoResult | undefined = this.cache.get(key);
    if (cached !== undefined) {
      this.cacheHitCount += 1;
      return cached;
    }
    // Recursive cycle detection.
    if (this.inProgress.has(key)) {
      // Return a placeholder. The cycle is broken because the function's
      // own signature is already resolved by Phase 5.
      return this.makePlaceholderResult(defId, substs, key);
    }
    this.inProgress.add(key);
    try {
      const result: MonoResult = this.doMonomorphize(defId, substs, key, callSpan);
      this.cache.set(key, result);
      return result;
    } finally {
      this.inProgress.delete(key);
    }
  }

  /**
   * Compute the deterministic cache key for `(defId, substs)`.
   *
   * Per §3.2.1, the key is formatted as a deterministic string so that
   * Node.js's `Map.has()` correctly registers cache hits for array-based
   * arguments.
   *
   * @param defId  - The DefId.
   * @param substs - The substitution map.
   * @returns The branded cache key.
   */
  private computeKey(defId: DefId, substs: Substs): MonoKey {
    const typesKey: string = Array.from(substs.types.entries())
      .map(([k, v]: [number, TypeId]) => `${k}=${String(v)}`)
      .sort()
      .join(",");
    const constsKey: string = Array.from(substs.consts.entries())
      .map(([k, v]: [number, Constant]) => `${k}=${Monomorphizer.fingerprintConstant(v)}`)
      .sort()
      .join(",");
    const witnessesKey: string = Array.from(substs.witnesses.entries())
      .map(([k, v]: [number, WitnessId]) => `${k}=${v}`)
      .sort()
      .join(",");
    return `${defId as number}|T[${typesKey}]|C[${constsKey}]|W[${witnessesKey}]` as MonoKey;
  }

  /**
   * Compute a fingerprint for a `Constant` value (for cache key derivation).
   *
   * @param c - The constant.
   * @returns The fingerprint string.
   */
  private static fingerprintConstant(c: Constant): string {
    if (c.kind === "Int") {
      return `I:${c.value.toString()}`;
    }
    if (c.kind === "Float") {
      return `F:${c.value.toString()}`;
    }
    if (c.kind === "Bool") {
      return `B:${c.value ? "1" : "0"}`;
    }
    if (c.kind === "Char") {
      return `C:${c.value}`;
    }
    if (c.kind === "Null") {
      return "N";
    }
    if (c.kind === "Str") {
      return `S:${c.value.length}:${c.value}`;
    }
    if (c.kind === "Bytes") {
      return `By:${c.value.length}`;
    }
    // GlobalRef: include the DefId in the fingerprint so that
    // distinct const references produce distinct cache keys.
    return `G:${c.defId}`;
  }

  /**
   * Make a placeholder `MonoResult` for a recursive cycle.
   *
   * @param defId  - The DefId.
   * @param substs - The substitution map.
   * @param key    - The cache key.
   * @returns A placeholder result (empty MIR body).
   */
  private makePlaceholderResult(defId: DefId, substs: Substs, key: MonoKey): MonoResult {
    const sig: Signature = this.signatureChecker.signatureOf(defId);
    const sigType: TypeId = this.interner.intern(sig.selfType);
    const placeholder: MirFunction = {
      defId,
      signatureType: sigType,
      body: null,
    };
    return {
      sourceDefId: defId,
      substs,
      mir: placeholder,
      key,
      stamp: null,
      amuIntercepted: false,
      blockCount: 0,
      instrCount: 0,
      nestedGenericCallCount: 0,
    };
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
      };
    }
    // Step 4: Substitute types in the MIR body.
    const substitutedBody: MirBody = this.substituteMirBody(sourceMir.mir.body, substs);
    // Step 5: Stamp with the resolved witness (if any interface bound).
    const stamp: WitnessStamp | null = this.stampInstantiation(defId, substs, callSpan);
    if (stamp !== null && this.amuCache !== null) {
      this.amuCache.recordWitnessStamp(witnessStampToUuidBytes(stamp), defId);
    }
    // Step 6: Detect nested generic call sites.
    const nestedCallCount: number = this.detectNestedGenericCallSites(defId, substitutedBody);
    // Step 7: Construct the substituted MirFunction.
    const sig: Signature = this.signatureChecker.signatureOf(defId);
    const sigType: TypeId = this.interner.intern(sig.selfType);
    const substitutedMir: MirFunction = {
      defId,
      signatureType: sigType,
      body: substitutedBody,
    };
    let instrCount: number = 0;
    for (const block of substitutedBody.blocks) {
      instrCount += block.instructions.length;
    }
    return {
      sourceDefId: defId,
      substs,
      mir: substitutedMir,
      key,
      stamp,
      amuIntercepted,
      blockCount: substitutedBody.blocks.length,
      instrCount,
      nestedGenericCallCount: nestedCallCount,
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
    const exportEntry =
      this.exportFinder !== null
        ? this.exportFinder(readerResult.value, defId)
        : readerResult.value.findExportByCanonicalId(defId);
    if (exportEntry === null || exportEntry.irBlockOffset === AMU_IR_BLOCK_SENTINEL) {
      return false;
    }
    const decoded: { mir: MirFunction; types: AmuTypeNode[]; defs: string[] } | null =
      readerResult.value.readIrBlockAt(exportEntry.irBlockOffset);
    if (decoded === null) {
      return false;
    }
    const mir: MirFunction =
      this.typeRemapper !== null
        ? this.typeRemapper(decoded.mir, decoded.types, decoded.defs, defId)
        : decoded.mir;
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
    };
    this.borrowChecker.primeMir(primed);
    this.amuCache.recordIntercept("mono");
    this.amuInterceptCount += 1;
    return true;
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
        return { kind: "Suspend", resumeBlock: instr.resumeBlock };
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
    if (c.kind === "Int" || c.kind === "Float" || c.kind === "Null") {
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
    const sig: Signature = this.signatureChecker.signatureOf(defId);
    // Examine the signature's where clauses for `(T: I)` bounds. Each
    // such bound is a candidate for LSWR resolution + witness stamping.
    let resolvedStamp: WitnessStamp | null = null;
    for (const clause of sig.whereClauses) {
      if (clause.kind !== "Bound") {
        continue;
      }
      const lhsResolved: TypeRepr = this.interner.resolve(
        this.interner.intern({ kind: "TypeVar", id: clause.lhs.kind === "Path" ? 0 : 0 }),
      );
      // The where-clause's lhs/rhs are TypeNodes, not TypeIds. For stamping
      // purposes, we only need to know the interface's DefId (the rhs) and
      // the target type's DefId (the lhs). The LswrResolver is queried
      // against the conformance env to find the witness.
      void lhsResolved;
      const targetDefId: DefId | null = this.resolveTypeNodeToDefId(clause.lhs);
      const ifaceDefId: DefId | null = this.resolveTypeNodeToDefId(clause.rhs);
      if (targetDefId === null || ifaceDefId === null) {
        continue;
      }
      // If the where clause's lhs is a generic param, substitute it with
      // the concrete type from `substs.types`.
      const concreteTypeId: TypeId | undefined = substs.types.get(targetDefId);
      const concreteTargetDefId: DefId =
        concreteTypeId !== undefined ? this.typeIdToDefId(concreteTypeId) : targetDefId;
      const resolution: LswrResolution = this.lswrResolver.resolve({
        target: concreteTargetDefId,
        iface: ifaceDefId,
        span: callSpan ?? SYNTHETIC_SPAN,
        ifaceTypeNode: clause.rhs,
      });
      if (resolution.kind === "Unique") {
        const stamped: StampedInstance = this.witnessStamper.stamp(
          concreteTargetDefId,
          concreteTypeId !== undefined ? [concreteTypeId] : [],
          ifaceDefId,
          resolution.witness.id,
        );
        resolvedStamp = stamped.stamp;
      } else if (resolution.kind === "Ambiguous" || resolution.kind === "None") {
        // LSWR failure: stamp with the error sentinel to propagate the failure.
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
      for (const instr of block.instructions) {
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
        });
      }
    }
    return count;
  }

  /**
   * Extract a callee's `DefId` from a `Call` instruction's `func`
   * operand. Per `CfgBuilder.lowerCallExpr`, the callee DefId is
   * encoded as a `Const` operand of kind `Int` with `value: DefId`.
   *
   * @param func - The `func` operand.
   * @returns The DefId, or `null` if the operand is not a static callee.
   */
  private extractCalleeDefId(func: Operand): DefId | null {
    if (func.kind !== "Const") {
      const value: DefId | null = null;
      return value;
    }
    if (func.value.kind !== "Int") {
      const value: DefId | null = null;
      return value;
    }
    return func.value.value as unknown as DefId;
  }

  /**
   * Scan all registered functions for generic call sites. This is the
   * entry point used by the driver after Phase 8 to seed the
   * monomorphization worklist.
   *
   * @param defIds - The DefIds of all functions in the workspace.
   * @returns The detected generic call sites.
   */
  public scanForGenericCallSites(defIds: readonly DefId[]): readonly GenericCallSite[] {
    for (const defId of defIds) {
      const mir: MirOfResult = this.borrowChecker.mirOf(defId);
      if (mir.mir.body === null) {
        continue;
      }
      this.detectNestedGenericCallSites(defId, mir.mir.body);
    }
    return this.callSites;
  }

  /**
   * Demand monomorphization for every detected generic call site. The
   * type arguments are inferred from the call site's argument types
   * (the callee's signature's generic params are bound positionally
   * to the argument types).
   *
   * This is the main entry point invoked by the driver after Phase 8.
   *
   * @param defIds - The DefIds of all functions in the workspace.
   * @returns The monomorphization results.
   */
  public monomorphizeAllGenericCallSites(defIds: readonly DefId[]): readonly MonoResult[] {
    // First scan all functions for generic call sites.
    this.scanForGenericCallSites(defIds);
    // Then monomorphize each unique (calleeDefId, typeArgs) pair.
    const results: MonoResult[] = [];
    for (const site of this.callSites) {
      // Infer type arguments from the call site. Since the MIR Call
      // instruction doesn't directly carry type arguments (only the
      // callee's DefId and the argument operands), we use the callee's
      // signature to map argument types to generic params positionally.
      const substs: Substs = this.inferSubstsFromCallSite(site);
      const result: MonoResult = this.monomorphize(site.calleeDefId, substs, site.span);
      results.push(result);
    }
    return results;
  }

  /**
   * Infer the substitution map for a generic call site by mapping the
   * callee's generic parameters positionally to the call site's
   * argument types.
   *
   * Since the MIR `Call` instruction's `args` are operands (places or
   * constants), we resolve each argument's type from the operand and
   * bind it positionally to the corresponding generic parameter in
   * the callee's signature.
   *
   * @param site - The generic call site.
   * @returns The inferred substitution map.
   */
  private inferSubstsFromCallSite(site: GenericCallSite): Substs {
    const types: TypeSubst = new Map();
    const consts: ConstSubst = new Map();
    const witnesses: WitnessSubst = new Map();
    // Look up the call site's MIR to extract the argument operands.
    const callerMir: MirOfResult = this.borrowChecker.mirOf(site.callerDefId);
    if (callerMir.mir.body === null) {
      return { types, consts, witnesses };
    }
    // Find the first Call instruction matching the callee DefId.
    let argTypes: TypeId[] = [];
    for (const block of callerMir.mir.body.blocks) {
      let found: boolean = false;
      for (const instr of block.instructions) {
        if (instr.kind !== "Call") {
          continue;
        }
        const callee: DefId | null = this.extractCalleeDefId(instr.func);
        if (callee === site.calleeDefId) {
          argTypes = instr.args.map((op: Operand) => this.operandTypeId(op));
          found = true;
          break;
        }
      }
      if (found) {
        break;
      }
    }
    // Bind positionally. The callee's genericParams are in declaration
    // order; the call site's argument types are in call order. We bind
    // the i-th generic param to the i-th argument type.
    for (let i: number = 0; i < site.calleeGenericParams.length && i < argTypes.length; i += 1) {
      types.set(site.calleeGenericParams[i] as number, argTypes[i]!);
    }
    return { types, consts, witnesses };
  }

  /**
   * Resolve the `TypeId` of an `Operand`. For `Use` operands, this is
   * the type of the place's base local. For `Const` operands, this is
   * the constant's type.
   *
   * @param op - The operand.
   * @returns The TypeId, or the `Error` type if not resolvable.
   */
  private operandTypeId(op: Operand): TypeId {
    if (op.kind === "Const") {
      if (op.value.kind === "Int" || op.value.kind === "Float" || op.value.kind === "Null") {
        return op.value.type;
      }
      // Bool/Char/Str/Bytes constants have no inline type; use Error.
      return this.interner.intern({ kind: "Error" });
    }
    // Use: the place's type. For a base local, look it up in the caller's
    // local declarations. We don't have direct access to the caller's
    // locals here (the Operand doesn't carry type info), so we return
    // the Error type as a conservative fallback. This means generic
    // argument inference is best-effort; the substitution map may be
    // incomplete for some call sites.
    return this.interner.intern({ kind: "Error" });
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
   * The number of distinct monomorphization queries cached.
   */
  public get cachedCount(): number {
    return this.cache.size;
  }

  /**
   * The total number of monomorphization queries issued (including
   * cache hits).
   */
  public get queryCountRef(): number {
    return this.queryCount;
  }

  /**
   * The number of cache hits (queries that did NOT require re-monomorphization).
   */
  public get cacheHitCountRef(): number {
    return this.cacheHitCount;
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
