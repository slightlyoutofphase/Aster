/**
 * @file WitnessStamper.ts
 * @module asterc.phase9_mono.witness_stamper
 *
 * Witness Stamping — Master Plan §15.2, Spec §11.4.4, §11.4.5.
 *
 * ## The Hash Map Problem (§11.4.4)
 *
 * The classical danger of lexically scoped traits without global
 * coherence is the "Hash Map Problem": Module A instantiates a
 * `HashMap[String]` using `HashA`, and passes it to Module B, which
 * mutates it assuming `HashB`, corrupting the memory structure.
 *
 * Aster natively solves this via **Witness Stamping**. When a generic
 * type is instantiated using a specific conformance, the resulting
 * AST object's canonical type signature is intrinsically stamped with
 * the UUID of the Witness Table.
 *
 * Mathematically, `HashMap[K]` bounded by `K: Hash` becomes an
 * existential type `T<K ↦ w>`:
 *
 *  - `HashMap[String]` built in Module A is explicitly the type
 *    `HashMap<String ↦ HashA>`.
 *  - If Module B expects `HashMap<String ↦ HashB>`, passing Module A's
 *    map results in a standard compile-time type mismatch.
 *
 * ## Deterministic UUID Derivation (§11.4.5)
 *
 * Witness UUIDs are deterministically derived from a cryptographic
 * hash of:
 *  - The `conform` block's canonical MIR (i.e. its lowered method
 *    signatures, after Phase 8 lowering).
 *  - The module path where the `conform` block was declared.
 *  - Any `where` clauses constraining the conformance.
 *
 * This determinism is what enables AMU-based incremental builds
 * (§11.4.5): when an upstream `conform` block changes, its UUID
 * changes, and the build system can precisely invalidate only the
 * downstream object files that relied on that specific witness.
 *
 * ## Carried Witness Polymorphism (§11.4.6)
 *
 * When a stamped generic instance is passed to another module:
 *  - **Opaque Acceptance:** The receiving function treats the witness
 *    stamp as an opaque existential parameter.
 *  - **Instance-Bound Precedence:** Methods invoked through the instance
 *    use the carried witness, bypassing the local Σ.
 *  - **`using conform from m`:** Extracts the carried witness and binds
 *    it to the local scope.
 *
 * The `WitnessStamper` exposes a `extractCarriedWitness` query for the
 * third case.
 */

import { createHash } from "node:crypto";
import type { DefId } from "../common/Symbol";
import type { TypeId } from "../common/Types";
import type { TypeInterner } from "../common/Types";
import { canonicalDefRef, type DefRefLookup } from "../phase4_resolve/ConformanceEnv";
import type { WitnessId } from "../phase4_resolve/ConformanceEnv";

/**
 * A branded 128-bit Witness Stamp: `0x` + 32 hex chars.
 *
 * The stamp is a deterministic cryptographic hash derived from the
 * conformance's identity (its `WitnessId`) plus the concrete type
 * arguments to the generic type being instantiated. Two stamped
 * instances are equal iff they share the same `WitnessStamp`.
 *
 * This is the value that travels with a stamped generic instance as
 * its carried witness (§11.4.6).
 */
export type WitnessStamp = string & { readonly __brand: "WitnessStamp" };

/**
 * Construct a branded {@link WitnessStamp} from a raw hex string.
 *
 * @param raw - The raw string (`0x` + 32 hex chars).
 * @returns A branded `WitnessStamp`.
 */
function makeWitnessStamp(raw: string): WitnessStamp {
  return raw as WitnessStamp;
}

/**
 * A record of a stamped generic instantiation: the base type, the
 * concrete type arguments, and the resulting stamp. Stored in the
 * `WitnessStamper`'s cache so the same instantiation always yields
 * the same stamp.
 */
export interface StampedInstance {
  /** The DefId of the base generic type (e.g. `HashMap`). */
  readonly baseType: DefId;
  /** The concrete type arguments (e.g. `[String]`). */
  readonly args: readonly TypeId[];
  /** The DefId of the interface whose witness was used (e.g. `Hash`). */
  readonly iface: DefId;
  /** The WitnessId of the conformance used to construct this instance. */
  readonly witness: WitnessId;
  /** The resulting deterministic stamp. */
  readonly stamp: WitnessStamp;
}

/**
 * The Witness Stamping service. Constructed once per compilation.
 *
 * The stamper is memoized: each `(baseType, args, iface, witness)` 4-tuple
 * is stamped at most once per compilation. The stamp is a deterministic
 * SHA-256 truncation, so the same 4-tuple always produces the same stamp
 * across compilations (assuming theWitnessId derivation is stable, which
 * it is per §11.4.5).
 */
export class WitnessStamper {
  /** The type interner (for resolving TypeIds during fingerprinting). */
  private readonly interner: TypeInterner;
  /**
   * The def-table lookup used to derive canonical references for nominal
   * types. Fingerprints must be stable across DefId renumbering (adding
   * any upstream declaration renumbers the insertion-order indices), so
   * nominal identity is expressed as the declaring module's namespace
   * path plus the symbol's source name — never the raw numeral.
   */
  private readonly refLookup: DefRefLookup;
  /** The cache: fingerprint → `StampedInstance`. */
  private readonly cache: Map<string, StampedInstance> = new Map();
  /** Reverse index: stamp → `StampedInstance` (for carried-witness extraction). */
  private readonly byStamp: Map<string, StampedInstance> = new Map();

  /**
   * Construct a `WitnessStamper`.
   *
   * @param interner  - The type interner.
   * @param refLookup - The def-table lookup for canonical references.
   */
  public constructor(interner: TypeInterner, refLookup: DefRefLookup) {
    this.interner = interner;
    this.refLookup = refLookup;
  }

  /**
   * Stamp a generic instantiation with the witness used to construct it.
   *
   * The stamp is a deterministic SHA-256 truncation of:
   *  - `baseType` (DefId)
   *  - `args` (each TypeId's structural fingerprint)
   *  - `iface` (DefId)
   *  - `witness` (WitnessId, which itself is a SHA-256 truncation per
   *    `computeWitnessId` in `ConformanceEnv.ts`).
   *
   * If the same 4-tuple has been stamped before, the cached stamp is
   * returned (§3.2.1 cache key interning).
   *
   * @param baseType - The base generic type's DefId.
   * @param args     - The concrete type arguments.
   * @param iface    - The interface's DefId whose witness was used.
   * @param witness  - The WitnessId of the conformance used.
   * @returns The `StampedInstance` (with the resulting `stamp`).
   */
  public stamp(
    baseType: DefId,
    args: readonly TypeId[],
    iface: DefId,
    witness: WitnessId,
  ): StampedInstance {
    const key: string = this.computeKey(baseType, args, iface, witness);
    const cached: StampedInstance | undefined = this.cache.get(key);
    if (cached !== undefined) {
      return cached;
    }
    const stamp: WitnessStamp = this.computeStamp(baseType, args, iface, witness);
    const instance: StampedInstance = { baseType, args, iface, witness, stamp };
    this.cache.set(key, instance);
    this.byStamp.set(stamp, instance);
    return instance;
  }

  /**
   * Compute the deterministic cache key for a stamped instance.
   *
   * Per §3.2.1, the cache key is formatted as a deterministic string
   * so that Node.js's Map correctly registers cache hits for
   * array-based arguments.
   *
   * @param baseType - The base generic type's DefId.
   * @param args     - The concrete type arguments.
   * @param iface    - The interface's DefId.
   * @param witness  - The WitnessId.
   * @returns The deterministic cache key.
   */
  private computeKey(
    baseType: DefId,
    args: readonly TypeId[],
    iface: DefId,
    witness: WitnessId,
  ): string {
    const argFingerprints: string = args.map((a: TypeId) => this.fingerprintTypeId(a)).join(",");
    return `${canonicalDefRef(baseType, this.refLookup)}|[${argFingerprints}]|${canonicalDefRef(iface, this.refLookup)}|${witness}`;
  }

  /**
   * Compute the deterministic `WitnessStamp` for a stamped instance.
   *
   * @param baseType - The base generic type's DefId.
   * @param args     - The concrete type arguments.
   * @param iface    - The interface's DefId.
   * @param witness  - The WitnessId.
   * @returns The branded `WitnessStamp`.
   */
  private computeStamp(
    baseType: DefId,
    args: readonly TypeId[],
    iface: DefId,
    witness: WitnessId,
  ): WitnessStamp {
    const hasher = createHash("sha256");
    hasher.update("aster.witness_stamp\u0000");
    hasher.update(`base:${canonicalDefRef(baseType, this.refLookup)}\u0000`);
    hasher.update(`args:${args.map((a: TypeId) => this.fingerprintTypeId(a)).join(",")}\u0000`);
    hasher.update(`iface:${canonicalDefRef(iface, this.refLookup)}\u0000`);
    hasher.update(`witness:${witness}\u0000`);
    const hex: string = hasher.digest("hex").slice(0, 32);
    return makeWitnessStamp(`0x${hex}`);
  }

  /**
   * Compute a structural fingerprint for a `TypeId`, recursively walking
   * the underlying `TypeRepr`. Two `TypeId`s with the same fingerprint
   * are structurally identical (after canonicalization by the
   * `TypeInterner`).
   *
   * @param id - The TypeId.
   * @returns The structural fingerprint string.
   */
  private fingerprintTypeId(id: TypeId): string {
    // Use the interner to walk the TypeRepr structure for a stable
    // cross-compilation fingerprint. TypeIds themselves are insertion-order
    // indices and are NOT stable across compilations; the underlying TypeRepr
    // structure is what determines type identity.
    const repr: ReturnType<TypeInterner["resolve"]> = this.interner.resolve(id);
    return this.fingerprintTypeRepr(repr);
  }

  /**
   * Compute a structural fingerprint for a `TypeRepr`. Two structurally
   * identical `TypeRepr`s produce the same fingerprint (after canonical
   * sorting by the `TypeInterner`).
   *
   * This is an INSTANCE method so that nested `TypeId` references are
   * resolved through {@link fingerprintTypeId} (which uses the interner
   * to walk the TypeRepr structure). Using `String(TypeId)` for nested
   * args would produce insertion-order-dependent fingerprints that break
   * the §11.4.5 cross-compilation determinism claim that AMU incremental
   * builds rely on.
   *
   * @param repr - The type representation.
   * @returns The structural fingerprint string.
   */
  private fingerprintTypeRepr(repr: import("../common/Types").TypeRepr): string {
    if (repr.kind === "Primitive") {
      return `P:${repr.prim}`;
    }
    if (
      repr.kind === "Struct" ||
      repr.kind === "Enum" ||
      repr.kind === "Union" ||
      repr.kind === "Opaque"
    ) {
      const args: string = repr.args.map((a: TypeId) => this.fingerprintTypeId(a)).join(",");
      // Nominal identity is the declaring-module-qualified source name —
      // never the raw DefId numeral, which renumbers when any upstream
      // declaration is added and would change every downstream stamp
      // (§11.4.5 cross-compilation determinism).
      return `${repr.kind[0]}:${canonicalDefRef(repr.defId, this.refLookup)}|[${args}]`;
    }
    if (repr.kind === "Ref") {
      return `R:${repr.mutable ? "M" : "S"}(${this.fingerprintTypeId(repr.inner)})`;
    }
    if (repr.kind === "Ptr") {
      return `Pt:${this.fingerprintTypeId(repr.inner)}`;
    }
    if (repr.kind === "Tuple") {
      return `T:${repr.elems.map((a: TypeId) => this.fingerprintTypeId(a)).join(",")}`;
    }
    if (repr.kind === "Array") {
      return `A:${this.fingerprintTypeId(repr.elem)}:${repr.length.toString()}`;
    }
    if (repr.kind === "Span") {
      return `Sp:${this.fingerprintTypeId(repr.elem)}`;
    }
    if (repr.kind === "Fn") {
      return `F:${repr.params.map((a: TypeId) => this.fingerprintTypeId(a)).join(",")}->${this.fingerprintTypeId(repr.ret)}`;
    }
    if (repr.kind === "Sum") {
      return `S:${repr.arms.map((a: TypeId) => this.fingerprintTypeId(a)).join("|")}`;
    }
    if (repr.kind === "StructRecord") {
      const fields: string = Array.from(repr.fields.entries())
        .map(([n, t]: [string, TypeId]) => `${n}=${this.fingerprintTypeId(t)}`)
        .join(",");
      return `SR:${fields}${repr.open ? "+" : ""}`;
    }
    if (repr.kind === "Any") {
      const ifaces: string = repr.interfaces
        .map(
          (i) =>
            `${canonicalDefRef(i.defId, this.refLookup)}[${i.args.map((a: TypeId) => this.fingerprintTypeId(a)).join(",")}]`,
        )
        .join(",");
      const bounds: string = repr.assocBounds
        .map(
          (b) =>
            `${canonicalDefRef(b.assocDefId, this.refLookup)}[${b.args.map((a: TypeId) => this.fingerprintTypeId(a)).join(",")}]=${this.fingerprintTypeId(b.type)}`,
        )
        .join(",");
      return `Any:${ifaces}|${bounds}`;
    }
    if (repr.kind === "Never") {
      return "N";
    }
    if (repr.kind === "Void") {
      return "V";
    }
    if (repr.kind === "TypeVar") {
      return `Tv:${repr.id}`;
    }
    if (repr.kind === "Task") {
      return `Tsk:${this.fingerprintTypeId(repr.result)}`;
    }
    if (repr.kind === "MutBypass") {
      return `Mb:${this.fingerprintTypeId(repr.inner)}`;
    }
    if (repr.kind === "Maybe") {
      return `M:${this.fingerprintTypeId(repr.inner)}`;
    }
    return "Err";
  }

  /**
   * Look up a stamped instance by its `WitnessStamp`. Used by the
   * `using conform from m` directive (§11.4.6 #4) to extract the
   * carried witness from a stamped instance and bind it to the local
   * scope.
   *
   * @param stamp - The carried witness stamp.
   * @returns The `StampedInstance`, or `undefined` if the stamp is unknown.
   */
  public extractCarriedWitness(stamp: WitnessStamp): StampedInstance | undefined {
    return this.byStamp.get(stamp);
  }

  /**
   * Compare two witness stamps for equality. Two stamps are equal iff
   * they were derived from the same `(baseType, args, iface, witness)`
   * 4-tuple.
   *
   * Per §11.4.4, stamped instances with different stamps are different
   * nominal types: `HashMap<String, HashA>` is NOT the same type as
   * `HashMap<String, HashB>`, even if the underlying struct layout is
   * identical.
   *
   * @param a - The first stamp.
   * @param b - The second stamp.
   * @returns `true` iff the stamps are equal.
   */
  public static equal(a: WitnessStamp, b: WitnessStamp): boolean {
    return a === b;
  }

  /**
   * The total number of distinct stamped instances in the cache.
   */
  public get size(): number {
    return this.cache.size;
  }

  /**
   * All stamped instances, in insertion order. Used by the driver to
   * emit a stamped-instance manifest (for AMU Section 4 conformance
   * emission, §18.2).
   */
  public get allInstances(): readonly StampedInstance[] {
    return Array.from(this.cache.values());
  }
}

/**
 * A sentinel `WitnessStamp` used when stamping fails (e.g. when the
 * conformance could not be resolved via LSWR). The sentinel is distinct
 * from any real stamp and propagates as an `Error`-typed stamp through
 * subsequent operations.
 */
export const ERROR_WITNESS_STAMP: WitnessStamp =
  "0x00000000000000000000000000000000" as WitnessStamp;
