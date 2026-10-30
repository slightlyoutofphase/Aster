/**
 * @file AmuFormat.ts
 * @module asterc.amu.format
 *
 * Logical schema definitions for the relational 6-section AMU layout.
 *
 * Per §18.1, the AMU reader and writer are a completely standalone
 * serialization layer. They operate strictly on plain TypeScript interface
 * schemas representing the relational binary structures defined in §18.2. They
 * do NOT depend on compiler phase states or AST structures.
 *
 * This module owns the schema types and the binary-layout constants (magic,
 * header size, sentinel, section offsets). The {@link AmuReader} and
 * {@link AmuWriter} modules consume these schemas directly.
 *
 * Binary layout (little-endian, §18.2):
 *  - Section 0: File Header (44 bytes).
 *  - Section 1: String and Identifier Pool (null-terminated UTF-8, deduped +
 *    sorted).
 *  - Section 2: Dependency Manifest (12 bytes/entry).
 *  - Foreign Symbol Table (8 bytes/entry, adjacent to Section 2).
 *  - Section 3: Export Interface (25 bytes/entry).
 *  - Section 4: Conformance Manifest (40 bytes/entry).
 *  - Section 5: Typed IR Blocks (length-prefixed MIR bytecode).
 *  - Section 6: Query Dependency Graph (8 bytes/edge).
 */

/**
 * The item-kind byte stored in AMU Section 3.
 *
 * Matches the declaration categories in Spec §6.
 */
export type AmuItemKind =
  | "function"
  | "struct"
  | "enum"
  | "union"
  | "interface"
  | "typeAlias"
  | "opaqueType"
  | "constant"
  | "static"
  | "ffiDecl"
  | "associatedType";

/**
 * The numeric byte value for each {@link AmuItemKind}, used when serializing
 * AMU Section 3.
 */
export const AMU_ITEM_KIND_BYTES: ReadonlyMap<AmuItemKind, number> = new Map([
  ["function", 0x01],
  ["struct", 0x02],
  ["enum", 0x03],
  ["union", 0x04],
  ["interface", 0x05],
  ["typeAlias", 0x06],
  ["opaqueType", 0x07],
  ["constant", 0x08],
  ["static", 0x09],
  ["ffiDecl", 0x0a],
  ["associatedType", 0x0b],
]);

/**
 * The {@link AmuItemKind} for a given numeric byte value, used when reading
 * AMU Section 3.
 */
export const AMU_ITEM_KIND_FROM_BYTE: ReadonlyMap<number, AmuItemKind> = (() => {
  const m: Map<number, AmuItemKind> = new Map();
  for (const [k, v] of AMU_ITEM_KIND_BYTES) {
    m.set(v, k);
  }
  return m;
})();

/**
 * The export-interface entry for a single canonical item (AMU Section 3).
 *
 * Per §18.2, each entry is 29 bytes (v7+):
 *   - 0x00 (4 bytes): Canonical ID (`uint32`)
 *   - 0x04 (1 byte):  Item Kind (`uint8`)
 *   - 0x05 (4 bytes): Name StringIndex (`uint32`)
 *   - 0x09 (4 bytes): Declaring Module Namespace StringIndex (`uint32`, v7+)
 *   - 0x0D (8 bytes): Signature Hash (`uint64`)
 *   - 0x15 (4 bytes): Signature Offset (`uint32`, into Section 5)
 *   - 0x19 (4 bytes): IR Block Offset (`uint32`, into Section 5; `0xFFFFFFFF`
 *                     sentinel means "no IR block")
 */
export interface AmuExportEntry {
  /** The canonical ID (index into Section 3). */
  readonly canonicalId: number;
  /** The item kind byte. */
  readonly itemKind: AmuItemKind;
  /** The Name StringIndex. */
  readonly nameStringIndex: number;
  /**
   * The declaring module's namespace StringIndex (v7+).
   *
   * Identity record for C symbol mangling: the namespace path of the
   * module that declared this export (e.g. `"core"` for `Task.finalize`
   * in core.aster, `"core.meta.ast"` for its own exports). The reading
   * compiler must mangle AMU-backed defs with the DECLARING module's
   * namespace so warm-consumer call symbols match the symbols the
   * defining package's own translation unit emits. Without this record
   * the reader could only guess (package-wide attribution), which made
   * every primed def's namespace depend on module iteration order
   * A 0 here is the string pool's first entry — writers
   * must fail closed (E0902) rather than emit a wrong namespace.
   */
  readonly moduleNamespaceStringIndex: number;
  /** The 64-bit signature hash. */
  readonly signatureHash: bigint;
  /** Offset into Section 5 for the serialized bounds/types contract. */
  readonly signatureOffset: number;
  /** Offset into Section 5 for executable MIR, or `0xFFFFFFFF` sentinel. */
  readonly irBlockOffset: number;
}

/**
 * The conformance-manifest entry for a single witness table (AMU Section 4).
 *
 * Per §18.2, each entry is 40 bytes:
 *   - 0x00 (4 bytes):  Target Type ID (`uint32`)
 *   - 0x04 (4 bytes):  Interface ID (`uint32`)
 *   - 0x08 (16 bytes): Witness UUID (`uint8[16]`)
 *   - 0x18 (8 bytes):  IR Hash (`uint64`)
 *   - 0x20 (4 bytes):  Signature Offset (`uint32`)
 *   - 0x24 (4 bytes):  IR Block Offset (`uint32`; `0xFFFFFFFF` sentinel)
 */
export interface AmuConformanceEntry {
  /** The Target Type ID. */
  readonly targetTypeId: number;
  /** The Interface ID. */
  readonly interfaceId: number;
  /** The 16-byte Witness UUID. */
  readonly witnessUuid: Uint8Array;
  /** The 64-bit IR hash. */
  readonly irHash: bigint;
  /** Offset into Section 5 for the witness signature. */
  readonly signatureOffset: number;
  /** Offset into Section 5 for the witness MIR, or `0xFFFFFFFF` sentinel. */
  readonly irBlockOffset: number;
}

/**
 * A dependency-manifest entry (AMU Section 2).
 *
 * Per §18.2, each entry is 12 bytes: an 8-byte dependency hash and a 4-byte
 * path StringIndex.
 */
export interface AmuDependencyEntry {
  /** The 64-bit required SRI lock for this dependency. */
  readonly hash: bigint;
  /** The StringIndex of the dependency's path. */
  readonly pathStringIndex: number;
}

/**
 * A foreign-symbol-table entry (adjacent to AMU Section 2).
 *
 * Per §18.2, each entry is 8 bytes: a 4-byte dependency manifest index and a
 * 4-byte remote canonical ID.
 */
export interface AmuForeignSymbolEntry {
  /** The index into the dependency manifest (Section 2). */
  readonly dependencyIndex: number;
  /** The remote canonical ID within that dependency. */
  readonly remoteCanonicalId: number;
}

/**
 * A query-dependency-graph edge (AMU Section 6).
 *
 * Per §18.5.1, each entry is 8 bytes recording a directed demand edge
 * `caller -> demanded` for fine-grained incremental invalidation.
 */
export interface AmuQueryEdge {
  /** The caller canonical ID. */
  readonly callerCanonicalId: number;
  /** The demanded canonical ID. */
  readonly demandedCanonicalId: number;
}

/**
 * The 4-byte AMU magic: `0x41 0x4D 0x55 0x00` (`"AMU\0"`).
 *
 * Per §18.2 Section 0.
 */
export const AMU_MAGIC: readonly number[] = [0x41, 0x4d, 0x55, 0x00];

/**
 * The AMU sentinel value indicating "no IR block" (fully materialized in the
 * `.o` file). Per §18.2 Section 3.
 */
export const AMU_IR_BLOCK_SENTINEL: number = 0xffff_ffff;

/**
 * The size of the AMU file header (Section 0), in bytes.
 *
 * Per §18.2: 4 (magic) + 4 (version) + 8 (module_hash) + 7×4 (section
 * offsets, including sec2b) = 44 bytes.
 */
export const AMU_HEADER_SIZE: number = 44;

/**
 * The current compiler compatibility version written into AMU Section 0.
 *
 * Phase 8 item 5: bumped for the fixed-node MIR codec and extended
 * signature execution-metadata contract. Older cache files are rejected
 * and rebuilt atomically — no cross-version compatibility shims.
 *
 * v6: signature contracts now carry the COMPLETE resolved where-clause
 * set — including the clauses the parser attaches to the return type
 * node (`-> T where ...`) — plus their Sec2b foreign harvest. A v5
 * cache encodes the pre-merge clause set (missing return-type-attached
 * bounds and depends clauses); reading one would silently diverge from
 * a source build, so stale files are rejected and rebuilt atomically.
 *
 * v7: every Section 3 export row records the DECLARING
 * module's namespace StringIndex. Namespace identity drives C symbol
 * mangling and `resolveConcreteShadowTypeDefId`-class lookups; a v6 AMU
 * carries no per-export module attribution, so a reading compiler could
 * only attribute exports package-wide (module-iteration-order dependent
 * — warm builds mangled primed defs with the wrong namespace prefix and
 * drifted Task encoding onto the builtin repr). v6 files are rejected
 * and rebuilt atomically.
 *
 * v8: the Section 3 visibility byte now carries the
 * declaration's TRUE §6.1 import visibility (`pub` → importable;
 * `pub(...)`/private → non_importable) instead of the old "any
 * top-level def is public" classification. A v7 cache records non-pub
 * top-level items as importable, so reading one would let warm builds
 * import declarations the cold path (correctly) refuses — stale v7
 * files are rejected and rebuilt atomically; the wire format is
 * unchanged, only the byte's semantics.
 *
 * v9: Section 5 `Str` constants no longer use the `#s` prefix
 * as the pooled-reference signal. A v8 writer treated ANY Str value
 * beginning with `#s` as the pooled form `#sN` — a raw-text constant
 * such as `"#sfriday"` encoded `Number("friday") >>> 0 === 0` and
 * silently round-tripped as pooled string 0. The v9 writer emits the
 * pooled form ONLY for values that are exactly the token the portable
 * MIR producer manufactures (canonical `#s<decimal>`); every other
 * value is encoded as raw UTF-8 payload. v8 files may already contain
 * the misencoded pooled form, so they are rejected and rebuilt
 * atomically.
 */
// v10: the MIR `Drop` instruction carries the drop-elaboration guards
// (`guard` / `guardInitialized` local ids) in instruction
// slots `a` / `b`; Section-5 bodies written by older compilers decode
// with absent guards, but the version bump makes every stale cache
// rebuild loudly so guard semantics are never silently missing.
// v11: Section 5 additionally carries the initializer IR of every `const` and
// `static` item, bound to the item's own Section 3 export (non-sentinel
// `irBlockOffset`). A v10 cache has none, so a source-denied consumer cannot
// `ctfe_eval` a dependency constant; stale files are rejected and rebuilt
// atomically. The wire format is unchanged.
export const AMU_CURRENT_VERSION: number = 11;

/**
 * Size in bytes of one fixed-width MIR node in Section 5 (Phase 8 item 7 /
 * Master Plan §18.2). Variadic instructions encode an overflow-node count
 * and consume exactly that many contiguous following nodes.
 */
export const AMU_MIR_NODE_SIZE: number = 16;

/**
 * The parsed AMU file header (Section 0).
 *
 * Contains the magic, version, module hash, and the seven section offsets.
 */
export interface AmuHeader {
  /** The magic bytes (must equal {@link AMU_MAGIC}). */
  readonly magic: readonly number[];
  /** The compiler compatibility version. */
  readonly version: number;
  /** The 64-bit Package Identity Hash (Merkle root lock). */
  readonly moduleHash: bigint;
  /** Byte offset to Section 1 (String Pool). */
  readonly sec1Offset: number;
  /** Byte offset to Section 2 (Dependency Manifest). */
  readonly sec2Offset: number;
  /** Byte offset to the Foreign Symbol Table. */
  readonly sec2bOffset: number;
  /** Byte offset to Section 3 (Exports). */
  readonly sec3Offset: number;
  /** Byte offset to Section 4 (Conformances). */
  readonly sec4Offset: number;
  /** Byte offset to Section 5 (Typed IR Blocks). */
  readonly sec5Offset: number;
  /** Byte offset to Section 6 (Query Dependency Graph). */
  readonly sec6Offset: number;
}

/**
 * The size of a single AMU Section 3 (Export) entry, in bytes.
 *
 * v7+: 4 (canonicalId) + 1 (itemKind) + 4 (name) + 4 (module namespace)
 * + 8 (signatureHash) + 4 (sigOffset) + 4 (irOffset) = 29. A v6 row was
 * 25 bytes; version gating rejects v6 files before any row is decoded.
 */
export const AMU_EXPORT_ENTRY_SIZE: number = 29;

/**
 * Byte offset of the 8-byte Signature Hash within one Sec3 export row.
 *
 * v7 layout: after canonicalId (4) + itemKind (1) + name (4) + module
 * namespace (4) = 13. (A v6 row placed it at 9 with 25-byte rows.)
 */
export const AMU_EXPORT_SIG_HASH_OFFSET: number = 13;

/**
 * The size of a single AMU Section 4 (Conformance) entry, in bytes.
 */
export const AMU_CONFORMANCE_ENTRY_SIZE: number = 40;

/**
 * The size of a single AMU Section 2 (Dependency) entry, in bytes.
 */
export const AMU_DEPENDENCY_ENTRY_SIZE: number = 12;

/**
 * The size of a single AMU Foreign Symbol Table entry, in bytes.
 */
export const AMU_FOREIGN_SYMBOL_ENTRY_SIZE: number = 8;

/**
 * The size of a single AMU Section 6 (Query Edge) entry, in bytes.
 */
export const AMU_QUERY_EDGE_SIZE: number = 8;

/**
 * Section 5 chunk kind byte: a signature/bounds contract payload
 * (targeted by Sec3/4 `signatureOffset`).
 */
export const AMU_SEC5_KIND_SIGNATURE: number = 0x01;

/**
 * Section 5 chunk kind byte: an executable MIR block
 * (targeted by Sec3/4 `irBlockOffset`).
 */
export const AMU_SEC5_KIND_MIR: number = 0x02;

/**
 * Canonical-ID space bit masks for AMU MIR linkage (Spec §14.3.1 Sec5).
 *
 * High 2 bits of a Canonical ID encode origin:
 *  - `00` Intrinsic Space (compiler primitives)
 *  - `01` Local Space (index into Section 3)
 *  - `10` Foreign Space (index into Section 2b)
 *
 * Values match {@link CANONICAL_*} in `common/Builtins.ts` (single source of
 * truth for the partition). Duplicated here so the AMU layer stays free of
 * compiler-phase imports beyond plain schemas (§18.1).
 */
export const AMU_CANONICAL_SPACE_MASK: number = 0xc000_0000;
/** Intrinsic Canonical ID space tag (`00`). */
export const AMU_CANONICAL_INTRINSIC: number = 0x0000_0000;
/** Local (Section 3) Canonical ID space tag (`01`). */
export const AMU_CANONICAL_LOCAL: number = 0x4000_0000;
/** Foreign (Section 2b) Canonical ID space tag (`10`). */
export const AMU_CANONICAL_FOREIGN: number = 0x8000_0000;
/** Mask for the payload bits of a partitioned Canonical ID. */
export const AMU_CANONICAL_PAYLOAD_MASK: number = 0x3fff_ffff;

/**
 * Encode a Local-Space Canonical ID (Section 3 index).
 *
 * @param section3Index - Zero-based export-interface index.
 * @returns Partitioned Local Canonical ID.
 */
export function amuEncodeLocalCanonicalId(section3Index: number): number {
  return (AMU_CANONICAL_LOCAL | (section3Index & AMU_CANONICAL_PAYLOAD_MASK)) >>> 0;
}

/**
 * Encode a Foreign-Space Canonical ID (Section 2b index).
 *
 * @param foreignTableIndex - Zero-based foreign-symbol table index.
 * @returns Partitioned Foreign Canonical ID.
 */
export function amuEncodeForeignCanonicalId(foreignTableIndex: number): number {
  return (AMU_CANONICAL_FOREIGN | (foreignTableIndex & AMU_CANONICAL_PAYLOAD_MASK)) >>> 0;
}

/**
 * Encode an Intrinsic-Space Canonical ID (compiler primitive payload).
 *
 * @param intrinsicPayload - Non-zero intrinsic payload index.
 * @returns Partitioned Intrinsic Canonical ID.
 */
export function amuEncodeIntrinsicCanonicalId(intrinsicPayload: number): number {
  return (AMU_CANONICAL_INTRINSIC | (intrinsicPayload & AMU_CANONICAL_PAYLOAD_MASK)) >>> 0;
}

/**
 * Space tag of a Canonical ID (high 2 bits).
 *
 * @param canonicalId - Raw 32-bit ID.
 * @returns One of {@link AMU_CANONICAL_INTRINSIC} / LOCAL / FOREIGN.
 */
export function amuCanonicalSpace(canonicalId: number): number {
  return ((canonicalId >>> 0) & AMU_CANONICAL_SPACE_MASK) >>> 0;
}

/**
 * Payload bits of a Canonical ID.
 *
 * @param canonicalId - Raw 32-bit ID.
 * @returns Index into the space-specific table.
 */
export function amuCanonicalPayload(canonicalId: number): number {
  return (canonicalId >>> 0) & AMU_CANONICAL_PAYLOAD_MASK;
}

/**
 * Standalone structural type node for AMU signature contracts.
 *
 * Lives in the AMU layer only — no Phase5 / TypeInterner imports (§18.1).
 * The orchestrator maps {@link TypeRepr} ↔ {@link AmuTypeNode} at the boundary.
 * Nominal forms carry a `name` so cold-boot loads can remap session DefIds.
 */

/**
 * A named field inside an AMU structural record type.
 */
export interface AmuStructRecordField {
  /** Field name. */
  readonly name: string;
  /** Field type. */
  readonly ty: AmuTypeNode;
}

/**
 * A single interface bound inside an AMU `any` / intersection type.
 */
export interface AmuInterfaceBound {
  /** Session DefId at encode time (hint only; remapped by {@link name} on load). */
  readonly defId: number;
  /** Interface name used for cold-boot DefId remapping. */
  readonly name: string;
  /** Interface generic arguments. */
  readonly args: readonly AmuTypeNode[];
}

/**
 * A method-level generic parameter carried by an AMU `Fn` type node.
 *
 * The `id` is the writer session's local DefId of the generic parameter;
 * it is only ever matched against `TypeVar` nodes **inside the same
 * encoded blob** (the reading compiler seeds its decode-scope remap from
 * this list before decoding the function's parameter/return/raises
 * types). This mirrors how the signature contract's top-level
 * `genericParams` entries are matched, and keeps method-level parameters
 * (e.g. `fun alloc[T]` on an interface) identity-resolvable instead of
 * name-matched.
 */
export interface AmuFnGenericParamEntry {
  /** Writer-session DefId of the generic parameter (blob-local match key). */
  readonly id: number;
  /** Source-level parameter name (diagnostics + cold-boot allocation). */
  readonly name: string;
}

export type AmuTypeNode =
  | { readonly kind: "Primitive"; readonly prim: string }
  | {
      readonly kind: "Struct";
      readonly defId: number;
      readonly name: string;
      readonly args: readonly AmuTypeNode[];
    }
  | {
      readonly kind: "Enum";
      readonly defId: number;
      readonly name: string;
      readonly args: readonly AmuTypeNode[];
    }
  | {
      readonly kind: "Union";
      readonly defId: number;
      readonly name: string;
      readonly args: readonly AmuTypeNode[];
    }
  | {
      readonly kind: "Opaque";
      readonly defId: number;
      readonly name: string;
      readonly args: readonly AmuTypeNode[];
    }
  | { readonly kind: "Ref"; readonly inner: AmuTypeNode; readonly mutable: boolean }
  | { readonly kind: "Ptr"; readonly inner: AmuTypeNode }
  | { readonly kind: "Tuple"; readonly elems: readonly AmuTypeNode[] }
  | { readonly kind: "Array"; readonly elem: AmuTypeNode; readonly length: bigint }
  | { readonly kind: "Span"; readonly elem: AmuTypeNode }
  | {
      readonly kind: "Fn";
      readonly params: readonly AmuTypeNode[];
      readonly ret: AmuTypeNode;
      readonly raises: readonly AmuTypeNode[];
      /**
       * Method-level generic parameters declared on this function type
       * (e.g. `fun alloc[T](self: mut Self, value: T) -> Ptr[T]` on an
       * interface). Ids are writer-session-local and are resolved by the
       * reading compiler through a decode-scoped remap seeded from this
       * list — identity-based, never name matching (Master Plan §14.3.1).
       * Empty for non-generic function types.
       */
      readonly genericParams: readonly AmuFnGenericParamEntry[];
    }
  | { readonly kind: "Sum"; readonly arms: readonly AmuTypeNode[] }
  | { readonly kind: "Never" }
  | { readonly kind: "Void" }
  | { readonly kind: "TypeVar"; readonly id: number; readonly name: string }
  | { readonly kind: "Task"; readonly result: AmuTypeNode }
  | { readonly kind: "MutBypass"; readonly inner: AmuTypeNode }
  | { readonly kind: "Maybe"; readonly inner: AmuTypeNode }
  | {
      readonly kind: "EnumVariant";
      readonly enumDefId: number;
      readonly variantName: string;
      readonly args: readonly AmuTypeNode[];
    }
  | { readonly kind: "Error" }
  | { readonly kind: "Any"; readonly interfaces: readonly AmuInterfaceBound[] }
  | {
      readonly kind: "StructRecord";
      readonly fields: readonly AmuStructRecordField[];
      readonly open: boolean;
    };

/**
 * A field entry inside an {@link AmuSignatureContract}.
 */
export interface AmuSigField {
  /** Field name. */
  readonly name: string;
  /** Field type. */
  readonly ty: AmuTypeNode;
  /** Byte offset within the aggregate. */
  readonly offset: number;
  /** Whether the field has a default initializer. */
  readonly hasDefault: boolean;
  /** Whether the field carries a visibility modifier (`pub` / `pub(scope)`).
   * Part of the compiler-internal thread-safety rulesets (Master Plan
   * §13.5.1.1): module-private fields seal the type's interior state. */
  readonly isPublic: boolean;
}

/**
 * A parameter entry inside an {@link AmuSignatureContract}.
 */
export interface AmuSigParam {
  /** Parameter name. */
  readonly name: string;
  /** Parameter type. */
  readonly ty: AmuTypeNode;
  /** Whether the parameter has a default. */
  readonly hasDefault: boolean;
}

/**
 * Layout metadata inside an {@link AmuSignatureContract}.
 */
export interface AmuSigLayout {
  /** Total size in bytes. */
  readonly size: number;
  /** Alignment in bytes. */
  readonly align: number;
  /** Layout strategy discriminant string. */
  readonly reprKind: string;
  /** Optional align(N) value. */
  readonly alignN: number;
}

/**
 * A where-clause bound stored in an AMU signature contract (resolved types,
 * never AST — Spec §14.3).
 */
export type AmuWhereClause =
  | { readonly kind: "Bound"; readonly lhs: AmuTypeNode; readonly rhs: AmuTypeNode }
  | { readonly kind: "Equality"; readonly lhs: AmuTypeNode; readonly rhs: AmuTypeNode }
  | { readonly kind: "ReturnDepends"; readonly names: readonly string[] };

/**
 * An attribute entry with string-form arguments (e.g. `@derive(Copy, Clone)` →
 * name `"derive"`, args `["Copy","Clone"]`).
 */
export interface AmuAttributeEntry {
  /** Attribute name. */
  readonly name: string;
  /** String arguments extracted from Path/Ident attribute args. */
  readonly args: readonly string[];
}

/**
 * Lightweight serialized signature/bounds contract stored in Section 5
 * (Spec §14.3.1 Sec3 Signature Offset target; Plan §18.2).
 *
 * Encoded/decoded by {@link encodeAmuSignatureContract} /
 * {@link decodeAmuSignatureContract} in the writer/reader modules.
 */
/**
 * Function execution classification for AMU-loaded MIR without source
 * (Phase 8 item 3). Never derived from AST — stored in the signature contract.
 */
export type AmuFunKind = "ordinary" | "const" | "meta" | "extern";

/**
 * Import visibility for Section 3 items (Phase 8 item 3 / item 8).
 *
 * Public exports are importable from any package. `package`-scoped
 * (`pub(...)`) exports are recorded for §6.1 diagnostics but are NOT
 * importable cross-package. Non-importable helpers receive Section 3
 * records solely for Local-Space Canonical ID addressing.
 *
 * Wire encoding (v8): `0x00` = `non_importable`, `0x01` =
 * `public`, `0x02` = `package`. The full §6.1 tier is carried so a warm
 * consumer's refusal diagnostic states the same tier the cold path
 * would (`pub(package)` vs private).
 */
export type AmuVisibility = "public" | "package" | "non_importable";

/**
 * Encode an {@link AmuVisibility} tier into its Section 3 wire byte.
 *
 * @param v - The visibility tier.
 * @returns The wire byte.
 */
export function encodeAmuVisibilityByte(v: AmuVisibility): number {
  if (v === "public") {
    return 0x01;
  }
  if (v === "package") {
    return 0x02;
  }
  return 0x00;
}

/**
 * Decode a Section 3 visibility wire byte into an {@link AmuVisibility}.
 *
 * @param b - The wire byte.
 * @returns The visibility tier (unknown values decode fail-closed to
 *   `"non_importable"`).
 */
export function decodeAmuVisibilityByte(b: number): AmuVisibility {
  if (b === 0x01) {
    return "public";
  }
  if (b === 0x02) {
    return "package";
  }
  return "non_importable";
}

/**
 * Defining-package meta capabilities bits (Phase 8 item 3). Exact
 * `read_env` / `filesystem` / `network` from the defining package manifest.
 */
export interface AmuPackageCapabilities {
  /** Whether meta funs may read environment variables. */
  readonly readEnv: boolean;
  /** Whether meta funs may access the filesystem. */
  readonly filesystem: boolean;
  /** Whether meta funs may access the network. */
  readonly network: boolean;
}

export interface AmuSignatureContract {
  /** Canonical ID of the item. */
  readonly defId: number;
  /** Item kind (AMU Section 3 byte). */
  readonly itemKind: AmuItemKind;
  /**
   * Exact {@link SignatureKind} string so conform/extend/opaque distinctions
   * survive round-trip independently of {@link AmuItemKind}.
   */
  readonly signatureKind: string;
  /** Item name (also present in Sec1; duplicated for self-contained blobs). */
  readonly name: string;
  /** Self-type of the item. */
  readonly selfType: AmuTypeNode;
  /** Aggregate fields. */
  readonly fields: readonly AmuSigField[];
  /** Function parameters. */
  readonly params: readonly AmuSigParam[];
  /** Return type, or `null`. */
  readonly returnType: AmuTypeNode | null;
  /** Raises channel types. */
  readonly raises: readonly AmuTypeNode[];
  /**
   * Generic parameters as `(sessionId, name)` pairs. Names are authoritative
   * for cold-boot remapping; session IDs are encode-time hints.
   */
  readonly genericParams: readonly { readonly id: number; readonly name: string }[];
  /** Layout metadata, or `null`. */
  readonly layout: AmuSigLayout | null;
  /** Where-clause bounds (resolved types). */
  readonly whereClauses: readonly AmuWhereClause[];
  /** Attributes with string arguments. */
  readonly attributes: readonly AmuAttributeEntry[];
  /**
   * Whether the function's parameter list ends with C `...` (variadic FFI).
   * Required so cold-boot `signature_of` intercepts preserve call-site arity
   * rules for `extern "C"` variadics such as `snprintf`.
   */
  readonly isVariadic: boolean;
  /**
   * Ordinary / const / meta / extern classification (Phase 8 item 3).
   * Required so AMU-loaded meta enforces E0403 without source.
   */
  readonly funKind: AmuFunKind;
  /**
   * Public vs non-importable Local-Space helper (Phase 8 item 3 / item 8).
   */
  readonly visibility: AmuVisibility;
  /**
   * Intrinsic attribute identity (e.g. `"addr"`), or `null` for the explicit
   * no-intrinsic tag (Phase 8 item 3).
   */
  readonly intrinsicName: string | null;
  /**
   * Defining package identity hash (low 64 bits). Not a fourth Canonical-ID
   * partition — package identity only (Phase 8 item 3).
   */
  readonly definingPackageHash: bigint;
  /**
   * Defining module path as a Section 1 StringIndex into the AMU string pool
   * (Phase 8 item 3). Relative to package root — never an absolute path
   * (Phase 8 item 14).
   */
  readonly definingModulePathStringIndex: number;
  /**
   * Exact meta capability bits of the defining package (Phase 8 item 3).
   */
  readonly definingCapabilities: AmuPackageCapabilities;
}

/**
 * A signature blob pending Sec5 emission: raw contract bytes paired with the
 * Canonical ID they describe. The writer places these as Sec5 kind=signature
 * chunks and patches absolute offsets into Section 3/4.
 */
export interface AmuSignatureBlob {
  /** Canonical ID this blob describes. */
  readonly canonicalId: number;
  /** Encoded {@link AmuSignatureContract} bytes (no length prefix). */
  readonly bytes: Uint8Array;
}
