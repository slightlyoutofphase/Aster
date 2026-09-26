/**
 * @file ConformanceEnv.ts
 * @module asterc.phase4_resolve.conformance_env
 *
 * The lexical Conformance Environment Σ (Master Plan §10.3, Spec §11.4).
 *
 * Each lexical module maintains a `ConformanceEnv` mapping
 * `(TypeId, InterfaceId) -> WitnessId[]`. The `resolve_module` query
 * populates Σ with:
 *
 * - All `conform` blocks defined locally (Spec §6.10).
 * - All conformances transitively imported via `use` (from the source type's
 *   home module).
 *
 * Per Spec §11.4.2 (Strict Unambiguous Priority), multiple witnesses for the
 * same `(TypeId, InterfaceId)` pair are recorded as a list — they will be
 * resolved to a single witness or an ambiguity error at the point of use by
 * `lswr_resolve` in Phase 9.
 *
 * The `WitnessId` is a stable identifier derived from a cryptographic hash of
 * the conformance's AST, its module path, and its constraints (Spec §11.4.5).
 * This stability is what enables AMU-based incremental builds: when an
 * upstream `conform` block changes, its UUID changes, and the build system
 * can precisely invalidate only the downstream object files that relied on
 * that specific witness.
 */

import type { ConformDecl, ConformMember, TypeNode, WhereClause } from "../phase3_parser/AstNodes";
import type { SourceSpan } from "../common/Span";
import type { DefId, ModuleId, SymbolEntry } from "../common/Symbol";
import { createHash } from "node:crypto";

/**
 * A stable, deterministic identifier for a single `conform` block (a Witness
 * Table). Per Spec §11.4.5, this is a cryptographic hash of the conformance's
 * AST, its module path, and its constraints.
 *
 * The string form is `0x` + 32 hex chars (a 128-bit truncation of SHA-256,
 * sufficient for witness-identity purposes and compact to serialize).
 */
export type WitnessId = string & { readonly __brand: "WitnessId" };

/**
 * Construct a branded {@link WitnessId} from a raw string.
 *
 * @param raw - The raw string (must be `0x` + 32 hex chars).
 * @returns A branded `WitnessId`.
 */
function makeWitnessId(raw: string): WitnessId {
  return raw as WitnessId;
}

/**
 * A single entry in the conformance environment Σ: a witness binding a target
 * type to an interface, with its origin span and any `where` constraints.
 */
export interface WitnessEntry {
  /** The stable identifier for this witness (Spec §11.4.5). */
  readonly id: WitnessId;
  /** The DefId of the target type (the `T` in `conform T to ...`). */
  readonly targetType: DefId;
  /** The DefId of the interface (the `I` in `conform ... to I`). */
  readonly interfaceType: DefId;
  /** The DefId of the enclosing module. */
  readonly module: ModuleId;
  /** Where the `conform` block appears in source. */
  readonly span: SourceSpan;
  /** `where` clauses attached to the conformance (may constrain generics). */
  readonly whereClauses: readonly WhereClause[];
  /** The original `ConformDecl` AST (for downstream phases to inspect members). */
  readonly decl: ConformDecl;
}

/**
 * The conformance environment Σ: a map from `(targetTypeId, interfaceTypeId)`
 * to the list of witnesses that satisfy that pair in the current lexical
 * scope.
 *
 * Per Spec §11.4.1, Σ is populated exclusively by:
 *  1. Local `conform` blocks in the current file.
 *  2. Explicit imports (`use module.{Type}` intrinsically imports the
 *     conformances attached to `Type` in its home module).
 *  3. Explicit overrides via `using conform`.
 */
export class ConformanceEnv {
  /** The underlying map: `(targetTypeId, interfaceTypeId) -> WitnessEntry[]`. */
  private readonly table: Map<string, WitnessEntry[]> = new Map();
  /** All witnesses, indexed by `WitnessId` for O(1) lookup. */
  private readonly byId: Map<string, WitnessEntry> = new Map();

  /**
   * Intern a `(targetTypeId, interfaceTypeId)` pair into a string map key.
   *
   * @param target    - The target type's DefId.
   * @param interfaceId - The interface's DefId.
   * @returns The interned key.
   */
  private static key(target: DefId, interfaceId: DefId): string {
    return `${target}:${interfaceId}`;
  }

  /**
   * Register a witness. If a witness with the same `WitnessId` is already
   * registered, this is a no-op (the same conformance may be imported
   * multiple times via different `use` paths; it is still a single witness).
   *
   * @param entry - The witness to register.
   */
  public register(entry: WitnessEntry): void {
    if (this.byId.has(entry.id)) {
      return;
    }
    this.byId.set(entry.id, entry);
    const k: string = ConformanceEnv.key(entry.targetType, entry.interfaceType);
    const list: WitnessEntry[] | undefined = this.table.get(k);
    if (list === undefined) {
      this.table.set(k, [entry]);
    } else {
      list.push(entry);
    }
  }

  /**
   * Query Σ for all witnesses satisfying `(target, interfaceId)`.
   *
   * Per Spec §11.4.2 (Strict Unambiguous Priority), the caller (Phase 9
   * `lswr_resolve`) is responsible for checking `|W_match|`:
   *  - `0` → no witness (compile error).
   *  - `1` → bind this witness.
   *  - `>1` → ambiguity error (require explicit `using conform`).
   *
   * @param target      - The target type's DefId.
   * @param interfaceId - The interface's DefId.
   * @returns The list of matching witnesses (possibly empty, never `undefined`).
   */
  public query(target: DefId, interfaceId: DefId): readonly WitnessEntry[] {
    const k: string = ConformanceEnv.key(target, interfaceId);
    const list: WitnessEntry[] | undefined = this.table.get(k);
    return list === undefined ? [] : list;
  }

  /**
   * Look up a witness by its stable `WitnessId`.
   *
   * @param id - The witness ID.
   * @returns The witness entry, or `undefined` if not registered.
   */
  public lookupById(id: WitnessId): WitnessEntry | undefined {
    return this.byId.get(id);
  }

  /**
   * All registered witnesses, in insertion order.
   */
  public get all(): readonly WitnessEntry[] {
    return Array.from(this.byId.values());
  }

  /**
   * The total number of distinct witnesses.
   */
  public get size(): number {
    return this.byId.size;
  }
}

/**
 * Compute the deterministic `WitnessId` for a `conform` block (Spec §11.4.5).
 *
 * The UUID is derived from a SHA-256 hash of:
 *  - The target module's namespace path.
 *  - The target type's CANONICAL REFERENCE: the declaring module's namespace
 *    path plus the symbol's source name (`core.ops::Money`) — never the raw
 *    DefId numeral, which is an insertion-order index that renumbers when any
 *    upstream declaration is added and would change every downstream witness
 *    UUID.
 *  - The interface's canonical reference (same discipline).
 *  - A canonical stringification of the `where` clauses.
 *  - Canonical stringifications of the source-level `TypeNode`s when the
 *    caller supplies them (parameterized targets / interfaces).
 *  - The CANONICAL MEMBER SIGNATURES of the conform block (Spec §11.4.5:
 *    the hash input includes the block's canonical lowered-method-signature
 *    text) when the caller supplies them — editing a member's signature is
 *    a semantic change to the witness and MUST change its UUID.
 *
 * The result is truncated to 128 bits (32 hex chars) and prefixed with `0x`.
 *
 * @param moduleNamespace - The enclosing module's namespace path.
 * @param targetType       - The target type's DefId (resolved by the binder).
 * @param interfaceType    - The interface's DefId (resolved by the binder).
 * @param whereClauses     - The conformance's `where` clauses.
 * @param lookup           - The def-table lookup used to derive canonical
 *                           references (the caller owns the def table).
 * @param ifaceTypeNode    - The interface's source `TypeNode`, when available.
 * @param targetTypeNode   - The target's source `TypeNode`, when available.
 * @param members          - The conform block's members, canonicalized via
 *                           {@link canonicalizeConformMembers} (§11.4.5
 *                           input), when available.
 * @returns A stable, branded `WitnessId`.
 */
export function computeWitnessId(
  moduleNamespace: string,
  targetType: DefId,
  interfaceType: DefId,
  whereClauses: readonly WhereClause[],
  lookup: DefRefLookup,
  ifaceTypeNode?: TypeNode,
  targetTypeNode?: TypeNode,
  members?: readonly ConformMember[],
): WitnessId {
  const hasher = createHash("sha256");
  hasher.update(moduleNamespace, "utf8");
  hasher.update("\u0000");
  hasher.update(canonicalDefRef(targetType, lookup), "utf8");
  hasher.update("\u0000");
  hasher.update(canonicalDefRef(interfaceType, lookup), "utf8");
  hasher.update("\u0000");
  if (ifaceTypeNode) {
    hasher.update(canonicalizeType(ifaceTypeNode), "utf8");
    hasher.update("\u0000");
  }
  if (targetTypeNode) {
    hasher.update(canonicalizeType(targetTypeNode), "utf8");
    hasher.update("\u0000");
  }
  hasher.update(canonicalizeWhereClauses(whereClauses), "utf8");
  hasher.update("\u0000");
  if (members !== undefined) {
    hasher.update(canonicalizeConformMembers(members), "utf8");
  }
  const hex: string = hasher.digest("hex").slice(0, 32);
  return makeWitnessId(`0x${hex}`);
}

/**
 * Canonicalize a `conform` block's members into a deterministic signature
 * text for the §11.4.5 witness-identity hash.
 *
 * Per-member the text captures every identity-bearing signature component —
 * member kind, name (with its §11.7 hygiene tag), generic parameters,
 * parameter types, return type, and the member's own `where` clauses —
 * canonicalized through the SAME {@link canonicalizeType} /
 * {@link canonicalizeWhereClauses} machinery the header uses. Member order
 * is source order, which is deterministic for a given source text.
 *
 * This is deliberately a SIGNATURE hash, not a body hash: a conform member's
 * body flows through the AMU Sec-4 `irHash` channel (§14.3.2 Body/IR
 * diffing, `CacheManager.diffConformances`), which catches body edits for
 * invalidation; the UUID identity captures the block's DECLARATION shape.
 *
 * @param members - The conform block's members.
 * @returns The canonical signature text.
 */
export function canonicalizeConformMembers(members: readonly ConformMember[]): string {
  const parts: string[] = [String(members.length)];
  for (const m of members) {
    if (m.kind === "Fun") {
      const generics: string =
        m.generics === null
          ? "-"
          : m.generics.params
              .map((g) =>
                g.kind === "Type"
                  ? `T:${declIdentText(g.name)}:${g.hktArity}`
                  : `C:${declIdentText(g.name)}:${canonicalizeType(g.ty)}`,
              )
              .join(";");
      const params: string = m.params.params
        .map((p) => {
          if (p.kind === "Regular") {
            return `${p.const ? "const " : ""}${canonicalizeType(p.ty)}`;
          }
          return p.kind === "TypeParam" ? `type:${declIdentText(p.name)}` : "...";
        })
        .join(";");
      const ret: string = m.retType === null ? "-" : canonicalizeType(m.retType);
      const wheres: string = canonicalizeWhereClauses(m.whereClauses);
      parts.push(`F(${declIdentText(m.name)}|${generics}|${params}|${ret}|${wheres})`);
    } else if (m.kind === "Const") {
      parts.push(`C(${declIdentText(m.name)}:${canonicalizeType(m.ty)})`);
    } else if (m.kind === "TypeAlias") {
      parts.push(
        `A(${declIdentText(m.name)}${m.opaque ? ":opaque" : m.aliased === null ? "" : `:${canonicalizeType(m.aliased)}`})`,
      );
    } else if (m.kind === "Delegate") {
      const targets: string = m.targets.map(declIdentText).join(",");
      parts.push(`D(${targets}>${declIdentText(m.toField)})`);
    } else {
      parts.push("Err()");
    }
  }
  return parts.join(",");
}

/**
 * The canonical text of a declaration identifier: its name plus its §11.7
 * hygiene tag (absent / `0` = untagged), so quote-synthesized members and
 * user-written members of the same name never collapse to one identity.
 *
 * @param id - The declaration identifier.
 * @returns The canonical text.
 */
function declIdentText(id: {
  readonly kind: string;
  readonly name?: string;
  readonly hygieneId?: number;
}): string {
  const name: string = id.kind === "Name" ? (id.name ?? "") : `<${id.kind}>`;
  const hygiene: number = id.hygieneId ?? 0;
  return hygiene === 0 ? name : `${name}#h${hygiene}`;
}

/**
 * The def-table lookup `computeWitnessId` / {@link canonicalDefRef} use to
 * derive canonical references: the caller owns the def table; this callback
 * resolves a DefId to its symbol entry (name + declaring module).
 */
export type DefRefLookup = (defId: DefId) => SymbolEntry | undefined;

/**
 * The canonical reference of a nominal declaration: its declaring module's
 * namespace path plus its source name (e.g. `core.ops::Money`).
 *
 * Module symbols (and parentless synthetics such as builtins) use their own
 * name, which for modules IS the namespace path. A DefId whose entry cannot
 * be resolved falls back to a `#<numeral>` marker — that path is taken only
 * for synthetic/reserved identities whose numerals are compiler-stable by
 * construction; every registered declaration resolves to its stable
 * namespace-qualified name, so witness identity is unaffected by DefId
 * renumbering.
 *
 * @param defId  - The nominal declaration's DefId.
 * @param lookup - The def-table lookup.
 * @returns The canonical reference string.
 */
export function canonicalDefRef(defId: DefId, lookup: DefRefLookup): string {
  const entry: SymbolEntry | undefined = lookup(defId);
  if (entry === undefined) {
    return `#${defId as number}`;
  }
  if (entry.parentModule === null) {
    return entry.name;
  }
  const moduleEntry: SymbolEntry | undefined = lookup(entry.parentModule);
  if (moduleEntry === undefined) {
    return `#${defId as number}`;
  }
  return `${moduleEntry.name}::${entry.name}`;
}

/**
 * Canonicalize a list of `where` clauses into a deterministic string for
 * hashing. This intentionally captures the structural shape of each clause
 * without resolving names (the binder has not yet resolved them when this
 * function is called during declaration registration).
 *
 * @param clauses - The `where` clauses.
 * @returns A canonical string representation.
 */
function canonicalizeWhereClauses(clauses: readonly WhereClause[]): string {
  const parts: string[] = [];
  for (const c of clauses) {
    if (c.kind === "Bound") {
      parts.push(`B(${canonicalizeType(c.lhs)}:${canonicalizeType(c.rhs)})`);
    } else if (c.kind === "Equality") {
      parts.push(`E(${canonicalizeType(c.lhs)}==${canonicalizeType(c.rhs)})`);
    } else if (c.kind === "ReturnDepends") {
      const names: string = c.names
        .map((n) => (n.kind === "Name" ? n.name : "<unquote>"))
        .join(",");
      parts.push(`RD(${names})`);
    } else if (c.kind === "Expr") {
      parts.push("X");
    }
  }
  return parts.join(",");
}

/**
 * Canonicalize a `TypeNode` into a deterministic string for hashing. This
 * captures only the structural shape of the type (path names, prefix kinds,
 * arity). Full type resolution is performed by the signature-checking phase
 * (Phase 5), which consults the `DefId`s the binder assigns.
 *
 * @param ty - The type node.
 * @returns A canonical string representation.
 */
export function canonicalizeType(ty: TypeNode): string {
  if (!ty) {
    return "";
  }
  if (ty.kind === "Path") {
    return ty.path.segments
      .map((s) => {
        if (s.generics && s.generics.length > 0) {
          const gStr: string = s.generics
            .map((g) => {
              if (g && g.kind === "Type" && g.ty !== null && typeof g.ty === "object") {
                return canonicalizeType(g.ty);
              }
              return "Const";
            })
            .join(",");
          return `${s.name}[${gStr}]`;
        }
        return s.name;
      })
      .join(".");
  }
  if (ty.kind === "Ref") {
    return `Ref${ty.mutable ? "Mut" : ""}(${canonicalizeType(ty.inner)})`;
  }
  if (ty.kind === "Ptr") {
    return `Ptr(${canonicalizeType(ty.inner)})`;
  }
  if (ty.kind === "Any") {
    return `Any(${canonicalizeType(ty.inner)})`;
  }
  if (ty.kind === "Tuple") {
    return `Tup(${ty.elems ? ty.elems.map(canonicalizeType).join(",") : ""})`;
  }
  if (ty.kind === "Array") {
    return `Arr(${canonicalizeType(ty.elem)})`;
  }
  if (ty.kind === "Fn") {
    return `Fn(${ty.params.map(canonicalizeType).join(",")}->${canonicalizeType(ty.ret)})`;
  }
  if (ty.kind === "Sum") {
    return `Sum(${ty.arms.map(canonicalizeType).join("|")})`;
  }
  if (ty.kind === "Intersection") {
    return `And(${ty.arms.map(canonicalizeType).join("&")})`;
  }
  if (ty.kind === "StructRecord") {
    return `Rec(${ty.fields.map((f) => (f.name.kind === "Name" ? f.name.name : "?")).join(",")}${ty.open ? "+" : ""})`;
  }
  if (ty.kind === "Infer") {
    return "_";
  }
  if (ty.kind === "Unquote") {
    return "Unquote";
  }
  if (ty.kind === "Where") {
    return `Where(${canonicalizeType(ty.base)}|${canonicalizeWhereClauses(ty.clauses)})`;
  }
  return "Err";
}
