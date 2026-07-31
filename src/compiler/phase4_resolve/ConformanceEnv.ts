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

import type { ConformDecl, TypeNode, WhereClause } from "../phase3_parser/AstNodes";
import type { SourceSpan } from "../common/Span";
import type { DefId, ModuleId } from "../common/Symbol";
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
 *  - The target type's source-level name.
 *  - The interface's source-level name.
 *  - A canonical stringification of the `where` clauses.
 *
 * The result is truncated to 128 bits (32 hex chars) and prefixed with `0x`.
 *
 * @param moduleNamespace - The enclosing module's namespace path.
 * @param targetType       - The target type's DefId (resolved by the binder).
 * @param interfaceType    - The interface's DefId (resolved by the binder).
 * @param whereClauses     - The conformance's `where` clauses.
 * @returns A stable, branded `WitnessId`.
 */
export function computeWitnessId(
  moduleNamespace: string,
  targetType: DefId,
  interfaceType: DefId,
  whereClauses: readonly WhereClause[],
  ifaceTypeNode?: TypeNode,
  targetTypeNode?: TypeNode,
): WitnessId {
  const hasher = createHash("sha256");
  hasher.update(moduleNamespace, "utf8");
  hasher.update("\u0000");
  hasher.update(String(targetType));
  hasher.update("\u0000");
  hasher.update(String(interfaceType));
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
  const hex: string = hasher.digest("hex").slice(0, 32);
  return makeWitnessId(`0x${hex}`);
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
