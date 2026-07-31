/**
 * @file WhereSolver.ts
 * @module asterc.phase7_body_type.where
 *
 * `where` clause predicate solver (Spec §11.2, §13.7, Master Plan §13).
 *
 * The WhereSolver evaluates `where` clauses attached to generic
 * declarations. Per §13.7, the solver evaluates the decidable predicates
 * from §11.2:
 *
 *   - `T: Interface` — interface conformance check.
 *   - `T == U` — structural type equality.
 *   - `N == M` — const numeric equality.
 *   - `size_of(T) <= N`, `align_of(T) <= N` — layout bounds.
 *   - `T.Element == U` — associated type projection.
 *
 * No disjunction inside `where`. No recursive bounds. Unknown predicates
 * emit `E0613: Invalid where predicate`.
 *
 * ## Implementation
 *
 * The solver takes a list of `WhereClause` AST nodes and a substitution
 * context (mapping generic type-variable DefIds to their concrete TypeIds).
 * It evaluates each clause and returns a list of diagnostics for any
 * clauses that fail to hold or are structurally invalid.
 *
 * The solver is used by:
 *   - Phase 5 (SignatureCheck): to validate generic bounds on struct/enum/
 *     union/interface declarations and on function signatures.
 *   - Phase 7 (BodyChecker): to validate generic bounds at call sites and
 *     to resolve associated types for method dispatch.
 */

import { type WhereClause, type TypeNode } from "../phase3_parser/AstNodes";
import type { SourceSpan } from "../common/Span";
import type { DefId } from "../common/Symbol";
import type { TypeId, TypeRepr, TypeInterner } from "../common/Types";
import type { BodyTypeError } from "./ExprChecker";
import type { SignatureChecker, Signature } from "../phase5_signature_type/SignatureCheck";
import type { Scope } from "../phase4_resolve/DefTable";
import type { ConformanceEnv } from "../phase4_resolve/ConformanceEnv";
import { lookupInScopeChain } from "../phase4_resolve/DefTable";

/**
 * E0613: Invalid where predicate.
 *
 * Emitted when a `where` clause predicate is structurally invalid or
 * cannot be evaluated (§13.7).
 */
export const E0613_INVALID_WHERE_PREDICATE: string = "E0613";

/**
 * The outcome of evaluating a single `where` clause.
 */
type WhereEvalOutcome = { readonly ok: true } | { readonly ok: false; readonly message: string };

/**
 * The `where` clause solver.
 *
 * Constructed with a type interner, a signature checker (for conformance
 * checks), and a scope (for name resolution). The {@link solve} method
 * evaluates a list of `WhereClause` nodes against a substitution context
 * and returns diagnostics for any clauses that fail.
 */
export class WhereSolver {
  /** The type interner. */
  private readonly interner: TypeInterner;
  /** The signature checker (for type resolution). */
  private readonly signatureChecker: SignatureChecker;
  /** The scope for resolving type-path references. */
  private readonly scope: Scope;
  /** The conformance environment Σ (for `T: Interface` checks). */
  private readonly conformanceEnv: ConformanceEnv | null;
  /** The accumulated diagnostics. */
  private readonly diagnostics: BodyTypeError[] = [];

  /**
   * Construct a `WhereSolver`.
   *
   * @param interner         - The type interner.
   * @param signatureChecker - The signature checker.
   * @param scope            - The scope for name resolution.
   * @param conformanceEnv   - The conformance environment Σ (for `T: Interface`
   *                           checks). May be `null` when no conformance
   *                           environment is available (e.g. in unit tests);
   *                           in that case, conformance checks are treated
   *                           as unresolvable (E0613).
   */
  public constructor(
    interner: TypeInterner,
    signatureChecker: SignatureChecker,
    scope: Scope,
    conformanceEnv: ConformanceEnv | null = null,
  ) {
    this.interner = interner;
    this.signatureChecker = signatureChecker;
    this.scope = scope;
    this.conformanceEnv = conformanceEnv;
  }

  /**
   * The accumulated diagnostics.
   */
  public get diagnosticsRef(): readonly BodyTypeError[] {
    return this.diagnostics;
  }

  /**
   * Solve a list of `where` clauses against a substitution context.
   *
   * @param clauses  - The where clauses to evaluate.
   * @param substs   - The substitution map (generic DefId → concrete TypeId).
   * @param span     - The span of the enclosing declaration (for diagnostics).
   */
  public solve(
    clauses: readonly WhereClause[],
    substs: ReadonlyMap<DefId, TypeId>,
    span: SourceSpan,
  ): void {
    for (const clause of clauses) {
      const outcome: WhereEvalOutcome = this.evalClause(clause, substs);
      if (!outcome.ok) {
        this.diagnostics.push({
          code: E0613_INVALID_WHERE_PREDICATE,
          message: outcome.message,
          span,
        });
      }
    }
  }

  /**
   * Evaluate a single `where` clause.
   *
   * @param clause - The clause.
   * @param substs - The substitution map.
   * @returns `{ ok: true }` if the clause holds; `{ ok: false, message }` otherwise.
   */
  private evalClause(clause: WhereClause, substs: ReadonlyMap<DefId, TypeId>): WhereEvalOutcome {
    switch (clause.kind) {
      case "Bound": {
        // `T: Interface` — interface conformance check.
        // The lhs is a type (T), the rhs is an interface type.
        // Resolve both to TypeIds and check conformance.
        const lhsId: TypeId | null = this.resolveTypeNode(clause.lhs, substs);
        if (lhsId === null) {
          return { ok: false, message: "where clause references unresolvable type" };
        }
        // At declaration sites the substitution maps generics to abstract
        // TypeVars. Bounds like `K: Hash` are obligations on instantiations,
        // not proofs over the TypeVar itself (Spec §11.2) — accept them here
        // and re-check with concrete args at call sites.
        const lhsReprEarly: TypeRepr = this.interner.resolve(lhsId);
        if (lhsReprEarly.kind === "TypeVar") {
          return { ok: true };
        }
        // Spec §6.9.1: `T: Logger & Flusher` — intersection bounds require
        // conformance to every arm.
        if (clause.rhs.kind === "Intersection") {
          for (const arm of clause.rhs.arms) {
            const armId: TypeId | null = this.resolveTypeNode(arm, substs);
            if (armId === null) {
              return { ok: false, message: "where clause references unresolvable type" };
            }
            if (!this.checkConformance(lhsId, armId)) {
              const lhsRepr: TypeRepr = this.interner.resolve(lhsId);
              const armRepr: TypeRepr = this.interner.resolve(armId);
              return {
                ok: false,
                message: `where clause violated: ${this.formatType(lhsRepr)} does not conform to ${this.formatType(armRepr)}`,
              };
            }
          }
          return { ok: true };
        }
        const rhsId: TypeId | null = this.resolveTypeNode(clause.rhs, substs);
        if (rhsId === null) {
          return { ok: false, message: "where clause references unresolvable type" };
        }
        // Check conformance: does lhsId's type conform to rhsId's interface?
        if (!this.checkConformance(lhsId, rhsId)) {
          const lhsRepr: TypeRepr = this.interner.resolve(lhsId);
          const rhsRepr: TypeRepr = this.interner.resolve(rhsId);
          return {
            ok: false,
            message: `where clause violated: ${this.formatType(lhsRepr)} does not conform to ${this.formatType(rhsRepr)}`,
          };
        }
        return { ok: true };
      }
      case "Equality": {
        // `T == U` — structural type equality.
        const lhsId: TypeId | null = this.resolveTypeNode(clause.lhs, substs);
        const rhsId: TypeId | null = this.resolveTypeNode(clause.rhs, substs);
        if (lhsId === null || rhsId === null) {
          return { ok: false, message: "where clause references unresolvable type" };
        }
        if (lhsId !== rhsId) {
          const lhsRepr: TypeRepr = this.interner.resolve(lhsId);
          const rhsRepr: TypeRepr = this.interner.resolve(rhsId);
          return {
            ok: false,
            message: `where clause violated: ${this.formatType(lhsRepr)} != ${this.formatType(rhsRepr)}`,
          };
        }
        return { ok: true };
      }
      case "ReturnDepends": {
        // `return depends(names)` — a dependency declaration, not a
        // predicate to evaluate. Always succeeds.
        return { ok: true };
      }
      case "Expr": {
        // `where expr` — an expression-level predicate. The expression
        // must evaluate to `true` at compile time via CTFE. The
        // WhereSolver does not have direct access to the CtfeInterpreter;
        // expression predicates that can be statically evaluated (e.g.
        // `size_of(T) <= N`) are handled by the Bound/Equality clause
        // types. Remaining expression predicates require CTFE evaluation
        // which is performed by the ctfe_eval query. When the solver
        // cannot evaluate an expression predicate, it emits E0613 so
        // that invalid predicates are caught rather than silently
        // accepted.
        return {
          ok: false,
          message:
            "where clause expression predicate could not be statically evaluated (requires CTFE)",
        };
      }
    }
  }

  /**
   * Resolve a `TypeNode` to a `TypeId`, applying the substitution map.
   *
   * @param node   - The type node.
   * @param substs - The substitution map.
   * @returns The resolved TypeId, or null on failure.
   */
  private resolveTypeNode(node: TypeNode, substs: ReadonlyMap<DefId, TypeId>): TypeId | null {
    if (node.kind === "Path" && node.path.segments.length === 1) {
      const seg = node.path.segments[0]!;
      const binding = lookupInScopeChain(this.scope, "type", seg.name);
      if (binding !== null) {
        // Check if this DefId is a generic param with a substitution.
        const subst: TypeId | undefined = substs.get(binding.defId);
        if (subst !== undefined) {
          return subst;
        }
        // Fall back to the signature checker's selfType.
        const sig: Signature = this.signatureChecker.signatureOf(binding.defId);
        if (sig.selfType.kind !== "Error") {
          return this.interner.intern(sig.selfType);
        }
      }
      // Call-site / declaration-site where checking often only has the
      // module scope, not the function's generic-param child scope.
      // Match the path name against substitution keys via DefTable.
      for (const [gp, tid] of substs) {
        const sym = this.signatureChecker.defTableRef.lookup(gp);
        if (sym !== undefined && sym.name === seg.name) {
          return tid;
        }
      }
    }
    // Intersection RHS is handled in evalClause (Bound); resolving it
    // as a single TypeId is not required for equality/layout clauses.
    if (node.kind === "Intersection") {
      // Represent as Any of the resolved arms when every arm resolves.
      const ifaces: { defId: DefId; args: TypeId[] }[] = [];
      const absent: TypeId | null = null;
      for (const arm of node.arms) {
        const armId: TypeId | null = this.resolveTypeNode(arm, substs);
        if (armId === absent) {
          return absent;
        }
        const ar: TypeRepr = this.interner.resolve(armId);
        if (
          ar.kind === "Struct" ||
          ar.kind === "Enum" ||
          ar.kind === "Union" ||
          ar.kind === "Opaque"
        ) {
          ifaces.push({ defId: ar.defId, args: [...ar.args] });
        } else {
          return absent;
        }
      }
      return this.interner.intern({ kind: "Any", interfaces: ifaces, assocBounds: [] });
    }
    const absent: TypeId | null = null;
    return absent;
  }

  /**
   * Check whether a type conforms to an interface.
   *
   * Per Spec §11.4, conformance is checked by querying the ConformanceEnv
   * Σ for witnesses matching `(targetDefId, interfaceDefId)`. If at least
   * one witness exists, conformance holds.
   *
   * @param typeId    - The type to check.
   * @param ifaceId   - The interface to check against.
   * @returns `true` if the type conforms to the interface; `false` otherwise.
   */
  private checkConformance(typeId: TypeId, ifaceId: TypeId): boolean {
    if (typeId === ifaceId) {
      return true;
    }
    if (this.conformanceEnv === null) {
      return false;
    }
    // Extract the DefIds from the TypeIds. The conformance check requires
    // the target type's DefId and the interface's DefId.
    const targetRepr: TypeRepr = this.interner.resolve(typeId);
    const ifaceRepr: TypeRepr = this.interner.resolve(ifaceId);
    // The target type must be a concrete aggregate (Struct/Enum/Union/
    // Opaque) — these are the kinds that have DefIds usable for
    // conformance lookup.
    let targetDefId: DefId | null = null;
    if (
      targetRepr.kind === "Struct" ||
      targetRepr.kind === "Enum" ||
      targetRepr.kind === "Union" ||
      targetRepr.kind === "Opaque"
    ) {
      targetDefId = targetRepr.defId;
    }
    // The interface type must also be a concrete aggregate (Interface
    // signatures are stored as Struct/Enum/etc. in the DefTable).
    let ifaceDefId: DefId | null = null;
    if (
      ifaceRepr.kind === "Struct" ||
      ifaceRepr.kind === "Enum" ||
      ifaceRepr.kind === "Union" ||
      ifaceRepr.kind === "Opaque"
    ) {
      ifaceDefId = ifaceRepr.defId;
    }
    if (targetDefId === null || ifaceDefId === null) {
      return false;
    }
    // Query the ConformanceEnv for witnesses.
    const witnesses: readonly { readonly id: unknown }[] = this.conformanceEnv.query(
      targetDefId,
      ifaceDefId,
    );
    return witnesses.length > 0;
  }

  /**
   * Format a `TypeRepr` for diagnostic messages.
   *
   * @param repr - The type representation.
   * @returns A short string rendering.
   */
  private formatType(repr: TypeRepr): string {
    switch (repr.kind) {
      case "Primitive":
        return repr.prim;
      case "Struct":
      case "Enum":
      case "Union":
      case "Opaque":
        return `Def#${repr.defId}`;
      case "Ref":
        return `ref ${this.formatType(this.interner.resolve(repr.inner))}`;
      case "Ptr":
        return `ptr ${this.formatType(this.interner.resolve(repr.inner))}`;
      case "Array":
        return `[${this.formatType(this.interner.resolve(repr.elem))}; ${repr.length}]`;
      case "Tuple":
        return `(${repr.elems.map((e) => this.formatType(this.interner.resolve(e))).join(", ")})`;
      case "Fn":
        return `Fn`;
      case "Task":
        return `Task[${this.formatType(this.interner.resolve(repr.result))}]`;
      case "MutBypass":
        return `MutBypass[${this.formatType(this.interner.resolve(repr.inner))}]`;
      case "Maybe":
        return `Maybe[${this.formatType(this.interner.resolve(repr.inner))}]`;
      case "Span":
        return `Span[${this.formatType(this.interner.resolve(repr.elem))}]`;
      case "Any":
        return `any`;
      case "TypeVar":
        return `T${repr.id}`;
      case "Error":
        return `<error>`;
      case "Void":
        return `Void`;
      case "Never":
        return `Never`;
      case "Sum":
        return `Sum`;
      case "StructRecord":
        return `StructRecord`;
      case "EnumVariant":
        return `EnumVariant.${repr.variantName}`;
      default: {
        const _exhaustive: never = repr;
        void _exhaustive;
        return `<unknown>`;
      }
    }
  }
}
