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

import { type WhereClause, type TypeNode, type Expr } from "../phase3_parser/AstNodes";
import type { SourceSpan } from "../common/Span";
import type { DefId } from "../common/Symbol";
import type { TypeId, TypeRepr, TypeInterner } from "../common/Types";
import { notFound, type NotFound, type LookupResult, ok } from "../common/Result";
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
        const lhsIdR: LookupResult<TypeId> = this.resolveTypeNode(clause.lhs, substs);
        if (!lhsIdR.ok) {
          // Non-path LHS (`{ x: U32 }: I`) is E0414 at signature check.
          // Do not also claim the type is unresolvable.
          if (clause.lhs.kind !== "Path") {
            return { ok: true };
          }
          return { ok: false, message: "where clause references unresolvable type" };
        }
        const lhsId: TypeId = lhsIdR.value;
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
            const armIdR: LookupResult<TypeId> = this.resolveTypeNode(arm, substs);
            if (!armIdR.ok) {
              return { ok: false, message: "where clause references unresolvable type" };
            }
            const armId: TypeId = armIdR.value;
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
        const rhsIdR: LookupResult<TypeId> = this.resolveTypeNode(clause.rhs, substs);
        if (!rhsIdR.ok) {
          return { ok: false, message: "where clause references unresolvable type" };
        }
        const rhsId: TypeId = rhsIdR.value;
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
        const lhsIdR: LookupResult<TypeId> = this.resolveTypeNode(clause.lhs, substs);
        const rhsIdR: LookupResult<TypeId> = this.resolveTypeNode(clause.rhs, substs);
        if (!lhsIdR.ok || !rhsIdR.ok) {
          return { ok: false, message: "where clause references unresolvable type" };
        }
        const lhsId: TypeId = lhsIdR.value;
        const rhsId: TypeId = rhsIdR.value;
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
        // `where expr` — an expression-level predicate (§11.2 / §13.7).
        // The decidable predicates are:
        //   - `size_of(T) <= N` / `align_of(T) <= N` — layout bounds.
        //   - `N == M` — const numeric equality.
        // Other expression predicates require CTFE evaluation (performed
        // by the ctfe_eval query at instantiation sites); the solver
        // emits E0613 for predicates it cannot statically evaluate so
        // that invalid predicates are caught rather than silently accepted.
        return this.evalExprPredicate(clause.expr, substs);
      }
    }
  }

  /**
   * Resolve a `TypeNode` to a `TypeId`, applying the substitution map.
   *
   * @param node   - The type node.
   * @param substs - The substitution map.
   * @returns A `LookupResult<TypeId>` — succeeds with the resolved TypeId,
   *          or fails with `NotFound` when the type cannot be resolved.
   */
  private resolveTypeNode(
    node: TypeNode,
    substs: ReadonlyMap<DefId, TypeId>,
  ): LookupResult<TypeId> {
    if (node.kind === "Path" && node.path.segments.length === 1) {
      const seg = node.path.segments[0]!;
      const binding = lookupInScopeChain(this.scope, "type", seg.name);
      if (binding !== null) {
        // Check if this DefId is a generic param with a substitution.
        const subst: TypeId | undefined = substs.get(binding.defId);
        if (subst !== undefined) {
          return ok<TypeId, NotFound>(subst);
        }
        // Fall back to the signature checker's selfType.
        const sig: Signature = this.signatureChecker.signatureOf(binding.defId);
        if (sig.selfType.kind !== "Error") {
          return ok<TypeId, NotFound>(this.interner.intern(sig.selfType));
        }
      }
      // Call-site / declaration-site where checking often only has the
      // module scope, not the function's generic-param child scope.
      // Match the path name against substitution keys via DefTable.
      for (const [gp, tid] of substs) {
        const sym = this.signatureChecker.defTableRef.lookup(gp);
        if (sym !== undefined && sym.name === seg.name) {
          return ok<TypeId, NotFound>(tid);
        }
      }
    }
    // Intersection RHS is handled in evalClause (Bound); resolving it
    // as a single TypeId is not required for equality/layout clauses.
    if (node.kind === "Intersection") {
      // Represent as Any of the resolved arms when every arm resolves.
      const ifaces: { defId: DefId; args: TypeId[] }[] = [];
      for (const arm of node.arms) {
        const armId: LookupResult<TypeId> = this.resolveTypeNode(arm, substs);
        if (!armId.ok) {
          return notFound<TypeId>();
        }
        const ar: TypeRepr = this.interner.resolve(armId.value);
        if (
          ar.kind === "Struct" ||
          ar.kind === "Enum" ||
          ar.kind === "Union" ||
          ar.kind === "Opaque"
        ) {
          ifaces.push({ defId: ar.defId, args: [...ar.args] });
        } else {
          return notFound<TypeId>();
        }
      }
      return ok<TypeId, NotFound>(
        this.interner.intern({ kind: "Any", interfaces: ifaces, assocBounds: [] }),
      );
    }
    return notFound<TypeId>();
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
   * Evaluate an expression-level `where` predicate (§11.2 / §13.7).
   *
   * Supports the decidable predicates:
   *  - `size_of(T) <= N` / `align_of(T) <= N` — layout bounds. The
   *    `size_of` / `align_of` call is resolved to a concrete `LayoutInfo`
   *    via the SignatureChecker, and the bound is compared against the
   *    integer literal N.
   *  - `N == M` — const numeric equality between two integer literals.
   *
   * Other expression predicates require CTFE evaluation (performed by
   * the `ctfe_eval` query at instantiation sites); the solver emits
   * E0613 for predicates it cannot statically evaluate.
   *
   * @param expr   - The predicate expression.
   * @param substs - The substitution map.
   * @returns The evaluation outcome.
   */
  private evalExprPredicate(expr: Expr, substs: ReadonlyMap<DefId, TypeId>): WhereEvalOutcome {
    // Pattern 1: `size_of(T) <= N` or `align_of(T) <= N`.
    // Parsed as: BinOp(Le | LeEq, Call(Path(size_of|align_of), [T]), IntLit(N))
    if (expr.kind === "BinOp" && (expr.op === "<=" || expr.op === "<")) {
      const lhs: Expr = expr.lhs;
      const rhs: Expr = expr.rhs;
      if (lhs.kind === "Call" && lhs.callee.kind === "Path" && lhs.args.length === 1) {
        const calleeName: string =
          lhs.callee.path.segments.length === 1 ? lhs.callee.path.segments[0]!.name : "";
        if (calleeName === "size_of" || calleeName === "align_of") {
          const typeArg: Expr = lhs.args[0]!.expr;
          // The type argument is a type, not a value — but in the AST it's
          // an Expr because GenericArg can be either Type or Expr. For
          // where-clause predicates, the parser represents the type
          // argument as a Path expression (e.g. `size_of(T)` where T is
          // a type parameter). Resolve it as a TypeNode via a Path.
          if (typeArg.kind === "Path") {
            const typeNode: TypeNode = {
              kind: "Path",
              path: typeArg.path,
              span: typeArg.span,
            };
            const typeIdR: LookupResult<TypeId> = this.resolveTypeNode(typeNode, substs);
            if (!typeIdR.ok) {
              return { ok: false, message: "size_of/align_of: unresolvable type argument" };
            }
            const typeId: TypeId = typeIdR.value;
            const layout: import("../phase5_signature_type/SignatureCheck").LayoutInfo | null =
              this.signatureChecker.layoutOfTypeId(typeId);
            if (layout === null) {
              return { ok: false, message: "size_of/align_of: type has no static layout" };
            }
            // Resolve the bound N (must be an integer literal).
            const boundNR: LookupResult<number> = this.evalConstIntExpr(rhs);
            if (!boundNR.ok) {
              return { ok: false, message: "size_of/align_of: bound is not a const integer" };
            }
            const boundN: number = boundNR.value;
            const actual: number = calleeName === "size_of" ? layout.size : layout.align;
            const satisfied: boolean = expr.op === "<=" ? actual <= boundN : actual < boundN;
            if (!satisfied) {
              return {
                ok: false,
                message: `where clause violated: ${calleeName}(${this.formatType(this.interner.resolve(typeId))}) = ${actual}, expected ${expr.op} ${boundN}`,
              };
            }
            return { ok: true };
          }
        }
      }
    }
    // Pattern 2: `N == M` — const numeric equality.
    if (expr.kind === "BinOp" && expr.op === "==") {
      const lhsNR: LookupResult<number> = this.evalConstIntExpr(expr.lhs);
      const rhsNR: LookupResult<number> = this.evalConstIntExpr(expr.rhs);
      if (lhsNR.ok && rhsNR.ok) {
        const lhsN: number = lhsNR.value;
        const rhsN: number = rhsNR.value;
        if (lhsN !== rhsN) {
          return {
            ok: false,
            message: `where clause violated: ${lhsN} != ${rhsN}`,
          };
        }
        return { ok: true };
      }
    }
    // Pattern 3: `N != M` — const numeric inequality.
    if (expr.kind === "BinOp" && expr.op === "!=") {
      const lhsNR: LookupResult<number> = this.evalConstIntExpr(expr.lhs);
      const rhsNR: LookupResult<number> = this.evalConstIntExpr(expr.rhs);
      if (lhsNR.ok && rhsNR.ok) {
        const lhsN: number = lhsNR.value;
        const rhsN: number = rhsNR.value;
        if (lhsN === rhsN) {
          return {
            ok: false,
            message: `where clause violated: ${lhsN} == ${rhsN} (expected !=)`,
          };
        }
        return { ok: true };
      }
    }
    // Unrecognized expression predicate — requires CTFE.
    return {
      ok: false,
      message:
        "where clause expression predicate could not be statically evaluated (requires CTFE)",
    };
  }

  /**
   * Evaluate a constant integer expression to a JavaScript number.
   *
   * Handles integer literals (with optional suffixes) and straightforward
   * binary arithmetic on integer literals (`+`, `-`, `*`). Returns a
   * `NotFound` failure for non-constant or non-integer expressions.
   *
   * @param expr - The expression to evaluate.
   * @returns A `LookupResult<number>` — succeeds with the integer value, or
   *          fails with `NotFound` when the expression is not a constant integer.
   */
  private evalConstIntExpr(expr: Expr): LookupResult<number> {
    if (expr.kind === "IntLit") {
      return ok<number, NotFound>(Number(expr.value));
    }
    if (expr.kind === "BinOp" && (expr.op === "+" || expr.op === "-" || expr.op === "*")) {
      const lhsR: LookupResult<number> = this.evalConstIntExpr(expr.lhs);
      const rhsR: LookupResult<number> = this.evalConstIntExpr(expr.rhs);
      if (!lhsR.ok || !rhsR.ok) {
        return notFound<number>();
      }
      const lhs: number = lhsR.value;
      const rhs: number = rhsR.value;
      if (expr.op === "+") {
        return ok<number, NotFound>(lhs + rhs);
      }
      if (expr.op === "-") {
        return ok<number, NotFound>(lhs - rhs);
      }
      return ok<number, NotFound>(lhs * rhs);
    }
    return notFound<number>();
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
