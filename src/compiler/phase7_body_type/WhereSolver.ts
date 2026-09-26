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
import { builtinDefIdForPrim } from "../common/Builtins";
import { notFound, type NotFound, type LookupResult, ok } from "../common/Result";
import type { BodyTypeError } from "./ExprChecker";
import type { SignatureChecker, Signature } from "../phase5_signature_type/SignatureCheck";
import type { Scope } from "../phase4_resolve/DefTable";
import type { ConformanceEnv } from "../phase4_resolve/ConformanceEnv";
import { lookupInScopeChain } from "../phase4_resolve/DefTable";
import type { MetaValue } from "../phase6_meta_ctfe/MetaVm";
import { metaInt, metaBool } from "../phase6_meta_ctfe/MetaVm";

/**
 * E0613: Invalid where predicate.
 *
 * Emitted when a `where` clause predicate is structurally invalid or
 * cannot be evaluated (§13.7).
 */
export const E0613_INVALID_WHERE_PREDICATE: string = "E0613";

/**
 * A `ctfe_eval` demand that {@link WhereSolver} needs before it can
 * decide a const-expression predicate (Master Plan §11.2 / §13.7).
 */
export interface WhereCtfeRequest {
  /** Const/`meta` callee or const-item DefId. */
  readonly targetDefId: DefId;
  /** Compile-time arguments (literals / nested CTFE results). */
  readonly args: readonly MetaValue[];
}

/**
 * Host that looks up already-demanded `ctfe_eval` results and records
 * pending demands. The Driver memo table is the cache; this host must
 * not interpret AST privately.
 */
export interface WhereCtfeHost {
  /**
   * Look up a previously demanded `ctfe_eval` result.
   *
   * @param targetDefId - Callee / const DefId.
   * @param args        - Compile-time arguments.
   * @returns `ok(value)` when the query has completed; `NotFound` to
   *          request a demand.
   */
  lookup(targetDefId: DefId, args: readonly MetaValue[]): LookupResult<MetaValue>;
  /**
   * Record a pending `ctfe_eval` demand for the `typecheck_body`
   * provider to issue via `ctx.demand("ctfe_eval", key)`.
   *
   * @param request - The pending evaluation.
   */
  notePending(request: WhereCtfeRequest): void;
}

/**
 * The outcome of evaluating a single `where` clause.
 */
type WhereEvalOutcome =
  | { readonly ok: true }
  | { readonly ok: false; readonly message: string }
  | { readonly deferred: true };

/**
 * Integer evaluation of a where-clause subexpression.
 *
 * `deferred` means a legal `ctfe_eval` demand is pending, or a const
 * generic is still a TypeVar at a generic declaration site.
 */
type ConstIntEval =
  | { readonly kind: "ok"; readonly value: number }
  | { readonly kind: "none" }
  | { readonly kind: "deferred" };

export function whereCtfeCacheKey(defId: DefId, args: readonly MetaValue[]): string {
  const parts: string[] = args.map((a: MetaValue): string => {
    if (a.kind === "Int") {
      return `I:${a.n.toString()}`;
    }
    if (a.kind === "Bool") {
      return `B:${a.b ? "1" : "0"}`;
    }
    if (a.kind === "Text") {
      return `T:${JSON.stringify(a.s)}`;
    }
    return a.kind;
  });
  return `${Number(defId)}:${parts.join("|")}`;
}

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
  /**
   * Optional `ctfe_eval` host (Master Plan §13.7). When absent, legal
   * const-fun predicates are recorded as deferred no-ops rather than
   * claiming the predicate is not statically evaluable.
   */
  private readonly ctfeHost: WhereCtfeHost | null;
  /** Const-generic integer substitutions (DefId → value). */
  private constSubsts: ReadonlyMap<DefId, bigint> = new Map();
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
   * @param ctfeHost         - Driver-memoized `ctfe_eval` lookup / pending
   *                           sink. May be `null` in tests.
   */
  public constructor(
    interner: TypeInterner,
    signatureChecker: SignatureChecker,
    scope: Scope,
    conformanceEnv: ConformanceEnv | null = null,
    ctfeHost: WhereCtfeHost | null = null,
  ) {
    this.interner = interner;
    this.signatureChecker = signatureChecker;
    this.scope = scope;
    this.conformanceEnv = conformanceEnv;
    this.ctfeHost = ctfeHost;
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
   * @param clauses     - The where clauses to evaluate.
   * @param substs      - The substitution map (generic DefId → concrete TypeId).
   * @param span        - The span of the enclosing declaration (for diagnostics).
   * @param constSubsts - Const-generic integer values (call-site instantiation).
   */
  public solve(
    clauses: readonly WhereClause[],
    substs: ReadonlyMap<DefId, TypeId>,
    span: SourceSpan,
    constSubsts: ReadonlyMap<DefId, bigint> = new Map(),
  ): void {
    this.constSubsts = constSubsts;
    for (const clause of clauses) {
      const outcome: WhereEvalOutcome = this.evalClause(clause, substs);
      if ("deferred" in outcome) {
        continue;
      }
      if (outcome.ok) {
        continue;
      }
      this.diagnostics.push({
        code: E0613_INVALID_WHERE_PREDICATE,
        message: outcome.message,
        span,
      });
    }
  }

  /**
   * Solve a list of RESOLVED where clauses against a substitution
   * context (call-site checking).
   *
   * The clause type positions were resolved at the DECLARING site (in
   * the callee's scope — {@link SignatureCheck.resolveWhereClausesInCurrentScope}),
   * so evaluation needs no scope at all: generic parameters appear as
   * `TypeVar { id: genericDefId }` inside the interned reprs and are
   * substituted structurally. Resolving the RAW AST nodes at the call
   * site instead would require the CALLEE's scope (the clause's nominal
   * heads — `Add` in `T: Add[T]` — are bound in the callee's module,
   * not the caller's) and would mis-resolve or silently drop applied
   * arguments. `ReturnDepends` clauses are skipped here: they are the
   * §9.7.4 borrow-boundary contract consumed by Phase 8, not a
   * type-bound obligation.
   *
   * @param resolved    - The declaring-scope-resolved clauses.
   * @param substs      - The substitution map (generic DefId → concrete TypeId).
   * @param span        - The span of the enclosing call (for diagnostics).
   * @param constSubsts - Const-generic integer values (call-site instantiation).
   */
  public solveResolved(
    resolved: readonly import("../phase5_signature_type/SignatureCheck").ResolvedWhereClause[],
    substs: ReadonlyMap<DefId, TypeId>,
    span: SourceSpan,
    constSubsts: ReadonlyMap<DefId, bigint> = new Map(),
  ): void {
    this.constSubsts = constSubsts;
    for (const clause of resolved) {
      if (clause.kind === "ReturnDepends") {
        continue;
      }
      // Substitute the generic TypeVars with the call-site arguments.
      const lhsId: TypeId = this.substituteTypeId(clause.lhs, substs);
      const rhsId: TypeId = this.substituteTypeId(clause.rhs, substs);
      const lhsRepr: TypeRepr = this.interner.resolve(lhsId);
      // An unbound generic at the LHS is an obligation on
      // instantiations, not a proof over the TypeVar itself (Spec
      // §11.2) — accept and let concrete call sites re-check.
      if (lhsRepr.kind === "TypeVar") {
        continue;
      }
      if (clause.kind === "Equality") {
        if (lhsId !== rhsId) {
          this.diagnostics.push({
            code: E0613_INVALID_WHERE_PREDICATE,
            message: `where clause violated: ${this.formatType(lhsRepr)} != ${this.formatType(this.interner.resolve(rhsId))}`,
            span,
          });
        }
        continue;
      }
      // Bound: `T: Interface` — the RHS may be an applied interface
      // repr or the resolved form of an intersection bound (an `Any`
      // carrying one interface instance per arm, Spec §6.9.1).
      const rhsRepr: TypeRepr = this.interner.resolve(rhsId);
      if (rhsRepr.kind === "Any") {
        for (const arm of rhsRepr.interfaces) {
          const armId: TypeId = this.interner.intern({
            kind: "Struct",
            defId: arm.defId,
            args: [...arm.args],
          });
          if (!this.checkConformance(lhsId, armId)) {
            this.diagnostics.push({
              code: E0613_INVALID_WHERE_PREDICATE,
              message: `where clause violated: ${this.formatType(lhsRepr)} does not conform to ${this.formatType(this.interner.resolve(armId))}`,
              span,
            });
            break;
          }
        }
        continue;
      }
      // Bound against a structural record (Spec §4.5 open-record
      // desugaring): satisfaction is FIELD-WISE — the LHS type must
      // declare AT LEAST the record's fields with exactly matching
      // types (Aster is invariant, Spec §4.7; extra fields are the
      // "at least" of the open bound). Nominal structs and closed
      // structural records both satisfy; everything else violates.
      if (rhsRepr.kind === "StructRecord") {
        if (!this.satisfiesStructuralRecord(lhsId, rhsRepr)) {
          this.diagnostics.push({
            code: E0613_INVALID_WHERE_PREDICATE,
            message: `where clause violated: ${this.formatType(lhsRepr)} does not satisfy the structural record bound ${this.formatType(rhsRepr)}`,
            span,
          });
        }
        continue;
      }
      if (!this.checkConformance(lhsId, rhsId)) {
        this.diagnostics.push({
          code: E0613_INVALID_WHERE_PREDICATE,
          message: `where clause violated: ${this.formatType(lhsRepr)} does not conform to ${this.formatType(rhsRepr)}`,
          span,
        });
      }
    }
  }

  /**
   * Check that a type satisfies a structural-record bound field-wise
   * (Spec §4.5): every record field must be declared by the type with an
   * exactly-matching (interned) type. Nominal structs substitute their
   * generic arguments into field types before comparison; closed
   * structural records compare their field maps directly.
   *
   * @param lhsId     - The (call-site substituted) bound subject's TypeId.
   * @param recordRhs - The bound's structural-record repr.
   * @returns `true` when every record field is present with an equal type.
   */
  private satisfiesStructuralRecord(
    lhsId: TypeId,
    recordRhs: TypeRepr & { kind: "StructRecord" },
  ): boolean {
    let lhsRepr: TypeRepr = this.interner.resolve(lhsId);
    while (lhsRepr.kind === "Ref" || lhsRepr.kind === "MutBypass") {
      lhsRepr = this.interner.resolve(lhsRepr.inner);
    }
    if (lhsRepr.kind === "StructRecord") {
      for (const [name, recTy] of recordRhs.fields) {
        const lhsFieldTy: TypeId | undefined = lhsRepr.fields.get(name);
        if (lhsFieldTy === undefined || lhsFieldTy !== recTy) {
          return false;
        }
      }
      return true;
    }
    if (
      lhsRepr.kind !== "Struct" &&
      lhsRepr.kind !== "Enum" &&
      lhsRepr.kind !== "Union" &&
      lhsRepr.kind !== "Opaque"
    ) {
      return false;
    }
    const sig: Signature = this.signatureChecker.signatureOf(lhsRepr.defId);
    for (const [name, recTy] of recordRhs.fields) {
      const fieldInfo = sig.fields.find((fi) => fi.name === name);
      if (fieldInfo === undefined) {
        return false;
      }
      let fieldTy: TypeRepr = fieldInfo.ty;
      if (lhsRepr.args.length > 0 && sig.genericParams.length > 0) {
        fieldTy = this.signatureChecker.substituteTypeVars(
          fieldInfo.ty,
          sig.genericParams,
          lhsRepr.args,
        );
      }
      if (this.interner.intern(fieldTy) !== recTy) {
        return false;
      }
    }
    return true;
  }

  /**
   * Substitute generic TypeVars throughout a resolved type repr.
   *
   * Call-site substitution maps generic DefIds to concrete TypeIds; in
   * the resolved-clause reprs the generics appear as
   * `TypeVar { id: genericDefId }` at every type position (head
   * arguments, pointee, elements, fields, return types, interface
   * instances). The walk is total — every TypeRepr kind is handled —
   * so no generic position can silently survive a call-site check.
   *
   * @param tid    - The interned type to substitute into.
   * @param substs - The substitution map (generic DefId → concrete TypeId).
   * @returns The substituted interned type.
   */
  private substituteTypeId(tid: TypeId, substs: ReadonlyMap<DefId, TypeId>): TypeId {
    const repr: TypeRepr = this.interner.resolve(tid);
    const sub = (t: TypeId): TypeId => this.substituteTypeId(t, substs);
    switch (repr.kind) {
      case "TypeVar": {
        // TypeVar.id carries the generic parameter's DefId value (the
        // substitution map is keyed by DefId) — see
        // ExprChecker.validateCalleeWhereClauses, which interns
        // `TypeVar { id: gp }`.
        const bound: TypeId | undefined = substs.get(repr.id as unknown as DefId);
        return bound !== undefined ? bound : tid;
      }
      case "Struct":
      case "Enum":
      case "Union":
      case "Opaque":
        return this.interner.intern({
          kind: repr.kind,
          defId: repr.defId,
          args: repr.args.map(sub),
        });
      case "Ref":
        return this.interner.intern({ kind: "Ref", inner: sub(repr.inner), mutable: repr.mutable });
      case "Ptr":
        return this.interner.intern({ kind: "Ptr", inner: sub(repr.inner) });
      case "Span":
        return this.interner.intern({ kind: "Span", elem: sub(repr.elem) });
      case "Task":
        return this.interner.intern({ kind: "Task", result: sub(repr.result) });
      case "Maybe":
        return this.interner.intern({ kind: "Maybe", inner: sub(repr.inner) });
      case "MutBypass":
        return this.interner.intern({ kind: "MutBypass", inner: sub(repr.inner) });
      case "Tuple":
        return this.interner.intern({ kind: "Tuple", elems: repr.elems.map(sub) });
      case "Array":
        return this.interner.intern({ kind: "Array", elem: sub(repr.elem), length: repr.length });
      case "Sum":
        return this.interner.intern({ kind: "Sum", arms: repr.arms.map(sub) });
      case "Fn":
        return this.interner.intern({
          kind: "Fn",
          params: repr.params.map(sub),
          ret: sub(repr.ret),
          raises: repr.raises.map(sub),
        });
      case "EnumVariant":
        return this.interner.intern({
          kind: "EnumVariant",
          enumDefId: repr.enumDefId,
          variantName: repr.variantName,
          args: repr.args.map(sub),
        });
      case "StructRecord": {
        const fields: Map<string, TypeId> = new Map();
        for (const [name, ftid] of repr.fields) {
          fields.set(name, sub(ftid));
        }
        return this.interner.intern({
          kind: "StructRecord",
          fields,
          open: repr.open,
        });
      }
      case "Any":
        return this.interner.intern({
          kind: "Any",
          interfaces: repr.interfaces.map((i) => ({ defId: i.defId, args: i.args.map(sub) })),
          assocBounds: [...repr.assocBounds],
        });
      case "Primitive":
      case "Never":
      case "Void":
      case "Error":
        return tid;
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
        // Decidable forms: layout bounds, const numeric equality, and
        // `const fun` / const-item CTFE (via the Driver `ctfe_eval` query).
        // Bare `true` and other non-propositions are E0613 (bad-code case 80).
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
        // A nominal type path carrying generic arguments — `Add[T]`,
        // `Iterator[T]` — resolves to the APPLIED repr: the head's
        // nominal DefId with every argument resolved through the
        // substitution map. Returning the head's argument-free selfType
        // here silently dropped the arguments, so call-site conformance
        // queries for arg-carrying bounds were evaluated against a
        // malformed repr. (The arguments must substitute: `T: Add[T]`
        // at a `T := U64` call site is the obligation `U64: Add[U64]`.)
        if (seg.generics.length > 0) {
          const args: TypeId[] = [];
          for (const g of seg.generics) {
            if (g.kind !== "Type") {
              // A const-generic argument (`[N]` with an expression) —
              // evaluated by the const path, not a type-bound
              // obligation; the arg carries no interface conformance
              // role in the bound.
              return notFound<TypeId>();
            }
            const argId: LookupResult<TypeId> = this.resolveTypeNode(g.ty, substs);
            if (!argId.ok) {
              return notFound<TypeId>();
            }
            args.push(argId.value);
          }
          return ok<TypeId, NotFound>(
            this.interner.intern({ kind: "Struct", defId: binding.defId, args }),
          );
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
    // conformance lookup. Primitive targets (`conform U64 to Add[U64]`)
    // have reserved builtin DefIds and are looked up through those.
    let targetDefId: DefId | null = null;
    if (
      targetRepr.kind === "Struct" ||
      targetRepr.kind === "Enum" ||
      targetRepr.kind === "Union" ||
      targetRepr.kind === "Opaque"
    ) {
      targetDefId = targetRepr.defId;
    } else if (targetRepr.kind === "Primitive") {
      // An unregistered primitive stays `null` (fail closed)
      // instead of silently resolving against Bool's DefId.
      targetDefId = builtinDefIdForPrim(targetRepr.prim);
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
            const boundNR: ConstIntEval = this.evalConstIntExpr(rhs, substs);
            if (boundNR.kind === "deferred") {
              return { deferred: true };
            }
            if (boundNR.kind !== "ok") {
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
    // Pattern 2: `N == M` — const numeric equality (literals, const
    // generics, and `const fun` results via `ctfe_eval`).
    if (expr.kind === "BinOp" && expr.op === "==") {
      const lhsNR: ConstIntEval = this.evalConstIntExpr(expr.lhs, substs);
      const rhsNR: ConstIntEval = this.evalConstIntExpr(expr.rhs, substs);
      if (lhsNR.kind === "deferred" || rhsNR.kind === "deferred") {
        return { deferred: true };
      }
      if (lhsNR.kind === "ok" && rhsNR.kind === "ok") {
        if (lhsNR.value !== rhsNR.value) {
          return {
            ok: false,
            message: `where clause violated: ${lhsNR.value} != ${rhsNR.value}`,
          };
        }
        return { ok: true };
      }
    }
    // Pattern 3: `N != M` — const numeric inequality.
    if (expr.kind === "BinOp" && expr.op === "!=") {
      const lhsNR: ConstIntEval = this.evalConstIntExpr(expr.lhs, substs);
      const rhsNR: ConstIntEval = this.evalConstIntExpr(expr.rhs, substs);
      if (lhsNR.kind === "deferred" || rhsNR.kind === "deferred") {
        return { deferred: true };
      }
      if (lhsNR.kind === "ok" && rhsNR.kind === "ok") {
        if (lhsNR.value === rhsNR.value) {
          return {
            ok: false,
            message: `where clause violated: ${lhsNR.value} == ${rhsNR.value} (expected !=)`,
          };
        }
        return { ok: true };
      }
    }
    // Pattern 4: `const fun` returning Bool on concrete args.
    if (expr.kind === "Call") {
      const ctfe: ConstIntEval | { kind: "bool"; value: boolean } = this.evalCtfeCall(expr, substs);
      if (ctfe.kind === "deferred") {
        return { deferred: true };
      }
      if (ctfe.kind === "bool") {
        if (!ctfe.value) {
          return { ok: false, message: "where clause violated: const fun predicate is false" };
        }
        return { ok: true };
      }
    }
    // Spec §11.2: not a decidable compile-time proposition (e.g. bare
    // `true`, disjunction). E0613 — not a missing-CTFE stand-in.
    return {
      ok: false,
      message: "invalid where predicate (not a decidable compile-time proposition)",
    };
  }

  /**
   * Evaluate a constant integer expression to a JavaScript number.
   *
   * Handles integer literals, const-generic substitutions, `const fun`
   * calls via {@link WhereCtfeHost}, and straightforward binary
   * arithmetic on those. Does not interpret arbitrary AST privately.
   *
   * @param expr   - The expression to evaluate.
   * @param substs - Type substitutions (used to detect unbound TypeVars).
   * @returns The evaluation status.
   */
  private evalConstIntExpr(expr: Expr, substs: ReadonlyMap<DefId, TypeId>): ConstIntEval {
    if (expr.kind === "IntLit") {
      return { kind: "ok", value: Number(expr.value) };
    }
    if (expr.kind === "Path") {
      const name: string | undefined =
        expr.path.segments.length === 1 ? expr.path.segments[0]!.name : undefined;
      if (name !== undefined) {
        const valueHit = lookupInScopeChain(this.scope, "value", name);
        if (valueHit !== null) {
          const constVal: bigint | undefined = this.constSubsts.get(valueHit.defId);
          if (constVal !== undefined) {
            return { kind: "ok", value: Number(constVal) };
          }
          const subst: TypeId | undefined = substs.get(valueHit.defId);
          if (subst !== undefined) {
            const substRepr: TypeRepr = this.interner.resolve(subst);
            if (substRepr.kind === "TypeVar") {
              return { kind: "deferred" };
            }
          }
          const itemSig: Signature = this.signatureChecker.signatureOf(valueHit.defId);
          if (itemSig.kind === "const" || itemSig.kind === "static") {
            return this.demandCtfeInt(valueHit.defId, []);
          }
        }
      }
      return { kind: "none" };
    }
    if (expr.kind === "Call") {
      const callRes = this.evalCtfeCall(expr, substs);
      if (callRes.kind === "deferred" || callRes.kind === "none") {
        return callRes;
      }
      if (callRes.kind === "ok") {
        return callRes;
      }
      return { kind: "none" };
    }
    if (expr.kind === "BinOp" && (expr.op === "+" || expr.op === "-" || expr.op === "*")) {
      const lhsR: ConstIntEval = this.evalConstIntExpr(expr.lhs, substs);
      const rhsR: ConstIntEval = this.evalConstIntExpr(expr.rhs, substs);
      if (lhsR.kind === "deferred" || rhsR.kind === "deferred") {
        return { kind: "deferred" };
      }
      if (lhsR.kind !== "ok" || rhsR.kind !== "ok") {
        return { kind: "none" };
      }
      if (expr.op === "+") {
        return { kind: "ok", value: lhsR.value + rhsR.value };
      }
      if (expr.op === "-") {
        return { kind: "ok", value: lhsR.value - rhsR.value };
      }
      return { kind: "ok", value: lhsR.value * rhsR.value };
    }
    return { kind: "none" };
  }

  /**
   * Evaluate a `Call` expression through the `ctfe_eval` query when the
   * callee is a `const`/`meta` function.
   *
   * @param expr   - The call expression.
   * @param substs - Type substitutions.
   * @returns Integer, boolean, deferred, or none.
   */
  private evalCtfeCall(
    expr: Extract<Expr, { kind: "Call" }>,
    substs: ReadonlyMap<DefId, TypeId>,
  ): ConstIntEval | { kind: "bool"; value: boolean } {
    if (expr.callee.kind !== "Path") {
      return { kind: "none" };
    }
    const name: string | undefined =
      expr.callee.path.segments.length === 1 ? expr.callee.path.segments[0]!.name : undefined;
    if (name === undefined) {
      return { kind: "none" };
    }
    const hit = lookupInScopeChain(this.scope, "value", name);
    if (hit === null) {
      return { kind: "none" };
    }
    if (!this.signatureChecker.isConstFunction(hit.defId)) {
      return { kind: "none" };
    }
    const args: MetaValue[] = [];
    for (const arg of expr.args) {
      if (arg.expr.kind === "IntLit") {
        args.push(metaInt(arg.expr.value));
        continue;
      }
      if (arg.expr.kind === "BoolLit") {
        args.push(metaBool(arg.expr.value));
        continue;
      }
      const nested: ConstIntEval = this.evalConstIntExpr(arg.expr, substs);
      if (nested.kind === "deferred") {
        return { kind: "deferred" };
      }
      if (nested.kind !== "ok") {
        return { kind: "none" };
      }
      args.push(metaInt(BigInt(nested.value)));
    }
    return this.demandCtfeValue(hit.defId, args);
  }

  /**
   * Demand `ctfe_eval` for an integer result.
   *
   * @param defId - Callee DefId.
   * @param args  - Compile-time arguments.
   * @returns Integer, deferred, or none.
   */
  private demandCtfeInt(defId: DefId, args: readonly MetaValue[]): ConstIntEval {
    const v = this.demandCtfeValue(defId, args);
    if (v.kind === "ok" || v.kind === "deferred" || v.kind === "none") {
      return v;
    }
    return { kind: "none" };
  }

  /**
   * Look up or enqueue a `ctfe_eval` demand.
   *
   * @param defId - Callee DefId.
   * @param args  - Compile-time arguments.
   * @returns The MetaValue interpreted as int/bool, or deferred/none.
   */
  private demandCtfeValue(
    defId: DefId,
    args: readonly MetaValue[],
  ): ConstIntEval | { kind: "bool"; value: boolean } {
    if (this.ctfeHost === null) {
      return { kind: "none" };
    }
    const looked: LookupResult<MetaValue> = this.ctfeHost.lookup(defId, args);
    if (!looked.ok) {
      this.ctfeHost.notePending({ targetDefId: defId, args });
      return { kind: "deferred" };
    }
    const value: MetaValue = looked.value;
    if (value.kind === "Int") {
      return { kind: "ok", value: Number(value.n) };
    }
    if (value.kind === "Bool") {
      return { kind: "bool", value: value.b };
    }
    return { kind: "none" };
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
