/**
 * @file StmtChecker.ts
 * @module asterc.phase7_body_type.stmt_checker
 *
 * Phase 7 per-statement typechecker (Master Plan §13.1).
 *
 * The `StmtChecker` walks each statement in a function body, type-
 * checking the binding forms (`let`, `var`), the `defer` expression
 * queue, expression statements, and nested declarations. It delegates
 * expression typechecking to {@link ExprChecker}.
 *
 * ## Scope Management
 *
 * The body of a function is a single `Scope` chain rooted at the
 * module-top scope. Entering a `Block`, `If` arm, `Match` arm, `For`
 * body, `While` body, etc. pushes a child scope; exiting pops it. The
 * `StmtChecker` consults the {@link BodyContext} for the current scope
 * and pushes/pops as needed.
 *
 * ## Defer Tracking
 *
 * Per Spec §7.4, `defer` expressions are collected in a LIFO queue per
 * scope. The `StmtChecker` records each `defer` expression in the body
 * context's defer stack so the BodyChecker can emit cleanup code (or
 * verify static drop analysis) at scope exit. Deferred expressions are
 * typechecked in the enclosing scope's context but with the `inDefer`
 * effect-context flag set, enforcing that they are infallible and
 * non-suspending (Spec §7.4, §13.4).
 *
 * ## Let/Var Bindings
 *
 * Each `let`/`var` statement:
 *  1. Resolves the pattern's type annotation (if present) via the
 *     ExprChecker's type resolver.
 *  2. Typechecks the initializer against the annotation (or infers
 *     the type from the initializer when no annotation is present).
 *  3. Allocates an ephemeral DefId for each name in the pattern and
 *     binds it into the current scope.
 *
 * The resulting binding's TypeId is recorded in the BodyContext's
 * `localTypes` map (keyed by DefId) so that subsequent references can
 * look up the type in O(1).
 */

import type { Stmt, Pattern, Decl } from "../phase3_parser/AstNodes";
import type { SourceSpan } from "../common/Span";
import type { DefId, SymbolKind } from "../common/Symbol";
import type { Namespace } from "../phase4_resolve/DefTable";
import { symbolKindForDecl } from "../phase4_resolve/NameBinder";
import type { TypeId } from "../common/Types";
import type { EffectChecker } from "./EffectChecker";
import type { ExprChecker } from "./ExprChecker";
import type { BodyContext } from "./BodyChecker";

/**
 * The Phase 7 per-statement typechecker.
 *
 * Constructed once per function body. Holds a reference to the parent
 * ExprChecker (for expression typechecking) and the BodyContext (for
 * scope and effect management).
 */
/**
 * Whether a `defer` operand does nothing (Spec §14.5.2).
 *
 * A literal, an empty block, or a bare path has no side effect. A call
 * is not a no-op.
 *
 * @param expr - The deferred expression.
 * @returns `true` when the defer cannot run meaningful work.
 */
function deferBodyIsNoOp(expr: import("../phase3_parser/AstNodes").Expr): boolean {
  if (
    expr.kind === "IntLit" ||
    expr.kind === "FloatLit" ||
    expr.kind === "BoolLit" ||
    expr.kind === "StringLit" ||
    expr.kind === "CharLit" ||
    expr.kind === "Path"
  ) {
    return true;
  }
  return expr.kind === "Block" && expr.stmts.length === 0;
}

export class StmtChecker {
  /** The effect checker. */
  private readonly effectChecker: EffectChecker;
  /** The expression checker (delegated for expression statements). */
  private readonly exprChecker: ExprChecker;
  /** The body context. */
  private readonly bodyContext: BodyContext;

  /**
   * Construct a `StmtChecker`.
   *
   * @param effectChecker     - The effect checker.
   * @param exprChecker       - The expression checker.
   * @param bodyContext       - The body context.
   */
  public constructor(
    effectChecker: EffectChecker,
    exprChecker: ExprChecker,
    bodyContext: BodyContext,
  ) {
    this.effectChecker = effectChecker;
    this.exprChecker = exprChecker;
    this.bodyContext = bodyContext;
  }

  /**
   * Typecheck a single statement. Returns the statement's "value type":
   *  - For `Expr` statements: the expression's type.
   *  - For `Let`/`Var`/`Defer`: Void.
   *  - For `Decl`: Void (nested declarations are rare in function bodies).
   *  - For `ErrorStmt`: Error.
   *
   * @param stmt     - The statement to typecheck.
   * @param expected - The expected type for expression statements (used
   *                  by the trailing-expression rule).
   * @returns The statement's value type.
   */
  public checkStmt(stmt: Stmt, expected: TypeId | null): TypeId {
    switch (stmt.kind) {
      case "Let":
        return this.checkLet(stmt, expected);
      case "Var":
        return this.checkVar(stmt, expected);
      case "Defer":
        return this.checkDefer(stmt);
      case "Expr":
        return this.exprChecker.checkExpr(stmt.expr, expected);
      case "Decl":
        return this.checkNestedDecl(stmt.decl);
      case "ErrorStmt":
        return this.exprChecker.errorType;
    }
  }

  /**
   * Typecheck a `let pattern [: Type] = init` statement.
   *
   * The pattern is bound into the current scope. If a type annotation
   * is present, the initializer is checked against it; otherwise the
   * type is inferred from the initializer.
   *
   * @param stmt     - The `let` statement to typecheck.
   * @param expected - The expected type propagated from the enclosing
   *                  context (used for bidirectional inference when
   *                  this `let` binds the function body's tail result
   *                  and has no type annotation).
   * @returns Void (let statements do not produce a value).
   */
  private checkLet(stmt: Extract<Stmt, { kind: "Let" }>, expected: TypeId | null): TypeId {
    return this.checkLetOrVar(
      stmt.pattern,
      stmt.typeAnn,
      stmt.init,
      stmt.span,
      false,
      stmt.moveMode,
      expected,
    );
  }

  /**
   * Typecheck a `var pattern [: Type] = init` statement.
   *
   * @param stmt     - The `var` statement to typecheck.
   * @param expected - The expected type propagated from the enclosing
   *                  context (used for bidirectional inference when
   *                  this `var` binds the function body's tail result
   *                  and has no type annotation, with no intervening
   *                  reassignment).
   * @returns Void (var statements do not produce a value).
   */
  private checkVar(stmt: Extract<Stmt, { kind: "Var" }>, expected: TypeId | null): TypeId {
    return this.checkLetOrVar(
      stmt.pattern,
      stmt.typeAnn,
      stmt.init,
      stmt.span,
      true,
      stmt.moveMode,
      expected,
    );
  }

  /**
   * Shared implementation of `let` and `var` binding typechecking.
   *
   * When no type annotation is present and `expected` is non-null,
   * `expected` is propagated to the initializer's typecheck. Callers
   * only supply a non-null `expected` for the tail-inferred pattern
   * `let val = <expr>; val` (where the trailing `val` is the function
   * body's last statement and `expected` is the declared return type).
   * Ordinary / discard bindings (`let _ = …`) receive `null` so that
   * initializers such as `handle … case _ => 0 end` are typed from the
   * success path (Spec §7.6), not from a surrounding `Void` return.
   *
   * @param pattern   - The binding pattern.
   * @param typeAnn   - Optional type annotation.
   * @param init      - The initializer expression.
   * @param span      - The statement's source span.
   * @param mutable   - Whether the binding is mutable (`var` vs `let`).
   * @param moveMode  - Whether this is `let move` / `var move`.
   * @param expected  - The expected type for the initializer (used only
   *                   when no type annotation is present).
   * @returns Void (let/var statements do not produce a value).
   */
  private checkLetOrVar(
    pattern: Pattern,
    typeAnn: import("../phase3_parser/AstNodes").TypeNode | null,
    init: import("../phase3_parser/AstNodes").Expr,
    span: SourceSpan,
    mutable: boolean,
    moveMode: boolean,
    expected: TypeId | null,
  ): TypeId {
    // Spec §5.2: `let move x = r.field` of a Finalizer
    // type must emit E0609 (unary `move` already handled in checkMove).
    // Field projections may be FieldAccess or multi-segment Path.
    if (moveMode) {
      this.exprChecker.checkFinalizerPartialMove(init, span);
    }
    // Named closure bindings are pre-bound so the body can resolve the
    // closure's own name (Master Plan §13.4.1: E0614 direct recursion).
    if (init.kind === "Closure" && pattern.kind === "Ident") {
      let annotated: TypeId | null = null;
      if (typeAnn !== null) {
        annotated = this.exprChecker.resolveTypeNode(typeAnn);
        this.exprChecker.rejectRuntimeNat(annotated, typeAnn.span);
      }
      const bindType: TypeId = this.exprChecker.bindNamedClosureThenCheck(
        pattern.name,
        init,
        annotated,
        expected,
        mutable,
      );
      if (this.exprChecker.consumeLastClosureRequiresUnique()) {
        this.bodyContext.markUniqueCaptureLocal(pattern.name);
      }
      if (this.exprChecker.consumeLastClosureCapturedBorrow()) {
        this.bodyContext.markBorrowCapturingClosureLocal(pattern.name);
      }
      const namedCaps: readonly TypeId[] | null = this.exprChecker.consumeLastClosureCaptureTypes();
      if (namedCaps !== null) {
        this.exprChecker.noteClosureCaptureTypes(pattern.name, namedCaps);
      }
      void bindType;
      return this.exprChecker.voidType;
    }
    let bindType: TypeId;
    if (typeAnn !== null) {
      // Resolve the annotation type via the TYPE namespace (where
      // builtin primitive types like `Usize`, `Bool`, `I32` are
      // registered by Phase 4's prelude binding), then check the
      // initializer against it. The binding's type is the annotation
      // (not the initializer's inferred type) — this is what lets
      // `var res: Text | U32 = ""` keep `res` typed as `Text | U32`
      // rather than collapsing to the initializer's `Text` type.
      // Master Plan §13.1: the initializer's checked type must be
      // compatible with the annotation (literal fitting, variant
      // injection, sum-arm matching) — an incompatible initializer is
      // an error, never a silent reinterpretation of the value.
      const annType: TypeId = this.exprChecker.resolveTypeNode(typeAnn);
      // Spec §4.1: `Nat` is compile-time only.
      this.exprChecker.rejectRuntimeNat(annType, typeAnn.span);
      this.exprChecker.checkInitAgainstDest(init, annType, init.span, "initializer");
      bindType = annType;
    } else if (expected !== null) {
      // Bidirectional inference: propagate the expected type to the
      // initializer. This is critical for patterns like
      // `let val = handle ... case _ => 0 end; val` where the function
      // returns `U32` — without this, `0` would default to `I64`
      // (Spec §4.7) and fail to unify.
      bindType = this.exprChecker.checkExpr(init, expected);
    } else {
      // Infer from the initializer.
      bindType = this.exprChecker.checkExpr(init, null);
    }
    // Bind the pattern (allocates ephemeral DefIds and records each
    // name's TypeId and mutability in the BodyContext).
    this.exprChecker.bindPattern(pattern, bindType, mutable);
    if (pattern.kind === "Ident") {
      // Spec §12.2.1 Linear Anti-Leak bookkeeping: record the bound name
      // when its initializer (a) captures a local borrow region (a
      // borrow-capturing spawn) or (b) is a value that CONTAINS such a
      // task — a composite literal over noted locals (`let h = Holder {
      // t: t }`), a path alias of an already-noted container
      // (`let h2 = h`), or a composite over those aliases. Container and
      // alias tracking is what makes a subsequent `MutBypass.new(h)`
      // see the borrowed task one value indirection deeper; rule 1's
      // "any struct containing a Task[T]" otherwise stops at the direct
      // form.
      if (
        this.exprChecker.exprCapturesLocalBorrowRegions(init) ||
        this.exprChecker.exprContainsNotedTaskLocal(init)
      ) {
        this.exprChecker.noteBorrowedRegionTaskLocal(pattern.name);
      }
    }
    // Spec §8.2: Unique-capture closures assigned to a
    // local must be tracked so call sites can require `var`.
    if (init.kind === "Closure" && this.exprChecker.consumeLastClosureRequiresUnique()) {
      if (pattern.kind === "Ident") {
        this.bodyContext.markUniqueCaptureLocal(pattern.name);
      }
    } else {
      // Clear the flag when the init was not a Unique-capture closure
      // (checkClosure may have set it on a nested expression).
      void this.exprChecker.consumeLastClosureRequiresUnique();
    }
    if (init.kind === "Closure" && this.exprChecker.consumeLastClosureCapturedBorrow()) {
      if (pattern.kind === "Ident") {
        this.bodyContext.markBorrowCapturingClosureLocal(pattern.name);
      }
    } else {
      void this.exprChecker.consumeLastClosureCapturedBorrow();
    }
    const captureTypes: readonly TypeId[] | null =
      this.exprChecker.consumeLastClosureCaptureTypes();
    if (init.kind === "Closure" && pattern.kind === "Ident" && captureTypes !== null) {
      this.exprChecker.noteClosureCaptureTypes(pattern.name, captureTypes);
    } else if (
      pattern.kind === "Ident" &&
      init.kind === "Path" &&
      init.path.segments.length === 1
    ) {
      const aliased: readonly TypeId[] | null = this.exprChecker.closureCaptureTypesOf(
        init.path.segments[0]!.name,
      );
      if (aliased !== null) {
        this.exprChecker.noteClosureCaptureTypes(pattern.name, aliased);
      }
    }
    return this.exprChecker.voidType;
  }

  /**
   * Typecheck a `defer expr` statement.
   *
   * Per Spec §7.4: deferred expressions must be infallible (no `raises`,
   * no `try`) and non-suspending (no `await`). The StmtChecker records
   * the defer expression in the body context's defer stack and
   * typechecks it in a child effect context with `inDefer === true`.
   */
  private checkDefer(stmt: Extract<Stmt, { kind: "Defer" }>): TypeId {
    if (deferBodyIsNoOp(stmt.expr)) {
      this.exprChecker.reportWarning("W0041", "defer body is a no-op", stmt.span);
    }
    this.bodyContext.pushDefer(stmt.expr);
    this.effectChecker.pushContext(this.bodyContext.enterDefer(this.effectChecker.current));
    void this.exprChecker.checkExpr(stmt.expr, null);
    this.effectChecker.popContext();
    return this.exprChecker.voidType;
  }

  /**
   * Typecheck a nested declaration inside a function body. Most
   * declarations cannot appear inside a function body (the parser
   * rejects them); the legal ones are nested `fun` (local closures
   * assigned to a name) and `const` (local compile-time constants).
   *
   * Nested declarations are typechecked as Void (their signatures
   * are already in the DefTable from Phase 4).
   */
  private checkNestedDecl(decl: Decl): TypeId {
    if (decl.kind === "UsingTypeToInterface" || decl.kind === "UsingFromExpression") {
      // Master Plan §15.1 #4 / Spec §11.4.2 #4: a body-level `using
      // conform` directive is processed at its source position — a
      // valid directive pushes its lexical mask for the remainder of
      // the enclosing statement list (the statement-list walk pops it
      // on exit); an invalid one is a loud E0801/E0802/E0803.
      return this.exprChecker.processUsingConformDecl(decl);
    }
    let defId: DefId | undefined = this.exprChecker.signatureChecker.defTableRef.declDefIdOf(decl);
    let ns: Namespace | null = null;
    let nameIdent: import("../phase3_parser/AstNodes").DeclIdent | null = null;
    switch (decl.kind) {
      case "Struct":
      case "Enum":
      case "Union":
      case "Interface":
      case "TypeAlias":
        ns = "type";
        nameIdent = decl.name;
        break;
      case "Fun":
      case "Const":
      case "Static":
        ns = "value";
        nameIdent = decl.name;
        break;
      case "Module":
      case "Import":
      case "Conform":
      case "Extend":
      case "Extern":
      case "UnquoteDecl":
      case "ErrorDecl":
        break;
    }
    if (ns !== null && nameIdent !== null) {
      const name: string = this.exprChecker.declIdentName(nameIdent);
      if (defId === undefined) {
        // §10.2 defers internal names to Phase 7 — but a body-nested
        // declaration is serialized into the enclosing function's MIR, so
        // its DefId must live in the module's PERMANENT DefId space: the
        // AMU Sec-3 promotion (Phase 7 items 8/9) canonicalizes MIR
        // references by ownership, and an ephemeral negative id fails
        // closed at AMU write time (E0902). Anchoring parentModule to the
        // owning module symbol gives `packageForDefId` its ownership walk.
        const kind: SymbolKind | null = symbolKindForDecl(decl);
        defId = this.exprChecker.signatureChecker.defTableRef.allocDefId(
          kind ?? (ns === "type" ? "struct" : "local"),
          name,
          nameIdent.span,
          this.bodyContext.moduleDefId,
        );
        // Identity lives in the DefTable's WeakMap
        // side table — no in-place stamp on the shared AST node.
        this.exprChecker.signatureChecker.defTableRef.setDeclDefId(decl, defId);
      }
      this.bodyContext.currentScope.insert(ns, name, defId, nameIdent.span);
      this.exprChecker.signatureChecker.registerLocalDecl(
        defId,
        decl,
        this.bodyContext.moduleScope,
      );
    }
    return this.exprChecker.voidType;
  }
}
