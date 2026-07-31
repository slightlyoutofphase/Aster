/**
 * @file QuoteExpander.ts
 * @module asterc.phase6.quote
 *
 * MIR-based quote template registration and unquote splicing (Master Plan §12.3).
 *
 * Quote bodies are registered at MIR lowering time. At CTFE execution time the
 * MetaVm `QUOTE_SYNTH` intrinsic supplies the registered body index plus
 * MIR-evaluated splice operands; this module reconstructs the template AST and
 * replaces `Unquote` nodes in deterministic DFS order. It never interprets
 * Aster expressions — only MetaVm-produced {@link MetaValue}s are spliced.
 */

import { SYNTHETIC_SPAN, type SourceSpan } from "../common/Span";
import {
  type Attribute,
  type Condition,
  type Decl,
  type DeclIdent,
  type Expr,
  type GenericArg,
  type Stmt,
  type TypeNode,
} from "../phase3_parser/AstNodes";
import { UNTAGGED_HYGIENE_ID, type HygieneId } from "./HygieneContext";
import { type AstHandleId, type MetaValue, metaUnit } from "./MetaVm";

/**
 * Bound MetaVm AST allocation callback.
 *
 * @param payload - Arena payload (Expr / Decl / TypeNode / …).
 * @param hygieneId - Hygiene tag for the allocated node.
 * @param originModule - Origin module id, or null when untagged.
 * @returns Fresh arena handle id.
 */
export type AllocAst = (
  payload: unknown,
  hygieneId: HygieneId,
  originModule: unknown,
) => AstHandleId;

/**
 * Bound MetaVm AST dereference callback.
 *
 * @param id - Arena handle.
 * @returns Arena entry, or null when absent.
 */
export type DerefAst = (id: AstHandleId) => { readonly payload: unknown } | null;

/**
 * Collect every unquote inner expression from a quote body in the exact DFS
 * order that {@link QuoteExpander.synthesize} consumes splice operands.
 *
 * @param stmts - Parsed quote template statements.
 * @returns Unquote inner expressions in synthesis order.
 */
export function collectQuoteUnquoteExprs(stmts: readonly Stmt[]): Expr[] {
  const out: Expr[] = [];
  for (const stmt of stmts) {
    collectStmtUnquotes(stmt, out);
  }
  return out;
}

/**
 * Whether an expression transitively contains an `Unquote` node.
 *
 * @param expr - Expression to scan.
 * @returns True when at least one unquote is present.
 */
export function exprContainsUnquote(expr: Expr): boolean {
  const out: Expr[] = [];
  collectExprUnquotes(expr, out);
  return out.length !== 0;
}

/**
 * Collect unquotes from a statement.
 *
 * @param stmt - Statement to scan.
 * @param out - Accumulator.
 */
function collectStmtUnquotes(stmt: Stmt, out: Expr[]): void {
  switch (stmt.kind) {
    case "Decl":
      collectDeclUnquotes(stmt.decl, out);
      break;
    case "Expr":
      collectExprUnquotes(stmt.expr, out);
      break;
    case "Let":
    case "Var":
      if (stmt.typeAnn !== null) {
        collectTypeUnquotes(stmt.typeAnn, out);
      }
      collectExprUnquotes(stmt.init, out);
      break;
    case "Defer":
      collectExprUnquotes(stmt.expr, out);
      break;
    case "ErrorStmt":
      break;
    default: {
      const _exhaustive: never = stmt;
      void _exhaustive;
      break;
    }
  }
}

/**
 * Collect unquotes from a declaration (Conform / Fun / TypeAlias / Const / UnquoteDecl).
 *
 * @param decl - Declaration to scan.
 * @param out - Accumulator.
 */
function collectDeclUnquotes(decl: Decl, out: Expr[]): void {
  if (decl.kind === "Conform") {
    collectTypeUnquotes(decl.targetType, out);
    collectTypeUnquotes(decl.ifaceType, out);
    for (const m of decl.members) {
      if (m.kind === "Fun" || m.kind === "TypeAlias" || m.kind === "Const") {
        collectDeclUnquotes(m, out);
      }
    }
    for (const a of decl.attributes) {
      collectAttrUnquotes(a, out);
    }
    return;
  }
  if (decl.kind === "Fun") {
    collectDeclIdentUnquotes(decl.name, out);
    for (const p of decl.params.params) {
      if (p.kind === "Regular") {
        collectDeclIdentUnquotes(p.name, out);
        collectTypeUnquotes(p.ty, out);
      } else if (p.kind === "TypeParam") {
        collectDeclIdentUnquotes(p.name, out);
      }
    }
    if (decl.retType !== null) {
      collectTypeUnquotes(decl.retType, out);
    }
    for (const a of decl.attributes) {
      collectAttrUnquotes(a, out);
    }
    if (decl.body !== null) {
      if (decl.body.kind === "Block") {
        for (const s of decl.body.stmts) {
          collectStmtUnquotes(s, out);
        }
      } else {
        collectExprUnquotes(decl.body.expr, out);
      }
    }
    return;
  }
  if (decl.kind === "TypeAlias") {
    collectDeclIdentUnquotes(decl.name, out);
    if (decl.aliased !== null) {
      collectTypeUnquotes(decl.aliased, out);
    }
    return;
  }
  if (decl.kind === "Const") {
    collectDeclIdentUnquotes(decl.name, out);
    collectTypeUnquotes(decl.ty, out);
    collectExprUnquotes(decl.init, out);
    return;
  }
  if (decl.kind === "UnquoteDecl") {
    out.push(decl.expr);
    return;
  }
}

/**
 * Collect unquotes from a DeclIdent.
 *
 * @param ident - Identifier.
 * @param out - Accumulator.
 */
function collectDeclIdentUnquotes(ident: DeclIdent, out: Expr[]): void {
  if (ident.kind === "Unquote") {
    out.push(ident.expr);
  }
}

/**
 * Collect unquotes from an attribute.
 *
 * @param attr - Attribute.
 * @param out - Accumulator.
 */
function collectAttrUnquotes(attr: Attribute, out: Expr[]): void {
  for (const a of attr.args) {
    collectExprUnquotes(a, out);
  }
}

/**
 * Collect unquotes from a type node, including type-position `#{…}[T]` generics.
 *
 * @param ty - Type node.
 * @param out - Accumulator.
 */
function collectTypeUnquotes(ty: TypeNode, out: Expr[]): void {
  if (ty.kind === "Unquote") {
    out.push(ty.expr);
    for (const g of ty.generics) {
      if (g.kind === "Type") {
        collectTypeUnquotes(g.ty, out);
      } else {
        collectExprUnquotes(g.expr, out);
      }
    }
    return;
  }
  if (ty.kind === "Path") {
    for (const seg of ty.path.segments) {
      for (const g of seg.generics) {
        if (g.kind === "Type") {
          collectTypeUnquotes(g.ty, out);
        } else {
          collectExprUnquotes(g.expr, out);
        }
      }
    }
    return;
  }
  if (ty.kind === "Ref" || ty.kind === "Ptr" || ty.kind === "Any") {
    collectTypeUnquotes(ty.inner, out);
    return;
  }
  if (ty.kind === "Tuple") {
    for (const e of ty.elems) {
      collectTypeUnquotes(e, out);
    }
    return;
  }
  if (ty.kind === "Array") {
    collectTypeUnquotes(ty.elem, out);
    collectExprUnquotes(ty.length, out);
    return;
  }
  if (ty.kind === "Fn") {
    for (const p of ty.params) {
      collectTypeUnquotes(p, out);
    }
    collectTypeUnquotes(ty.ret, out);
    for (const r of ty.raises) {
      collectTypeUnquotes(r, out);
    }
    return;
  }
  if (ty.kind === "Sum" || ty.kind === "Intersection") {
    for (const a of ty.arms) {
      collectTypeUnquotes(a, out);
    }
    return;
  }
  if (ty.kind === "StructRecord") {
    for (const f of ty.fields) {
      collectTypeUnquotes(f.ty, out);
    }
    return;
  }
  if (ty.kind === "Where") {
    collectTypeUnquotes(ty.base, out);
  }
}

/**
 * Collect unquotes from a condition.
 *
 * @param condition - Condition.
 * @param out - Accumulator.
 */
function collectConditionUnquotes(condition: Condition, out: Expr[]): void {
  if (condition.kind === "Expr") {
    collectExprUnquotes(condition.expr, out);
    return;
  }
  if (condition.typeAnn !== null) {
    collectTypeUnquotes(condition.typeAnn, out);
  }
  collectExprUnquotes(condition.init, out);
}

/**
 * Collect unquotes from an expression. Nested `Unquote` nodes contribute their
 * inner expression and are otherwise opaque (nested unquotes belong to the
 * MIR-evaluated splice operand, not this template).
 *
 * @param expr - Expression.
 * @param out - Accumulator.
 */
function collectExprUnquotes(expr: Expr, out: Expr[]): void {
  if (expr.kind === "Unquote") {
    out.push(expr.expr);
    return;
  }
  switch (expr.kind) {
    case "IntLit":
    case "FloatLit":
    case "StringLit":
    case "ByteLit":
    case "CharLit":
    case "BoolLit":
    case "Path":
    case "Continue":
    case "ErrorExpr":
      break;
    case "BinOp":
      collectExprUnquotes(expr.lhs, out);
      collectExprUnquotes(expr.rhs, out);
      break;
    case "UnaryOp":
      collectExprUnquotes(expr.operand, out);
      break;
    case "Cast":
    case "Ref":
    case "Deref":
    case "Move":
    case "Await":
    case "TypeCheck":
    case "Try":
      collectExprUnquotes(expr.expr, out);
      break;
    case "Call":
      collectExprUnquotes(expr.callee, out);
      for (const a of expr.args) {
        collectExprUnquotes(a.expr, out);
      }
      break;
    case "MethodCall":
      collectExprUnquotes(expr.receiver, out);
      collectDeclIdentUnquotes(expr.method, out);
      for (const a of expr.args) {
        collectExprUnquotes(a.expr, out);
      }
      break;
    case "FieldAccess":
      collectExprUnquotes(expr.base, out);
      collectDeclIdentUnquotes(expr.field, out);
      break;
    case "Index":
      collectExprUnquotes(expr.base, out);
      collectExprUnquotes(expr.index, out);
      break;
    case "Array":
    case "Tuple":
      for (const e of expr.elems) {
        collectExprUnquotes(e, out);
      }
      break;
    case "AnonStruct":
    case "StructExpr":
      for (const f of expr.fields) {
        collectDeclIdentUnquotes(f.name, out);
        if (f.value !== null) {
          collectExprUnquotes(f.value, out);
        }
      }
      break;
    case "Pipeline":
      collectExprUnquotes(expr.lhs, out);
      collectExprUnquotes(expr.rhs, out);
      break;
    case "Range":
      collectExprUnquotes(expr.start, out);
      collectExprUnquotes(expr.finish, out);
      break;
    case "Assign":
      collectExprUnquotes(expr.target, out);
      collectExprUnquotes(expr.value, out);
      break;
    case "Block":
      for (const s of expr.stmts) {
        collectStmtUnquotes(s, out);
      }
      break;
    case "If":
      collectConditionUnquotes(expr.condition, out);
      for (const s of expr.thenBody) {
        collectStmtUnquotes(s, out);
      }
      for (const ei of expr.elseIfs) {
        collectConditionUnquotes(ei.condition, out);
        for (const s of ei.thenBody) {
          collectStmtUnquotes(s, out);
        }
      }
      if (expr.elseBody !== null) {
        for (const s of expr.elseBody) {
          collectStmtUnquotes(s, out);
        }
      }
      break;
    case "Match":
      collectExprUnquotes(expr.scrutinee, out);
      for (const c of expr.cases) {
        if (c.guard !== null) {
          collectExprUnquotes(c.guard, out);
        }
        for (const s of c.body) {
          collectStmtUnquotes(s, out);
        }
      }
      if (expr.elseBody !== null) {
        for (const s of expr.elseBody) {
          collectStmtUnquotes(s, out);
        }
      }
      break;
    case "While":
      collectConditionUnquotes(expr.condition, out);
      for (const s of expr.body) {
        collectStmtUnquotes(s, out);
      }
      if (expr.elseBody !== null) {
        for (const s of expr.elseBody) {
          collectStmtUnquotes(s, out);
        }
      }
      break;
    case "For":
      collectExprUnquotes(expr.iterable, out);
      for (const s of expr.body) {
        collectStmtUnquotes(s, out);
      }
      if (expr.elseBody !== null) {
        for (const s of expr.elseBody) {
          collectStmtUnquotes(s, out);
        }
      }
      break;
    case "Loop":
      for (const s of expr.body) {
        collectStmtUnquotes(s, out);
      }
      break;
    case "Return":
      if (expr.value !== null) {
        collectExprUnquotes(expr.value, out);
      }
      break;
    case "Break":
      if (expr.value !== null) {
        collectExprUnquotes(expr.value, out);
      }
      break;
    case "Raise":
      collectExprUnquotes(expr.value, out);
      break;
    case "Panic":
      if (expr.value !== null) {
        collectExprUnquotes(expr.value, out);
      }
      break;
    case "Handle":
      collectExprUnquotes(expr.expr, out);
      for (const c of expr.cases) {
        if (c.guard !== null) {
          collectExprUnquotes(c.guard, out);
        }
        for (const s of c.body) {
          collectStmtUnquotes(s, out);
        }
      }
      break;
    case "Unsafe":
      for (const s of expr.body) {
        collectStmtUnquotes(s, out);
      }
      break;
    case "Spawn":
      collectExprUnquotes(expr.expr, out);
      break;
    case "Closure":
      if (expr.body.kind === "Block") {
        for (const s of expr.body.stmts) {
          collectStmtUnquotes(s, out);
        }
      } else {
        collectExprUnquotes(expr.body.expr, out);
      }
      break;
    case "AsyncBlock":
      for (const s of expr.body) {
        collectStmtUnquotes(s, out);
      }
      break;
    case "With":
      for (const e of expr.exprs) {
        collectExprUnquotes(e, out);
      }
      for (const s of expr.body) {
        collectStmtUnquotes(s, out);
      }
      break;
    case "ArrayComprehension":
      collectExprUnquotes(expr.body, out);
      collectExprUnquotes(expr.iterable, out);
      break;
    case "Quote":
      for (const s of expr.body) {
        collectStmtUnquotes(s, out);
      }
      break;
    default: {
      const _exhaustive: never = expr;
      void _exhaustive;
      break;
    }
  }
}

function metaValueToTypeNode(v: MetaValue, span: SourceSpan, deref: DerefAst): TypeNode | null {
  if (v.kind === "TypeHandle") {
    const entry = deref(v.id);
    if (entry === null) {
      const absent: TypeNode | null = null;
      return absent;
    }
    return entry.payload as TypeNode;
  }
  if (v.kind === "Text") {
    return {
      kind: "Path",
      path: {
        segments: [{ name: v.s, generics: [], span }],
        span,
      },
      span,
    };
  }
  if (v.kind === "DeclHandle") {
    const entry = deref(v.id);
    if (entry !== null) {
      const payload = entry.payload as { kind?: string; ident?: { name: string } };
      if (payload.kind === "Ident" && payload.ident !== undefined) {
        return {
          kind: "Path",
          path: {
            segments: [{ name: payload.ident.name, generics: [], span }],
            span,
          },
          span,
        };
      }
    }
  }
  const absent: TypeNode | null = null;
  return absent;
}

/**
 * Convert a splice MetaValue into a DeclIdent for name-position unquotes.
 *
 * @param v    - Evaluated unquote value.
 * @param span - Fallback span.
 * @param deref - Arena dereference callback.
 * @returns A DeclIdent Name, or null.
 */
function metaValueToDeclIdent(v: MetaValue, span: SourceSpan, deref: DerefAst): DeclIdent | null {
  if (v.kind === "Text") {
    return { kind: "Name", name: v.s, span };
  }
  if (v.kind === "DeclHandle") {
    const entry = deref(v.id);
    if (entry !== null) {
      const payload = entry.payload as {
        kind?: string;
        ident?: { name: string };
        name?: string;
      };
      if (payload.kind === "Ident" && payload.ident !== undefined) {
        return { kind: "Name", name: payload.ident.name, span };
      }
      if (typeof payload.name === "string") {
        return { kind: "Name", name: payload.name, span };
      }
    }
  }
  const absent: DeclIdent | null = null;
  return absent;
}

/**
 * Convert a splice MetaValue into an Expr for expression-position unquotes.
 *
 * @param v     - Evaluated unquote value.
 * @param span  - Fallback span.
 * @param deref - Arena dereference callback.
 * @returns An Expr, or null.
 */
export function metaValueToExpr(v: MetaValue, span: SourceSpan, deref: DerefAst): Expr | null {
  if (v.kind === "ExprHandle") {
    const entry = deref(v.id);
    if (entry === null) {
      const absent: Expr | null = null;
      return absent;
    }
    return entry.payload as Expr;
  }
  if (v.kind === "TypeHandle") {
    // Expression-position placeholders such as `quote do Void end` synthesize
    // a TypeHandle for a bare Path; coerce back to a Path Expr so statement
    // buffers and flat-splices do not leave residual Unquotes.
    const entry = deref(v.id);
    if (entry !== null) {
      const payload = entry.payload as TypeNode;
      if (payload.kind === "Path") {
        return { kind: "Path", path: payload.path, span: payload.span };
      }
    }
  }
  if (v.kind === "Text") {
    return { kind: "StringLit", value: v.s, span };
  }
  if (v.kind === "DeclHandle") {
    const entry = deref(v.id);
    if (entry !== null) {
      const payload = entry.payload as { kind?: string; ident?: { name: string } };
      if (payload.kind === "Ident" && payload.ident !== undefined) {
        return {
          kind: "Path",
          path: {
            segments: [{ name: payload.ident.name, generics: [], span }],
            span,
          },
          span,
        };
      }
    }
  }
  if (v.kind === "Unit") {
    return { kind: "Block", stmts: [], span };
  }
  const absent: Expr | null = null;
  return absent;
}

/**
 * Owns quote templates and materializes them for the MetaVm `QUOTE_SYNTH`
 * intrinsic (plan module `asterc.phase6.quote`).
 *
 * Allocator / dereferencer callbacks are bound MetaVm methods so synthesis
 * stays independent of CTFE execution and never walks live AST as an
 * interpreter.
 */
export class QuoteExpander {
  /** Registered parsed quote bodies, keyed by `QUOTE_SYNTH` table index. */
  private readonly quoteBodyTable: Map<number, readonly Stmt[]> = new Map();

  /** Next free quote-body table index. */
  private quoteNextIndex: number = 0;

  /** Bound MetaVm allocator. */
  private readonly allocAst: AllocAst;

  /** Bound MetaVm dereferencer. */
  private readonly derefAst: DerefAst;

  /**
   * Hygiene id for the active macro expansion (Master Plan §12.3.1).
   * `UNTAGGED_HYGIENE_ID` when outside a tagged expansion.
   */
  private expansionHygieneId: HygieneId = UNTAGGED_HYGIENE_ID;

  /**
   * Origin module id for the active macro expansion, or `null` when
   * untagged / not inside a macro.
   */
  private expansionOriginModuleId: number | null = null;

  /**
   * @param allocAst - Bound MetaVm allocator.
   * @param derefAst - Bound MetaVm dereferencer.
   */
  public constructor(allocAst: AllocAst, derefAst: DerefAst) {
    this.allocAst = allocAst;
    this.derefAst = derefAst;
  }

  /**
   * Install hygiene / origin tags for the current `QUOTE_SYNTH` expansion.
   *
   * @param hygieneId - Fresh hygiene id for this meta invocation.
   * @param originModuleId - Defining module of the meta fun, or null.
   */
  public setExpansionTags(hygieneId: HygieneId, originModuleId: number | null): void {
    this.expansionHygieneId = hygieneId;
    this.expansionOriginModuleId = originModuleId;
  }

  /**
   * Clear expansion tags after synthesis completes.
   */
  public clearExpansionTags(): void {
    this.expansionHygieneId = UNTAGGED_HYGIENE_ID;
    this.expansionOriginModuleId = null;
  }

  /**
   * Allocate an arena handle using the active expansion tags.
   *
   * @param payload - AST payload.
   * @returns Arena handle id.
   */
  private allocTagged(payload: unknown): AstHandleId {
    return this.allocAst(payload, this.expansionHygieneId, this.expansionOriginModuleId);
  }

  /**
   * Stamp a PathSegment with the active expansion origin/hygiene tags.
   *
   * @param seg - Template path segment.
   * @returns Stamped segment.
   */
  private stampPathSegment(seg: {
    readonly name: string;
    readonly generics: readonly GenericArg[];
    readonly span: SourceSpan;
    readonly hygieneId?: number;
    readonly originModuleId?: number;
  }): {
    readonly name: string;
    readonly generics: readonly GenericArg[];
    readonly span: SourceSpan;
    readonly hygieneId?: number;
    readonly originModuleId?: number;
  } {
    if (this.expansionOriginModuleId === null) {
      return seg;
    }
    return {
      name: seg.name,
      generics: seg.generics,
      span: seg.span,
      hygieneId: this.expansionHygieneId,
      originModuleId: this.expansionOriginModuleId,
    };
  }

  /**
   * Stamp a DeclIdent Name with expansion tags (Unquote left unchanged).
   *
   * @param ident - Declaration identifier.
   * @returns Stamped identifier.
   */
  private stampDeclIdent(ident: DeclIdent): DeclIdent {
    if (ident.kind !== "Name" || this.expansionOriginModuleId === null) {
      return ident;
    }
    return {
      kind: "Name",
      name: ident.name,
      span: ident.span,
      hygieneId: this.expansionHygieneId,
      originModuleId: this.expansionOriginModuleId,
    };
  }

  /**
   * Register a parsed quote body for subsequent `QUOTE_SYNTH` materialization.
   *
   * @param body - Quote block statements.
   * @returns Side-table index passed as the first `QUOTE_SYNTH` argument.
   */
  public registerQuoteBody(body: readonly Stmt[]): number {
    const index: number = this.quoteNextIndex++;
    this.quoteBodyTable.set(index, body);
    return index;
  }

  /**
   * Synthesize a registered quote template using MIR-evaluated splice operands.
   *
   * `args[0]` must be an `Int` body index. Trailing args are unquote values in
   * DFS order matching {@link collectQuoteUnquoteExprs}.
   *
   * @param args - Quote index plus splice MetaValues.
   * @returns Synthesized handle MetaValue (`DeclHandle` / `TypeHandle` /
   *          `ExprHandle` / `AstList`), or Unit on failure.
   */
  public synthesize(args: readonly MetaValue[]): MetaValue {
    if (args[0] === undefined || args[0].kind !== "Int") {
      return metaUnit();
    }
    const body: readonly Stmt[] | undefined = this.quoteBodyTable.get(Number(args[0].n));
    if (body === undefined) {
      return metaUnit();
    }
    const splices: readonly MetaValue[] = args.slice(1);
    const cursor: { i: number } = { i: 0 };
    if (body.length > 0 && body.every((stmt) => stmt.kind === "Decl")) {
      const handles: MetaValue[] = [];
      for (const stmt of body) {
        const handle: MetaValue = this.synthesizeQuoteStmt(stmt, splices, cursor);
        if (handle.kind !== "Unit") {
          handles.push(handle);
        }
      }
      if (handles.length === 0) {
        return metaUnit();
      }
      if (handles.length === 1) {
        return handles[0]!;
      }
      return { kind: "AstList", items: handles };
    }
    if (body.length === 1 && body[0] !== undefined && body[0].kind === "Expr") {
      return this.synthesizeQuoteStmt(body[0], splices, cursor);
    }
    const stmts: Stmt[] = body.map((stmt) => this.spliceStmtNode(stmt, splices, cursor));
    const span = stmts[0]?.span ?? SYNTHETIC_SPAN;
    const block: Expr = { kind: "Block", stmts, span };
    return {
      kind: "ExprHandle",
      id: this.allocTagged(block),
    };
  }

  private synthesizeQuoteStmt(
    stmt: Stmt,
    splices: readonly MetaValue[],
    cursor: { i: number },
  ): MetaValue {
    if (stmt.kind === "Expr") {
      const expr: Expr = this.spliceExprNode(stmt.expr, splices, cursor);
      if (expr.kind === "Path") {
        const typeNode: TypeNode = {
          kind: "Path",
          path: expr.path,
          span: expr.span,
        };
        const handle = this.allocTagged(typeNode);
        return { kind: "TypeHandle", id: handle };
      }
      const handle = this.allocTagged(expr);
      return { kind: "ExprHandle", id: handle };
    }
    if (stmt.kind === "Decl") {
      const decl: Decl = this.spliceDeclNode(stmt.decl, splices, cursor);
      const handle = this.allocTagged(decl);
      return { kind: "DeclHandle", id: handle };
    }
    return metaUnit();
  }

  /**
   * Splice unquotes inside a declaration AST node.
   *
   * @param decl    - Source declaration (template).
   * @param splices - Pre-evaluated values.
   * @param cursor  - Mutable splice index.
   * @returns A declaration with Unquote nodes replaced.
   */
  private spliceDeclNode(decl: Decl, splices: readonly MetaValue[], cursor: { i: number }): Decl {
    if (decl.kind === "Conform") {
      return {
        ...decl,
        targetType: this.spliceTypeNode(decl.targetType, splices, cursor),
        ifaceType: this.spliceTypeNode(decl.ifaceType, splices, cursor),
        members: decl.members.map((m) => {
          if (m.kind === "Fun" || m.kind === "TypeAlias" || m.kind === "Const") {
            return this.spliceDeclNode(m, splices, cursor) as typeof m;
          }
          return m;
        }),
        attributes: decl.attributes.map((a) => this.spliceAttrNode(a, splices, cursor)),
      };
    }
    if (decl.kind === "Fun") {
      return {
        ...decl,
        name: this.spliceDeclIdentNode(decl.name, splices, cursor),
        params: {
          ...decl.params,
          params: decl.params.params.map((p) => {
            if (p.kind === "Regular") {
              return {
                ...p,
                name: this.spliceDeclIdentNode(p.name, splices, cursor),
                ty: this.spliceTypeNode(p.ty, splices, cursor),
              };
            }
            if (p.kind === "TypeParam") {
              return {
                ...p,
                name: this.spliceDeclIdentNode(p.name, splices, cursor),
              };
            }
            return p;
          }),
        },
        retType: decl.retType === null ? null : this.spliceTypeNode(decl.retType, splices, cursor),
        attributes: decl.attributes.map((a) => this.spliceAttrNode(a, splices, cursor)),
        body:
          decl.body === null
            ? null
            : decl.body.kind === "Block"
              ? {
                  ...decl.body,
                  stmts: decl.body.stmts.map((s) => this.spliceStmtNode(s, splices, cursor)),
                }
              : {
                  ...decl.body,
                  expr: this.spliceExprNode(decl.body.expr, splices, cursor),
                },
      };
    }
    if (decl.kind === "TypeAlias") {
      return {
        ...decl,
        name: this.spliceDeclIdentNode(decl.name, splices, cursor),
        aliased: decl.aliased === null ? null : this.spliceTypeNode(decl.aliased, splices, cursor),
      };
    }
    if (decl.kind === "Const") {
      return {
        ...decl,
        name: this.spliceDeclIdentNode(decl.name, splices, cursor),
        ty: this.spliceTypeNode(decl.ty, splices, cursor),
        init: this.spliceExprNode(decl.init, splices, cursor),
      };
    }
    return decl;
  }

  /**
   * Splice unquotes inside a single statement (including `let` / `var`
   * initializers nested in quoted function bodies).
   *
   * @param stmt    - Template statement.
   * @param splices - Pre-evaluated unquote values.
   * @param cursor  - Mutable splice index.
   * @returns Statement with Unquote nodes replaced.
   */
  private spliceStmtNode(stmt: Stmt, splices: readonly MetaValue[], cursor: { i: number }): Stmt {
    if (stmt.kind === "Decl") {
      return {
        ...stmt,
        decl: this.spliceDeclNode(stmt.decl, splices, cursor),
      };
    }
    if (stmt.kind === "Expr") {
      return { ...stmt, expr: this.spliceExprNode(stmt.expr, splices, cursor) };
    }
    if (stmt.kind === "Let" || stmt.kind === "Var") {
      return {
        ...stmt,
        typeAnn: stmt.typeAnn === null ? null : this.spliceTypeNode(stmt.typeAnn, splices, cursor),
        init: this.spliceExprNode(stmt.init, splices, cursor),
      };
    }
    if (stmt.kind === "Defer") {
      return { ...stmt, expr: this.spliceExprNode(stmt.expr, splices, cursor) };
    }
    return stmt;
  }

  /**
   * @param attr    - Attribute.
   * @param splices - Splice values.
   * @param cursor  - Cursor.
   * @returns Attribute with spliced args.
   */
  private spliceAttrNode(
    attr: Attribute,
    splices: readonly MetaValue[],
    cursor: { i: number },
  ): Attribute {
    return {
      ...attr,
      args: attr.args.map((a) => this.spliceExprNode(a, splices, cursor)),
    };
  }

  /**
   * @param ident   - DeclIdent.
   * @param splices - Splice values.
   * @param cursor  - Cursor.
   * @returns Spliced DeclIdent.
   */
  private spliceDeclIdentNode(
    ident: DeclIdent,
    splices: readonly MetaValue[],
    cursor: { i: number },
  ): DeclIdent {
    if (ident.kind !== "Unquote") {
      return this.stampDeclIdent(ident);
    }
    const v: MetaValue | undefined = splices[cursor.i++];
    if (v === undefined) {
      return ident;
    }
    // Explicit macro arguments escape declaration-site tagging.
    const converted: DeclIdent | null = metaValueToDeclIdent(v, ident.span, this.derefAst);
    return converted ?? ident;
  }

  /**
   * @param ty      - TypeNode.
   * @param splices - Splice values.
   * @param cursor  - Cursor.
   * @returns Spliced TypeNode.
   */
  private spliceTypeNode(
    ty: TypeNode,
    splices: readonly MetaValue[],
    cursor: { i: number },
  ): TypeNode {
    if (ty.kind === "Unquote") {
      const v: MetaValue | undefined = splices[cursor.i++];
      const genericArgs: GenericArg[] = ty.generics.map((g) => {
        if (g.kind === "Type") {
          return {
            kind: "Type" as const,
            ty: this.spliceTypeNode(g.ty, splices, cursor),
            span: g.span,
          };
        }
        return {
          kind: "Expr" as const,
          expr: this.spliceExprNode(g.expr, splices, cursor),
          span: g.span,
        };
      });
      if (v === undefined) {
        return ty;
      }
      const base: TypeNode | null = metaValueToTypeNode(v, ty.span, this.derefAst);
      if (base === null) {
        return ty;
      }
      if (genericArgs.length === 0) {
        return base;
      }
      if (base.kind === "Path") {
        const segs = base.path.segments.map((s, i) =>
          i === base.path.segments.length - 1
            ? { name: s.name, generics: [...s.generics, ...genericArgs], span: s.span }
            : s,
        );
        return {
          kind: "Path",
          path: { segments: segs, span: base.path.span },
          span: ty.span,
        };
      }
      return base;
    }
    if (ty.kind === "Path") {
      return {
        ...ty,
        path: {
          ...ty.path,
          segments: ty.path.segments.map((seg) =>
            this.stampPathSegment({
              ...seg,
              generics: seg.generics.map((g) => {
                if (g.kind === "Type") {
                  return {
                    kind: "Type" as const,
                    ty: this.spliceTypeNode(g.ty, splices, cursor),
                    span: g.span,
                  };
                }
                return {
                  kind: "Expr" as const,
                  expr: this.spliceExprNode(g.expr, splices, cursor),
                  span: g.span,
                };
              }),
            }),
          ),
        },
      };
    }
    if (ty.kind === "Ref" || ty.kind === "Ptr" || ty.kind === "Any") {
      return { ...ty, inner: this.spliceTypeNode(ty.inner, splices, cursor) };
    }
    if (ty.kind === "Tuple") {
      return { ...ty, elems: ty.elems.map((e) => this.spliceTypeNode(e, splices, cursor)) };
    }
    if (ty.kind === "Array") {
      return {
        ...ty,
        elem: this.spliceTypeNode(ty.elem, splices, cursor),
        length: this.spliceExprNode(ty.length, splices, cursor),
      };
    }
    if (ty.kind === "Fn") {
      return {
        ...ty,
        params: ty.params.map((p) => this.spliceTypeNode(p, splices, cursor)),
        ret: this.spliceTypeNode(ty.ret, splices, cursor),
        raises: ty.raises.map((r) => this.spliceTypeNode(r, splices, cursor)),
      };
    }
    if (ty.kind === "Sum" || ty.kind === "Intersection") {
      return { ...ty, arms: ty.arms.map((a) => this.spliceTypeNode(a, splices, cursor)) };
    }
    if (ty.kind === "StructRecord") {
      return {
        ...ty,
        fields: ty.fields.map((f) => ({
          ...f,
          ty: this.spliceTypeNode(f.ty, splices, cursor),
        })),
      };
    }
    if (ty.kind === "Where") {
      return { ...ty, base: this.spliceTypeNode(ty.base, splices, cursor) };
    }
    return ty;
  }

  /**
   * Splice unquotes inside a condition.
   *
   * @param cond    - Condition.
   * @param splices - Splice values.
   * @param cursor  - Cursor.
   * @returns Spliced condition.
   */
  private spliceConditionNode(
    cond: Condition,
    splices: readonly MetaValue[],
    cursor: { i: number },
  ): Condition {
    if (cond.kind === "Expr") {
      return { ...cond, expr: this.spliceExprNode(cond.expr, splices, cursor) };
    }
    return {
      ...cond,
      typeAnn: cond.typeAnn !== null ? this.spliceTypeNode(cond.typeAnn, splices, cursor) : null,
      init: this.spliceExprNode(cond.init, splices, cursor),
    };
  }

  /**
   * @param expr    - Expression.
   * @param splices - Splice values.
   * @param cursor  - Cursor.
   * @returns Spliced expression.
   */
  private spliceExprNode(expr: Expr, splices: readonly MetaValue[], cursor: { i: number }): Expr {
    if (expr.kind === "Unquote") {
      const v: MetaValue | undefined = splices[cursor.i++];
      if (v === undefined) {
        return expr;
      }
      // AstList / Array flat-splice: expand into a Block of expression
      // statements when a quote unquote yields multiple Expr handles
      // (Spec §12.3). Array arises from CTFE Subslice of statement buffers.
      if (v.kind === "AstList" || v.kind === "Array") {
        const stmts: Stmt[] = [];
        for (const item of v.items) {
          const converted: Expr | null = metaValueToExpr(item, expr.span, this.derefAst);
          if (converted !== null) {
            stmts.push({ kind: "Expr", expr: converted, attributes: [], span: expr.span });
          }
        }
        return { kind: "Block", stmts, span: expr.span };
      }
      const converted: Expr | null = metaValueToExpr(v, expr.span, this.derefAst);
      return converted ?? expr;
    }
    switch (expr.kind) {
      case "IntLit":
      case "FloatLit":
      case "StringLit":
      case "ByteLit":
      case "CharLit":
      case "BoolLit":
      case "Continue":
      case "ErrorExpr":
        return expr;
      case "Path":
        return {
          ...expr,
          path: {
            ...expr.path,
            segments: expr.path.segments.map((seg) => this.stampPathSegment(seg)),
          },
        };
      case "BinOp":
        return {
          ...expr,
          lhs: this.spliceExprNode(expr.lhs, splices, cursor),
          rhs: this.spliceExprNode(expr.rhs, splices, cursor),
        };
      case "UnaryOp":
        return { ...expr, operand: this.spliceExprNode(expr.operand, splices, cursor) };
      case "Cast":
      case "Ref":
      case "Deref":
      case "Move":
      case "Await":
      case "TypeCheck":
      case "Try":
        return { ...expr, expr: this.spliceExprNode(expr.expr, splices, cursor) };
      case "Call":
        return {
          ...expr,
          callee: this.spliceExprNode(expr.callee, splices, cursor),
          args: expr.args.map((a) => ({
            ...a,
            expr: this.spliceExprNode(a.expr, splices, cursor),
          })),
        };
      case "MethodCall":
        return {
          ...expr,
          receiver: this.spliceExprNode(expr.receiver, splices, cursor),
          method: this.spliceDeclIdentNode(expr.method, splices, cursor),
          args: expr.args.map((a) => ({
            ...a,
            expr: this.spliceExprNode(a.expr, splices, cursor),
          })),
        };
      case "FieldAccess":
        return {
          ...expr,
          base: this.spliceExprNode(expr.base, splices, cursor),
          field: this.spliceDeclIdentNode(expr.field, splices, cursor),
        };
      case "Index":
        return {
          ...expr,
          base: this.spliceExprNode(expr.base, splices, cursor),
          index: this.spliceExprNode(expr.index, splices, cursor),
        };
      case "Array":
      case "Tuple":
        return {
          ...expr,
          elems: expr.elems.map((e) => this.spliceExprNode(e, splices, cursor)),
        };
      case "AnonStruct":
      case "StructExpr":
        return {
          ...expr,
          fields: expr.fields.map((f) => ({
            ...f,
            name: this.spliceDeclIdentNode(f.name, splices, cursor),
            value: f.value !== null ? this.spliceExprNode(f.value, splices, cursor) : null,
          })),
        };
      case "Pipeline":
        return {
          ...expr,
          lhs: this.spliceExprNode(expr.lhs, splices, cursor),
          rhs: this.spliceExprNode(expr.rhs, splices, cursor),
        };
      case "Range":
        return {
          ...expr,
          start: this.spliceExprNode(expr.start, splices, cursor),
          finish: this.spliceExprNode(expr.finish, splices, cursor),
        };
      case "Assign":
        return {
          ...expr,
          target: this.spliceExprNode(expr.target, splices, cursor),
          value: this.spliceExprNode(expr.value, splices, cursor),
        };
      case "Block":
        return {
          ...expr,
          stmts: expr.stmts.map((s) => this.spliceStmtNode(s, splices, cursor)),
        };
      case "If":
        return {
          ...expr,
          condition: this.spliceConditionNode(expr.condition, splices, cursor),
          thenBody: expr.thenBody.map((s) => this.spliceStmtNode(s, splices, cursor)),
          elseIfs: expr.elseIfs.map((ei) => ({
            ...ei,
            condition: this.spliceConditionNode(ei.condition, splices, cursor),
            thenBody: ei.thenBody.map((s) => this.spliceStmtNode(s, splices, cursor)),
          })),
          elseBody:
            expr.elseBody !== null
              ? expr.elseBody.map((s) => this.spliceStmtNode(s, splices, cursor))
              : null,
        };
      case "Match":
        return {
          ...expr,
          scrutinee: this.spliceExprNode(expr.scrutinee, splices, cursor),
          cases: expr.cases.map((c) => ({
            ...c,
            guard: c.guard !== null ? this.spliceExprNode(c.guard, splices, cursor) : null,
            body: c.body.map((s) => this.spliceStmtNode(s, splices, cursor)),
          })),
          elseBody:
            expr.elseBody !== null
              ? expr.elseBody.map((s) => this.spliceStmtNode(s, splices, cursor))
              : null,
        };
      case "While":
        return {
          ...expr,
          condition: this.spliceConditionNode(expr.condition, splices, cursor),
          body: expr.body.map((s) => this.spliceStmtNode(s, splices, cursor)),
          elseBody:
            expr.elseBody !== null
              ? expr.elseBody.map((s) => this.spliceStmtNode(s, splices, cursor))
              : null,
        };
      case "For":
        return {
          ...expr,
          iterable: this.spliceExprNode(expr.iterable, splices, cursor),
          body: expr.body.map((s) => this.spliceStmtNode(s, splices, cursor)),
          elseBody:
            expr.elseBody !== null
              ? expr.elseBody.map((s) => this.spliceStmtNode(s, splices, cursor))
              : null,
        };
      case "Loop":
        return {
          ...expr,
          body: expr.body.map((s) => this.spliceStmtNode(s, splices, cursor)),
        };
      case "Return":
        return {
          ...expr,
          value: expr.value !== null ? this.spliceExprNode(expr.value, splices, cursor) : null,
        };
      case "Break":
        return {
          ...expr,
          value: expr.value !== null ? this.spliceExprNode(expr.value, splices, cursor) : null,
        };
      case "Raise":
        return { ...expr, value: this.spliceExprNode(expr.value, splices, cursor) };
      case "Panic":
        return {
          ...expr,
          value: expr.value !== null ? this.spliceExprNode(expr.value, splices, cursor) : null,
        };
      case "Handle":
        return {
          ...expr,
          expr: this.spliceExprNode(expr.expr, splices, cursor),
          cases: expr.cases.map((c) => ({
            ...c,
            guard: c.guard !== null ? this.spliceExprNode(c.guard, splices, cursor) : null,
            body: c.body.map((s) => this.spliceStmtNode(s, splices, cursor)),
          })),
        };
      case "Unsafe":
        return {
          ...expr,
          body: expr.body.map((s) => this.spliceStmtNode(s, splices, cursor)),
        };
      case "Spawn":
        return { ...expr, expr: this.spliceExprNode(expr.expr, splices, cursor) };
      case "Closure":
        if (expr.body.kind === "Block") {
          return {
            ...expr,
            body: {
              ...expr.body,
              stmts: expr.body.stmts.map((s) => this.spliceStmtNode(s, splices, cursor)),
            },
          };
        }
        return {
          ...expr,
          body: {
            ...expr.body,
            expr: this.spliceExprNode(expr.body.expr, splices, cursor),
          },
        };
      case "AsyncBlock":
        return {
          ...expr,
          body: expr.body.map((s) => this.spliceStmtNode(s, splices, cursor)),
        };
      case "With":
        return {
          ...expr,
          exprs: expr.exprs.map((e) => this.spliceExprNode(e, splices, cursor)),
          body: expr.body.map((s) => this.spliceStmtNode(s, splices, cursor)),
        };
      case "ArrayComprehension":
        return {
          ...expr,
          body: this.spliceExprNode(expr.body, splices, cursor),
          iterable: this.spliceExprNode(expr.iterable, splices, cursor),
        };
      case "Quote":
        return {
          ...expr,
          body: expr.body.map((s) => this.spliceStmtNode(s, splices, cursor)),
        };
      default: {
        const _exhaustive: never = expr;
        void _exhaustive;
        return expr;
      }
    }
  }
}
