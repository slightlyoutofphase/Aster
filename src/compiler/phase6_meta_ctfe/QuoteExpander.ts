/**
 * @file QuoteExpander.ts
 * @module asterc.phase6.quote
 *
 * Quote-to-MIR compiler (Master Plan §12.3).
 *
 * Sole owner of quote semantics: exhaustive structural traversal of quoted
 * AST from {@link AstNodes}, emission of self-contained constructor MIR that
 * calls the single {@link AST_ARENA_CONSTRUCT_DEFID} primitive, unquote
 * splice placement/validation, declaration flat-splicing, and statement /
 * expression list injection. CfgBuilder's `Quote` arm delegates here; MetaVm
 * executes the emitted MIR (Phase 5) and never walks quote templates.
 */

import { type SourceSpan, SYNTHETIC_SPAN } from "../common/Span";
import { AST_ARENA_CONSTRUCT_DEFID } from "../common/Builtins";
import type { DefId } from "../common/Symbol";
import type { TypeId } from "../common/Types";
import type { LocalId, Operand, Rvalue } from "../mir/MirNodes";
import type {
  Arg,
  AssignOp,
  Attribute,
  BinOp,
  Condition,
  ConformMember,
  Decl,
  DeclIdent,
  DeclModifier,
  ElseIf,
  EnumVariant,
  EnumVariantPayload,
  Expr,
  ExtendMember,
  FieldInit,
  FunBody,
  GenericArg,
  GenericParam,
  GenericParams,
  ImportItem,
  InterfaceMember,
  IterMode,
  MatchCase,
  Param,
  Path,
  PathSegment,
  PatField,
  Pattern,
  Stmt,
  StructField,
  TypeNode,
  UnaryOp,
  UnionField,
  Visibility,
  WhereClause,
} from "../phase3_parser/AstNodes";
import type { QuoteCategory } from "../phase7_body_type/BodyChecker";
import {
  UNTAGGED_HYGIENE_ID,
  type HygieneId,
  type ExpansionContext,
  makeSynthesizedProvenance,
} from "./HygieneContext";
import { type AstHandleId, type MetaValue, metaUnit } from "./MetaVm";
import { notFound, type NotFound, type LookupResult, ok, err, type Result } from "../common/Result";

// ---------------------------------------------------------------------------
// Category / variant encoding for AST_ARENA_CONSTRUCT
// ---------------------------------------------------------------------------

/**
 * Integer category codes passed as the first operand of every
 * {@link AST_ARENA_CONSTRUCT_DEFID} Call (stable across AMU).
 */
export const QuoteCategoryCode = {
  Decl: 0,
  Stmt: 1,
  Expr: 2,
  TypeNode: 3,
  Pattern: 4,
  DeclIdent: 5,
  AstList: 6,
  Attribute: 7,
  Path: 8,
  PathSegment: 9,
  Arg: 10,
  Param: 11,
  FieldInit: 12,
  Condition: 13,
  MatchCase: 14,
  GenericArg: 15,
  WhereClause: 16,
  DeclModifier: 17,
  PatField: 18,
  StructField: 19,
  EnumVariant: 20,
  FunBody: 21,
} as const;

/** Category code type. */
export type QuoteCategoryCodeValue = (typeof QuoteCategoryCode)[keyof typeof QuoteCategoryCode];

// ---------------------------------------------------------------------------
// MIR emission interface (Phase 4 item 3)
// ---------------------------------------------------------------------------

/**
 * Typed MIR-emission surface used by {@link QuoteExpander} while compiling
 * a quote into constructor MIR.
 *
 * Implemented by CfgBuilder (or a thin adapter). QuoteExpander never touches
 * CfgBuilder internals beyond this interface.
 */
export interface QuoteMirEmitter {
  /** Allocate a fresh MIR local of the given type. */
  allocTemp(typeId: TypeId): LocalId;
  /** Emit `dest = rvalue`. */
  emitAssign(dest: LocalId, rvalue: Rvalue): void;
  /**
   * Emit a Call to {@link AST_ARENA_CONSTRUCT_DEFID} storing the handle in
   * `dest`. Continues the current block after the call.
   *
   * @param category - Stable category code.
   * @param variant  - Discriminated-union `kind` string (or helper tag).
   * @param fields   - Deterministic ordered field operands (children first).
   * @param dest     - Destination local for the arena handle.
   * @param span     - Source span of the constructed node.
   */
  emitArenaConstruct(
    category: QuoteCategoryCodeValue,
    variant: string,
    fields: readonly Operand[],
    dest: LocalId,
    span: SourceSpan,
  ): void;
  /**
   * Lower an immediate unquote operand through ordinary expression MIR
   * lowering (Phase 4 item 9).
   *
   * Callers must pass the unquote's *inner* expression (the payload of
   * `#{...}`), never an `Expr.Unquote` wrapper. Residual wrappers are
   * stripped defensively in {@link QuoteExpander.unwrapUnquotePayload}.
   *
   * @param expr - The unquote's inner expression.
   * @returns Operand holding the evaluated handle / AstList.
   */
  lowerUnquoteExpr(expr: Expr): Operand;
  /** Build a Const Int operand. */
  constInt(value: bigint, typeId: TypeId): Operand;
  /** Build a Const Str operand (AMU string-pool remapping is write-time only). */
  constStr(value: string): Operand;
  /** Build a Const Bool operand. */
  constBool(value: boolean): Operand;
  /** Build a Const Null operand. */
  constNull(typeId: TypeId): Operand;
  /** Build a Const Bytes operand. */
  constBytes(value: Uint8Array): Operand;
  /** Report a quote-compilation diagnostic. */
  reportDiagnostic(code: string, message: string, span: SourceSpan): void;
  /** TypeId used for opaque AST-handle locals. */
  readonly handleTypeId: TypeId;
  /** Void TypeId for unit placeholders. */
  readonly voidTypeId: TypeId;
  /** DefId of {@link AST_ARENA_CONSTRUCT_DEFID} (for Call func operands). */
  readonly arenaConstructDefId: DefId;
}

/**
 * Bound MetaVm AST allocation callback (arena materialization / conversion).
 *
 * @param payload - Arena payload.
 * @param hygieneId - Hygiene tag.
 * @param originModule - Origin module id, or null.
 * @param provenance - Optional syntax provenance (Phase 6).
 * @returns Fresh arena handle id.
 */
export type AllocAst = (
  payload: unknown,
  hygieneId: HygieneId,
  originModule: unknown,
  provenance?: import("./HygieneContext").SyntaxProvenance,
) => AstHandleId;

/**
 * Bound MetaVm AST dereference callback.
 *
 * @param id - Arena handle.
 * @returns Arena entry, or null when absent.
 */
export type DerefAst = (id: AstHandleId) => LookupResult<{
  readonly payload: unknown;
  readonly provenance?: { readonly sourceSpan?: SourceSpan };
}>;

/**
 * Whether an expression transitively contains an `Unquote` node.
 *
 * @param expr - Expression to scan.
 * @returns True when at least one unquote is present.
 */
export function exprContainsUnquote(expr: Expr): boolean {
  return exprDeepContainsUnquote(expr);
}

/**
 * Strip residual `Expr.Unquote` wrappers so quote-child lowering always
 * receives the inner operand of `#{...}` (Phase 4 item 9).
 *
 * Some AST positions may store a full Unquote Expr inside an
 * outer Unquote-kind node (e.g. DeclIdent). Defensive unwrapping keeps
 * CfgBuilder from seeing residual Unquotes outside QuoteExpander.
 *
 * @param expr - Candidate unquote payload.
 * @returns Innermost non-Unquote expression.
 */
export function unwrapUnquotePayload(expr: Expr): Expr {
  let cur: Expr = expr;
  while (cur.kind === "Unquote") {
    cur = cur.expr;
  }
  return cur;
}

/**
 * Convert a splice MetaValue into an Expr for expression-position unquotes.
 *
 * @param v     - Evaluated unquote value.
 * @param span  - Fallback span.
 * @param deref - Arena dereference callback.
 * @returns `ok(Expr)` when `v` resolves to an expression AST, or
 *   `notFound` when no expression representation exists.
 */
export function metaValueToExpr(
  v: MetaValue,
  span: SourceSpan,
  deref: DerefAst,
): LookupResult<Expr> {
  if (v.kind === "ExprHandle") {
    const entry = deref(v.id);
    if (!entry.ok) {
      return notFound<Expr>();
    }
    return ok<Expr, NotFound>(entry.value.payload as Expr);
  }
  if (v.kind === "TypeHandle") {
    const entry = deref(v.id);
    if (entry.ok) {
      const payload = entry.value.payload as TypeNode;
      if (payload.kind === "Path") {
        return ok<Expr, NotFound>({ kind: "Path", path: payload.path, span: payload.span });
      }
    }
  }
  if (v.kind === "Text") {
    return ok<Expr, NotFound>({ kind: "StringLit", value: v.s, span });
  }
  if (v.kind === "DeclHandle") {
    const entry = deref(v.id);
    if (entry.ok) {
      const payload = entry.value.payload as { kind?: string; ident?: { name: string } };
      if (payload.kind === "Ident" && payload.ident !== undefined) {
        return ok<Expr, NotFound>({
          kind: "Path",
          path: {
            segments: [{ name: payload.ident.name, generics: [], span }],
            span,
          },
          span,
        });
      }
    }
  }
  if (v.kind === "Unit") {
    return ok<Expr, NotFound>({ kind: "Block", stmts: [], span });
  }
  return notFound<Expr>();
}

/**
 * Resolve {@link QuoteCategory} from TypedBody metadata for a Quote expr
 * (Phase 4 item 8). Falls back to `Expr` when metadata is absent so MIR
 * emission remains deterministic; Phase 7 should have recorded the category.
 *
 * @param category - Category from TypedExprInfo, or null.
 * @returns Concrete category for compilation.
 */
export function resolveQuoteCategory(category: QuoteCategory | null): QuoteCategory {
  return category ?? "Expr";
}

/**
 * Quote-to-MIR compiler and arena conversion owner (plan module
 * `asterc.phase6.quote`).
 *
 * Compilation emits constructor MIR only. Arena allocation callbacks remain
 * for MetaVm Phase 5 execution and MetaValue→AST conversion after CTFE.
 */
export class QuoteExpander {
  /** Bound MetaVm allocator (Phase 5 construct / conversion). */
  private readonly allocAst: AllocAst;
  /**
   * Bound MetaVm dereferencer (Phase 5 construct / MetaValue conversion).
   * Retained on the instance so CTFE/MetaVm wiring stays single-owner.
   */
  private readonly derefAst: DerefAst;
  /** Active expansion hygiene id. */
  private expansionHygieneId: HygieneId = UNTAGGED_HYGIENE_ID;
  /** Active expansion origin module id (null when untagged / unknown). */
  private expansionOriginModuleId: number | null = null;
  /** Active full expansion context (Phase 6), when set. */
  private activeExpansion: ExpansionContext | null = null;

  /**
   * @param allocAst - Bound MetaVm allocator.
   * @param derefAst - Bound MetaVm dereferencer.
   */
  public constructor(allocAst: AllocAst, derefAst: DerefAst) {
    this.allocAst = allocAst;
    this.derefAst = derefAst;
  }

  /**
   * Arena dereference for MetaValue→AST conversion helpers.
   *
   * @returns Bound {@link DerefAst}.
   */
  public getDerefAst(): DerefAst {
    return this.derefAst;
  }

  /**
   * Install hygiene / origin tags for the active meta expansion.
   *
   * @param hygieneId - Fresh hygiene id.
   * @param originModuleId - Defining module of the meta fun, or null.
   */
  public setExpansionTags(hygieneId: HygieneId, originModuleId: number | null): void {
    this.expansionHygieneId = hygieneId;
    this.expansionOriginModuleId = originModuleId;
  }

  /**
   * Install the full Phase 6 expansion context for quote construction.
   *
   * @param ctx - Active expansion context from HygieneContext.pushExpansion.
   */
  public setExpansionContext(ctx: ExpansionContext): void {
    this.activeExpansion = ctx;
    this.expansionHygieneId = ctx.hygieneId;
    this.expansionOriginModuleId = ctx.originModuleId;
  }

  /** Clear expansion tags after synthesis completes. */
  public clearExpansionTags(): void {
    this.expansionHygieneId = UNTAGGED_HYGIENE_ID;
    this.expansionOriginModuleId = null;
    this.activeExpansion = null;
  }

  /**
   * Allocate an arena handle using the active expansion tags and synthesized
   * provenance (Phase 6 items 4–5).
   *
   * @param payload - AST payload.
   * @returns Arena handle id.
   */
  public allocTagged(payload: unknown): AstHandleId {
    const span =
      this.activeExpansion !== null ? this.activeExpansion.invocationSpan : SYNTHETIC_SPAN;
    return this.allocAst(
      payload,
      this.expansionHygieneId,
      this.expansionOriginModuleId,
      makeSynthesizedProvenance(span),
    );
  }

  /**
   * Apply active expansion hygiene/origin to a string label (Phase 6 item 4/7).
   *
   * @returns Label hygiene/origin fields, or empty object when untagged.
   */
  private labelTags(): {
    readonly labelHygieneId?: number;
    readonly labelOriginModuleId?: number;
  } {
    if (this.expansionHygieneId === UNTAGGED_HYGIENE_ID) {
      return {};
    }
    return {
      labelHygieneId: Number(this.expansionHygieneId),
      ...(this.expansionOriginModuleId !== null
        ? { labelOriginModuleId: this.expansionOriginModuleId }
        : {}),
    };
  }

  /**
   * Execute the single compiler-internal AST-arena construction primitive
   * Master Plan §12.3).
   *
   * MetaVm evaluates constructor MIR operands first, then delegates here with
   * only the evaluated field values and the active expansion context. This is
   * **not** a public `core.meta.ast` intrinsic and is not one-per-AST-variant.
   *
   * @param category - Stable {@link QuoteCategoryCode} integer.
   * @param variant  - Discriminated-union `kind` string (or helper tag).
   * @param fields   - Deterministic ordered field MetaValues (children first).
   * @returns `ok` with the typed arena handle / AstList MetaValue, or
   *          `err` with the fault message. Malformed quote synthesis is
   *          an evaluator fault (E0505), never a silent Unit.
   */
  public executeArenaConstruct(
    category: number,
    variant: string,
    fields: readonly MetaValue[],
  ): Result<MetaValue, string> {
    try {
      return ok<MetaValue, string>(this.materializeConstruct(category, variant, fields));
    } catch (e: unknown) {
      const msg: string = e instanceof Error ? e.message : String(e);
      return err<string, MetaValue>(msg);
    }
  }

  /**
   * Materialize one constructor call into a typed MetaValue.
   *
   * @param category - Category code.
   * @param variant  - Variant kind.
   * @param fields   - Field operands.
   * @returns Constructed MetaValue.
   */
  private materializeConstruct(
    category: number,
    variant: string,
    fields: readonly MetaValue[],
  ): MetaValue {
    switch (category) {
      case QuoteCategoryCode.Decl:
        return this.wrapDeclHandle(this.buildDecl(variant, fields));
      case QuoteCategoryCode.Stmt:
        return this.wrapExprHandle(this.stmtAsExprPayload(this.buildStmt(variant, fields)));
      case QuoteCategoryCode.Expr:
        return this.wrapExprHandle(this.buildExpr(variant, fields));
      case QuoteCategoryCode.TypeNode:
        return this.wrapTypeHandle(this.buildTypeNode(variant, fields));
      case QuoteCategoryCode.Pattern:
        return this.wrapPatHandle(this.buildPattern(variant, fields));
      case QuoteCategoryCode.DeclIdent:
        return this.wrapDeclHandle(this.buildDeclIdentPayload(variant, fields));
      case QuoteCategoryCode.AstList:
        return this.buildAstList(variant, fields);
      case QuoteCategoryCode.Attribute:
        return this.wrapDeclHandle(this.buildAttributePayload(variant, fields));
      case QuoteCategoryCode.Path:
        return this.wrapTypeHandle(this.buildPathPayload(variant, fields));
      case QuoteCategoryCode.PathSegment:
        return this.wrapTypeHandle(this.buildPathSegmentPayload(variant, fields));
      case QuoteCategoryCode.Arg:
        return this.wrapExprHandle(this.buildArgPayload(variant, fields));
      case QuoteCategoryCode.Param:
        return this.wrapDeclHandle(this.buildParamPayload(variant, fields));
      case QuoteCategoryCode.FieldInit:
        return this.wrapExprHandle(this.buildFieldInitPayload(variant, fields));
      case QuoteCategoryCode.Condition:
        return this.wrapExprHandle(this.buildConditionPayload(variant, fields));
      case QuoteCategoryCode.MatchCase:
        return this.wrapExprHandle(this.buildMatchCasePayload(variant, fields));
      case QuoteCategoryCode.GenericArg:
        return this.wrapTypeHandle(this.buildGenericArgPayload(variant, fields));
      case QuoteCategoryCode.WhereClause:
        return this.wrapTypeHandle(this.buildWhereClausePayload(variant, fields));
      case QuoteCategoryCode.DeclModifier:
        return this.wrapDeclHandle(this.buildDeclModifierPayload(variant, fields));
      case QuoteCategoryCode.PatField:
        return this.wrapPatHandle(this.buildPatFieldPayload(variant, fields));
      case QuoteCategoryCode.StructField:
        return this.wrapDeclHandle(this.buildStructFieldPayload(variant, fields));
      case QuoteCategoryCode.EnumVariant:
        return this.wrapDeclHandle(this.buildEnumVariantPayload(variant, fields));
      case QuoteCategoryCode.FunBody:
        return this.wrapExprHandle(this.buildFunBodyPayload(variant, fields));
      default:
        return metaUnit();
    }
  }

  // -------------------------------------------------------------------------
  // Phase 5 arena materialization helpers
  // -------------------------------------------------------------------------

  /**
   * Allocate a DeclHandle for a declaration-shaped payload.
   *
   * @param payload - Arena payload.
   * @returns DeclHandle MetaValue.
   */
  private wrapDeclHandle(payload: unknown): MetaValue {
    const id: AstHandleId = this.allocTagged(payload);
    return { kind: "DeclHandle", id };
  }

  /**
   * Allocate an ExprHandle for an expression-shaped payload.
   *
   * @param payload - Arena payload.
   * @returns ExprHandle MetaValue.
   */
  private wrapExprHandle(payload: unknown): MetaValue {
    const id: AstHandleId = this.allocTagged(payload);
    return { kind: "ExprHandle", id };
  }

  /**
   * Allocate a TypeHandle for a type-shaped payload.
   *
   * @param payload - Arena payload.
   * @returns TypeHandle MetaValue.
   */
  private wrapTypeHandle(payload: unknown): MetaValue {
    const id: AstHandleId = this.allocTagged(payload);
    return { kind: "TypeHandle", id };
  }

  /**
   * Allocate a PatHandle for a pattern-shaped payload.
   *
   * @param payload - Arena payload.
   * @returns PatHandle MetaValue.
   */
  private wrapPatHandle(payload: unknown): MetaValue {
    const id: AstHandleId = this.allocTagged(payload);
    return { kind: "PatHandle", id };
  }

  /**
   * Statement payloads are stored as Stmt objects under ExprHandle-bearing
   * list containers; Block / list construction re-reads them as Stmt.
   *
   * @param stmt - Statement.
   * @returns Opaque payload for arena storage.
   */
  private stmtAsExprPayload(stmt: Stmt): unknown {
    return stmt;
  }

  /**
   * Build an AstList MetaValue (or expand flat-splice / list-injection markers).
   *
   * @param variant - List element category tag.
   * @param fields  - Child handles / nested lists.
   * @returns AstList MetaValue.
   */
  private buildAstList(variant: string, fields: readonly MetaValue[]): MetaValue {
    if (variant === "DeclFlatSplice" || variant === "StmtExprListSplice") {
      const splice: MetaValue | undefined = fields[0];
      if (splice === undefined) {
        return { kind: "AstList", items: [] };
      }
      if (splice.kind === "AstList" || splice.kind === "Array") {
        return { kind: "AstList", items: splice.items.slice() };
      }
      return { kind: "AstList", items: [splice] };
    }
    const items: MetaValue[] = [];
    for (const f of fields) {
      if (
        f.kind === "AstList" &&
        (variant === "Decl" || variant === "Stmt" || variant === "Expr")
      ) {
        // Nested flat-splice markers expand into the parent list.
        for (const inner of f.items) {
          items.push(inner);
        }
      } else {
        items.push(f);
      }
    }
    return { kind: "AstList", items };
  }

  /**
   * Read a string field from a MetaValue (Text or Unit→NotFound).
   *
   * @param v - Field value.
   * @returns `ok(string)` when the field is `Text`, or `notFound` when the
   *   field is absent/Unit/not a string.
   */
  private fieldStr(v: MetaValue | undefined): LookupResult<string> {
    if (v === undefined || v.kind === "Unit") {
      return notFound<string>();
    }
    if (v.kind === "Text") {
      return ok<string, NotFound>(v.s);
    }
    return notFound<string>();
  }

  /**
   * Read a required string field.
   *
   * @param v - Field value.
   * @returns String (empty when missing).
   */
  private fieldStrReq(v: MetaValue | undefined): string {
    const r: LookupResult<string> = this.fieldStr(v);
    return r.ok ? r.value : "";
  }

  /**
   * Read a boolean field.
   *
   * @param v - Field value.
   * @returns Boolean (false when missing).
   */
  private fieldBool(v: MetaValue | undefined): boolean {
    if (v !== undefined && v.kind === "Bool") {
      return v.b;
    }
    return false;
  }

  /**
   * Read an integer field as bigint.
   *
   * @param v - Field value.
   * @returns Bigint (0n when missing).
   */
  private fieldInt(v: MetaValue | undefined): bigint {
    if (v !== undefined && v.kind === "Int") {
      return v.n;
    }
    return 0n;
  }

  /**
   * Read bytes field.
   *
   * @param v - Field value.
   * @returns Bytes (empty when missing).
   */
  private fieldBytes(v: MetaValue | undefined): Uint8Array {
    if (v !== undefined && v.kind === "Bytes") {
      return v.data;
    }
    return new Uint8Array(0);
  }

  /**
   * Whether a MetaValue is the Null/absent sentinel (Unit).
   *
   * @param v - Field value.
   * @returns True when absent.
   */
  private isAbsent(v: MetaValue | undefined): boolean {
    return v === undefined || v.kind === "Unit";
  }

  /**
   * Dereference a handle MetaValue to its arena payload.
   *
   * @param v - Handle MetaValue.
   * @returns Payload, or null when the value is not a resolvable handle.
   */
  private payloadOf(v: MetaValue | undefined): unknown {
    if (v === undefined) {
      const absent: unknown = null;
      return absent;
    }
    if (
      v.kind === "DeclHandle" ||
      v.kind === "ExprHandle" ||
      v.kind === "TypeHandle" ||
      v.kind === "PatHandle"
    ) {
      const entry = this.derefAst(v.id);
      if (!entry.ok) {
        const absentEntry: unknown = null;
        return absentEntry;
      }
      return entry.value.payload;
    }
    const absentKind: unknown = null;
    return absentKind;
  }

  /**
   * Expand an AstList of handles into typed child arrays.
   *
   * @param v - AstList or single handle.
   * @returns Payload array.
   */
  private listPayloads(v: MetaValue | undefined): unknown[] {
    if (v === undefined) {
      return [];
    }
    if (v.kind === "AstList" || v.kind === "Array") {
      const out: unknown[] = [];
      for (const item of v.items) {
        if (item.kind === "AstList" || item.kind === "Array") {
          for (const inner of item.items) {
            const p = this.payloadOf(inner);
            if (p !== null) {
              out.push(p);
            } else {
              out.push(inner);
            }
          }
        } else {
          const p = this.payloadOf(item);
          if (p !== null) {
            out.push(p);
          } else {
            out.push(item);
          }
        }
      }
      return out;
    }
    const single = this.payloadOf(v);
    return single === null ? [] : [single];
  }

  /**
   * Collect remaining field handles from `from` as a payload array.
   *
   * @param fields - All field values.
   * @param from   - Start index.
   * @returns Payloads.
   */
  private tailPayloads(fields: readonly MetaValue[], from: number): unknown[] {
    const out: unknown[] = [];
    for (let i: number = from; i < fields.length; i++) {
      const f: MetaValue | undefined = fields[i];
      if (f === undefined || this.isAbsent(f)) {
        continue;
      }
      if (f.kind === "AstList" || f.kind === "Array") {
        for (const item of f.items) {
          const p = this.payloadOf(item);
          if (p !== null) {
            out.push(p);
          }
        }
      } else {
        const p = this.payloadOf(f);
        if (p !== null) {
          out.push(p);
        }
      }
    }
    return out;
  }

  /**
   * Cast payload to DeclIdent.
   *
   * @param p - Payload.
   * @returns DeclIdent.
   */
  private asDeclIdent(p: unknown): DeclIdent {
    if (p !== null && typeof p === "object" && "kind" in p) {
      const rec = p as { kind: unknown; ident?: { name: string } };
      const k: unknown = rec.kind;
      if (k === "Name" || k === "Unquote") {
        return p as DeclIdent;
      }
      if (k === "Ident" && rec.ident !== undefined) {
        return { kind: "Name", name: rec.ident.name, span: SYNTHETIC_SPAN };
      }
    }
    return { kind: "Name", name: "", span: SYNTHETIC_SPAN };
  }

  /**
   * Cast payload to Expr.
   *
   * @param p - Payload.
   * @returns Expr.
   */
  private asExpr(p: unknown): Expr {
    if (p !== null && typeof p === "object" && "kind" in p) {
      return p as Expr;
    }
    return { kind: "ErrorExpr", span: SYNTHETIC_SPAN };
  }

  /**
   * Convert a single-Expr-position field MetaValue to an Expr, handling
   * AstList slice unquotes by wrapping them as a Block Expr.
   *
   * Per Master Plan §12.3.1, a `#{statements[0..n]}` slice unquote may
   * appear in a single-Expr expression position such as `handle do #{…}
   * end`. The unquote evaluates to an AstList MetaValue, but
   * {@link payloadOf} only resolves handle-typed MetaValues (DeclHandle /
   * ExprHandle / TypeHandle / PatHandle) and returns null for AstList.
   * Without this helper, the Handle body would collapse to
   * `ErrorExpr` and every spliced statement (e.g. `Display::fmt` calls
   * produced by the `println` macro) would be silently dropped from the
   * expanded body.
   *
   * This helper materializes the AstList items as `Stmt[]` and wraps
   * them in a synthetic `Block` Expr, preserving the spliced statements
   * for downstream body checking / MIR lowering.
   *
   * @param v - Field MetaValue (AstList, Array, handle, or absent).
   * @returns Expr — a Block when the field is a slice unquote, the
   *          materialized Expr for handle-typed fields, or ErrorExpr
   *          when the field is absent.
   */
  private asExprOrBlock(v: MetaValue | undefined): Expr {
    if (v !== undefined && (v.kind === "AstList" || v.kind === "Array")) {
      const stmts: Stmt[] = this.listPayloads(v).map((p) => this.asStmt(p));
      return { kind: "Block", stmts, span: SYNTHETIC_SPAN };
    }
    return this.asExpr(this.payloadOf(v));
  }

  /**
   * Cast payload to TypeNode.
   *
   * @param p - Payload.
   * @returns TypeNode.
   */
  private asTypeNode(p: unknown): TypeNode {
    if (p !== null && typeof p === "object" && "kind" in p) {
      return p as TypeNode;
    }
    return { kind: "ErrorType", span: SYNTHETIC_SPAN };
  }

  /**
   * Cast payload to Pattern.
   *
   * @param p - Payload.
   * @returns Pattern.
   */
  private asPattern(p: unknown): Pattern {
    if (p !== null && typeof p === "object" && "kind" in p) {
      return p as Pattern;
    }
    return { kind: "ErrorPattern", span: SYNTHETIC_SPAN };
  }

  /**
   * Cast payload to Stmt.
   *
   * @param p - Payload.
   * @returns Stmt.
   */
  private asStmt(p: unknown): Stmt {
    if (p !== null && typeof p === "object" && "kind" in p) {
      const k: unknown = (p as { readonly kind: unknown }).kind;
      // Stmt kinds and nested Decl/Expr payloads stored as Stmt.
      if (
        k === "Let" ||
        k === "Var" ||
        k === "Defer" ||
        k === "Expr" ||
        k === "Decl" ||
        k === "ErrorStmt"
      ) {
        return p as Stmt;
      }
      // Bare Expr payload stored under list construction.
      return {
        kind: "Expr",
        expr: p as Expr,
        attributes: [],
        span: SYNTHETIC_SPAN,
      };
    }
    return { kind: "ErrorStmt", span: SYNTHETIC_SPAN };
  }

  /**
   * Cast payload to Decl.
   *
   * @param p - Payload.
   * @returns Decl.
   */
  private asDecl(p: unknown): Decl {
    if (p !== null && typeof p === "object" && "kind" in p) {
      return p as Decl;
    }
    return { kind: "ErrorDecl", span: SYNTHETIC_SPAN };
  }

  /**
   * Cast payload to Path.
   *
   * @param p - Payload.
   * @returns Path.
   */
  private asPath(p: unknown): Path {
    if (p !== null && typeof p === "object" && "segments" in p) {
      return p as Path;
    }
    // Path helper stores itself as TypeNode Path or raw Path.
    if (
      p !== null &&
      typeof p === "object" &&
      "kind" in p &&
      (p as { kind: string }).kind === "Path"
    ) {
      const tn: TypeNode = p as TypeNode;
      if (tn.kind === "Path") {
        return tn.path;
      }
    }
    return { segments: [], span: SYNTHETIC_SPAN };
  }

  /**
   * Cast payload to Attribute.
   *
   * @param p - Payload.
   * @returns Attribute.
   */
  private asAttribute(p: unknown): Attribute {
    if (p !== null && typeof p === "object" && "name" in p) {
      return p as Attribute;
    }
    return { name: "", args: [], span: SYNTHETIC_SPAN };
  }

  /**
   * Cast payload to DeclModifier.
   *
   * @param p - Payload.
   * @returns DeclModifier.
   */
  private asDeclModifier(p: unknown): DeclModifier {
    if (p !== null && typeof p === "object" && "kind" in p) {
      return p as DeclModifier;
    }
    return { kind: "Const", span: SYNTHETIC_SPAN };
  }

  /**
   * Cast payload to Param.
   *
   * @param p - Payload.
   * @returns Param.
   */
  private asParam(p: unknown): Param {
    if (p !== null && typeof p === "object" && "kind" in p) {
      return p as Param;
    }
    return { kind: "Variadic", span: SYNTHETIC_SPAN };
  }

  /**
   * Cast payload to Arg.
   *
   * @param p - Payload.
   * @returns Arg.
   */
  private asArg(p: unknown): Arg {
    if (p !== null && typeof p === "object" && "expr" in p) {
      return p as Arg;
    }
    return {
      name: null,
      expr: { kind: "ErrorExpr", span: SYNTHETIC_SPAN },
      span: SYNTHETIC_SPAN,
    };
  }

  /**
   * Cast payload to FieldInit.
   *
   * @param p - Payload.
   * @returns FieldInit.
   */
  private asFieldInit(p: unknown): FieldInit {
    if (p !== null && typeof p === "object" && "name" in p) {
      return p as FieldInit;
    }
    return {
      name: { kind: "Name", name: "", span: SYNTHETIC_SPAN },
      value: null,
      span: SYNTHETIC_SPAN,
    };
  }

  /**
   * Cast payload to PatField.
   *
   * @param p - Payload.
   * @returns PatField.
   */
  private asPatField(p: unknown): PatField {
    if (p !== null && typeof p === "object" && "name" in p) {
      return p as PatField;
    }
    return {
      name: { kind: "Name", name: "", span: SYNTHETIC_SPAN },
      pattern: null,
      span: SYNTHETIC_SPAN,
    };
  }

  /**
   * Cast payload to Condition.
   *
   * @param p - Payload.
   * @returns Condition.
   */
  private asCondition(p: unknown): Condition {
    if (p !== null && typeof p === "object" && "kind" in p) {
      return p as Condition;
    }
    return {
      kind: "Expr",
      expr: { kind: "ErrorExpr", span: SYNTHETIC_SPAN },
      span: SYNTHETIC_SPAN,
    };
  }

  /**
   * Cast payload to MatchCase.
   *
   * @param p - Payload.
   * @returns MatchCase.
   */
  private asMatchCase(p: unknown): MatchCase {
    if (p !== null && typeof p === "object" && "pattern" in p) {
      return p as MatchCase;
    }
    return {
      pattern: { kind: "Wildcard", span: SYNTHETIC_SPAN },
      guard: null,
      body: [],
      span: SYNTHETIC_SPAN,
    };
  }

  /**
   * Cast payload to WhereClause.
   *
   * @param p - Payload.
   * @returns WhereClause.
   */
  private asWhereClause(p: unknown): WhereClause {
    if (p !== null && typeof p === "object" && "kind" in p) {
      return p as WhereClause;
    }
    return {
      kind: "Expr",
      expr: { kind: "ErrorExpr", span: SYNTHETIC_SPAN },
      span: SYNTHETIC_SPAN,
    };
  }

  /**
   * Cast payload to GenericArg.
   *
   * @param p - Payload.
   * @returns GenericArg.
   */
  private asGenericArg(p: unknown): GenericArg {
    if (p !== null && typeof p === "object" && "kind" in p) {
      return p as GenericArg;
    }
    return {
      kind: "Type",
      ty: { kind: "ErrorType", span: SYNTHETIC_SPAN },
      span: SYNTHETIC_SPAN,
    };
  }

  /**
   * Cast payload to StructField.
   *
   * @param p - Payload.
   * @returns StructField.
   */
  private asStructField(p: unknown): StructField {
    if (p !== null && typeof p === "object" && "name" in p && "ty" in p) {
      return p as StructField;
    }
    return {
      attributes: [],
      visibility: null,
      name: { kind: "Name", name: "", span: SYNTHETIC_SPAN },
      ty: { kind: "ErrorType", span: SYNTHETIC_SPAN },
      default: null,
      span: SYNTHETIC_SPAN,
    };
  }

  /**
   * Cast payload to UnionField.
   *
   * @param p - Payload.
   * @returns UnionField.
   */
  private asUnionField(p: unknown): UnionField {
    if (p !== null && typeof p === "object" && "name" in p && "ty" in p) {
      return p as UnionField;
    }
    return {
      attributes: [],
      name: { kind: "Name", name: "", span: SYNTHETIC_SPAN },
      ty: { kind: "ErrorType", span: SYNTHETIC_SPAN },
      span: SYNTHETIC_SPAN,
    };
  }

  /**
   * Cast payload to EnumVariant.
   *
   * @param p - Payload.
   * @returns EnumVariant.
   */
  private asEnumVariant(p: unknown): EnumVariant {
    if (p !== null && typeof p === "object" && "name" in p) {
      return p as EnumVariant;
    }
    return {
      attributes: [],
      name: { kind: "Name", name: "", span: SYNTHETIC_SPAN },
      payload: null,
      span: SYNTHETIC_SPAN,
    };
  }

  /**
   * Cast payload to FunBody.
   *
   * @param p - Payload.
   * @returns FunBody.
   */
  private asFunBody(p: unknown): FunBody {
    if (p !== null && typeof p === "object" && "kind" in p) {
      return p as FunBody;
    }
    return { kind: "Block", stmts: [], span: SYNTHETIC_SPAN };
  }

  /**
   * Cast payload to GenericParams.
   *
   * @param p - Payload list of generic params.
   * @returns `ok(GenericParams)` when `p` is a non-empty list, or `notFound`
   *   when `p` is null/empty.
   */
  private asGenericParams(p: unknown[] | null): LookupResult<GenericParams> {
    if (p === null || p.length === 0) {
      return notFound<GenericParams>();
    }
    const params: GenericParam[] = [];
    for (const item of p) {
      if (item !== null && typeof item === "object" && "kind" in item) {
        const itemRec = item as {
          kind: unknown;
          name?: DeclIdent;
          hktArity?: number;
          ty?: TypeNode;
          span?: SourceSpan;
        };
        const k: unknown = itemRec.kind;
        if (k === "GenericTypeParam" && itemRec.name !== undefined) {
          params.push({
            kind: "Type",
            name: itemRec.name,
            hktArity: itemRec.hktArity ?? 0,
            span: itemRec.span ?? SYNTHETIC_SPAN,
          });
        } else if (
          k === "GenericConstParam" &&
          itemRec.name !== undefined &&
          itemRec.ty !== undefined
        ) {
          params.push({
            kind: "Const",
            name: itemRec.name,
            ty: itemRec.ty,
            span: itemRec.span ?? SYNTHETIC_SPAN,
          });
        } else if (k === "Type" || k === "Const") {
          params.push(item as GenericParam);
        }
      }
    }
    return ok<GenericParams, NotFound>({ params, span: SYNTHETIC_SPAN });
  }

  /**
   * Read attributes from a list handle field.
   *
   * @param v - Field.
   * @returns Attributes.
   */
  private attrsFrom(v: MetaValue | undefined): readonly Attribute[] {
    return this.listPayloads(v).map((p) => this.asAttribute(p));
  }

  /**
   * Read modifiers from a list handle field.
   *
   * @param v - Field.
   * @returns Modifiers.
   */
  private modsFrom(v: MetaValue | undefined): readonly DeclModifier[] {
    return this.listPayloads(v).map((p) => this.asDeclModifier(p));
  }

  /**
   * Build a Decl / interface-member / conform-member payload from category fields.
   *
   * Quote MIR uses the Decl category for nested interface/conform/extend
   * members (AssociatedType, InterfaceConst, Delegate) which are not in the
   * top-level {@link Decl} union; those payloads are stored opaquely.
   *
   * @param variant - Decl kind.
   * @param fields  - Field values.
   * @returns Arena payload.
   */
  private buildDecl(variant: string, fields: readonly MetaValue[]): unknown {
    const span: SourceSpan = SYNTHETIC_SPAN;
    switch (variant) {
      case "Module":
        return {
          kind: "Module",
          path: this.asPath(this.payloadOf(fields[0])),
          attributes: this.attrsFrom(fields[1]),
          modifiers: this.modsFrom(fields[2]),
          span,
        };
      case "Import": {
        const aliasR: LookupResult<string> = this.fieldStr(fields[2]);
        return {
          kind: "Import",
          path: this.asPath(this.payloadOf(fields[0])),
          items: this.isAbsent(fields[1])
            ? null
            : this.listPayloads(fields[1]).map((p) => {
                const rec = p as { name: string; alias: string | null; span: SourceSpan };
                return {
                  name: rec.name,
                  alias: rec.alias ?? null,
                  span: rec.span ?? span,
                };
              }),
          alias: aliasR.ok ? aliasR.value : null,
          attributes: this.attrsFrom(fields[3]),
          modifiers: this.modsFrom(fields[4]),
          span,
        };
      }
      case "Const":
        return {
          kind: "Const",
          name: this.asDeclIdent(this.payloadOf(fields[0])),
          ty: this.asTypeNode(this.payloadOf(fields[1])),
          init: this.asExpr(this.payloadOf(fields[2])),
          attributes: this.attrsFrom(fields[3]),
          modifiers: this.modsFrom(fields[4]),
          span,
        };
      case "Static":
        return {
          kind: "Static",
          mutable: this.fieldBool(fields[0]),
          name: this.asDeclIdent(this.payloadOf(fields[1])),
          ty: this.asTypeNode(this.payloadOf(fields[2])),
          init: this.asExpr(this.payloadOf(fields[3])),
          attributes: this.attrsFrom(fields[4]),
          modifiers: this.modsFrom(fields[5]),
          span,
        };
      case "Fun": {
        const params: Param[] = this.listPayloads(fields[2]).map((p) => this.asParam(p));
        const given: Param[] | null = this.isAbsent(fields[4])
          ? null
          : this.listPayloads(fields[4]).map((p) => this.asParam(p));
        const raises: TypeNode[] = this.listPayloads(fields[5]).map((p) => this.asTypeNode(p));
        const whereClauses: WhereClause[] = this.listPayloads(fields[6]).map((p) =>
          this.asWhereClause(p),
        );
        const genericsR: LookupResult<GenericParams> = this.asGenericParams(
          this.isAbsent(fields[1]) ? null : this.listPayloads(fields[1]),
        );
        return {
          kind: "Fun",
          name: this.asDeclIdent(this.payloadOf(fields[0])),
          generics: genericsR.ok ? genericsR.value : null,
          params: { params, span },
          retType: this.isAbsent(fields[3]) ? null : this.asTypeNode(this.payloadOf(fields[3])),
          givenParams: given === null ? null : { params: given, span },
          raises,
          whereClauses,
          body: this.isAbsent(fields[7]) ? null : this.asFunBody(this.payloadOf(fields[7])),
          attributes: this.attrsFrom(fields[8]),
          modifiers: this.modsFrom(fields[9]),
          span,
        };
      }
      case "Struct": {
        const tupleFields: TypeNode[] | null = this.isAbsent(fields[2])
          ? null
          : this.listPayloads(fields[2]).map((p) => this.asTypeNode(p));
        const namedFields: StructField[] | null = this.isAbsent(fields[3])
          ? null
          : this.listPayloads(fields[3]).map((p) => this.asStructField(p));
        const genericsR: LookupResult<GenericParams> = this.asGenericParams(
          this.isAbsent(fields[1]) ? null : this.listPayloads(fields[1]),
        );
        return {
          kind: "Struct",
          name: this.asDeclIdent(this.payloadOf(fields[0])),
          generics: genericsR.ok ? genericsR.value : null,
          tupleFields,
          fields: namedFields,
          attributes: this.attrsFrom(fields[4]),
          modifiers: this.modsFrom(fields[5]),
          span,
        };
      }
      case "Enum": {
        const genericsR: LookupResult<GenericParams> = this.asGenericParams(
          this.isAbsent(fields[1]) ? null : this.listPayloads(fields[1]),
        );
        return {
          kind: "Enum",
          name: this.asDeclIdent(this.payloadOf(fields[0])),
          generics: genericsR.ok ? genericsR.value : null,
          variants: this.listPayloads(fields[2]).map((p) => this.asEnumVariant(p)),
          attributes: this.attrsFrom(fields[3]),
          modifiers: this.modsFrom(fields[4]),
          span,
        };
      }
      case "Union": {
        const genericsR: LookupResult<GenericParams> = this.asGenericParams(
          this.isAbsent(fields[1]) ? null : this.listPayloads(fields[1]),
        );
        return {
          kind: "Union",
          name: this.asDeclIdent(this.payloadOf(fields[0])),
          generics: genericsR.ok ? genericsR.value : null,
          fields: this.listPayloads(fields[2]).map((p) => this.asUnionField(p)),
          attributes: this.attrsFrom(fields[3]),
          modifiers: this.modsFrom(fields[4]),
          span,
        };
      }
      case "Interface": {
        const genericsR: LookupResult<GenericParams> = this.asGenericParams(
          this.isAbsent(fields[1]) ? null : this.listPayloads(fields[1]),
        );
        return {
          kind: "Interface",
          name: this.asDeclIdent(this.payloadOf(fields[0])),
          generics: genericsR.ok ? genericsR.value : null,
          members: this.listPayloads(fields[2]).map((p) => p as InterfaceMember),
          attributes: this.attrsFrom(fields[3]),
          modifiers: this.modsFrom(fields[4]),
          span,
        };
      }
      case "Conform": {
        const tgtPayload: unknown = this.payloadOf(fields[0]);
        const ifacePayload: unknown = this.payloadOf(fields[1]);
        return {
          kind: "Conform",
          targetType: this.asTypeNode(tgtPayload),
          ifaceType: this.asTypeNode(ifacePayload),
          whereClauses: this.listPayloads(fields[2]).map((p) => this.asWhereClause(p)),
          members: this.listPayloads(fields[3]).map((p) => p as ConformMember),
          attributes: this.attrsFrom(fields[4]),
          modifiers: this.modsFrom(fields[5]),
          span,
        };
      }
      case "Extend":
        return {
          kind: "Extend",
          targetType: this.asTypeNode(this.payloadOf(fields[0])),
          whereClauses: this.listPayloads(fields[1]).map((p) => this.asWhereClause(p)),
          members: this.listPayloads(fields[2]).map((p) => p as ExtendMember),
          attributes: this.attrsFrom(fields[3]),
          modifiers: this.modsFrom(fields[4]),
          span,
        };
      case "TypeAlias": {
        const genericsR: LookupResult<GenericParams> = this.asGenericParams(
          this.isAbsent(fields[2]) ? null : this.listPayloads(fields[2]),
        );
        return {
          kind: "TypeAlias",
          opaque: this.fieldBool(fields[0]),
          name: this.asDeclIdent(this.payloadOf(fields[1])),
          generics: genericsR.ok ? genericsR.value : null,
          aliased: this.isAbsent(fields[3]) ? null : this.asTypeNode(this.payloadOf(fields[3])),
          attributes: this.attrsFrom(fields[4]),
          modifiers: this.modsFrom(fields[5]),
          span,
        };
      }
      case "Extern":
        return {
          kind: "Extern",
          abi: this.fieldStrReq(fields[0]),
          decls: this.listPayloads(fields[1]).map((p) => this.asDecl(p)),
          attributes: this.attrsFrom(fields[2]),
          modifiers: this.modsFrom(fields[3]),
          span,
        };
      case "UsingTypeToInterface":
        return {
          kind: "UsingTypeToInterface",
          target: this.asTypeNode(this.payloadOf(fields[0])),
          iface: this.asTypeNode(this.payloadOf(fields[1])),
          attributes: this.attrsFrom(fields[2]),
          modifiers: this.modsFrom(fields[3]),
          span,
        };
      case "UsingFromExpression":
        return {
          kind: "UsingFromExpression",
          expr: this.asExpr(this.payloadOf(fields[0])),
          attributes: this.attrsFrom(fields[1]),
          modifiers: this.modsFrom(fields[2]),
          span,
        };
      case "AssociatedType": {
        const genericsR: LookupResult<GenericParams> = this.asGenericParams(
          this.isAbsent(fields[1]) ? null : this.listPayloads(fields[1]),
        );
        return {
          kind: "AssociatedType",
          name: this.asDeclIdent(this.payloadOf(fields[0])),
          generics: genericsR.ok ? genericsR.value : null,
          whereClauses: this.listPayloads(fields[2]).map((p) => this.asWhereClause(p)),
          attributes: this.attrsFrom(fields[3]),
          modifiers: this.modsFrom(fields[4]),
          span,
        };
      }
      case "InterfaceConst":
        return {
          kind: "InterfaceConst",
          name: this.asDeclIdent(this.payloadOf(fields[0])),
          ty: this.asTypeNode(this.payloadOf(fields[1])),
          init: this.isAbsent(fields[2]) ? null : this.asExpr(this.payloadOf(fields[2])),
          attributes: this.attrsFrom(fields[3]),
          modifiers: this.modsFrom(fields[4]),
          span,
        };
      case "Delegate": {
        // targets… + toField + attrs + mods (variable-length targets).
        const n: number = fields.length;
        const toFieldIdx: number = Math.max(0, n - 3);
        const targets: DeclIdent[] = [];
        for (let i: number = 0; i < toFieldIdx; i++) {
          targets.push(this.asDeclIdent(this.payloadOf(fields[i])));
        }
        return {
          kind: "Delegate",
          targets,
          toField: this.asDeclIdent(this.payloadOf(fields[toFieldIdx])),
          attributes: this.attrsFrom(fields[toFieldIdx + 1]),
          modifiers: this.modsFrom(fields[toFieldIdx + 2]),
          span,
        };
      }
      case "ErrorDecl":
        return { kind: "ErrorDecl", span };
      default:
        return { kind: "ErrorDecl", span };
    }
  }

  /**
   * Build a Stmt from category fields.
   *
   * @param variant - Stmt kind.
   * @param fields  - Field values.
   * @returns Stmt payload.
   */
  private buildStmt(variant: string, fields: readonly MetaValue[]): Stmt {
    const span: SourceSpan = SYNTHETIC_SPAN;
    switch (variant) {
      case "Let":
        return {
          kind: "Let",
          mutable: false,
          pattern: this.asPattern(this.payloadOf(fields[0])),
          typeAnn: this.isAbsent(fields[1]) ? null : this.asTypeNode(this.payloadOf(fields[1])),
          init: this.asExpr(this.payloadOf(fields[2])),
          moveMode: this.fieldBool(fields[3]),
          attributes: this.attrsFrom(fields[4]),
          span,
        };
      case "Var":
        return {
          kind: "Var",
          mutable: true,
          pattern: this.asPattern(this.payloadOf(fields[0])),
          typeAnn: this.isAbsent(fields[1]) ? null : this.asTypeNode(this.payloadOf(fields[1])),
          init: this.asExpr(this.payloadOf(fields[2])),
          moveMode: this.fieldBool(fields[3]),
          attributes: this.attrsFrom(fields[4]),
          span,
        };
      case "Defer":
        return {
          kind: "Defer",
          // Use {@link asExprOrBlock} so that a `#{statements[0..n]}`
          // slice unquote in expression position is wrapped as a Block
          // Expr rather than collapsing to ErrorExpr (Master Plan
          // §12.3.1). Without this, `payloadOf` returns null for
          // AstList/Array MetaValues and the spliced statements are
          // silently dropped.
          expr: this.asExprOrBlock(fields[0]),
          attributes: this.attrsFrom(fields[1]),
          span,
        };
      case "Expr":
        return {
          kind: "Expr",
          // Same slice-unquote fix as Defer: a `#{statements[0..n]}`
          // splice in expression-statement position must wrap as a
          // Block Expr so the spliced statements survive reconstruction.
          expr: this.asExprOrBlock(fields[0]),
          attributes: this.attrsFrom(fields[1]),
          span,
        };
      case "Decl":
        return {
          kind: "Decl",
          decl: this.asDecl(this.payloadOf(fields[0])),
          span,
        };
      case "ErrorStmt":
        return { kind: "ErrorStmt", span };
      default:
        return { kind: "ErrorStmt", span };
    }
  }

  /**
   * Build an Expr from category fields.
   *
   * @param variant - Expr kind.
   * @param fields  - Field values.
   * @returns Expr payload.
   */
  private buildExpr(variant: string, fields: readonly MetaValue[]): Expr {
    const span: SourceSpan = SYNTHETIC_SPAN;
    switch (variant) {
      case "IntLit": {
        const suffixR: LookupResult<string> = this.fieldStr(fields[1]);
        return {
          kind: "IntLit",
          value: this.fieldInt(fields[0]),
          suffix: suffixR.ok ? suffixR.value : null,
          span,
        };
      }
      case "FloatLit": {
        const suffixR: LookupResult<string> = this.fieldStr(fields[1]);
        return {
          kind: "FloatLit",
          value: this.fieldStrReq(fields[0]),
          suffix: suffixR.ok ? suffixR.value : null,
          span,
        };
      }
      case "StringLit":
        return { kind: "StringLit", value: this.fieldStrReq(fields[0]), span };
      case "ByteLit":
        return { kind: "ByteLit", value: this.fieldBytes(fields[0]), span };
      case "CharLit":
        return {
          kind: "CharLit",
          codePoint: Number(this.fieldInt(fields[0])),
          span,
        };
      case "BoolLit":
        return { kind: "BoolLit", value: this.fieldBool(fields[0]), span };
      case "Path":
        return {
          kind: "Path",
          path: this.asPath(this.payloadOf(fields[0])),
          span,
        };
      case "Tuple":
      case "Array": {
        const elems: Expr[] = [];
        for (const f of fields) {
          if (f.kind === "AstList") {
            for (const item of f.items) {
              const p = this.payloadOf(item);
              if (p !== null) {
                elems.push(this.asExpr(p));
              }
            }
          } else {
            const p = this.payloadOf(f);
            if (p !== null) {
              elems.push(this.asExpr(p));
            }
          }
        }
        return { kind: variant, elems, span };
      }
      case "Block":
        return {
          kind: "Block",
          stmts: this.tailPayloads(fields, 0).map((p) => this.asStmt(p)),
          span,
        };
      case "Call": {
        const callee: Expr = this.asExpr(this.payloadOf(fields[0]));
        const args: Arg[] = this.tailPayloads(fields, 1).map((p) => this.asArg(p));
        return { kind: "Call", callee, args, span };
      }
      case "MethodCall": {
        const receiver: Expr = this.asExpr(this.payloadOf(fields[0]));
        const method: DeclIdent = this.asDeclIdent(this.payloadOf(fields[1]));
        // Optional GenericArgs list handle (Unit when absent), then args.
        const genericsField: MetaValue | undefined = fields[2];
        let generics: import("../phase3_parser/AstNodes").GenericArgs | null = null;
        const argsStart: number = 3;
        if (!this.isAbsent(genericsField)) {
          const gArgs: GenericArg[] = this.listPayloads(genericsField).map((p) =>
            this.asGenericArg(p),
          );
          generics = { args: gArgs, span };
        }
        const args: Arg[] = this.tailPayloads(fields, argsStart).map((p) => this.asArg(p));
        return { kind: "MethodCall", receiver, method, generics, args, span };
      }
      case "FieldAccess":
        return {
          kind: "FieldAccess",
          base: this.asExpr(this.payloadOf(fields[0])),
          field: this.asDeclIdent(this.payloadOf(fields[1])),
          span,
        };
      case "Index":
        return {
          kind: "Index",
          base: this.asExpr(this.payloadOf(fields[0])),
          index: this.asExpr(this.payloadOf(fields[1])),
          failable: this.fieldBool(fields[2]),
          span,
        };
      case "BinOp":
        return {
          kind: "BinOp",
          op: this.fieldStrReq(fields[0]) as BinOp,
          lhs: this.asExpr(this.payloadOf(fields[1])),
          rhs: this.asExpr(this.payloadOf(fields[2])),
          span,
        };
      case "Pipeline":
        return {
          kind: "Pipeline",
          lhs: this.asExpr(this.payloadOf(fields[1])),
          rhs: this.asExpr(this.payloadOf(fields[2])),
          span,
        };
      case "UnaryOp":
        return {
          kind: "UnaryOp",
          op: this.fieldStrReq(fields[0]) as UnaryOp,
          operand: this.asExpr(this.payloadOf(fields[1])),
          span,
        };
      case "Assign":
        return {
          kind: "Assign",
          target: this.asExpr(this.payloadOf(fields[0])),
          op: this.fieldStrReq(fields[1]) as AssignOp,
          value: this.asExpr(this.payloadOf(fields[2])),
          span,
        };
      case "Cast":
        return {
          kind: "Cast",
          expr: this.asExpr(this.payloadOf(fields[0])),
          targetType: this.asTypeNode(this.payloadOf(fields[1])),
          span,
        };
      case "TypeCheck":
        return {
          kind: "TypeCheck",
          expr: this.asExpr(this.payloadOf(fields[0])),
          checkType: this.asTypeNode(this.payloadOf(fields[1])),
          span,
        };
      case "Range":
        return {
          kind: "Range",
          start: this.asExpr(this.payloadOf(fields[0])),
          finish: this.asExpr(this.payloadOf(fields[1])),
          inclusive: this.fieldBool(fields[2]),
          span,
        };
      case "Return":
        return {
          kind: "Return",
          value: this.isAbsent(fields[0]) ? null : this.asExpr(this.payloadOf(fields[0])),
          span,
        };
      case "Break": {
        const labelR: LookupResult<string> = this.fieldStr(fields[0]);
        return {
          kind: "Break",
          label: labelR.ok ? labelR.value : null,
          ...this.labelTags(),
          value: this.isAbsent(fields[1]) ? null : this.asExpr(this.payloadOf(fields[1])),
          span,
        };
      }
      case "Panic":
        return {
          kind: "Panic",
          value: this.isAbsent(fields[0]) ? null : this.asExpr(this.payloadOf(fields[0])),
          span,
        };
      case "Continue": {
        const labelR: LookupResult<string> = this.fieldStr(fields[0]);
        return {
          kind: "Continue",
          label: labelR.ok ? labelR.value : null,
          ...this.labelTags(),
          span,
        };
      }
      case "Raise":
        return {
          kind: "Raise",
          value: this.asExpr(this.payloadOf(fields[0])),
          span,
        };
      case "Try":
        return {
          kind: "Try",
          expr: this.asExpr(this.payloadOf(fields[0])),
          span,
        };
      case "Await":
        return {
          kind: "Await",
          expr: this.asExpr(this.payloadOf(fields[0])),
          span,
        };
      case "Spawn":
        return {
          kind: "Spawn",
          expr: this.asExpr(this.payloadOf(fields[0])),
          span,
        };
      case "Deref":
        return {
          kind: "Deref",
          expr: this.asExpr(this.payloadOf(fields[0])),
          span,
        };
      case "Move":
        return {
          kind: "Move",
          expr: this.asExpr(this.payloadOf(fields[0])),
          span,
        };
      case "Ref":
        return {
          kind: "Ref",
          expr: this.asExpr(this.payloadOf(fields[0])),
          mutable: this.fieldBool(fields[1]),
          span,
        };
      case "If": {
        // Layout: condition, thenBodyCount, ...thenBody, elseIfsCount,
        // ...elseIfs, elseBodyCount, ...elseBody. The integer count
        // markers precisely delimit the three variable-length sections
        // (Phase 4 item: reliable If reconstruction — the prior approach
        // that guessed section boundaries from payload `kind` values
        // conflated thenBody and elseBody when no elseIfs were present,
        // silently dropping the else branch and causing E0602 on
        // reconstructed if-expressions).
        const condition: Condition = this.asCondition(this.payloadOf(fields[0]));
        let idx: number = 1;
        const thenBodyCount: number = Number(this.fieldInt(fields[idx]));
        idx += 1;
        const thenBody: Stmt[] = [];
        for (let i: number = 0; i < thenBodyCount; i++) {
          thenBody.push(this.asStmt(this.payloadOf(fields[idx])));
          idx += 1;
        }
        const elseIfsCount: number = Number(this.fieldInt(fields[idx]));
        idx += 1;
        const elseIfs: ElseIf[] = [];
        for (let i: number = 0; i < elseIfsCount; i++) {
          elseIfs.push(this.payloadOf(fields[idx]) as ElseIf);
          idx += 1;
        }
        const elseBodyCount: number = Number(this.fieldInt(fields[idx]));
        idx += 1;
        const elseBody: Stmt[] = [];
        for (let i: number = 0; i < elseBodyCount; i++) {
          elseBody.push(this.asStmt(this.payloadOf(fields[idx])));
          idx += 1;
        }
        return {
          kind: "If",
          condition,
          thenBody,
          elseIfs,
          elseBody: elseBody.length === 0 ? null : elseBody,
          span,
        };
      }
      case "While": {
        const labelR: LookupResult<string> = this.fieldStr(fields[0]);
        const condition: Condition = this.asCondition(this.payloadOf(fields[1]));
        const bodyAndElse: unknown[] = this.tailPayloads(fields, 2);
        return {
          kind: "While",
          label: labelR.ok ? labelR.value : null,
          ...this.labelTags(),
          condition,
          body: bodyAndElse.map((p) => this.asStmt(p)),
          elseBody: null,
          span,
        };
      }
      case "For": {
        const labelR: LookupResult<string> = this.fieldStr(fields[0]);
        const iterModeR: LookupResult<string> = this.fieldStr(fields[1]);
        const iterMode: IterMode = (iterModeR.ok ? iterModeR.value : "move") as IterMode;
        const pattern: Pattern = this.asPattern(this.payloadOf(fields[2]));
        const iterable: Expr = this.asExpr(this.payloadOf(fields[3]));
        const body: Stmt[] = this.tailPayloads(fields, 4).map((p) => this.asStmt(p));
        return {
          kind: "For",
          label: labelR.ok ? labelR.value : null,
          ...this.labelTags(),
          iterMode,
          pattern,
          iterable,
          body,
          elseBody: null,
          span,
        };
      }
      case "Loop": {
        const labelR: LookupResult<string> = this.fieldStr(fields[0]);
        return {
          kind: "Loop",
          label: labelR.ok ? labelR.value : null,
          ...this.labelTags(),
          body: this.tailPayloads(fields, 1).map((p) => this.asStmt(p)),
          span,
        };
      }
      case "Match": {
        const scrutinee: Expr = this.asExpr(this.payloadOf(fields[0]));
        const rest: unknown[] = this.tailPayloads(fields, 1);
        const cases: MatchCase[] = [];
        const elseBody: Stmt[] = [];
        for (const p of rest) {
          if (p !== null && typeof p === "object" && "pattern" in p) {
            cases.push(this.asMatchCase(p));
          } else {
            elseBody.push(this.asStmt(p));
          }
        }
        return {
          kind: "Match",
          scrutinee,
          cases,
          elseBody: elseBody.length === 0 ? null : elseBody,
          span,
        };
      }
      case "Handle": {
        // The Handle body (`handle do EXPR end`) is a single Expr field,
        // but `#{statements[0..n]}` slice unquotes evaluate to an AstList
        // MetaValue. Use {@link asExprOrBlock} to wrap the spliced
        // statements as a Block Expr so the body is preserved (Master
        // Plan §12.3.1). Without this, `payloadOf` returns null for
        // AstList and the Handle body collapses to ErrorExpr, silently
        // dropping every spliced statement (e.g. `Display::fmt` calls
        // emitted by the `println` macro).
        const expr: Expr = this.asExprOrBlock(fields[0]);
        const cases: MatchCase[] = this.tailPayloads(fields, 1).map((p) => this.asMatchCase(p));
        return { kind: "Handle", expr, cases, span };
      }
      case "Unsafe":
        return {
          kind: "Unsafe",
          body: this.tailPayloads(fields, 0).map((p) => this.asStmt(p)),
          span,
        };
      case "AsyncBlock":
        return {
          kind: "AsyncBlock",
          moveCapture: this.fieldBool(fields[0]),
          body: this.tailPayloads(fields, 1).map((p) => this.asStmt(p)),
          span,
        };
      case "With": {
        // exprs… + body… — split by detecting Stmt-shaped payloads after exprs.
        const all: unknown[] = this.tailPayloads(fields, 0);
        const exprs: Expr[] = [];
        const body: Stmt[] = [];
        let inBody: boolean = false;
        for (const p of all) {
          if (
            !inBody &&
            p !== null &&
            typeof p === "object" &&
            "kind" in p &&
            ((p as { kind: string }).kind === "Let" ||
              (p as { kind: string }).kind === "Var" ||
              (p as { kind: string }).kind === "Defer" ||
              (p as { kind: string }).kind === "Decl" ||
              (p as { kind: string }).kind === "ErrorStmt")
          ) {
            inBody = true;
          }
          if (inBody) {
            body.push(this.asStmt(p));
          } else {
            exprs.push(this.asExpr(p));
          }
        }
        return { kind: "With", exprs, body, span };
      }
      case "Closure": {
        const moveCapture: boolean = this.fieldBool(fields[0]);
        // params…, retType, body — variable params.
        const n: number = fields.length;
        const bodyField: MetaValue | undefined = fields[n - 1];
        const retField: MetaValue | undefined = fields[n - 2];
        const paramPayloads: unknown[] = this.tailPayloads(fields, 1).slice(0, -2);
        return {
          kind: "Closure",
          moveCapture,
          params: {
            params: paramPayloads.map((p) => this.asParam(p)),
            span,
          },
          retType: this.isAbsent(retField) ? null : this.asTypeNode(this.payloadOf(retField)),
          body: {
            kind: "Expr",
            expr: this.asExpr(this.payloadOf(bodyField)),
            span,
          },
          span,
        };
      }
      case "ArrayComprehension": {
        const iterModeR: LookupResult<string> = this.fieldStr(fields[1]);
        return {
          kind: "ArrayComprehension",
          body: this.asExpr(this.payloadOf(fields[0])),
          iterMode: (iterModeR.ok ? iterModeR.value : "move") as IterMode,
          pattern: this.asPattern(this.payloadOf(fields[2])),
          iterable: this.asExpr(this.payloadOf(fields[3])),
          span,
        };
      }
      case "AnonStruct":
        return {
          kind: "AnonStruct",
          fields: this.tailPayloads(fields, 0).map((p) => this.asFieldInit(p)),
          span,
        };
      case "StructExpr":
        return {
          kind: "StructExpr",
          path: this.asPath(this.payloadOf(fields[0])),
          fields: this.tailPayloads(fields, 1).map((p) => this.asFieldInit(p)),
          span,
        };
      case "ErrorExpr":
        return { kind: "ErrorExpr", span };
      default:
        return { kind: "ErrorExpr", span };
    }
  }

  /**
   * Build a TypeNode from category fields.
   *
   * @param variant - TypeNode kind.
   * @param fields  - Field values.
   * @returns TypeNode payload.
   */
  private buildTypeNode(variant: string, fields: readonly MetaValue[]): TypeNode {
    const span: SourceSpan = SYNTHETIC_SPAN;
    switch (variant) {
      case "Path":
        return {
          kind: "Path",
          path: this.asPath(this.payloadOf(fields[0])),
          span,
        };
      case "Ref":
        return {
          kind: "Ref",
          inner: this.asTypeNode(this.payloadOf(fields[0])),
          mutable: this.fieldBool(fields[1]),
          span,
        };
      case "Ptr":
        return {
          kind: "Ptr",
          inner: this.asTypeNode(this.payloadOf(fields[0])),
          span,
        };
      case "Tuple":
        return {
          kind: "Tuple",
          elems: this.tailPayloads(fields, 0).map((p) => this.asTypeNode(p)),
          span,
        };
      case "Array":
        return {
          kind: "Array",
          elem: this.asTypeNode(this.payloadOf(fields[0])),
          length: this.asExpr(this.payloadOf(fields[1])),
          span,
        };
      case "Fn": {
        // Layout: paramCount, raiseCount, ...params, ret, ...raises.
        const paramCount: number = Number(this.fieldInt(fields[0]));
        const raiseCount: number = Number(this.fieldInt(fields[1]));
        const typePayloads: TypeNode[] = this.tailPayloads(fields, 2).map((p) =>
          this.asTypeNode(p),
        );
        const params: TypeNode[] = typePayloads.slice(0, paramCount);
        const retCandidate: TypeNode | undefined = typePayloads[paramCount];
        const ret: TypeNode =
          retCandidate !== undefined ? retCandidate : { kind: "ErrorType", span };
        const raises: TypeNode[] = typePayloads.slice(paramCount + 1, paramCount + 1 + raiseCount);
        return { kind: "Fn", params, ret, raises, span };
      }
      case "Sum":
      case "Intersection":
        return {
          kind: variant,
          arms: this.tailPayloads(fields, 0).map((p) => this.asTypeNode(p)),
          span,
        };
      case "Any":
        return {
          kind: "Any",
          inner: this.asTypeNode(this.payloadOf(fields[0])),
          span,
        };
      case "StructRecord":
        return {
          kind: "StructRecord",
          open: this.fieldBool(fields[0]),
          fields: this.tailPayloads(fields, 1).map((p) => {
            const sf = this.asStructField(p);
            return { name: sf.name, ty: sf.ty };
          }),
          span,
        };
      case "Infer":
        return { kind: "Infer", span };
      case "PathWithTrailingGenerics": {
        // Layout: baseTypeHandle, genericCount, ...GenericArg payloads.
        // Materializes a Path TypeNode with generics attached to the last
        // segment (parser EBNF: UnquoteExpr GenericArgs?). Never emits a
        // residual TypeNode.Unquote (Phase 4 item 9 / signature_of safety).
        const base: TypeNode = this.asTypeNode(this.payloadOf(fields[0]));
        const genericCount: number = Number(this.fieldInt(fields[1]));
        const genericArgs: GenericArg[] = this.tailPayloads(fields, 2)
          .slice(0, genericCount)
          .map((p) => this.asGenericArg(p));
        if (base.kind === "Path" && base.path.segments.length > 0) {
          const segs = base.path.segments.slice();
          const last = segs[segs.length - 1]!;
          segs[segs.length - 1] = {
            ...last,
            generics: [...last.generics, ...genericArgs],
          };
          return {
            kind: "Path",
            path: { segments: segs, span: base.path.span },
            span: base.span,
          };
        }
        // Non-path bases cannot take trailing generics; return base as-is.
        return base;
      }
      case "Unquote": {
        // Legacy residual: if a TypeHandle was stored, use it; never keep
        // TypeNode.Unquote in the expanded AST.
        const payload = this.payloadOf(fields[0]);
        if (payload !== null && typeof payload === "object") {
          const rec: Record<string, unknown> = payload as Record<string, unknown>;
          if (typeof rec["kind"] === "string") {
            return this.asTypeNode(payload);
          }
        }
        return { kind: "ErrorType", span };
      }
      case "Where": {
        return {
          kind: "Where",
          base: this.asTypeNode(this.payloadOf(fields[0])),
          // Decode the clause list (field 1). Absent
          // for payloads recorded before the clauses were encoded.
          clauses: this.isAbsent(fields[1])
            ? []
            : this.listPayloads(fields[1]).map((p) => this.asWhereClause(p)),
          span,
        };
      }
      case "ErrorType":
        return { kind: "ErrorType", span };
      default:
        return { kind: "ErrorType", span };
    }
  }

  /**
   * Build a Pattern from category fields.
   *
   * @param variant - Pattern kind.
   * @param fields  - Field values.
   * @returns Pattern payload.
   */
  private buildPattern(variant: string, fields: readonly MetaValue[]): Pattern {
    const span: SourceSpan = SYNTHETIC_SPAN;
    switch (variant) {
      case "Wildcard":
        return { kind: "Wildcard", span };
      case "Ident":
        return {
          kind: "Ident",
          name: this.fieldStrReq(fields[0]),
          mutable: this.fieldBool(fields[1]),
          byRef: this.fieldBool(fields[2]),
          byMove: this.fieldBool(fields[3]),
          span,
          // Phase 6 item 4/7: tag pattern binders with active expansion hygiene.
          ...(this.expansionHygieneId !== UNTAGGED_HYGIENE_ID
            ? { hygieneId: Number(this.expansionHygieneId) }
            : {}),
          ...(this.expansionOriginModuleId !== null
            ? { originModuleId: this.expansionOriginModuleId }
            : {}),
        };
      case "Literal":
        return {
          kind: "Literal",
          value: this.asExpr(this.payloadOf(fields[0])),
          span,
        };
      case "Range":
        return {
          kind: "Range",
          start: this.asExpr(this.payloadOf(fields[0])),
          finish: this.asExpr(this.payloadOf(fields[1])),
          inclusive: this.fieldBool(fields[2]),
          span,
        };
      case "Tuple":
        return {
          kind: "Tuple",
          elems: this.tailPayloads(fields, 0).map((p) => this.asPattern(p)),
          span,
        };
      case "Struct":
        return {
          kind: "Struct",
          path: this.isAbsent(fields[0]) ? null : this.asPath(this.payloadOf(fields[0])),
          rest: this.fieldBool(fields[1]),
          fields: this.tailPayloads(fields, 2).map((p) => this.asPatField(p)),
          span,
        };
      case "Enum":
        return {
          kind: "Enum",
          path: this.asPath(this.payloadOf(fields[0])),
          payload: this.tailPayloads(fields, 1).map((p) => this.asPattern(p)),
          span,
        };
      case "ErrorPattern":
        return { kind: "ErrorPattern", span };
      default:
        return { kind: "ErrorPattern", span };
    }
  }

  /**
   * Build DeclIdent / helper-ident payloads.
   *
   * @param variant - Ident variant.
   * @param fields  - Fields.
   * @returns Arena payload for DeclIdent helpers.
   */
  private buildDeclIdentPayload(variant: string, fields: readonly MetaValue[]): unknown {
    const span: SourceSpan =
      this.activeExpansion !== null ? this.activeExpansion.invocationSpan : SYNTHETIC_SPAN;
    if (variant === "Name") {
      const name: string = this.fieldStrReq(fields[0]);
      // Phase 6 item 4: quoted static identifiers always receive the active
      // expansion hygiene/origin (not the MIR-encoded source hygiene, which
      // is untagged at parse time inside quote templates).
      const useHygiene: number =
        this.expansionHygieneId !== UNTAGGED_HYGIENE_ID
          ? Number(this.expansionHygieneId)
          : Number(this.fieldInt(fields[1]));
      const origin: MetaValue | undefined = fields[2];
      const originModuleId: number | undefined = this.isAbsent(origin)
        ? undefined
        : Number(this.fieldInt(origin));
      const useOrigin: number | undefined =
        this.expansionOriginModuleId !== null ? this.expansionOriginModuleId : originModuleId;
      const ident: DeclIdent = {
        kind: "Name",
        name,
        span,
        ...(useHygiene !== 0 ? { hygieneId: useHygiene } : {}),
        ...(useOrigin !== undefined ? { originModuleId: useOrigin } : {}),
      };
      return ident;
    }
    if (variant === "GenericTypeParam") {
      return {
        kind: "GenericTypeParam",
        name: this.asDeclIdent(this.payloadOf(fields[0])),
        hktArity: Number(this.fieldInt(fields[1])),
        span,
      };
    }
    if (variant === "GenericConstParam") {
      return {
        kind: "GenericConstParam",
        name: this.asDeclIdent(this.payloadOf(fields[0])),
        ty: this.asTypeNode(this.payloadOf(fields[1])),
        span,
      };
    }
    if (variant === "ImportItem") {
      const aliasR: LookupResult<string> = this.fieldStr(fields[1]);
      return {
        name: this.fieldStrReq(fields[0]),
        alias: aliasR.ok ? aliasR.value : null,
        span,
      };
    }
    return { kind: "Name", name: "", span };
  }

  /** Attribute helper payload. */
  private buildAttributePayload(variant: string, fields: readonly MetaValue[]): unknown {
    void variant;
    return {
      name: this.fieldStrReq(fields[0]),
      args: this.tailPayloads(fields, 1).map((p) => this.asExpr(p)),
      span: this.activeExpansion !== null ? this.activeExpansion.invocationSpan : SYNTHETIC_SPAN,
      ...(this.expansionHygieneId !== UNTAGGED_HYGIENE_ID
        ? { hygieneId: Number(this.expansionHygieneId) }
        : {}),
      ...(this.expansionOriginModuleId !== null
        ? { originModuleId: this.expansionOriginModuleId }
        : {}),
    } satisfies Attribute;
  }

  /** Path helper payload. */
  private buildPathPayload(variant: string, fields: readonly MetaValue[]): unknown {
    void variant;
    const segments: PathSegment[] = this.tailPayloads(fields, 0).map((p) => {
      if (p !== null && typeof p === "object" && "name" in p) {
        return p as PathSegment;
      }
      return { name: "", generics: [], span: SYNTHETIC_SPAN };
    });
    const path: Path = { segments, span: SYNTHETIC_SPAN };
    // Store as PathType so asPath / TypeNode consumers both work.
    return { kind: "Path", path, span: SYNTHETIC_SPAN } satisfies TypeNode;
  }

  /** PathSegment helper payload. */
  private buildPathSegmentPayload(variant: string, fields: readonly MetaValue[]): unknown {
    void variant;
    // Layout: name, hygieneId, originModuleId|null, ...generics
    // (see compilePath). Falls back to active expansion tags when the
    // older single-field layout is observed.
    const name: string = this.fieldStrReq(fields[0]);
    let hygieneFromFields: number | undefined;
    let originFromFields: number | undefined;
    let genericsStart: number = 1;
    if (fields.length >= 3 && fields[1] !== undefined && fields[1].kind === "Int") {
      hygieneFromFields = Number(fields[1].n);
      if (fields[2] !== undefined && fields[2].kind === "Int") {
        originFromFields = Number(fields[2].n);
      }
      genericsStart = 3;
    }
    const generics: GenericArg[] = this.tailPayloads(fields, genericsStart).map((p) =>
      this.asGenericArg(p),
    );
    const hygieneId: number =
      hygieneFromFields !== undefined && hygieneFromFields !== 0
        ? hygieneFromFields
        : this.expansionHygieneId !== UNTAGGED_HYGIENE_ID
          ? Number(this.expansionHygieneId)
          : 0;
    const originModuleId: number | undefined =
      originFromFields !== undefined
        ? originFromFields
        : this.expansionOriginModuleId !== null
          ? this.expansionOriginModuleId
          : undefined;
    const seg: PathSegment = {
      name,
      generics,
      span: SYNTHETIC_SPAN,
      ...(hygieneId !== 0 ? { hygieneId } : {}),
      ...(originModuleId !== undefined ? { originModuleId } : {}),
    };
    return seg;
  }

  /** Arg helper payload. */
  private buildArgPayload(variant: string, fields: readonly MetaValue[]): unknown {
    void variant;
    const arg: Arg = {
      name: this.isAbsent(fields[0]) ? null : this.asDeclIdent(this.payloadOf(fields[0])),
      expr: this.asExpr(this.payloadOf(fields[1])),
      span: SYNTHETIC_SPAN,
    };
    return arg;
  }

  /** Param helper payload. */
  private buildParamPayload(variant: string, fields: readonly MetaValue[]): unknown {
    if (variant === "Regular") {
      const p: Param = {
        kind: "Regular",
        const: this.fieldBool(fields[0]),
        name: this.asDeclIdent(this.payloadOf(fields[1])),
        ty: this.asTypeNode(this.payloadOf(fields[2])),
        default: this.isAbsent(fields[3]) ? null : this.asExpr(this.payloadOf(fields[3])),
        span: SYNTHETIC_SPAN,
      };
      return p;
    }
    if (variant === "TypeParam") {
      const p: Param = {
        kind: "TypeParam",
        name: this.asDeclIdent(this.payloadOf(fields[0])),
        span: SYNTHETIC_SPAN,
      };
      return p;
    }
    const p: Param = { kind: "Variadic", span: SYNTHETIC_SPAN };
    return p;
  }

  /** FieldInit helper payload. */
  private buildFieldInitPayload(variant: string, fields: readonly MetaValue[]): unknown {
    void variant;
    const f: FieldInit = {
      name: this.asDeclIdent(this.payloadOf(fields[0])),
      value: this.isAbsent(fields[1]) ? null : this.asExpr(this.payloadOf(fields[1])),
      span: SYNTHETIC_SPAN,
    };
    return f;
  }

  /** Condition / ElseIf helper payload. */
  private buildConditionPayload(variant: string, fields: readonly MetaValue[]): unknown {
    if (variant === "Expr") {
      const c: Condition = {
        kind: "Expr",
        expr: this.asExpr(this.payloadOf(fields[0])),
        span: SYNTHETIC_SPAN,
      };
      return c;
    }
    if (variant === "Let") {
      const c: Condition = {
        kind: "Let",
        mutable: this.fieldBool(fields[0]),
        moveMode: this.fieldBool(fields[1]),
        pattern: this.asPattern(this.payloadOf(fields[2])),
        typeAnn: this.isAbsent(fields[3]) ? null : this.asTypeNode(this.payloadOf(fields[3])),
        init: this.asExpr(this.payloadOf(fields[4])),
        span: SYNTHETIC_SPAN,
      };
      return c;
    }
    if (variant === "ElseIf") {
      const b: ElseIf = {
        condition: this.asCondition(this.payloadOf(fields[0])),
        thenBody: this.tailPayloads(fields, 1).map((p) => this.asStmt(p)),
        span: SYNTHETIC_SPAN,
      };
      return b;
    }
    return {
      kind: "Expr",
      expr: { kind: "ErrorExpr", span: SYNTHETIC_SPAN },
      span: SYNTHETIC_SPAN,
    };
  }

  /** MatchCase helper payload. */
  private buildMatchCasePayload(variant: string, fields: readonly MetaValue[]): unknown {
    void variant;
    const c: MatchCase = {
      pattern: this.asPattern(this.payloadOf(fields[0])),
      guard: this.isAbsent(fields[1]) ? null : this.asExpr(this.payloadOf(fields[1])),
      body: this.tailPayloads(fields, 2).map((p) => this.asStmt(p)),
      span: SYNTHETIC_SPAN,
    };
    return c;
  }

  /** GenericArg helper payload. */
  private buildGenericArgPayload(variant: string, fields: readonly MetaValue[]): unknown {
    if (variant === "Type") {
      const g: GenericArg = {
        kind: "Type",
        ty: this.asTypeNode(this.payloadOf(fields[0])),
        span: SYNTHETIC_SPAN,
      };
      return g;
    }
    const g: GenericArg = {
      kind: "Expr",
      expr: this.asExpr(this.payloadOf(fields[0])),
      span: SYNTHETIC_SPAN,
    };
    return g;
  }

  /** WhereClause helper payload. */
  private buildWhereClausePayload(variant: string, fields: readonly MetaValue[]): unknown {
    if (variant === "Bound" || variant === "Equality") {
      const w: WhereClause = {
        kind: variant,
        lhs: this.asTypeNode(this.payloadOf(fields[0])),
        rhs: this.asTypeNode(this.payloadOf(fields[1])),
        span: SYNTHETIC_SPAN,
      };
      return w;
    }
    if (variant === "ReturnDepends") {
      const w: WhereClause = {
        kind: "ReturnDepends",
        names: this.tailPayloads(fields, 0).map((p) => this.asDeclIdent(p)),
        span: SYNTHETIC_SPAN,
      };
      return w;
    }
    const w: WhereClause = {
      kind: "Expr",
      expr: this.asExpr(this.payloadOf(fields[0])),
      span: SYNTHETIC_SPAN,
    };
    return w;
  }

  /** DeclModifier helper payload. */
  private buildDeclModifierPayload(variant: string, fields: readonly MetaValue[]): unknown {
    if (variant === "Visibility") {
      const visKind: string = this.fieldStrReq(fields[0]);
      const scopeR: LookupResult<string> = this.fieldStr(fields[1]);
      const scope: string | null = scopeR.ok ? scopeR.value : null;
      const visibility: Visibility = {
        kind:
          visKind === "Public" ? "Public" : visKind === "PublicScoped" ? "PublicScoped" : "Private",
        scope,
        span: SYNTHETIC_SPAN,
      };
      const m: DeclModifier = {
        kind: "Visibility",
        visibility,
        span: SYNTHETIC_SPAN,
      };
      return m;
    }
    if (
      variant === "Unsafe" ||
      variant === "Async" ||
      variant === "Const" ||
      variant === "Meta" ||
      variant === "View"
    ) {
      const m: DeclModifier = {
        kind: variant,
        span: SYNTHETIC_SPAN,
      };
      return m;
    }
    return { kind: "Const", span: SYNTHETIC_SPAN };
  }

  /** PatField helper payload. */
  private buildPatFieldPayload(variant: string, fields: readonly MetaValue[]): unknown {
    void variant;
    const f: PatField = {
      name: this.asDeclIdent(this.payloadOf(fields[0])),
      pattern: this.isAbsent(fields[1]) ? null : this.asPattern(this.payloadOf(fields[1])),
      span: SYNTHETIC_SPAN,
    };
    return f;
  }

  /** StructField / UnionField helper payload. */
  private buildStructFieldPayload(variant: string, fields: readonly MetaValue[]): unknown {
    if (variant === "UnionField") {
      const f: UnionField = {
        attributes: this.attrsFrom(fields[0]),
        name: this.asDeclIdent(this.payloadOf(fields[1])),
        ty: this.asTypeNode(this.payloadOf(fields[2])),
        span: SYNTHETIC_SPAN,
      };
      return f;
    }
    // Struct field: attrs, visibility, name, ty, default
    // or compact Field: name, ty (StructRecord / enum struct payload).
    if (fields.length <= 2) {
      const f: StructField = {
        attributes: [],
        visibility: null,
        name: this.asDeclIdent(this.payloadOf(fields[0])),
        ty: this.asTypeNode(this.payloadOf(fields[1])),
        default: null,
        span: SYNTHETIC_SPAN,
      };
      return f;
    }
    const visPayload = this.payloadOf(fields[1]);
    let visibility: Visibility | null = null;
    if (!this.isAbsent(fields[1]) && visPayload !== null) {
      if (
        typeof visPayload === "object" &&
        visPayload !== null &&
        "kind" in visPayload &&
        (visPayload as { kind: string }).kind === "Visibility"
      ) {
        visibility = (visPayload as DeclModifier & { kind: "Visibility" }).visibility;
      }
    }
    const f: StructField = {
      attributes: this.attrsFrom(fields[0]),
      visibility,
      name: this.asDeclIdent(this.payloadOf(fields[2])),
      ty: this.asTypeNode(this.payloadOf(fields[3])),
      default: this.isAbsent(fields[4]) ? null : this.asExpr(this.payloadOf(fields[4])),
      span: SYNTHETIC_SPAN,
    };
    return f;
  }

  /** EnumVariant / payload helper. */
  private buildEnumVariantPayload(variant: string, fields: readonly MetaValue[]): unknown {
    if (variant === "TuplePayload") {
      const payload: EnumVariantPayload = {
        kind: "Tuple",
        types: this.tailPayloads(fields, 0).map((p) => this.asTypeNode(p)),
        span: SYNTHETIC_SPAN,
      };
      return payload;
    }
    if (variant === "StructPayload") {
      const payload: EnumVariantPayload = {
        kind: "Struct",
        fields: this.tailPayloads(fields, 0).map((p) => {
          const sf = this.asStructField(p);
          return { name: sf.name, ty: sf.ty };
        }),
        span: SYNTHETIC_SPAN,
      };
      return payload;
    }
    const v: EnumVariant = {
      attributes: this.attrsFrom(fields[0]),
      name: this.asDeclIdent(this.payloadOf(fields[1])),
      payload: this.isAbsent(fields[2]) ? null : (this.payloadOf(fields[2]) as EnumVariantPayload),
      span: SYNTHETIC_SPAN,
    };
    return v;
  }

  /** FunBody helper payload. */
  private buildFunBodyPayload(variant: string, fields: readonly MetaValue[]): unknown {
    if (variant === "Expr") {
      const body: FunBody = {
        kind: "Expr",
        expr: this.asExpr(this.payloadOf(fields[0])),
        span: SYNTHETIC_SPAN,
      };
      return body;
    }
    const body: FunBody = {
      kind: "Block",
      stmts: this.tailPayloads(fields, 0).map((p) => this.asStmt(p)),
      span: SYNTHETIC_SPAN,
    };
    return body;
  }

  /**
   * Compile `quote do … end` into constructor MIR via `emitter`
   *.
   *
   * @param expr     - The Quote expression.
   * @param category - Result category from TypedBody.
   * @param emitter  - MIR emission interface (CfgBuilder).
   * @returns Operand holding the final typed handle or AstList local.
   */
  public compileQuote(
    expr: Extract<Expr, { kind: "Quote" }>,
    category: QuoteCategory,
    emitter: QuoteMirEmitter,
  ): Operand {
    switch (category) {
      case "AstList":
      case "Decl":
        return this.compileDeclListQuote(expr.body, category, emitter, expr.span);
      case "Expr":
        return this.compileExprQuoteBody(expr.body, emitter, expr.span);
      case "TypeNode":
        return this.compileTypeQuoteBody(expr.body, emitter, expr.span);
      case "Pattern":
        return this.compilePatternQuoteBody(expr.body, emitter, expr.span);
      case "DeclIdent":
        return this.compileDeclIdentQuoteBody(expr.body, emitter, expr.span);
      default: {
        const _exhaustive: never = category;
        void _exhaustive;
        emitter.reportDiagnostic("E0400", `internal: unknown quote category`, expr.span);
        return emitter.constNull(emitter.handleTypeId);
      }
    }
  }

  // -------------------------------------------------------------------------
  // Quote body entry points
  // -------------------------------------------------------------------------

  /**
   * Compile a declaration-list quote (DeclHandle or AstList[Decl]).
   *
   * @param stmts    - Quote body statements.
   * @param category - Decl or AstList.
   * @param emitter  - MIR emitter.
   * @param span     - Quote span.
   * @returns Final operand.
   */
  private compileDeclListQuote(
    stmts: readonly Stmt[],
    category: "Decl" | "AstList",
    emitter: QuoteMirEmitter,
    span: SourceSpan,
  ): Operand {
    const declOps: Operand[] = [];
    for (const stmt of stmts) {
      if (stmt.kind === "Decl") {
        if (stmt.decl.kind === "UnquoteDecl") {
          // Declaration-list flat-splice of AstList[Decl] (§12.3).
          const splice: Operand = emitter.lowerUnquoteExpr(unwrapUnquotePayload(stmt.decl.expr));
          declOps.push(
            this.construct(
              emitter,
              QuoteCategoryCode.AstList,
              "DeclFlatSplice",
              [splice],
              stmt.span,
            ),
          );
        } else {
          declOps.push(this.compileDecl(stmt.decl, emitter));
        }
      } else if (stmt.kind === "Expr" && stmt.expr.kind === "Unquote") {
        declOps.push(
          this.construct(
            emitter,
            QuoteCategoryCode.AstList,
            "DeclFlatSplice",
            [emitter.lowerUnquoteExpr(unwrapUnquotePayload(stmt.expr.expr))],
            stmt.span,
          ),
        );
      } else {
        emitter.reportDiagnostic(
          "E0400",
          `declaration quote body contains non-declaration statement`,
          stmt.span,
        );
      }
    }
    if (category === "Decl" && declOps.length === 1) {
      return declOps[0]!;
    }
    return this.construct(emitter, QuoteCategoryCode.AstList, "Decl", declOps, span);
  }

  /**
   * Compile an expression-category quote body.
   *
   * @param stmts   - Quote body.
   * @param emitter - MIR emitter.
   * @param span    - Quote span.
   * @returns ExprHandle operand.
   */
  private compileExprQuoteBody(
    stmts: readonly Stmt[],
    emitter: QuoteMirEmitter,
    span: SourceSpan,
  ): Operand {
    if (stmts.length === 1 && stmts[0]!.kind === "Expr") {
      return this.compileExpr(stmts[0]!.expr, emitter);
    }
    const compiledStmts: Operand[] = stmts.map((s) => this.compileStmt(s, emitter));
    return this.construct(emitter, QuoteCategoryCode.Expr, "Block", compiledStmts, span);
  }

  /**
   * Compile a type-category quote body (typically a Path Expr stmt).
   *
   * @param stmts   - Quote body.
   * @param emitter - MIR emitter.
   * @param span    - Quote span.
   * @returns TypeHandle operand.
   */
  private compileTypeQuoteBody(
    stmts: readonly Stmt[],
    emitter: QuoteMirEmitter,
    span: SourceSpan,
  ): Operand {
    if (stmts.length === 1 && stmts[0]!.kind === "Expr") {
      const e: Expr = stmts[0]!.expr;
      if (e.kind === "Path") {
        return this.construct(
          emitter,
          QuoteCategoryCode.TypeNode,
          "Path",
          [this.compilePath(e.path, emitter, e.span)],
          e.span,
        );
      }
      if (e.kind === "Unquote") {
        return emitter.lowerUnquoteExpr(unwrapUnquotePayload(e.expr));
      }
    }
    emitter.reportDiagnostic("E0400", `type-position quote must be a Path or Unquote`, span);
    return emitter.constNull(emitter.handleTypeId);
  }

  /**
   * Compile a pattern-category quote body.
   *
   * @param stmts   - Quote body.
   * @param emitter - MIR emitter.
   * @param span    - Quote span.
   * @returns PatHandle operand.
   */
  private compilePatternQuoteBody(
    stmts: readonly Stmt[],
    emitter: QuoteMirEmitter,
    span: SourceSpan,
  ): Operand {
    if (stmts.length === 1 && stmts[0]!.kind === "Expr" && stmts[0]!.expr.kind === "Unquote") {
      return emitter.lowerUnquoteExpr(unwrapUnquotePayload(stmts[0]!.expr.expr));
    }
    emitter.reportDiagnostic("E0400", `pattern-position quote must unquote a Pattern handle`, span);
    return emitter.constNull(emitter.handleTypeId);
  }

  /**
   * Compile a DeclIdent-category quote body.
   *
   * @param stmts   - Quote body.
   * @param emitter - MIR emitter.
   * @param span    - Quote span.
   * @returns DeclHandle(Ident) operand.
   */
  private compileDeclIdentQuoteBody(
    stmts: readonly Stmt[],
    emitter: QuoteMirEmitter,
    span: SourceSpan,
  ): Operand {
    if (stmts.length === 1 && stmts[0]!.kind === "Expr" && stmts[0]!.expr.kind === "Unquote") {
      return emitter.lowerUnquoteExpr(unwrapUnquotePayload(stmts[0]!.expr.expr));
    }
    emitter.reportDiagnostic("E0400", `Ident-position quote must unquote an Ident handle`, span);
    return emitter.constNull(emitter.handleTypeId);
  }

  // -------------------------------------------------------------------------
  // Exhaustive Decl / Stmt / Expr / TypeNode / Pattern / DeclIdent
  // -------------------------------------------------------------------------

  /**
   * Compile a Decl to constructor MIR (children before parent).
   *
   * @param decl    - Declaration.
   * @param emitter - MIR emitter.
   * @returns DeclHandle operand.
   */
  private compileDecl(decl: Decl, emitter: QuoteMirEmitter): Operand {
    switch (decl.kind) {
      case "Module":
        return this.construct(
          emitter,
          QuoteCategoryCode.Decl,
          "Module",
          [
            this.compilePath(decl.path, emitter, decl.span),
            this.compileAttributeList(decl.attributes, emitter, decl.span),
            this.compileModifierList(decl.modifiers, emitter, decl.span),
          ],
          decl.span,
        );
      case "Import":
        return this.construct(
          emitter,
          QuoteCategoryCode.Decl,
          "Import",
          [
            this.compilePath(decl.path, emitter, decl.span),
            decl.items === null
              ? emitter.constNull(emitter.handleTypeId)
              : this.compileImportItems(decl.items, emitter, decl.span),
            this.optStr(emitter, decl.alias, emitter.voidTypeId),
            this.compileAttributeList(decl.attributes, emitter, decl.span),
            this.compileModifierList(decl.modifiers, emitter, decl.span),
          ],
          decl.span,
        );
      case "Const":
        return this.construct(
          emitter,
          QuoteCategoryCode.Decl,
          "Const",
          [
            this.compileDeclIdent(decl.name, emitter),
            this.compileTypeNode(decl.ty, emitter),
            this.compileExpr(decl.init, emitter),
            this.compileAttributeList(decl.attributes, emitter, decl.span),
            this.compileModifierList(decl.modifiers, emitter, decl.span),
          ],
          decl.span,
        );
      case "Static":
        return this.construct(
          emitter,
          QuoteCategoryCode.Decl,
          "Static",
          [
            emitter.constBool(decl.mutable),
            this.compileDeclIdent(decl.name, emitter),
            this.compileTypeNode(decl.ty, emitter),
            this.compileExpr(decl.init, emitter),
            this.compileAttributeList(decl.attributes, emitter, decl.span),
            this.compileModifierList(decl.modifiers, emitter, decl.span),
          ],
          decl.span,
        );
      case "Fun":
        return this.compileFunDecl(decl, emitter);
      case "Struct":
        return this.construct(
          emitter,
          QuoteCategoryCode.Decl,
          "Struct",
          [
            this.compileDeclIdent(decl.name, emitter),
            this.optGenericParams(decl.generics, emitter, decl.span),
            decl.tupleFields === null
              ? emitter.constNull(emitter.handleTypeId)
              : this.construct(
                  emitter,
                  QuoteCategoryCode.AstList,
                  "TypeNode",
                  decl.tupleFields.map((t) => this.compileTypeNode(t, emitter)),
                  decl.span,
                ),
            decl.fields === null
              ? emitter.constNull(emitter.handleTypeId)
              : this.construct(
                  emitter,
                  QuoteCategoryCode.AstList,
                  "StructField",
                  decl.fields.map((f) => this.compileStructField(f, emitter)),
                  decl.span,
                ),
            this.compileAttributeList(decl.attributes, emitter, decl.span),
            this.compileModifierList(decl.modifiers, emitter, decl.span),
          ],
          decl.span,
        );
      case "Enum":
        return this.construct(
          emitter,
          QuoteCategoryCode.Decl,
          "Enum",
          [
            this.compileDeclIdent(decl.name, emitter),
            this.optGenericParams(decl.generics, emitter, decl.span),
            this.construct(
              emitter,
              QuoteCategoryCode.AstList,
              "EnumVariant",
              decl.variants.map((v) => this.compileEnumVariant(v, emitter)),
              decl.span,
            ),
            this.compileAttributeList(decl.attributes, emitter, decl.span),
            this.compileModifierList(decl.modifiers, emitter, decl.span),
          ],
          decl.span,
        );
      case "Union":
        return this.construct(
          emitter,
          QuoteCategoryCode.Decl,
          "Union",
          [
            this.compileDeclIdent(decl.name, emitter),
            this.optGenericParams(decl.generics, emitter, decl.span),
            this.construct(
              emitter,
              QuoteCategoryCode.AstList,
              "UnionField",
              decl.fields.map((f) => this.compileUnionField(f, emitter)),
              decl.span,
            ),
            this.compileAttributeList(decl.attributes, emitter, decl.span),
            this.compileModifierList(decl.modifiers, emitter, decl.span),
          ],
          decl.span,
        );
      case "Interface":
        return this.construct(
          emitter,
          QuoteCategoryCode.Decl,
          "Interface",
          [
            this.compileDeclIdent(decl.name, emitter),
            this.optGenericParams(decl.generics, emitter, decl.span),
            this.compileInterfaceMembers(decl.members, emitter, decl.span),
            this.compileAttributeList(decl.attributes, emitter, decl.span),
            this.compileModifierList(decl.modifiers, emitter, decl.span),
          ],
          decl.span,
        );
      case "Conform":
        return this.construct(
          emitter,
          QuoteCategoryCode.Decl,
          "Conform",
          [
            this.compileTypeNode(decl.targetType, emitter),
            this.compileTypeNode(decl.ifaceType, emitter),
            this.compileWhereClauseList(decl.whereClauses, emitter, decl.span),
            this.compileConformMembers(decl.members, emitter, decl.span),
            this.compileAttributeList(decl.attributes, emitter, decl.span),
            this.compileModifierList(decl.modifiers, emitter, decl.span),
          ],
          decl.span,
        );
      case "Extend":
        return this.construct(
          emitter,
          QuoteCategoryCode.Decl,
          "Extend",
          [
            this.compileTypeNode(decl.targetType, emitter),
            this.compileWhereClauseList(decl.whereClauses, emitter, decl.span),
            this.compileExtendMembers(decl.members, emitter, decl.span),
            this.compileAttributeList(decl.attributes, emitter, decl.span),
            this.compileModifierList(decl.modifiers, emitter, decl.span),
          ],
          decl.span,
        );
      case "TypeAlias":
        return this.construct(
          emitter,
          QuoteCategoryCode.Decl,
          "TypeAlias",
          [
            emitter.constBool(decl.opaque),
            this.compileDeclIdent(decl.name, emitter),
            this.optGenericParams(decl.generics, emitter, decl.span),
            decl.aliased === null
              ? emitter.constNull(emitter.handleTypeId)
              : this.compileTypeNode(decl.aliased, emitter),
            this.compileAttributeList(decl.attributes, emitter, decl.span),
            this.compileModifierList(decl.modifiers, emitter, decl.span),
          ],
          decl.span,
        );
      case "Extern":
        return this.construct(
          emitter,
          QuoteCategoryCode.Decl,
          "Extern",
          [
            emitter.constStr(decl.abi),
            this.construct(
              emitter,
              QuoteCategoryCode.AstList,
              "Decl",
              decl.decls.map((d) => this.compileDecl(d, emitter)),
              decl.span,
            ),
            this.compileAttributeList(decl.attributes, emitter, decl.span),
            this.compileModifierList(decl.modifiers, emitter, decl.span),
          ],
          decl.span,
        );
      case "UsingTypeToInterface":
        return this.construct(
          emitter,
          QuoteCategoryCode.Decl,
          "UsingTypeToInterface",
          [
            this.compileTypeNode(decl.target, emitter),
            this.compileTypeNode(decl.iface, emitter),
            this.compileAttributeList(decl.attributes, emitter, decl.span),
            this.compileModifierList(decl.modifiers, emitter, decl.span),
          ],
          decl.span,
        );
      case "UsingFromExpression":
        return this.construct(
          emitter,
          QuoteCategoryCode.Decl,
          "UsingFromExpression",
          [
            this.compileExpr(decl.expr, emitter),
            this.compileAttributeList(decl.attributes, emitter, decl.span),
            this.compileModifierList(decl.modifiers, emitter, decl.span),
          ],
          decl.span,
        );
      case "UnquoteDecl":
        return this.construct(
          emitter,
          QuoteCategoryCode.AstList,
          "DeclFlatSplice",
          [emitter.lowerUnquoteExpr(unwrapUnquotePayload(decl.expr))],
          decl.span,
        );
      case "ErrorDecl":
        return this.construct(emitter, QuoteCategoryCode.Decl, "ErrorDecl", [], decl.span);
      default: {
        const _exhaustive: never = decl;
        void _exhaustive;
        return emitter.constNull(emitter.handleTypeId);
      }
    }
  }

  /**
   * Compile a FunDecl.
   *
   * @param decl    - Function declaration.
   * @param emitter - MIR emitter.
   * @returns DeclHandle operand.
   */
  private compileFunDecl(decl: Extract<Decl, { kind: "Fun" }>, emitter: QuoteMirEmitter): Operand {
    const paramOps: Operand[] = decl.params.params.map((p) =>
      this.compileParam(p, emitter, decl.span),
    );
    return this.construct(
      emitter,
      QuoteCategoryCode.Decl,
      "Fun",
      [
        this.compileDeclIdent(decl.name, emitter),
        this.optGenericParams(decl.generics, emitter, decl.span),
        this.construct(emitter, QuoteCategoryCode.AstList, "Param", paramOps, decl.params.span),
        decl.retType === null
          ? emitter.constNull(emitter.handleTypeId)
          : this.compileTypeNode(decl.retType, emitter),
        decl.givenParams === null
          ? emitter.constNull(emitter.handleTypeId)
          : this.construct(
              emitter,
              QuoteCategoryCode.AstList,
              "Param",
              decl.givenParams.params.map((p) => this.compileParam(p, emitter, decl.span)),
              decl.givenParams.span,
            ),
        this.construct(
          emitter,
          QuoteCategoryCode.AstList,
          "TypeNode",
          decl.raises.map((r) => this.compileTypeNode(r, emitter)),
          decl.span,
        ),
        this.compileWhereClauseList(decl.whereClauses, emitter, decl.span),
        decl.body === null
          ? emitter.constNull(emitter.handleTypeId)
          : this.compileFunBody(decl.body, emitter),
        this.compileAttributeList(decl.attributes, emitter, decl.span),
        this.compileModifierList(decl.modifiers, emitter, decl.span),
      ],
      decl.span,
    );
  }

  /**
   * Compile a statement (exhaustive).
   *
   * @param stmt    - Statement.
   * @param emitter - MIR emitter.
   * @returns Stmt handle operand (or list-splice marker).
   */
  private compileStmt(stmt: Stmt, emitter: QuoteMirEmitter): Operand {
    switch (stmt.kind) {
      case "Let":
      case "Var":
        return this.construct(
          emitter,
          QuoteCategoryCode.Stmt,
          stmt.kind,
          [
            this.compilePattern(stmt.pattern, emitter),
            stmt.typeAnn === null
              ? emitter.constNull(emitter.handleTypeId)
              : this.compileTypeNode(stmt.typeAnn, emitter),
            this.compileExpr(stmt.init, emitter),
            emitter.constBool(stmt.moveMode),
            this.compileAttributeList(stmt.attributes, emitter, stmt.span),
          ],
          stmt.span,
        );
      case "Defer":
      case "Expr":
        return this.construct(
          emitter,
          QuoteCategoryCode.Stmt,
          stmt.kind,
          [
            this.compileExpr(stmt.expr, emitter),
            this.compileAttributeList(stmt.attributes, emitter, stmt.span),
          ],
          stmt.span,
        );
      case "Decl":
        if (stmt.decl.kind === "UnquoteDecl") {
          return this.construct(
            emitter,
            QuoteCategoryCode.AstList,
            "StmtExprListSplice",
            [emitter.lowerUnquoteExpr(unwrapUnquotePayload(stmt.decl.expr))],
            stmt.span,
          );
        }
        return this.construct(
          emitter,
          QuoteCategoryCode.Stmt,
          "Decl",
          [this.compileDecl(stmt.decl, emitter)],
          stmt.span,
        );
      case "ErrorStmt":
        return this.construct(emitter, QuoteCategoryCode.Stmt, "ErrorStmt", [], stmt.span);
      default: {
        const _exhaustive: never = stmt;
        void _exhaustive;
        return emitter.constNull(emitter.handleTypeId);
      }
    }
  }

  /**
   * Compile an expression (exhaustive). Nested quotes recurse; immediate
   * unquotes use {@link QuoteMirEmitter.lowerUnquoteExpr}.
   *
   * @param expr    - Expression.
   * @param emitter - MIR emitter.
   * @returns ExprHandle operand.
   */
  private compileExpr(expr: Expr, emitter: QuoteMirEmitter): Operand {
    switch (expr.kind) {
      case "IntLit":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "IntLit",
          [
            emitter.constInt(expr.value, emitter.voidTypeId),
            this.optStr(emitter, expr.suffix, emitter.voidTypeId),
          ],
          expr.span,
        );
      case "FloatLit":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "FloatLit",
          [emitter.constStr(expr.value), this.optStr(emitter, expr.suffix, emitter.voidTypeId)],
          expr.span,
        );
      case "StringLit":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "StringLit",
          [emitter.constStr(expr.value)],
          expr.span,
        );
      case "ByteLit":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "ByteLit",
          [emitter.constBytes(expr.value)],
          expr.span,
        );
      case "CharLit":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "CharLit",
          [emitter.constInt(BigInt(expr.codePoint), emitter.voidTypeId)],
          expr.span,
        );
      case "BoolLit":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "BoolLit",
          [emitter.constBool(expr.value)],
          expr.span,
        );
      case "Path":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "Path",
          [this.compilePath(expr.path, emitter, expr.span)],
          expr.span,
        );
      case "Tuple":
      case "Array":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          expr.kind,
          expr.elems.map((e) => this.compileExprListElement(e, emitter)),
          expr.span,
        );
      case "Unquote":
        // Statement/expression list injection may yield AstList — validated
        // by MetaVm/re-entry; emission places the operand directly.
        return emitter.lowerUnquoteExpr(unwrapUnquotePayload(expr.expr));
      case "Quote":
        // Nested quotes: compile recursively; inner unquotes are not
        // evaluated at this outer level (Phase 4 item 10).
        return this.compileQuote(expr, "Expr", emitter);
      case "Block":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "Block",
          expr.stmts.map((s) => this.compileStmt(s, emitter)),
          expr.span,
        );
      case "Call":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "Call",
          [
            this.compileExpr(expr.callee, emitter),
            ...expr.args.map((a) => this.compileArg(a, emitter)),
          ],
          expr.span,
        );
      case "MethodCall":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "MethodCall",
          [
            this.compileExpr(expr.receiver, emitter),
            this.compileDeclIdent(expr.method, emitter),
            expr.generics === null
              ? emitter.constNull(emitter.handleTypeId)
              : this.construct(
                  emitter,
                  QuoteCategoryCode.AstList,
                  "GenericArg",
                  expr.generics.args.map((g) => this.compileGenericArg(g, emitter)),
                  expr.span,
                ),
            ...expr.args.map((a) => this.compileArg(a, emitter)),
          ],
          expr.span,
        );
      case "FieldAccess":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "FieldAccess",
          [this.compileExpr(expr.base, emitter), this.compileDeclIdent(expr.field, emitter)],
          expr.span,
        );
      case "Index":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "Index",
          [
            this.compileExpr(expr.base, emitter),
            this.compileExpr(expr.index, emitter),
            emitter.constBool(expr.failable),
          ],
          expr.span,
        );
      case "BinOp":
      case "Pipeline":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          expr.kind,
          [
            emitter.constStr(expr.kind === "BinOp" ? expr.op : "|>"),
            this.compileExpr(expr.lhs, emitter),
            this.compileExpr(expr.rhs, emitter),
          ],
          expr.span,
        );
      case "UnaryOp":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "UnaryOp",
          [emitter.constStr(expr.op), this.compileExpr(expr.operand, emitter)],
          expr.span,
        );
      case "Assign":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "Assign",
          [
            this.compileExpr(expr.target, emitter),
            emitter.constStr(expr.op),
            this.compileExpr(expr.value, emitter),
          ],
          expr.span,
        );
      case "Cast":
      case "TypeCheck":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          expr.kind,
          [
            this.compileExpr(expr.expr, emitter),
            expr.kind === "Cast"
              ? this.compileTypeNode(expr.targetType, emitter)
              : this.compileTypeNode(expr.checkType, emitter),
          ],
          expr.span,
        );
      case "Range":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "Range",
          [
            this.compileExpr(expr.start, emitter),
            this.compileExpr(expr.finish, emitter),
            emitter.constBool(expr.inclusive),
          ],
          expr.span,
        );
      case "Return":
      case "Panic":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          expr.kind,
          [
            expr.value === null
              ? emitter.constNull(emitter.handleTypeId)
              : this.compileExpr(expr.value, emitter),
          ],
          expr.span,
        );
      case "Break":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "Break",
          [
            this.optStr(emitter, expr.label, emitter.voidTypeId),
            expr.value === null
              ? emitter.constNull(emitter.handleTypeId)
              : this.compileExpr(expr.value, emitter),
          ],
          expr.span,
        );
      case "Continue":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "Continue",
          [this.optStr(emitter, expr.label, emitter.voidTypeId)],
          expr.span,
        );
      case "Raise":
      case "Try":
      case "Await":
      case "Spawn":
      case "Ref":
      case "Deref":
      case "Move":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          expr.kind,
          [
            this.compileExpr(expr.kind === "Raise" ? expr.value : expr.expr, emitter),
            ...(expr.kind === "Ref" ? [emitter.constBool(expr.mutable)] : []),
          ],
          expr.span,
        );
      case "If":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "If",
          [
            this.compileCondition(expr.condition, emitter),
            emitter.constInt(BigInt(expr.thenBody.length), emitter.voidTypeId),
            ...expr.thenBody.map((s) => this.compileStmt(s, emitter)),
            emitter.constInt(BigInt(expr.elseIfs.length), emitter.voidTypeId),
            ...expr.elseIfs.map((b) => this.compileElseIf(b, emitter)),
            emitter.constInt(BigInt(expr.elseBody?.length ?? 0), emitter.voidTypeId),
            ...(expr.elseBody ?? []).map((s) => this.compileStmt(s, emitter)),
          ],
          expr.span,
        );
      case "While":
      case "For":
      case "Loop":
      case "Match":
      case "Handle":
      case "Unsafe":
      case "AsyncBlock":
      case "With":
      case "Closure":
      case "ArrayComprehension":
      case "AnonStruct":
      case "StructExpr":
        // Structured forms: emit variant tag + recursively compiled children
        // in source order via shared field packing.
        return this.compileComplexExpr(expr, emitter);
      case "ErrorExpr":
        return this.construct(emitter, QuoteCategoryCode.Expr, "ErrorExpr", [], expr.span);
      default: {
        const _exhaustive: never = expr;
        void _exhaustive;
        return emitter.constNull(emitter.handleTypeId);
      }
    }
  }

  /**
   * Compile remaining complex expression forms with exhaustive switches.
   *
   * @param expr    - Restricted complex expression kinds.
   * @param emitter - MIR emitter.
   * @returns Operand.
   */
  private compileComplexExpr(
    expr: Extract<
      Expr,
      {
        kind:
          | "While"
          | "For"
          | "Loop"
          | "Match"
          | "Handle"
          | "Unsafe"
          | "AsyncBlock"
          | "With"
          | "Closure"
          | "ArrayComprehension"
          | "AnonStruct"
          | "StructExpr";
      }
    >,
    emitter: QuoteMirEmitter,
  ): Operand {
    switch (expr.kind) {
      case "While":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "While",
          [
            this.optStr(emitter, expr.label, emitter.voidTypeId),
            this.compileCondition(expr.condition, emitter),
            ...expr.body.map((s) => this.compileStmt(s, emitter)),
            ...(expr.elseBody ?? []).map((s) => this.compileStmt(s, emitter)),
          ],
          expr.span,
        );
      case "For":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "For",
          [
            this.optStr(emitter, expr.label, emitter.voidTypeId),
            emitter.constStr(expr.iterMode),
            this.compilePattern(expr.pattern, emitter),
            this.compileExpr(expr.iterable, emitter),
            ...expr.body.map((s) => this.compileStmt(s, emitter)),
            ...(expr.elseBody ?? []).map((s) => this.compileStmt(s, emitter)),
          ],
          expr.span,
        );
      case "Loop":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "Loop",
          [
            this.optStr(emitter, expr.label, emitter.voidTypeId),
            ...expr.body.map((s) => this.compileStmt(s, emitter)),
          ],
          expr.span,
        );
      case "Match":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "Match",
          [
            this.compileExpr(expr.scrutinee, emitter),
            ...expr.cases.map((c) => this.compileMatchCase(c, emitter)),
            ...(expr.elseBody ?? []).map((s) => this.compileStmt(s, emitter)),
          ],
          expr.span,
        );
      case "Handle":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "Handle",
          [
            this.compileExpr(expr.expr, emitter),
            ...expr.cases.map((c) => this.compileMatchCase(c, emitter)),
          ],
          expr.span,
        );
      case "Unsafe":
      case "AsyncBlock":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          expr.kind,
          [
            ...(expr.kind === "AsyncBlock" ? [emitter.constBool(expr.moveCapture)] : []),
            ...expr.body.map((s) => this.compileStmt(s, emitter)),
          ],
          expr.span,
        );
      case "With":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "With",
          [
            ...expr.exprs.map((e) => this.compileExpr(e, emitter)),
            ...expr.body.map((s) => this.compileStmt(s, emitter)),
          ],
          expr.span,
        );
      case "Closure":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "Closure",
          [
            emitter.constBool(expr.moveCapture),
            ...expr.params.params.map((p) => this.compileParam(p, emitter, expr.span)),
            expr.retType === null
              ? emitter.constNull(emitter.handleTypeId)
              : this.compileTypeNode(expr.retType, emitter),
            expr.body.kind === "Expr"
              ? this.compileExpr(expr.body.expr, emitter)
              : this.construct(
                  emitter,
                  QuoteCategoryCode.Expr,
                  "Block",
                  expr.body.stmts.map((s) => this.compileStmt(s, emitter)),
                  expr.body.span,
                ),
          ],
          expr.span,
        );
      case "ArrayComprehension":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          "ArrayComprehension",
          [
            this.compileExpr(expr.body, emitter),
            emitter.constStr(expr.iterMode),
            this.compilePattern(expr.pattern, emitter),
            this.compileExpr(expr.iterable, emitter),
          ],
          expr.span,
        );
      case "AnonStruct":
      case "StructExpr":
        return this.construct(
          emitter,
          QuoteCategoryCode.Expr,
          expr.kind,
          [
            ...(expr.kind === "StructExpr"
              ? [this.compilePath(expr.path, emitter, expr.span)]
              : []),
            ...expr.fields.map((f) => this.compileFieldInit(f, emitter)),
          ],
          expr.span,
        );
      default: {
        const _exhaustive: never = expr;
        void _exhaustive;
        return emitter.constNull(emitter.handleTypeId);
      }
    }
  }

  /**
   * Compile a list element that may be an Unquote injecting AstList/Array
   * (Spec §11.6 / Phase 4 item 9).
   *
   * @param expr    - Element expression.
   * @param emitter - MIR emitter.
   * @returns Operand (possibly a list-splice marker construct).
   */
  private compileExprListElement(expr: Expr, emitter: QuoteMirEmitter): Operand {
    if (expr.kind === "Unquote") {
      return this.construct(
        emitter,
        QuoteCategoryCode.AstList,
        "StmtExprListSplice",
        [emitter.lowerUnquoteExpr(unwrapUnquotePayload(expr.expr))],
        expr.span,
      );
    }
    return this.compileExpr(expr, emitter);
  }

  /**
   * Compile a TypeNode (exhaustive).
   *
   * @param ty      - Type node.
   * @param emitter - MIR emitter.
   * @returns TypeHandle operand.
   */
  private compileTypeNode(ty: TypeNode, emitter: QuoteMirEmitter): Operand {
    switch (ty.kind) {
      case "Path":
        return this.construct(
          emitter,
          QuoteCategoryCode.TypeNode,
          "Path",
          [this.compilePath(ty.path, emitter, ty.span)],
          ty.span,
        );
      case "Ref":
        return this.construct(
          emitter,
          QuoteCategoryCode.TypeNode,
          "Ref",
          [this.compileTypeNode(ty.inner, emitter), emitter.constBool(ty.mutable)],
          ty.span,
        );
      case "Ptr":
        return this.construct(
          emitter,
          QuoteCategoryCode.TypeNode,
          "Ptr",
          [this.compileTypeNode(ty.inner, emitter)],
          ty.span,
        );
      case "Tuple":
        return this.construct(
          emitter,
          QuoteCategoryCode.TypeNode,
          "Tuple",
          ty.elems.map((e) => this.compileTypeNode(e, emitter)),
          ty.span,
        );
      case "Array":
        return this.construct(
          emitter,
          QuoteCategoryCode.TypeNode,
          "Array",
          [this.compileTypeNode(ty.elem, emitter), this.compileExpr(ty.length, emitter)],
          ty.span,
        );
      case "Fn":
        return this.construct(
          emitter,
          QuoteCategoryCode.TypeNode,
          "Fn",
          [
            emitter.constInt(BigInt(ty.params.length), emitter.voidTypeId),
            emitter.constInt(BigInt(ty.raises.length), emitter.voidTypeId),
            ...ty.params.map((p) => this.compileTypeNode(p, emitter)),
            this.compileTypeNode(ty.ret, emitter),
            ...ty.raises.map((r) => this.compileTypeNode(r, emitter)),
          ],
          ty.span,
        );
      case "Sum":
      case "Intersection":
        return this.construct(
          emitter,
          QuoteCategoryCode.TypeNode,
          ty.kind,
          ty.arms.map((a) => this.compileTypeNode(a, emitter)),
          ty.span,
        );
      case "Any":
        return this.construct(
          emitter,
          QuoteCategoryCode.TypeNode,
          "Any",
          [this.compileTypeNode(ty.inner, emitter)],
          ty.span,
        );
      case "StructRecord":
        return this.construct(
          emitter,
          QuoteCategoryCode.TypeNode,
          "StructRecord",
          [
            emitter.constBool(ty.open),
            ...ty.fields.map((f) =>
              this.construct(
                emitter,
                QuoteCategoryCode.StructField,
                "Field",
                [this.compileDeclIdent(f.name, emitter), this.compileTypeNode(f.ty, emitter)],
                f.ty.span,
              ),
            ),
          ],
          ty.span,
        );
      case "Infer":
        return this.construct(emitter, QuoteCategoryCode.TypeNode, "Infer", [], ty.span);
      case "Unquote": {
        // Phase 4 item 9 / §4: type-position unquote evaluates to a TypeHandle
        // and is inserted directly into the parent constructor — never leave a
        // residual TypeNode.Unquote in the constructed AST (that would force
        // signature_of to re-run ctfe_eval via E0402 deferral).
        const spliced: Operand = emitter.lowerUnquoteExpr(unwrapUnquotePayload(ty.expr));
        if (ty.generics.length === 0) {
          return spliced;
        }
        // `#{Trait}[#{T}]`: apply generic args onto the spliced path type by
        // constructing a Path TypeNode whose segment generics come from the
        // unquote's trailing GenericArgs (parser EBNF PrimaryType).
        return this.construct(
          emitter,
          QuoteCategoryCode.TypeNode,
          "PathWithTrailingGenerics",
          [
            spliced,
            emitter.constInt(BigInt(ty.generics.length), emitter.voidTypeId),
            ...ty.generics.map((g) => this.compileGenericArg(g, emitter)),
          ],
          ty.span,
        );
      }
      case "Where":
        return this.construct(
          emitter,
          QuoteCategoryCode.TypeNode,
          "Where",
          [
            this.compileTypeNode(ty.base, emitter),
            // Encode the clauses so a quoted
            // `any I where ...` round-trips with its bounds (previously
            // only the base was compiled, silently dropping the bounds).
            this.compileWhereClauseList(ty.clauses, emitter, ty.span),
          ],
          ty.span,
        );
      case "ErrorType":
        return this.construct(emitter, QuoteCategoryCode.TypeNode, "ErrorType", [], ty.span);
      default: {
        const _exhaustive: never = ty;
        void _exhaustive;
        return emitter.constNull(emitter.handleTypeId);
      }
    }
  }

  /**
   * Compile a Pattern (exhaustive).
   *
   * @param pat     - Pattern.
   * @param emitter - MIR emitter.
   * @returns PatHandle operand.
   */
  private compilePattern(pat: Pattern, emitter: QuoteMirEmitter): Operand {
    switch (pat.kind) {
      case "Wildcard":
        return this.construct(emitter, QuoteCategoryCode.Pattern, "Wildcard", [], pat.span);
      case "Ident":
        return this.construct(
          emitter,
          QuoteCategoryCode.Pattern,
          "Ident",
          [
            emitter.constStr(pat.name),
            emitter.constBool(pat.mutable),
            emitter.constBool(pat.byRef),
            emitter.constBool(pat.byMove),
          ],
          pat.span,
        );
      case "Literal":
        return this.construct(
          emitter,
          QuoteCategoryCode.Pattern,
          "Literal",
          [this.compileExpr(pat.value, emitter)],
          pat.span,
        );
      case "Range":
        return this.construct(
          emitter,
          QuoteCategoryCode.Pattern,
          "Range",
          [
            this.compileExpr(pat.start, emitter),
            this.compileExpr(pat.finish, emitter),
            emitter.constBool(pat.inclusive),
          ],
          pat.span,
        );
      case "Tuple":
        return this.construct(
          emitter,
          QuoteCategoryCode.Pattern,
          "Tuple",
          pat.elems.map((p) => this.compilePattern(p, emitter)),
          pat.span,
        );
      case "Struct":
        return this.construct(
          emitter,
          QuoteCategoryCode.Pattern,
          "Struct",
          [
            pat.path === null
              ? emitter.constNull(emitter.handleTypeId)
              : this.compilePath(pat.path, emitter, pat.span),
            emitter.constBool(pat.rest),
            ...pat.fields.map((f) => this.compilePatField(f, emitter)),
          ],
          pat.span,
        );
      case "Enum":
        return this.construct(
          emitter,
          QuoteCategoryCode.Pattern,
          "Enum",
          [
            this.compilePath(pat.path, emitter, pat.span),
            ...pat.payload.map((p) => this.compilePattern(p, emitter)),
          ],
          pat.span,
        );
      case "Unquote":
        return emitter.lowerUnquoteExpr(unwrapUnquotePayload(pat.expr));
      case "ErrorPattern":
        return this.construct(emitter, QuoteCategoryCode.Pattern, "ErrorPattern", [], pat.span);
      default: {
        const _exhaustive: never = pat;
        void _exhaustive;
        return emitter.constNull(emitter.handleTypeId);
      }
    }
  }

  /**
   * Compile a DeclIdent (exhaustive).
   *
   * @param ident   - Declaration identifier.
   * @param emitter - MIR emitter.
   * @returns DeclHandle(Ident) or unquote operand.
   */
  private compileDeclIdent(ident: DeclIdent, emitter: QuoteMirEmitter): Operand {
    switch (ident.kind) {
      case "Name":
        return this.construct(
          emitter,
          QuoteCategoryCode.DeclIdent,
          "Name",
          [
            emitter.constStr(ident.name),
            emitter.constInt(BigInt(ident.hygieneId ?? 0), emitter.voidTypeId),
            ident.originModuleId === undefined
              ? emitter.constNull(emitter.voidTypeId)
              : emitter.constInt(BigInt(ident.originModuleId), emitter.voidTypeId),
          ],
          ident.span,
        );
      case "Unquote":
        return emitter.lowerUnquoteExpr(unwrapUnquotePayload(ident.expr));
      default: {
        const _exhaustive: never = ident;
        void _exhaustive;
        return emitter.constNull(emitter.handleTypeId);
      }
    }
  }

  // -------------------------------------------------------------------------
  // Nested helpers
  // -------------------------------------------------------------------------

  /** Compile a Path into a Path helper construct. */
  private compilePath(
    path: import("../phase3_parser/AstNodes").Path,
    emitter: QuoteMirEmitter,
    span: SourceSpan,
  ): Operand {
    // Phase 6 item 4: every identifier-bearing path segment constructed by
    // quote MIR is tagged with the active hygiene + origin module so free
    // names in the expanded fragment resolve in the defining package.
    return this.construct(
      emitter,
      QuoteCategoryCode.Path,
      "Path",
      path.segments.map((seg) =>
        this.construct(
          emitter,
          QuoteCategoryCode.PathSegment,
          "Seg",
          [
            emitter.constStr(seg.name),
            emitter.constInt(
              BigInt(
                seg.hygieneId ??
                  (this.expansionHygieneId !== UNTAGGED_HYGIENE_ID
                    ? Number(this.expansionHygieneId)
                    : 0),
              ),
              emitter.voidTypeId,
            ),
            this.expansionOriginModuleId !== null || seg.originModuleId !== undefined
              ? emitter.constInt(
                  BigInt(seg.originModuleId ?? this.expansionOriginModuleId ?? 0),
                  emitter.voidTypeId,
                )
              : emitter.constNull(emitter.voidTypeId),
            ...seg.generics.map((g) => this.compileGenericArg(g, emitter)),
          ],
          seg.span,
        ),
      ),
      span,
    );
  }

  /** Compile a GenericArg. */
  private compileGenericArg(g: GenericArg, emitter: QuoteMirEmitter): Operand {
    if (g.kind === "Type") {
      return this.construct(
        emitter,
        QuoteCategoryCode.GenericArg,
        "Type",
        [this.compileTypeNode(g.ty, emitter)],
        g.span,
      );
    }
    return this.construct(
      emitter,
      QuoteCategoryCode.GenericArg,
      "Expr",
      [this.compileExpr(g.expr, emitter)],
      g.span,
    );
  }

  /** Compile a Param. */
  private compileParam(p: Param, emitter: QuoteMirEmitter, span: SourceSpan): Operand {
    if (p.kind === "Regular") {
      return this.construct(
        emitter,
        QuoteCategoryCode.Param,
        "Regular",
        [
          emitter.constBool(p.const),
          this.compileDeclIdent(p.name, emitter),
          this.compileTypeNode(p.ty, emitter),
          p.default === null
            ? emitter.constNull(emitter.handleTypeId)
            : this.compileExpr(p.default, emitter),
        ],
        p.span,
      );
    }
    if (p.kind === "TypeParam") {
      return this.construct(
        emitter,
        QuoteCategoryCode.Param,
        "TypeParam",
        [this.compileDeclIdent(p.name, emitter)],
        p.span,
      );
    }
    return this.construct(emitter, QuoteCategoryCode.Param, "Variadic", [], p.span ?? span);
  }

  /** Compile an Arg. */
  private compileArg(a: Arg, emitter: QuoteMirEmitter): Operand {
    return this.construct(
      emitter,
      QuoteCategoryCode.Arg,
      "Arg",
      [
        a.name === null
          ? emitter.constNull(emitter.handleTypeId)
          : this.compileDeclIdent(a.name, emitter),
        this.compileExpr(a.expr, emitter),
      ],
      a.span,
    );
  }

  /** Compile a FieldInit. */
  private compileFieldInit(f: FieldInit, emitter: QuoteMirEmitter): Operand {
    return this.construct(
      emitter,
      QuoteCategoryCode.FieldInit,
      "FieldInit",
      [
        this.compileDeclIdent(f.name, emitter),
        f.value === null
          ? emitter.constNull(emitter.handleTypeId)
          : this.compileExpr(f.value, emitter),
      ],
      f.span,
    );
  }

  /** Compile a PatField. */
  private compilePatField(f: PatField, emitter: QuoteMirEmitter): Operand {
    return this.construct(
      emitter,
      QuoteCategoryCode.PatField,
      "PatField",
      [
        this.compileDeclIdent(f.name, emitter),
        f.pattern === null
          ? emitter.constNull(emitter.handleTypeId)
          : this.compilePattern(f.pattern, emitter),
      ],
      f.span,
    );
  }

  /** Compile a Condition. */
  private compileCondition(c: Condition, emitter: QuoteMirEmitter): Operand {
    if (c.kind === "Expr") {
      return this.construct(
        emitter,
        QuoteCategoryCode.Condition,
        "Expr",
        [this.compileExpr(c.expr, emitter)],
        c.span,
      );
    }
    return this.construct(
      emitter,
      QuoteCategoryCode.Condition,
      "Let",
      [
        emitter.constBool(c.mutable),
        emitter.constBool(c.moveMode),
        this.compilePattern(c.pattern, emitter),
        c.typeAnn === null
          ? emitter.constNull(emitter.handleTypeId)
          : this.compileTypeNode(c.typeAnn, emitter),
        this.compileExpr(c.init, emitter),
      ],
      c.span,
    );
  }

  /** Compile a MatchCase. */
  private compileMatchCase(c: MatchCase, emitter: QuoteMirEmitter): Operand {
    return this.construct(
      emitter,
      QuoteCategoryCode.MatchCase,
      "Case",
      [
        this.compilePattern(c.pattern, emitter),
        c.guard === null
          ? emitter.constNull(emitter.handleTypeId)
          : this.compileExpr(c.guard, emitter),
        ...c.body.map((s) => this.compileStmt(s, emitter)),
      ],
      c.span,
    );
  }

  /** Compile an ElseIf. */
  private compileElseIf(b: ElseIf, emitter: QuoteMirEmitter): Operand {
    return this.construct(
      emitter,
      QuoteCategoryCode.Condition,
      "ElseIf",
      [
        this.compileCondition(b.condition, emitter),
        ...b.thenBody.map((s) => this.compileStmt(s, emitter)),
      ],
      b.span,
    );
  }

  /** Compile FunBody. */
  private compileFunBody(body: FunBody, emitter: QuoteMirEmitter): Operand {
    if (body.kind === "Expr") {
      return this.construct(
        emitter,
        QuoteCategoryCode.FunBody,
        "Expr",
        [this.compileExpr(body.expr, emitter)],
        body.span,
      );
    }
    return this.construct(
      emitter,
      QuoteCategoryCode.FunBody,
      "Block",
      body.stmts.map((s) => this.compileStmt(s, emitter)),
      body.span,
    );
  }

  /** Compile attribute list as AstList helper. */
  private compileAttributeList(
    attrs: readonly Attribute[],
    emitter: QuoteMirEmitter,
    span: SourceSpan,
  ): Operand {
    return this.construct(
      emitter,
      QuoteCategoryCode.AstList,
      "Attribute",
      attrs.map((a) =>
        this.construct(
          emitter,
          QuoteCategoryCode.Attribute,
          "Attr",
          [emitter.constStr(a.name), ...a.args.map((arg) => this.compileExpr(arg, emitter))],
          a.span,
        ),
      ),
      span,
    );
  }

  /** Compile modifier list. */
  private compileModifierList(
    mods: readonly DeclModifier[],
    emitter: QuoteMirEmitter,
    span: SourceSpan,
  ): Operand {
    return this.construct(
      emitter,
      QuoteCategoryCode.AstList,
      "DeclModifier",
      mods.map((m) => {
        if (m.kind === "Visibility") {
          return this.construct(
            emitter,
            QuoteCategoryCode.DeclModifier,
            "Visibility",
            [
              emitter.constStr(m.visibility.kind),
              this.optStr(emitter, m.visibility.scope, emitter.voidTypeId),
            ],
            m.span,
          );
        }
        return this.construct(emitter, QuoteCategoryCode.DeclModifier, m.kind, [], m.span);
      }),
      span,
    );
  }

  /** Optional GenericParams. */
  private optGenericParams(
    generics: GenericParams | null,
    emitter: QuoteMirEmitter,
    span: SourceSpan,
  ): Operand {
    if (generics === null) {
      return emitter.constNull(emitter.handleTypeId);
    }
    return this.construct(
      emitter,
      QuoteCategoryCode.AstList,
      "GenericParam",
      generics.params.map((p: GenericParam) => {
        if (p.kind === "Type") {
          return this.construct(
            emitter,
            QuoteCategoryCode.DeclIdent,
            "GenericTypeParam",
            [
              this.compileDeclIdent(p.name, emitter),
              emitter.constInt(BigInt(p.hktArity), emitter.voidTypeId),
            ],
            p.span,
          );
        }
        return this.construct(
          emitter,
          QuoteCategoryCode.DeclIdent,
          "GenericConstParam",
          [this.compileDeclIdent(p.name, emitter), this.compileTypeNode(p.ty, emitter)],
          p.span,
        );
      }),
      span,
    );
  }

  /** Compile a WhereClause list. */
  private compileWhereClauseList(
    clauses: readonly WhereClause[],
    emitter: QuoteMirEmitter,
    span: SourceSpan,
  ): Operand {
    return this.construct(
      emitter,
      QuoteCategoryCode.AstList,
      "WhereClause",
      clauses.map((c) => this.compileWhereClause(c, emitter)),
      span,
    );
  }

  /** Compile one WhereClause. */
  private compileWhereClause(clause: WhereClause, emitter: QuoteMirEmitter): Operand {
    switch (clause.kind) {
      case "Bound":
      case "Equality":
        return this.construct(
          emitter,
          QuoteCategoryCode.WhereClause,
          clause.kind,
          [this.compileTypeNode(clause.lhs, emitter), this.compileTypeNode(clause.rhs, emitter)],
          clause.span,
        );
      case "ReturnDepends":
        return this.construct(
          emitter,
          QuoteCategoryCode.WhereClause,
          "ReturnDepends",
          clause.names.map((n) => this.compileDeclIdent(n, emitter)),
          clause.span,
        );
      case "Expr":
        return this.construct(
          emitter,
          QuoteCategoryCode.WhereClause,
          "Expr",
          [this.compileExpr(clause.expr, emitter)],
          clause.span,
        );
      default: {
        const _exhaustive: never = clause;
        void _exhaustive;
        return emitter.constNull(emitter.handleTypeId);
      }
    }
  }

  /** Compile selective import items. */
  private compileImportItems(
    items: readonly ImportItem[],
    emitter: QuoteMirEmitter,
    span: SourceSpan,
  ): Operand {
    return this.construct(
      emitter,
      QuoteCategoryCode.AstList,
      "ImportItem",
      items.map((item) =>
        this.construct(
          emitter,
          QuoteCategoryCode.DeclIdent,
          "ImportItem",
          [emitter.constStr(item.name), this.optStr(emitter, item.alias, emitter.voidTypeId)],
          item.span,
        ),
      ),
      span,
    );
  }

  /** Compile a StructField. */
  private compileStructField(field: StructField, emitter: QuoteMirEmitter): Operand {
    return this.construct(
      emitter,
      QuoteCategoryCode.StructField,
      "Field",
      [
        this.compileAttributeList(field.attributes, emitter, field.span),
        field.visibility === null
          ? emitter.constNull(emitter.handleTypeId)
          : this.construct(
              emitter,
              QuoteCategoryCode.DeclModifier,
              "Visibility",
              [
                emitter.constStr(field.visibility.kind),
                this.optStr(emitter, field.visibility.scope, emitter.voidTypeId),
              ],
              field.visibility.span,
            ),
        this.compileDeclIdent(field.name, emitter),
        this.compileTypeNode(field.ty, emitter),
        field.default === null
          ? emitter.constNull(emitter.handleTypeId)
          : this.compileExpr(field.default, emitter),
      ],
      field.span,
    );
  }

  /** Compile a UnionField. */
  private compileUnionField(field: UnionField, emitter: QuoteMirEmitter): Operand {
    return this.construct(
      emitter,
      QuoteCategoryCode.StructField,
      "UnionField",
      [
        this.compileAttributeList(field.attributes, emitter, field.span),
        this.compileDeclIdent(field.name, emitter),
        this.compileTypeNode(field.ty, emitter),
      ],
      field.span,
    );
  }

  /** Compile an EnumVariant. */
  private compileEnumVariant(variant: EnumVariant, emitter: QuoteMirEmitter): Operand {
    return this.construct(
      emitter,
      QuoteCategoryCode.EnumVariant,
      "Variant",
      [
        this.compileAttributeList(variant.attributes, emitter, variant.span),
        this.compileDeclIdent(variant.name, emitter),
        variant.payload === null
          ? emitter.constNull(emitter.handleTypeId)
          : this.compileEnumVariantPayload(variant.payload, emitter),
      ],
      variant.span,
    );
  }

  /** Compile an EnumVariantPayload. */
  private compileEnumVariantPayload(
    payload: EnumVariantPayload,
    emitter: QuoteMirEmitter,
  ): Operand {
    if (payload.kind === "Tuple") {
      return this.construct(
        emitter,
        QuoteCategoryCode.EnumVariant,
        "TuplePayload",
        payload.types.map((t) => this.compileTypeNode(t, emitter)),
        payload.span,
      );
    }
    return this.construct(
      emitter,
      QuoteCategoryCode.EnumVariant,
      "StructPayload",
      payload.fields.map((f) =>
        this.construct(
          emitter,
          QuoteCategoryCode.StructField,
          "Field",
          [this.compileDeclIdent(f.name, emitter), this.compileTypeNode(f.ty, emitter)],
          f.ty.span,
        ),
      ),
      payload.span,
    );
  }

  /** Compile interface members. */
  private compileInterfaceMembers(
    members: readonly InterfaceMember[],
    emitter: QuoteMirEmitter,
    span: SourceSpan,
  ): Operand {
    const ops: Operand[] = [];
    for (const m of members) {
      if (m.kind === "Fun" || m.kind === "TypeAlias" || m.kind === "ErrorDecl") {
        ops.push(this.compileDecl(m, emitter));
      } else if (m.kind === "AssociatedType") {
        ops.push(
          this.construct(
            emitter,
            QuoteCategoryCode.Decl,
            "AssociatedType",
            [
              this.compileDeclIdent(m.name, emitter),
              this.optGenericParams(m.generics, emitter, m.span),
              this.compileWhereClauseList(m.whereClauses, emitter, m.span),
              this.compileAttributeList(m.attributes, emitter, m.span),
              this.compileModifierList(m.modifiers, emitter, m.span),
            ],
            m.span,
          ),
        );
      } else if (m.kind === "InterfaceConst") {
        ops.push(
          this.construct(
            emitter,
            QuoteCategoryCode.Decl,
            "InterfaceConst",
            [
              this.compileDeclIdent(m.name, emitter),
              this.compileTypeNode(m.ty, emitter),
              m.init === null
                ? emitter.constNull(emitter.handleTypeId)
                : this.compileExpr(m.init, emitter),
              this.compileAttributeList(m.attributes, emitter, m.span),
              this.compileModifierList(m.modifiers, emitter, m.span),
            ],
            m.span,
          ),
        );
      } else {
        const _exhaustive: never = m;
        void _exhaustive;
      }
    }
    return this.construct(emitter, QuoteCategoryCode.AstList, "InterfaceMember", ops, span);
  }

  /** Conform members as AstList of Decl handles. */
  private compileConformMembers(
    members: readonly ConformMember[],
    emitter: QuoteMirEmitter,
    span: SourceSpan,
  ): Operand {
    const ops: Operand[] = [];
    for (const m of members) {
      if (
        m.kind === "Fun" ||
        m.kind === "TypeAlias" ||
        m.kind === "Const" ||
        m.kind === "ErrorDecl"
      ) {
        ops.push(this.compileDecl(m, emitter));
      } else if (m.kind === "Delegate") {
        ops.push(this.compileDelegate(m, emitter));
      } else {
        const _exhaustive: never = m;
        void _exhaustive;
      }
    }
    return this.construct(emitter, QuoteCategoryCode.AstList, "ConformMember", ops, span);
  }

  /** Extend members as AstList. */
  private compileExtendMembers(
    members: readonly ExtendMember[],
    emitter: QuoteMirEmitter,
    span: SourceSpan,
  ): Operand {
    const ops: Operand[] = [];
    for (const m of members) {
      if (
        m.kind === "Fun" ||
        m.kind === "TypeAlias" ||
        m.kind === "Struct" ||
        m.kind === "Enum" ||
        m.kind === "Union" ||
        m.kind === "ErrorDecl"
      ) {
        ops.push(this.compileDecl(m, emitter));
      } else if (m.kind === "Delegate") {
        ops.push(this.compileDelegate(m, emitter));
      } else {
        const _exhaustive: never = m;
        void _exhaustive;
      }
    }
    return this.construct(emitter, QuoteCategoryCode.AstList, "ExtendMember", ops, span);
  }

  /** Compile a DelegateDecl. */
  private compileDelegate(
    decl: Extract<ConformMember, { kind: "Delegate" }>,
    emitter: QuoteMirEmitter,
  ): Operand {
    return this.construct(
      emitter,
      QuoteCategoryCode.Decl,
      "Delegate",
      [
        ...decl.targets.map((t) => this.compileDeclIdent(t, emitter)),
        this.compileDeclIdent(decl.toField, emitter),
        this.compileAttributeList(decl.attributes, emitter, decl.span),
        this.compileModifierList(decl.modifiers, emitter, decl.span),
      ],
      decl.span,
    );
  }

  /**
   * Emit one arena-construct Call and return a Use of its destination.
   *
   * @param emitter  - MIR emitter.
   * @param category - Category code.
   * @param variant  - Variant kind string.
   * @param fields   - Field operands (children already compiled).
   * @param span     - Node span.
   * @returns Handle operand.
   */
  private construct(
    emitter: QuoteMirEmitter,
    category: QuoteCategoryCodeValue,
    variant: string,
    fields: readonly Operand[],
    span: SourceSpan,
  ): Operand {
    const dest: LocalId = emitter.allocTemp(emitter.handleTypeId);
    emitter.emitArenaConstruct(category, variant, fields, dest, span);
    return { kind: "Use", place: { local: dest, projections: [] } };
  }

  /**
   * Optional string as present-flag + Str / Null.
   *
   * @param emitter - MIR emitter.
   * @param value   - String or null.
   * @param typeId  - Type for null.
   * @returns Operand.
   */
  private optStr(emitter: QuoteMirEmitter, value: string | null, typeId: TypeId): Operand {
    if (value === null) {
      return emitter.constNull(typeId);
    }
    return emitter.constStr(value);
  }
}

/**
 * Deep unquote presence check used by expansion safeguards.
 *
 * Nested `Quote` nodes are not scanned: their inner unquotes belong to the
 * nested quote compilation (Phase 4 item 10).
 *
 * @param expr - Expression.
 * @returns True when an Unquote is reachable outside nested quotes.
 */
function exprDeepContainsUnquote(expr: Expr): boolean {
  switch (expr.kind) {
    case "Unquote":
      return true;
    case "Quote":
    case "IntLit":
    case "FloatLit":
    case "StringLit":
    case "ByteLit":
    case "CharLit":
    case "BoolLit":
    case "Path":
    case "Break":
    case "Continue":
    case "ErrorExpr":
      return false;
    case "Call":
      return (
        exprDeepContainsUnquote(expr.callee) ||
        expr.args.some((a) => exprDeepContainsUnquote(a.expr))
      );
    case "MethodCall":
      return (
        exprDeepContainsUnquote(expr.receiver) ||
        expr.args.some((a) => exprDeepContainsUnquote(a.expr))
      );
    case "Block":
      return expr.stmts.some(stmtContainsUnquote);
    case "Unsafe":
      return expr.body.some(stmtContainsUnquote);
    case "BinOp":
    case "Pipeline":
      return exprDeepContainsUnquote(expr.lhs) || exprDeepContainsUnquote(expr.rhs);
    case "Assign":
      return exprDeepContainsUnquote(expr.target) || exprDeepContainsUnquote(expr.value);
    case "UnaryOp":
      return exprDeepContainsUnquote(expr.operand);
    case "Tuple":
    case "Array":
      return expr.elems.some(exprDeepContainsUnquote);
    case "FieldAccess":
      return exprDeepContainsUnquote(expr.base);
    case "Index":
      return exprDeepContainsUnquote(expr.base) || exprDeepContainsUnquote(expr.index);
    case "Cast":
    case "TypeCheck":
    case "Deref":
    case "Move":
    case "Try":
    case "Await":
    case "Spawn":
    case "Ref":
      return exprDeepContainsUnquote(expr.expr);
    case "Raise":
      return exprDeepContainsUnquote(expr.value);
    case "Range":
      return exprDeepContainsUnquote(expr.start) || exprDeepContainsUnquote(expr.finish);
    case "If":
      return (
        conditionContainsUnquote(expr.condition) ||
        expr.thenBody.some(stmtContainsUnquote) ||
        expr.elseIfs.some(
          (b) => conditionContainsUnquote(b.condition) || b.thenBody.some(stmtContainsUnquote),
        ) ||
        (expr.elseBody ?? []).some(stmtContainsUnquote)
      );
    case "Match":
      return (
        exprDeepContainsUnquote(expr.scrutinee) ||
        expr.cases.some(matchCaseContainsUnquote) ||
        (expr.elseBody ?? []).some(stmtContainsUnquote)
      );
    case "Handle":
      return exprDeepContainsUnquote(expr.expr) || expr.cases.some(matchCaseContainsUnquote);
    case "While":
      return (
        conditionContainsUnquote(expr.condition) ||
        expr.body.some(stmtContainsUnquote) ||
        (expr.elseBody ?? []).some(stmtContainsUnquote)
      );
    case "For":
      return (
        exprDeepContainsUnquote(expr.iterable) ||
        expr.body.some(stmtContainsUnquote) ||
        (expr.elseBody ?? []).some(stmtContainsUnquote)
      );
    case "Loop":
      return expr.body.some(stmtContainsUnquote);
    case "Return":
    case "Panic":
      return expr.value !== null && exprDeepContainsUnquote(expr.value);
    case "ArrayComprehension":
      return exprDeepContainsUnquote(expr.body) || exprDeepContainsUnquote(expr.iterable);
    case "AnonStruct":
    case "StructExpr":
      return expr.fields.some((f) => f.value !== null && exprDeepContainsUnquote(f.value));
    case "Closure":
      return expr.body.kind === "Expr"
        ? exprDeepContainsUnquote(expr.body.expr)
        : expr.body.stmts.some(stmtContainsUnquote);
    case "AsyncBlock":
      return expr.body.some(stmtContainsUnquote);
    case "With":
      return expr.exprs.some(exprDeepContainsUnquote) || expr.body.some(stmtContainsUnquote);
    default: {
      const _exhaustive: never = expr;
      void _exhaustive;
      return false;
    }
  }
}

/** Whether a statement transitively contains an Unquote. */
function stmtContainsUnquote(stmt: Stmt): boolean {
  if (stmt.kind === "Expr" || stmt.kind === "Defer") {
    return exprDeepContainsUnquote(stmt.expr);
  }
  if (stmt.kind === "Let" || stmt.kind === "Var") {
    return exprDeepContainsUnquote(stmt.init);
  }
  if (stmt.kind === "Decl" && stmt.decl.kind === "UnquoteDecl") {
    return true;
  }
  return false;
}

/** Whether a Condition transitively contains an Unquote. */
function conditionContainsUnquote(cond: Condition): boolean {
  if (cond.kind === "Expr") {
    return exprDeepContainsUnquote(cond.expr);
  }
  return exprDeepContainsUnquote(cond.init);
}

/** Whether a MatchCase transitively contains an Unquote. */
function matchCaseContainsUnquote(c: MatchCase): boolean {
  return (c.guard !== null && exprDeepContainsUnquote(c.guard)) || c.body.some(stmtContainsUnquote);
}

export { AST_ARENA_CONSTRUCT_DEFID };
