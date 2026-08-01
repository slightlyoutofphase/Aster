/**
 * @file AstNodes.ts
 * @module asterc.phase3_parser.ast_nodes
 *
 * The complete discriminated-union AST for every grammar production in §18
 * of the Aster Language Specification, per Master Plan §9.1.
 *
 * Every node carries a `span: SourceSpan`. Every interface is `readonly` to
 * satisfy the §3.1 no-mutable-state architectural rule. Unions are
 * discriminated by a string-literal `kind` field so that switch
 * exhaustiveness checking is enforced by the TypeScript compiler.
 *
 * The taxonomy covers:
 *
 * - Declarations (`Decl` union).
 * - Module-level declarations (`ModuleDecl`, `ImportDecl`).
 * - Statements (`Stmt` union).
 * - Expressions (`Expr` union, every §18 production).
 * - Types (`TypeNode` union).
 * - Patterns (`Pattern` union).
 * - Path segments, parameters, generic params / args, where clauses, field
 *   initializers, match cases, conditions, attributes, modifiers, etc.
 */

import type { SourceSpan } from "../common/Span";

// ---------------------------------------------------------------------------
// Paths
// ---------------------------------------------------------------------------

/**
 * A single path segment: an identifier (or `Self`) with optional generic
 * arguments. Per §18 `PathSegment ::= (Identifier | "Self") GenericArgs?`.
 *
 * `name` may be an `UnquoteExpr` when used inside a `quote` block
 * (§11.6); see `DeclIdent`.
 */
export interface PathSegment {
  /** The segment name (or `"Self"`). */
  readonly name: string;
  /** Optional generic arguments (types and/or const expressions). */
  readonly generics: readonly GenericArg[];
  /** Source span of the segment. */
  readonly span: SourceSpan;
  /**
   * Hygiene id of the macro invocation that synthesized this segment
   * (Master Plan §12.3.1). Absent / `0` means untagged (`ast.Ident::new`).
   */
  readonly hygieneId?: number;
  /**
   * Origin module id of the synthesizing macro (Master Plan §12.3.1).
   * Absent means not macro-synthesized (or origin unknown).
   */
  readonly originModuleId?: number;
}

/**
 * A path is a sequence of `PathSegment`s separated by `.` or `::`.
 *
 * Per §18 `Path ::= PathSegment (("::" | ".") PathSegment)*`.
 */
export interface Path {
  readonly segments: readonly PathSegment[];
  readonly span: SourceSpan;
}

// ---------------------------------------------------------------------------
// Declarations: identifiers and unquote
// ---------------------------------------------------------------------------

/**
 * A declaration identifier — either a plain string or an unquote expression
 * that produces a name at meta-expansion time.
 *
 * Per §18 `DeclIdent ::= Identifier | UnquoteExpr`.
 */
export type DeclIdent =
  | {
      readonly kind: "Name";
      readonly name: string;
      readonly span: SourceSpan;
      /**
       * Hygiene id of the synthesizing macro invocation (§12.3.1).
       * Absent / `0` means untagged.
       */
      readonly hygieneId?: number;
      /**
       * Origin module id of the synthesizing macro (§12.3.1).
       */
      readonly originModuleId?: number;
    }
  | { readonly kind: "Unquote"; readonly expr: Expr; readonly span: SourceSpan };

// ---------------------------------------------------------------------------
// Attributes and Modifiers
// ---------------------------------------------------------------------------

/**
 * An attribute: `@ident` optionally followed by `(expr, expr, ...)`.
 *
 * Per §18 `Attribute ::= "@" Identifier ("(" ExprList ")")?`.
 */
export interface Attribute {
  /** The attribute name (e.g. `inline`, `repr`, `derive`, `nodiscard`). */
  readonly name: string;
  /** Optional argument expressions. */
  readonly args: readonly Expr[];
  readonly span: SourceSpan;
  /**
   * Hygiene id when this attribute name was macro-synthesized (§12.3.1 /
   * remediation Phase 6 item 7). Absent / `0` means untagged.
   */
  readonly hygieneId?: number;
  /**
   * Origin module id of the synthesizing macro (Phase 6 item 7).
   */
  readonly originModuleId?: number;
}

/**
 * A visibility modifier: `pub`, `pub(ident)`, or absent.
 *
 * Per §18 `Visibility ::= "pub" ("(" Identifier ")")?`.
 *
 * The `Ident` form is the visibility scope (e.g. `pub(package)` restricts
 * visibility to the current package).
 */
export interface Visibility {
  readonly kind: "Private" | "Public" | "PublicScoped";
  /** The scope identifier when `kind === "PublicScoped"`. */
  readonly scope: string | null;
  readonly span: SourceSpan;
}

/**
 * A declaration modifier: one of `unsafe`, `async`, `const`, `meta`, `view`,
 * or a visibility.
 *
 * Per §18 `DeclModifier ::= Visibility | "unsafe" | "async" | "const" | "meta" | "view"`.
 */
export type DeclModifier =
  | { readonly kind: "Unsafe"; readonly span: SourceSpan }
  | { readonly kind: "Async"; readonly span: SourceSpan }
  | { readonly kind: "Const"; readonly span: SourceSpan }
  | { readonly kind: "Meta"; readonly span: SourceSpan }
  | { readonly kind: "View"; readonly span: SourceSpan }
  | { readonly kind: "Visibility"; readonly visibility: Visibility; readonly span: SourceSpan };

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

/**
 * A type node. Per §18 `Type ::= UnionType ("where" WhereClause)?`.
 *
 * The full grammar chain is `UnionType → IntersectionType → PrefixType →
 * PrimaryType`, flattened here into a single discriminated union for
 * ergonomic traversal. The original precedence is preserved in the AST
 * shape (e.g. `Sum` for `A | B`, `Intersection` for `A & B`, `Ref`/`Ptr`/
 * `Any` for prefix forms).
 */
export type TypeNode =
  | PathType
  | RefType
  | PtrType
  | AnyType
  | TupleType
  | ArrayType
  | FnType
  | SumType
  | IntersectionType
  | StructRecordType
  | InferType
  | UnquoteType
  | WhereType
  | ErrorType;

/**
 * A path type, optionally with generic arguments.
 *
 * Per §18 `PrimaryType ::= Path` and `PathSegment ::= (Identifier | "Self") GenericArgs?`.
 */
export interface PathType {
  readonly kind: "Path";
  readonly path: Path;
  readonly span: SourceSpan;
}

/**
 * A reference type: `ref T` or `mut T` (the latter being shorthand for
 * `ref mut T`).
 *
 * Per §18 `PrefixType ::= ("ref" | "mut" | "ptr" | "any") PrefixType`.
 */
export interface RefType {
  readonly kind: "Ref";
  readonly inner: TypeNode;
  readonly mutable: boolean;
  readonly span: SourceSpan;
}

/**
 * A raw pointer type: `ptr T`.
 */
export interface PtrType {
  readonly kind: "Ptr";
  readonly inner: TypeNode;
  readonly span: SourceSpan;
}

/**
 * An existential / `any` type: `any T` (trait object).
 */
export interface AnyType {
  readonly kind: "Any";
  readonly inner: TypeNode;
  readonly span: SourceSpan;
}

/**
 * A tuple type: `(T, T, ..., T)` (requires at least one comma to be a
 * tuple — `(T)` is a grouped type, not a tuple).
 *
 * Per §18 `"(" Type "," TypeList? ")"`.
 */
export interface TupleType {
  readonly kind: "Tuple";
  readonly elems: readonly TypeNode[];
  readonly span: SourceSpan;
}

/**
 * An array type: `[T; N]` where `N` is a const expression.
 */
export interface ArrayType {
  readonly kind: "Array";
  readonly elem: TypeNode;
  readonly length: Expr;
  readonly span: SourceSpan;
}

/**
 * A function type: `(T, T, ...) -> T raises (E, E, ...)`.
 *
 * Per §18 `FnType ::= "(" TypeList? ")" "->" Type ("raises" TypeList)?`
 *                 | `"(" TypeList? ")" "raises" TypeList`.
 */
export interface FnType {
  readonly kind: "Fn";
  readonly params: readonly TypeNode[];
  readonly ret: TypeNode;
  readonly raises: readonly TypeNode[];
  readonly span: SourceSpan;
}

/**
 * A sum type: `A | B | C`.
 */
export interface SumType {
  readonly kind: "Sum";
  readonly arms: readonly TypeNode[];
  readonly span: SourceSpan;
}

/**
 * An intersection type: `A & B & C`.
 */
export interface IntersectionType {
  readonly kind: "Intersection";
  readonly arms: readonly TypeNode[];
  readonly span: SourceSpan;
}

/**
 * A structural record type: `{ x: T, y: T, ... }` (open) or `{ x: T, y: T }`
 * (closed).
 *
 * Per §18 `StructRecordType ::= "{" (DeclIdent ":" Type ",")* (DeclIdent ":" Type | "...")? "}"`.
 */
export interface StructRecordType {
  readonly kind: "StructRecord";
  readonly fields: readonly { readonly name: DeclIdent; readonly ty: TypeNode }[];
  /** `true` when the record ends with `...` (open row-polymorphism). */
  readonly open: boolean;
  readonly span: SourceSpan;
}

/**
 * The inference / wildcard type `_`.
 */
export interface InferType {
  readonly kind: "Infer";
  readonly span: SourceSpan;
}

/**
 * An unquote type: `#{expr}` (used inside `quote` blocks), optionally
 * followed by generic arguments (`#{Trait}[#{Target}]` per Spec §18
 * `PrimaryType ::= UnquoteExpr GenericArgs?`).
 */
export interface UnquoteType {
  readonly kind: "Unquote";
  readonly expr: Expr;
  /**
   * Generic arguments applied to the unquote result, e.g. the `[#{Target}]`
   * in `#{Trait}[#{Target}]`. Empty when no brackets follow the unquote.
   */
  readonly generics: readonly GenericArg[];
  readonly span: SourceSpan;
}

/**
 * A `where` clause attached to a type: `T where Clause, Clause, ...`.
 */
export interface WhereType {
  readonly kind: "Where";
  readonly base: TypeNode;
  readonly clauses: readonly WhereClause[];
  readonly span: SourceSpan;
}

/**
 * A synthesized error-type placeholder used for error recovery.
 */
export interface ErrorType {
  readonly kind: "ErrorType";
  readonly span: SourceSpan;
}

// ---------------------------------------------------------------------------
// Generic Params and Args
// ---------------------------------------------------------------------------

/**
 * A generic parameter declaration.
 *
 * Per §18 `GenericParam ::= DeclIdent ("[" "_" ("," "_")* "]")? | ("const" DeclIdent ":" Type)`.
 *
 * - Plain `T` — a type parameter.
 * - `T[_, _]` — a higher-kinded type parameter taking N type arguments.
 * - `const N: Usize` — a const generic parameter.
 */
export type GenericParam =
  | {
      readonly kind: "Type";
      readonly name: DeclIdent;
      /** Higher-kinded arity (number of `_` placeholders); `0` for plain types. */
      readonly hktArity: number;
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "Const";
      readonly name: DeclIdent;
      readonly ty: TypeNode;
      readonly span: SourceSpan;
    };

/**
 * A list of generic parameters: `[T, const N: Usize, M[_, _]]`.
 *
 * `null` when no generic parameter list was supplied.
 */
export interface GenericParams {
  readonly params: readonly GenericParam[];
  readonly span: SourceSpan;
}

/**
 * A generic argument — either a type or a const expression.
 *
 * Per §18 `GenericArg ::= Type | Expr`. The parser disambiguates by attempting
 * to parse a type first; if the result is a trivial type (path / primitive),
 * it is treated as a type. Otherwise the bracket holds an expression.
 */
export type GenericArg =
  | { readonly kind: "Type"; readonly ty: TypeNode; readonly span: SourceSpan }
  | { readonly kind: "Expr"; readonly expr: Expr; readonly span: SourceSpan };

/**
 * A list of generic arguments: `[T, N, M]`.
 */
export interface GenericArgs {
  readonly args: readonly GenericArg[];
  readonly span: SourceSpan;
}

// ---------------------------------------------------------------------------
// Where Clauses
// ---------------------------------------------------------------------------

/**
 * A single `where` predicate.
 *
 * Per §18 `WherePredicate ::= Type ":" Type | Type "==" Type
 *                            | "return" "depends" "(" DeclIdent ("," DeclIdent)* ")"
 *                            | Expr`.
 */
export type WhereClause =
  | {
      readonly kind: "Bound";
      readonly lhs: TypeNode;
      readonly rhs: TypeNode;
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "Equality";
      readonly lhs: TypeNode;
      readonly rhs: TypeNode;
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "ReturnDepends";
      readonly names: readonly DeclIdent[];
      readonly span: SourceSpan;
    }
  | { readonly kind: "Expr"; readonly expr: Expr; readonly span: SourceSpan };

// ---------------------------------------------------------------------------
// Parameters and Arguments
// ---------------------------------------------------------------------------

/**
 * A function parameter.
 *
 * Per §18 `Param ::= ("const")? DeclIdent ":" Type ("=" Expr)? | "type" DeclIdent | "..."`.
 *
 * The `...` form is restricted to `extern` functions for C variadics.
 */
export type Param =
  | {
      readonly kind: "Regular";
      readonly const: boolean;
      readonly name: DeclIdent;
      readonly ty: TypeNode;
      readonly default: Expr | null;
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "TypeParam";
      readonly name: DeclIdent;
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "Variadic";
      readonly span: SourceSpan;
    };

/**
 * A list of parameters.
 */
export interface ParamList {
  readonly params: readonly Param[];
  readonly span: SourceSpan;
}

/**
 * A call argument — optionally named (for struct-field-style calls).
 *
 * Per §18 `Arg ::= (DeclIdent ":")? Expr`.
 */
export interface Arg {
  /** The argument name when supplied as `name: expr`; `null` otherwise. */
  readonly name: DeclIdent | null;
  readonly expr: Expr;
  readonly span: SourceSpan;
}

// ---------------------------------------------------------------------------
// Field Initializers and Pattern Fields
// ---------------------------------------------------------------------------

/**
 * A field initializer in an anonymous-struct or struct expression:
 * `name: expr` or shorthand `name`.
 *
 * Per §18 `FieldInit ::= DeclIdent ":" Expr | DeclIdent`.
 */
export interface FieldInit {
  readonly name: DeclIdent;
  /** `null` for the shorthand form (`name` is shorthand for `name: name`). */
  readonly value: Expr | null;
  readonly span: SourceSpan;
}

/**
 * A field pattern in a struct pattern: `name: pattern` or shorthand `name`.
 *
 * Per §18 `PatField ::= DeclIdent ":" Pattern | DeclIdent`.
 */
export interface PatField {
  readonly name: DeclIdent;
  /** `null` for the shorthand form. */
  readonly pattern: Pattern | null;
  readonly span: SourceSpan;
}

// ---------------------------------------------------------------------------
// Patterns
// ---------------------------------------------------------------------------

/**
 * A pattern. Per §18 `Pattern` production.
 */
export type Pattern =
  | { readonly kind: "Wildcard"; readonly span: SourceSpan }
  | {
      readonly kind: "Ident";
      readonly name: string;
      readonly mutable: boolean;
      readonly byRef: boolean;
      readonly byMove: boolean;
      readonly span: SourceSpan;
      /**
       * Hygiene id of the synthesizing macro invocation (§12.3.1 /
       * Phase 6 item 7). Absent / `0` means untagged.
       */
      readonly hygieneId?: number;
      /**
       * Origin module id of the synthesizing macro (Phase 6 item 7).
       */
      readonly originModuleId?: number;
    }
  | { readonly kind: "Literal"; readonly value: Expr; readonly span: SourceSpan }
  | {
      readonly kind: "Range";
      readonly start: Expr;
      readonly finish: Expr;
      readonly inclusive: boolean;
      readonly span: SourceSpan;
    }
  | { readonly kind: "Tuple"; readonly elems: readonly Pattern[]; readonly span: SourceSpan }
  | {
      readonly kind: "Struct";
      readonly path: Path | null;
      readonly fields: readonly PatField[];
      readonly rest: boolean;
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "Enum";
      readonly path: Path;
      readonly payload: readonly Pattern[];
      readonly span: SourceSpan;
    }
  | { readonly kind: "Unquote"; readonly expr: Expr; readonly span: SourceSpan }
  | { readonly kind: "ErrorPattern"; readonly span: SourceSpan };

// ---------------------------------------------------------------------------
// Iteration Modes, Conditions, Match Cases
// ---------------------------------------------------------------------------

/**
 * The iteration mode of a `for` loop or array comprehension.
 *
 * Per §18 `IterMode ::= "move" | "ref" | "mut"`.
 */
export type IterMode = "move" | "ref" | "mut";

/**
 * A loop / `if` condition: either an expression or a `let` / `var` binding
 * pattern.
 *
 * Per §18 `Condition ::= Expr | ("let" | "var") "move"? Pattern (":" Type)? "=" Expr`.
 */
export type Condition =
  | { readonly kind: "Expr"; readonly expr: Expr; readonly span: SourceSpan }
  | {
      readonly kind: "Let";
      readonly mutable: boolean;
      readonly moveMode: boolean;
      readonly pattern: Pattern;
      readonly typeAnn: TypeNode | null;
      readonly init: Expr;
      readonly span: SourceSpan;
    };

/**
 * A single `match` case: `case Pattern when guard => body`.
 *
 * Per §18 `MatchCase ::= "case" Pattern ("when" Expr)? "=>" BlockBody`.
 */
export interface MatchCase {
  readonly pattern: Pattern;
  readonly guard: Expr | null;
  /** The case body, parsed as a list of statements (the trailing expression is the value). */
  readonly body: readonly Stmt[];
  readonly span: SourceSpan;
}

/**
 * An `else if` chain entry inside an `if` expression.
 */
export interface ElseIf {
  readonly condition: Condition;
  readonly thenBody: readonly Stmt[];
  readonly span: SourceSpan;
}

// ---------------------------------------------------------------------------
// Closure Body, Operators
// ---------------------------------------------------------------------------

/**
 * The body of a closure expression — either a single `= expr` form or a
 * `do ... end` block.
 */
export type ClosureBody =
  | { readonly kind: "Expr"; readonly expr: Expr; readonly span: SourceSpan }
  | { readonly kind: "Block"; readonly stmts: readonly Stmt[]; readonly span: SourceSpan };

/**
 * The set of assignment operators (used by `Assign` expressions).
 *
 * Per §18 `AssignExpr`.
 */
export type AssignOp =
  | "="
  | "+="
  | "-="
  | "*="
  | "/="
  | "%="
  | "+%="
  | "-%="
  | "*%="
  | "&="
  | "|="
  | "^="
  | "<<="
  | ">>=";

/**
 * The set of binary operators (used by `BinOp` expressions).
 *
 * Includes arithmetic, comparison, bitwise, shift, and logical operators
 * (both symbolic and alphabetic forms). The `is` operator is a separate
 * AST node (`TypeCheck`) because its right-hand side is a type, not an
 * expression.
 */
export type BinOp =
  | "+"
  | "-"
  | "*"
  | "/"
  | "%"
  | "+%"
  | "-%"
  | "*%"
  | "&"
  | "|"
  | "^"
  | "<<"
  | ">>"
  | "=="
  | "!="
  | "<"
  | ">"
  | "<="
  | ">="
  | "and"
  | "or";

/**
 * The set of unary prefix operators.
 */
export type UnaryOp = "*" | "-" | "!" | "ref" | "mut" | "move" | "try" | "spawn" | "await";

// ---------------------------------------------------------------------------
// Statements
// ---------------------------------------------------------------------------

/**
 * A statement. Per §18 `Statement ::= Declaration | Attribute* (ExprStmt | LetStmt | DeferStmt)`.
 */
export type Stmt =
  | {
      readonly kind: "Let";
      readonly mutable: false;
      readonly pattern: Pattern;
      readonly typeAnn: TypeNode | null;
      readonly init: Expr;
      readonly moveMode: boolean;
      readonly attributes: readonly Attribute[];
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "Var";
      readonly mutable: true;
      readonly pattern: Pattern;
      readonly typeAnn: TypeNode | null;
      readonly init: Expr;
      readonly moveMode: boolean;
      readonly attributes: readonly Attribute[];
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "Defer";
      readonly expr: Expr;
      readonly attributes: readonly Attribute[];
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "Expr";
      readonly expr: Expr;
      readonly attributes: readonly Attribute[];
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "Decl";
      readonly decl: Decl;
      readonly span: SourceSpan;
    }
  | { readonly kind: "ErrorStmt"; readonly span: SourceSpan };

// ---------------------------------------------------------------------------
// Expressions
// ---------------------------------------------------------------------------

/**
 * An expression. The complete §18 `PrimaryExpr` / `CallExpr` / precedence-
 * climbing productions.
 */
export type Expr =
  | {
      readonly kind: "IntLit";
      readonly value: bigint;
      readonly suffix: string | null;
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "FloatLit";
      readonly value: string;
      readonly suffix: string | null;
      readonly span: SourceSpan;
    }
  | { readonly kind: "StringLit"; readonly value: string; readonly span: SourceSpan }
  | { readonly kind: "ByteLit"; readonly value: Uint8Array; readonly span: SourceSpan }
  | { readonly kind: "CharLit"; readonly codePoint: number; readonly span: SourceSpan }
  | { readonly kind: "BoolLit"; readonly value: boolean; readonly span: SourceSpan }
  | { readonly kind: "Path"; readonly path: Path; readonly span: SourceSpan }
  | { readonly kind: "Tuple"; readonly elems: readonly Expr[]; readonly span: SourceSpan }
  | { readonly kind: "Array"; readonly elems: readonly Expr[]; readonly span: SourceSpan }
  | {
      readonly kind: "ArrayComprehension";
      readonly body: Expr;
      readonly iterMode: IterMode;
      readonly pattern: Pattern;
      readonly iterable: Expr;
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "AnonStruct";
      readonly fields: readonly FieldInit[];
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "StructExpr";
      readonly path: Path;
      readonly fields: readonly FieldInit[];
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "Assign";
      readonly target: Expr;
      readonly op: AssignOp;
      readonly value: Expr;
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "BinOp";
      readonly op: BinOp;
      readonly lhs: Expr;
      readonly rhs: Expr;
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "UnaryOp";
      readonly op: UnaryOp;
      readonly operand: Expr;
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "Call";
      readonly callee: Expr;
      readonly args: readonly Arg[];
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "MethodCall";
      readonly receiver: Expr;
      readonly method: DeclIdent;
      readonly generics: GenericArgs | null;
      readonly args: readonly Arg[];
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "FieldAccess";
      readonly base: Expr;
      readonly field: DeclIdent;
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "Index";
      readonly base: Expr;
      readonly index: Expr;
      /** `true` when the index used the failable `?` prefix (`base[?idx]`). */
      readonly failable: boolean;
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "Cast";
      readonly expr: Expr;
      readonly targetType: TypeNode;
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "TypeCheck";
      readonly expr: Expr;
      readonly checkType: TypeNode;
      readonly span: SourceSpan;
    }
  | { readonly kind: "Pipeline"; readonly lhs: Expr; readonly rhs: Expr; readonly span: SourceSpan }
  | {
      readonly kind: "Range";
      readonly start: Expr;
      readonly finish: Expr;
      readonly inclusive: boolean;
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "If";
      readonly condition: Condition;
      readonly thenBody: readonly Stmt[];
      readonly elseIfs: readonly ElseIf[];
      readonly elseBody: readonly Stmt[] | null;
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "While";
      readonly label: string | null;
      /**
       * Hygiene id for a macro-synthesized loop label (Phase 6 item 7).
       * Absent / `0` means untagged.
       */
      readonly labelHygieneId?: number;
      /** Origin module for a macro-synthesized loop label. */
      readonly labelOriginModuleId?: number;
      readonly condition: Condition;
      readonly body: readonly Stmt[];
      readonly elseBody: readonly Stmt[] | null;
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "For";
      readonly label: string | null;
      /** Hygiene id for a macro-synthesized loop label (Phase 6 item 7). */
      readonly labelHygieneId?: number;
      /** Origin module for a macro-synthesized loop label. */
      readonly labelOriginModuleId?: number;
      readonly iterMode: IterMode;
      readonly pattern: Pattern;
      readonly iterable: Expr;
      readonly body: readonly Stmt[];
      readonly elseBody: readonly Stmt[] | null;
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "Loop";
      readonly label: string | null;
      /** Hygiene id for a macro-synthesized loop label (Phase 6 item 7). */
      readonly labelHygieneId?: number;
      /** Origin module for a macro-synthesized loop label. */
      readonly labelOriginModuleId?: number;
      readonly body: readonly Stmt[];
      readonly span: SourceSpan;
    }
  | { readonly kind: "Block"; readonly stmts: readonly Stmt[]; readonly span: SourceSpan }
  | { readonly kind: "Return"; readonly value: Expr | null; readonly span: SourceSpan }
  | {
      readonly kind: "Break";
      readonly label: string | null;
      /** Hygiene id for a macro-synthesized break label (Phase 6 item 7). */
      readonly labelHygieneId?: number;
      /** Origin module for a macro-synthesized break label. */
      readonly labelOriginModuleId?: number;
      readonly value: Expr | null;
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "Continue";
      readonly label: string | null;
      /** Hygiene id for a macro-synthesized continue label (Phase 6 item 7). */
      readonly labelHygieneId?: number;
      /** Origin module for a macro-synthesized continue label. */
      readonly labelOriginModuleId?: number;
      readonly span: SourceSpan;
    }
  | { readonly kind: "Raise"; readonly value: Expr; readonly span: SourceSpan }
  | { readonly kind: "Panic"; readonly value: Expr | null; readonly span: SourceSpan }
  | { readonly kind: "Try"; readonly expr: Expr; readonly span: SourceSpan }
  | {
      readonly kind: "Match";
      readonly scrutinee: Expr;
      readonly cases: readonly MatchCase[];
      readonly elseBody: readonly Stmt[] | null;
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "Handle";
      readonly expr: Expr;
      readonly cases: readonly MatchCase[];
      readonly span: SourceSpan;
    }
  | { readonly kind: "Unsafe"; readonly body: readonly Stmt[]; readonly span: SourceSpan }
  | { readonly kind: "Await"; readonly expr: Expr; readonly span: SourceSpan }
  | { readonly kind: "Spawn"; readonly expr: Expr; readonly span: SourceSpan }
  | {
      readonly kind: "Closure";
      readonly moveCapture: boolean;
      readonly params: ParamList;
      readonly retType: TypeNode | null;
      readonly body: ClosureBody;
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "AsyncBlock";
      readonly moveCapture: boolean;
      readonly body: readonly Stmt[];
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "With";
      readonly exprs: readonly Expr[];
      readonly body: readonly Stmt[];
      readonly span: SourceSpan;
    }
  | { readonly kind: "Quote"; readonly body: readonly Stmt[]; readonly span: SourceSpan }
  | { readonly kind: "Unquote"; readonly expr: Expr; readonly span: SourceSpan }
  | {
      readonly kind: "Ref";
      readonly expr: Expr;
      readonly mutable: boolean;
      readonly span: SourceSpan;
    }
  | { readonly kind: "Deref"; readonly expr: Expr; readonly span: SourceSpan }
  | { readonly kind: "Move"; readonly expr: Expr; readonly span: SourceSpan }
  | { readonly kind: "ErrorExpr"; readonly span: SourceSpan };

// ---------------------------------------------------------------------------
// Declarations
// ---------------------------------------------------------------------------

/**
 * A `module` declaration: `module path.to.module`.
 *
 * Per §18 `ModuleDecl ::= "module" Path`. Must be the first declaration in
 * the file.
 */
export interface ModuleDecl {
  readonly kind: "Module";
  readonly path: Path;
  readonly attributes: readonly Attribute[];
  readonly modifiers: readonly DeclModifier[];
  readonly span: SourceSpan;
}

/**
 * An import declaration: `use Path`, `use Path.{Item, Item as Renamed}`,
 * or `use Path as Alias`.
 *
 * Per §18 `ImportDecl ::= "use" Path ("." "{" ImportList "}")? | "use" Path ("as" Identifier)?`.
 */
export interface ImportDecl {
  readonly kind: "Import";
  readonly path: Path;
  /** Selective import list (`{Item1, Item2 as Renamed}`); `null` when absent. */
  readonly items: readonly ImportItem[] | null;
  /** Whole-path rename (`as Alias`); `null` when absent. */
  readonly alias: string | null;
  readonly attributes: readonly Attribute[];
  readonly modifiers: readonly DeclModifier[];
  readonly span: SourceSpan;
}

/**
 * A single item in a selective import list.
 *
 * Per §18 `ImportItem ::= Identifier ("as" Identifier)?`.
 */
export interface ImportItem {
  readonly name: string;
  readonly alias: string | null;
  readonly span: SourceSpan;
}

/**
 * A `const` declaration: `const NAME: T = expr`.
 *
 * Per §18 `ConstDecl ::= "const" DeclIdent ":" Type "=" Expr`.
 */
export interface ConstDecl {
  readonly kind: "Const";
  readonly name: DeclIdent;
  readonly ty: TypeNode;
  readonly init: Expr;
  readonly attributes: readonly Attribute[];
  readonly modifiers: readonly DeclModifier[];
  readonly span: SourceSpan;
}

/**
 * A `static` declaration: `var? static NAME: T = expr`.
 *
 * Per §18 `StaticDecl ::= ("var")? "static" DeclIdent ":" Type "=" Expr`.
 */
export interface StaticDecl {
  readonly kind: "Static";
  readonly mutable: boolean;
  readonly name: DeclIdent;
  readonly ty: TypeNode;
  readonly init: Expr;
  readonly attributes: readonly Attribute[];
  readonly modifiers: readonly DeclModifier[];
  readonly span: SourceSpan;
}

/**
 * A `fun` declaration.
 *
 * Per §18 `FunDecl ::= "fun" DeclIdent GenericParams? "(" ParamList? ")" ("->" Type)?
 *                    ("given" ParamList)? ("raises" TypeList)? ("where" WhereClause)?
 *                    ("=" Expr | Block)?`.
 */
export interface FunDecl {
  readonly kind: "Fun";
  readonly name: DeclIdent;
  readonly generics: GenericParams | null;
  readonly params: ParamList;
  readonly retType: TypeNode | null;
  readonly givenParams: ParamList | null;
  readonly raises: readonly TypeNode[];
  readonly whereClauses: readonly WhereClause[];
  /** `null` for an abstract / interface method declaration (no body). */
  readonly body: FunBody | null;
  readonly attributes: readonly Attribute[];
  readonly modifiers: readonly DeclModifier[];
  readonly span: SourceSpan;
}

/**
 * The body of a function — either `= expr` or a `do ... end` block.
 */
export type FunBody =
  | { readonly kind: "Expr"; readonly expr: Expr; readonly span: SourceSpan }
  | { readonly kind: "Block"; readonly stmts: readonly Stmt[]; readonly span: SourceSpan };

/**
 * A `struct` declaration.
 *
 * Per §18 `StructDecl ::= "struct" DeclIdent GenericParams? ("(" TypeList ")" | StructBody)`.
 *
 * The tuple form `struct Name(T, T, ...)` is a tuple-struct.
 */
export interface StructDecl {
  readonly kind: "Struct";
  readonly name: DeclIdent;
  readonly generics: GenericParams | null;
  /** `null` for a zero-field struct (`struct Empty do end`). */
  readonly tupleFields: readonly TypeNode[] | null;
  /** Named fields; `null` when the tuple form is used. */
  readonly fields: readonly StructField[] | null;
  readonly attributes: readonly Attribute[];
  readonly modifiers: readonly DeclModifier[];
  readonly span: SourceSpan;
}

/**
 * A single struct field.
 *
 * Per §18 `StructBody ::= "do" (Attribute* Visibility? DeclIdent ":" Type ("=" Expr)? ("," | ";")?)* "end"`.
 */
export interface StructField {
  readonly attributes: readonly Attribute[];
  readonly visibility: Visibility | null;
  readonly name: DeclIdent;
  readonly ty: TypeNode;
  readonly default: Expr | null;
  readonly span: SourceSpan;
}

/**
 * An `enum` declaration.
 *
 * Per §18 `EnumDecl ::= "enum" DeclIdent GenericParams? "do" Variant* "end"`.
 */
export interface EnumDecl {
  readonly kind: "Enum";
  readonly name: DeclIdent;
  readonly generics: GenericParams | null;
  readonly variants: readonly EnumVariant[];
  readonly attributes: readonly Attribute[];
  readonly modifiers: readonly DeclModifier[];
  readonly span: SourceSpan;
}

/**
 * A single enum variant.
 *
 * Per §18 `Variant ::= Attribute* DeclIdent ("(" VariantPayload ")" )?`.
 */
export interface EnumVariant {
  readonly attributes: readonly Attribute[];
  readonly name: DeclIdent;
  /** `null` for a unit variant. */
  readonly payload: EnumVariantPayload | null;
  readonly span: SourceSpan;
}

/**
 * The payload of an enum variant — either a tuple-style `Variant(Type, Type)`
 * or a struct-style `Variant { name: T, name: T }`.
 *
 * Per §18 `VariantPayload ::= TypeList | (DeclIdent ":" Type ("," DeclIdent ":" Type)* ","?)`.
 */
export type EnumVariantPayload =
  | { readonly kind: "Tuple"; readonly types: readonly TypeNode[]; readonly span: SourceSpan }
  | {
      readonly kind: "Struct";
      readonly fields: readonly { readonly name: DeclIdent; readonly ty: TypeNode }[];
      readonly span: SourceSpan;
    };

/**
 * A `union` declaration.
 *
 * Per §18 `UnionDecl ::= "union" DeclIdent GenericParams? "do" (Attribute* DeclIdent ":" Type ("," | ";")?)* "end"`.
 */
export interface UnionDecl {
  readonly kind: "Union";
  readonly name: DeclIdent;
  readonly generics: GenericParams | null;
  readonly fields: readonly UnionField[];
  readonly attributes: readonly Attribute[];
  readonly modifiers: readonly DeclModifier[];
  readonly span: SourceSpan;
}

/**
 * A single union field (named, with a type — unions are always struct-style).
 */
export interface UnionField {
  readonly attributes: readonly Attribute[];
  readonly name: DeclIdent;
  readonly ty: TypeNode;
  readonly span: SourceSpan;
}

/**
 * An `interface` declaration.
 *
 * Per §18 `InterfaceDecl ::= "interface" DeclIdent GenericParams? "do" InterfaceMember* "end"`.
 */
export interface InterfaceDecl {
  readonly kind: "Interface";
  readonly name: DeclIdent;
  readonly generics: GenericParams | null;
  readonly members: readonly InterfaceMember[];
  readonly attributes: readonly Attribute[];
  readonly modifiers: readonly DeclModifier[];
  readonly span: SourceSpan;
}

/**
 * A single member of an interface: associated type, type alias, const, or
 * function declaration.
 *
 * Per §18 `InterfaceMember ::= Attribute* DeclModifier* (AssociatedTypeDecl | TypeAliasDecl | InterfaceConstDecl | FunDecl) Terminator?`.
 */
export type InterfaceMember =
  AssociatedTypeDecl | TypeAliasDecl | InterfaceConstDecl | FunDecl | ErrorDecl;

/**
 * An associated type declaration inside an interface.
 *
 * Per §18 `AssociatedTypeDecl ::= "type" DeclIdent GenericParams? ("where" WhereClause)?`.
 */
export interface AssociatedTypeDecl {
  readonly kind: "AssociatedType";
  readonly name: DeclIdent;
  readonly generics: GenericParams | null;
  readonly whereClauses: readonly WhereClause[];
  readonly attributes: readonly Attribute[];
  readonly modifiers: readonly DeclModifier[];
  readonly span: SourceSpan;
}

/**
 * An interface-level `const` declaration.
 *
 * Per §18 `InterfaceConstDecl ::= "const" DeclIdent ":" Type ("=" Expr)?`.
 */
export interface InterfaceConstDecl {
  readonly kind: "InterfaceConst";
  readonly name: DeclIdent;
  readonly ty: TypeNode;
  readonly init: Expr | null;
  readonly attributes: readonly Attribute[];
  readonly modifiers: readonly DeclModifier[];
  readonly span: SourceSpan;
}

/**
 * A `conform` declaration.
 *
 * Per §18 `ConformDecl ::= "conform" UnionType "to" UnionType ("where" WhereClause)? "do" ConformMember* "end"`.
 */
export interface ConformDecl {
  readonly kind: "Conform";
  readonly targetType: TypeNode;
  readonly ifaceType: TypeNode;
  readonly whereClauses: readonly WhereClause[];
  readonly members: readonly ConformMember[];
  readonly attributes: readonly Attribute[];
  readonly modifiers: readonly DeclModifier[];
  readonly span: SourceSpan;
}

/**
 * A single member of a `conform` block.
 *
 * Per §18 `ConformMember ::= Attribute* DeclModifier* (TypeAliasDecl | ConstDecl | FunDecl | DelegateDecl)`.
 */
export type ConformMember = TypeAliasDecl | ConstDecl | FunDecl | DelegateDecl | ErrorDecl;

/**
 * A `delegate` declaration inside a `conform` / `extend` block.
 *
 * Per §18 `DelegateDecl ::= "delegate" (DeclIdent ("," DeclIdent)*)? "to" DeclIdent`.
 */
export interface DelegateDecl {
  readonly kind: "Delegate";
  readonly targets: readonly DeclIdent[];
  readonly toField: DeclIdent;
  readonly attributes: readonly Attribute[];
  readonly modifiers: readonly DeclModifier[];
  readonly span: SourceSpan;
}

/**
 * An `extend` declaration.
 *
 * Per §18 `ExtendDecl ::= "extend" UnionType ("where" WhereClause)? "do" ExtendMember* "end"`.
 */
export interface ExtendDecl {
  readonly kind: "Extend";
  readonly targetType: TypeNode;
  readonly whereClauses: readonly WhereClause[];
  readonly members: readonly ExtendMember[];
  readonly attributes: readonly Attribute[];
  readonly modifiers: readonly DeclModifier[];
  readonly span: SourceSpan;
}

/**
 * A single member of an `extend` block.
 *
 * Per §18 `ExtendMember ::= Attribute* DeclModifier* (FunDecl | DelegateDecl | StructDecl | EnumDecl | UnionDecl | TypeAliasDecl)`.
 */
export type ExtendMember =
  FunDecl | DelegateDecl | StructDecl | EnumDecl | UnionDecl | TypeAliasDecl | ErrorDecl;

/**
 * A `using conform` declaration.
 *
 * Per §18 `UsingDecl ::= "using" "conform" (UnionType "to" UnionType | "from" Expr)`.
 *
 * The EBNF allows `Attribute* DeclModifier*` to prefix any declaration, so
 * `attributes` and `modifiers` are stored here even though they are
 * conventionally empty for `using conform`.
 */
export type UsingConformDecl =
  | {
      readonly kind: "UsingTypeToInterface";
      readonly target: TypeNode;
      readonly iface: TypeNode;
      readonly attributes: readonly Attribute[];
      readonly modifiers: readonly DeclModifier[];
      readonly span: SourceSpan;
    }
  | {
      readonly kind: "UsingFromExpression";
      readonly expr: Expr;
      readonly attributes: readonly Attribute[];
      readonly modifiers: readonly DeclModifier[];
      readonly span: SourceSpan;
    };

/**
 * A type-alias declaration: `type Name = T` or `opaque type Name`.
 *
 * Per §18 `TypeAliasDecl ::= "type" DeclIdent GenericParams? "=" Type | "opaque" "type" DeclIdent GenericParams?`.
 */
export interface TypeAliasDecl {
  readonly kind: "TypeAlias";
  readonly opaque: boolean;
  readonly name: DeclIdent;
  readonly generics: GenericParams | null;
  /** `null` for `opaque type` (no underlying representation exposed). */
  readonly aliased: TypeNode | null;
  readonly attributes: readonly Attribute[];
  readonly modifiers: readonly DeclModifier[];
  readonly span: SourceSpan;
}

/**
 * An `extern` declaration: `extern "C" do ... end`.
 *
 * Per §18 `ExternDecl ::= "extern" StringLiteral "do" Declaration* "end"`.
 */
export interface ExternDecl {
  readonly kind: "Extern";
  readonly abi: string;
  readonly decls: readonly Decl[];
  readonly attributes: readonly Attribute[];
  readonly modifiers: readonly DeclModifier[];
  readonly span: SourceSpan;
}

/**
 * A synthesized error-declaration placeholder used for error recovery.
 */
export interface ErrorDecl {
  readonly kind: "ErrorDecl";
  readonly span: SourceSpan;
}

/**
 * The discriminated union of all top-level declarations.
 *
 * Per §18 `Declaration ::= Attribute* DeclModifier* (ModuleDecl | ImportDecl |
 * ConstDecl | StaticDecl | FunDecl | StructDecl | EnumDecl | UnionDecl |
 * InterfaceDecl | ConformDecl | ExtendDecl | TypeAliasDecl | ExternDecl |
 * UsingDecl) | UnquoteExpr`.
 *
 * `UsingConformDecl` is the parsed form of `UsingDecl`; the EBNF `UsingDecl`
 * rule collapses into the `UsingTypeToInterface` / `UsingFromExpression`
 * union. `UnquoteDecl` is the meta-programming unquote form for top-level
 * declarations.
 */
export type Decl =
  | ModuleDecl
  | ImportDecl
  | ConstDecl
  | StaticDecl
  | FunDecl
  | StructDecl
  | EnumDecl
  | UnionDecl
  | InterfaceDecl
  | ConformDecl
  | ExtendDecl
  | TypeAliasDecl
  | ExternDecl
  | UsingConformDecl
  | UnquoteDecl
  | ErrorDecl;

/**
 * A top-level unquote declaration (used inside `quote` blocks to splice
 * declarations).
 */
export interface UnquoteDecl {
  readonly kind: "UnquoteDecl";
  readonly expr: Expr;
  readonly attributes: readonly Attribute[];
  readonly modifiers: readonly DeclModifier[];
  readonly span: SourceSpan;
}

// ---------------------------------------------------------------------------
// Module
// ---------------------------------------------------------------------------

/**
 * A parsed module: the file's top-level declarations plus its module-path
 * declaration (if present).
 *
 * Per Master Plan §9.1, the parser produces a `RawModule` from each file;
 * the demand-driven query layer merges all `RawModule`s that share the
 * same module path into a single `ResolvedModule` during Phase 4 name
 * resolution.
 */
export interface RawModule {
  /** The file-table index of the source file. */
  readonly fileId: number;
  /** The `module` declaration, or `null` when not present (ephemeral mode). */
  readonly moduleDecl: ModuleDecl | null;
  /** All top-level declarations in source order. */
  readonly decls: readonly Decl[];
  /** Aggregate span covering the entire file. */
  readonly span: SourceSpan;
}
