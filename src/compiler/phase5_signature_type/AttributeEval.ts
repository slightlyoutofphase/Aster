/**
 * @file AttributeEval.ts
 * @module asterc.phase5_signature_type.attribute_eval
 *
 * Early attribute verification (Master Plan §11.3, Spec §13.2).
 *
 * The `AttributeEval` validates structural constraints on every attached
 * attribute during Phase 5 signature resolution. It runs as a sub-phase
 * of `signatureOf(DefId)`: after the signature checker resolves a
 * declaration's structural boundary, the attribute evaluator inspects
 * each `@attr(args)` node and verifies that it conforms to the
 * attribute's static contract.
 *
 * ## Validated attributes (Spec §13.2)
 *
 *  - `@repr(C)` — Ensures exact standard C-ABI memory struct ordering
 *    and alignment mapping. Only valid on struct / enum / union
 *    declarations.
 *  - `@repr(transparent)` — The struct's layout is identical to its
 *    single non-ZST field's layout. Only valid on structs with exactly
 *    one non-ZST field.
 *  - `@packed` — Strips compiler padding. Only valid on struct / enum /
 *    union declarations. Field accesses on packed structs are
 *    inherently `unsafe` (Spec §13.2).
 *  - `@align(N)` — Strictly dictates custom byte alignments. `N` must
 *    be a non-zero power of 2.
 *  - `@inline` / `@noinline` — Inline hints. Valid on function declarations.
 *  - `@nodiscard` — Valid on function declarations; emits a warning if
 *    the return value is discarded.
 *  - `@derive(...)` — Derives interface conformances (e.g. `@derive(Copy)`).
 *    Valid on struct / enum / union declarations.
 *  - `@intrinsic("op")` — Reserved for core / std primitives. Instructs
 *    the backend to bypass standard function emission and inline the
 *    designated hardware/C instruction. Valid only on function
 *    declarations; the function must still provide a valid AST body
 *    (usually a diverging `panic`).
 *  - `@borrowstrip` — Used exclusively in conjunction with `@intrinsic`.
 *    Instructs the backend to implicitly dereference `ref` / `mut`
 *    parameters before applying the hardware operation.
 *  - `@implicit_unquote` — Applied to `meta fun` declarations. Instructs
 *    name resolution to expose the macro in the Value namespace; if a
 *    standard function call targets this identifier, the compiler wraps
 *    the invocation in an unquote block (Spec §13.2).
 *  - `@allow(unused)` — Silences Spec §14.5.2 unused-name warnings for
 *    that function. The argument is the lint name `unused`.
 *
 * ## Generic parameter bound verification (§11.3)
 *
 * The evaluator also verifies generic parameter bounds: every `where`
 * clause on a generic struct / enum / union / interface / function is
 * syntactically well-formed (the LHS resolves to a type variable
 * declared by the item, and the RHS resolves to an interface type).
 *
 * ## `@intrinsic` target constraints (§11.3)
 *
 * The evaluator ensures `@intrinsic` structures match compiler target
 * constraints: the designated hardware op (`@intrinsic("+")`,
 * `@intrinsic("==")`, etc.) must be a recognized C operator or builtin.
 */

import type { Attribute, Decl, StructDecl, FunDecl, WhereClause } from "../phase3_parser/AstNodes";
import type { SourceSpan } from "../common/Span";
import type { SignatureError } from "./SignatureCheck";
import { E0417_UNRESOLVED_TYPE } from "./SignatureCheck";

/**
 * The diagnostic code emitted when an attribute is attached to a
 * declaration that does not accept it (e.g. `@repr(C)` on a function).
 */
export const E0410_ATTRIBUTE_INVALID_TARGET: string = "E0410";

/**
 * The diagnostic code emitted when an attribute's arguments are
 * malformed (e.g. `@align(0)`, `@align(3)`, `@repr(transparent)` on a
 * multi-field struct).
 */
export const E0411_ATTRIBUTE_INVALID_ARGUMENT: string = "E0411";

/**
 * The diagnostic code emitted when `@derive(...)` names an interface
 * that cannot be auto-derived (e.g. `@derive(MyCustomInterface)`).
 */
export const E0412_DERIVE_NOT_AUTO_DERIVABLE: string = "E0412";

/**
 * The diagnostic code emitted when `@intrinsic("op")` names an
 * operation that is not a recognized C operator or compiler builtin.
 */
export const E0413_INTRINSIC_UNKNOWN_OP: string = "E0413";

/**
 * The diagnostic code emitted when a `where` clause's LHS does not
 * resolve to a type variable declared by the enclosing item.
 */
export const E0414_WHERE_BOUND_UNKNOWN_TYPEVAR: string = "E0414";

/**
 * The set of recognized C operators / compiler builtins for
 * `@intrinsic("op")`. Per Spec §13.2, the designated op must be a
 * recognized C operator or builtin (e.g. `+`, `==`, `*`).
 */
const RECOGNIZED_INTRINSIC_OPS: ReadonlySet<string> = new Set<string>([
  "+",
  "-",
  "*",
  "/",
  "%",
  "+%",
  "-%",
  "*%",
  "==",
  "!=",
  "<",
  ">",
  "<=",
  ">=",
  "&",
  "|",
  "^",
  "<<",
  ">>",
  "&&",
  "||",
  "!",
  "+=",
  "-=",
  "*=",
  "/=",
  "%=",
  "+%=",
  "-%=",
  "*%=",
  "&=",
  "|=",
  "^=",
  "<<=",
  ">>=",
  "type_info",
  "type_info_fields",
  "field_name",
  "field_type_node",
  "field_offset",
  "type_node_name",
  "type_node_is_generic_instantiation_of",
  "ast_ident_new",
  "ast_list_len",
  "ast_list_get",
  "expr_is_tuple",
  "expr_unwrap_tuple",
  "expr_into_list",
  "expr_from_text",
  "expr_from_usize",
  "expr_from_byte",
  "expr_from_bool",
  "mut_bypass_new",
  "aster_cancel_shield",
  "aster_await_cancellation",
  "aster_is_unwinding",
  "size_of",
  "align_of",
  "addr",
  "offset_of",
  "volatile_read",
  "volatile_write",
  "spawn",
  "await",
  "array_len",
  "span_len",
  "span_ptr",
  // Capability-gated host operations (§11.5 / §14.6.3): the MetaVm's
  // interception table dispatches these by name and the defining
  // package's `meta_capabilities` record gates every dispatch with
  // E0401. They are compiler builtins, not C operators, and are legal
  // `@intrinsic` names so meta/const code can reach the sandboxed host
  // services the manifest grant exists to authorize.
  "env_get",
  "env_var",
  "read_env",
  "fs_read",
  "file_read",
  "fs_write",
  "file_write",
  "net_fetch",
]);

/**
 * The set of interfaces that can be auto-derived via `@derive(...)`.
 * Per Spec §13.2 and the standard prelude, these are the conventional
 * derivable interfaces.
 */
const AUTO_DERIVABLE_INTERFACES: ReadonlySet<string> = new Set<string>([
  "Copy",
  "Duplicate",
  "Finalizer",
  "Equatable",
  "Debug",
  "Display",
  "Default",
  "RuntimeInfo",
]);

/**
 * The set of attribute names that are valid on struct / enum / union
 * declarations (layout attributes).
 */
const LAYOUT_ATTRIBUTES: ReadonlySet<string> = new Set<string>(["repr", "packed", "align"]);

/**
 * The set of attribute names that are valid on function declarations.
 */
const FUNCTION_ATTRIBUTES: ReadonlySet<string> = new Set<string>([
  "inline",
  "noinline",
  "nodiscard",
  "intrinsic",
  "borrowstrip",
  "implicit_unquote",
]);

/**
 * The set of attribute names that are valid on const / static
 * declarations.
 */
const CONST_STATIC_ATTRIBUTES: ReadonlySet<string> = new Set<string>(["inline", "nodiscard"]);

/**
 * The attribute evaluator. Validates structural constraints on all
 * attached attributes for a single declaration.
 *
 * A fresh `AttributeEval` is constructed per declaration. The evaluator
 * is stateless beyond its error accumulator; all validation logic is
 * pure with respect to the input AST.
 */
export class AttributeEval {
  /** The error accumulator (shared with the SignatureChecker). */
  private readonly errors: SignatureError[];
  /** The DefId of the declaration being evaluated (for diagnostics). */
  private readonly defId: bigint | null;

  /**
   * Construct an `AttributeEval`.
   *
   * @param errors - The shared error accumulator.
   * @param defId  - The DefId of the declaration being evaluated.
   */
  private readonly resolveMacroName: ((name: string) => boolean) | null;

  public constructor(
    errors: SignatureError[],
    defId: bigint | null,
    resolveMacroName?: (name: string) => boolean,
  ) {
    this.errors = errors;
    this.defId = defId;
    this.resolveMacroName = resolveMacroName ?? null;
  }

  /**
   * Validate all attributes attached to a declaration.
   *
   * @param decl - The declaration to validate.
   */
  public validate(decl: Decl): void {
    // Only declarations that carry attributes are validated.
    if (decl.kind === "ErrorDecl") {
      return;
    }
    const attrs: readonly Attribute[] = decl.attributes;
    for (const a of attrs) {
      this.validateAttribute(a, decl);
    }
    // Validate `where` clauses for generic parameter bound verification.
    this.validateWhereClauses(decl);
  }

  /**
   * Validate a single attribute against the declaration it is attached
   * to.
   *
   * @param attr - The attribute AST node.
   * @param decl - The declaration the attribute is attached to.
   */
  private validateAttribute(attr: Attribute, decl: Decl): void {
    const name: string = attr.name;
    // Determine the declaration's category.
    const isStructLike: boolean =
      decl.kind === "Struct" || decl.kind === "Enum" || decl.kind === "Union";
    const isFunction: boolean = decl.kind === "Fun";
    const isConstStatic: boolean = decl.kind === "Const" || decl.kind === "Static";
    const isInterface: boolean = decl.kind === "Interface";
    const isTypeAlias: boolean = decl.kind === "TypeAlias";

    // Check that the attribute is valid for the declaration's category.
    if (LAYOUT_ATTRIBUTES.has(name) && !isStructLike) {
      this.emitError(
        E0410_ATTRIBUTE_INVALID_TARGET,
        `Attribute @${name} is only valid on struct / enum / union declarations; got ${decl.kind}`,
        attr.span,
      );
      return;
    }
    // `@derive` declares interface conformance. It is meaningful on
    // struct-like declarations AND on type aliases — in particular on
    // `opaque type` declarations (Spec §11.5/§11.6: AST handles are
    // by-value arena objects and carry `@derive(Copy)` to declare
    // their value semantics under the §5.2 Move Rules).
    if (name === "derive" && !isStructLike && !isTypeAlias) {
      this.emitError(
        E0410_ATTRIBUTE_INVALID_TARGET,
        `Attribute @${name} is only valid on struct / enum / union / opaque type declarations; got ${decl.kind}`,
        attr.span,
      );
      return;
    }
    if (name === "allow") {
      if (!isFunction && decl.kind !== "Import") {
        this.emitError(
          E0410_ATTRIBUTE_INVALID_TARGET,
          `Attribute @allow is only valid on function or use declarations; got ${decl.kind}`,
          attr.span,
        );
        return;
      }
      this.validateAllow(attr);
      return;
    }
    if (FUNCTION_ATTRIBUTES.has(name) && !isFunction) {
      this.emitError(
        E0410_ATTRIBUTE_INVALID_TARGET,
        `Attribute @${name} is only valid on function declarations; got ${decl.kind}`,
        attr.span,
      );
      return;
    }
    if (CONST_STATIC_ATTRIBUTES.has(name) && !isConstStatic && !isFunction) {
      this.emitError(
        E0410_ATTRIBUTE_INVALID_TARGET,
        `Attribute @${name} is only valid on const / static / function declarations; got ${decl.kind}`,
        attr.span,
      );
      return;
    }

    // Specific argument validation per attribute.
    if (name === "repr") {
      this.validateRepr(attr, decl);
      return;
    }
    if (name === "packed") {
      // No arguments expected.
      if (attr.args.length !== 0) {
        this.emitError(
          E0411_ATTRIBUTE_INVALID_ARGUMENT,
          `Attribute @packed takes no arguments; got ${attr.args.length}`,
          attr.span,
        );
      }
      return;
    }
    if (name === "align") {
      this.validateAlign(attr);
      return;
    }
    if (name === "derive") {
      this.validateDerive(attr);
      return;
    }
    if (name === "intrinsic") {
      this.validateIntrinsic(attr);
      return;
    }
    if (name === "borrowstrip") {
      // Must be used in conjunction with `@intrinsic`.
      const allAttrs: readonly Attribute[] = this.declAttributes(decl);
      let hasIntrinsic: boolean = false;
      for (const other of allAttrs) {
        if (other.name === "intrinsic") {
          hasIntrinsic = true;
          break;
        }
      }
      if (!hasIntrinsic) {
        this.emitError(
          E0410_ATTRIBUTE_INVALID_TARGET,
          `Attribute @borrowstrip must be used in conjunction with @intrinsic`,
          attr.span,
        );
      }
      return;
    }
    if (name === "implicit_unquote") {
      // Must be on a `meta fun` declaration.
      if (decl.kind !== "Fun") {
        this.emitError(
          E0410_ATTRIBUTE_INVALID_TARGET,
          `Attribute @implicit_unquote is only valid on meta fun declarations; got ${decl.kind}`,
          attr.span,
        );
        return;
      }
      const funDecl: FunDecl = decl;
      let isMeta: boolean = false;
      for (const m of funDecl.modifiers) {
        if (m.kind === "Meta") {
          isMeta = true;
          break;
        }
      }
      if (!isMeta) {
        this.emitError(
          E0410_ATTRIBUTE_INVALID_TARGET,
          `Attribute @implicit_unquote is only valid on meta fun declarations; the function lacks the meta modifier`,
          attr.span,
        );
      }
      return;
    }
    // `inline`, `noinline`, `nodiscard`: no arguments expected.
    if (name === "allow") {
      this.validateAllow(attr);
      return;
    }
    if (name === "inline" || name === "noinline" || name === "nodiscard") {
      if (attr.args.length !== 0) {
        this.emitError(
          E0411_ATTRIBUTE_INVALID_ARGUMENT,
          `Attribute @${name} takes no arguments; got ${attr.args.length}`,
          attr.span,
        );
      }
      return;
    }
    // Spec §13.2: "Unknown annotations are compile errors unless provided
    // by imported meta packages." A meta package provides an attribute by
    // declaring a `meta fun` with the attribute's name — i.e. a macro-
    // namespace binding reachable from this module's scope chain. Names
    // that resolve there are meta-provided and accepted; everything else
    // is a compile error (previously silently accepted).
    void isInterface;
    void isTypeAlias;
    if (this.resolveMacroName !== null && this.resolveMacroName(name)) {
      return;
    }
    this.emitError(
      E0410_ATTRIBUTE_INVALID_TARGET,
      `unknown attribute @${name}: not a compiler-recognized annotation and not provided by an imported meta package (Spec §13.2)`,
      attr.span,
    );
  }

  /**
   * Validate `@allow(unused)`.
   *
   * Spec §14.5.2 requires unused-name warnings unless they are explicitly
   * silenced. The only lint name accepted here is `unused`.
   *
   * @param attr - The attribute AST node.
   */
  private validateAllow(attr: Attribute): void {
    if (attr.args.length === 0) {
      this.emitError(
        E0411_ATTRIBUTE_INVALID_ARGUMENT,
        "Attribute @allow requires a lint name, such as `unused`",
        attr.span,
      );
      return;
    }
    for (const arg of attr.args) {
      const lintName: string | null =
        arg.kind === "Path" && arg.path.segments.length === 1 ? arg.path.segments[0]!.name : null;
      if (lintName !== "unused") {
        this.emitError(
          E0411_ATTRIBUTE_INVALID_ARGUMENT,
          lintName !== null
            ? `Attribute @allow does not recognize lint "${lintName}"; the supported lint is \`unused\``
            : "Attribute @allow arguments must be lint names, such as `unused`",
          arg.span,
        );
      }
    }
  }

  /**
   * Validate `@repr(C)` and `@repr(transparent)`.
   *
   * Per Spec §13.2:
   *  - `@repr(C)` is valid on struct / enum / union declarations.
   *  - `@repr(transparent)` requires the struct to have exactly one
   *    non-ZST field.
   *
   * @param attr - The attribute AST node.
   * @param decl - The declaration the attribute is attached to.
   */
  private validateRepr(attr: Attribute, decl: Decl): void {
    if (attr.args.length !== 1) {
      this.emitError(
        E0411_ATTRIBUTE_INVALID_ARGUMENT,
        `Attribute @repr expects exactly one argument (C or transparent); got ${attr.args.length}`,
        attr.span,
      );
      return;
    }
    const arg = attr.args[0]!;
    // The argument must be a path expression with a single segment
    // naming either `C` or `transparent`.
    if (arg.kind !== "Path") {
      this.emitError(
        E0411_ATTRIBUTE_INVALID_ARGUMENT,
        `Attribute @repr expects an identifier argument (C or transparent)`,
        attr.span,
      );
      return;
    }
    const argName: string = arg.path.segments[0]?.name ?? "";
    if (argName !== "C" && argName !== "transparent") {
      this.emitError(
        E0411_ATTRIBUTE_INVALID_ARGUMENT,
        `Attribute @repr expects C or transparent; got "${argName}"`,
        attr.span,
      );
      return;
    }
    if (argName === "transparent" && decl.kind === "Struct") {
      const structDecl: StructDecl = decl;
      // Verify the struct has at least one field. Precise zero-sized
      // type (ZST) detection — required to enforce the "exactly one
      // non-ZST field" rule — is performed during MIR lowering (Phase 8)
      // when concrete field layouts are available. At the signature
      // level, we accept any non-empty struct.
      const fieldCount: number = structDecl.fields === null ? 0 : structDecl.fields.length;
      const tupleCount: number =
        structDecl.tupleFields === null ? 0 : structDecl.tupleFields.length;
      if (fieldCount + tupleCount === 0) {
        this.emitError(
          E0411_ATTRIBUTE_INVALID_ARGUMENT,
          `Attribute @repr(transparent) requires the struct to have at least one field`,
          attr.span,
        );
      }
    }
  }

  /**
   * Validate `@align(N)`. `N` must be a non-zero power of 2.
   *
   * @param attr - The attribute AST node.
   */
  private validateAlign(attr: Attribute): void {
    if (attr.args.length !== 1) {
      this.emitError(
        E0411_ATTRIBUTE_INVALID_ARGUMENT,
        `Attribute @align expects exactly one integer argument; got ${attr.args.length}`,
        attr.span,
      );
      return;
    }
    const arg = attr.args[0]!;
    if (arg.kind !== "IntLit") {
      this.emitError(
        E0411_ATTRIBUTE_INVALID_ARGUMENT,
        `Attribute @align expects an integer argument`,
        attr.span,
      );
      return;
    }
    const n: bigint = arg.value;
    if (n <= 0n) {
      this.emitError(
        E0411_ATTRIBUTE_INVALID_ARGUMENT,
        `Attribute @align(N) requires N to be a positive power of 2; got ${n.toString()}`,
        attr.span,
      );
      return;
    }
    // Power-of-2 check: (n & (n - 1n)) must be 0.
    const isPow2: boolean = (n & (n - 1n)) === 0n;
    if (!isPow2) {
      this.emitError(
        E0411_ATTRIBUTE_INVALID_ARGUMENT,
        `Attribute @align(N) requires N to be a power of 2; got ${n.toString()}`,
        attr.span,
      );
    }
  }

  /**
   * Validate `@derive(...)`. Each argument must name an auto-derivable
   * interface.
   *
   * @param attr - The attribute AST node.
   */
  private validateDerive(attr: Attribute): void {
    if (attr.args.length === 0) {
      this.emitError(
        E0411_ATTRIBUTE_INVALID_ARGUMENT,
        `Attribute @derive expects at least one interface name`,
        attr.span,
      );
      return;
    }
    for (const arg of attr.args) {
      if (arg.kind !== "Path") {
        this.emitError(
          E0411_ATTRIBUTE_INVALID_ARGUMENT,
          `Attribute @derive expects identifier arguments`,
          attr.span,
        );
        continue;
      }
      const name: string = arg.path.segments[0]?.name ?? "";
      if (!AUTO_DERIVABLE_INTERFACES.has(name)) {
        this.emitError(
          E0412_DERIVE_NOT_AUTO_DERIVABLE,
          `Interface "${name}" cannot be auto-derived via @derive; only the standard prelude interfaces (Copy, Duplicate, Finalizer, Equatable, Debug, Display, Default, RuntimeInfo) are auto-derivable`,
          attr.span,
        );
      }
    }
  }

  /**
   * Validate `@intrinsic("op")`. The op must be a recognized C
   * operator or compiler builtin.
   *
   * @param attr - The attribute AST node.
   */
  private validateIntrinsic(attr: Attribute): void {
    if (attr.args.length !== 1) {
      this.emitError(
        E0411_ATTRIBUTE_INVALID_ARGUMENT,
        `Attribute @intrinsic expects exactly one string argument; got ${attr.args.length}`,
        attr.span,
      );
      return;
    }
    const arg = attr.args[0]!;
    // `@intrinsic(#{op_expr})` — the argument is an unquote expression
    // whose value is not known until meta expansion (Phase 6). We accept
    // it without validation; the actual op string is resolved when the
    // MetaVM evaluates the unquote.
    if (arg.kind === "Unquote") {
      return;
    }
    if (arg.kind !== "StringLit") {
      this.emitError(
        E0411_ATTRIBUTE_INVALID_ARGUMENT,
        `Attribute @intrinsic expects a string literal or unquote argument`,
        attr.span,
      );
      return;
    }
    const op: string = arg.value;
    if (!RECOGNIZED_INTRINSIC_OPS.has(op)) {
      this.emitError(
        E0413_INTRINSIC_UNKNOWN_OP,
        `Attribute @intrinsic("${op}") names an unknown operation; the op must be a recognized C operator or compiler builtin`,
        attr.span,
      );
    }
  }

  /**
   * Validate the `where` clauses attached to a declaration. Each
   * `Bound` clause's LHS should be a single-segment path (a type
   * variable); each `Equality` clause's LHS and RHS should resolve to
   * types.
   *
   * For Phase 5, we perform only syntactic validation: we check that
   * `Bound` clauses have a single-segment path LHS. Full semantic
   * validation (resolving the LHS to a generic param of the enclosing
   * item, and the RHS to an interface type) is performed by the
   * signature checker when it resolves the type.
   *
   * @param decl - The declaration to validate.
   */
  private validateWhereClauses(decl: Decl): void {
    const clauses: readonly WhereClause[] = this.collectWhereClauses(decl);
    for (const c of clauses) {
      if (c.kind === "Bound") {
        // The LHS should be a single-segment path (a type variable).
        if (c.lhs.kind !== "Path" || c.lhs.path.segments.length !== 1) {
          this.emitError(
            E0414_WHERE_BOUND_UNKNOWN_TYPEVAR,
            `where clause LHS must be a single-segment type-variable path; got a ${c.lhs.kind} type`,
            c.lhs.span,
          );
        }
      }
    }
  }

  /**
   * Collect the `where` clauses attached to a declaration.
   *
   * @param decl - The declaration.
   * @returns The list of where clauses (possibly empty).
   */
  private collectWhereClauses(decl: Decl): readonly WhereClause[] {
    if (decl.kind === "Fun") {
      return decl.whereClauses;
    }
    if (decl.kind === "Conform" || decl.kind === "Extend") {
      return decl.whereClauses;
    }
    return [];
  }

  /**
   * Return the attributes attached to a declaration. Returns an empty
   * array for declarations that do not carry attributes (`ErrorDecl`).
   *
   * @param decl - The declaration.
   * @returns The attribute list (possibly empty).
   */
  private declAttributes(decl: Decl): readonly Attribute[] {
    if (decl.kind === "ErrorDecl") {
      return [];
    }
    return decl.attributes;
  }

  /**
   * Emit a signature-error diagnostic.
   *
   * @param code    - The diagnostic code.
   * @param message - The human-readable message.
   * @param span    - The source span of the offending construct.
   */
  private emitError(code: string, message: string, span: SourceSpan): void {
    this.errors.push({
      code,
      message,
      span,
      defId:
        this.defId === null ? null : (this.defId as unknown as import("../common/Symbol").DefId),
    });
  }
}

// Re-export the unresolved-type diagnostic code for downstream phases.
export { E0417_UNRESOLVED_TYPE };
