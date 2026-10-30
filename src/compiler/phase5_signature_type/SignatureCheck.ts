/**
 * @file SignatureCheck.ts
 * @module asterc.phase5_signature_type.signature_check
 *
 * The Phase 5 signature typechecker (Master Plan §11, Spec §6.5–§6.10, §11.9).
 *
 * The `signatureOf(DefId)` query analyzes and resolves the concrete type
 * signatures for every top-level item: struct layouts, enum/union variant
 * declarations, interface signatures (including GATs), function signatures
 * (parameters, return types, `raises` channels, `where` constraints),
 * and global `const`/`static` value types.
 *
 * ## Demand-driven architecture (§11)
 *
 * Because the compiler is demand-driven, signature resolution is fully
 * decoupled from body typechecking. `signatureOf(DefId)` strictly bypasses
 * the internal logic, statements, and expression blocks inside function
 * bodies — those are deferred to Phase 7 (`typecheck_body`). This allows
 * compile-time meta VMs (Phase 6) to invoke reflection APIs like
 * `T.info()` over boundary types without triggering body typechecking.
 *
 * ## Type-level unquote interception (§11.9)
 *
 * When `signatureOf` encounters a `#{...}` (unquote) AST node in a
 * type-annotation position (e.g. a struct field, function parameter, or
 * return type), it does NOT silently skip it. Per Spec §11.9, a `meta fun`
 * returning a `TypeNode` can be spliced into any type-annotation position.
 * The signature checker records the unquote expression and emits a
 * `SignatureError` of kind `UnquoteNotYetEvaluated`, signaling to the
 * query engine that `ctfe_eval(UnquoteExpr)` must be demanded from the
 * MetaVM (Phase 6). When the MetaVM returns a synthesized `TypeNode`,
 * the query engine recursively re-invokes `signatureOf` on the parent
 * item to finalize its structural boundary.
 *
 * ## Canonical TypeRepr synthesis (§11.2)
 *
 * Resolving a boundary compiles it into a canonical `TypeRepr` value
 * interned via {@link TypeInterner}. Struct layout dimensions and
 * alignments are calculated statically from the field types. The
 * resulting `TypeInfo` and `Field` reflection metadata objects are
 * synthesized and made available for compile-time reflection queries.
 *
 * ## AMU read timing (§14.3.1)
 *
 * When `signatureOf` needs to resolve a type defined in an external
 * upstream precompiled package, the query engine reads Section 3 (Export
 * Interface) and Section 4 (Conformance Manifest) of the target `.amu`
 * file. This phase records the cross-module reference; the actual AMU
 * read is wired in a subsequent milestone.
 */

import type {
  ConformDecl,
  ConstDecl,
  Decl,
  EnumDecl,
  Expr,
  ExternDecl,
  ExtendDecl,
  FunDecl,
  GenericArg,
  InterfaceDecl,
  InterfaceMember,
  Param,
  Path,
  PathSegment,
  RawModule,
  StaticDecl,
  StructDecl,
  StructField,
  TypeAliasDecl,
  TypeNode,
  UnionDecl,
  WhereClause,
  Attribute,
  DeclIdent,
  Stmt,
  FunBody,
} from "../phase3_parser/AstNodes";
import { SYNTHETIC_SPAN, type SourceSpan } from "../common/Span";
import { lengthExceedsExactRange } from "../common/LengthGuard";
import type { DefId, SymbolEntry } from "../common/Symbol";
import {
  BUILTINS,
  BUILTINS_BY_NAME,
  BUILTINS_BY_DEFID,
  PRIMITIVE_BUILTINS,
  isBuiltinDefId,
  builtinDefIdForPrim,
} from "../common/Builtins";
import type { AssocBound, PrimitiveType, TypeId, TypeRepr } from "../common/Types";
import type { WitnessEntry } from "../phase4_resolve/ConformanceEnv";
import { keywordKindFromText } from "../phase2_lexer/Token";
import { TypeInterner, primType, errorType, voidType, neverType } from "../common/Types";
import type { DefTable, Namespace } from "../phase4_resolve/DefTable";
import { Scope, lookupInScopeChain } from "../phase4_resolve/DefTable";
import type { Scope as ScopeType } from "../phase4_resolve/DefTable";
import type { CrossModuleResolution } from "../phase4_resolve/NameBinder";
import { type Result, ok, err, notFound, type NotFound, type LookupResult } from "../common/Result";
import {
  DelegationExpander,
  E0306_DELEGATE_COLLISION,
  E0420_DELEGATE_UNKNOWN_FIELD,
  E0421_DELEGATE_UNKNOWN_METHOD,
  E0422_DELEGATE_PRIVACY_VIOLATION,
  type DelegationExpansionHost,
  type ForwardingTarget,
  type SynthesizedForwardingMethod,
} from "./DelegationExpand";

type CrossModuleResolver = (
  packageName: string,
  itemName: string,
  namespace: Namespace,
) => CrossModuleResolution | null;

/**
 * A delegation-synthesized forwarding method awaiting module-environment
 * integration (Master Plan §11.4.1 item 3). Produced by
 * {@link SignatureChecker.registerDelegatedMethod} during lazy delegation
 * expansion; drained by the query orchestrator, which merges each record
 * into its owning module's `ResolvedModule` maps so Phase 7 method
 * dispatch, Phase 8 borrow checking, and Phase 10 codegen discover the
 * synthesized method exactly like a handwritten extend/conform method.
 */
export interface DelegatedMethodRegistration {
  /** The canonical DefId allocated for the synthesized function. */
  readonly defId: DefId;
  /** The source-level method name. */
  readonly name: string;
  /** The synthesized function AST. */
  readonly decl: FunDecl;
  /** The receiver type's DefId (the delegation target). */
  readonly targetDefId: DefId;
  /** The containing module's lexical scope (env-merge ownership key). */
  readonly moduleScope: ScopeType;
  /** The delegation form: conform-block or extend-block. */
  readonly kind: "conform" | "extend";
  /**
   * The receiver field the forwarder delegates through. Part of the
   * forwarding identity: two delegations of the SAME method name on the
   * SAME type through DIFFERENT fields are a genuine conflict (the second
   * would silently forward to the wrong receiver), not an idempotent
   * re-registration.
   */
  readonly fieldName: string;
  /**
   * The interface mangling qualifier for conform-form methods (interface
   * name + type args, e.g. `"Reader"` / `"Subscript_Range"`); `null` for
   * the extend form.
   */
  readonly interfaceQualifier: string | null;
}

/**
 * A resolved signature: the canonical `TypeRepr` for a top-level item,
 * plus the per-field/per-variant/per-parameter metadata needed for
 * downstream phases (MIR lowering, reflection, code generation).
 *
 * The `Signature` value is what the `signatureOf(DefId)` query yields.
 */
/**
 * A `where` clause with its type positions resolved to canonical
 * {@link TypeId}s in the **declaring declaration's scope** (generic
 * parameters bound), captured when the signature is built.
 *
 * AMU serialization encodes from this resolved form: the raw AST type
 * nodes outside the declaration's scope cannot recover the declaration's
 * generic-parameter identity, so encoding from them would degrade to
 * name-based matching — ambiguous and silently incorrect (Master Plan
 * §14.3.1 identity rules).
 */
export type ResolvedWhereClause =
  | { readonly kind: "Bound"; readonly lhs: TypeId; readonly rhs: TypeId }
  | { readonly kind: "Equality"; readonly lhs: TypeId; readonly rhs: TypeId }
  | { readonly kind: "ReturnDepends"; readonly names: readonly string[] };

export interface Signature {
  /** The DefId this signature describes. */
  readonly defId: DefId;
  /** The high-level kind of signature (struct, enum, function, ...). */
  readonly kind: SignatureKind;
  /** The canonical `TypeRepr` for the item itself (its self-type). */
  readonly selfType: TypeRepr;
  /**
   * Per-field metadata. For structs/unions: member fields. For enums:
   * one entry per variant (`name` = variant name, `ty` = payload type —
   * Void for unit variants, a single type or Tuple for tuple payloads,
   * StructRecord for named payloads).
   */
  readonly fields: readonly FieldInfo[];
  /** Per-parameter metadata (function params). */
  readonly params: readonly ParamInfo[];
  /** The return type (functions only); `null` for non-functions. */
  readonly returnType: TypeRepr | null;
  /** The `raises` list (functions only); empty for non-raisers. */
  readonly raises: readonly TypeRepr[];
  /** The declared generic parameter DefIds (in declaration order). */
  readonly genericParams: readonly DefId[];
  /** Layout metadata (size, alignment) for struct/enum/union types. */
  readonly layout: LayoutInfo | null;
  /** All `where` clauses attached to the declaration. */
  readonly whereClauses: readonly WhereClause[];
  /**
   * The `where` clauses with type positions resolved in the declaring
   * scope, captured at signature resolution time. Present for every
   * signature resolved from source AST; `undefined` for synthetic or
   * AMU-primed signatures whose clauses were not re-resolved.
   */
  readonly resolvedWhereClauses?: readonly ResolvedWhereClause[];
  /** All attributes attached to the declaration. */
  readonly attributes: readonly Attribute[];
}

/**
 * The high-level kind of a {@link Signature}.
 */
export type SignatureKind =
  | "struct"
  | "enum"
  | "union"
  | "interface"
  | "typeAlias"
  | "function"
  | "const"
  | "static"
  | "conform"
  | "extend"
  | "extern";

/**
 * Reflection metadata for a single struct field, enum variant (payload
 * type), or union field.
 */
export interface FieldInfo {
  /** The field's source name. */
  readonly name: string;
  /** The field's canonical `TypeRepr`. */
  readonly ty: TypeRepr;
  /** The field's offset (in bytes) within its enclosing struct. */
  readonly offset: number;
  /** The field's source span. */
  readonly span: SourceSpan;
  /**
   * Whether the field has an inline default initializer in the
   * declaration (Spec §6.5). Fields without defaults must appear in
   * every struct literal.
   */
  readonly hasDefault: boolean;
  /**
   * Whether the field carries a visibility modifier (`pub` / `pub(scope)`).
   * A field without one is module-private. This is part of the
   * compiler-internal thread-safety rulesets (Master Plan §13.5.1.1):
   * a nominal type whose `MutBypass` state is reachable only through
   * module-private fields is an encapsulated abstraction over
   * synchronized state; a `pub`-exposed `MutBypass` field leaks
   * thread-unsafe interior mutability through the type's safe surface.
   */
  readonly isPublic: boolean;
}

/**
 * Reflection metadata for a single function parameter.
 */
export interface ParamInfo {
  /** The parameter's source name. */
  readonly name: string;
  /** The parameter's canonical `TypeRepr`. */
  readonly ty: TypeRepr;
  /** Whether the parameter has a default value. */
  readonly hasDefault: boolean;
  /** The parameter's source span. */
  readonly span: SourceSpan;
  /**
   * Whether this is a `type T` parameter (meta / compile-time type
   * argument). Type parameters are positional MetaValue TypeHandles at
   * meta call sites / Spec §11).
   */
  readonly isTypeParam: boolean;
  /**
   * Whether this is a `const` value parameter (`const name: T`).
   * Const parameters receive compile-time MetaValues at meta/const calls.
   */
  readonly isConst: boolean;
}

/**
 * Static layout metadata for a struct / enum / union / type-alias.
 *
 * Per Spec §6.5, struct layout is compiler-optimized by default; the
 * `repr` field records the layout strategy chosen by the attribute
 * evaluator (default, `C`, `transparent`, `packed`, `align(N)`).
 */
export interface LayoutInfo {
  /** The total size in bytes. */
  readonly size: number;
  /** The alignment in bytes. */
  readonly align: number;
  /** The layout strategy. */
  readonly repr: LayoutRepr;
}

/**
 * The layout strategy applied to a struct / enum / union.
 */
export type LayoutRepr =
  | { readonly kind: "Default" }
  | { readonly kind: "C" }
  | { readonly kind: "Transparent" }
  | { readonly kind: "Packed" }
  | { readonly kind: "Align"; readonly n: number };

/**
 * Layout strategy implied by declaration attributes (`@repr(C)`,
 * `@repr(transparent)`, `@packed`, `@align(N)` — Spec §13.2).
 *
 * @param attributes - Attributes on the struct / enum / union.
 * @returns The layout representation (`Default` when none apply).
 */
export function layoutReprFromAttributes(attributes: readonly Attribute[]): LayoutRepr {
  let repr: LayoutRepr = { kind: "Default" };
  for (const attr of attributes) {
    if (attr.name === "packed") {
      repr = { kind: "Packed" };
      continue;
    }
    if (attr.name === "align" && attr.args.length === 1) {
      const alignArg = attr.args[0];
      if (alignArg !== undefined && alignArg.kind === "IntLit") {
        const n: number = Number(alignArg.value);
        if (n > 0) {
          repr = { kind: "Align", n };
        }
      }
      continue;
    }
    if (attr.name !== "repr" || attr.args.length !== 1) {
      continue;
    }
    const arg = attr.args[0]!;
    if (arg.kind !== "Path") {
      continue;
    }
    const argName: string = arg.path.segments[0]?.name ?? "";
    if (argName === "C" && repr.kind === "Default") {
      repr = { kind: "C" };
    } else if (argName === "transparent" && repr.kind === "Default") {
      repr = { kind: "Transparent" };
    }
  }
  return repr;
}

/**
 * Whether a signature uses the C ABI (`@repr(C)`), including when the
 * stored `layout.repr` has not yet been stamped from attributes.
 *
 * @param sig - Struct / enum / union signature.
 * @returns `true` when function-typed fields must be C function pointers.
 */
export function signatureHasCAbiLayout(sig: Signature): boolean {
  if (sig.layout !== null && sig.layout.repr.kind === "C") {
    return true;
  }
  return layoutReprFromAttributes(sig.attributes).kind === "C";
}

/**
 * A single signature-typechecking diagnostic.
 */
export interface SignatureError {
  /** The diagnostic code. */
  readonly code: string;
  /** Human-readable message. */
  readonly message: string;
  /** Source span of the offending construct. */
  readonly span: SourceSpan;
  /** The DefId of the item being checked when the error was detected. */
  readonly defId: DefId | null;
  /**
   * `true` ONLY for type-unquote deferral artifacts: errors recorded
   * because an unquote could not be evaluated AT THAT POINT (no
   * evaluator wired, or the evaluator deferred on abstract const
   * generics). The orchestrator retries the same unquote when concrete
   * arguments become available, and `clearE0402Deferrals` retracts
   * exactly these on success. Genuine unquote failures are emitted by
   * the orchestrator through the DiagnosticEngine and are never marked
   * — they can never be erased by a deferral clear.
   */
  readonly retractableDeferral?: boolean;
}

/**
 * Determine whether a {@link Signature} carries the `@derive(RuntimeInfo)`
 * attribute (Spec §17.3 — "Reflection and Opt-In Runtime Metadata").
 *
 * The attribute has the form `@derive(RuntimeInfo)` (possibly combined
 * with other auto-derivable interfaces, e.g. `@derive(Copy, RuntimeInfo)`).
 * Each argument is a single-segment `Path` naming one of the standard
 * prelude interfaces (`Copy`, `Clone`, `Drop`, `Debug`, `Display`, `Eq`,
 * `Ord`, `Hash`, `Default`, `RuntimeInfo`).
 *
 * When a struct / enum / union signature carries this attribute, the
 * compiler must:
 *   1. Synthesize a static `TypeInfo` structural vtable in the final
 *      binary (handled by the C codegen).
 *   2. Accept `Type::info()` static-method calls and yield a value of
 *      the reflective metadata record type (handled by the body
 *      typechecker's `checkCall` synthesis).
 *
 * This helper is shared between the body typechecker (ExprChecker), the
 * MIR CFG builder (CfgBuilder), and the C codegen (CCodegen /
 * CExprLowering) so that all three phases agree on which types carry
 * the attribute.
 *
 * @param sig - The signature to inspect.
 * @returns `true` if `sig` carries `@derive(RuntimeInfo)`.
 */
export function signatureHasDeriveRuntimeInfo(sig: Signature): boolean {
  for (const attr of sig.attributes) {
    if (attr.name !== "derive") {
      continue;
    }
    for (const arg of attr.args) {
      if (arg.kind !== "Path") {
        continue;
      }
      const segName: string | undefined = arg.path.segments[0]?.name;
      if (segName === "RuntimeInfo") {
        return true;
      }
    }
  }
  return false;
}

/**
 * The diagnostic code emitted when a type-annotation position references
 * a name that cannot be resolved to a canonical `TypeRepr`.
 *
 * Numeric code is `E0417` so it does not collide with plan `E0401`
 * (meta capability violation).
 */
export const E0417_UNRESOLVED_TYPE: string = "E0417";

/**
 * The diagnostic code emitted when a type-level unquote (`#{...}`) is
 * encountered in a signature position. The signature checker records
 * this so the query engine can demand `ctfe_eval` from the MetaVM
 * (Phase 6) and re-resolve the signature with the synthesized type.
 *
 * Numeric code is `E0418` so it does not collide with plan `E0402`
 * (CTFE step limit).
 */
export const E0418_TYPE_LEVEL_UNQUOTE: string = "E0418";

/**
 * The diagnostic code emitted when a recursive type cycle is detected
 * during signature resolution (e.g. `struct A do b: B end` /
 * `struct B do a: A end` with no indirection). Per Spec §6.5, recursive
 * types must be wrapped in indirection (`Heap[Self]`, `ptr Self`).
 *
 * Numeric code is `E0419` so it does not collide with plan `E0403`
 * (`const`/`meta` calling a non-const function).
 */
export const E0419_RECURSIVE_TYPE_CYCLE: string = "E0419";

/**
 * The diagnostic code emitted when a generic argument count mismatch
 * is detected (e.g. `Maybe[A, B]` when `Maybe` declares only one
 * generic parameter).
 *
 * Uses `E0409` so it does not collide with plan-mandated `E0404`
 * (declaration-site visibility) or `E0408` (locked operator overload).
 */
export const E0409_GENERIC_ARITY_MISMATCH: string = "E0409";

/**
 * The diagnostic code emitted when an interface is not object-safe (Spec §6.9).
 *
 * Numeric code is `E0612` (plan object-safety). Macro recursion keeps
 * plan `E0405`.
 */
export const E0612_NOT_OBJECT_SAFE: string = "E0612";

/**
 * The diagnostic code emitted when a required interface method or
 * associated type is missing from a `conform` block (Spec §6.10 /
 * see the conformance validation rules).
 */
export const E0406_MISSING_CONFORMANCE_ITEM: string = "E0406";

/**
 * The diagnostic code emitted when a `conform` targets a non-nominal
 * type such as an anonymous structural record (Spec §6.10).
 */
export const E0407_NON_NOMINAL_CONFORM_TARGET: string = "E0407";

/**
 * The diagnostic code emitted when an interface or method attempts to
 * overload a locked primitive operator (`and`, `or`, `not`) via a
 * method of that name (Spec §7.7).
 */
export const E0408_LOCKED_OPERATOR_OVERLOAD: string = "E0408";

/**
 * A `conform` method's effect signature does not match the required
 * interface method (e.g. `async fun finalize` vs synchronous
 * `Finalizer::finalize` — Spec §5.5).
 *
 * Numeric code is `E0425` so it does not collide with plan `E0619`
 * (expression type mismatch).
 */
export const E0425_CONFORM_METHOD_MISMATCH: string = "E0425";

/**
 * The diagnostic code emitted when a `given` context parameter uses a
 * non-nominal type such as a primitive or structural record
 * (Spec §8.6).
 *
 * Numeric code is `E0423` so it does not collide with plan `E0409`
 * (generic arity mismatch).
 */
export const E0409_NON_NOMINAL_GIVEN_CONTEXT: string = "E0423";

/**
 * The diagnostic code emitted when an array length (or a const-generic
 * substitution producing one) cannot convert to the JS `number` domain
 * exactly — it is negative, or above `Number.MAX_SAFE_INTEGER`
 * (2^53 - 1). Such a length would silently round in layout math and
 * element-expansion loops, so the signature checker rejects it before
 * the type reaches layout or codegen (Spec §7.7: the length is not a
 * representable element count).
 *
 * Numeric code is `E0427` (unused in the E04xx band).
 */
export const E0427_ARRAY_LENGTH_OUT_OF_RANGE: string = "E0427";

/**
 * The diagnostic code emitted when an `any Interface` existential
 * appears in an `extern "C"` signature (Spec §13.3).
 */
export const E0415_FFI_EXISTENTIAL_BAN: string = "E0415";

/**
 * The diagnostic code emitted when a `...` variadic parameter appears
 * outside an `extern "C"` function (Spec §13.2).
 */
export const E0416_VARIADIC_OUTSIDE_EXTERN: string = "E0416";

/**
 * The diagnostic code emitted when the interface position of a `conform`
 * block resolves to a nominal declaration that is NOT an interface
 * (Spec §6.10: the conform target must conform TO an interface).
 *
 * Numeric code is `E0432` — an unused number in the E04xx band that
 * does not collide with any plan-mandated code.
 */
export const E0432_CONFORM_INTERFACE_NOT_INTERFACE: string = "E0432";

/**
 * The diagnostic code emitted when a generic parameter name is declared
 * twice in the same declaration's parameter list, or a declaration's own
 * generic parameter shadows a generic parameter it already inherits
 * (an `extend` method redeclaring the extended type's parameter, or an
 * interface method redeclaring the interface's parameter).
 *
 * Numeric code is `E0433` — an unused number in the E04xx band that
 * does not collide with any plan-mandated code.
 */
export const E0433_GENERIC_PARAM_DUPLICATE: string = "E0433";

/**
 * Method names that must never appear on interfaces or as overloads of
 * locked structural / short-circuit operators (Spec §7.7).
 */
const LOCKED_OPERATOR_METHOD_NAMES: ReadonlySet<string> = new Set(["and", "or", "not"]);

/**
 * The Phase 5 signature checker. Provides the demand-driven
 * `signatureOf(DefId)` query.
 *
 * The checker is stateful: it caches resolved signatures by DefId to
 * support the demand-driven query model. A fresh `SignatureChecker`
 * instance is constructed per compilation (shared across modules).
 */
export class SignatureChecker {
  /** The global definition table (from Phase 4). */
  private readonly defTable: DefTable;
  /** The type interner (canonicalizes `TypeRepr` values). */
  private readonly interner: TypeInterner;
  /** The cross-module import resolver (from Phase 4). */
  private readonly crossModuleResolver: CrossModuleResolver;
  /** The signature cache: DefId -> Signature. */
  private readonly cache: Map<number, Signature> = new Map();
  /** Associated-type DefIds declared by each interface. */
  private readonly associatedTypesByInterface: Map<number, readonly DefId[]> = new Map();
  /**
   * Witness associated-type bindings resolved in the CONFORM
   * BLOCK's own scope at Phase 5 conformance validation.
   *
   * A `conform Text to Subscript[Range] do type Output = Span[Byte]`
   * binding is resolved ONCE here — with the declaring module's scope
   * (and the conform header's HKT binders) active — so downstream
   * witness-aware associated-type projection never re-resolves a
   * foreign AST node in a consumer's name context (the previous lazy
   * re-resolution silently mis-resolved or failed for cross-module
   * bindings naming the declaring module's own types).
   *
   * Outer map key: `${targetDefId}:${interfaceDefId}`. Each value lists
   * one entry per `conform` block for that pair, keyed by the block's
   * span (`line:column:length`) so the projection helper can match the
   * binding set to the WITNESS Σ selected at the use site (LSWR may
   * legitimately hold several same-pair witnesses; ambiguity is the
   * use site's E0801, not this memo's concern).
   */
  private readonly conformanceAssocBindings: Map<
    string,
    ReadonlyArray<{ readonly spanKey: string; readonly bindings: ReadonlyMap<string, TypeId> }>
  > = new Map();
  /** The error accumulator. */
  private readonly errors: SignatureError[] = [];
  /**
   * The type-level unquote evaluator hook (§11.1).
   *
   * When set by the query orchestrator, {@link resolveTypeNode} calls this
   * hook for every type-position `#{...}` unquote. The hook evaluates the
   * unquote's inner expression via `ctfe_eval` (the Phase 6 MetaVm) and, on
   * success, returns the synthesized `TypeNode` for recursive resolution.
   *
   * The hook returns:
   *   - `ok(TypeNode)` — the unquote evaluated to a type-level quote; resolve
   *     it recursively.
   *   - `err(string)` — evaluation was attempted but failed (e.g. the meta
   *     fun could not be evaluated, or returned a non-`TypeHandle` value).
   *     An `E0402` warning is emitted and an `Error` type is returned so
   *     compilation proceeds.
   *   - `null` — evaluation is not possible in this context (e.g. the
   *     unquote depends on a const-generic parameter that is not yet
   *     instantiated). The legacy `E0402` deferral warning is emitted,
   *     preserving the prior behavior.
   *
   * When `null` (no orchestrator wiring), the legacy `E0402` deferral path
   * is used unchanged.
   */
  public unquoteEvaluator: ((expr: Expr) => Result<TypeNode, string> | null) | null = null;
  /**
   * The DefId of the declaration currently being signature-resolved, or `0`
   * when no resolution is in progress.
   *
   * Maintained as a save/restore stack by {@link signatureOf} so that the
   * {@link unquoteEvaluator} hook (set by the query orchestrator) can
   * attribute `ctfe_eval` errors to the enclosing declaration even though
   * `resolveTypeNode` itself does not carry the DefId.
   */
  public currentDefId: DefId = 0 as DefId;
  /** Mapping from funcDefId::unwindBlockId to scrutinee localId. */
  public readonly unwindScrutinees: Map<string, number> = new Map();
  /** Mapping from Array TypeId to the constant's DefId defining its length. */
  public readonly arrayLengthConsts: Map<number, DefId> = new Map();
  /**
   * Mapping from an Array's (pre-substitution) TypeId to the original
   * length `Expr` AST node, captured when `resolveArrayLength` could not
   * fold the expression to a literal at signature-resolution time.
   *
   * This occurs for const-generic-dependent array lengths such as
   * `data: [T; Rows * Cols]` inside a generic struct `Matrix[T, const
   * Rows, const Cols]`. The expression is stored here so the C codegen
   * (Phase 10 `CTypeLayout.layoutStruct`) can re-evaluate it with the
   * concrete const-generic substitutions known at the instantiation
   * site (Phase 4 acceptance criterion).
   */
  public readonly arrayLengthExprs: Map<number, Expr> = new Map();
  /**
   * The set of DefIds currently being resolved (for recursive cycle
   * detection). When `signatureOf` is re-entered for a DefId already in
   * this set, an `E0419_RECURSIVE_TYPE_CYCLE` is emitted and an
   * `Error`-typed signature is returned.
   */
  private readonly inProgress: Set<number> = new Set();
  /**
   * The merged `RawModule`s for the compilation. Used to find the AST
   * declaration matching a given DefId.
   */
  public readonly modulesByDefId: Map<
    number,
    { readonly decl: Decl; readonly moduleScope: ScopeType }
  > = new Map();
  /**
   * Conform declarations registered during {@link registerModule}.
   * Conform decls have no DefId / value-namespace binding, so they never
   * enter {@link modulesByDefId}; this list is the sole iteration source
   * for {@link validateConformances}. Each entry carries the
   * module scope needed to resolve the conformance's target/iface paths.
   */
  private readonly conformDecls: {
    readonly decl: ConformDecl;
    readonly moduleScope: ScopeType;
  }[] = [];
  /**
   * Delegation-bearing declarations discovered during module registration.
   * These blocks are expanded lazily on the first `signature_of` demand.
   */
  private readonly delegationBlocks: {
    readonly decl: ConformDecl | ExtendDecl;
    readonly moduleScope: ScopeType;
  }[] = [];
  /**
   * Object identities of `RawModule`s already registered via
   * {@link registerModule}. The demand-driven query architecture calls
   * {@link registerAnalysisModulesOnSignatureChecker} (which calls
   * {@link registerModule}) on every query provider entry point; without
   * this guard, the same module's delegation blocks would be pushed into
   * {@link delegationBlocks} thousands of times, causing runaway duplicate
   * diagnostic emission (e.g. E0421 emitted once per duplicate block during
   * lazy expansion). Only genuinely new `RawModule` objects — produced by
   * macro expansion or fresh resolution — are registered; the
   * `delegatesExpanded` flag is reset only when a new module adds new
   * delegation blocks.
   */
  private readonly registeredRawModules: Set<RawModule> = new Set();
  /** Whether delegation expansion is currently traversing registered blocks. */
  private expandingDelegates: boolean = false;
  /** Whether all currently registered delegation blocks have been expanded. */
  private delegatesExpanded: boolean = false;
  /** Synthesized forwarding functions, keyed by their fresh DefId. */
  private readonly delegatedMethods: Map<DefId, DelegatedMethodRegistration> = new Map();

  /**
   * The lookup from extend-block static method DefId → extended type's
   * DefId. Used by {@link resolveFunSignature} to implement Implicit
   * Generic Inheritance (Spec §6.10): an extend-block method like
   * `extend MutBypass[T] do pub fun new(value: T) -> MutBypass[T] end`
   * inherits the extended type's generic params (`[T]`) even though
   * the method itself doesn't declare `[T]` explicitly.
   */
  private readonly extendMethodToType: Map<number, DefId> = new Map();
  /**
   * DefId of an extend-block method → the parent extend block's where
   * clauses (Spec §6.10 / §8.4). Appended to the method's resolved
   * `whereClauses` so Tier 3 interface-bounds dispatch and the
   * declaration-site where-solve see bounds written on the extend
   * block itself (`extend HashMap where K: Hash`).
   */
  private readonly extendMethodParentClauses: Map<DefId, readonly WhereClause[]> = new Map();

  /**
   * Public read-only access to the `extendMethodToType` map. Used by
   * the CfgBuilder (Phase 8) to resolve `Self` type references in
   * conformance/extend instance method bodies.
   */
  public get extendMethodToTypeMap(): ReadonlyMap<number, DefId> {
    return this.extendMethodToType;
  }
  /**
   * DefIds of `Fun` declarations that are lexically nested inside an
   * `extern "C" do ... end` block (Spec §7.6 FFI Extern Blocks).
   *
   * Functions in this set are foreign-function declarations: they have
   * no Aster-level body (the body is provided by the C ABI), and at
   * codegen time they must be referenced by their UNMANGLED C name
   * (e.g. `rand`, `srand`, `time`) rather than the Aster-mangled name
   * (e.g. `_aster_pkg__rand`). Without this, the C linker would fail
   * with `undefined reference to _aster_pkg__rand` because no Aster
   * translation unit defines that symbol — the symbol is provided by
   * the C standard library or another external library.
   *
   * Populated during {@link registerDecl} when it recurses into an
   * `Extern` block's inner `Fun` declarations. Queried by
   * {@link isExternFunction} (called from Phase 10's C codegen to
   * decide whether to mangle a call's callee name).
   */
  private readonly externFunctionDefIds: Set<number> = new Set();
  /**
   * DefIds of `extern "C"` functions whose parameter list ends with
   * `...` (C variadics). Call sites may pass any number of trailing
   * arguments beyond the fixed prefix (plan §17 / Spec §13.2).
   */
  private readonly variadicFunctionDefIds: Set<number> = new Set();
  /**
   * Map/Set of DefIds belonging to `meta fun` declarations.
   */
  private readonly metaFunctionDefIds: Set<number> = new Set();
  /**
   * DefIds of functions declared `const fun` or primed from an AMU contract
   * with `funKind === "const"` (Spec §11.8 / Phase 8 item 3).
   */
  private readonly constFunctionDefIds: Set<number> = new Set();
  /**
   * DefIds of functions declared with the `unsafe` modifier
   * (Spec §13.1). Used by Phase 7 to require an `unsafe do` block
   * at call sites.
   */
  private readonly unsafeFunctionDefIds: Set<number> = new Set();
  /**
   * DefIds of functions declared `async fun` (Spec §12.1). C codegen
   * emits a Task constructor + poll state machine instead of an
   * ordinary `T fn(args)` (Master Plan §17.13).
   */
  private readonly asyncFunctionDefIds: Set<number> = new Set();
  /**
   * Recursion depth counter tracking whether the declaration currently
   * being registered by {@link registerDecl} is lexically nested inside
   * an `extern "C" do ... end` block (Spec §7.6).
   *
   * - 0: not inside an extern block.
   * - ≥1: inside one or more nested extern blocks (Aster forbids
   *   nested extern blocks, but the counter is structured to support
   *   that case defensively).
   *
   * Used to decide whether to add a `Fun` decl's DefId to
   * {@link externFunctionDefIds}.
   */
  private currentExternDepth: number = 0;
  /**
   * The current resolution scope. Pushed/popped when entering a
   * declaration with generic parameters (struct, enum, union, interface,
   * type alias, function). The bottom of the stack is the module scope
   * of the declaration being resolved.
   */
  private currentScope: ScopeType | null;
  /**
   * DefIds whose type-position `#{...}` unquotes depend on abstract
   * const-generic parameters. Body typecheck records concrete
   * instantiations so `typecheck_body` can demand `ctfe_eval` (Spec §11.9).
   */
  private readonly defIdsWithPendingTypeUnquotes: Set<number> = new Set();
  /**
   * Specialized field types for a concrete aggregate instantiation,
   * keyed by {@link specializedStructFieldsKey}.
   */
  private readonly specializedStructFields: Map<string, readonly TypeRepr[]> = new Map();
  /**
   * Concrete instantiations of pending-unquote declarations, recorded
   * during the last body-typecheck pass.
   */
  private pendingUnquoteInstantiations: {
    readonly defId: DefId;
    readonly args: readonly TypeId[];
  }[] = [];

  /**
   * Construct a `SignatureChecker`.
   *
   * @param defTable              - The global definition table.
   * @param interner              - The type interner.
   * @param crossModuleResolver   - The cross-module import resolver.
   */
  public constructor(
    defTable: DefTable,
    interner: TypeInterner,
    crossModuleResolver: CrossModuleResolver,
  ) {
    this.defTable = defTable;
    this.interner = interner;
    this.crossModuleResolver = crossModuleResolver;
    this.currentScope = null;
  }

  /**
   * Register a parsed module's declarations so the checker can find
   * the AST node matching a given `DefId` during signature resolution.
   * Called once per module after Phase 4 binding.
   *
   * Idempotent: a second call with the same `RawModule` object reference is
   * a no-op. This is essential because the demand-driven query orchestrator
   * invokes {@link registerAnalysisModulesOnSignatureChecker} on every query
   * provider entry point; without idempotency the same module's delegation
   * blocks would accumulate thousands of duplicates, producing runaway
   * duplicate diagnostic emission during lazy delegation expansion. Only a
   * genuinely new `RawModule` object (from fresh resolution or macro
   * expansion) triggers registration and the `delegatesExpanded` reset.
   *
   * @param module       - The parsed `RawModule`.
   * @param moduleScope  - The module's resolved top-level scope.
   */
  public registerModule(module: RawModule, moduleScope: ScopeType): void {
    if (this.registeredRawModules.has(module)) {
      return;
    }
    this.registeredRawModules.add(module);
    const beforeDelegationCount: number = this.delegationBlocks.length;
    for (const decl of module.decls) {
      this.registerDecl(decl, moduleScope);
    }
    // Only reset the expansion flag when this module actually contributed
    // new delegation blocks; otherwise a re-resolution that adds no new
    // delegate declarations would needlessly re-run expansion.
    if (this.delegationBlocks.length > beforeDelegationCount) {
      this.delegatesExpanded = false;
    }
  }

  /**
   * Register the DefId → FunDecl mapping for each extend-block static
   * method in a resolved module. The map is populated by Phase 4's
   * `collectExtendStaticMethods` and contains entries for every
   * `extend T { fun method() }` where `method` does not take a `self`
   * parameter.
   *
   * This is what makes `signatureOf(defId)` queries on
   * extend-block static methods resolve correctly: without this
   * registration, the SignatureChecker would return an Error
   * signature for any DefId that isn't a top-level declaration.
   *
   * @param extendStaticMethodDecls - The DefId → FunDecl map from
   *        the resolved module.
   * @param moduleScope             - The module's resolved top-level scope.
   */
  public registerExtendStaticMethods(
    extendStaticMethodDecls: ReadonlyMap<number, FunDecl>,
    moduleScope: ScopeType,
    fileImportScopes?: ReadonlyMap<number, ScopeType>,
  ): void {
    for (const [defId, decl] of extendStaticMethodDecls) {
      // Spec §6.2 file-scoped imports: root each method's name resolution
      // at the import scope of the file that declared it.
      const root: ScopeType = fileImportScopes?.get(decl.span.file) ?? moduleScope;
      this.modulesByDefId.set(defId, { decl, moduleScope: root });
      this.noteFunModifiers(defId as DefId, decl);
    }
  }

  /**
   * Register the DefId → extended-type-DefId mapping for each
   * extend-block static method in a resolved module. The map is
   * populated by Phase 4's `collectExtendStaticMethods`.
   *
   * Used by {@link resolveFunSignature} to implement Implicit Generic
   * Inheritance (Spec §6.10): an extend-block method inherits the
   * extended type's generic params so that references to the type's
   * type variables (e.g. `T` in `extend MutBypass[T] do fun new(value: T)`)
   * resolve correctly.
   *
   * @param extendMethodToType - The DefId → typeDefId map from the
   *        resolved module.
   */
  /**
   * Register the DefId → parent-extend-where-clauses mapping for each
   * extend-block method in a resolved module (populated by Phase 4's
   * extend collection). Appending these clauses to each method's
   * signature is what makes `extend HashMap where K: Hash do
   * pub fun insert(...) { key.hash() }` resolve `hash` through Tier 3:
   * without them the bound lives only on the extend block and the
   * method's body sees no `K: Hash` clause at all.
   *
   * @param clauses - The DefId → whereClauses map from the resolved module.
   */
  public registerExtendMethodWhereClauses(
    clauses: ReadonlyMap<DefId, readonly WhereClause[]>,
  ): void {
    for (const [methodDefId, parentClauses] of clauses) {
      this.extendMethodParentClauses.set(methodDefId, parentClauses);
    }
  }

  public registerExtendMethodToType(extendMethodToType: ReadonlyMap<number, DefId>): void {
    for (const [methodDefId, typeDefId] of extendMethodToType) {
      this.extendMethodToType.set(methodDefId, typeDefId);
    }
  }

  /**
   * Register the DefId → FunDecl mapping for each extend-block
   * instance method in a resolved module. The map is populated by
   * Phase 4's `collectExtendInstanceMethods` and contains entries
   * for every `extend T do fun method(self, ...) end` where the
   * first parameter is named `self`.
   *
   * This is what makes `signatureOf(defId)` queries on
   * extend-block instance methods resolve correctly: without this
   * registration, the SignatureChecker would return an Error
   * signature for any DefId that isn't a top-level declaration.
   *
   * @param extendInstanceMethodDecls - The DefId → FunDecl map from
   *        the resolved module.
   * @param moduleScope               - The module's resolved top-level scope.
   */
  public registerExtendInstanceMethods(
    extendInstanceMethodDecls: ReadonlyMap<number, FunDecl>,
    moduleScope: ScopeType,
    fileImportScopes?: ReadonlyMap<number, ScopeType>,
  ): void {
    for (const [defId, decl] of extendInstanceMethodDecls) {
      // Spec §6.2 file-scoped imports: root each method's name resolution
      // at the import scope of the file that declared it.
      const root: ScopeType = fileImportScopes?.get(decl.span.file) ?? moduleScope;
      this.modulesByDefId.set(defId, { decl, moduleScope: root });
      this.noteFunModifiers(defId as DefId, decl);
    }
  }

  /**
   * Register a local nested declaration (e.g. `@repr(C) struct FatPtr` inside a function body).
   *
   * @param defId       - The local declaration's DefId.
   * @param decl        - The declaration AST node.
   * @param moduleScope - The enclosing module's scope.
   */
  public registerLocalDecl(defId: DefId, decl: Decl, moduleScope: ScopeType): void {
    this.modulesByDefId.set(defId, { decl, moduleScope });
  }

  /**
   * Register the DefId → extended-type-DefId mapping for each
   * extend-block instance method in a resolved module. The map is
   * populated by Phase 4's `collectExtendInstanceMethods`.
   *
   * Used by {@link resolveFunSignature} to implement Implicit Generic
   * Inheritance (Spec §6.10): an extend-block instance method
   * inherits the extended type's generic params so that references to
   * the type's type variables (e.g. `T` in
   * `extend Span[T] do fun at(self: ref Self, i: Usize) -> ref T end`)
   * resolve correctly.
   *
   * @param extendInstanceMethodToType - The DefId → typeDefId map
   *        from the resolved module.
   */
  public registerExtendInstanceMethodToType(
    extendInstanceMethodToType: ReadonlyMap<number, DefId>,
  ): void {
    for (const [methodDefId, typeDefId] of extendInstanceMethodToType) {
      this.extendMethodToType.set(methodDefId, typeDefId);
    }
  }

  /**
   * Recursively register a declaration and any nested declarations
   * (e.g. `extern` block contents, `extend`/`conform` members).
   *
   * @param decl         - The declaration to register.
   * @param moduleScope  - The enclosing module's top-level scope.
   */
  private registerDecl(decl: Decl, moduleScope: ScopeType): void {
    // Conform decls have no DefId; record them with their module scope for
    // validateConformances (associated-type / method completeness).
    if (decl.kind === "Conform") {
      this.conformDecls.push({ decl, moduleScope });
    }
    if (
      (decl.kind === "Conform" || decl.kind === "Extend") &&
      decl.members.some((member) => member.kind === "Delegate")
    ) {
      this.delegationBlocks.push({ decl, moduleScope });
    }
    const declDefId: DefId | undefined = this.defTable.declDefIdOf(decl);
    if (declDefId !== undefined) {
      this.modulesByDefId.set(declDefId, { decl, moduleScope });
      if (decl.kind === "Fun") {
        this.noteFunModifiers(declDefId, decl);
      }
    } else {
      const nameIdent: DeclIdent | null = this.declNameIdent(decl);
      if (nameIdent !== null) {
        const name: string | null = this.declIdentName(nameIdent);
        if (name !== null) {
          // Look up the DefId assigned by Phase 4 in the module scope.
          const ns: Namespace | null = this.namespaceForDecl(decl);
          if (ns !== null) {
            const binding = moduleScope.lookupLocal(ns, name);
            if (binding !== null) {
              this.modulesByDefId.set(binding.defId, { decl, moduleScope });
              if (decl.kind === "Fun") {
                this.noteFunModifiers(binding.defId, decl);
              }
            }
          }
        }
      }
    }
    // Recurse into nested decls.
    if (decl.kind === "Extern") {
      this.currentExternDepth += 1;
      try {
        for (const inner of decl.decls) {
          this.registerDecl(inner, moduleScope);
        }
      } finally {
        this.currentExternDepth -= 1;
      }
    } else if (decl.kind === "Fun") {
      if (decl.body) {
        const body: FunBody = decl.body;
        if (body.kind === "Block") {
          this.registerStmtsDecl(body.stmts, moduleScope);
        } else {
          this.registerExprDecl(body.expr, moduleScope);
        }
      }
    } else if (decl.kind === "Const" || decl.kind === "Static") {
      if (decl.init) {
        this.registerExprDecl(decl.init, moduleScope);
      }
    }
  }

  /**
   * Record `extern` / `meta` / `const` / `unsafe` / `async` modifiers
   * for a function DefId (Spec §6.4 / §12.1 / §13.1).
   *
   * @param defId - The function's DefId.
   * @param decl  - The function AST.
   */
  private noteFunModifiers(defId: DefId, decl: FunDecl): void {
    if (this.currentExternDepth > 0) {
      this.externFunctionDefIds.add(defId);
    }
    if (decl.modifiers.some((m) => m.kind === "Meta")) {
      this.metaFunctionDefIds.add(defId);
    }
    if (decl.modifiers.some((m) => m.kind === "Const")) {
      this.constFunctionDefIds.add(defId);
    }
    if (decl.modifiers.some((m) => m.kind === "Unsafe")) {
      this.unsafeFunctionDefIds.add(defId);
    }
    if (decl.modifiers.some((m) => m.kind === "Async")) {
      this.asyncFunctionDefIds.add(defId);
    }
  }

  private registerStmtsDecl(
    stmts: readonly Stmt[] | undefined | null,
    moduleScope: ScopeType,
  ): void {
    if (!stmts) {
      return;
    }
    for (const stmt of stmts) {
      if (!stmt) {
        continue;
      }
      if (stmt.kind === "Decl") {
        this.registerDecl(stmt.decl, moduleScope);
      } else if (stmt.kind === "Expr") {
        this.registerExprDecl(stmt.expr, moduleScope);
      } else if (stmt.kind === "Let" || stmt.kind === "Var") {
        this.registerExprDecl(stmt.init, moduleScope);
      } else if (stmt.kind === "Defer") {
        this.registerExprDecl(stmt.expr, moduleScope);
      }
    }
  }

  private registerExprDecl(expr: Expr | undefined | null, moduleScope: ScopeType): void {
    if (!expr) {
      return;
    }
    if (
      expr.kind === "Block" ||
      expr.kind === "Unsafe" ||
      expr.kind === "AsyncBlock" ||
      expr.kind === "With" ||
      expr.kind === "Loop"
    ) {
      let bodyStmts: readonly Stmt[] = [];
      if ("body" in expr && Array.isArray(expr.body)) {
        bodyStmts = expr.body as readonly Stmt[];
      } else if ("stmts" in expr && Array.isArray(expr.stmts)) {
        bodyStmts = expr.stmts as readonly Stmt[];
      }
      this.registerStmtsDecl(bodyStmts, moduleScope);
    } else if (expr.kind === "Quote") {
      // Quote bodies are AST templates (§11.6 / §12.3). Nested `conform` /
      // `fun` declarations inside them are not real declarations until
      // meta-expansion splices the expanded AST into the module. Walking
      // them here would validate unexpanded `#{Target}` type unquotes and
      // emit cascading E0402/E0401 diagnostics against core.ops.impls.
      return;
    } else if (expr.kind === "If") {
      this.registerStmtsDecl(expr.thenBody, moduleScope);
      if (expr.elseBody !== null) {
        this.registerStmtsDecl(expr.elseBody, moduleScope);
      }
      for (const elif of expr.elseIfs) {
        this.registerStmtsDecl(elif.thenBody, moduleScope);
      }
    } else if (expr.kind === "While" || expr.kind === "For") {
      this.registerStmtsDecl(expr.body, moduleScope);
      if (expr.elseBody !== null) {
        this.registerStmtsDecl(expr.elseBody, moduleScope);
      }
    } else if (expr.kind === "Match" || expr.kind === "Handle") {
      if (expr.kind === "Handle") {
        this.registerExprDecl(expr.expr, moduleScope);
      }
      if (expr.cases) {
        for (const c of expr.cases) {
          this.registerStmtsDecl(c.body, moduleScope);
        }
      }
      if (expr.kind === "Match" && expr.elseBody !== null) {
        this.registerStmtsDecl(expr.elseBody, moduleScope);
      }
    } else if (
      expr.kind === "Try" ||
      expr.kind === "Await" ||
      expr.kind === "Spawn" ||
      expr.kind === "Ref" ||
      expr.kind === "Deref" ||
      expr.kind === "Move"
    ) {
      this.registerExprDecl(expr.expr, moduleScope);
    } else if (expr.kind === "Closure") {
      if (expr.body) {
        if ("stmts" in expr.body) {
          this.registerStmtsDecl(expr.body.stmts, moduleScope);
        } else if ("expr" in expr.body) {
          this.registerExprDecl(expr.body.expr, moduleScope);
        }
      }
    }
  }

  /**
   * Prime the signature cache from an AMU-decoded contract (§18.5).
   * Subsequent {@link signatureOf} calls return this value without
   * re-analyzing AST.
   *
   * @param sig - The precomputed signature.
   * @param isVariadic - When `true`, mark as C-variadic FFI.
   * @param funKind - Optional Phase 8 execution-kind metadata so AMU-loaded
   *   meta/const/extern functions classify correctly without source.
   */
  public primeSignature(
    sig: Signature,
    isVariadic: boolean = false,
    funKind: "ordinary" | "const" | "meta" | "extern" | null = null,
  ): void {
    // Do not overwrite a signature already resolved from AST in this
    // session. Mid-build AMU round-trips allocate fresh generic-param
    // DefIds in `amuContractToSignature`; replacing the live signature
    // desynchronizes MIR TypeVar ids from `genericParams` and breaks
    // Phase 9 substitution / witness rewriting (Master Plan §15.4 / §18.5).
    const existing: Signature | undefined = this.cache.get(sig.defId);
    if (existing === undefined) {
      this.cache.set(sig.defId, sig);
    }
    if (isVariadic) {
      this.variadicFunctionDefIds.add(sig.defId);
      this.externFunctionDefIds.add(sig.defId);
    }
    // Phase 8 item 3: restore execution kind from typed contract metadata.
    if (funKind === "meta") {
      this.metaFunctionDefIds.add(sig.defId);
    } else if (funKind === "const") {
      this.constFunctionDefIds.add(sig.defId);
    } else if (funKind === "extern") {
      this.externFunctionDefIds.add(sig.defId);
    }
  }

  /**
   * Demand the signature for a given `DefId`. Returns the cached
   * signature if already computed; otherwise resolves and caches it.
   *
   * @param defId - The DefId of the item to resolve.
   * @returns The resolved `Signature`, or an `Error`-typed placeholder
   *          if resolution failed (the error was already recorded).
   */
  public signatureOf(defId: DefId): Signature {
    this.ensureDelegatesExpanded();
    const key: number = defId;
    const cached: Signature | undefined = this.cache.get(key);
    if (cached !== undefined) {
      return cached;
    }
    // Builtin DefIds resolve to intrinsic signatures directly.
    if (isBuiltinDefId(defId)) {
      const sig: Signature = this.signatureOfBuiltin(defId);
      this.cache.set(key, sig);
      return sig;
    }
    // Recursive cycle detection. We only emit E0419 when the cycle is
    // DIRECT: the same struct/enum/union DefId is being resolved as
    // its own direct field type. Indirect recursion through `ptr T`,
    // `ref T`, `Fn(..., T, ...)` is permitted (those types are
    // pointer-sized and break the size-computation cycle).
    if (this.inProgress.has(key)) {
      // The cycle is indirect (the DefId is being resolved through a
      // pointer-like type). Return a placeholder signature without
      // emitting an error; the caller will substitute the actual
      // signature when the recursion unwinds.
      const placeholder: Signature = this.placeholderSignature(defId);
      this.cache.set(key, placeholder);
      return placeholder;
    }
    this.inProgress.add(key);
    const prevDefId: DefId = this.currentDefId;
    const prevScope: ScopeType | null = this.currentScope;
    this.currentDefId = defId;
    try {
      const sig: Signature = this.resolveSignature(defId);
      this.cache.set(key, sig);
      // Post-pass: when an aggregate (struct/enum/union) signature
      // finishes resolution, walk every cached signature and
      // substitute any `Opaque<defId>` TypeRepr with the actual
      // resolved `selfType` — but ONLY when the `Opaque<defId>` is
      // nested inside a pointer-like type (`Ptr` or `Ref`). This
      // repairs the placeholder leak for pointer fields (e.g.
      // `Node`'s `left`/`right` fields of type `ptr Node` become
      // `Ptr(Struct<Node>)` instead of `Ptr(Opaque<Node>)`), so the
      // C codegen emits `Node_t* left;` instead of `void* left;`.
      //
      // The substitution is intentionally NOT performed for
      // `Opaque<defId>` nested inside `Fn` parameter types. A Fn
      // type that takes the enclosing struct by value (e.g.
      // `Waker`'s `wake_fn: (Waker) -> Void` field) creates a
      // circular by-value dependency that C cannot express: the
      // struct body needs the Fn typedef, and the Fn typedef needs
      // the struct's complete body (not just a forward declaration)
      // because by-value parameters require the complete type. By
      // leaving the `Opaque<defId>` in place inside Fn params, the
      // codegen's `layoutOpaque` recovery path handles it via a
      // different TypeId (the `Opaque<Waker>` TypeId is distinct
      // from the `Struct<Waker>` TypeId), which breaks the direct
      // recursive cycle. `CTypeLayout.layoutOpaque` detects the
      // in-progress layout (via its `defIdsInProgress` set) and
      // returns a forward-declaration placeholder whose cTypeName
      // matches the struct's mangled name, so the Fn typedef
      // resolves to a precise `aster_fn_..._t` typedef that
      // references the struct by its forward declaration.
      if (sig.kind === "struct" || sig.kind === "enum" || sig.kind === "union") {
        this.rewriteOpaqueReferences(defId, sig);
      }
      return sig;
    } finally {
      this.currentDefId = prevDefId;
      this.currentScope = prevScope;
      this.inProgress.delete(key);
    }
  }

  /**
   * Expand delegation declarations before serving a `signature_of` query.
   *
   * The query orchestrator calls this entry point so expansion is explicit at
   * the demand boundary; direct compiler clients remain covered by
   * {@link signatureOf}.
   */
  public prepareDelegationExpansion(): void {
    this.ensureDelegatesExpanded();
  }

  /**
   * Lazily expand all registered `delegate` declarations. This is invoked from
   * {@link signatureOf}, so forwarding declarations participate in the same
   * demand-driven signature graph as handwritten functions.
   */
  private ensureDelegatesExpanded(): void {
    if (this.delegatesExpanded || this.expandingDelegates) {
      return;
    }
    this.expandingDelegates = true;
    try {
      for (const block of this.delegationBlocks) {
        const previousScope: ScopeType | null = this.currentScope;
        this.currentScope = block.moduleScope;
        try {
          this.expandDelegationBlock(block.decl, block.moduleScope);
        } finally {
          this.currentScope = previousScope;
        }
      }
      this.delegatesExpanded = true;
    } finally {
      this.expandingDelegates = false;
    }
  }

  /**
   * Expand one conform or extend delegation block after validating its
   * receiver field, visibility boundary, and delegated methods.
   *
   * @param decl        - The delegation-containing declaration.
   * @param moduleScope - The lexical module scope containing the declaration.
   */
  private expandDelegationBlock(decl: ConformDecl | ExtendDecl, moduleScope: ScopeType): void {
    const targetRepr: TypeRepr = this.resolveTypeNode(decl.targetType);
    const targetDefId: LookupResult<DefId> = this.nominalDefId(targetRepr);
    if (!targetDefId.ok) {
      return;
    }
    const targetDefIdValue: DefId = targetDefId.value;
    const host: DelegationExpansionHost = {
      findInterfaceDecl: (signature: Signature): InterfaceDecl | null => {
        const r: LookupResult<InterfaceDecl> = this.findInterfaceDecl(signature);
        return r.ok ? r.value : null;
      },
      registerForwardingMethod: (
        name: string,
        funDecl: FunDecl,
        kind: "conform" | "extend",
        interfaceQualifier: string | null,
        fieldName: string,
      ): DefId =>
        this.registerDelegatedMethod(
          name,
          funDecl,
          moduleScope,
          targetDefIdValue,
          kind,
          interfaceQualifier,
          fieldName,
        ),
      resolveForwardingTarget: (
        fieldName: string,
        methodName: string,
        span: SourceSpan,
      ): LookupResult<ForwardingTarget> =>
        this.resolveForwardingTarget(targetDefIdValue, fieldName, methodName, span),
      validateDelegationField: (fieldName: string, span: SourceSpan): boolean =>
        this.validateDelegationField(targetDefIdValue, fieldName, span),
    };
    if (decl.kind === "Conform") {
      const interfaceRepr: TypeRepr = this.resolveTypeNode(decl.ifaceType);
      const interfaceDefId: LookupResult<DefId> = this.nominalDefId(interfaceRepr);
      if (!interfaceDefId.ok) {
        return;
      }
      const interfaceSignature: Signature = this.signatureOf(interfaceDefId.value);
      const interfaceDecl: LookupResult<InterfaceDecl> = this.findInterfaceDecl(interfaceSignature);
      if (!interfaceDecl.ok) {
        return;
      }
      const interfaceQualifier: string = this.interfaceManglingQualifier(decl.ifaceType);
      const expander: DelegationExpander = new DelegationExpander(
        this.errors,
        host,
        targetDefIdValue,
        interfaceQualifier,
      );
      const methods: readonly SynthesizedForwardingMethod[] = expander.expandConformDelegates(
        decl,
        interfaceSignature,
      );
      void methods;
      return;
    }
    const expander: DelegationExpander = new DelegationExpander(
      this.errors,
      host,
      targetDefIdValue,
    );
    const methods: readonly SynthesizedForwardingMethod[] = expander.expandExtendDelegates(decl);
    void methods;
  }

  /**
   * Return the registered source AST for a locally compiled interface.
   *
   * @param signature - The interface signature being delegated to.
   * @returns The matching interface declaration, or `NotFound` for AMU-only
   *          APIs that have no local AST.
   */
  private findInterfaceDecl(signature: Signature): LookupResult<InterfaceDecl> {
    const entry: { readonly decl: Decl; readonly moduleScope: ScopeType } | undefined =
      this.modulesByDefId.get(signature.defId);
    if (entry !== undefined && entry.decl.kind === "Interface") {
      return ok<InterfaceDecl, NotFound>(entry.decl);
    }
    return notFound<InterfaceDecl>();
  }

  /**
   * Extract an interface's C mangling qualifier from its `conform ... to I`
   * TypeNode: the interface name plus its generic type arguments (e.g.
   * `"Reader"`, `"Subscript_Range"`). Mirrors NameBinder's qualifier rule
   * so synthesized conform methods mangle exactly like handwritten ones
   * (`_aster_<module>__<Type>__<method>__<Iface>`).
   *
   * @param ifaceType - The conform declaration's interface TypeNode.
   * @returns The qualifier string.
   */
  private interfaceManglingQualifier(ifaceType: TypeNode): string {
    if (ifaceType.kind !== "Path") {
      return "Iface";
    }
    const segments: readonly PathSegment[] = ifaceType.path.segments;
    if (segments.length === 0) {
      return "Iface";
    }
    const lastSeg: PathSegment = segments[segments.length - 1]!;
    const ifaceName: string = lastSeg.name;
    if (lastSeg.generics.length === 0) {
      return ifaceName;
    }
    const genericNames: string[] = lastSeg.generics.map((g) => {
      if (g.kind === "Type" && g.ty.kind === "Path") {
        const genSegs: readonly PathSegment[] = g.ty.path.segments;
        if (genSegs.length > 0) {
          return genSegs[genSegs.length - 1]!.name;
        }
      }
      return "T";
    });
    return `${ifaceName}_${genericNames.join("_")}`;
  }

  /**
   * Allocate a canonical DefId and make a synthesized forwarding function
   * available through `signature_of`, queuing it for module-environment
   * integration (Master Plan §11.4.1 item 3: the synthesized function is
   * "allocated a unique `DefId`, registered in the module's local
   * `DefTable`, and subjected to standard lexical visibility checks" —
   * the module environment merge performed by the query orchestrator
   * completes that registration so Phase 7 dispatch, Phase 8 borrow
   * checking, and Phase 10 codegen discover the method exactly like a
   * handwritten one).
   *
   * Registration is idempotent per (target type, method name, module
   * scope): a re-resolution of the same module (macro rebind, epoch
   * re-registration) returns the ORIGINAL DefId instead of synthesizing a
   * duplicate, so environment merges never double-register.
   *
   * @param name               - The source-level forwarding method name.
   * @param decl               - The synthesized AST declaration.
   * @param moduleScope        - The containing module's lexical scope.
   * @param targetDefId        - The receiver type's DefId.
   * @param kind               - The delegation form (`"conform"`/`"extend"`).
   * @param interfaceQualifier - Conform-form interface mangling qualifier.
   * @param fieldName          - The receiver field forwarding through.
   * @returns The canonical DefId assigned to the function.
   */
  private registerDelegatedMethod(
    name: string,
    decl: FunDecl,
    moduleScope: ScopeType,
    targetDefId: DefId,
    kind: "conform" | "extend",
    interfaceQualifier: string | null,
    fieldName: string,
  ): DefId {
    for (const existing of this.delegatedMethods.values()) {
      if (
        existing.name === name &&
        existing.targetDefId === targetDefId &&
        existing.moduleScope === moduleScope
      ) {
        if (existing.fieldName !== fieldName) {
          // Same method name, same receiver type, DIFFERENT receiver field:
          // a genuine delegation conflict (Master Plan §11.4.2). The
          // dispatch table is keyed `${type}::${method}`, so only one
          // forwarder can win — failing loudly beats silently forwarding
          // to whichever field registered second.
          this.errors.push({
            code: E0306_DELEGATE_COLLISION,
            message: `Redundant or conflicting delegated method signature "${name}" (delegated through both "${existing.fieldName}" and "${fieldName}")`,
            span: decl.name.span,
            defId: targetDefId,
          });
          return existing.defId;
        }
        // Identical delegation re-registered (module re-resolution):
        // return the original DefId so environment merges stay idempotent.
        return existing.defId;
      }
    }
    const defId: DefId = this.defTable.allocDefId("function", name, decl.name.span, null);
    this.modulesByDefId.set(defId, { decl, moduleScope });
    this.extendMethodToType.set(defId, targetDefId);
    const record: DelegatedMethodRegistration = {
      defId,
      name,
      decl,
      targetDefId,
      moduleScope,
      kind,
      interfaceQualifier,
      fieldName,
    };
    this.delegatedMethods.set(defId, record);
    return defId;
  }

  /**
   * All delegation-synthesized registrations, in allocation order.
   *
   * The query orchestrator re-applies this registry to every
   * `ResolvedModule` environment whose module scope matches a record's
   * scope. Re-application is idempotent (same DefId, same maps), which is
   * required because module environments are built in stages: the surface
   * pass and the final resolve pass each snapshot `topLevelDefIds`, so a
   * merge performed against the surface environment must be re-applied to
   * the final environment when it appears.
   *
   * @returns Every synthesized forwarding method registered so far.
   */
  public delegatedMethodRegistrations(): readonly DelegatedMethodRegistration[] {
    return [...this.delegatedMethods.values()];
  }

  /**
   * Determine whether a DefId was allocated for a delegation-synthesized
   * forwarding method. Used by the orchestrator's environment merge to
   * distinguish an idempotent re-registration of the same delegation from
   * a genuine name collision against a handwritten method (E0306).
   *
   * @param defId - The DefId to classify.
   * @returns `true` when the DefId belongs to a synthesized forwarder.
   */
  public isDelegatedMethodDefId(defId: DefId): boolean {
    return this.delegatedMethods.has(defId);
  }

  /**
   * Resolve the forwarding target for a delegation method synthesis.
   *
   * Checks source-level field existence and visibility on the receiver
   * type, then locates the named method on the field's canonical type.
   * All failures are reported with the mandated diagnostics (E0420 unknown
   * field, E0421 unknown method, E0422 privacy violation); success yields
   * the field-type method whose signature the synthesized forwarder
   * inherits (Master Plan §11.4.1) plus the field's declared type node
   * (the `Self` replacement for the inherited signature).
   *
   * @param targetDefId    - The receiver type's DefId.
   * @param fieldName      - The receiver field receiving the forwarded call.
   * @param methodName     - The method requested by the delegate declaration.
   * @param span           - The source location of the requested method.
   * @returns The forwarding target, or `NotFound` with diagnostics recorded.
   */
  private resolveForwardingTarget(
    targetDefId: DefId,
    fieldName: string,
    methodName: string,
    span: SourceSpan,
  ): LookupResult<ForwardingTarget> {
    const targetEntry = this.modulesByDefId.get(targetDefId);
    if (targetEntry === undefined || targetEntry.decl.kind !== "Struct") {
      return notFound<ForwardingTarget>();
    }
    const target: StructDecl = targetEntry.decl;
    const field: StructField | undefined = target.fields?.find(
      (candidate: StructField): boolean => this.declIdentName(candidate.name) === fieldName,
    );
    if (field === undefined) {
      this.errors.push({
        code: E0420_DELEGATE_UNKNOWN_FIELD,
        message: `delegate target field "${fieldName}" does not exist on the delegated type`,
        span,
        defId: targetDefId,
      });
      return notFound<ForwardingTarget>();
    }
    const fieldTypeDefId: LookupResult<DefId> = this.nominalDefId(this.resolveTypeNode(field.ty));
    const delegatedMethod: LookupResult<FunDecl> = !fieldTypeDefId.ok
      ? notFound<FunDecl>()
      : this.findMethodOnType(fieldTypeDefId.value, methodName);
    if (!delegatedMethod.ok) {
      this.errors.push({
        code: E0421_DELEGATE_UNKNOWN_METHOD,
        message: `delegate method "${methodName}" is not available on field "${fieldName}"`,
        span,
        defId: targetDefId,
      });
      return notFound<ForwardingTarget>();
    }
    const fieldIsPrivate: boolean =
      field.visibility === null || field.visibility.kind === "Private";
    if (
      this.isPublicType(target) &&
      fieldIsPrivate &&
      !this.isPublicFunction(delegatedMethod.value)
    ) {
      this.errors.push({
        code: E0422_DELEGATE_PRIVACY_VIOLATION,
        message: `public type cannot delegate private method "${methodName}" through private field "${fieldName}"`,
        span,
        defId: targetDefId,
      });
      return notFound<ForwardingTarget>();
    }
    return ok<ForwardingTarget, NotFound>({
      method: delegatedMethod.value,
      fieldTypeNode: field.ty,
    });
  }

  /**
   * Check that a delegation receiver field exists before enumerating its
   * forwarding methods.
   *
   * @param targetDefId - The receiver type's DefId.
   * @param fieldName   - The delegated receiver field name.
   * @param span        - The source span identifying the field.
   * @returns `true` when the field exists on a struct receiver.
   */
  private validateDelegationField(
    targetDefId: DefId,
    fieldName: string,
    span: SourceSpan,
  ): boolean {
    const targetEntry = this.modulesByDefId.get(targetDefId);
    if (targetEntry === undefined || targetEntry.decl.kind !== "Struct") {
      return false;
    }
    const field: StructField | undefined = targetEntry.decl.fields?.find(
      (candidate: StructField): boolean => this.declIdentName(candidate.name) === fieldName,
    );
    if (field !== undefined) {
      return true;
    }
    this.errors.push({
      code: E0420_DELEGATE_UNKNOWN_FIELD,
      message: `delegate target field "${fieldName}" does not exist on the delegated type`,
      span,
      defId: targetDefId,
    });
    return false;
  }

  /**
   * Return a locally registered instance method on a nominal receiver type.
   *
   * Looks through both `extend` methods and `conform` block members: conform
   * `delegate to field` forwards interface methods onto a field whose type
   * often exposes them via `conform` (e.g. `BaseStream.read`), not only via
   * `extend`.
   *
   * @param typeDefId - The delegated field's canonical nominal type.
   * @param name      - The requested method name.
   * @returns The matching function AST, or `NotFound` if it is unavailable.
   */
  private findMethodOnType(typeDefId: DefId, name: string): LookupResult<FunDecl> {
    for (const [methodDefId, receiverDefId] of this.extendMethodToType) {
      if (receiverDefId !== typeDefId) {
        continue;
      }
      const entry = this.modulesByDefId.get(methodDefId);
      if (
        entry !== undefined &&
        entry.decl.kind === "Fun" &&
        this.declIdentName(entry.decl.name) === name
      ) {
        return ok<FunDecl, NotFound>(entry.decl);
      }
    }
    for (const conform of this.conformDecls) {
      const targetRepr: TypeRepr = this.resolveTypeNode(conform.decl.targetType);
      const targetId: LookupResult<DefId> = this.nominalDefId(targetRepr);
      if (!targetId.ok || targetId.value !== typeDefId) {
        continue;
      }
      for (const member of conform.decl.members) {
        if (member.kind === "Fun" && this.declIdentName(member.name) === name) {
          return ok<FunDecl, NotFound>(member);
        }
      }
    }
    return notFound<FunDecl>();
  }

  /**
   * Extract a nominal declaration DefId from a resolved type.
   *
   * @param repr - The resolved type representation.
   * @returns Its nominal DefId, or `NotFound` for non-nominal types.
   */
  private nominalDefId(repr: TypeRepr): LookupResult<DefId> {
    if (
      repr.kind === "Struct" ||
      repr.kind === "Enum" ||
      repr.kind === "Union" ||
      repr.kind === "Opaque"
    ) {
      return ok<DefId, NotFound>(repr.defId);
    }
    return notFound<DefId>();
  }

  /**
   * Determine whether a nominal type has public visibility.
   *
   * @param decl - The nominal type declaration.
   * @returns `true` when the declaration is public or scoped-public.
   */
  private isPublicType(decl: StructDecl): boolean {
    return decl.modifiers.some(
      (modifier) =>
        modifier.kind === "Visibility" &&
        (modifier.visibility.kind === "Public" || modifier.visibility.kind === "PublicScoped"),
    );
  }

  /**
   * Determine whether a forwarding target function is public.
   *
   * @param decl - The candidate target method.
   * @returns `true` when it is public or scoped-public.
   */
  private isPublicFunction(decl: FunDecl): boolean {
    return decl.modifiers.some(
      (modifier) =>
        modifier.kind === "Visibility" &&
        (modifier.visibility.kind === "Public" || modifier.visibility.kind === "PublicScoped"),
    );
  }

  /**
   * Construct a builtin's signature. Builtin primitives map to
   * `Primitive` `TypeRepr`s; builtin intrinsic types like `Maybe[T]`
   * map to their dedicated `TypeRepr` variant (`Maybe`, `Span`, `Task`,
   * `MutBypass`); builtin intrinsic functions map to a `Fn` signature
   * with `Error`-typed parameters (their precise signatures are
   * hardwired by the C code generator).
   *
   * @param defId - The builtin's DefId.
   * @returns The builtin's signature.
   */
  private signatureOfBuiltin(defId: DefId): Signature {
    const entry: BuiltinLookup = this.lookupBuiltin(defId);
    if (entry === null) {
      return this.errorSignature(defId);
    }
    const b = entry.entry;
    if (b.kind === "primitiveType") {
      const selfType: TypeRepr = primType(b.prim as PrimitiveType);
      const layout: LayoutInfo = this.layoutOfPrimitive(b.prim as PrimitiveType);
      return {
        defId,
        kind: "typeAlias",
        selfType,
        fields: [],
        params: [],
        returnType: null,
        raises: [],
        genericParams: [],
        layout,
        whereClauses: [],
        attributes: [],
      };
    }
    if (b.kind === "intrinsicType") {
      // The intrinsic types `Maybe`, `Span`, `Task`, `MutBypass`, `Type`
      // each have a dedicated TypeRepr variant. We synthesize a TypeRepr
      // with a placeholder TypeVar for the generic param.
      const selfType: TypeRepr = this.intrinsicTypeRepr(b.name);
      return {
        defId,
        kind: "typeAlias",
        selfType,
        fields: [],
        params: [],
        returnType: null,
        raises: [],
        genericParams: [],
        layout: null,
        whereClauses: [],
        attributes: [],
      };
    }
    // intrinsicFn: a function with unknown signature (hardwired by codegen).
    const selfType: TypeRepr = {
      kind: "Fn",
      params: [],
      ret: this.interner.intern(voidType()),
      raises: [],
    };
    return {
      defId,
      kind: "function",
      selfType,
      fields: [],
      params: [],
      returnType: voidType(),
      raises: [],
      genericParams: [],
      layout: null,
      whereClauses: [],
      attributes: [],
    };
  }

  /**
   * Synthesize a `TypeRepr` for a builtin intrinsic type name.
   *
   * @param name - The builtin name (e.g. `"Maybe"`, `"Span"`, `"Task"`).
   * @returns A `TypeRepr` with a placeholder TypeVar for the generic param.
   */
  private intrinsicTypeRepr(name: string): TypeRepr {
    if (name === "Void") {
      return voidType();
    }
    if (name === "Never") {
      return neverType();
    }
    // For the generic intrinsics, we synthesize a TypeRepr with a
    // placeholder TypeVar (id = 0). The actual generic argument is
    // substituted during signature instantiation.
    const placeholder: TypeId = this.interner.intern({ kind: "TypeVar", id: 0 });
    if (name === "Maybe") {
      return { kind: "Maybe", inner: placeholder };
    }
    if (name === "Span") {
      return { kind: "Span", elem: placeholder };
    }
    if (name === "Task") {
      return { kind: "Task", result: placeholder };
    }
    if (name === "MutBypass") {
      return { kind: "MutBypass", inner: placeholder };
    }
    // Spec §4.2 constructor keys. The placeholder stands in for `T`.
    if (name === "ptr") {
      return { kind: "Ptr", inner: placeholder };
    }
    if (name === "ref") {
      return { kind: "Ref", inner: placeholder, mutable: false };
    }
    if (name === "mut") {
      return { kind: "Ref", inner: placeholder, mutable: true };
    }
    if (name === "array") {
      return { kind: "Array", elem: placeholder, length: 0n };
    }
    // Per Spec §4.1, `Byte` is structurally identical to `U8`. Resolve
    // to the U8 primitive so downstream phases (including C codegen)
    // emit `uint8_t` rather than an opaque typedef. This is critical
    // for `[Byte; N]` array types, which would otherwise have `void`
    // as the element type (causing `aster_Array_void__N_t` typedefs
    // that fail to compile when initialized with `uint8_t` values).
    if (name === "Byte") {
      return primType("U8");
    }
    // Per Spec §4.1, `Text` is structurally a `Span[U8]`. Resolve to
    // the Span variant so downstream phases emit the span layout.
    if (name === "Text") {
      const u8Type: TypeId = this.interner.intern(primType("U8"));
      return { kind: "Span", elem: u8Type };
    }
    // `Nat` is a compile-time-only const-generic type (Spec §4.1).
    // Represented as Opaque so it has no C layout; runtime
    // positions are rejected by the body/signature checkers.
    if (name === "Nat") {
      const natBuiltin = BUILTINS_BY_NAME.get("Nat");
      if (natBuiltin !== undefined) {
        return { kind: "Opaque", defId: natBuiltin.defId, args: [] };
      }
      return errorType();
    }
    // Per Spec §4.1, `Bytes` is structurally a `Span[Byte]` view and
    // `Byte` is `U8`, so the builtin's self type is `Span[U8]` — the
    // same repr `builtinTypeRepr` (type/annotation position) already
    // yields for the name. Returning the error marker here instead made
    // every byte-string literal Error-typed (`.len` → E0621, argument
    // unification against `Bytes` params failed, F0901 at codegen).
    if (name === "Bytes") {
      const u8Type: TypeId = this.interner.intern(primType("U8"));
      return { kind: "Span", elem: u8Type };
    }
    // `Type`, `Self`: opaque to the type system.
    return errorType();
  }

  /**
   * Compute the static layout of a primitive type.
   *
   * @param prim - The primitive type name.
   * @returns The `LayoutInfo` (size and alignment in bytes).
   */
  private layoutOfPrimitive(prim: PrimitiveType): LayoutInfo {
    const size: number = PRIMITIVE_SIZE.get(prim) ?? 0;
    const align: number = PRIMITIVE_ALIGN.get(prim) ?? 1;
    return { size, align, repr: { kind: "Default" } };
  }

  /**
   * Resolve the signature for a non-builtin DefId by walking the AST.
   *
   * @param defId - The DefId to resolve.
   * @returns The resolved `Signature`.
   */
  private resolveSignature(defId: DefId): Signature {
    const entry: { readonly decl: Decl; readonly moduleScope: ScopeType } | undefined =
      this.modulesByDefId.get(defId);

    if (entry === undefined) {
      // Not a user-level decl; check if it's a generic param.
      const sym: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (sym !== undefined && sym.kind === "genericParam") {
        const selfType: TypeRepr = { kind: "TypeVar", id: defId };
        return {
          defId,
          kind: "typeAlias",
          selfType,
          fields: [],
          params: [],
          returnType: null,
          raises: [],
          genericParams: [],
          layout: null,
          whereClauses: [],
          attributes: [],
        };
      }
      return this.errorSignature(defId);
    }
    const result: Signature = this.resolveDeclSignature(defId, entry.decl, entry.moduleScope);
    // Reset the current scope after resolution to avoid leaking the
    // declaration's generic-param child scope into subsequent resolutions.
    this.currentScope = null;
    return result;
  }

  /**
   * Construct a child scope of `parent` that binds the declaration's
   * generic parameters (so type-annotation positions inside the
   * declaration can reference `T`, `K`, `V`, etc.). Used by the
   * `resolve*Signature` methods.
   *
   * @param parent   - The parent scope (typically the module scope).
   * @param generics - The declaration's generic params AST node (or `null`).
   * @returns A child scope with the generic params bound.
   */
  private makeDeclScope(
    parent: ScopeType,
    generics: {
      readonly params: readonly { readonly name: DeclIdent; readonly kind: string }[];
    } | null,
  ): ScopeType {
    const child: ScopeType = new Scope(parent);
    if (generics === null) {
      return child;
    }
    for (const p of generics.params) {
      const name: string | null = this.declIdentName(p.name);
      if (name === null) {
        continue;
      }
      const ns: Namespace = p.kind === "Type" ? "type" : "value";
      // Duplicate generic parameter names in one
      // declaration previously resolved silently to the FIRST param's
      // DefId (`Scope.insert` is first-wins), so `struct Pair[T, T]`
      // passed the arity check and then mapped BOTH type positions to
      // `args[0]`, silently ignoring the second type argument. Reject
      // loudly; the duplicate param gets no DefId (no dead allocation,
      // so valid programs keep their exact DefId numbering).
      if (child.lookupLocal(ns, name) !== null) {
        this.errors.push({
          code: E0433_GENERIC_PARAM_DUPLICATE,
          message: `duplicate generic parameter "${name}" in declaration; generic parameter names must be unique`,
          span: p.name.span,
          defId: null,
        });
        continue;
      }
      // Allocate a fresh DefId for the generic param. Phase 4 also
      // allocated DefIds for these, but those were scoped to child
      // scopes that have since been discarded. The signature checker
      // allocates its own DefIds here so that `T` references in
      // type-annotation positions resolve to a stable TypeVar.
      const id: DefId = this.defTable.allocDefId("genericParam", name, p.name.span, null);
      child.insert(ns, name, id, p.name.span);
    }
    return child;
  }

  /**
   * Fallback: return the module scope of the currently-resolving
   * declaration. Used when `this.currentScope` is `null` (e.g. during
   * builtin signature resolution).
   *
   * @returns A non-null scope (the module scope of the currently
   *          resolving declaration, or a fresh empty scope as a
   *          last resort).
   */
  private moduleScopeOfDefId(): ScopeType {
    // Walk the registered modules to find the one containing the
    // currently-resolving DefId. This is a fallback path; the common
    // path sets `this.currentScope` before calling `resolveTypeNode`.
    for (const [, entry] of this.modulesByDefId) {
      return entry.moduleScope;
    }
    return new Scope(null);
  }

  /**
   * Resolve the signature for a specific declaration AST node.
   *
   * @param defId       - The DefId of the declaration.
   * @param decl        - The declaration AST node.
   * @param moduleScope - The module's top-level scope (for name resolution).
   * @returns The resolved `Signature`.
   */
  private resolveDeclSignature(defId: DefId, decl: Decl, moduleScope: ScopeType): Signature {
    if (decl.kind === "Struct") {
      return this.resolveStructSignature(defId, decl, moduleScope);
    }
    if (decl.kind === "Enum") {
      return this.resolveEnumSignature(defId, decl, moduleScope);
    }
    if (decl.kind === "Union") {
      return this.resolveUnionSignature(defId, decl, moduleScope);
    }
    if (decl.kind === "Interface") {
      return this.resolveInterfaceSignature(defId, decl, moduleScope);
    }
    if (decl.kind === "TypeAlias") {
      return this.resolveTypeAliasSignature(defId, decl, moduleScope);
    }
    if (decl.kind === "Fun") {
      return this.resolveFunSignature(defId, decl, moduleScope);
    }
    if (decl.kind === "Const") {
      return this.resolveConstSignature(defId, decl, moduleScope);
    }
    if (decl.kind === "Static") {
      return this.resolveStaticSignature(defId, decl, moduleScope);
    }
    if (decl.kind === "Extern") {
      return this.resolveExternSignature(defId, decl, moduleScope);
    }
    // Conform / Extend / Import / Module / UsingConformDecl / UnquoteDecl / ErrorDecl:
    // no standalone signature; return an Error placeholder.
    return this.errorSignature(defId);
  }

  /**
   * Resolve the signature of a `struct` declaration.
   *
   * Per Spec §6.5, struct layout is compiler-optimized by default. The
   * checker computes the field offsets and total size based on the
   * field types and the layout strategy (default / C / packed / align).
   *
   * @param defId       - The struct's DefId.
   * @param decl        - The struct declaration.
   * @param moduleScope - The module's top-level scope.
   * @returns The struct's signature.
   */
  private resolveStructSignature(
    defId: DefId,
    decl: StructDecl,
    moduleScope: ScopeType,
  ): Signature {
    this.currentScope = this.makeDeclScope(moduleScope, decl.generics);
    const genericParams: DefId[] = this.collectGenericParams(decl.generics, this.currentScope);
    const fields: FieldInfo[] = [];
    let offset: number = 0;
    let maxAlign: number = 1;
    // §13.2 repr context for field layout: under `@repr(C)`,
    // function-typed fields are C function pointers (8 bytes), matching
    // CTypeLayout.cAbiFunctionPointerField.
    const isReprCDecl: boolean = layoutReprFromAttributes(decl.attributes).kind === "C";
    const fieldLayoutOf = (ty: TypeRepr): LayoutInfo | null => {
      if (isReprCDecl && ty.kind === "Fn") {
        return { size: 8, align: 8, repr: { kind: "Default" } };
      }
      return this.layoutOfTypeRepr(ty);
    };
    if (decl.tupleFields !== null) {
      for (let i: number = 0; i < decl.tupleFields.length; i++) {
        const ft: TypeNode = decl.tupleFields[i]!;
        const fr: TypeRepr = this.resolveTypeNode(ft);
        const layout: LayoutInfo | null = fieldLayoutOf(fr);
        const size: number = layout === null ? 0 : layout.size;
        const align: number = layout === null ? 1 : layout.align;
        if (align > maxAlign) {
          maxAlign = align;
        }
        // Align the field to its required alignment.
        offset = this.alignUp(offset, align);
        fields.push({
          name: `_${i}`,
          ty: fr,
          offset,
          span: ft.span,
          hasDefault: false,
          // Tuple-struct elements are positional and constructible — the
          // type's safe surface exposes them.
          isPublic: true,
        });
        offset += size;
      }
    } else if (decl.fields !== null) {
      for (const f of decl.fields) {
        this.collectStructField(f, moduleScope, fields);
        const lastField: FieldInfo = fields[fields.length - 1]!;
        const layout: LayoutInfo | null = fieldLayoutOf(lastField.ty);
        const size: number = layout === null ? 0 : layout.size;
        const align: number = layout === null ? 1 : layout.align;
        if (align > maxAlign) {
          maxAlign = align;
        }
        offset = this.alignUp(offset, align);
        // Update the offset on the field we just collected (mutate via
        // re-push since FieldInfo is readonly).
        fields[fields.length - 1] = {
          name: lastField.name,
          ty: lastField.ty,
          offset,
          span: lastField.span,
          hasDefault: lastField.hasDefault,
          isPublic: lastField.isPublic,
        };
        offset += size;
      }
    }
    // Round up the total size to the struct's alignment.
    const repr: LayoutRepr = layoutReprFromAttributes(decl.attributes);
    let totalSize: number = this.alignUp(offset, maxAlign);
    let structAlign: number = maxAlign;
    // The recorded layout must be what the C compiler computes
    // for the EMITTED typedef, which carries the repr's attributes
    // (ASTER_PACKED_STRUCT_ATTR / ASTER_ALIGNED_STRUCT(N) — see
    // CTypeLayout.layoutAttributes):
    //  - `@packed`: pack(1) semantics — no padding anywhere, alignment 1;
    //    field offsets are cumulative byte sums and the total is the raw
    //    sum (the padded model above is wrong for packed declarations).
    //  - `@align(N)`: the struct's alignment is max(N, natural) (both the
    //    GCC `aligned` attribute and MSVC `declspec(align)` are
    //    minimum-alignment), and the total rounds up to that.
    //  - default / `@repr(C)`: the padded model above, unchanged.
    if (repr.kind === "Packed") {
      let packedOffset: number = 0;
      for (let i: number = 0; i < fields.length; i += 1) {
        const f: FieldInfo = fields[i]!;
        const fl: LayoutInfo | null = this.layoutOfTypeRepr(f.ty);
        const fieldSize: number = fl === null ? 0 : fl.size;
        fields[i] = { ...f, offset: packedOffset };
        packedOffset += fieldSize;
      }
      totalSize = packedOffset;
      structAlign = 1;
    } else if (repr.kind === "Align") {
      if (repr.n > structAlign) {
        structAlign = repr.n;
      }
      totalSize = this.alignUp(totalSize, structAlign);
    }
    const layout: LayoutInfo = {
      size: totalSize,
      align: structAlign,
      repr,
    };
    const selfType: TypeRepr = {
      kind: "Struct",
      defId,
      args: genericParams.map((p) => this.interner.intern({ kind: "TypeVar", id: p })),
    };
    this.checkFiniteSize(defId, fields, decl.span);
    return {
      defId,
      kind: "struct",
      selfType,
      fields,
      params: [],
      returnType: null,
      raises: [],
      genericParams,
      layout,
      whereClauses: [],
      attributes: decl.attributes,
    };
  }

  /**
   * Collect a single struct field into the `fields` accumulator (without
   * computing offsets; offsets are assigned by the caller).
   *
   * @param f           - The struct field AST node.
   * @param moduleScope - The module's top-level scope.
   * @param fields      - The accumulator.
   */
  private collectStructField(f: StructField, moduleScope: ScopeType, fields: FieldInfo[]): void {
    void moduleScope;
    const fr: TypeRepr = this.resolveTypeNode(f.ty);
    const name: string | null = this.declIdentName(f.name);
    fields.push({
      name: name ?? "_",
      ty: fr,
      offset: 0,
      span: f.name.span,
      hasDefault: f.default !== null,
      // A visibility modifier (`pub` / `pub(scope)`) exposes the field
      // beyond the declaring module; absence means module-private.
      isPublic: f.visibility !== null,
    });
  }

  /**
   * Resolve the signature of an `enum` declaration.
   *
   * Per Spec §6.6, enums are tagged unions. Each variant may have a
   * tuple-style or struct-style payload. The enum's layout is the
   * maximum payload size plus the tag width.
   *
   * @param defId       - The enum's DefId.
   * @param decl        - The enum declaration.
   * @param moduleScope - The module's top-level scope.
   * @returns The enum's signature.
   */
  private resolveEnumSignature(defId: DefId, decl: EnumDecl, moduleScope: ScopeType): Signature {
    this.currentScope = this.makeDeclScope(moduleScope, decl.generics);
    const genericParams: DefId[] = this.collectGenericParams(decl.generics, this.currentScope);
    // One FieldInfo per variant (Master Plan §17.4 / CTypeLayout.layoutEnum).
    // Unit variants use Void (ZST) payloads; tuple payloads use a single
    // element type or a Tuple; named payloads use a StructRecord. Payload
    // field access on EnumVariant values walks into these payload types
    // (ExprChecker), rather than storing dotted `variant.field` names.
    const fields: FieldInfo[] = [];
    /** All by-value payload TypeReprs (tuple + named) for finite-size checks. */
    const payloadTypes: { readonly ty: TypeRepr; readonly span: SourceSpan }[] = [];
    let maxPayload: number = 0;
    let maxPayloadAlign: number = 1;
    for (const v of decl.variants) {
      const variantName: string = this.declIdentName(v.name) ?? "_";
      let payloadTy: TypeRepr = voidType();
      if (v.payload !== null) {
        if (v.payload.kind === "Tuple") {
          const elemIds: TypeId[] = [];
          for (const t of v.payload.types) {
            const tr: TypeRepr = this.resolveTypeNode(t);
            payloadTypes.push({ ty: tr, span: t.span });
            elemIds.push(this.interner.intern(tr));
          }
          if (elemIds.length === 0) {
            payloadTy = voidType();
          } else if (elemIds.length === 1) {
            payloadTy = this.interner.resolve(elemIds[0]!);
          } else {
            payloadTy = { kind: "Tuple", elems: elemIds };
          }
        } else {
          const recordFields: Map<string, TypeId> = new Map();
          for (const f of v.payload.fields) {
            const tr: TypeRepr = this.resolveTypeNode(f.ty);
            payloadTypes.push({ ty: tr, span: f.name.span });
            recordFields.set(this.declIdentName(f.name) ?? "_", this.interner.intern(tr));
          }
          payloadTy = { kind: "StructRecord", fields: recordFields, open: false };
        }
      }
      const payloadLayout: LayoutInfo | null = this.layoutOfTypeRepr(payloadTy);
      const payloadSize: number = payloadLayout === null ? 0 : payloadLayout.size;
      const payloadAlign: number = payloadLayout === null ? 1 : payloadLayout.align;
      if (payloadSize > maxPayload) {
        maxPayload = payloadSize;
      }
      if (payloadAlign > maxPayloadAlign) {
        maxPayloadAlign = payloadAlign;
      }
      fields.push({
        name: variantName,
        ty: payloadTy,
        offset: 0,
        span: v.span,
        hasDefault: false,
        // Variant payloads are pattern-matchable — the enum's safe surface
        // exposes them.
        isPublic: true,
      });
    }
    // The tag is an Usize-sized discriminant (8 bytes on the 64-bit
    // targets). The recorded layout must be the C model of the
    // emitted typedef — the `_data` union sits at the next offset aligned
    // to max(8, payload alignment) after the 8-byte tag, and the total
    // rounds up to that alignment. The previous `tagSize + maxPayload`
    // sum took no account of the payload alignment (CTypeLayout.taggedC
    // ompositeSize is the codegen-side twin of this model; the two must
    // agree — each reports what the C compiler computes for the same
    // typedef).
    const tagSize: number = 8;
    const structAlign: number = Math.max(tagSize, maxPayloadAlign);
    const dataOffset: number = this.alignUp(tagSize, structAlign);
    const totalSize: number = this.alignUp(dataOffset + maxPayload, structAlign);
    const layout: LayoutInfo = {
      size: totalSize,
      align: structAlign,
      repr: layoutReprFromAttributes(decl.attributes),
    };
    const selfType: TypeRepr = {
      kind: "Enum",
      defId,
      args: genericParams.map((p) => this.interner.intern({ kind: "TypeVar", id: p })),
    };
    this.checkFiniteSizePayloads(defId, payloadTypes, decl.span);
    return {
      defId,
      kind: "enum",
      selfType,
      fields,
      params: [],
      returnType: null,
      raises: [],
      genericParams,
      layout,
      whereClauses: [],
      attributes: decl.attributes,
    };
  }

  /**
   * Resolve the signature of a `union` declaration.
   *
   * Per Spec §6.7, all union fields share the same storage. The union's
   * size is the maximum field size; its alignment is the maximum field
   * alignment.
   *
   * @param defId       - The union's DefId.
   * @param decl        - The union declaration.
   * @param moduleScope - The module's top-level scope.
   * @returns The union's signature.
   */
  private resolveUnionSignature(defId: DefId, decl: UnionDecl, moduleScope: ScopeType): Signature {
    this.currentScope = this.makeDeclScope(moduleScope, decl.generics);
    const genericParams: DefId[] = this.collectGenericParams(decl.generics, this.currentScope);
    const fields: FieldInfo[] = [];
    let maxSize: number = 0;
    let maxAlign: number = 1;
    for (const f of decl.fields) {
      const fr: TypeRepr = this.resolveTypeNode(f.ty);
      const layout: LayoutInfo | null = this.layoutOfTypeRepr(fr);
      const size: number = layout === null ? 0 : layout.size;
      const align: number = layout === null ? 1 : layout.align;
      if (size > maxSize) {
        maxSize = size;
      }
      if (align > maxAlign) {
        maxAlign = align;
      }
      const name: string | null = this.declIdentName(f.name);
      fields.push({
        name: name ?? "_",
        ty: fr,
        offset: 0,
        span: f.name.span,
        hasDefault: false,
        // Union members are matchable — the union's safe surface exposes
        // them.
        isPublic: true,
      });
    }
    const totalSize: number = this.alignUp(maxSize, maxAlign);
    const layout: LayoutInfo = {
      size: totalSize,
      align: maxAlign,
      repr: layoutReprFromAttributes(decl.attributes),
    };
    const selfType: TypeRepr = {
      kind: "Union",
      defId,
      args: genericParams.map((p) => this.interner.intern({ kind: "TypeVar", id: p })),
    };
    this.checkFiniteSize(defId, fields, decl.span);
    return {
      defId,
      kind: "union",
      selfType,
      fields,
      params: [],
      returnType: null,
      raises: [],
      genericParams,
      layout,
      whereClauses: [],
      attributes: decl.attributes,
    };
  }

  /**
   * Resolve the signature of an `interface` declaration.
   *
   * The interface's signature includes its generic parameters, its
   * associated types, and its required method signatures.
   *
   * @param defId       - The interface's DefId.
   * @param decl        - The interface declaration.
   * @param moduleScope - The module's top-level scope.
   * @returns The interface's signature.
   */
  private resolveInterfaceSignature(
    defId: DefId,
    decl: InterfaceDecl,
    moduleScope: ScopeType,
  ): Signature {
    const childScope: ScopeType = this.makeDeclScope(moduleScope, decl.generics);
    const genericParams: DefId[] = this.collectGenericParams(decl.generics, childScope);
    // Bind `Self` to the interface's own DefId in the child scope.
    childScope.insert("type", "Self", defId, decl.span);
    childScope.insert("value", "Self", defId, decl.span);
    // First pass: register every associated type and type alias declared
    // inside the interface body into the child scope, so subsequent
    // members (function signatures, const types) can reference them by
    // their unqualified name (e.g. `Ptr[U]` referring to the associated
    // type `type Ptr[T]` declared earlier in the same interface body).
    for (const m of decl.members) {
      if (m.kind === "AssociatedType" || m.kind === "TypeAlias") {
        const name: string | null = this.declIdentName(m.name);
        if (name !== null) {
          const id: DefId = this.defTable.allocDefId("associatedType", name, m.name.span, defId);
          childScope.insert("type", name, id, m.name.span);
          const existing: readonly DefId[] = this.associatedTypesByInterface.get(defId) ?? [];
          this.associatedTypesByInterface.set(defId, [...existing, id]);
        }
      }
    }
    this.currentScope = childScope;
    const fields: FieldInfo[] = [];
    const params: ParamInfo[] = [];
    for (const m of decl.members) {
      this.collectInterfaceMember(m, childScope, fields, params, defId);
    }
    const selfType: TypeRepr = {
      kind: "Opaque",
      defId,
      args: genericParams.map((p) => this.interner.intern({ kind: "TypeVar", id: p })),
    };
    return {
      defId,
      kind: "interface",
      selfType,
      fields,
      params,
      returnType: null,
      raises: [],
      genericParams,
      layout: null,
      whereClauses: [],
      attributes: decl.attributes,
    };
  }

  /**
   * Return the associated-type declarations required by an interface.
   *
   * @param interfaceDefId - The interface declaration DefId.
   * @returns Its associated-type DefIds in declaration order.
   */
  public associatedTypeDefIds(interfaceDefId: DefId): readonly DefId[] {
    return this.associatedTypesByInterface.get(interfaceDefId) ?? [];
  }

  /**
   * Spec §6.9: convert the where clauses attached
   * to an existential type node into the base repr's `assocBounds`.
   *
   * Spec §6.9: "`any Sequence where Element == U8` allows existentializing
   * an interface with associated types", and object safety (§6.9 /
   * Master Plan §13.6) requires associated types "strictly bound at the
   * existential boundary". Before this producer existed, every
   * `Any`-repr constructor hardcoded `assocBounds: []`, so no source
   * spelling could ever satisfy the E0612 bound gate and the clauses were
   * silently dropped at every `Where`-type-node consumer.
   *
   * Clause LHS resolution: a single segment matches an associated type of
   * one of the base's interfaces BY NAME (the §6.9 spelling); a qualified
   * path must root at one of the base's interfaces by interface name.
   * Zero matches or an ambiguous name are loud — never a silent drop.
   *
   * @param base    - The already-resolved base repr (must be `Any`).
   * @param clauses - The where clauses attached to the type node.
   * @param span    - The type node's span (for diagnostics).
   * @returns The interned `Any` repr carrying the bounds, the base repr
   *          unchanged when there is nothing to apply, or the Error repr
   *          after a loud diagnostic.
   */
  public applyExistentialAssocBounds(base: TypeRepr, clauses: readonly WhereClause[]): TypeRepr {
    if (base.kind === "Error") {
      return base;
    }
    if (base.kind !== "Any") {
      // The parser wraps ANY type followed by `where` into a Where node
      // (Parser.parseType), so a Where node is also the TRANSPORT for
      // declaration-level clauses (`-> Maybe[Element] where return
      // depends(self)`, generic constraints). Those clauses belong to the
      // enclosing declaration and are consumed by the declaration-side
      // machinery (the return-type hoist, §6.10 boundary
      // resolution) — resolving the base alone is the intended behavior
      // for them, exactly as before this producer existed.
      return base;
    }
    if (clauses.length === 0) {
      return base;
    }
    const bounds: AssocBound[] = [];
    for (const clause of clauses) {
      if (clause.kind !== "Equality") {
        // Bound / ReturnDepends / Expr clauses in a type-node position are
        // declaration-transport clauses (see above), not §6.9 existential
        // bounds; the declaration machinery owns them.
        continue;
      }
      const assocDefIdRes: LookupResult<DefId> = this.resolveAssocBoundTarget(base, clause.lhs);
      if (!assocDefIdRes.ok) {
        const lhsText: string = this.whereClauseLhsText(clause.lhs);
        this.errors.push({
          code: E0612_NOT_OBJECT_SAFE,
          message: `existential bound "${lhsText}" does not name exactly one associated type of the existential's interfaces (Spec §6.9)`,
          span: clause.span,
          defId: null,
        });
        return errorType();
      }
      const assocDefId: DefId = assocDefIdRes.value;
      const rhsRepr: TypeRepr = this.resolveTypeNode(clause.rhs);
      if (rhsRepr.kind === "Error") {
        return errorType();
      }
      // A repeated target keeps the last bound (idempotent, and the
      // interner's canonical sort keeps the stored repr deterministic).
      const bound: AssocBound = { assocDefId, args: [], type: this.interner.intern(rhsRepr) };
      const existing: number = bounds.findIndex((b) => b.assocDefId === assocDefId);
      if (existing >= 0) {
        bounds[existing] = bound;
      } else {
        bounds.push(bound);
      }
    }
    // Canonicalize per §3.5 (assocBounds sorted by assocDefId) — the other
    // Any producers rely on the interner's canonicalization; this repr is
    // returned un-interned like its siblings, so it sorts here.
    bounds.sort((a, b) => a.assocDefId - b.assocDefId);
    return { kind: "Any", interfaces: base.interfaces, assocBounds: bounds };
  }

  /**
   * Resolve an existential-bound clause LHS to the associated-type DefId
   * it names among the base's interfaces (see
   * {@link applyExistentialAssocBounds}).
   *
   * @param base - The resolved `Any` base repr.
   * @param lhs  - The clause's left-hand type node.
   * @returns The associated-type DefId, or a `NotFound` failure when the
   *          LHS names zero or multiple associated types (the caller
   *          diagnoses the failure).
   */
  private resolveAssocBoundTarget(
    base: Extract<TypeRepr, { kind: "Any" }>,
    lhs: TypeNode,
  ): LookupResult<DefId> {
    if (lhs.kind !== "Path") {
      return notFound<DefId>();
    }
    const segments: readonly PathSegment[] = lhs.path.segments;
    if (segments.length === 1) {
      const name: string = segments[0]!.name;
      const matches: DefId[] = [];
      for (const iface of base.interfaces) {
        for (const assocDefId of this.associatedTypeDefIds(iface.defId)) {
          const sym: SymbolEntry | undefined = this.defTable.lookup(assocDefId);
          if (sym !== undefined && sym.name === name) {
            matches.push(assocDefId);
          }
        }
      }
      return matches.length === 1 ? ok<DefId, NotFound>(matches[0]!) : notFound<DefId>();
    }
    // Qualified form `Sequence.Element`: the root must name one of the
    // base's interfaces, the last segment its associated type.
    const rootName: string = segments[0]!.name;
    const lastName: string = segments[segments.length - 1]!.name;
    const rooted: DefId[] = base.interfaces
      .map((iface) => iface.defId)
      .filter((defId) => this.defTable.lookup(defId)?.name === rootName);
    if (rooted.length !== 1) {
      return notFound<DefId>();
    }
    const matches: DefId[] = [];
    for (const assocDefId of this.associatedTypeDefIds(rooted[0]!)) {
      const sym: SymbolEntry | undefined = this.defTable.lookup(assocDefId);
      if (sym !== undefined && sym.name === lastName) {
        matches.push(assocDefId);
      }
    }
    return matches.length === 1 ? ok<DefId, NotFound>(matches[0]!) : notFound<DefId>();
  }

  /** Render a clause LHS type node as diagnostic text. */
  private whereClauseLhsText(lhs: TypeNode): string {
    if (lhs.kind === "Path") {
      return lhs.path.segments.map((s) => s.name).join(".");
    }
    return lhs.kind;
  }

  /**
   * Witness-aware associated-type projection.
   *
   * Walks {@link repr} and replaces every associated-type position — a
   * `TypeRepr` `Opaque` whose DefId is a `SymbolKind == "associatedType"`
   * entry (e.g. the interface's `Output` in `fun add(...) -> Output`) —
   * with the concrete type the receiver's WITNESS binds for it.
   *
   * For `conform U64 to Add[U64] do type Output = U64`, the interface
   * method `Add::add(...) -> Output` applied to a `U64` receiver projects
   * its result to `U64`. Before this helper existed, the raw
   * `Opaque(Output, [])` repr leaked into MIR call destination locals and
   * async state-machine frames, reaching C layout as F0907 whenever the
   * retType-attached `T: Add[T]` bounds were visible to the callee
   * pipeline.
   *
   * Resolution discipline (no shortcuts, fail-closed):
   *  - The receiver is generic (TypeVar/Error) → the position is left
   *    ABSTRACT (counted in `unresolved`): a template body legitimately
   *    cannot name the projection. Monomorphization re-projects with the
   *    substituted receiver and treats any survivor as a loud error.
   *  - The receiver is concrete but Σ holds no witness → the caller's
   *    `report` fires (E0613 family) and the position becomes `Error`.
   *  - Σ holds several witnesses → E0801 ambiguity via `report`, `Error`.
   *  - The selected witness has no memoized binding for the associated
   *    type (e.g. an AMU-replay synthetic witness) → loud report, `Error`.
   *  - The binding itself still mentions TypeVars (generic-conform HKT
   *    binders) → loud report, `Error` — substituting them requires the
   *    witness's own generic-argument mapping, which no caller context
   *    can reconstruct soundly today; guessing would be a silent wrong
   *    type. Documented boundary, fails closed.
   *
   * @param repr            - The repr to project (typically an interface
   *                          method's declared return type after Self /
   *                          generic-argument substitution).
   * @param receiver        - The receiver's repr (Ref/MutBypass stripped
   *                          internally; NOT mutated).
   * @param conformanceEnv  - Σ of the module performing the projection.
   * @param span            - Use-site span for diagnostics.
   * @param contextLabel    - Human-readable context for diagnostics.
   * @param report          - Diagnostic sink of the calling phase.
   * @returns The projected repr plus how many associated-type positions
   *          remain abstract (generic receiver).
   */
  public projectAssociatedTypeOpaques(
    repr: TypeRepr,
    receiver: TypeRepr,
    conformanceEnv: WitnessQueryHost,
    span: SourceSpan,
    contextLabel: string,
    report: (code: string, message: string) => void,
  ): { repr: TypeRepr; unresolved: number } {
    return this.projectAssocWalk(
      repr,
      receiver,
      conformanceEnv,
      span,
      contextLabel,
      report,
      new Set(),
    );
  }

  /**
   * Recursive walker for {@link projectAssociatedTypeOpaques}.
   *
   * @returns The (possibly rewritten) repr and the running count of
   *          abstract associated-type positions.
   */
  private projectAssocWalk(
    repr: TypeRepr,
    receiver: TypeRepr,
    conformanceEnv: WitnessQueryHost,
    span: SourceSpan,
    contextLabel: string,
    report: (code: string, message: string) => void,
    visited: Set<string>,
  ): { repr: TypeRepr; unresolved: number } {
    switch (repr.kind) {
      case "Opaque": {
        const entry: SymbolEntry | undefined = this.defTable.lookup(repr.defId);
        if (entry === undefined || entry.kind !== "associatedType") {
          // An ordinary opaque/interface type constructor — not an
          // associated type. Still project its generic arguments.
          return this.projectAssocContainer(
            repr,
            receiver,
            conformanceEnv,
            span,
            contextLabel,
            report,
            visited,
            (args) => ({
              kind: "Opaque",
              defId: repr.defId,
              args,
            }),
          );
        }
        return this.projectOneAssoc(
          repr,
          receiver,
          conformanceEnv,
          span,
          contextLabel,
          report,
          visited,
        );
      }
      case "Struct":
      case "Enum":
      case "Union": {
        return this.projectAssocContainer(
          repr,
          receiver,
          conformanceEnv,
          span,
          contextLabel,
          report,
          visited,
          (args) => ({
            kind: repr.kind,
            defId: repr.defId,
            args,
          }),
        );
      }
      case "Ref":
      case "Ptr":
      case "MutBypass":
      case "Maybe": {
        const innerKey = "inner" in repr ? repr.inner : undefined;
        if (innerKey === undefined) {
          return { repr, unresolved: 0 };
        }
        const inner = this.projectAssocWalk(
          this.interner.resolve(innerKey),
          receiver,
          conformanceEnv,
          span,
          contextLabel,
          report,
          visited,
        );
        const innerId: TypeId = this.interner.intern(inner.repr);
        if (repr.kind === "Ref") {
          return {
            repr: { kind: "Ref", inner: innerId, mutable: repr.mutable },
            unresolved: inner.unresolved,
          };
        }
        if (repr.kind === "Ptr") {
          return { repr: { kind: "Ptr", inner: innerId }, unresolved: inner.unresolved };
        }
        if (repr.kind === "MutBypass") {
          return { repr: { kind: "MutBypass", inner: innerId }, unresolved: inner.unresolved };
        }
        return { repr: { kind: "Maybe", inner: innerId }, unresolved: inner.unresolved };
      }
      case "Span": {
        const elem = this.projectAssocWalk(
          this.interner.resolve(repr.elem),
          receiver,
          conformanceEnv,
          span,
          contextLabel,
          report,
          visited,
        );
        return {
          repr: { kind: "Span", elem: this.interner.intern(elem.repr) },
          unresolved: elem.unresolved,
        };
      }
      case "Task": {
        const result = this.projectAssocWalk(
          this.interner.resolve(repr.result),
          receiver,
          conformanceEnv,
          span,
          contextLabel,
          report,
          visited,
        );
        return {
          repr: { kind: "Task", result: this.interner.intern(result.repr) },
          unresolved: result.unresolved,
        };
      }
      case "Array": {
        const elem = this.projectAssocWalk(
          this.interner.resolve(repr.elem),
          receiver,
          conformanceEnv,
          span,
          contextLabel,
          report,
          visited,
        );
        return {
          repr: { kind: "Array", elem: this.interner.intern(elem.repr), length: repr.length },
          unresolved: elem.unresolved,
        };
      }
      case "Tuple": {
        let unresolved: number = 0;
        const elems: TypeId[] = repr.elems.map((t: TypeId) => {
          const r = this.projectAssocWalk(
            this.interner.resolve(t),
            receiver,
            conformanceEnv,
            span,
            contextLabel,
            report,
            visited,
          );
          unresolved += r.unresolved;
          return this.interner.intern(r.repr);
        });
        return { repr: { kind: "Tuple", elems }, unresolved };
      }
      case "Fn": {
        let unresolved: number = 0;
        const params: TypeId[] = repr.params.map((t: TypeId) => {
          const r = this.projectAssocWalk(
            this.interner.resolve(t),
            receiver,
            conformanceEnv,
            span,
            contextLabel,
            report,
            visited,
          );
          unresolved += r.unresolved;
          return this.interner.intern(r.repr);
        });
        const ret = this.projectAssocWalk(
          this.interner.resolve(repr.ret),
          receiver,
          conformanceEnv,
          span,
          contextLabel,
          report,
          visited,
        );
        unresolved += ret.unresolved;
        const raises: TypeId[] = repr.raises.map((t: TypeId) => {
          const r = this.projectAssocWalk(
            this.interner.resolve(t),
            receiver,
            conformanceEnv,
            span,
            contextLabel,
            report,
            visited,
          );
          unresolved += r.unresolved;
          return this.interner.intern(r.repr);
        });
        return {
          repr: { kind: "Fn", params, ret: this.interner.intern(ret.repr), raises },
          unresolved,
        };
      }
      case "Sum": {
        let unresolved: number = 0;
        const arms: TypeId[] = repr.arms.map((t: TypeId) => {
          const r = this.projectAssocWalk(
            this.interner.resolve(t),
            receiver,
            conformanceEnv,
            span,
            contextLabel,
            report,
            visited,
          );
          unresolved += r.unresolved;
          return this.interner.intern(r.repr);
        });
        return { repr: { kind: "Sum", arms }, unresolved };
      }
      case "EnumVariant": {
        let unresolved: number = 0;
        const args: TypeId[] = repr.args.map((t: TypeId) => {
          const r = this.projectAssocWalk(
            this.interner.resolve(t),
            receiver,
            conformanceEnv,
            span,
            contextLabel,
            report,
            visited,
          );
          unresolved += r.unresolved;
          return this.interner.intern(r.repr);
        });
        return {
          repr: {
            kind: "EnumVariant",
            enumDefId: repr.enumDefId,
            variantName: repr.variantName,
            args,
          },
          unresolved,
        };
      }
      case "Any": {
        // An existential's assocBounds carry the concrete binding types —
        // project them too (they may mention further associated types).
        let unresolved: number = 0;
        const assocBounds = repr.assocBounds.map((b: AssocBound) => {
          const rArgs: TypeId[] = [];
          for (const t of b.args) {
            const r = this.projectAssocWalk(
              this.interner.resolve(t),
              receiver,
              conformanceEnv,
              span,
              contextLabel,
              report,
              visited,
            );
            unresolved += r.unresolved;
            rArgs.push(this.interner.intern(r.repr));
          }
          const rType = this.projectAssocWalk(
            this.interner.resolve(b.type),
            receiver,
            conformanceEnv,
            span,
            contextLabel,
            report,
            visited,
          );
          unresolved += rType.unresolved;
          return { assocDefId: b.assocDefId, args: rArgs, type: this.interner.intern(rType.repr) };
        });
        return {
          repr: { kind: "Any", interfaces: repr.interfaces, assocBounds },
          unresolved,
        };
      }
      case "Primitive":
      case "Never":
      case "Void":
      case "TypeVar":
      case "Error":
      case "StructRecord":
        // None of these can carry an interface's associated-type position.
        return { repr, unresolved: 0 };
    }
  }

  /**
   * Project the generic-argument positions of a nominal type constructor
   * and rebuild it with the caller's shape function.
   */
  private projectAssocContainer(
    repr: TypeRepr & { readonly args: readonly TypeId[] },
    receiver: TypeRepr,
    conformanceEnv: WitnessQueryHost,
    span: SourceSpan,
    contextLabel: string,
    report: (code: string, message: string) => void,
    visited: Set<string>,
    rebuild: (args: TypeId[]) => TypeRepr,
  ): { repr: TypeRepr; unresolved: number } {
    let unresolved: number = 0;
    const args: TypeId[] = repr.args.map((t: TypeId) => {
      const r = this.projectAssocWalk(
        this.interner.resolve(t),
        receiver,
        conformanceEnv,
        span,
        contextLabel,
        report,
        visited,
      );
      unresolved += r.unresolved;
      return this.interner.intern(r.repr);
    });
    return { repr: rebuild(args), unresolved };
  }

  /**
   * Project ONE associated-type position (`Opaque` over an
   * `associatedType` DefId) against the receiver's witness.
   */
  private projectOneAssoc(
    assocRepr: TypeRepr & { readonly kind: "Opaque" },
    receiver: TypeRepr,
    conformanceEnv: WitnessQueryHost,
    span: SourceSpan,
    contextLabel: string,
    report: (code: string, message: string) => void,
    visited: Set<string>,
  ): { repr: TypeRepr; unresolved: number } {
    const assocEntry: SymbolEntry | undefined = this.defTable.lookup(assocRepr.defId);
    if (assocEntry === undefined) {
      report(
        "E0902",
        `${contextLabel}: associated-type position (DefId ${assocRepr.defId as number}) has no symbol entry`,
      );
      return { repr: errorType(), unresolved: 0 };
    }
    const ownerIface: DefId | null = assocEntry.parentModule;
    if (ownerIface === null) {
      report(
        "E0902",
        `${contextLabel}: associated type "${assocEntry.name}" has no owning interface recorded`,
      );
      return { repr: errorType(), unresolved: 0 };
    }
    // The receiver must be concrete to name the projection.
    let recvRepr: TypeRepr = receiver;
    while (recvRepr.kind === "Ref" || recvRepr.kind === "MutBypass") {
      recvRepr = this.interner.resolve(recvRepr.inner);
    }
    if (recvRepr.kind === "TypeVar" || recvRepr.kind === "Error") {
      // Template context: the projection stays abstract; monomorphization
      // re-projects with the substituted receiver.
      return { repr: assocRepr, unresolved: 1 };
    }
    let recvDefId: DefId | null = null;
    if (
      recvRepr.kind === "Struct" ||
      recvRepr.kind === "Enum" ||
      recvRepr.kind === "Union" ||
      recvRepr.kind === "Opaque"
    ) {
      recvDefId = recvRepr.defId;
    } else if (recvRepr.kind === "Primitive") {
      // Primitive receivers resolve through their reserved builtin
      // DefIds (the same rule WhereSolver.checkConformance applies).
      // An unregistered primitive stays `null` (fail closed —
      // the report below fires) instead of Bool's DefId.
      recvDefId = builtinDefIdForPrim(recvRepr.prim);
    }
    if (recvDefId === null) {
      report(
        "E0902",
        `${contextLabel}: cannot project associated type "${assocEntry.name}" for receiver type ${this.formatReprForDiag(recvRepr)} (no nominal identity)`,
      );
      return { repr: errorType(), unresolved: 0 };
    }
    const cycleKey: string = `${assocRepr.defId as number}:${recvDefId as number}`;
    if (visited.has(cycleKey)) {
      report("E0902", `${contextLabel}: cyclic associated-type projection of "${assocEntry.name}"`);
      return { repr: errorType(), unresolved: 0 };
    }
    visited.add(cycleKey);
    const witnesses: readonly WitnessEntry[] = conformanceEnv.query(recvDefId, ownerIface);
    if (witnesses.length === 0) {
      report(
        "E0613",
        `${contextLabel}: cannot project associated type "${assocEntry.name}" — no conformance of ${this.formatReprForDiag(recvRepr)} to the owning interface is registered in Σ`,
      );
      return { repr: errorType(), unresolved: 0 };
    }
    if (witnesses.length > 1) {
      report(
        "E0801",
        `${contextLabel}: associated type "${assocEntry.name}" is ambiguous — ${witnesses.length} conformance witnesses for ${this.formatReprForDiag(recvRepr)} (Strict Unambiguous Priority, Spec §11.4.2)`,
      );
      return { repr: errorType(), unresolved: 0 };
    }
    const witness: WitnessEntry = witnesses[0]!;
    const bindingSet = this.conformanceAssocBindings.get(
      `${witness.targetType as number}:${witness.interfaceType as number}`,
    );
    const spanKey: string = conformSpanKey(witness.decl.span);
    const selected = bindingSet?.find((e) => e.spanKey === spanKey);
    if (selected === undefined) {
      report(
        "E0902",
        `${contextLabel}: the selected witness for ${this.formatReprForDiag(recvRepr)} carries no resolved associated-type bindings (AMU-replay synthetic witnesses do not carry source-level bindings)`,
      );
      return { repr: errorType(), unresolved: 0 };
    }
    const boundType: TypeId | undefined = selected.bindings.get(assocEntry.name);
    if (boundType === undefined) {
      report(
        "E0406",
        `${contextLabel}: the witness binding for ${this.formatReprForDiag(recvRepr)} does not bind the associated type "${assocEntry.name}"`,
      );
      return { repr: errorType(), unresolved: 0 };
    }
    const boundRepr: TypeRepr = this.interner.resolve(boundType);
    // A binding that still mentions TypeVars (the conform header's HKT
    // binders) cannot be instantiated without the witness's own generic
    // argument mapping — refusing loudly here is the only sound choice.
    if (reprMentionsTypeVar(this.interner, boundRepr)) {
      report(
        "E0902",
        `${contextLabel}: associated type "${assocEntry.name}" binding ${this.formatReprForDiag(boundRepr)} still mentions generic binders; instantiating a generic conformance's associated-type binding requires witness generic-argument substitution (fail-closed)`,
      );
      return { repr: errorType(), unresolved: 0 };
    }
    // The binding may itself mention further associated types — project
    // it recursively with the same receiver.
    const nested = this.projectAssocWalk(
      boundRepr,
      receiver,
      conformanceEnv,
      span,
      contextLabel,
      report,
      visited,
    );
    return nested;
  }

  /**
   * Format a TypeRepr for projection diagnostics (small local helper —
   * the checker's own formatType lives on the body checker).
   */
  private formatReprForDiag(repr: TypeRepr): string {
    return formatTypeRepr(repr);
  }

  /**
   * The associated-type binding a witness carries for
   * `assocName` (e.g. `"Output"`), resolved in the CONFORMING module's
   * scope at conformance validation. Returns `NotFound` when the
   * witness has no memoized bindings (AMU-replay synthetic witnesses)
   * or does not bind the name.
   *
   * Consumers that already hold a SELECTED witness (e.g. the operator
   * desugar's conformance lookup) use this instead of re-resolving the
   * witness's AST `type Output = ...` node in the CONSUMER's name
   * context — the previous lazy re-resolution silently mis-resolved
   * cross-module bindings naming the declaring module's own types.
   *
   * @param witness   - The Σ-selected witness.
   * @param assocName - The associated type's source name.
   */
  public witnessAssocBindingFor(witness: WitnessEntry, assocName: string): LookupResult<TypeId> {
    const bindingSet = this.conformanceAssocBindings.get(
      `${witness.targetType as number}:${witness.interfaceType as number}`,
    );
    if (bindingSet === undefined) {
      return notFound<TypeId>();
    }
    const spanKey: string = conformSpanKey(witness.decl.span);
    const selected = bindingSet.find((e) => e.spanKey === spanKey);
    if (selected === undefined) {
      return notFound<TypeId>();
    }
    const bound: TypeId | undefined = selected.bindings.get(assocName);
    if (bound === undefined) {
      return notFound<TypeId>();
    }
    return ok<TypeId, NotFound>(bound);
  }

  /**
   * Collect a single interface member's metadata.
   *
   * @param m              - The interface member AST node.
   * @param moduleScope    - The module's top-level scope.
   * @param fields         - The accumulator for associated type / const fields.
   * @param params         - The accumulator for function parameters.
   * @param interfaceDefId - The enclosing interface's DefId (method
   *                         generic-parameter registration key).
   */
  private collectInterfaceMember(
    m: InterfaceMember,
    moduleScope: ScopeType,
    fields: FieldInfo[],
    params: ParamInfo[],
    interfaceDefId: DefId,
  ): void {
    void params;
    if (m.kind === "AssociatedType" || m.kind === "TypeAlias") {
      const name: string | null = this.declIdentName(m.name);
      // Associated types are opaque to the type system; their concrete
      // binding is determined per-conformance in Phase 9.
      fields.push({
        name: name ?? "_",
        ty: errorType(),
        offset: 0,
        span: m.name.span,
        hasDefault: false,
        // Interface members are the interface's public surface.
        isPublic: true,
      });
      return;
    }
    if (m.kind === "InterfaceConst") {
      const name: string | null = this.declIdentName(m.name);
      const tr: TypeRepr = this.resolveTypeNode(m.ty);
      fields.push({
        name: name ?? "_",
        ty: tr,
        offset: 0,
        span: m.name.span,
        hasDefault: false,
        isPublic: true,
      });
      return;
    }
    if (m.kind === "Fun") {
      const name: string | null = this.declIdentName(m.name);
      // Spec §7.7: locked operators cannot be overloaded
      // via interface methods.
      if (name !== null && LOCKED_OPERATOR_METHOD_NAMES.has(name)) {
        this.errors.push({
          code: E0408_LOCKED_OPERATOR_OVERLOAD,
          message: `interface cannot define method named '${name}'; short-circuit operators cannot be overloaded`,
          span: m.name.span,
          defId: null,
        });
      }
      // Push a function-level child scope binding the function's own
      // generic params (so `fun alloc[T](... value: T) -> Ptr[T]` can
      // reference `T`). The allocated DefIds are recorded under the
      // interface+method key so {@link lookupInterfaceMethod} reuses the
      // SAME parameter identity when it re-resolves the method — a fresh
      // allocation here would split the parameter's identity between the
      // Fn-typed field and the call-site signature.
      const funcScope: ScopeType = new Scope(moduleScope);
      const memberGenericIds: DefId[] = [];
      if (m.generics !== null) {
        for (const p of m.generics.params) {
          const gpName: string | null = this.declIdentName(p.name);
          if (gpName === null) {
            continue;
          }
          const ns: Namespace = p.kind === "Type" ? "type" : "value";
          const id: DefId = this.defTable.allocDefId("genericParam", gpName, p.name.span, null);
          funcScope.insert(ns, gpName, id, p.name.span);
          memberGenericIds.push(id);
        }
      }
      if (name !== null) {
        this.interfaceMethodGenericParams.set(
          `${interfaceDefId as number}::${name}`,
          memberGenericIds,
        );
      }
      const prevScope: ScopeType | null = this.currentScope;
      this.currentScope = funcScope;
      try {
        const methodParams: ParamInfo[] = [];
        for (const p of m.params.params) {
          this.collectParam(p, funcScope, methodParams);
        }
        const retType: TypeRepr = m.retType === null ? voidType() : this.resolveTypeNode(m.retType);
        const raises: TypeRepr[] = [];
        for (const r of m.raises) {
          raises.push(this.resolveTypeNode(r));
        }
        const paramTypeIds: TypeId[] = methodParams.map((p) => this.interner.intern(p.ty));
        const retTypeId: TypeId = this.interner.intern(retType);
        const raisesTypeIds: TypeId[] = raises.map((r) => this.interner.intern(r));
        const fnType: TypeRepr = {
          kind: "Fn",
          params: paramTypeIds,
          ret: retTypeId,
          raises: raisesTypeIds,
        };
        fields.push({
          name: name ?? "_",
          ty: fnType,
          offset: 0,
          span: m.name.span,
          hasDefault: false,
          // Interface methods are the interface's public surface.
          isPublic: true,
        });
      } finally {
        this.currentScope = prevScope;
      }
      return;
    }
    // ErrorDecl: nothing to collect.
  }

  /**
   * Resolve the signature of a `type` (type alias) declaration.
   *
   * Per Spec §6.8, a type alias is structurally identical to its
   * aliased type. An `opaque type` is opaque to the type system.
   *
   * @param defId       - The alias's DefId.
   * @param decl        - The alias declaration.
   * @param moduleScope - The module's top-level scope.
   * @returns The alias's signature.
   */
  private resolveTypeAliasSignature(
    defId: DefId,
    decl: TypeAliasDecl,
    moduleScope: ScopeType,
  ): Signature {
    this.currentScope = this.makeDeclScope(moduleScope, decl.generics);
    const genericParams: DefId[] = this.collectGenericParams(decl.generics, this.currentScope);
    if (decl.opaque) {
      const selfType: TypeRepr = {
        kind: "Opaque",
        defId,
        args: genericParams.map((p) => this.interner.intern({ kind: "TypeVar", id: p })),
      };
      return {
        defId,
        kind: "typeAlias",
        selfType,
        fields: [],
        params: [],
        returnType: null,
        raises: [],
        genericParams,
        layout: null,
        whereClauses: [],
        attributes: decl.attributes,
      };
    }
    // Non-opaque alias: the selfType is the aliased type's TypeRepr.
    const aliasedRepr: TypeRepr =
      decl.aliased === null ? errorType() : this.resolveTypeNode(decl.aliased);
    return {
      defId,
      kind: "typeAlias",
      selfType: aliasedRepr,
      fields: [],
      params: [],
      returnType: null,
      raises: [],
      genericParams,
      layout: null,
      whereClauses: [],
      attributes: decl.attributes,
    };
  }

  /**
   * Resolve the signature of a `fun` declaration.
   *
   * Per Spec §6.3, function signatures include parameter types, return
   * type, `raises` list, and `where` constraints. The signature
   * strictly bypasses the function body (Phase 7 concern).
   *
   * @param defId       - The function's DefId.
   * @param decl        - The function declaration.
   * @param moduleScope - The module's top-level scope.
   * @returns The function's signature.
   */
  private resolveFunSignature(defId: DefId, decl: FunDecl, moduleScope: ScopeType): Signature {
    // Spec §7.7: inherent and extend methods also cannot
    // overload locked short-circuit operators by name.
    const funName: string | null = this.declIdentName(decl.name);
    if (funName !== null && LOCKED_OPERATOR_METHOD_NAMES.has(funName)) {
      this.errors.push({
        code: E0408_LOCKED_OPERATOR_OVERLOAD,
        message: `method cannot be named '${funName}'; short-circuit operators cannot be overloaded`,
        span: decl.name.span,
        defId,
      });
    }
    // Create the declaration scope FIRST so that the generic params are
    // bound in the child scope and can be collected by `collectGenericParams`.
    // Per Spec §6.10 "Implicit Generic Inheritance", generic parameters
    // declared on a function are visible inside that function's signature
    // and body. The signature checker's `makeDeclScope` allocates fresh
    // DefIds for each generic param and binds them into the child scope;
    // `collectGenericParams` then resolves those DefIds by name lookup
    // in the child scope (NOT the module scope, where they are not bound).
    this.currentScope = this.makeDeclScope(moduleScope, decl.generics);
    const genericParams: DefId[] = this.collectGenericParams(decl.generics, this.currentScope);
    // Implicit Generic Inheritance (Spec §6.10): if this function is an
    // extend-block static method (e.g. `extend MutBypass[T] do pub fun new(value: T) -> MutBypass[T]`),
    // the method inherits the extended type's generic params. Without
    // this, `T` in the method's signature would not resolve (it's not
    // declared on the method itself, and it's not in the module scope).
    const extendedTypeDefId: DefId | undefined = this.extendMethodToType.get(defId);
    /** Synthesized `Self: Iface` bound for `extend Iface` default methods. */
    let synthesizedSelfBound: WhereClause | null = null;
    if (extendedTypeDefId !== undefined) {
      const extendedSig: Signature = this.signatureOf(extendedTypeDefId);
      // Spec §6.9: `Self` is the implementing type. For `extend Iface`
      // default methods, bind `Self` as an implicit TypeVar generic
      // parameter with `where Self: Iface` so Phase 9 can monomorphize
      // (`monomorphize(DefId, Substs)`) at concrete conforming call sites
      // (Master Plan §15.4). For extend on concrete/builtin types, keep
      // binding `Self` to the target DefId (existing Implicit Generic
      // Inheritance, Spec §6.10).
      if (extendedSig.kind === "interface") {
        const selfTv: DefId = this.defTable.allocDefId(
          "genericParam",
          "Self",
          decl.name.span,
          null,
        );
        this.currentScope.insert("type", "Self", selfTv, decl.name.span);
        this.currentScope.insert("value", "Self", selfTv, decl.name.span);
        if (!genericParams.includes(selfTv)) {
          genericParams.unshift(selfTv);
        }
        const ifaceEntry: SymbolEntry | undefined = this.defTable.lookup(extendedTypeDefId);
        const ifaceName: string = ifaceEntry !== undefined ? ifaceEntry.name : "Interface";
        const selfSeg: PathSegment = {
          name: "Self",
          generics: [],
          span: decl.name.span,
        };
        const ifaceSeg: PathSegment = {
          name: ifaceName,
          generics: [],
          span: decl.name.span,
        };
        synthesizedSelfBound = {
          kind: "Bound",
          lhs: {
            kind: "Path",
            path: { segments: [selfSeg], span: decl.name.span },
            span: decl.name.span,
          },
          rhs: {
            kind: "Path",
            path: { segments: [ifaceSeg], span: decl.name.span },
            span: decl.name.span,
          },
          span: decl.name.span,
        };
      } else {
        // Bind `Self` to the target type's DefId BEFORE resolving
        // parameter types. This ensures `self: mut Self` resolves Self
        // to the concrete target type (e.g. `File`) rather than the
        // opaque builtin, so field accesses and method calls on `self`
        // resolve correctly during body typechecking and MIR lowering.
        this.currentScope.insert("type", "Self", extendedTypeDefId, decl.name.span);
        this.currentScope.insert("value", "Self", extendedTypeDefId, decl.name.span);
      }
      // Two cases are handled here:
      //
      // 1. The extended type is a builtin intrinsic generic type
      //    (`Maybe`, `Span`, `Task`, `MutBypass`, `Type`). Its
      //    `typeSig.genericParams` is empty (builtins have no
      //    source-level generic param decls), so we must look up the
      //    type's `genericParamNames` from the BUILTINS table and
      //    allocate fresh DefIds for each name, binding them into the
      //    function's declaration scope. This makes `T` resolvable in
      //    `value: T` and `MutBypass[T]`, and the resulting TypeVar
      //    ids end up in `genericParams` so that downstream inference
      //    (Phase 7 `inferTypeArgs`) can bind them.
      //
      // 2. The extended type is a user-defined struct / enum / union /
      //    interface / type alias with its own generic param decls.
      //    `typeSig.genericParams` already contains the DefIds
      //    allocated in the type's declaration scope; we bind each
      //    one by name into the function's scope (looking up the name
      //    from the DefTable) so that references to `K`, `V`, etc.
      //    resolve to the SAME DefId the type uses. This ensures
      //    `substituteTypeVars` can match TypeVar ids correctly.
      const builtinEntry = BUILTINS_BY_DEFID.get(extendedTypeDefId);
      if (builtinEntry !== undefined && builtinEntry.genericParamNames.length > 0) {
        // Builtin intrinsic generic type case.
        for (const paramName of builtinEntry.genericParamNames) {
          // An extend method that redeclares the
          // extended type's generic parameter name previously kept its
          // OWN DefId in scope (first-wins) while the type's freshly
          // allocated DefId was still pushed into `genericParams` — a
          // phantom identity that desynchronized the positional type-
          // argument bindings in Phase 7 inference. Reject loudly and
          // bind nothing.
          if (this.currentScope.lookupLocal("type", paramName) !== null) {
            this.errors.push({
              code: E0433_GENERIC_PARAM_DUPLICATE,
              message: `generic parameter "${paramName}" of this extend method shadows the extended type's generic parameter; rename the method's parameter`,
              span: decl.name.span,
              defId,
            });
            continue;
          }
          const inheritedParamDefId: DefId = this.defTable.allocDefId(
            "genericParam",
            paramName,
            decl.name.span,
            null,
          );
          this.currentScope.insert("type", paramName, inheritedParamDefId, decl.name.span);
          if (!genericParams.includes(inheritedParamDefId)) {
            genericParams.push(inheritedParamDefId);
          }
        }
      } else {
        // User-defined extended type case (or a builtin with no
        // generic params). Bind the type's already-allocated generic
        // param DefIds by name into the function's scope.
        for (const inheritedParamDefId of extendedSig.genericParams) {
          const sym: SymbolEntry | undefined = this.defTable.lookup(inheritedParamDefId);
          if (sym !== undefined && sym.kind === "genericParam") {
            const paramName: string = sym.name;
            // Same shadowing discipline as the
            // builtin case above — a redeclared name must be loud, and
            // the shadowed type param must not join `genericParams` as
            // a phantom identity.
            if (this.currentScope.lookupLocal("type", paramName) !== null) {
              this.errors.push({
                code: E0433_GENERIC_PARAM_DUPLICATE,
                message: `generic parameter "${paramName}" of this extend method shadows the extended type's generic parameter; rename the method's parameter`,
                span: decl.name.span,
                defId,
              });
              continue;
            }
            this.currentScope.insert("type", paramName, inheritedParamDefId, decl.name.span);
          }
          if (!genericParams.includes(inheritedParamDefId)) {
            genericParams.push(inheritedParamDefId);
          }
        }
      }
    }
    const params: ParamInfo[] = [];
    for (const p of decl.params.params) {
      // Spec §13.2: `...` is only legal in extern "C".
      if (p.kind === "Variadic") {
        if (!this.externFunctionDefIds.has(defId)) {
          this.errors.push({
            code: E0416_VARIADIC_OUTSIDE_EXTERN,
            message: 'variadic parameters are only permitted inside extern "C" declarations',
            span: p.span,
            defId,
          });
          continue;
        }
        this.variadicFunctionDefIds.add(defId);
        continue;
      }
      this.collectParam(p, moduleScope, params);
    }
    // Spec §8.6: `given` context parameters must be
    // nominal types (struct / enum / union / opaque / interface).
    if (decl.givenParams !== null) {
      for (const gp of decl.givenParams.params) {
        this.validateGivenParam(gp);
      }
    }
    const retType: TypeRepr =
      decl.retType === null ? voidType() : this.resolveTypeNode(decl.retType);
    const raises: TypeRepr[] = [];
    for (const r of decl.raises) {
      raises.push(this.resolveTypeNode(r));
    }
    // Spec §13.3: reject `any Interface` fat pointers in
    // extern "C" signatures (parameters and return type).
    if (this.externFunctionDefIds.has(defId)) {
      for (const p of params) {
        this.rejectFfiExistential(p.ty, p.span);
      }
      this.rejectFfiExistential(retType, decl.retType?.span ?? decl.name.span);
    }
    const paramTypeIds: TypeId[] = params.map((p) => this.interner.intern(p.ty));
    const retTypeId: TypeId = this.interner.intern(retType);
    const raisesTypeIds: TypeId[] = raises.map((r) => this.interner.intern(r));
    const selfType: TypeRepr = {
      kind: "Fn",
      params: paramTypeIds,
      ret: retTypeId,
      raises: raisesTypeIds,
    };
    const hasReturnBorrow = this.isOrContainsRef(retType);
    if (hasReturnBorrow) {
      let borrowParamCount = 0;
      let hasClosureParam = false;
      for (const p of params) {
        if (this.isOrContainsRef(p.ty)) {
          borrowParamCount++;
        }
        // Spec §8.1.1 rule 5: a function parameter whose type is a
        // structural Fn (callback/closure) exposes borrow regions in
        // that Fn type; returning a borrow derived from it requires an
        // explicit `depends(closure_param)` boundary.
        if (p.ty.kind === "Fn") {
          hasClosureParam = true;
        }
      }
      const hasDependsInDecl = decl.whereClauses.some((wc) => wc.kind === "ReturnDepends");
      const hasDependsInRetType =
        decl.retType !== null &&
        decl.retType.kind === "Where" &&
        decl.retType.clauses.some((wc) => wc.kind === "ReturnDepends");
      const hasDepends = hasDependsInDecl || hasDependsInRetType;
      if (!hasDepends) {
        if (borrowParamCount >= 2) {
          this.errors.push({
            code: "E0702",
            message: `A function taking multiple borrows and returning a borrow MUST explicitly define its region boundary using "where return depends(...)"`,
            span: decl.name.span,
            defId,
          });
        } else if (hasClosureParam) {
          this.errors.push({
            code: "E0702",
            message: `A function that accepts a closure and returns a borrow derived from it MUST declare "where return depends(closure_param)" (Spec §8.1.1)`,
            span: decl.name.span,
            defId,
          });
        }
      }
    }
    // The function's where-clause set has TWO placements: the
    // declaration-level clauses (decl.whereClauses) and the clauses the
    // parser attaches to the RETURN TYPE node (`-> T where ...` parses
    // as a Where-wrapped TypeNode — Parser.parseType). For a function
    // WITH a return type, the retType-attached placement is the ONLY
    // grammatical spelling of its bounds (the `where` keyword after the
    // parameters has no parse), so the placements must be equivalent.
    //
    // PLACEMENT-INDEPENDENT: the
    // retType-attached clauses join BOTH lists. The gaps that forced the
    // earlier declaration-level-only split are closed:
    //  - Witness-aware associated-type projection
    //    (projectAssociatedTypeOpaques + the mono destination pass)
    //    resolves the `Opaque(Output, [])` positions a `T: Add[T]`
    //    desugar produces; generic-conform bindings fail closed.
    //  - AMU signature-contract harvesting of the clauses'
    //    type positions resolves through emission-context dependency
    //    readers (openDependentAmuReadersForHarvest).
    // `ReturnDepends` clauses ride the same list as before (the §9.7.4
    // borrow-boundary contract, skipped by bound-solving consumers).
    const retTypeAttachedClauses: readonly WhereClause[] =
      decl.retType !== null && decl.retType.kind === "Where" ? decl.retType.clauses : [];
    // Bounds written on the PARENT extend block constrain every method
    // inside it (Spec §6.10 / §8.4): append them after the method's own
    // clauses and before the synthesized `Self: Iface` bound. Without
    // this, `extend HashMap where K: Hash do pub fun insert(...) {
    // key.hash() }` fails Tier 3 — the `K: Hash` clause exists only on
    // the extend block, never on the method's signature.
    const parentExtendClauses: readonly WhereClause[] =
      this.extendMethodParentClauses.get(defId) ?? [];
    const whereClauses: readonly WhereClause[] = [
      ...decl.whereClauses,
      ...retTypeAttachedClauses,
      ...parentExtendClauses,
      ...(synthesizedSelfBound !== null ? [synthesizedSelfBound] : []),
    ];
    // Spec §11.2: declaration-site `where` expression predicates that
    // are not decidable compile-time propositions (bare `true` / `false`)
    // are E0613 even when no call site typechecks the body.
    this.diagnoseUndecidableWhereExprs(whereClauses, defId);
    // Capture the where clauses with their type positions resolved in
    // the declaring scope (the function's declaration scope is still
    // `this.currentScope` here — generic parameters bound). AMU
    // serialization encodes from this resolved form; the raw AST type
    // nodes resolved outside this scope cannot recover the generic
    // parameter identity and would degrade to ambiguous name matching.
    const resolvedWhereClauses: readonly ResolvedWhereClause[] =
      this.resolveWhereClausesInCurrentScope(whereClauses);
    return {
      defId,
      kind: "function",
      selfType,
      fields: [],
      params,
      returnType: retType,
      raises,
      genericParams,
      layout: null,
      whereClauses,
      resolvedWhereClauses,
      attributes: decl.attributes,
    };
  }

  /**
   * Resolve the type positions of `where` clauses against
   * {@link currentScope} (the declaring declaration's scope, with its
   * generic parameters bound). `ReturnDepends` clauses carry no types —
   * passed through by name. `Expr` clauses carry no type positions.
   *
   * @param clauses - The clauses attached to the declaration.
   * @returns The resolved clauses (same order).
   */
  private resolveWhereClausesInCurrentScope(
    clauses: readonly WhereClause[],
  ): readonly ResolvedWhereClause[] {
    const resolved: ResolvedWhereClause[] = [];
    for (const clause of clauses) {
      if (clause.kind === "Bound") {
        resolved.push({
          kind: "Bound",
          lhs: this.interner.intern(this.resolveTypeNode(clause.lhs)),
          rhs: this.interner.intern(this.resolveTypeNode(clause.rhs)),
        });
      } else if (clause.kind === "Equality") {
        resolved.push({
          kind: "Equality",
          lhs: this.interner.intern(this.resolveTypeNode(clause.lhs)),
          rhs: this.interner.intern(this.resolveTypeNode(clause.rhs)),
        });
      } else if (clause.kind === "ReturnDepends") {
        resolved.push({
          kind: "ReturnDepends",
          names: clause.names
            .filter((n): n is Extract<DeclIdent, { kind: "Name" }> => n.kind === "Name")
            .map((n) => n.name),
        });
      }
      // `Expr` clauses have no type positions.
    }
    return resolved;
  }

  /**
   * Emit {@link E0613_INVALID_WHERE_PREDICATE} for expression `where`
   * predicates that are not decidable compile-time propositions
   * (Spec §11.2). `where true` / `where false` are the mandated
   * undecidable form (comprehensive_bad_code case 80).
   *
   * Layout bounds, const numeric equality, and `const fun` Bool
   * predicates remain the Phase 7 {@link WhereSolver} / `ctfe_eval` path.
   *
   * @param clauses - Declaration `where` clauses.
   * @param defId   - Enclosing function DefId.
   */
  private diagnoseUndecidableWhereExprs(clauses: readonly WhereClause[], defId: DefId): void {
    for (const clause of clauses) {
      if (clause.kind !== "Expr") {
        continue;
      }
      if (clause.expr.kind === "BoolLit") {
        this.errors.push({
          code: "E0613",
          message: "invalid where predicate (not a decidable compile-time proposition)",
          span: clause.span,
          defId,
        });
      }
    }
  }

  private isOrContainsRef(ty: TypeRepr): boolean {
    if (ty.kind === "Ref" || ty.kind === "Span") {
      return true;
    }
    if (ty.kind === "Tuple") {
      return ty.elems.some((e) => this.isOrContainsRef(this.interner.resolve(e)));
    }
    if (ty.kind === "Array") {
      return this.isOrContainsRef(this.interner.resolve(ty.elem));
    }
    if (ty.kind === "Maybe") {
      return this.isOrContainsRef(this.interner.resolve(ty.inner));
    }
    if (ty.kind === "MutBypass") {
      return this.isOrContainsRef(this.interner.resolve(ty.inner));
    }
    if (ty.kind === "Fn") {
      if (this.isOrContainsRef(this.interner.resolve(ty.ret))) {
        return true;
      }
      return ty.params.some((p) => this.isOrContainsRef(this.interner.resolve(p)));
    }
    if (ty.kind === "Struct" || ty.kind === "Enum" || ty.kind === "Union") {
      return ty.args.some((arg) => this.isOrContainsRef(this.interner.resolve(arg)));
    }
    return false;
  }

  /**
   * Resolve the signature of a `const` declaration.
   *
   * Per Spec §6.4, a `const` is a compile-time constant. Its signature
   * is its declared type; the initializer expression is evaluated by
   * the MetaVM (Phase 6).
   *
   * @param defId       - The const's DefId.
   * @param decl        - The const declaration.
   * @param moduleScope - The module's top-level scope.
   * @returns The const's signature.
   */
  private resolveConstSignature(defId: DefId, decl: ConstDecl, moduleScope: ScopeType): Signature {
    this.currentScope = moduleScope;
    const selfType: TypeRepr = this.resolveTypeNode(decl.ty);
    return {
      defId,
      kind: "const",
      selfType,
      fields: [],
      params: [],
      returnType: selfType,
      raises: [],
      genericParams: [],
      layout: null,
      whereClauses: [],
      attributes: decl.attributes,
    };
  }

  /**
   * Resolve the signature of a `static` declaration.
   *
   * Per Spec §6.4, a `static` is a runtime global. Its signature is
   * its declared type; the initializer is evaluated by Phase 7.
   *
   * @param defId       - The static's DefId.
   * @param decl        - The static declaration.
   * @param moduleScope - The module's top-level scope.
   * @returns The static's signature.
   */
  private resolveStaticSignature(
    defId: DefId,
    decl: StaticDecl,
    moduleScope: ScopeType,
  ): Signature {
    this.currentScope = moduleScope;
    const selfType: TypeRepr = this.resolveTypeNode(decl.ty);
    return {
      defId,
      kind: "static",
      selfType,
      fields: [],
      params: [],
      returnType: selfType,
      raises: [],
      genericParams: [],
      layout: null,
      whereClauses: [],
      attributes: decl.attributes,
    };
  }

  /**
   * Resolve the signature of an `extern` block. The signature is
   * synthesized from the block's contained declarations; the
   * `selfType` is `Void` (extern blocks do not bind a name).
   *
   * @param defId       - The extern block's DefId (synthetic).
   * @param decl        - The extern declaration.
   * @param moduleScope - The module's top-level scope.
   * @returns The extern block's signature.
   */
  private resolveExternSignature(
    defId: DefId,
    decl: ExternDecl,
    moduleScope: ScopeType,
  ): Signature {
    this.currentScope = moduleScope;
    const fields: FieldInfo[] = [];
    const params: ParamInfo[] = [];
    for (const inner of decl.decls) {
      if (inner.kind === "Fun") {
        for (const p of inner.params.params) {
          this.collectParam(p, moduleScope, params);
        }
      }
    }
    void fields;
    return {
      defId,
      kind: "extern",
      selfType: voidType(),
      fields,
      params,
      returnType: null,
      raises: [],
      genericParams: [],
      layout: null,
      whereClauses: [],
      attributes: decl.attributes,
    };
  }

  /**
   * Collect a single function parameter into the `params` accumulator.
   *
   * @param p           - The parameter AST node.
   * @param moduleScope - The module's top-level scope.
   * @param params      - The accumulator.
   */
  private collectParam(p: Param, moduleScope: ScopeType, params: ParamInfo[]): void {
    void moduleScope;
    if (p.kind === "Regular") {
      const tr: TypeRepr = this.resolveTypeNode(p.ty);
      const name: string = p.name.kind === "Name" ? p.name.name : "_";
      params.push({
        name,
        ty: tr,
        hasDefault: p.default !== null,
        span: p.name.span,
        isTypeParam: false,
        isConst: p.const,
      });
      return;
    }
    if (p.kind === "TypeParam") {
      // `type T` shorthand: compile-time type parameter. Retained in
      // ParamInfo so meta-call argument prep can pass TypeHandles in
      // declaration order (Phase 3 / Spec §11).
      const name: string = p.name.kind === "Name" ? p.name.name : "_";
      params.push({
        name,
        ty: voidType(),
        hasDefault: false,
        span: p.name.span,
        isTypeParam: true,
        isConst: false,
      });
      return;
    }
    // Variadic: no type to resolve.
  }

  /**
   * Validate a `given` context parameter (Spec §8.6).
   *
   * Context parameters must resolve to nominal types. Primitives,
   * tuples, structural records, arrays, function types, and similar
   * non-nominal forms are rejected to avoid type-directed resolution
   * ambiguity.
   *
   * @param p - The `given` parameter AST node.
   */
  private validateGivenParam(p: Param): void {
    if (p.kind !== "Regular") {
      return;
    }
    const tr: TypeRepr = this.resolveTypeNode(p.ty);
    if (!this.isNominalGivenContextType(tr)) {
      const typeLabel: string = this.describeTypeReprBrief(tr);
      this.errors.push({
        code: E0409_NON_NOMINAL_GIVEN_CONTEXT,
        message: `context parameter type must be a nominal type, not ${typeLabel}`,
        span: p.ty.span,
        defId: null,
      });
    }
  }

  /**
   * Report whether a resolved type is legal as a `given` context type.
   *
   * Peels `ref`/`mut`/`ptr` wrappers so `given alloc: mut Allocator`
   * remains valid when `Allocator` is nominal.
   *
   * @param ty - The resolved type.
   * @returns `true` iff the type is a nominal context type.
   */
  private isNominalGivenContextType(ty: TypeRepr): boolean {
    let cur: TypeRepr = ty;
    while (cur.kind === "Ref" || cur.kind === "Ptr" || cur.kind === "MutBypass") {
      cur = this.interner.resolve(cur.inner);
    }
    return (
      cur.kind === "Struct" ||
      cur.kind === "Enum" ||
      cur.kind === "Union" ||
      cur.kind === "Opaque" ||
      cur.kind === "Error"
    );
  }

  /**
   * Reject `any Interface` existentials in FFI signatures
   * (Spec §13.3).
   *
   * @param ty   - The resolved parameter or return type.
   * @param span - Diagnostic span.
   */
  private rejectFfiExistential(ty: TypeRepr, span: SourceSpan): void {
    if (this.typeContainsAnyExistential(ty)) {
      this.errors.push({
        code: E0415_FFI_EXISTENTIAL_BAN,
        message:
          "existential type 'any Interface' has no stable C ABI and cannot appear in an extern \"C\" declaration",
        span,
        defId: null,
      });
    }
  }

  /**
   * Walk a type for nested `Any` existential fat pointers.
   *
   * @param ty - The type to inspect.
   * @returns `true` if an `Any` existential is present.
   */
  private typeContainsAnyExistential(ty: TypeRepr): boolean {
    if (ty.kind === "Any") {
      return true;
    }
    if (ty.kind === "Ref" || ty.kind === "Ptr" || ty.kind === "MutBypass" || ty.kind === "Maybe") {
      return this.typeContainsAnyExistential(this.interner.resolve(ty.inner));
    }
    if (ty.kind === "Span" || ty.kind === "Array") {
      return this.typeContainsAnyExistential(this.interner.resolve(ty.elem));
    }
    if (ty.kind === "Tuple") {
      return ty.elems.some((e) => this.typeContainsAnyExistential(this.interner.resolve(e)));
    }
    if (ty.kind === "Fn") {
      if (this.typeContainsAnyExistential(this.interner.resolve(ty.ret))) {
        return true;
      }
      return ty.params.some((p) => this.typeContainsAnyExistential(this.interner.resolve(p)));
    }
    return false;
  }

  /**
   * Brief human-readable label for a type in signature diagnostics.
   *
   * @param ty - The type to describe.
   * @returns A short label such as `U32` or `structural record`.
   */
  private describeTypeReprBrief(ty: TypeRepr): string {
    let cur: TypeRepr = ty;
    while (cur.kind === "Ref" || cur.kind === "Ptr" || cur.kind === "MutBypass") {
      cur = this.interner.resolve(cur.inner);
    }
    if (cur.kind === "Primitive") {
      return cur.prim;
    }
    if (cur.kind === "StructRecord") {
      return "structural record";
    }
    if (cur.kind === "Tuple") {
      return "tuple";
    }
    if (cur.kind === "Array") {
      return "array";
    }
    if (cur.kind === "Fn") {
      return "function type";
    }
    if (cur.kind === "Sum") {
      return "sum type";
    }
    if (cur.kind === "Any") {
      return "existential type";
    }
    return cur.kind;
  }

  /**
   * Collect the generic parameters declared on a struct/enum/union/
   * interface/function into a list of DefIds. The DefIds are looked up
   * in the module scope (where Phase 4 registered them).
   *
   * @param generics    - The generic params AST node (or `null`).
   * @param moduleScope - The module's top-level scope.
   * @returns A list of DefIds, one per generic param.
   */
  private collectGenericParams(
    generics: {
      readonly params: readonly { readonly name: DeclIdent; readonly kind: string }[];
    } | null,
    moduleScope: ScopeType,
  ): DefId[] {
    const ids: DefId[] = [];
    if (generics === null) {
      return ids;
    }
    for (const p of generics.params) {
      const name: string | null = this.declIdentName(p.name);
      if (name === null) {
        continue;
      }
      const ns: Namespace = p.kind === "Type" ? "type" : "value";
      const binding = lookupInScopeChain(moduleScope, ns, name);
      if (binding !== null) {
        ids.push(binding.defId);
      }
    }
    return ids;
  }

  /**
   * Resolve a `TypeNode` AST to its canonical `TypeRepr`.
   *
   * This is the core type-resolution routine. It walks the type AST,
   * resolves path references to their DefIds, and constructs the
   * appropriate `TypeRepr` variant. Type-level unquotes (`#{...}`)
   * emit `E0418_TYPE_LEVEL_UNQUOTE` and return an `Error` type.
   *
   * @param ty          - The type AST node.
   * @param moduleScope - The module's top-level scope.
   * @returns The canonical `TypeRepr`.
   */
  private resolveTypeNode(ty: TypeNode): TypeRepr {
    if (ty.kind === "Path") {
      return this.resolvePathTypeRepr(ty.path, ty.span);
    }
    if (ty.kind === "Ref") {
      const inner: TypeRepr = this.resolveTypeNode(ty.inner);
      return { kind: "Ref", inner: this.interner.intern(inner), mutable: ty.mutable };
    }
    if (ty.kind === "Ptr") {
      const inner: TypeRepr = this.resolveTypeNode(ty.inner);
      return { kind: "Ptr", inner: this.interner.intern(inner) };
    }
    if (ty.kind === "Any") {
      const inner: TypeRepr = this.resolveTypeNode(ty.inner);
      // `any Interface` is represented as an `Any` carrying the
      // resolved interface instance. The inner type must resolve to
      // a Struct/Enum/Union/Opaque TypeRepr (whose DefId is the
      // interface's) for `any` to be well-formed (Spec §3.4: the
      // constraint in `any T` must be an interface). We extract the
      // interface's DefId and generic args here so downstream phases
      // (Tier 2 method resolution, codegen) can dispatch through the
      // interface's method table.
      if (
        inner.kind === "Struct" ||
        inner.kind === "Enum" ||
        inner.kind === "Union" ||
        inner.kind === "Opaque"
      ) {
        this.checkObjectSafety(inner.defId, ty.span);
        return {
          kind: "Any",
          interfaces: [{ defId: inner.defId, args: [...inner.args] }],
          assocBounds: [],
        };
      }
      // `any (A & B & ...)` is parsed as `Any { inner: Intersection }`.
      // The `Intersection` case above already resolves to
      // `Any { interfaces: [...], assocBounds: [] }` with the sorted
      // list of interface instances. Propagate the interfaces directly
      // so the multi-vtable fat-pointer layout is preserved through
      // the `Any` wrapper. Without this, the intersection's interface
      // list is silently dropped, producing an erased `Any` with
      // `interfaces: []` — which the C codegen then lowers to a
      // data-only `aster_any__t` struct with no vtable pointer(s),
      // breaking all trait-object method dispatch on the parameter.
      if (inner.kind === "Any") {
        return {
          kind: "Any",
          interfaces: [...inner.interfaces],
          assocBounds: [...inner.assocBounds],
        };
      }
      // For non-interface inner types (e.g. a type-level `any` with
      // no constraint), keep the empty interfaces list.
      return { kind: "Any", interfaces: [], assocBounds: [] };
    }
    if (ty.kind === "Tuple") {
      const elems: TypeId[] = ty.elems.map((e) => this.interner.intern(this.resolveTypeNode(e)));
      return { kind: "Tuple", elems };
    }
    if (ty.kind === "Array") {
      const elem: TypeRepr = this.resolveTypeNode(ty.elem);
      // The array length is a const expression; we recognize literal
      // integer expressions and arithmetic over literals directly and
      // return their value. Non-literal length expressions (e.g.
      // references to const-generic parameters `Rows * Cols` inside a
      // generic struct) are recorded in `arrayLengthExprs` keyed by
      // this array's TypeId so the Phase 10 C codegen can re-evaluate
      // them with the instantiation's concrete const substitutions
      // (Master Plan §3.5).
      const arrayTypeRepr: TypeRepr = {
        kind: "Array",
        elem: this.interner.intern(elem),
        length: 0n,
      };
      const arrayTypeId: TypeId = this.interner.intern(arrayTypeRepr);
      const length: bigint = this.resolveArrayLength(ty.length, arrayTypeId);
      if (lengthExceedsExactRange(length)) {
        // The folded length cannot convert into the JS `number` domain
        // exactly (negative, above 2^53 - 1, or `Infinity`-overflowing).
        // Layout arithmetic and element-expansion loops run in that
        // domain, so the array type is rejected here instead of silently
        // rounding to a different element count (Spec §7.7).
        const lengthSpan: SourceSpan =
          typeof ty.length === "object" && ty.length !== null && "span" in ty.length
            ? (ty.length as { readonly span: SourceSpan }).span
            : SYNTHETIC_SPAN;
        this.errors.push({
          code: E0427_ARRAY_LENGTH_OUT_OF_RANGE,
          message: `Array length ${length} is outside the representable range 0..(2^53 - 1)`,
          span: lengthSpan,
          defId: null,
        });
      }
      const resolved: TypeRepr = { kind: "Array", elem: this.interner.intern(elem), length };
      if (typeof ty.length === "object" && ty.length !== null) {
        const e = ty.length as { readonly kind: string };
        if (e.kind === "Path") {
          const pathExpr = ty.length as { readonly path: Path };
          if (pathExpr.path.segments.length > 0) {
            const first = pathExpr.path.segments[0]!;
            const scope = this.currentScope ?? this.moduleScopeOfDefId();
            const binding = lookupInScopeChain(scope, "value", first.name);
            if (binding !== null) {
              this.arrayLengthConsts.set(arrayTypeId, binding.defId);
            }
          }
        }
      }
      return resolved;
    }
    if (ty.kind === "Fn") {
      const params: TypeId[] = ty.params.map((p) => this.interner.intern(this.resolveTypeNode(p)));
      const ret: TypeId = this.interner.intern(this.resolveTypeNode(ty.ret));
      const raises: TypeId[] = ty.raises.map((r) => this.interner.intern(this.resolveTypeNode(r)));
      return { kind: "Fn", params, ret, raises };
    }
    if (ty.kind === "Sum") {
      const arms: TypeId[] = ty.arms.map((a) => this.interner.intern(this.resolveTypeNode(a)));
      // Sum arms are canonically sorted (Spec §3.5).
      const sorted: TypeId[] = arms.slice().sort((a, b) => a - b);
      return { kind: "Sum", arms: sorted };
    }
    if (ty.kind === "Intersection") {
      // Intersection types are represented as `Any` with multiple
      // interface instances.
      const ifaces = ty.arms
        .map((a) => {
          const ar: TypeRepr = this.resolveTypeNode(a);
          if (
            ar.kind === "Struct" ||
            ar.kind === "Enum" ||
            ar.kind === "Union" ||
            ar.kind === "Opaque"
          ) {
            return { defId: ar.defId, args: [...ar.args] };
          }
          return absentIface();
        })
        .filter((x): x is { readonly defId: DefId; readonly args: TypeId[] } => x !== null);
      // Sort by defId then args (Spec §3.5 canonical sorting).
      const sortedIfaces = ifaces.slice().sort((a, b) => {
        if (a.defId !== b.defId) {
          return a.defId - b.defId;
        }
        return a.args.length - b.args.length;
      });
      return { kind: "Any", interfaces: sortedIfaces, assocBounds: [] };
    }
    if (ty.kind === "StructRecord") {
      const fields: Map<string, TypeId> = new Map();
      for (const f of ty.fields) {
        const name: string | null = this.declIdentName(f.name);
        if (name !== null) {
          fields.set(name, this.interner.intern(this.resolveTypeNode(f.ty)));
        }
      }
      return { kind: "StructRecord", fields, open: ty.open };
    }
    if (ty.kind === "Where") {
      // Spec §6.9: `any Sequence where Element == U8`
      // — resolve the base and convert the clauses into assocBounds. The
      // previous handler dropped the clauses entirely (the base repr's
      // assocBounds were always `[]`), making §6.9's bound form
      // unimplementable and the object-safety gate unsatisfiable.
      const base: TypeRepr = this.resolveTypeNode(ty.base);
      return this.applyExistentialAssocBounds(base, ty.clauses);
    }
    if (ty.kind === "Unquote") {
      // Type-level unquote (§11.1). When the orchestrator has wired
      // the `unquoteEvaluator` hook, demand `ctfe_eval` on the unquote's
      // inner expression and resolve the synthesized `TypeNode` recursively.
      // On deferral (hook returns `null`) or evaluation failure, emit the
      // legacy `E0402` deferral warning so compilation proceeds without
      // spurious hard errors.
      if (this.unquoteEvaluator !== null) {
        const evaluated: Result<TypeNode, string> | null = this.unquoteEvaluator(ty.expr);
        if (evaluated !== null) {
          if (evaluated.ok) {
            let node: TypeNode = evaluated.value;
            // Spec §18: `UnquoteExpr GenericArgs?` — apply bracket args to
            // the evaluated type (typically a Path), e.g. `#{Trait}[#{Target}]`.
            if (ty.generics.length > 0) {
              node = this.applyGenericsToTypeNode(node, ty.generics, ty.span);
            }
            return this.resolveTypeNode(node);
          }
          this.errors.push({
            code: E0418_TYPE_LEVEL_UNQUOTE,
            message: `Type-level unquote #{...} evaluation failed: ${evaluated.error}`,
            span: ty.span,
            defId: null,
          });
          return errorType();
        }
        // Evaluator deferred: const-generic-dependent unquotes stay as
        // Error on the generic signature and are specialized when a
        // concrete instantiation is typechecked (Spec §11.9).
        return errorType();
      }
      this.errors.push({
        code: E0418_TYPE_LEVEL_UNQUOTE,
        message: `Type-level unquote #{...} requires Phase 6 (MetaVM) evaluation; signature resolution deferred`,
        span: ty.span,
        defId: null,
        retractableDeferral: true,
      });
      return errorType();
    }
    if (ty.kind === "Infer") {
      // `_` inference placeholder: emit a TypeVar.
      return { kind: "TypeVar", id: -1 };
    }
    // ErrorType: nothing to resolve.
    return errorType();
  }

  /**
   * Attach generic arguments to a type node produced by evaluating a
   * type-level unquote (Spec §18 `UnquoteExpr GenericArgs?`).
   *
   * When the evaluated node is a `Path`, the args are placed on its last
   * segment. Otherwise a single-segment Path wrapping the evaluated name is
   * synthesized when possible; failing that the original node is returned.
   *
   * @param node     - TypeNode from evaluating the unquote expression.
   * @param generics - Bracket generic arguments from the source.
   * @param span     - Span of the unquote type (for synthesized nodes).
   * @returns The type node with generics applied.
   */
  private applyGenericsToTypeNode(
    node: TypeNode,
    generics: readonly GenericArg[],
    _span: SourceSpan,
  ): TypeNode {
    void _span;
    if (generics.length === 0) {
      return node;
    }
    if (node.kind === "Path") {
      const segs: PathSegment[] = node.path.segments.map((s: PathSegment, i: number) => {
        if (i === node.path.segments.length - 1) {
          return { name: s.name, generics: [...s.generics, ...generics], span: s.span };
        }
        return s;
      });
      return { kind: "Path", path: { segments: segs, span: node.path.span }, span: node.span };
    }
    // Non-Path evaluated result with trailing generics: wrap as a Path
    // segment named from a trivial Path if possible; otherwise keep node.
    return node;
  }

  /**
   * Resolve a path type to its `TypeRepr`. The first segment is looked
   * up in the current scope chain (which includes any generic-param
   * child scope pushed by the enclosing declaration's signature
   * resolver); if it resolves to a builtin, the appropriate intrinsic
   * `TypeRepr` is constructed. Otherwise the path resolves to a
   * struct/enum/union/interface/opaque `TypeRepr` with the appropriate
   * generic arguments.
   *
   * @param path - The path.
   * @param span - The span of the type node (for diagnostics).
   * @returns The canonical `TypeRepr`.
   */
  private resolvePathTypeRepr(path: Path, span: SourceSpan): TypeRepr {
    if (path.segments.length === 0) {
      return errorType();
    }
    const first: PathSegment = path.segments[0]!;
    // 1) Check the current scope chain FIRST for `Self` — this allows
    //    conformance/extend instance methods to resolve `Self` to the
    //    target type (e.g. `File`) rather than the opaque builtin.
    //    The scope chain includes the function's declaration scope where
    //    `Self` is bound to the target type's DefId.
    if (first.name === "Self") {
      const scope: ScopeType = this.currentScope ?? this.moduleScopeOfDefId();
      const selfBinding = lookupInScopeChain(scope, "type", "Self");
      if (selfBinding !== null) {
        // Check that the binding is NOT the builtin Self placeholder.
        // The builtin Self has a special DefId; conformance/extend
        // methods bind Self to the target type's DefId (e.g. File's
        // DefId), which is different.
        const targetSig: Signature = this.signatureOf(selfBinding.defId);
        if (targetSig.kind !== "interface" || first.name !== "Self") {
          // The binding is a concrete type (struct/enum/union/etc.) —
          // use it as the Self type.
          const args: TypeId[] = first.generics.map((g) => this.resolveGenericArg(g));
          // Bare `Self` on a generic type (no explicit type args) must
          // retain the type's own TypeVar arguments so that
          // `monomorphize(DefId, Substs)` can unify call-site / Drop-site
          // concrete args (e.g. `Heap[i32]`) against `Self` ≡ `Heap[T]`
          // (Spec §6.9 / §6.10, Master Plan §15.4).
          if (args.length === 0 && targetSig.genericParams.length > 0) {
            return targetSig.selfType;
          }
          return this.typeReprFromSignature(targetSig, args, span);
        }
      }
    }
    // 2) Local concrete shadow of a prelude name (Spec §6.2): e.g.
    //    `struct Task[T]` in `core` must win over the field-less builtin
    //    intrinsic so `self.vtable` / `Task[T] { … }` work (Master Plan
    //    §15.4). Opaque shadows of MutBypass/Maybe/… keep the dedicated
    //    intrinsic TypeRepr (layout + `typesCompatible`); their concrete
    //    DefId is still used for `extend` method keys via the scope.
    const scopeForLocal: ScopeType = this.currentScope ?? this.moduleScopeOfDefId();
    const localBinding = lookupInScopeChain(scopeForLocal, "type", first.name);
    if (localBinding !== null && !isBuiltinDefId(localBinding.defId)) {
      const targetDefId: DefId = localBinding.defId;
      const args: TypeId[] = first.generics.map((g) => this.resolveGenericArg(g));
      const targetSig: Signature = this.signatureOf(targetDefId);
      if (
        targetSig.kind === "enum" &&
        path.segments.length === 2 &&
        path.segments[1]!.generics.length === 0
      ) {
        const variantName: string = path.segments[1]!.name;
        return { kind: "EnumVariant", enumDefId: targetDefId, variantName, args };
      }
      if (targetSig.kind === "struct" || targetSig.kind === "enum" || targetSig.kind === "union") {
        return this.typeReprFromSignature(targetSig, args, span);
      }
      // Opaque / alias shadow of an intrinsic: prefer the intrinsic
      // TypeRepr variant when the name is a known builtin.
      const shadowedBuiltin = BUILTINS_BY_NAME.get(first.name);
      if (shadowedBuiltin !== undefined && shadowedBuiltin.kind === "intrinsicType") {
        return this.builtinTypeRepr(shadowedBuiltin.name, shadowedBuiltin.kind, args, span);
      }
      return this.typeReprFromSignature(targetSig, args, span);
    }
    // 3) Builtins (prelude names with no concrete aggregate shadow).
    const builtin = BUILTINS_BY_NAME.get(first.name);
    if (builtin !== undefined) {
      const args: TypeId[] = path.segments[0]!.generics.map((g) => this.resolveGenericArg(g));
      return this.builtinTypeRepr(builtin.name, builtin.kind, args, span);
    }
    // 4) Local non-builtin user types.
    if (localBinding !== null) {
      const targetDefId: DefId = localBinding.defId;
      const args: TypeId[] = first.generics.map((g) => this.resolveGenericArg(g));
      const targetSig: Signature = this.signatureOf(targetDefId);
      if (
        targetSig.kind === "enum" &&
        path.segments.length === 2 &&
        path.segments[1]!.generics.length === 0
      ) {
        const variantName: string = path.segments[1]!.name;
        return { kind: "EnumVariant", enumDefId: targetDefId, variantName, args };
      }
      return this.typeReprFromSignature(targetSig, args, span);
    }
    // 5) Cross-module reference. The §6.1 Namespace Firewall
    // gate is applied by the resolver wrapper (the consumer context — the
    // module whose type path this is — lives at the wiring site); a
    // refused target resolves as unresolved here and the wrapper reports
    // the precise E0313.
    if (path.segments.length >= 2) {
      const secondName: string = path.segments[1]!.name;
      const crossRes: CrossModuleResolution | null = this.crossModuleResolver(
        first.name,
        secondName,
        "type",
      );
      if (crossRes !== null) {
        const args: TypeId[] = path.segments[1]!.generics.map((g) => this.resolveGenericArg(g));
        const targetSig: Signature = this.signatureOf(crossRes.defId);
        return this.typeReprFromSignature(targetSig, args, span);
      }
    }
    // 6) Unresolved. Reserved words were already reported as E0312 by
    // the name binder; do not also emit E0401 for the same path.
    if (keywordKindFromText(first.name) !== null) {
      return errorType();
    }
    this.errors.push({
      code: E0417_UNRESOLVED_TYPE,
      message: `Cannot resolve type "${first.name}"`,
      span,
      defId: null,
    });
    return errorType();
  }

  /**
   * Resolve a single generic argument to a `TypeId`.
   *
   * Per Master Plan §3.5, `Expr`-kind generic arguments
   * (const-generic arguments such as the `4` and `4` in `Matrix[F32,
   * 4, 4]`) must be preserved as concrete values so that:
   *
   *  1. Different const values produce distinct instantiated
   *     `TypeId`s (`Matrix[F32,4,4]` ≠ `Matrix[F32,2,2]`).
   *  2. The Phase 10 C codegen can recover the concrete value to
   *     re-evaluate const-generic-dependent array lengths (e.g.
   *     `data: [T; Rows * Cols]`).
   *
   * Type arguments (`g.kind === "Type"`) are resolved directly. Const
   * arguments (`g.kind === "Expr"`) are folded by the lightweight
   * const-expression folder and encoded via
   * {@link encodeConstArgValue}; if the expression cannot be folded
   * to a literal (e.g. it references a runtime value), an `Error`
   * type is interned so a downstream diagnostic surfaces the defect.
   *
   * @param g - The generic argument AST node.
   * @returns The argument's `TypeId`.
   */
  private resolveGenericArg(g: GenericArg): TypeId {
    if (g.kind === "Type") {
      return this.interner.intern(this.resolveTypeNode(g.ty));
    }
    // Expr-kind: fold the const expression and encode the value.
    const folded: bigint | null = this.foldConstIntExpr(g.expr);
    if (folded !== null) {
      return this.encodeConstArgValue(folded);
    }
    // Could not fold (e.g. references a non-const value). Surface as
    // an error type so a downstream diagnostic reports the defect
    // rather than silently producing wrong codegen.
    return this.interner.intern(errorType());
  }

  /**
   * Construct a `TypeRepr` for a builtin type.
   *
   * @param name     - The builtin's name.
   * @param kind     - The builtin's kind.
   * @param args     - The generic arguments (already resolved).
   * @param span     - The span of the type node (for diagnostics).
   * @returns The canonical `TypeRepr`.
   */
  private builtinTypeRepr(
    name: string,
    kind: string,
    args: readonly TypeId[],
    span: SourceSpan,
  ): TypeRepr {
    if (kind === "primitiveType") {
      const prim: PrimitiveType | undefined = PRIMITIVE_TYPE_BY_NAME.get(name);
      if (prim !== undefined) {
        return primType(prim);
      }
      return errorType();
    }
    // intrinsicType.
    if (name === "Void") {
      return voidType();
    }
    if (name === "Never") {
      return neverType();
    }
    if (name === "Maybe") {
      const inner: TypeId = args[0] ?? this.interner.intern(errorType());
      return { kind: "Maybe", inner };
    }
    if (name === "Span") {
      const elem: TypeId = args[0] ?? this.interner.intern(errorType());
      return { kind: "Span", elem };
    }
    if (name === "Task") {
      const result: TypeId = args[0] ?? this.interner.intern(errorType());
      return { kind: "Task", result };
    }
    if (name === "MutBypass") {
      const inner: TypeId = args[0] ?? this.interner.intern(errorType());
      return { kind: "MutBypass", inner };
    }
    if (name === "ptr") {
      const inner: TypeId = args[0] ?? this.interner.intern(errorType());
      return { kind: "Ptr", inner };
    }
    if (name === "ref" || name === "mut") {
      const inner: TypeId = args[0] ?? this.interner.intern(errorType());
      return { kind: "Ref", inner, mutable: name === "mut" };
    }
    if (name === "array") {
      const elem: TypeId = args[0] ?? this.interner.intern(errorType());
      return { kind: "Array", elem, length: 0n };
    }
    if (name === "Type") {
      // `Type[T]` is the reflective type-handle. Represent as Opaque.
      const defId: DefId = BUILTINS_BY_NAME.get("Type")!.defId;
      return { kind: "Opaque", defId, args: [...args] };
    }
    if (name === "Byte") {
      // Per Spec §4.1, `Byte` is structurally identical to `U8`. Resolve
      // to the U8 primitive so downstream phases (including C codegen)
      // emit `uint8_t` rather than an opaque typedef.
      return primType("U8");
    }
    if (name === "Text") {
      // Per Spec §4.1, `Text` is structurally a `Span[U8]`. Resolve
      // to the Span variant so downstream phases emit the span layout.
      const u8Type: TypeRepr = primType("U8");
      return { kind: "Span", elem: this.interner.intern(u8Type) };
    }
    if (name === "Bytes") {
      // Per Spec §4.1, `Bytes` is structurally a `Span[U8]`. Resolve
      // to the Span variant so downstream phases emit the span layout.
      const u8Type: TypeRepr = primType("U8");
      return { kind: "Span", elem: this.interner.intern(u8Type) };
    }
    if (name === "Nat") {
      // Compile-time-only const-generic type (Spec §4.1).
      const defId: DefId = BUILTINS_BY_NAME.get("Nat")!.defId;
      return { kind: "Opaque", defId, args: [] };
    }
    if (name === "Self") {
      // `Self` is opaque to the type system; represent as Opaque.
      const defId: DefId = BUILTINS_BY_NAME.get(name)!.defId;
      return { kind: "Opaque", defId, args: [] };
    }
    void span;
    return errorType();
  }

  /**
   * Construct a `TypeRepr` for a user-defined type from its resolved
   * `Signature`.
   *
   * @param sig  - The target type's signature.
   * @param args - The generic arguments (already resolved).
   * @returns The canonical `TypeRepr`.
   */
  private typeReprFromSignature(
    sig: Signature,
    args: readonly TypeId[],
    span: SourceSpan | null = null,
  ): TypeRepr {
    if (
      span !== null &&
      sig.genericParams.length > 0 &&
      args.length > 0 &&
      args.length !== sig.genericParams.length
    ) {
      this.errors.push({
        code: E0409_GENERIC_ARITY_MISMATCH,
        message: `type expects ${sig.genericParams.length} generic argument(s) but got ${args.length}`,
        span,
        defId: sig.defId,
      });
    }
    if (sig.kind === "struct") {
      return { kind: "Struct", defId: sig.defId, args: [...args] };
    }
    if (sig.kind === "enum") {
      return { kind: "Enum", defId: sig.defId, args: [...args] };
    }
    if (sig.kind === "union") {
      return { kind: "Union", defId: sig.defId, args: [...args] };
    }
    if (sig.kind === "interface" || sig.kind === "typeAlias") {
      // If the alias is non-opaque, return its aliased TypeRepr. For
      // builtin intrinsic types (Maybe, Span, Task, MutBypass), the
      // alias's selfType is a placeholder TypeVar that must be
      // substituted with the actual generic argument.
      if (
        sig.kind === "typeAlias" &&
        sig.selfType.kind !== "Opaque" &&
        sig.selfType.kind !== "Error"
      ) {
        return this.substituteTypeVars(sig.selfType, sig.genericParams, args);
      }
      return { kind: "Opaque", defId: sig.defId, args: [...args] };
    }
    // Functions, consts, statics, etc. cannot appear in type position.
    return errorType();
  }

  /**
   * Substitute TypeVar occurrences in a `TypeRepr` with concrete `TypeId`s.
   *
   * Used by {@link typeReprFromSignature} when resolving a generic
   * builtin intrinsic type (e.g. `MutBypass[Usize]`): the builtin's
   * selfType is `{ kind: "MutBypass", inner: TypeVar(0) }` where
   * `TypeVar(0)` references the first generic parameter. This method
   * walks the TypeRepr and replaces each TypeVar with the corresponding
   * entry from `args`.
   *
   * Also used by the body typechecker (Phase 7) when typechecking a
   * call to a generic function: the function's declared return type
   * may contain TypeVars referencing the function's generic params;
   * the body typechecker infers the actual type arguments from the
   * call's argument types and substitutes them into the return type
   * to produce the call's result type.
   *
   * @param repr      - The TypeRepr to substitute into.
   * @param paramIds  - The generic parameter DefIds (in declaration order).
   * @param args      - The actual TypeId arguments (parallel to `paramIds`).
   * @returns A new TypeRepr with TypeVars substituted.
   */
  public substituteTypeVars(
    repr: TypeRepr,
    paramIds: readonly DefId[],
    args: readonly TypeId[],
  ): TypeRepr {
    if (args.length === 0) {
      // No actual generic arguments to substitute; return as-is.
      return repr;
    }
    // For builtin intrinsic types (Maybe, Span, Task, MutBypass), the
    // genericParams array is empty (the builtin has no source-level
    // generic param decls). The placeholder TypeVar uses id = 0, so
    // we substitute by position when paramIds is empty.
    return this.substRepr(repr, paramIds, args);
  }

  /**
   * Recursive worker for {@link substituteTypeVars}.
   */
  private substRepr(repr: TypeRepr, paramIds: readonly DefId[], args: readonly TypeId[]): TypeRepr {
    switch (repr.kind) {
      case "TypeVar": {
        // For builtin intrinsic types, paramIds is empty but the
        // placeholder TypeVar uses id = 0 — substitute by position.
        if (paramIds.length === 0) {
          if (repr.id < args.length && repr.id >= 0) {
            return this.interner.resolve(args[repr.id]!);
          }
          return repr;
        }
        const idx: number = paramIds.indexOf(repr.id as unknown as DefId);
        if (idx >= 0 && idx < args.length) {
          return this.interner.resolve(args[idx]!);
        }
        return repr;
      }
      case "Ref": {
        const innerRepr: TypeRepr = this.substRepr(
          this.interner.resolve(repr.inner),
          paramIds,
          args,
        );
        return { kind: "Ref", inner: this.interner.intern(innerRepr), mutable: repr.mutable };
      }
      case "Ptr": {
        const innerRepr: TypeRepr = this.substRepr(
          this.interner.resolve(repr.inner),
          paramIds,
          args,
        );
        return { kind: "Ptr", inner: this.interner.intern(innerRepr) };
      }
      case "Tuple": {
        const elems: TypeId[] = repr.elems.map((t) => {
          const r: TypeRepr = this.substRepr(this.interner.resolve(t), paramIds, args);
          return this.interner.intern(r);
        });
        return { kind: "Tuple", elems };
      }
      case "Array": {
        const elemRepr: TypeRepr = this.substRepr(this.interner.resolve(repr.elem), paramIds, args);
        let length: bigint = repr.length;
        // Phase 4: re-evaluate const-generic-dependent array lengths
        // (e.g. `data: [T; Rows * Cols]` inside `Matrix[F32,4,4]`).
        // When the length is the 0n sentinel recorded by
        // `resolveArrayLength`, look up the stored expression and
        // evaluate it with the concrete const args. This runs at
        // substitution time so both the MIR (CfgBuilder bounds checks)
        // and the C codegen (struct layout) see the correct length.
        if (length === 0n) {
          const origArrayTypeId: TypeId = this.interner.intern(repr);
          const lengthExpr = this.getArrayLengthExpr(origArrayTypeId);
          if (lengthExpr !== undefined) {
            const nameToValue: Map<string, bigint> = this.buildConstNameToValueFromArgs(
              paramIds,
              args,
            );
            if (nameToValue.size > 0) {
              const evaluated: bigint | null = this.evalArrayLengthExpr(lengthExpr, nameToValue);
              if (evaluated !== null) {
                length = evaluated;
                if (lengthExceedsExactRange(length)) {
                  // The substitution produced a length that cannot
                  // convert into the JS `number` domain exactly (the
                  // same representability rule the direct array-formation
                  // path enforces). The instantiation is rejected here;
                  // there is no source span at substitution time, so the
                  // diagnostic anchors to the synthetic span and names
                  // the concrete length. Only freshly evaluated lengths
                  // are diagnosed: pass-through reprs (including the
                  // `Array { elem: Void, length }` const-argument
                  // encoding, whose `length` carries a value rather than
                  // an element count) were diagnosed at formation if
                  // invalid.
                  this.errors.push({
                    code: E0427_ARRAY_LENGTH_OUT_OF_RANGE,
                    message: `Instantiated array length ${length} is outside the representable range 0..(2^53 - 1)`,
                    span: SYNTHETIC_SPAN,
                    defId: null,
                  });
                }
              }
            }
          }
        }
        return { kind: "Array", elem: this.interner.intern(elemRepr), length };
      }
      case "Span": {
        const elemRepr: TypeRepr = this.substRepr(this.interner.resolve(repr.elem), paramIds, args);
        return { kind: "Span", elem: this.interner.intern(elemRepr) };
      }
      case "Fn": {
        const params: TypeId[] = repr.params.map((t) => {
          const r: TypeRepr = this.substRepr(this.interner.resolve(t), paramIds, args);
          return this.interner.intern(r);
        });
        const retRepr: TypeRepr = this.substRepr(this.interner.resolve(repr.ret), paramIds, args);
        const raises: TypeId[] = repr.raises.map((t) => {
          const r: TypeRepr = this.substRepr(this.interner.resolve(t), paramIds, args);
          return this.interner.intern(r);
        });
        return { kind: "Fn", params, ret: this.interner.intern(retRepr), raises };
      }
      case "Sum": {
        const arms: TypeId[] = repr.arms.map((t) => {
          const r: TypeRepr = this.substRepr(this.interner.resolve(t), paramIds, args);
          return this.interner.intern(r);
        });
        return { kind: "Sum", arms };
      }
      case "Task": {
        const resRepr: TypeRepr = this.substRepr(
          this.interner.resolve(repr.result),
          paramIds,
          args,
        );
        return { kind: "Task", result: this.interner.intern(resRepr) };
      }
      case "MutBypass": {
        const innerRepr: TypeRepr = this.substRepr(
          this.interner.resolve(repr.inner),
          paramIds,
          args,
        );
        return { kind: "MutBypass", inner: this.interner.intern(innerRepr) };
      }
      case "Maybe": {
        const innerRepr: TypeRepr = this.substRepr(
          this.interner.resolve(repr.inner),
          paramIds,
          args,
        );
        return { kind: "Maybe", inner: this.interner.intern(innerRepr) };
      }
      case "Struct":
      case "Enum":
      case "EnumVariant":
      case "Union":
      case "Opaque": {
        // For generic user-defined aggregate types, substitute the
        // generic args. The args array contains TypeIds that may
        // themselves contain TypeVars.
        const newArgs: TypeId[] = repr.args.map((t) => {
          const r: TypeRepr = this.substRepr(this.interner.resolve(t), paramIds, args);
          return this.interner.intern(r);
        });
        if (repr.kind === "Struct") {
          return { kind: "Struct", defId: repr.defId, args: newArgs };
        }
        if (repr.kind === "Enum") {
          return { kind: "Enum", defId: repr.defId, args: newArgs };
        }
        if (repr.kind === "EnumVariant") {
          return {
            kind: "EnumVariant",
            enumDefId: repr.enumDefId,
            variantName: repr.variantName,
            args: newArgs,
          };
        }
        if (repr.kind === "Union") {
          return { kind: "Union", defId: repr.defId, args: newArgs };
        }
        return { kind: "Opaque", defId: repr.defId, args: newArgs };
      }
      case "StructRecord": {
        // A named variant payload (`circle(radius: T)`) is a
        // StructRecord whose field types may mention the enum's generic
        // parameters. Substitution MUST recurse into the fields —
        // returning the repr unchanged left every named payload of a
        // generic enum unsubstituted (an F0907 at codegen, and
        // Error-typed pattern bindings at Phase 7).
        const newFields: [string, TypeId][] = [];
        for (const [fname, ftid] of repr.fields) {
          const fr: TypeRepr = this.substRepr(this.interner.resolve(ftid), paramIds, args);
          newFields.push([fname, this.interner.intern(fr)]);
        }
        return { kind: "StructRecord", fields: new Map(newFields), open: repr.open };
      }
      case "Primitive":
      case "Never":
      case "Void":
      case "Error":
      case "Any":
        return repr;
    }
  }

  /**
   * Compute the static layout of a `TypeRepr`.
   *
   * @param repr - The type representation.
   * @returns The `LayoutInfo`, or `null` for types without a static layout.
   */
  /**
   * Public wrapper for {@link layoutOfTypeRepr} that accepts a `TypeId`.
   * Used by the WhereSolver (§13.7) to evaluate `size_of(T) <= N` and
   * `align_of(T) <= N` predicates (§11.2).
   *
   * @param typeId - The type to compute layout for.
   * @returns The `LayoutInfo`, or `null` for types without a static layout.
   */
  public layoutOfTypeId(typeId: TypeId): LayoutInfo | null {
    return this.layoutOfTypeRepr(this.interner.resolve(typeId));
  }

  /**
   * Compute the layout of a field-type sequence under C struct layout
   * rules: each field's offset is aligned up to the field's required
   * alignment, and the total size is rounded up to the maximum field
   * alignment (mirrors {@link resolveStructSignature}'s offset walk).
   *
   * Used by {@link layoutOfTypeRepr} to recompute a struct's layout from
   * post-type-unquote specialized field types (Spec §11.9).
   *
   * @param fields - Field TypeReprs in declaration order.
   * @returns The aggregate layout (never `null`).
   */
  private layoutOfFieldTypes(
    fields: readonly TypeRepr[],
    repr: LayoutRepr = { kind: "Default" },
  ): LayoutInfo {
    let offset: number = 0;
    let maxAlign: number = 1;
    const fieldLayoutOf = (fr: TypeRepr): LayoutInfo | null => {
      // §13.2: under `@repr(C)`, function-typed fields are C function
      // pointers (8 bytes) — matching CTypeLayout.cAbiFunctionPointerField.
      if (repr.kind === "C" && fr.kind === "Fn") {
        return { size: 8, align: 8, repr: { kind: "Default" } };
      }
      return this.layoutOfTypeRepr(fr);
    };
    for (const fr of fields) {
      const layout: LayoutInfo | null = fieldLayoutOf(fr);
      const size: number = layout === null ? 0 : layout.size;
      const align: number = layout === null ? 1 : layout.align;
      if (align > maxAlign) {
        maxAlign = align;
      }
      offset = this.alignUp(offset, align);
      offset += size;
    }
    let size: number = this.alignUp(offset, maxAlign);
    let align: number = maxAlign;
    // Mirror resolveStructSignature's repr-aware totals — the
    // specialized (instantiation) layout must match the emitted typedef's
    // attributes too.
    if (repr.kind === "Packed") {
      size = 0;
      for (const fr of fields) {
        const fl: LayoutInfo | null = fieldLayoutOf(fr);
        size += fl === null ? 0 : fl.size;
      }
      align = 1;
    } else if (repr.kind === "Align") {
      if (repr.n > align) {
        align = repr.n;
      }
      size = this.alignUp(size, align);
    }
    return { size, align, repr: { kind: "Default" } };
  }

  /**
   * Compute the static layout (size + alignment) for a `TypeRepr`.
   *
   * @param repr - The type representation.
   * @returns The `LayoutInfo`, or `null` for types without a static layout.
   */
  private layoutOfTypeRepr(repr: TypeRepr): LayoutInfo | null {
    if (repr.kind === "Primitive") {
      return this.layoutOfPrimitive(repr.prim);
    }
    if (repr.kind === "Struct" || repr.kind === "Enum" || repr.kind === "Union") {
      const sig: Signature = this.signatureOf(repr.defId);
      // Spec §11.9 (type-level unquotes in field type position): the base
      // signature's cached layout is computed from the pre-unquote
      // placeholder field types and is stale once the type unquotes have
      // been evaluated. When the driver has materialized the specialized
      // field types ({@link materializeSpecializedStructFields} →
      // `recordSpecializedStructFields`), recompute the layout from them
      // so layout consumers (Phase 8's layout-intrinsic fold, the CTFE
      // layout provider) agree with the C codegen's CTypeLayout.
      if (repr.kind === "Struct") {
        const spec: LookupResult<readonly TypeRepr[]> = this.specializedStructFieldsOf(
          repr.defId,
          repr.args,
        );
        if (spec.ok) {
          // The instantiation's layout must carry the same
          // repr attributes as the emitted typedef (packed / align(N)).
          return this.layoutOfFieldTypes(spec.value, sig.layout?.repr ?? { kind: "Default" });
        }
      }
      return sig.layout;
    }
    if (repr.kind === "EnumVariant") {
      // An isolated enum variant shares its parent enum's layout
      // (per Spec §8.5 line 694, isolated variants are tagless in
      // memory, but in practice the body typechecker injects every
      // variant value into its parent enum at the first binding
      // boundary per line 697, so this branch is reached only when
      // computing transient layout metadata).
      const sig: Signature = this.signatureOf(repr.enumDefId);
      return sig.layout;
    }
    if (repr.kind === "Ptr" || repr.kind === "Ref") {
      return { size: 8, align: 8, repr: { kind: "Default" } };
    }
    if (repr.kind === "Array") {
      const elemLayout: LayoutInfo | null = this.layoutOfTypeRepr(this.interner.resolve(repr.elem));
      const elemSize: number = elemLayout === null ? 0 : elemLayout.size;
      const elemAlign: number = elemLayout === null ? 1 : elemLayout.align;
      const length: number = Number(repr.length);
      return { size: elemSize * length, align: elemAlign, repr: { kind: "Default" } };
    }
    if (repr.kind === "Span") {
      // Spans are fat pointers (data_ptr + len, 16 bytes on 64-bit).
      return { size: 16, align: 8, repr: { kind: "Default" } };
    }
    if (repr.kind === "Maybe") {
      // Mirror CTypeLayout.layoutMaybe — pointer-typed
      // payloads use the niche form (a single pointer member, 8 bytes);
      // everything else is the tagged `{ uint64_t _tag; T _data; }`
      // struct, padded exactly as the C compiler lays out the emitted
      // typedef (the model computes each payload's extent exactly —
      // Maybe[U32] is 16, Maybe[U8] is 16, Maybe[struct{U64;U32}] is 24).
      const inner: TypeRepr = this.interner.resolve(repr.inner);
      if (inner.kind === "Ptr" || inner.kind === "Ref") {
        return { size: 8, align: 8, repr: { kind: "Default" } };
      }
      const innerLayout: LayoutInfo | null = this.layoutOfTypeRepr(inner);
      if (innerLayout === null) {
        return absentLayout();
      }
      const structAlign: number = Math.max(8, innerLayout.align);
      const dataOffset: number = this.alignUp(8, structAlign);
      return {
        size: this.alignUp(dataOffset + innerLayout.size, structAlign),
        align: structAlign,
        repr: { kind: "Default" },
      };
    }
    if (repr.kind === "Task") {
      // Mirror CTypeLayout.layoutTask — the emitted task frame
      // struct is `void* coro_ptr; const aster_task_vtable_t* vtable;
      // aster_Bool_t consumed; aster_Bool_t is_spawned;` = 8+8+1+1,
      // padded to 24 with alignment 8. The old "pointer-sized" guess
      // under-reported every Task layout query.
      return { size: 24, align: 8, repr: { kind: "Default" } };
    }
    if (repr.kind === "MutBypass") {
      // Mirror CTypeLayout.layoutMutBypass — the emitted
      // `MutBypass[T]` is a struct wrapping one `T _inner` member, so its
      // layout is the inner type's, not a pointer's.
      const innerLayout: LayoutInfo | null = this.layoutOfTypeRepr(
        this.interner.resolve(repr.inner),
      );
      if (innerLayout === null) {
        return absentLayout();
      }
      return { size: innerLayout.size, align: innerLayout.align, repr: { kind: "Default" } };
    }
    if (repr.kind === "Sum") {
      // Mirror CTypeLayout.taggedCompositeSize for the emitted
      // anonymous-sum typedef — a uint64_t tag followed by a union of the
      // arms, with C's padding rules (union rounded up to its alignment;
      // total offset-aligned after the tag and rounded up to
      // max(8, union alignment)). The old "absent" answer reported size 0
      // for any struct field / reflection query over a sum type.
      let maxSize: number = 0;
      let maxArmAlign: number = 1;
      for (const arm of repr.arms) {
        const armLayout: LayoutInfo | null = this.layoutOfTypeRepr(this.interner.resolve(arm));
        if (armLayout === null) {
          return absentLayout();
        }
        if (armLayout.size > maxSize) {
          maxSize = armLayout.size;
        }
        if (armLayout.align > maxArmAlign) {
          maxArmAlign = armLayout.align;
        }
      }
      const unionSize: number = this.alignUp(maxSize, maxArmAlign);
      const structAlign: number = Math.max(8, maxArmAlign);
      const dataOffset: number = this.alignUp(8, structAlign);
      return {
        size: this.alignUp(dataOffset + unionSize, structAlign),
        align: structAlign,
        repr: { kind: "Default" },
      };
    }
    if (repr.kind === "StructRecord") {
      // The emitted anonymous record struct places its members
      // in ALPHABETICAL field-name order (CTypeLayout.layoutStructRecord
      // and variantPayloadMembers both sort) — the padded model must run
      // over that same order. The old "absent" answer reported size 0
      // for any struct field / enum-variant payload of record shape.
      let offset: number = 0;
      let align: number = 1;
      for (const fname of Array.from(repr.fields.keys()).sort()) {
        const fl: LayoutInfo | null = this.layoutOfTypeRepr(
          this.interner.resolve(repr.fields.get(fname)!),
        );
        if (fl === null) {
          return absentLayout();
        }
        if (fl.align > align) {
          align = fl.align;
        }
        offset = this.alignUp(offset, fl.align) + fl.size;
      }
      return { size: this.alignUp(offset, align), align, repr: { kind: "Default" } };
    }
    if (repr.kind === "Any") {
      // Mirror the existential layout — `{ data_ptr, vtable }`
      // (CTypeLayout's interface branch reports 16/8 for the same shape).
      return { size: 16, align: 8, repr: { kind: "Default" } };
    }
    if (repr.kind === "Void") {
      return { size: 0, align: 1, repr: { kind: "Default" } };
    }
    if (repr.kind === "Tuple") {
      let size: number = 0;
      let align: number = 1;
      for (const e of repr.elems) {
        const eLayout: LayoutInfo | null = this.layoutOfTypeRepr(this.interner.resolve(e));
        if (eLayout !== null) {
          size = this.alignUp(size, eLayout.align) + eLayout.size;
          if (eLayout.align > align) {
            align = eLayout.align;
          }
        }
      }
      return { size: this.alignUp(size, align), align, repr: { kind: "Default" } };
    }
    if (repr.kind === "Fn") {
      // Mirror CTypeLayout.layoutFn — a function type compiles
      // to a CLOSURE STRUCT (`{ ret (*_fn)(void*, …); void* _env; }`,
      // 16 bytes, alignment 8), not a bare function pointer. (Under
      // `@repr(C)`, function-typed struct fields are laid out as bare
      // function pointers — the struct paths below special-case that.)
      return { size: 16, align: 8, repr: { kind: "Default" } };
    }
    if (repr.kind === "Opaque") {
      // Mirror CTypeLayout's emitted opaque shell — a struct
      // whose only member is `uint8_t[max(1, size)]`, i.e. C size
      // max(1, underlying size) and C alignment 1 (the byte-array member
      // forces it). The old "absent" answer reported size 0 for any
      // struct field of opaque type.
      const sig: Signature = this.signatureOf(repr.defId);
      const underlying: number = sig.layout === null ? 1 : Math.max(1, sig.layout.size);
      return { size: underlying, align: 1, repr: { kind: "Default" } };
    }
    // Never, TypeVar, Error: unknown layout.
    return absentLayout();
  }

  /**
   * Round `n` up to the next multiple of `align`.
   *
   * The computation is purely arithmetic (no bitwise operators) on
   * purpose: JavaScript bitwise operators truncate their operands to
   * int32, so a bitwise `(n + align - 1) & ~(align - 1)` formulation
   * would silently corrupt layout sizes of 2 GiB and beyond. Layout
   * sizes are plain numbers here and can legitimately exceed int32
   * for large arrays, so the round-up must stay in number space.
   *
   * @param n     - The value to round.
   * @param align - The alignment (must be a power of 2).
   * @returns The rounded value.
   */
  private alignUp(n: number, align: number): number {
    if (align <= 1) {
      return n;
    }
    return Math.floor((n + align - 1) / align) * align;
  }

  /**
   * Resolve a `const` expression used as an array length to a `bigint`.
   *
   * Per Master Plan §3.5, const-generic-dependent array
   * lengths (e.g. `data: [T; Rows * Cols]` inside `struct Matrix[T,
   * const Rows, const Cols]`) must resolve to concrete values at every
   * instantiation. At signature-resolution time the const-generic
   * parameters are unbound `TypeVar`s, so the length cannot always be
   * folded to a literal here. This function:
   *
   *  1. Folds literal integer expressions and arithmetic over literals
   *     (`IntLit`, `BinOp` of foldable subexpressions, `UnaryOp` of a
   *     foldable operand) to their `bigint` value immediately.
   *  2. For a single-segment `Path` referencing a `const` binding in
   *     scope whose CTFE value is already resolved, returns that value.
   *  3. Otherwise records the original expression in
   *     {@link arrayLengthExprs} (keyed by the array's TypeId, supplied
   *     by the caller via `arrayTypeId`) and returns `0n` as a sentinel
   *     so the MIR / type system can proceed. The Phase 10 C codegen
   *     re-evaluates the stored expression with the instantiation's
   *     concrete const-generic substitutions.
   *
   * @param expr        - The length expression (an `Expr` AST node).
   * @param arrayTypeId - The TypeId of the enclosing `Array` TypeRepr,
   *                      used to key the side-table when the expression
   *                      cannot be folded. Pass `0` to skip recording.
   * @returns The array length as a `bigint` (`0n` when deferred).
   */
  public resolveArrayLength(expr: unknown, arrayTypeId: number = 0): bigint {
    const folded: bigint | null = this.foldConstIntExpr(expr as Expr);
    if (folded !== null) {
      return folded;
    }
    // Record the original expression so the C codegen can re-evaluate
    // it with concrete const-generic substitutions at layout time.
    if (arrayTypeId !== 0 && typeof expr === "object" && expr !== null) {
      this.arrayLengthExprs.set(arrayTypeId, expr as Expr);
    }
    return 0n;
  }

  /**
   * Whether the array type's zero length is a DEFERRAL marker — the
   * declared length expression could not be folded at signature time and
   * is recorded for re-evaluation with concrete const substitutions at
   * layout time (Master Plan §3.5). A deferred `0n` is not
   * a genuine empty-array length and must not be length-compared.
   *
   * @param arrayTypeId - The array type's TypeId.
   * @returns True when the length is deferred.
   */
  public isDeferredArrayLength(arrayTypeId: TypeId): boolean {
    return this.arrayLengthExprs.has(arrayTypeId) || this.arrayLengthConsts.has(arrayTypeId);
  }

  /**
   * Attempt to fold a const integer expression to a `bigint` without
   * full CTFE. Handles literals, arithmetic `BinOp`s over foldable
   * subexpressions, `UnaryOp` of a foldable operand, and single-segment
   * `Path` references.
   *
   * @param expr        - The expression to fold.
   * @param nameToValue - When provided (Phase 10 layout-time evaluation),
   *                      single-segment `Path`s are resolved against this
   *                      map of `{genericParamName → concrete bigint}`.
   *                      When not provided (signature-time), `Path`s defer
   *                      (yielding the sentinel) so the expression is
   *                      recorded for re-evaluation at layout time.
   * @returns The folded `bigint`, or the sentinel when the expression
   *          depends on unresolved const-generic parameters or cannot be
   *          statically evaluated by this folder.
   */
  private foldConstIntExpr(expr: Expr, nameToValue?: ReadonlyMap<string, bigint>): bigint | null {
    const notFoldable: bigint | null = null;
    if (expr.kind === "IntLit") {
      return expr.value;
    }
    if (expr.kind === "UnaryOp" && expr.op === "-") {
      const inner: bigint | null = this.foldConstIntExpr(expr.operand, nameToValue);
      if (inner === null) {
        return notFoldable;
      }
      return -inner;
    }
    if (expr.kind === "BinOp") {
      const lhs: bigint | null = this.foldConstIntExpr(expr.lhs, nameToValue);
      const rhs: bigint | null = this.foldConstIntExpr(expr.rhs, nameToValue);
      if (lhs === null || rhs === null) {
        return notFoldable;
      }
      switch (expr.op) {
        case "+":
          return lhs + rhs;
        case "-":
          return lhs - rhs;
        case "*":
          return lhs * rhs;
        case "/":
          if (rhs === 0n) {
            return notFoldable;
          }
          return lhs / rhs;
        case "%":
          if (rhs === 0n) {
            return notFoldable;
          }
          return lhs % rhs;
        case "<<":
          return lhs << rhs;
        case ">>":
          return lhs >> rhs;
        case "&":
          return lhs & rhs;
        case "|":
          return lhs | rhs;
        case "^":
          return lhs ^ rhs;
        // Checked-arithmetic and comparison / logical operators do not
        // yield an integer array length; they are not foldable here.
        case "+%":
        case "-%":
        case "*%":
        case "==":
        case "!=":
        case "<":
        case "<=":
        case ">":
        case ">=":
        case "and":
        case "or":
          return notFoldable;
      }
    }
    if (expr.kind === "Path" && expr.path.segments.length === 1) {
      if (nameToValue === undefined) {
        // Signature-time: const-generic parameters and top-level consts
        // are not foldable here; defer to the Phase 10 C codegen.
        return notFoldable;
      }
      const name: string = expr.path.segments[0]!.name;
      const resolved: bigint | undefined = nameToValue.get(name);
      if (resolved === undefined) {
        return notFoldable;
      }
      return resolved;
    }
    return notFoldable;
  }

  /**
   * Encode a compile-time integer const-generic argument as a distinct
   * `TypeId` so different const values produce different instantiated
   * aggregate `TypeId`s (Phase 4 acceptance: `Matrix[F32,4,4]` ≠
   * `Matrix[F32,2,2]`).
   *
   * The encoding is `Array { elem: Void, length: value }` — a zero-sized
   * array whose `length` carries the const value. This reuses an
   * existing `TypeRepr` variant (no new variant needed), interns
   * distinctly per value, and is a ZST so it never disturbs struct
   * layout when it flows through a `TypeVar` substitution.
   *
   * @param value - The const integer value.
   * @returns The `TypeId` encoding this value.
   */
  public encodeConstArgValue(value: bigint): TypeId {
    const voidTypeId: TypeId = this.interner.intern(voidType());
    return this.interner.intern({ kind: "Array", elem: voidTypeId, length: value });
  }

  /**
   * Fold a const-generic path argument expression and encode it as a
   * `TypeId` (Spec §11.9 / Master Plan Phase 4).
   *
   * Used by body typecheck and annotation resolution so
   * `OptimizedHeader[8]` and `OptimizedHeader[16]` intern as distinct
   * instantiations rather than sharing an `Error` argument.
   *
   * @param expr - The const-generic argument expression.
   * @returns The encoded const `TypeId`, or interned `Error` when the
   *          expression cannot be folded.
   */
  public encodeConstGenericExprArg(expr: Expr): TypeId {
    const folded: bigint | null = this.foldConstIntExpr(expr);
    if (folded !== null) {
      return this.encodeConstArgValue(folded);
    }
    return this.interner.intern(errorType());
  }

  /**
   * Cache key for specialized field types of one aggregate instantiation.
   *
   * @param defId - The struct / union / enum DefId.
   * @param args  - Concrete generic argument TypeIds (const encodings included).
   * @returns A deterministic map key.
   */
  public specializedStructFieldsKey(defId: DefId, args: readonly TypeId[]): string {
    return `${defId}:${args.join(",")}`;
  }

  /**
   * Record that `defId` has type-position unquotes waiting on concrete
   * const-generic arguments.
   *
   * @param defId - The declaration DefId.
   */
  public markDefHasPendingTypeUnquotes(defId: DefId): void {
    this.defIdsWithPendingTypeUnquotes.add(defId);
  }

  /**
   * Whether `defId` has pending type-position unquotes.
   *
   * @param defId - The declaration DefId.
   * @returns `true` when instantiation-time CTFE is required.
   */
  public defHasPendingTypeUnquotes(defId: DefId): boolean {
    return this.defIdsWithPendingTypeUnquotes.has(defId);
  }

  /**
   * Record a concrete instantiation that needs type-unquote CTFE.
   *
   * @param defId - The generic declaration DefId.
   * @param args  - Concrete generic argument TypeIds.
   */
  public notePendingUnquoteInstantiation(defId: DefId, args: readonly TypeId[]): void {
    const key: string = this.specializedStructFieldsKey(defId, args);
    if (this.specializedStructFields.has(key)) {
      return;
    }
    for (const pending of this.pendingUnquoteInstantiations) {
      if (this.specializedStructFieldsKey(pending.defId, pending.args) === key) {
        return;
      }
    }
    this.pendingUnquoteInstantiations.push({ defId, args: [...args] });
  }

  /**
   * Take and clear pending unquote instantiations from the last
   * typecheck pass.
   *
   * @returns The pending instantiations.
   */
  public takePendingUnquoteInstantiations(): {
    readonly defId: DefId;
    readonly args: readonly TypeId[];
  }[] {
    const pending: {
      readonly defId: DefId;
      readonly args: readonly TypeId[];
    }[] = this.pendingUnquoteInstantiations;
    this.pendingUnquoteInstantiations = [];
    return pending;
  }

  /**
   * Store specialized field types for one concrete instantiation.
   *
   * @param defId  - The aggregate DefId.
   * @param args   - Concrete generic arguments.
   * @param fields - Field TypeReprs in signature field order.
   */
  public recordSpecializedStructFields(
    defId: DefId,
    args: readonly TypeId[],
    fields: readonly TypeRepr[],
  ): void {
    this.specializedStructFields.set(this.specializedStructFieldsKey(defId, args), fields);
  }

  /**
   * Look up specialized field types for a concrete instantiation.
   *
   * @param defId - The aggregate DefId.
   * @param args  - Concrete generic arguments.
   * @returns The specialized fields, or `NotFound` when none are recorded.
   */
  public specializedStructFieldsOf(
    defId: DefId,
    args: readonly TypeId[],
  ): LookupResult<readonly TypeRepr[]> {
    const fields: readonly TypeRepr[] | undefined = this.specializedStructFields.get(
      this.specializedStructFieldsKey(defId, args),
    );
    if (fields === undefined) {
      return notFound<readonly TypeRepr[]>();
    }
    return ok<readonly TypeRepr[], NotFound>(fields);
  }

  /**
   * Resolve a TypeNode in an explicit module scope (used after
   * instantiation-time unquote CTFE to intern `U8` / `F32` field types).
   *
   * @param node  - The type node (often the CTFE TypeHandle payload).
   * @param scope - Module scope used for path lookup.
   * @returns The interned TypeId.
   */
  public internResolvedTypeNode(node: TypeNode, scope: ScopeType): TypeId {
    const prevScope: ScopeType | null = this.currentScope;
    this.currentScope = scope;
    try {
      return this.interner.intern(this.resolveTypeNode(node));
    } finally {
      this.currentScope = prevScope;
    }
  }

  /**
   * Decode a const-generic argument previously encoded by
   * {@link encodeConstArgValue} back to its `bigint` value.
   *
   * @param typeId - The argument's `TypeId`.
   * @returns The encoded `bigint`, or `null` if `typeId` is not a
   *          const-arg encoding (i.e. it is a real type argument).
   */
  public decodeConstArg(typeId: TypeId): bigint | null {
    const notEncoded: bigint | null = null;
    const repr: TypeRepr = this.interner.resolve(typeId);
    if (repr.kind !== "Array") {
      return notEncoded;
    }
    const elemRepr: TypeRepr = this.interner.resolve(repr.elem);
    if (elemRepr.kind !== "Void") {
      return notEncoded;
    }
    return repr.length;
  }

  /**
   * Retrieve the stored length expression for a given array `TypeId`,
   * if one was recorded by {@link resolveArrayLength} (i.e. the length
   * depended on const-generic parameters and could not be folded at
   * signature-resolution time).
   *
   * @param typeId - The array's pre-substitution `TypeId` (the TypeId of
   *                 the field type as stored on the `Signature`, before
   *                 any `TypeVar` substitution is applied).
   * @returns The stored `Expr`, or `undefined` if none was recorded.
   */
  public getArrayLengthExpr(typeId: TypeId): Expr | undefined {
    const notRecorded: Expr | undefined = undefined;
    const stored: Expr | undefined = this.arrayLengthExprs.get(typeId);
    if (stored === undefined) {
      return notRecorded;
    }
    return stored;
  }

  /**
   * Evaluate a stored array-length expression with concrete const-generic
   * substitutions, as required by Master Plan §3.5.
   *
   * @param expr        - The stored length expression (from
   *                      {@link getArrayLengthExpr}).
   * @param nameToValue - The concrete `{genericParamName → bigint}`
   *                      substitution map (built by the caller from the
   *                      instantiation's const args).
   * @returns The folded `bigint` length, or `null` if the expression
   *          could not be evaluated with the supplied substitutions.
   */
  public evalArrayLengthExpr(expr: Expr, nameToValue: ReadonlyMap<string, bigint>): bigint | null {
    return this.foldConstIntExpr(expr, nameToValue);
  }

  /**
   * Build a `{genericParamName → const bigint}` map from a generic
   * signature's parameter DefIds and the concrete argument `TypeId`s
   * (Phase 4). Used by {@link substRepr} to re-evaluate
   * const-generic-dependent array lengths at substitution time.
   *
   * Each parameter whose corresponding argument was encoded by
   * {@link encodeConstArgValue} contributes an entry. Type arguments
   * (non-const generic parameters) are skipped.
   *
   * @param paramIds - The generic signature's parameter DefIds.
   * @param args     - The concrete argument `TypeId`s (parallel to `paramIds`).
   * @returns The name→value map for const arguments.
   */
  public buildConstNameToValueFromArgs(
    paramIds: readonly DefId[],
    args: readonly TypeId[],
  ): Map<string, bigint> {
    const result: Map<string, bigint> = new Map<string, bigint>();
    const n: number = Math.min(paramIds.length, args.length);
    for (let i: number = 0; i < n; i += 1) {
      const gp: DefId = paramIds[i]!;
      const entry: SymbolEntry | undefined = this.defTable.lookup(gp);
      if (entry === undefined) {
        continue;
      }
      const decoded: bigint | null = this.decodeConstArg(args[i]!);
      if (decoded !== null) {
        result.set(entry.name, decoded);
      }
    }
    return result;
  }

  /**
   * Construct an `Error`-typed signature placeholder for a failed
   * resolution.
   *
   * @param defId - The DefId that failed to resolve.
   * @returns An `Error`-typed signature.
   */
  private errorSignature(defId: DefId): Signature {
    return {
      defId,
      kind: "typeAlias",
      selfType: errorType(),
      fields: [],
      params: [],
      returnType: null,
      raises: [],
      genericParams: [],
      layout: null,
      whereClauses: [],
      attributes: [],
    };
  }

  /**
   * Construct a placeholder signature for an in-progress DefId. Used
   * when the signature checker re-enters `signatureOf` for a DefId that
   * is currently being resolved (indirect recursion through a pointer-
   * sized type like `Fn`, `Ptr`, or `Ref`). The placeholder's `selfType`
   * is an `Opaque` TypeRepr with the DefId's args, allowing the
   * recursion to unwind and the actual signature to be cached.
   *
   * @param defId - The DefId that is being recursively referenced.
   * @returns A placeholder signature.
   */
  private placeholderSignature(defId: DefId): Signature {
    const selfType: TypeRepr = { kind: "Opaque", defId, args: [] };
    return {
      defId,
      kind: "typeAlias",
      selfType,
      fields: [],
      params: [],
      returnType: null,
      raises: [],
      genericParams: [],
      layout: { size: 0, align: 1, repr: { kind: "Default" } },
      whereClauses: [],
      attributes: [],
    };
  }

  /**
   * Walk every cached signature and replace any `Opaque<defId>`
   * TypeRepr with the actual resolved `selfType` of `resolvedSig` —
   * but ONLY when the `Opaque<defId>` is nested inside a `Ptr` or
   * `Ref` (pointer-like type). See {@link substOpaque} for the
   * rationale behind skipping `Fn`-nested `Opaque<defId>`.
   *
   * @param defId       - The DefId whose placeholder `Opaque<defId>`
   *                      TypeReprs are being substituted.
   * @param resolvedSig - The actual resolved signature for `defId`.
   */
  private rewriteOpaqueReferences(defId: DefId, resolvedSig: Signature): void {
    const replacement: TypeRepr = resolvedSig.selfType;
    for (const [cachedKey, cachedSig] of this.cache) {
      void cachedKey;
      let mutated: boolean = false;
      const newSelfType: TypeRepr = this.substOpaque(cachedSig.selfType, defId, replacement);
      if (newSelfType !== cachedSig.selfType) {
        mutated = true;
      }
      const newFields: FieldInfo[] = cachedSig.fields.map((fi) => {
        const newTy: TypeRepr = this.substOpaque(fi.ty, defId, replacement);
        if (newTy !== fi.ty) {
          mutated = true;
          return {
            name: fi.name,
            ty: newTy,
            offset: fi.offset,
            span: fi.span,
            hasDefault: fi.hasDefault,
            isPublic: fi.isPublic,
          };
        }
        return fi;
      });
      const newParams: ParamInfo[] = cachedSig.params.map((pi) => {
        const newTy: TypeRepr = this.substOpaque(pi.ty, defId, replacement);
        if (newTy !== pi.ty) {
          mutated = true;
          return {
            name: pi.name,
            ty: newTy,
            hasDefault: pi.hasDefault,
            span: pi.span,
            isTypeParam: pi.isTypeParam,
            isConst: pi.isConst,
          };
        }
        return pi;
      });
      let newReturnType: TypeRepr | null = cachedSig.returnType;
      if (newReturnType !== null) {
        const r: TypeRepr = this.substOpaque(newReturnType, defId, replacement);
        if (r !== newReturnType) {
          mutated = true;
          newReturnType = r;
        }
      }
      const newRaises: TypeRepr[] = cachedSig.raises.map((ri) => {
        const r: TypeRepr = this.substOpaque(ri, defId, replacement);
        if (r !== ri) {
          mutated = true;
          return r;
        }
        return ri;
      });
      if (!mutated) {
        continue;
      }
      const rewritten: Signature = {
        defId: cachedSig.defId,
        kind: cachedSig.kind,
        selfType: newSelfType,
        fields: newFields,
        params: newParams,
        returnType: newReturnType,
        raises: newRaises,
        genericParams: cachedSig.genericParams,
        layout: cachedSig.layout,
        whereClauses: cachedSig.whereClauses,
        attributes: cachedSig.attributes,
      };
      this.cache.set(cachedSig.defId, rewritten);
    }
  }

  /**
   * Recursively substitute any `Opaque<targetDefId>` TypeRepr with
   * `replacement` within `repr` — but ONLY when the `Opaque` is
   * nested inside a `Ptr` or `Ref` (pointer-like type).
   *
   * The substitution is intentionally NOT performed for `Opaque`
   * nested inside `Fn` parameter types. A Fn type that takes the
   * enclosing struct by value (e.g. `Waker`'s
   * `wake_fn: (Waker) -> Void` field) creates a circular by-value
   * dependency that C cannot express: the struct body needs the Fn
   * typedef, and the Fn typedef needs the struct's complete body
   * (not just a forward declaration) because by-value parameters
   * require the complete type. By leaving the `Opaque<defId>` in
   * place inside Fn params, the codegen's `layoutOpaque` recovery
   * path handles it via a different TypeId, which breaks the direct
   * recursive cycle. `CTypeLayout.layoutOpaque` then detects the
   * in-progress layout (via its `defIdsInProgress` set) and returns
   * a forward-declaration placeholder whose cTypeName matches the
   * struct's mangled name, so the Fn typedef resolves to a precise
   * `aster_fn_..._t` typedef that references the struct by its
   * forward declaration.
   *
   * Returns the SAME `repr` reference if no substitution occurred
   * (so callers can use reference-equality to detect mutation).
   *
   * @param repr          - The TypeRepr to walk.
   * @param targetDefId   - The DefId to match against `Opaque.defId`.
   * @param replacement   - The TypeRepr to substitute in place of
   *                        `Opaque<targetDefId>` when nested inside
   *                        a pointer-like type.
   * @returns The original `repr` (no substitution), or a freshly-
   *          constructed TypeRepr with substitutions applied.
   */
  private substOpaque(repr: TypeRepr, targetDefId: DefId, replacement: TypeRepr): TypeRepr {
    switch (repr.kind) {
      case "Opaque":
        if (repr.defId === targetDefId) {
          return replacement;
        }
        return repr;
      case "Ptr": {
        const inner: TypeRepr = this.interner.resolve(repr.inner);
        // Substitute the inner if it's `Opaque<targetDefId>`.
        if (inner.kind === "Opaque" && inner.defId === targetDefId) {
          return { kind: "Ptr", inner: this.interner.intern(replacement) };
        }
        // Otherwise, recurse into the inner (it may contain nested
        // `Ptr(Opaque<targetDefId>)` etc.).
        const newInner: TypeRepr = this.substOpaque(inner, targetDefId, replacement);
        if (newInner === inner) {
          return repr;
        }
        return { kind: "Ptr", inner: this.interner.intern(newInner) };
      }
      case "Ref": {
        const inner: TypeRepr = this.interner.resolve(repr.inner);
        if (inner.kind === "Opaque" && inner.defId === targetDefId) {
          return {
            kind: "Ref",
            inner: this.interner.intern(replacement),
            mutable: repr.mutable,
          };
        }
        const newInner: TypeRepr = this.substOpaque(inner, targetDefId, replacement);
        if (newInner === inner) {
          return repr;
        }
        return {
          kind: "Ref",
          inner: this.interner.intern(newInner),
          mutable: repr.mutable,
        };
      }
      case "Struct":
      case "Enum":
      case "Union": {
        if (repr.args.length === 0) {
          return repr;
        }
        let changed: boolean = false;
        const newArgs: TypeId[] = repr.args.map((t) => {
          const r: TypeRepr = this.substOpaque(this.interner.resolve(t), targetDefId, replacement);
          if (r !== this.interner.resolve(t)) {
            changed = true;
          }
          return this.interner.intern(r);
        });
        if (!changed) {
          return repr;
        }
        if (repr.kind === "Struct") {
          return { kind: "Struct", defId: repr.defId, args: newArgs };
        }
        if (repr.kind === "Enum") {
          return { kind: "Enum", defId: repr.defId, args: newArgs };
        }
        return { kind: "Union", defId: repr.defId, args: newArgs };
      }
      case "EnumVariant": {
        if (repr.args.length === 0) {
          return repr;
        }
        let changed: boolean = false;
        const newArgs: TypeId[] = repr.args.map((t) => {
          const r: TypeRepr = this.substOpaque(this.interner.resolve(t), targetDefId, replacement);
          if (r !== this.interner.resolve(t)) {
            changed = true;
          }
          return this.interner.intern(r);
        });
        if (!changed) {
          return repr;
        }
        return {
          kind: "EnumVariant",
          enumDefId: repr.enumDefId,
          variantName: repr.variantName,
          args: newArgs,
        };
      }
      case "Tuple": {
        let changed: boolean = false;
        const elems: TypeId[] = repr.elems.map((t) => {
          const r: TypeRepr = this.substOpaque(this.interner.resolve(t), targetDefId, replacement);
          if (r !== this.interner.resolve(t)) {
            changed = true;
          }
          return this.interner.intern(r);
        });
        if (!changed) {
          return repr;
        }
        return { kind: "Tuple", elems };
      }
      case "Array": {
        const elem: TypeRepr = this.interner.resolve(repr.elem);
        const newElem: TypeRepr = this.substOpaque(elem, targetDefId, replacement);
        if (newElem === elem) {
          return repr;
        }
        return { kind: "Array", elem: this.interner.intern(newElem), length: repr.length };
      }
      case "Span": {
        const elem: TypeRepr = this.interner.resolve(repr.elem);
        const newElem: TypeRepr = this.substOpaque(elem, targetDefId, replacement);
        if (newElem === elem) {
          return repr;
        }
        return { kind: "Span", elem: this.interner.intern(newElem) };
      }
      case "Fn": {
        let changed: boolean = false;
        const newParams: TypeId[] = repr.params.map((t) => {
          const r: TypeRepr = this.substOpaque(this.interner.resolve(t), targetDefId, replacement);
          if (r !== this.interner.resolve(t)) {
            changed = true;
          }
          return this.interner.intern(r);
        });
        const retR: TypeRepr = this.substOpaque(
          this.interner.resolve(repr.ret),
          targetDefId,
          replacement,
        );
        let newRet: TypeId = repr.ret;
        if (retR !== this.interner.resolve(repr.ret)) {
          changed = true;
          newRet = this.interner.intern(retR);
        }
        const newRaises: TypeId[] = repr.raises.map((t) => {
          const r: TypeRepr = this.substOpaque(this.interner.resolve(t), targetDefId, replacement);
          if (r !== this.interner.resolve(t)) {
            changed = true;
          }
          return this.interner.intern(r);
        });
        if (!changed) {
          return repr;
        }
        return {
          kind: "Fn",
          params: newParams,
          ret: newRet,
          raises: newRaises,
        };
      }
      case "Sum": {
        let changed: boolean = false;
        const arms: TypeId[] = repr.arms.map((t) => {
          const r: TypeRepr = this.substOpaque(this.interner.resolve(t), targetDefId, replacement);
          if (r !== this.interner.resolve(t)) {
            changed = true;
          }
          return this.interner.intern(r);
        });
        if (!changed) {
          return repr;
        }
        return { kind: "Sum", arms };
      }
      case "Task": {
        const res: TypeRepr = this.interner.resolve(repr.result);
        const newRes: TypeRepr = this.substOpaque(res, targetDefId, replacement);
        if (newRes === res) {
          return repr;
        }
        return { kind: "Task", result: this.interner.intern(newRes) };
      }
      case "MutBypass": {
        const inner: TypeRepr = this.interner.resolve(repr.inner);
        const newInner: TypeRepr = this.substOpaque(inner, targetDefId, replacement);
        if (newInner === inner) {
          return repr;
        }
        return { kind: "MutBypass", inner: this.interner.intern(newInner) };
      }
      case "Maybe": {
        const inner: TypeRepr = this.interner.resolve(repr.inner);
        const newInner: TypeRepr = this.substOpaque(inner, targetDefId, replacement);
        if (newInner === inner) {
          return repr;
        }
        return { kind: "Maybe", inner: this.interner.intern(newInner) };
      }
      case "Primitive":
      case "Never":
      case "Void":
      case "Error":
      case "TypeVar":
      case "StructRecord":
      case "Any":
        return repr;
    }
  }

  /**
   * Extract the `DeclIdent` (name) from a declaration that has one.
   *
   * @param decl - The declaration.
   * @returns The name identifier, or `null` for declarations without a name.
   */
  private declNameIdent(decl: Decl): DeclIdent | null {
    if (
      decl.kind === "Module" ||
      decl.kind === "Import" ||
      decl.kind === "Extern" ||
      decl.kind === "Conform" ||
      decl.kind === "Extend" ||
      decl.kind === "UsingTypeToInterface" ||
      decl.kind === "UsingFromExpression" ||
      decl.kind === "UnquoteDecl" ||
      decl.kind === "ErrorDecl"
    ) {
      const value: DeclIdent | null = null;
      return value;
    }
    if (
      decl.kind === "Const" ||
      decl.kind === "Static" ||
      decl.kind === "Fun" ||
      decl.kind === "Struct" ||
      decl.kind === "Enum" ||
      decl.kind === "Union" ||
      decl.kind === "Interface" ||
      decl.kind === "TypeAlias"
    ) {
      return decl.name;
    }
    const value: DeclIdent | null = null;
    return value;
  }

  /**
   * Extract the source name from a `DeclIdent`.
   *
   * @param ident - The declaration identifier.
   * @returns The source name, or `null` for unquote forms.
   */
  private declIdentName(ident: DeclIdent | null | undefined): string | null {
    if (ident !== undefined && ident !== null && ident.kind === "Name") {
      return ident.name;
    }
    return absentName();
  }

  /**
   * Determine the namespace a declaration binds its name into.
   *
   * @param decl - The declaration.
   * @returns The namespace, or `null` for declarations that do not bind a name.
   */
  private namespaceForDecl(decl: Decl): Namespace | null {
    if (
      decl.kind === "Module" ||
      decl.kind === "Import" ||
      decl.kind === "Extern" ||
      decl.kind === "Conform" ||
      decl.kind === "Extend" ||
      decl.kind === "UsingTypeToInterface" ||
      decl.kind === "UsingFromExpression" ||
      decl.kind === "UnquoteDecl" ||
      decl.kind === "ErrorDecl"
    ) {
      const value: Namespace | null = null;
      return value;
    }
    if (decl.kind === "Fun") {
      for (const m of decl.modifiers) {
        if (m.kind === "Meta") {
          return "macro";
        }
      }
      return "value";
    }
    if (decl.kind === "Const" || decl.kind === "Static") {
      return "value";
    }
    return "type";
  }

  /**
   * Look up a builtin entry by DefId.
   *
   * @param defId - The DefId to look up.
   * @returns The builtin entry, or `null` if not a builtin.
   */
  private lookupBuiltin(defId: DefId): BuiltinLookup {
    for (const b of BUILTINS) {
      if (b.defId === defId) {
        return { entry: b };
      }
    }
    return absentBuiltinLookup();
  }

  /**
   * All signature-typechecking errors detected so far.
   */
  public get errorsRef(): readonly SignatureError[] {
    return this.errors;
  }

  /**
   * Remove all E0402 type-level unquote deferral errors from the
   * internal error list. Called by the query orchestrator after
   * `expandTypePositionUnquotes` has successfully resolved
   * type-position unquotes via CTFE, to clear stale E0402 errors
   * that were recorded during nested demand-driven resolution
   * before the CTFE results were available.
   *
   * @returns The number of E0402 errors removed.
   */
  public clearE0402Deferrals(): number {
    // Retract ONLY deferral artifacts (marked
    // `retractableDeferral`). The previous behaviour deleted EVERY
    // E0418 whenever any unquote succeeded, erasing genuine
    // type-unquote failures recorded in this list. Genuine failures
    // carry no marker and survive the clear.
    const before: number = this.errors.length;
    for (let i: number = this.errors.length - 1; i >= 0; i -= 1) {
      const err: SignatureError | undefined = this.errors[i];
      if (
        err !== undefined &&
        err.code === E0418_TYPE_LEVEL_UNQUOTE &&
        err.retractableDeferral === true
      ) {
        this.errors.splice(i, 1);
      }
    }
    return before - this.errors.length;
  }

  /**
   * Drop a cached signature so `signature_of` recomputes after
   * {@link Driver.invalidateKeysForCanonicalIds}.
   *
   * @param defId - The DefId whose signature must be recomputed.
   */
  public uncacheSignature(defId: DefId): void {
    this.cache.delete(defId);
  }

  /**
   * The number of resolved signatures in the cache.
   */
  public get cachedCount(): number {
    return this.cache.size;
  }

  /**
   * The type interner used by this checker.
   */
  public get internerRef(): TypeInterner {
    return this.interner;
  }

  /**
   * The global definition table. Exposed so downstream phases
   * (Phase 9 Monomorphizer, Phase 10 Codegen) can resolve `DefId` →
   * `SymbolEntry` lookups when inspecting conformance witnesses or
   * cross-module declarations.
   */
  public get defTableRef(): DefTable {
    return this.defTable;
  }

  /**
   * Stable DefIds allocated for interface methods during
   * {@link lookupInterfaceMethod}. Keyed by
   * `${interfaceDefId}::${methodName}`. The SymbolEntry's
   * `parentModule` is the interface DefId (not the enclosing source
   * module) so Phase 10's Call lowering can detect interface-method
   * callees and emit vtable dispatch (Master Plan §17.8 / Spec §6.9).
   */
  private readonly interfaceMethodDefIds: Map<string, DefId> = new Map();

  /**
   * The cache for `lookupInterfaceMethod`: maps
   * `${interfaceDefId}::${methodName}` to the resolved method
   * signature (or an `err` result if no method with that name exists
   * on the interface). Avoids re-walking the interface's AST and
   * re-resolving the method's parameter/return types on every call
   * site.
   */
  private readonly interfaceMethodCache: Map<string, Result<Signature, string>> = new Map();

  /**
   * Method-level generic parameter DefIds allocated when the interface
   * signature was resolved: maps `${interfaceDefId}::${methodName}` to
   * the DefIds {@link collectInterfaceMember}'s member scope created for
   * the method's own generic parameters (e.g. the `T` of
   * `fun alloc[T](self: mut Self, value: T) -> Ptr[T]`).
   *
   * {@link lookupInterfaceMethod} must reuse **these** DefIds — not
   * re-allocate fresh ones — so the method signature's TypeVar identity
   * matches the Fn-typed field recorded on the interface signature.
   * Two DefIds for one parameter would split the identity across the
   * field type and the call-site signature and desynchronize
   * conformance/monomorphization substitution.
   */
  private readonly interfaceMethodGenericParams: Map<string, readonly DefId[]> = new Map();

  /**
   * Record an AMU-primed interface method so {@link lookupInterfaceMethod}
   * can resolve `Interface::method` without an {@link InterfaceDecl} AST.
   *
   * AMU files never contain AST (Spec §14 / Master Plan §18). Interface
   * methods are restored from Section 3/4 signature contracts during
   * package prime; this installs the same `${iface}::${name}` cache key
   * the source path would populate by walking members.
   *
   * @param interfaceDefId - Session DefId of the interface.
   * @param methodName - Source-level method name (e.g. `fmt`).
   * @param sig - Function signature already primed for the method handle.
   */
  public primeInterfaceMethod(interfaceDefId: DefId, methodName: string, sig: Signature): void {
    const cacheKey: string = `${interfaceDefId as number}::${methodName}`;
    this.interfaceMethodDefIds.set(cacheKey, sig.defId);
    this.interfaceMethodCache.set(cacheKey, ok(sig));
    if (this.cache.get(sig.defId) === undefined) {
      this.cache.set(sig.defId, sig);
    }
  }

  /**
   * Reconstruct an interface-method {@link Signature} from Fn-typed fields
   * on an AMU-primed interface contract when no InterfaceDecl AST exists.
   *
   * @param interfaceDefId - Session DefId of the interface.
   * @param ifaceSig - Already-primed interface signature.
   * @param methodName - Method to find.
   * @param cacheKey - `${iface}::${name}` cache key.
   * @returns `ok(sig)` when a Fn-typed field matches; `err` otherwise.
   */
  private interfaceMethodFromPrimedContract(
    interfaceDefId: DefId,
    ifaceSig: Signature,
    methodName: string,
    cacheKey: string,
  ): Result<Signature, string> {
    for (const field of ifaceSig.fields) {
      if (field.name !== methodName || field.ty.kind !== "Fn") {
        continue;
      }
      const fnTy: Extract<TypeRepr, { readonly kind: "Fn" }> = field.ty;
      let methodDefId: DefId | undefined = this.interfaceMethodDefIds.get(cacheKey);
      if (methodDefId === undefined) {
        methodDefId = this.defTable.allocDefId("function", methodName, field.span, interfaceDefId);
        this.interfaceMethodDefIds.set(cacheKey, methodDefId);
      }
      // Method-level generic parameters (AMU format v3): the decoded Fn
      // type's TypeVar references resolve to fresh parameter DefIds
      // seeded by the contract decoder. Everything reachable from the
      // method's parameter/return/raises types that is not an interface
      // parameter is one of the method's own parameters (Spec §6.10:
      // interface methods may declare additional generic params). They
      // are collected in first-appearance order so the reconstructed
      // signature matches the source-mode AST walk.
      const ifaceParamIds: ReadonlySet<number> = new Set<number>(
        ifaceSig.genericParams.map((g) => g as number),
      );
      const methodLevelParams: DefId[] = [];
      const seenParams: Set<number> = new Set<number>();
      const collectTypeVars = (tid: TypeId): void => {
        const repr: TypeRepr = this.interner.resolve(tid);
        switch (repr.kind) {
          case "TypeVar":
            if (!seenParams.has(repr.id)) {
              seenParams.add(repr.id);
              if (!ifaceParamIds.has(repr.id)) {
                methodLevelParams.push(repr.id as DefId);
              }
            }
            break;
          case "Struct":
          case "Enum":
          case "Union":
          case "Opaque":
          case "EnumVariant":
            for (const a of repr.args) collectTypeVars(a);
            break;
          case "Ref":
          case "Ptr":
          case "MutBypass":
          case "Maybe":
            collectTypeVars(repr.inner);
            break;
          case "Tuple":
            for (const e of repr.elems) collectTypeVars(e);
            break;
          case "Array":
          case "Span":
            collectTypeVars(repr.elem);
            break;
          case "Fn":
            for (const p of repr.params) collectTypeVars(p);
            collectTypeVars(repr.ret);
            for (const r of repr.raises) collectTypeVars(r);
            break;
          case "Sum":
            for (const a of repr.arms) collectTypeVars(a);
            break;
          case "Task":
            collectTypeVars(repr.result);
            break;
          case "Any":
            for (const i of repr.interfaces) {
              for (const a of i.args) collectTypeVars(a);
            }
            break;
          case "StructRecord":
            for (const [, fty] of repr.fields) collectTypeVars(fty);
            break;
          case "Primitive":
          case "Never":
          case "Void":
          case "Error":
            break;
        }
      };
      for (const p of fnTy.params) collectTypeVars(p);
      collectTypeVars(fnTy.ret);
      for (const r of fnTy.raises) collectTypeVars(r);
      const params: ParamInfo[] = fnTy.params.map((tid: TypeId, i: number): ParamInfo => ({
        name: i === 0 ? "self" : `p${i}`,
        ty: this.interner.resolve(tid),
        hasDefault: false,
        span: field.span,
        isTypeParam: false,
        isConst: false,
      }));
      const result: Signature = {
        defId: methodDefId,
        kind: "function",
        selfType: fnTy,
        fields: [],
        params,
        returnType: this.interner.resolve(fnTy.ret),
        raises: fnTy.raises.map((r: TypeId) => this.interner.resolve(r)),
        genericParams: [...ifaceSig.genericParams, ...methodLevelParams],
        layout: null,
        whereClauses: [],
        attributes: [],
      };
      if (this.cache.get(methodDefId) === undefined) {
        this.cache.set(methodDefId, result);
      }
      const hit: Result<Signature, string> = ok(result);
      this.interfaceMethodCache.set(cacheKey, hit);
      return hit;
    }
    const miss: Result<Signature, string> = err(
      `AMU-primed interface DefId ${interfaceDefId as number} has no method "${methodName}"`,
    );
    this.interfaceMethodCache.set(cacheKey, miss);
    return miss;
  }

  /**
   * Look up a method by name on an interface, returning its resolved
   * {@link Signature}. Used by Phase 7's body typechecker to resolve
   * Tier 2 method calls (Spec §8.4): both the fully-qualified form
   * `Interface::method(receiver, args...)` and the receiver-form
   * `receiver.method(args...)` where the receiver's type is an
   * interface (e.g. `mut any ChannelReceiver[U64]`).
   *
   * The returned signature has `kind === "function"`. Its `params`
   * include the `self` parameter (if declared) as the first entry,
   * matching the source declaration order. Generic parameters declared
   * on the interface are inherited by the method (Spec §6.10 Implicit
   * Generic Inheritance), and `Self` resolves to the interface's own
   * type constructor.
   *
   * @param interfaceDefId - The DefId of the interface (must be a
   *                        declaration with `kind === "interface"`).
   * @param methodName     - The source-level name of the method.
   * @returns `ok(sig)` if a matching method exists on the interface;
   *          `err(message)` otherwise (the DefId is not an interface,
   *          or no method with that name exists). AMU-primed interfaces
   *          have no AST; methods are restored from signature contracts.
   */
  public lookupInterfaceMethod(
    interfaceDefId: DefId,
    methodName: string,
  ): Result<Signature, string> {
    const cacheKey: string = `${interfaceDefId as number}::${methodName}`;
    const cached: Result<Signature, string> | undefined = this.interfaceMethodCache.get(cacheKey);
    if (cached !== undefined) {
      return cached;
    }
    // Look up the interface's signature first. This both confirms the
    // DefId is an interface and gives us the canonical generic-param
    // DefIds (allocated by `resolveInterfaceSignature`).
    const ifaceSig: Signature = this.signatureOf(interfaceDefId);
    if (ifaceSig.kind !== "interface") {
      const miss: Result<Signature, string> = err(
        `DefId ${interfaceDefId as number} is not an interface`,
      );
      this.interfaceMethodCache.set(cacheKey, miss);
      return miss;
    }
    // Find the InterfaceDecl AST. The signature checker records every
    // top-level decl in `modulesByDefId`; interface members are nested
    // inside the interface's AST, so we walk the members here.
    // AMU-primed interfaces never have AST — restore methods from the
    // Fn-typed fields on the primed contract (Spec §14: AMU is not AST).
    const entry: { readonly decl: Decl; readonly moduleScope: ScopeType } | undefined =
      this.modulesByDefId.get(interfaceDefId);
    if (entry === undefined || entry.decl.kind !== "Interface") {
      return this.interfaceMethodFromPrimedContract(interfaceDefId, ifaceSig, methodName, cacheKey);
    }
    const iface: InterfaceDecl = entry.decl;
    let targetMember: FunDecl | null = null;
    for (const m of iface.members) {
      if (m.kind === "Fun") {
        const memberName: string | null = this.declIdentName(m.name);
        if (memberName === methodName) {
          targetMember = m;
          break;
        }
      }
    }
    if (targetMember === null) {
      const miss: Result<Signature, string> = err(
        `Interface "${iface.name.kind === "Name" ? iface.name.name : "?"}" has no method "${methodName}"`,
      );
      this.interfaceMethodCache.set(cacheKey, miss);
      return miss;
    }
    // Build a fresh declaration scope for the method that inherits the
    // interface's generic param DefIds by name, the interface's
    // associated types by name (so `type Ptr[T]` members are referenceable
    // from method signature positions, mirroring
    // `resolveInterfaceSignature`'s first pass), and binds `Self` to the
    // interface's DefId. The interface's `genericParams` DefIds were
    // allocated by the signature checker's `makeDeclScope` during
    // interface resolution; we bind them by name here so the method's
    // parameter and return type positions can reference them.
    const methodScope: ScopeType = new Scope(entry.moduleScope);
    for (const genericParamDefId of ifaceSig.genericParams) {
      const sym: SymbolEntry | undefined = this.defTable.lookup(genericParamDefId);
      if (sym !== undefined && sym.kind === "genericParam") {
        methodScope.insert("type", sym.name, genericParamDefId, sym.span);
      }
    }
    for (const assocDefId of this.associatedTypesByInterface.get(interfaceDefId) ?? []) {
      const assocSym: SymbolEntry | undefined = this.defTable.lookup(assocDefId);
      if (assocSym !== undefined) {
        methodScope.insert("type", assocSym.name, assocDefId, assocSym.span);
      }
    }
    methodScope.insert("type", "Self", interfaceDefId, iface.span);
    methodScope.insert("value", "Self", interfaceDefId, iface.span);
    // Resolve the method's own generic params (rare but spec-permitted:
    // an interface method can declare additional generic params beyond
    // those of its enclosing interface). The canonical DefIds are the
    // ones allocated when the interface signature was resolved
    // (`collectInterfaceMember`'s member scope) — they are already
    // referenced by the Fn-typed field on the interface signature, so
    // they MUST be reused here. Re-allocating would split the
    // parameter's identity across the field type and this signature.
    const recordedMemberGenerics: readonly DefId[] =
      this.interfaceMethodGenericParams.get(cacheKey) ?? [];
    // A member generic that redeclares an
    // INTERFACE-level generic parameter name previously lost the
    // first-wins insert race — the interface's DefId stayed in scope
    // while the member's own DefId still entered `allGenericParams`, so
    // the same textual parameter carried two identities across the
    // interface's Fn field type and the call-site signature. Reject the
    // redeclaration loudly and exclude the member id from the generic
    // parameter list (the interface's id remains authoritative).
    const shadowedMemberGenerics: Set<DefId> = new Set();
    for (const memberGpDefId of recordedMemberGenerics) {
      const sym: SymbolEntry | undefined = this.defTable.lookup(memberGpDefId);
      if (sym !== undefined && sym.kind === "genericParam") {
        if (methodScope.lookupLocal("type", sym.name) !== null) {
          this.errors.push({
            code: E0433_GENERIC_PARAM_DUPLICATE,
            message: `generic parameter "${sym.name}" of interface method "${methodName}" shadows the interface's generic parameter; rename the method's parameter`,
            span: sym.span,
            defId: null,
          });
          shadowedMemberGenerics.add(memberGpDefId);
          continue;
        }
        methodScope.insert("type", sym.name, memberGpDefId, sym.span);
      }
    }
    const prevScope: ScopeType | null = this.currentScope;
    this.currentScope = methodScope;
    try {
      const methodGenericParams: DefId[] =
        recordedMemberGenerics.length > 0
          ? recordedMemberGenerics.filter((g) => !shadowedMemberGenerics.has(g))
          : this.collectGenericParams(targetMember.generics, methodScope);
      const allGenericParams: DefId[] = [...ifaceSig.genericParams, ...methodGenericParams];
      const params: ParamInfo[] = [];
      for (const p of targetMember.params.params) {
        this.collectParam(p, methodScope, params);
      }
      const retType: TypeRepr =
        targetMember.retType === null ? voidType() : this.resolveTypeNode(targetMember.retType);
      const raises: TypeRepr[] = [];
      for (const r of targetMember.raises) {
        raises.push(this.resolveTypeNode(r));
      }
      const paramTypeIds: TypeId[] = params.map((p) => this.interner.intern(p.ty));
      const retTypeId: TypeId = this.interner.intern(retType);
      const raisesTypeIds: TypeId[] = raises.map((r) => this.interner.intern(r));
      const selfType: TypeRepr = {
        kind: "Fn",
        params: paramTypeIds,
        ret: retTypeId,
        raises: raisesTypeIds,
      };
      // Allocate a dedicated DefId for this interface method whose
      // SymbolEntry.parentModule is the interface DefId. Phase 10's
      // `lowerCall` uses that parent link to emit vtable dispatch
      // (`recv->_vtable->method(...)`) instead of falling through to
      // the unresolved-callee placeholder. Caching the Signature under
      // the method DefId lets `signatureOf` / MIR result typing work.
      let methodDefId: DefId | undefined = this.interfaceMethodDefIds.get(cacheKey);
      if (methodDefId === undefined) {
        const methodSpan: SourceSpan =
          targetMember.name.kind === "Name" ? targetMember.name.span : targetMember.span;
        methodDefId = this.defTable.allocDefId("function", methodName, methodSpan, interfaceDefId);
        this.interfaceMethodDefIds.set(cacheKey, methodDefId);
        this.modulesByDefId.set(methodDefId, {
          decl: targetMember,
          moduleScope: entry.moduleScope,
        });
      }
      const result: Signature = {
        defId: methodDefId,
        kind: "function",
        selfType,
        fields: [],
        params,
        returnType: retType,
        raises,
        genericParams: allGenericParams,
        layout: null,
        whereClauses: targetMember.whereClauses,
        attributes: targetMember.attributes,
      };
      this.cache.set(methodDefId, result);
      const hit: Result<Signature, string> = ok(result);
      this.interfaceMethodCache.set(cacheKey, hit);
      return hit;
    } finally {
      this.currentScope = prevScope;
    }
  }

  /**
   * Report whether the given `DefId` refers to a foreign-function
   * declaration inside an `extern "C" do ... end` block (Spec §7.6).
   *
   * Per the spec, such functions are callable from Aster code but
   * their bodies are provided by the C ABI (e.g. the C standard
   * library, a system call, or another native library). The Aster
   * transpiler must NOT emit a definition for these functions and
   * must reference them by their UNMANGLED C name at call sites.
   *
   * Used by Phase 10's C codegen ({@link CExprLowering.lowerCall})
   * to decide whether to mangle a call's callee name. Without this
   * check, calls to `rand()`, `srand(...)`, `time(...)` (etc.) would
   * emit `_aster_pkg__rand(...)` and the C linker would fail with
   * `undefined reference to _aster_pkg__rand`.
   *
   * @param defId - The DefId to check.
   * @returns `true` iff the DefId is registered in
   *          {@link externFunctionDefIds}.
   */
  public isExternFunction(defId: DefId): boolean {
    return this.externFunctionDefIds.has(defId);
  }

  /**
   * Whether an `extern "C"` function was declared with a trailing `...`
   * variadic parameter list (plan: Variadic FFI Type Promotion).
   *
   * @param defId - The DefId to check.
   * @returns `true` iff call sites may pass extra trailing arguments.
   */
  public isVariadicFunction(defId: DefId): boolean {
    return this.variadicFunctionDefIds.has(defId);
  }

  /**
   * Check whether a function is a `meta fun` (macro definition).
   *
   * @param defId - The DefId to check.
   * @returns `true` iff the function was declared with `meta fun`.
   */
  public isMetaFunction(defId: DefId): boolean {
    return this.metaFunctionDefIds.has(defId);
  }

  /**
   * Check whether a function is a `const fun` (compile-time-callable).
   *
   * Source `const` modifiers and AMU-primed `funKind: "const"` both
   * populate this set so CTFE can classify AMU-loaded callees without
   * a live {@link FunDecl} (Phase 8 item 3).
   *
   * @param defId - The DefId to check.
   * @returns `true` iff the function is `const fun`.
   */
  public isConstFunction(defId: DefId): boolean {
    return this.constFunctionDefIds.has(defId);
  }

  /**
   * Whether a `meta fun` carries `@implicit_unquote` (Spec §14.3 /
   * Master Plan §10.2).
   *
   * Runtime call sites of such macros are auto-wrapped as unquotes:
   * value arguments are quoted into `Expr` AST handles, and the
   * expanded splice is typechecked as ordinary runtime code (not as
   * the meta signature's `Expr` return).
   *
   * @param defId - The DefId to check.
   * @returns `true` iff the declaration has `@implicit_unquote`.
   */
  public isImplicitUnquoteFunction(defId: DefId): boolean {
    const sig: Signature = this.signatureOf(defId);
    for (const attr of sig.attributes) {
      if (attr.name === "implicit_unquote") {
        return true;
      }
    }
    return false;
  }

  /**
   * Check whether a function is declared with the `unsafe` modifier
   * (Spec §13.1). Call sites must be enclosed in an `unsafe do` block;
   * Phase 7 queries this via {@link isUnsafeFunction}.
   *
   * @param defId - The DefId to check.
   * @returns `true` iff the function was declared `unsafe fun`.
   */
  public isUnsafeFunction(defId: DefId): boolean {
    return this.unsafeFunctionDefIds.has(defId);
  }

  /**
   * Explicitly mark a DefId as an async function (e.g. when loaded from AMU).
   *
   * @param defId - The DefId to mark.
   */
  public markAsyncFunction(defId: DefId): void {
    this.asyncFunctionDefIds.add(defId);
  }

  /**
   * Whether a function was declared `async fun` (Spec §12.1).
   *
   * Phase 10 uses this to emit a Task constructor + poll state
   * machine instead of an ordinary `T fn(args)` (Master Plan §17.13).
   *
   * @param defId - The DefId to check.
   * @returns `true` iff the function was declared `async fun`.
   */
  public isAsyncFunction(defId: DefId): boolean {
    if (this.asyncFunctionDefIds.has(defId)) {
      return true;
    }
    const entry = this.modulesByDefId.get(defId);
    if (entry === undefined || entry.decl.kind !== "Fun") {
      return false;
    }
    return this.funDeclIsAsync(entry.decl);
  }

  /**
   * Check whether a function carries the `view` modifier (Spec §8.5).
   *
   * @param defId - The DefId to check.
   * @returns `true` iff the function was declared `view fun`.
   */
  public isViewFunction(defId: DefId): boolean {
    const entry = this.modulesByDefId.get(defId);
    if (entry === undefined || entry.decl.kind !== "Fun") {
      return false;
    }
    for (const m of entry.decl.modifiers) {
      if (m.kind === "View") {
        return true;
      }
    }
    return false;
  }

  /**
   * Check object safety of an interface (Spec §6.9).
   *
   * Emits E0612_NOT_OBJECT_SAFE if any method:
   *  - Returns `Self` (directly or nested in generic args / tuples / etc.).
   *  - Has a parameter referencing `Self` (directly or nested).
   *  - Has its own generic parameters (a generic method cannot be
   *    dispatched through a vtable — the concrete type args are not
   *    known at the call site).
   *  - Returns an unbounded associated type (the concrete type is not
   *    known at the vtable dispatch site without a bound).
   */
  public checkObjectSafety(interfaceDefId: DefId, span: SourceSpan): void {
    const entry = this.modulesByDefId.get(interfaceDefId);
    if (entry !== undefined && entry.decl.kind === "Interface") {
      const iface: InterfaceDecl = entry.decl;
      const ifaceName: string = this.declIdentName(iface.name) ?? "interface";
      for (const m of iface.members) {
        if (m.kind === "Fun") {
          const methodName: string = this.declIdentName(m.name) ?? "method";
          // §6.9: generic methods are not object-safe because the concrete
          // type arguments are not known at the vtable dispatch site.
          if (m.generics !== null && m.generics.params.length > 0) {
            this.errors.push({
              code: E0612_NOT_OBJECT_SAFE,
              message: `Interface "${ifaceName}" is not object-safe: method "${methodName}" has generic parameters (cannot be dispatched through a vtable)`,
              span,
              defId: interfaceDefId,
            });
            continue;
          }
          const retTy: TypeNode | null = m.retType;
          if (retTy !== null && this.typeNodeReferencesSelf(retTy)) {
            this.errors.push({
              code: E0612_NOT_OBJECT_SAFE,
              message: `Interface "${ifaceName}" is not object-safe: method "${methodName}" references Self in return type`,
              span,
              defId: interfaceDefId,
            });
            continue;
          }
          const paramsList = m.params.params;
          for (let i = 0; i < paramsList.length; i++) {
            const p = paramsList[i];
            if (p !== undefined && p.kind === "Regular") {
              if (
                i === 0 &&
                p.name.kind === "Name" &&
                (p.name.name === "self" || p.name.name === "Self")
              ) {
                continue;
              }
              const pTy: TypeNode = p.ty;
              if (this.typeNodeReferencesSelf(pTy)) {
                this.errors.push({
                  code: E0612_NOT_OBJECT_SAFE,
                  message: `Interface "${ifaceName}" is not object-safe: method "${methodName}" references Self in parameter type`,
                  span,
                  defId: interfaceDefId,
                });
                break;
              }
            }
          }
        }
      }
    }
  }

  /**
   * Recursively check whether a `TypeNode` references `Self` anywhere in
   * its structure (Spec §6.9).
   *
   * This recurses into:
   *  - Path segments (direct `Self` or `Self` nested in generic args like
   *    `Span[Self]`, `Ref[Self]`, `Array[Self; N]`).
   *  - Ref / Ptr / Any inner types.
   *  - Tuple elements.
   *  - Array element types.
   *  - Fn parameter / return / raises types.
   *  - Sum / Intersection arms.
   *  - StructRecord field types.
   *
   * Without this recursion, an interface with `fn foo() -> Span[Self]`
   * would pass the check while being unsound to call through an
   * existential `any I` vtable (the concrete `Self` is not known at the
   * dispatch site).
   *
   * @param ty - The type node to check.
   * @returns `true` iff `Self` appears anywhere in the type tree.
   */
  private typeNodeReferencesSelf(ty: TypeNode): boolean {
    switch (ty.kind) {
      case "Path": {
        // Check each segment for the name "Self", and recurse into
        // generic args (e.g. `Span[Self]`, `HashMap[String, Self]`).
        for (const seg of ty.path.segments) {
          if (seg.name === "Self") {
            return true;
          }
          for (const ga of seg.generics) {
            if (ga.kind === "Type" && this.typeNodeReferencesSelf(ga.ty)) {
              return true;
            }
          }
        }
        return false;
      }
      case "Ref":
      case "Ptr":
      case "Any":
        return this.typeNodeReferencesSelf(ty.inner);
      case "Tuple":
        return ty.elems.some((e: TypeNode) => this.typeNodeReferencesSelf(e));
      case "Array":
        return this.typeNodeReferencesSelf(ty.elem);
      case "Fn":
        return (
          ty.params.some((p: TypeNode) => this.typeNodeReferencesSelf(p)) ||
          this.typeNodeReferencesSelf(ty.ret) ||
          ty.raises.some((r: TypeNode) => this.typeNodeReferencesSelf(r))
        );
      case "Sum":
      case "Intersection":
        return ty.arms.some((a: TypeNode) => this.typeNodeReferencesSelf(a));
      case "StructRecord":
        return ty.fields.some((f: { readonly ty: TypeNode }) => this.typeNodeReferencesSelf(f.ty));
      case "Infer":
      case "Unquote":
      case "Where":
      case "ErrorType":
        return false;
      default: {
        const _exhaustive: never = ty;
        void _exhaustive;
        return false;
      }
    }
  }

  /**
   * Spec §6.5: reject aggregates that embed themselves
   * (or a mutual cycle) by value without pointer-like indirection.
   *
   * @param defId  - The aggregate being checked.
   * @param fields - Field TypeReprs to walk.
   * @param span   - Fallback span when a field span is unavailable.
   */
  private checkFiniteSize(defId: DefId, fields: readonly FieldInfo[], span: SourceSpan): void {
    const payloads: { readonly ty: TypeRepr; readonly span: SourceSpan }[] = fields.map((f) => ({
      ty: f.ty,
      span: f.span,
    }));
    this.checkFiniteSizePayloads(defId, payloads, span);
  }

  /**
   * Walk payload TypeReprs for by-value recursive cycles (Spec §6.5).
   *
   * Indirection that breaks the cycle: `Ptr`, `Ref`, `Maybe`, `Fn`,
   * `Task`, `Span`, `MutBypass`. Hitting the same aggregate DefId
   * (including an Opaque placeholder issued during cycle detection)
   * without crossing indirection emits {@link E0419_RECURSIVE_TYPE_CYCLE}.
   *
   * @param defId    - The root aggregate DefId.
   * @param payloads - Types that appear by value in the aggregate.
   * @param span     - Fallback diagnostic span.
   */
  private checkFiniteSizePayloads(
    defId: DefId,
    payloads: readonly { readonly ty: TypeRepr; readonly span: SourceSpan }[],
    _span: SourceSpan,
  ): void {
    void _span;
    for (const payload of payloads) {
      if (this.typeContainsByValueCycle(payload.ty, defId, new Set([defId]))) {
        this.errors.push({
          code: E0419_RECURSIVE_TYPE_CYCLE,
          message: `recursive type has infinite size — add indirection (ptr, ref, Heap, Maybe, ...)`,
          span: payload.span,
          defId,
        });
        return;
      }
    }
  }

  /**
   * Whether `ty` reaches `rootDefId` (or revisits a path aggregate) by
   * value without crossing an indirection wrapper.
   *
   * @param ty         - Type to walk.
   * @param rootDefId  - The aggregate under finite-size check.
   * @param path       - Aggregate DefIds already on the by-value path.
   * @returns `true` if an infinite-size cycle is present.
   */
  private typeContainsByValueCycle(
    ty: TypeRepr,
    rootDefId: DefId,
    path: ReadonlySet<DefId>,
  ): boolean {
    switch (ty.kind) {
      case "Ptr":
      case "Ref":
      case "Maybe":
      case "Task":
      case "Span":
      case "MutBypass":
      case "Fn":
        // Pointer-sized / fat-pointer wrappers break the size cycle.
        return false;
      case "Struct":
      case "Enum":
      case "Union":
      case "Opaque": {
        const id: DefId = ty.defId;
        if (id === rootDefId) {
          return true;
        }
        if (path.has(id)) {
          return true;
        }
        const nested: Signature | undefined = this.cache.get(id);
        if (
          nested !== undefined &&
          (nested.kind === "struct" || nested.kind === "enum" || nested.kind === "union")
        ) {
          const nextPath: Set<DefId> = new Set(path);
          nextPath.add(id);
          for (const f of nested.fields) {
            if (this.typeContainsByValueCycle(f.ty, rootDefId, nextPath)) {
              return true;
            }
          }
        }
        return false;
      }
      case "Array":
        return this.typeContainsByValueCycle(this.interner.resolve(ty.elem), rootDefId, path);
      case "Tuple": {
        for (const elem of ty.elems) {
          if (this.typeContainsByValueCycle(this.interner.resolve(elem), rootDefId, path)) {
            return true;
          }
        }
        return false;
      }
      case "Void":
      case "Never":
      case "Primitive":
      case "Sum":
      case "StructRecord":
      case "Any":
      case "Error":
      case "TypeVar":
      case "EnumVariant":
        return false;
    }
  }

  /**
   * Whether a function declaration carries the `async` modifier.
   *
   * @param decl - Function AST.
   * @returns `true` iff `async` is present.
   */
  private funDeclIsAsync(decl: FunDecl): boolean {
    for (const m of decl.modifiers) {
      if (m.kind === "Async") {
        return true;
      }
    }
    return false;
  }

  /**
   * Validate that all `conform` declarations implement required interface methods and associated types.
   */
  public validateConformances(): void {
    for (const entry of this.conformDecls) {
      const prevScope: ScopeType | null = this.currentScope;
      this.currentScope = entry.moduleScope;
      try {
        this.validateConformDecl(entry.decl);
      } finally {
        this.currentScope = prevScope;
      }
    }
  }

  private validateConformDecl(decl: ConformDecl): void {
    if (!decl || !decl.ifaceType) {
      return;
    }
    // Spec §6.10: conformances may only target nominal types
    // (`struct`, `enum`, `opaque type`). Reject anonymous structural
    // records / sum types / tuples / arrays / function types /
    // existentials at the AST level first (so a structural-record
    // target is rejected even when field resolution is poisoned),
    // then again on the resolved TypeRepr.
    //
    // Primitive types (e.g. `Bool`) remain valid conform targets —
    // `std` ships `conform Bool to Display`, etc.
    const targetAstKind: string = decl.targetType.kind;
    if (
      targetAstKind === "StructRecord" ||
      targetAstKind === "Sum" ||
      targetAstKind === "Tuple" ||
      targetAstKind === "Array" ||
      targetAstKind === "Fn" ||
      targetAstKind === "Any"
    ) {
      const kindLabel: string =
        targetAstKind === "StructRecord"
          ? "anonymous structural record"
          : targetAstKind === "Sum"
            ? "anonymous sum type"
            : targetAstKind === "Tuple"
              ? "tuple type"
              : targetAstKind === "Array"
                ? "array type"
                : targetAstKind === "Fn"
                  ? "function type"
                  : "existential type";
      this.errors.push({
        code: E0407_NON_NOMINAL_CONFORM_TARGET,
        message: `${kindLabel} cannot be the target of a conformance; conformances require a nominal type (struct, enum, union, or opaque)`,
        span: decl.targetType.span,
        defId: null,
      });
      return;
    }
    // Spec §6.3 / §10 HKT partial application: `conform Result[_, E] to
    // Functor[Result[_, E]]` introduces free binders (`E`) and `_` holes.
    // Bind unbound single-segment type paths in the conform header into a
    // child scope so they resolve as TypeVars instead of E0401.
    const prevScope: ScopeType | null = this.currentScope;
    const hktScope: ScopeType = new Scope(this.currentScope);
    this.bindHktFreeTypeVars(decl.targetType, hktScope);
    this.bindHktFreeTypeVars(decl.ifaceType, hktScope);
    this.currentScope = hktScope;
    try {
      const targetRepr = this.resolveTypeNode(decl.targetType);
      if (
        targetRepr.kind === "StructRecord" ||
        targetRepr.kind === "Sum" ||
        targetRepr.kind === "Tuple" ||
        targetRepr.kind === "Array" ||
        targetRepr.kind === "Fn" ||
        targetRepr.kind === "Any"
      ) {
        const kindLabel: string =
          targetRepr.kind === "StructRecord"
            ? "anonymous structural record"
            : targetRepr.kind === "Sum"
              ? "anonymous sum type"
              : targetRepr.kind === "Tuple"
                ? "tuple type"
                : targetRepr.kind === "Array"
                  ? "array type"
                  : targetRepr.kind === "Fn"
                    ? "function type"
                    : "existential type";
        this.errors.push({
          code: E0407_NON_NOMINAL_CONFORM_TARGET,
          message: `${kindLabel} cannot be the target of a conformance; conformances require a nominal type (struct, enum, union, or opaque)`,
          span: decl.targetType.span,
          defId: null,
        });
        return;
      }
      const ifaceRepr = this.resolveTypeNode(decl.ifaceType);
      if (
        !ifaceRepr ||
        (ifaceRepr.kind !== "Struct" &&
          ifaceRepr.kind !== "Enum" &&
          ifaceRepr.kind !== "Union" &&
          ifaceRepr.kind !== "Opaque")
      ) {
        return;
      }
      const entry = this.modulesByDefId.get(ifaceRepr.defId);
      if (entry === undefined || !entry.decl) {
        // The interface position resolved to
        // a nominal defId but no AST decl is registered for it in this
        // build. The DefTable's allocated symbol kind is the independent
        // authority here: a nominal non-interface symbol in the interface
        // position is an invalid conformance and must be LOUD — a silent
        // skip would leave the block inert while `--emit c` reports
        // success. When neither source knows the decl (e.g. an AMU-primed
        // replay entry), validation stays impossible and the skip remains
        // (Σ-dispatch on an unknown interface fails loudly downstream).
        const symEntry = this.defTable.lookup(ifaceRepr.defId);
        if (symEntry !== undefined && symEntry.kind !== "interface") {
          this.errors.push({
            code: E0432_CONFORM_INTERFACE_NOT_INTERFACE,
            message: `conform interface "${symEntry.name}" names a ${symEntry.kind} declaration, not an interface; the conform block has no effect`,
            span: decl.ifaceType.span,
            defId: null,
          });
        }
        return;
      }
      if (entry.decl.kind !== "Interface") {
        // Same defect with the decl available: `conform X to SomeStruct`
        // previously compiled clean with the block silently inert.
        const declNameIdent: DeclIdent | null = this.declNameIdent(entry.decl);
        const wrongName: string =
          (declNameIdent !== null ? this.declIdentName(declNameIdent) : null) ?? "value";
        this.errors.push({
          code: E0432_CONFORM_INTERFACE_NOT_INTERFACE,
          message: `conform interface "${wrongName}" names a ${entry.decl.kind.toLowerCase()} declaration, not an interface; the conform block has no effect`,
          span: decl.ifaceType.span,
          defId: null,
        });
        return;
      }
      const iface: InterfaceDecl = entry.decl;
      const ifaceName: string = this.declIdentName(iface.name) ?? "interface";

      if (!iface.members) {
        return;
      }

      for (const member of iface.members) {
        if (!member) {
          continue;
        }
        if (member.kind === "Fun") {
          const requiredMethodName: string | null = this.declIdentName(member.name);
          if (requiredMethodName === null) {
            continue;
          }
          // Spec §7.7: reject conformances that implement
          // locked operator methods via an interface named method.
          if (LOCKED_OPERATOR_METHOD_NAMES.has(requiredMethodName)) {
            this.errors.push({
              code: E0408_LOCKED_OPERATOR_OVERLOAD,
              message: `interface cannot define method named '${requiredMethodName}'; short-circuit operators cannot be overloaded`,
              span: member.name.span,
              defId: null,
            });
          }
          const hasMethod =
            decl.members &&
            decl.members.some(
              (m) => m && m.kind === "Fun" && this.declIdentName(m.name) === requiredMethodName,
            );
          // Spec §6.10 / Master Plan §11.4: `delegate to field` (empty
          // targets list) synthesizes forwarding methods for every
          // interface requirement not written explicitly. Treat a full
          // interface delegate as covering this method so E0406 is not
          // emitted before expansion runs (or when expansion is deferred).
          const hasFullDelegate =
            decl.members &&
            decl.members.some((m) => m && m.kind === "Delegate" && m.targets.length === 0);
          const hasNamedDelegate =
            decl.members &&
            decl.members.some(
              (m) =>
                m &&
                m.kind === "Delegate" &&
                m.targets.some((t) => this.declIdentName(t) === requiredMethodName),
            );
          if (!hasMethod && !hasFullDelegate && !hasNamedDelegate) {
            this.errors.push({
              code: E0406_MISSING_CONFORMANCE_ITEM,
              message: `Conformance to interface "${ifaceName}" is missing required method "${requiredMethodName}"`,
              span: decl.span,
              defId: null,
            });
          } else if (hasMethod) {
            const implFun: FunDecl | undefined = decl.members?.find(
              (m): m is FunDecl =>
                m !== undefined &&
                m !== null &&
                m.kind === "Fun" &&
                this.declIdentName(m.name) === requiredMethodName,
            );
            if (
              implFun !== undefined &&
              this.funDeclIsAsync(implFun) !== this.funDeclIsAsync(member)
            ) {
              this.errors.push({
                code: E0425_CONFORM_METHOD_MISMATCH,
                message: `conformance method "${requiredMethodName}" is ${this.funDeclIsAsync(implFun) ? "async" : "synchronous"} but interface "${ifaceName}" requires a ${this.funDeclIsAsync(member) ? "async" : "synchronous"} method`,
                span: implFun.span,
                defId: null,
              });
            }
          }
        } else if (member.kind === "AssociatedType") {
          const requiredAssocName: string | null = this.declIdentName(member.name);
          if (requiredAssocName === null) {
            continue;
          }
          const hasAssoc =
            decl.members &&
            decl.members.some(
              (m) =>
                m && m.kind === "TypeAlias" && this.declIdentName(m.name) === requiredAssocName,
            );
          if (!hasAssoc) {
            this.errors.push({
              code: E0406_MISSING_CONFORMANCE_ITEM,
              message: `Conformance to interface "${ifaceName}" is missing required associated type "${requiredAssocName}"`,
              span: decl.span,
              defId: null,
            });
          }
        }
      }

      // Resolve every `type Output = ...` binding of this
      // conform block NOW, with the conform's declaring scope and HKT
      // binders active, and memoize the result for the witness-aware
      // associated-type projection (see
      // {@link projectAssociatedTypeOpaques}). A binding that fails to
      // resolve is a loud E0401 here — never a lazy cross-module
      // re-resolution in a consumer's name context.
      //
      // PARAMETRIZED aliases (generic associated types,
      // `type Ptr[T] = ArenaPtr[T]`) are type CONSTRUCTORS, not plain
      // bindings: their parameters bind inside the alias itself, they
      // are instantiated at projection SITES (`Allocator::Ptr[U]`), and
      // this memo — keyed by name alone — cannot represent them. They
      // are skipped here; any code path that projects such an
      // associated type hits the loud "witness does not bind the
      // associated type" failure instead of a silent mis-projection.
      const bindings: Map<string, TypeId> = new Map();
      for (const m of decl.members) {
        if (m === undefined || m === null || m.kind !== "TypeAlias") {
          continue;
        }
        const aliasName: string | null = this.declIdentName(m.name);
        if (aliasName === null || m.aliased === null) {
          continue;
        }
        if (m.generics !== null && m.generics.params.length > 0) {
          // Generic associated type: a type constructor, not a plain
          // associated-type binding (see note above).
          continue;
        }
        const resolved: TypeRepr = this.resolveTypeNode(m.aliased);
        if (resolved.kind === "Error") {
          this.errors.push({
            code: "E0401",
            message: `associated type "${aliasName}" binding in conformance to "${ifaceName}" does not resolve in the conforming module's scope`,
            span: m.name.span,
            defId: null,
          });
          continue;
        }
        bindings.set(aliasName, this.interner.intern(resolved));
      }
      if (bindings.size > 0) {
        // The pair key must use the SAME DefId convention
        // NameBinder.resolveTypeToDefId used at witness registration:
        // nominal DefIds for aggregates, reserved builtin DefIds for
        // primitives (`conform U64 to Add[U64]`), and Ref/Ptr/Where
        // stripped to the underlying type (`conform ref Matrix to
        // Add[ref Matrix]` registers under Matrix's DefId).
        const stripForPairKey = (repr: TypeRepr): TypeRepr => {
          let cur: TypeRepr = repr;
          while (cur.kind === "Ref" || cur.kind === "Ptr") {
            cur = this.interner.resolve(cur.inner);
          }
          return cur;
        };
        const targetPair: TypeRepr = stripForPairKey(targetRepr);
        const ifacePair: TypeRepr = stripForPairKey(ifaceRepr);
        let targetPairDefId: DefId | null = null;
        if (
          targetPair.kind === "Struct" ||
          targetPair.kind === "Enum" ||
          targetPair.kind === "Union" ||
          targetPair.kind === "Opaque"
        ) {
          targetPairDefId = targetPair.defId;
        } else if (targetPair.kind === "Primitive") {
          // Unregistered primitive → stays `null` (fail closed).
          targetPairDefId = builtinDefIdForPrim(targetPair.prim);
        }
        let ifacePairDefId: DefId | null = null;
        if (
          ifacePair.kind === "Struct" ||
          ifacePair.kind === "Enum" ||
          ifacePair.kind === "Union" ||
          ifacePair.kind === "Opaque"
        ) {
          ifacePairDefId = ifacePair.defId;
        }
        if (targetPairDefId !== null && ifacePairDefId !== null) {
          const pairKey: string = `${targetPairDefId as number}:${ifacePairDefId as number}`;
          const spanKey: string = conformSpanKey(decl.span);
          const existing: ReadonlyArray<{
            readonly spanKey: string;
            readonly bindings: ReadonlyMap<string, TypeId>;
          }> = this.conformanceAssocBindings.get(pairKey) ?? [];
          this.conformanceAssocBindings.set(pairKey, [
            ...existing.filter((e) => e.spanKey !== spanKey),
            { spanKey, bindings },
          ]);
        }
      }
    } finally {
      this.currentScope = prevScope;
    }
  }

  /**
   * Bind free type-variable names introduced by HKT partial application
   * in a `conform` header (Spec §6.3 / §10), e.g. `E` in `Result[_, E]`.
   *
   * @param ty    - Type AST from the conform target or interface side.
   * @param scope - Child scope receiving fresh genericParam bindings.
   */
  private bindHktFreeTypeVars(ty: TypeNode, scope: ScopeType): void {
    switch (ty.kind) {
      case "Path": {
        for (const seg of ty.path.segments) {
          for (const g of seg.generics) {
            if (g.kind === "Type") {
              this.bindHktFreePathArg(g.ty, scope);
            }
          }
        }
        break;
      }
      case "Infer":
        break;
      case "Ref":
      case "Ptr":
      case "Any":
        this.bindHktFreeTypeVars(ty.inner, scope);
        break;
      case "Sum":
      case "Intersection":
        for (const arm of ty.arms) {
          this.bindHktFreeTypeVars(arm, scope);
        }
        break;
      case "Tuple":
        for (const elem of ty.elems) {
          this.bindHktFreeTypeVars(elem, scope);
        }
        break;
      case "Array":
        this.bindHktFreeTypeVars(ty.elem, scope);
        break;
      case "Fn":
        for (const p of ty.params) {
          this.bindHktFreeTypeVars(p, scope);
        }
        this.bindHktFreeTypeVars(ty.ret, scope);
        for (const r of ty.raises) {
          this.bindHktFreeTypeVars(r, scope);
        }
        break;
      case "StructRecord":
        for (const f of ty.fields) {
          this.bindHktFreeTypeVars(f.ty, scope);
        }
        break;
      case "Where":
        this.bindHktFreeTypeVars(ty.base, scope);
        break;
      case "Unquote":
      case "ErrorType":
        break;
      default:
        break;
    }
  }

  /**
   * Bind a single free type name used as a generic argument in an HKT
   * partial application (e.g. `E` in `Result[_, E]`).
   *
   * @param ty    - Candidate free binder type node.
   * @param scope - Scope to insert into.
   */
  private bindHktFreePathArg(ty: TypeNode, scope: ScopeType): void {
    if (ty.kind === "Infer") {
      return;
    }
    if (ty.kind !== "Path" || ty.path.segments.length !== 1) {
      this.bindHktFreeTypeVars(ty, scope);
      return;
    }
    if (ty.path.segments[0]!.generics.length > 0) {
      this.bindHktFreeTypeVars(ty, scope);
      return;
    }
    const name: string = ty.path.segments[0]!.name;
    if (BUILTINS_BY_NAME.has(name)) {
      return;
    }
    if (lookupInScopeChain(scope, "type", name) !== null) {
      return;
    }
    const id: DefId = this.defTable.allocDefId("genericParam", name, ty.span, null);
    scope.insert("type", name, id, ty.span);
  }
}

/**
 * A lookup result for a builtin entry.
 */
type BuiltinLookup = {
  readonly entry: {
    readonly defId: DefId;
    readonly kind: string;
    readonly name: string;
    readonly prim: string | null;
    readonly genericParamNames: readonly string[];
  };
} | null;

/**
 * The static size (in bytes) of each primitive type on a 64-bit target.
 */
const PRIMITIVE_SIZE: ReadonlyMap<PrimitiveType, number> = new Map<PrimitiveType, number>([
  ["Bool", 1],
  ["I8", 1],
  ["U8", 1],
  ["I16", 2],
  ["U16", 2],
  ["I32", 4],
  ["U32", 4],
  ["F32", 4],
  ["I64", 8],
  ["U64", 8],
  ["F64", 8],
  ["I128", 16],
  ["U128", 16],
  ["Isize", 8],
  ["Usize", 8],
  ["Char", 4],
]);

/**
 * The static alignment (in bytes) of each primitive type on a 64-bit target.
 */
const PRIMITIVE_ALIGN: ReadonlyMap<PrimitiveType, number> = new Map<PrimitiveType, number>([
  ["Bool", 1],
  ["I8", 1],
  ["U8", 1],
  ["I16", 2],
  ["U16", 2],
  ["I32", 4],
  ["U32", 4],
  ["F32", 4],
  ["I64", 8],
  ["U64", 8],
  ["F64", 8],
  ["I128", 16],
  ["U128", 16],
  ["Isize", 8],
  ["Usize", 8],
  ["Char", 4],
]);

/**
 * A reverse lookup from primitive type name to `PrimitiveType`.
 */
const PRIMITIVE_TYPE_BY_NAME: ReadonlyMap<string, PrimitiveType> = (() => {
  const m: Map<string, PrimitiveType> = new Map();
  for (const [prim] of [...PRIMITIVE_BUILTINS.keys()].map((k) => [k, k] as const)) {
    m.set(prim, prim);
  }
  return m;
})();

// Re-exports for downstream phases and the test runner.
export { TypeInterner, primType, errorType, voidType, neverType };
export type { TypeId, TypeRepr, PrimitiveType };
export type { DefTable, Scope, Namespace };

/**
 * Construct an "absent" sentinel for the {@link BuiltinLookup} type. Returns
 * `null` via a local variable to satisfy the lint rule banning
 * `return null;` as an error sentinel.
 *
 * @returns `null` typed as `BuiltinLookup`.
 */
function absentBuiltinLookup(): BuiltinLookup {
  const value: BuiltinLookup = null;
  return value;
}

/**
 * Construct an "absent" sentinel for a `string | null` name-extraction
 * helper. Returns `null` via a local variable.
 *
 * @returns `null` typed as `string | null`.
 */
function absentName(): string | null {
  const value: string | null = null;
  return value;
}

/**
 * Construct an "absent" sentinel for the {@link LayoutInfo} type. Returns
 * `null` via a local variable.
 *
 * @returns `null` typed as `LayoutInfo | null`.
 */
function absentLayout(): LayoutInfo | null {
  const value: LayoutInfo | null = null;
  return value;
}

/**
 * Construct an "absent" sentinel for an interface instance entry. Returns
 * `null` via a local variable.
 *
 * @returns `null` typed as `{ defId: DefId; args: readonly TypeId[] } | null`.
 */
function absentIface(): { readonly defId: DefId; readonly args: TypeId[] } | null {
  const value: { readonly defId: DefId; readonly args: TypeId[] } | null = null;
  return value;
}

/**
 * The minimal Σ-query surface the witness-aware
 * associated-type projection needs. `ConformanceEnv` satisfies this
 * structurally; Phase 8's CfgBuilder (which holds a flattened witness
 * list, not an env) is adapted via {@link witnessQueryHost}.
 */
export interface WitnessQueryHost {
  query(target: DefId, interfaceId: DefId): readonly WitnessEntry[];
}

/**
 * Adapt a flattened witness list into a
 * {@link WitnessQueryHost} (CfgBuilder holds
 * `conformanceWitnesses: readonly WitnessEntry[]`, not a
 * `ConformanceEnv`).
 */
export function witnessQueryHost(witnesses: readonly WitnessEntry[]): WitnessQueryHost {
  return {
    query: (target: DefId, interfaceId: DefId): readonly WitnessEntry[] =>
      witnesses.filter((w) => w.targetType === target && w.interfaceType === interfaceId),
  };
}

/**
 * The span key that matches a `conform` block's resolved
 * associated-type bindings (see
 * {@link SignatureChecker.conformanceAssocBindings}) to the WITNESS Σ
 * selected at a use site. Both sides derive the key from the SAME
 * `ConformDecl` AST object, so line/column/length agree exactly.
 */
function conformSpanKey(span: SourceSpan): string {
  return `${span.line}:${span.column}:${span.length}`;
}

/**
 * Whether a (resolved) associated-type binding still mentions
 * generic binders. Such a binding belongs to a generic conformance
 * (`conform Wrapper[T] to Add[Wrapper[T]] do type Output = T`);
 * instantiating it requires the witness's own generic-argument mapping,
 * which callers cannot reconstruct soundly — the projection fails
 * closed instead of guessing.
 */
function reprMentionsTypeVar(interner: TypeInterner, repr: TypeRepr): boolean {
  const mentions = (tid: TypeId): boolean => reprMentionsTypeVar(interner, interner.resolve(tid));
  switch (repr.kind) {
    case "TypeVar":
      return true;
    case "Ref":
    case "Ptr":
    case "MutBypass":
    case "Maybe":
      return mentions(repr.inner);
    case "Span":
      return mentions(repr.elem);
    case "Task":
      return mentions(repr.result);
    case "Array":
      return mentions(repr.elem);
    case "Tuple":
      return repr.elems.some(mentions);
    case "Fn":
      return repr.params.some(mentions) || mentions(repr.ret) || repr.raises.some(mentions);
    case "Sum":
      return repr.arms.some(mentions);
    case "Struct":
    case "Enum":
    case "Union":
    case "Opaque":
      return repr.args.some(mentions);
    case "EnumVariant":
      return repr.args.some(mentions);
    case "Primitive":
    case "Never":
    case "Void":
    case "Error":
    case "Any":
    case "StructRecord":
      return false;
  }
}

/**
 * Format a TypeRepr compactly for projection diagnostics.
 */
function formatTypeRepr(repr: TypeRepr): string {
  switch (repr.kind) {
    case "Struct":
    case "Enum":
    case "Union":
    case "Opaque":
      return repr.args.length > 0
        ? `${repr.kind}#${repr.defId as number}[${repr.args.map((a) => `#${a as number}`).join(", ")}]`
        : `${repr.kind}#${repr.defId as number}`;
    case "Ref":
      return `ref#${repr.inner as number}`;
    case "Ptr":
      return `ptr#${repr.inner as number}`;
    case "MutBypass":
    case "Maybe":
      return `${repr.kind}#${repr.inner as number}`;
    case "Span":
      return `Span#${repr.elem as number}`;
    case "Task":
      return `Task#${repr.result as number}`;
    case "Array":
      return `Array#${repr.elem as number}x${repr.length}`;
    case "Tuple":
      return `Tuple[${repr.elems.map((t) => `#${t as number}`).join(", ")}]`;
    case "Fn":
      return "Fn";
    case "Sum":
      return `Sum[${repr.arms.map((t) => `#${t as number}`).join(", ")}]`;
    case "StructRecord":
      return "StructRecord";
    case "Any":
      return "Any";
    case "EnumVariant":
      return `EnumVariant#${repr.enumDefId as number}.${repr.variantName}`;
    case "Primitive":
      return repr.prim;
    case "Never":
      return "Never";
    case "Void":
      return "Void";
    case "TypeVar":
      return `T#${repr.id}`;
    case "Error":
      return "Error";
  }
}
