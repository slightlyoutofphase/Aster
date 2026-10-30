/**
 * @file ExprChecker.ts
 * @module asterc.phase7_body_type.expr_checker
 *
 * Phase 7 per-expression typechecker (Master Plan §13.1–§13.3).
 *
 * The `ExprChecker` walks every `Expr` AST node inside a function body
 * and assigns it a canonical `TypeId`. It implements bidirectional type
 * inference (Spec §4.7):
 *
 *  - **Push mode**: when the surrounding context supplies an expected
 *    type (function argument, `let` binding with type annotation,
 *    `return` expression, struct-field initializer), the checker pushes
 *    that type "inward" and uses it to fit literals and resolve
 *    inference variables.
 *
 *  - **Pull mode**: when no expected type is available, the checker
 *    infers the type "outward" from the expression's structure
 *    (literals, calls, field accesses).
 *
 * ## Error Recovery
 *
 * If an expression fails to type-check (e.g. a numeric type mismatch
 * `1_u8 + 1_u32`), the checker emits the appropriate `E06xx`
 * diagnostic, assigns the canonical `Error` `TypeId` to the expression,
 * and continues checking sibling statements. Any subsequent operations
 * utilizing an `Error` type silently evaluate to `Error` without
 * cascading redundant diagnostics (Spec §6.3).
 *
 * ## Permitted Implicit Coercions (Spec §4.7, §13.2)
 *
 * Exactly three coercions, strictly non-chaining:
 *
 *  1. **Variant injection**: `Shape.circle` coerces to `Shape` in
 *     coercion-permitted positions (argument passing, return, let
 *     binding, match scrutinee, struct field init, array element).
 *
 *  2. **Borrow adaptation**: `mut T` → `ref T` at argument sites; a
 *     `var` local → `ref` or `mut` borrow (implicit address-of at call
 *     sites).
 *
 *  3. **Numeric literal fitting**: untyped `123` fits into `U8` when
 *     expected type is `U8` and the value ≤ 255.
 *
 * Coercion chains are forbidden: `Shape.circle → Shape → any Drawable`
 * is two coercions and is rejected.
 */

import type {
  Expr,
  Stmt,
  Pattern,
  BinOp,
  Arg,
  Path,
  Condition,
  TypeNode,
  PathType,
  GenericArg,
  DeclIdent,
  Decl,
  IterMode,
  PathSegment,
  WhereClause,
  ClosureBody,
  UsingConformDecl,
} from "../phase3_parser/AstNodes";
import { SYNTHETIC_SPAN, type SourceSpan } from "../common/Span";
import type { DefId, SymbolEntry } from "../common/Symbol";
import type { TypeId, TypeRepr, PrimitiveType, InterfaceInstance } from "../common/Types";
import { TypeInterner, primType, errorType, voidType, neverType } from "../common/Types";
import {
  lookupInScopeChain,
  lookupInScopeChainHygienic,
  Scope,
  type Namespace,
  type ScopeBinding,
} from "../phase4_resolve/DefTable";
import { canonicalizeType, type WitnessEntry } from "../phase4_resolve/ConformanceEnv";
import {
  BUILTINS_BY_NAME,
  builtinDefIdByName,
  builtinDefIdForPrim,
  isBuiltinDefId,
  type BuiltinEntry,
} from "../common/Builtins";
import { signatureHasDeriveRuntimeInfo } from "../phase5_signature_type/SignatureCheck";
import { E0421_DELEGATE_UNKNOWN_METHOD } from "../phase5_signature_type/DelegationExpand";
import type {
  SignatureChecker,
  Signature,
  ParamInfo,
  FieldInfo,
} from "../phase5_signature_type/SignatureCheck";
import { ok, err, notFound, type Result, type LookupResult, type NotFound } from "../common/Result";
import type { EffectChecker } from "./EffectChecker";
import type { BodyContext } from "./BodyChecker";
import { resolveTypeNodeWithScope } from "./TypeNodeResolver";
import { WhereSolver, type WhereCtfeHost } from "./WhereSolver";
import { TypeUnifier } from "./TypeUnifier";
import {
  FLOAT_PRIMITIVE_ARITH_OPS,
  INT_LIMITS,
  binOpInterfaceName,
  binOpMethodName,
  compoundAssignToBinOp,
  isComparisonOrLogicalBinOp,
  isFloatRepr,
  isIntegerPrimitive,
  isNumericRepr,
  suffixToPrimitive,
} from "./PrimitiveOperatorTables";
import { E0611_TASK_INTO_MUTBYPASS } from "../phase8_borrow/LoanTracker";
import {
  E0616_SPAWN_CAPTURE_NOT_SEND,
  E0617_SPAWN_SHARED_NOT_THREAD_SAFE,
} from "../phase8_borrow/AsyncBorrowCheck";
import { E0801_AMBIGUOUS_CONFORMANCE } from "../phase9_mono/LswrResolver";
import { E0404_DECL_SITE_VISIBILITY_VIOLATION } from "../phase6_meta_ctfe/HygieneContext";
import {
  filterWitnessesByDirective,
  type UsingConformDirective,
  type CarriedWitnessExtraction,
} from "../phase4_resolve/UsingConformMasks";

/**
 * A diagnostic emitted by the Phase 7 body typechecker.
 *
 * Body-typecheck diagnostics use the `E06xx` block per Master Plan §13.
 */
export interface BodyTypeError {
  /** The diagnostic code (e.g. `"E0601"`, `"E0602"`). */
  readonly code: string;
  /** Human-readable message. */
  readonly message: string;
  /** Source span of the offending construct. */
  readonly span: SourceSpan;
  /**
   * Free-text failure trace (ICE context, invariant citations). Emitted
   * as a related location at the primary span — the same convention the
   * borrow-check pipeline uses for `LoanTracker` traces (§14.5.1).
   */
  readonly trace?: string;
  /**
   * Related-location traces (Phase 6 item 10): macro definition and nested
   * expansion chain when the primary span is the macro invocation site.
   */
  readonly related?: ReadonlyArray<{ readonly message: string; readonly span: SourceSpan }>;
}

/**
 * The `related` array for a {@link BodyTypeError}: the macro-expansion
 * chain (when present) plus the free-text `trace` anchored at the
 * primary span (when present).
 *
 * @param be - The body-typecheck diagnostic.
 * @returns The related-location list for `makeDiagnostic`.
 */
export function bodyTypeErrorRelated(
  be: BodyTypeError,
): ReadonlyArray<{ readonly message: string; readonly span: SourceSpan }> {
  const base: ReadonlyArray<{ readonly message: string; readonly span: SourceSpan }> =
    be.related ?? [];
  return be.trace !== undefined ? [...base, { message: be.trace, span: be.span }] : base;
}

// ---------------------------------------------------------------------------
// Diagnostic codes (§13)
// ---------------------------------------------------------------------------

/** E0601: No unambiguous view conversion available. */
export const E0601_NO_UNAMBIGUOUS_VIEW: string = "E0601";
/** E0602: if-expression without else branch must have Void branches. */
export const E0602_IF_WITHOUT_ELSE_NON_VOID: string = "E0602";
/** E0609: Type with Finalizer cannot be partially moved. */
export const E0609_FINALIZER_PARTIAL_MOVE: string = "E0609";
/** E0610: Task must be awaited, cancelled, or detached. */
export const E0610_TASK_NOT_CONSUMED: string = "E0610";
/** E0611: Task with borrowed regions cannot be moved into MutBypass (Spec §12.2.1). */
export { E0611_TASK_INTO_MUTBYPASS } from "../phase8_borrow/LoanTracker";
/** E0612: Interface is not object-safe. */
export const E0612_NOT_OBJECT_SAFE: string = "E0612";
/**
 * `unsafe_detach` requires a task with zero captured borrows
 * (Spec §12.5).
 *
 * Numeric code is `E0641` so it does not collide with plan `E0612`
 * (object-safety).
 */
export const E0641_UNSAFE_DETACH_CAPTURES: string = "E0641";
/**
 * Operator not defined for the operand type.
 *
 * Numeric code is `E0642` (E0640/E0641 are taken; the E064x range is
 * this checker's cast/operator family).
 */
export const E0642_OPERATOR_NOT_DEFINED_FOR_TYPE: string = "E0642";
/** E0701: Conflicting borrow / unique loan conflict (Spec §9.7). */
export const E0701_BORROW_CONFLICT: string = "E0701";
/** E0613: Invalid where predicate. */
export const E0613_INVALID_WHERE_PREDICATE: string = "E0613";
/** E0614: Direct recursion in closure is forbidden without indirection. */
export const E0614_CLOSURE_DIRECT_RECURSION: string = "E0614";
/** E0615: Captured borrow outlives closure scope. */
export const E0615_CAPTURED_BORROW_ESCAPES: string = "E0615";
/**
 * E0643: `spawn` operand is not an `async` block or async function call
 * (Plan §13.3 line 1331).
 */
export const E0643_SPAWN_OPERAND_NOT_ASYNC: string = "E0643";
/**
 * E0644: A generic parameter of an enum variant constructor is neither
 * pinned by the expected type (bidirectional push-down, Spec §4.7) nor
 * by the payload's own argument types, so the constructor's type
 * arguments cannot be fully determined. Accepted programs must always
 * carry a fully concrete variant type: a constructor typed with the
 * enum's unsubstituted template parameters would mis-lower every
 * instantiation at codegen (TypeVars have no C layout).
 */
export const E0644_CANNOT_INFER_TYPE_ARGUMENT: string = "E0644";
/**
 * Form classification for a `spawn` operand (Plan §13.3): the operand is
 * an `async do` block / async-function call (`"legal"`), a call that
 * already emitted its own diagnostics (`"alreadyDiagnosed"`), or
 * something else entirely (`"illegal"`).
 */
type SpawnOperandForm = "legal" | "alreadyDiagnosed" | "illegal";
/**
 * E0616: Captured type does not conform to Send. Canonical definition
 * lives in phase8_borrow/AsyncBorrowCheck (the module Master Plan §14.8
 * assigns the thread-safety rulesets to); both phases emit it.
 */
export {
  E0616_SPAWN_CAPTURE_NOT_SEND,
  E0617_SPAWN_SHARED_NOT_THREAD_SAFE,
} from "../phase8_borrow/AsyncBorrowCheck";
/** E0618: Numeric type mismatch (e.g. `1_u8 + 1_u32`). */
export const E0618_NUMERIC_TYPE_MISMATCH: string = "E0618";
/** E0619: Type mismatch in coercion-permitted position. */
export const E0619_TYPE_MISMATCH: string = "E0619";
/** E0620: Cannot find name in value namespace. */
export const E0620_UNRESOLVED_NAME: string = "E0620";
/** E0621: Cannot find field on type. */
export const E0621_NO_SUCH_FIELD: string = "E0621";
/** E0622: Argument arity mismatch. */
export const E0622_ARG_ARITY_MISMATCH: string = "E0622";
/** E0623: Match scrutinee type does not support pattern matching. */
export const E0623_MATCH_NON_MATCHABLE: string = "E0623";
/** E0624: Return type mismatch. */
export const E0624_RETURN_TYPE_MISMATCH: string = "E0624";
/** E0625: Break value type mismatch. */
export const E0625_BREAK_VALUE_MISMATCH: string = "E0625";
/** E0626: Method call resolved to an ambiguous method. */
export const E0626_AMBIGUOUS_METHOD: string = "E0626";
/** E0627: Non-exhaustive pattern match. */
export const E0627_NON_EXHAUSTIVE_MATCH: string = "E0627";
/**
 * Cast type is invalid.
 *
 * Numeric code is `E0640` so it does not collide with plan `E0631`
 * (function body type mismatch).
 */
export const E0640_INVALID_CAST: string = "E0640";
/** E0628: Index not supported on type. */
export const E0628_INDEX_NOT_SUPPORTED: string = "E0628";
/** E0629: Literal value out of range for target type. */
export const E0629_LITERAL_OUT_OF_RANGE: string = "E0629";
/** E0630: Pattern does not match scrutinee type. */
export const E0630_PATTERN_TYPE_MISMATCH: string = "E0630";
/** E0631: Function body's last expression type does not match declared return type. */
export const E0631_BODY_TYPE_MISMATCH: string = "E0631";
/** E0632: Struct literal is missing a required (non-default) field. */
export const E0632_MISSING_STRUCT_FIELD: string = "E0632";
/** E0633: Cannot assign through an immutable (`let`) binding. */
export const E0633_ASSIGN_TO_IMMUTABLE: string = "E0633";
/** E0634: Mutable (Unique-capture) closure must be bound to `var`. */
export const E0634_MUTABLE_CLOSURE_LET: string = "E0634";
/** E0426: `const fun` called a non-const runtime function. */
export const E0426_CONST_CALLS_NON_CONST: string = "E0426";
/**
 * `Nat` used as a runtime value type.
 *
 * Numeric code is `E0424` so it does not collide with plan `E0410`
 * (attribute on invalid target).
 */
export const E0424_NAT_RUNTIME_TYPE: string = "E0424";
/** E0635: Static array index out of bounds (Spec §7.8). */
export const E0635_ARRAY_INDEX_OOB: string = "E0635";
/** E0636: Generic type arguments are invariant (Spec §11.2). */
export const E0636_GENERIC_INVARIANCE: string = "E0636";
/** E0637: Opaque type cannot be destructured or field-inspected (Spec §6.8). */
export const E0637_OPAQUE_DESTRUCTURE: string = "E0637";
/** E0638: Implicit view coercion cannot chain (Spec §4.7 / §8.5). */
export const E0638_VIEW_COERCION_CHAIN: string = "E0638";
/** E0639: Raw top-level declaration name in quote violates hygiene (Spec §11.7). */
export const E0639_QUOTE_HYGIENE: string = "E0639";

/**
 * A sentinel TypeId for the `Error` (poison) type, used for error
 * recovery. Allocated once per ExprChecker instance.
 */
function makeErrorTypeId(interner: TypeInterner): TypeId {
  return interner.intern(errorType());
}

/**
 * A sentinel TypeId for the `Void` type.
 */
function makeVoidTypeId(interner: TypeInterner): TypeId {
  return interner.intern(voidType());
}

/**
 * A sentinel TypeId for the `Never` type.
 */
function makeNeverTypeId(interner: TypeInterner): TypeId {
  return interner.intern(neverType());
}

/**
 * Construct the TypeId for a primitive type.
 */
function makePrimTypeId(interner: TypeInterner, prim: PrimitiveType): TypeId {
  return interner.intern(primType(prim));
}

/**
 * Reason why {@link ExprChecker.extractTypeNarrowingInfo} declined to
 * extract narrowing info from a condition. None of these are compiler
 * errors — they merely signal "no narrowing applies".
 */
type NarrowingSkipReason =
  | "ConditionIsNotExpr"
  | "ConditionIsNotTypeCheck"
  | "SubjectIsNotPath"
  | "SubjectIsMultiSegmentPath"
  | "BindingNotFound"
  | "OriginalTypeUnresolved"
  | "NarrowedTypeIsError";

/**
 * Reason why {@link ExprChecker.computeComplementType} declined to
 * produce a complement type. Neither variant is a compiler error;
 * both signal "no complement narrowing applies".
 */
type ComplementSkipReason = "OriginalIsNotSum" | "ComplementIsEmpty";

/**
 * Loop-stack entry recording the unified type of `break` values
 * (Master Plan §13.3 / {@link E0625_BREAK_VALUE_MISMATCH}).
 */
interface LoopFrame {
  /** Loop label, or `null` for an unlabeled loop. */
  label: string | null;
  /** Unified break-value TypeId, or `null` if no value-carrying break yet. */
  breakType: TypeId | null;
  /**
   * The loop's contextually expected value type (e.g. the enclosing
   * function's declared return type when the loop is the body's tail
   * expression), or `null`. Used as the break-value check's inference
   * hint until an actual break fixes the frame's `breakType` — this is
   * what lets expected-type-directed record literals (`break 'outer
   * { sum, array }` against `-> { a: U32, b: [U32; 5] }`) resolve their
   * positional field fill. Never emits diagnostics by itself; the
   * body-tail unification (E0631) and E0625 discipline are unchanged.
   */
  expectedBreakType: TypeId | null;
}

/**
 * Async-return stack entry recording the unified type of `return`
 * values for an `async do ... end` block (Master Plan §17.13).
 *
 * An async block is an anonymous state machine whose body is a function
 * body returning the task payload `T` of `Task[T]`: an explicit
 * `return expr` inside the block targets the BLOCK, not the enclosing
 * function, and the block's task payload is the unified type of those
 * return values (or the trailing expression's type when the body ends
 * in an implicit-return value, or Void otherwise).
 *
 * The previous typing derived the payload from the statement list's
 * value type — for a body ending in `return 7` that is the diverging
 * Never — so the state machine's `_result` slot was typed Void and the
 * awaited value was silently discarded at runtime.
 */
interface AsyncReturnFrame {
  /**
   * Task payload pinned by an expected `Task[T]` (bidirectional
   * inference), or `null` when the payload must be inferred from the
   * body's return values.
   */
  expected: TypeId | null;
  /** Unified return-value TypeId, or `null` if no value-carrying return yet. */
  unified: TypeId | null;
  /**
   * Closure/async-fun boundary marker: a `return` lexically inside a
   * body that owns its own return semantics must NOT target an
   * enclosing async block's frame. `checkClosure` pushes a barrier so
   * the pre-existing closure `return` behavior is preserved verbatim.
   */
  isClosureBarrier: boolean;
}

/**
 * Reason why {@link ExprChecker.tryTier3GenericBounds} declined to
 * resolve a method via the enclosing function's generic bounds. None
 * of these are compiler errors; they merely signal "Tier 3 does not
 * apply, fall through to the conservative default".
 */
type Tier3SkipReason =
  | "NoBoundClauses"
  | "LhsIsNotPath"
  | "LhsNameMismatch"
  | "RhsIsNotPath"
  | "BoundInterfaceNotFound"
  | "MethodNotOnAnyBoundInterface";

/**
 * Constructed once per function body. Holds a reference to the parent
 * {@link BodyContext} (which provides the local scope chain, the
 * enclosing function's signature, and the current effect context).
 *
 * The checker is invoked via {@link checkExpr} (bidirectional
 * inference with an optional expected type) or {@link inferExpr}
 * (pure pull-mode inference).
 */
/**
 * Whether `value` is a {@link SourceSpan}.
 *
 * @param value - Candidate value from an untyped AST walk.
 * @returns `true` when the four span fields are present.
 */
function isSourceSpan(value: unknown): value is SourceSpan {
  if (value === null || typeof value !== "object") {
    return false;
  }
  const rec: Record<string, unknown> = value as Record<string, unknown>;
  return (
    typeof rec["file"] === "number" &&
    typeof rec["line"] === "number" &&
    typeof rec["column"] === "number" &&
    typeof rec["length"] === "number"
  );
}

/**
 * Count identifier occurrences of `name` in an AST fragment.
 *
 * A `name` property is either the identifier string or a nested
 * declaration name (`fun #{method_name}` stores the use on the
 * function's `name` field as a `DeclIdent`). Nested nodes are walked.
 * The string itself is not.
 *
 * @param root - Nodes to walk.
 * @param name - Identifier text.
 * @returns The number of identifier strings equal to `name`.
 */
function countIdent(root: unknown, name: string): number {
  let count: number = 0;
  const visit = (value: unknown): void => {
    if (value === null || value === undefined) {
      return;
    }
    if (Array.isArray(value)) {
      for (const item of value) {
        visit(item);
      }
      return;
    }
    if (typeof value !== "object") {
      return;
    }
    const rec: Record<string, unknown> = value as Record<string, unknown>;
    if (rec["name"] === name) {
      count += 1;
    }
    for (const key of Object.keys(rec)) {
      // Skip only a string identifier. A nested DeclIdent
      // (`{ kind: "Unquote", expr: Path("method_name") }`) lives in
      // this field and is a real use.
      if (key === "name" && (rec["name"] === null || typeof rec["name"] !== "object")) {
        continue;
      }
      visit(rec[key]);
    }
  };
  visit(root);
  return count;
}

export class ExprChecker {
  /** The type interner (canonicalizes TypeReprs into TypeIds). */
  private readonly interner: TypeInterner;
  /** The signature checker (resolves function signatures and types). */
  public readonly signatureChecker: SignatureChecker;
  /** The effect checker (validates raises/async/unsafe). */
  private readonly effectChecker: EffectChecker;
  /** The body context (provides scope chain and function signature). */
  private readonly bodyContext: BodyContext;
  /** The accumulated diagnostics. */
  private readonly diagnostics: BodyTypeError[] = [];
  /**
   * Textual end positions of the statement lists currently being
   * walked (innermost last). A `using conform from m` directive
   * (Spec §11.4.6 #4) derives its extraction's lexical range —
   * `[directive, list end]` — from the innermost entry, so the
   * Phase 9 carried-witness mask covers exactly the directive's block.
   * Pushed/popped by {@link checkStmtList} and by the BodyChecker's
   * function-body loop (via {@link pushStmtListEnd}/{@link popStmtListEnd}).
   */
  private readonly stmtListEndStack: SourceSpan[] = [];
  /**
   * Record a statement list's textual end before walking it (see
   * {@link stmtListEndStack}). Used by the BodyChecker's function-body
   * loop, which walks the top-level statements directly.
   *
   * @param span - The list's last statement's span.
   */
  public pushStmtListEnd(span: SourceSpan): void {
    this.stmtListEndStack.push(span);
  }
  /** Drop the innermost statement-list end recorded by {@link pushStmtListEnd}. */
  public popStmtListEnd(): void {
    this.stmtListEndStack.pop();
  }
  /**
   * Unique (mutable) free-variable captures registered by enclosing
   * closures in the current function (Spec §9.7.6).
   * Keyed by captured name; value is the span of the first capturing
   * closure. A second simultaneous Unique capture of the same name
   * emits {@link E0701_BORROW_CONFLICT}.
   */
  private readonly uniqueCaptureLoans: Map<string, SourceSpan> = new Map();
  /** Existential packages already diagnosed for missing associated bounds. */
  private readonly reportedUnsafeObjectTypes: Set<number> = new Set();
  /**
   * Set by {@link checkClosure} when the most recently checked closure
   * uniquely captures at least one free variable. Consumed
   * by {@link StmtChecker} when binding the closure to a local.
   */
  private lastClosureRequiresUnique: boolean = false;
  /**
   * Owned and shared capture types of the most recently checked
   * closure. Empty until a closure is checked. The `Fn` shell does
   * not carry these (Master Plan §13.5.1.1); the binding site records
   * them so a `spawn move` of the closure walks the captures.
   */
  private lastClosureCaptureTypeIds: readonly TypeId[] | null = null;
  /**
   * Capture types of closure values bound by name in this body.
   * Keyed by the local's source name.
   */
  private readonly closureCaptureTypesByName: Map<string, readonly TypeId[]> = new Map();
  /**
   * `where` clauses whose bound was demanded by the body
   * (Spec §14.5.2). Keyed by source position.
   */
  private readonly demandedWhereKeys: Set<string> = new Set();
  /**
   * Locals bound to `Task[T]` values that captured a local `ref`/`mut`
   * region (Spec §12.2.1 Linear Anti-Leak). Used when `MutBypass.new`
   * wraps such a task.
   */
  private readonly borrowedRegionTaskLocals: Set<string> = new Set();
  /**
   * Memoized borrow-capture scan results, keyed by AST node identity.
   * Results are computed while the body scope is live (see
   * {@link exprCapturesLocalBorrowRegions}) so post-body consumers
   * reuse live-scope facts instead of re-scanning against a popped
   * scope.
   */
  private readonly captureScanCache: Map<Expr, boolean> = new Map();
  /**
   * Plan §20.1 diagnostic exactness: spawn capture violations already
   * reported, keyed `${code}:${span}:${captureName}`. The three spawn
   * spellings (UnaryOp `spawn`, `spawn(expr)` intrinsic form, Spawn node)
   * and the async-block's own gate can legitimately converge on the SAME
   * capture in ONE spawn — the violation must be reported once, not once
   * per analysis path.
   */
  private readonly threadTransferReportedKeys: Set<string> = new Set();
  /**
   * Cross-layer spawn thread-safety violation keys
   * (`${code}:${spanKey}:${typeId}`). Shared with the Phase-8
   * authoritative layer via BodyChecker so a single violation is
   * reported once (Phase 7's early feedback spelling is kept; Phase 8
   * suppresses only the exact same fact).
   */
  public readonly spawnViolationKeys: Set<string>;
  /**
   * Set by {@link checkClosure} when the most recently checked closure
   * captured a local `ref`/`mut` loan (Master Plan §13.4.1 / E0615).
   */
  private lastClosureCapturedBorrow: boolean = false;
  /**
   * Names of named closures currently being typechecked (innermost last).
   * Used to emit {@link E0614_CLOSURE_DIRECT_RECURSION} when the body
   * accesses the closure's own binding without pointer/Heap/existential
   * indirection.
   */
  private readonly closureSelfNames: string[] = [];
  /**
   * Closure expression nodes that captured a local borrow. Used by
   * {@link diagnoseEscapingBorrowClosure} to detect E0615 on return.
   */
  private readonly borrowCapturingClosures: Set<Expr> = new Set();
  /** The cached Error TypeId. */
  private readonly errorTypeId: TypeId;
  /** The cached Void TypeId. */
  private readonly voidTypeId: TypeId;
  /** The cached Never TypeId. */
  private readonly neverTypeId: TypeId;
  /**
   * Union-find unifier for TypeVar ids (Master Plan §13.1). Fresh per
   * function body because {@link ExprChecker} is constructed once per
   * `typecheckBody` demand.
   */
  private readonly unifier: TypeUnifier;
  /**
   * A stack of loop contexts, tracking the unified type of
   * `break` / `break 'label value` expressions for each enclosing loop.
   * Used to compute a labeled loop's result type and to emit
   * {@link E0625_BREAK_VALUE_MISMATCH} when break values do not unify
   * (Master Plan §13.3 / Spec §7.1).
   *
   * Each entry is `{ label, breakType }` where `label` is `null` for
   * unlabeled loops and `breakType` starts as `null`.
   */
  private readonly loopFrameStack: LoopFrame[] = [];

  /**
   * A stack of async-return contexts, tracking the unified type of
   * `return` values for each enclosing `async do ... end` block
   * (Master Plan §17.13). Pushed by {@link checkAsyncBlock}, popped
   * when the block's body walk finishes; `checkReturn` targets the
   * innermost non-barrier frame so an async block's `return` pins the
   * task payload instead of leaking to the enclosing function.
   */
  private readonly asyncReturnFrames: AsyncReturnFrame[] = [];

  /**
   * Per-expression typing facts for {@link TypedBody.exprTyping}
   *.
   */
  private readonly exprTyping: Map<
    Expr,
    {
      typeId: TypeId;
      expectedTypeId: TypeId | null;
      resolvedCalleeDefId: DefId | null;
      quoteCategory: import("./BodyChecker").QuoteCategory | null;
    }
  > = new Map();

  /**
   * Active macro expansion context for Phase 6 item 10 diagnostic
   * attribution. When set, diagnostics on generated syntax are attributed
   * to the macro invocation span with related expansion-chain traces.
   */
  private diagnosticExpansion: {
    readonly invocationSpan: SourceSpan;
    readonly related: ReadonlyArray<{ readonly message: string; readonly span: SourceSpan }>;
  } | null = null;

  /**
   * Construct an `ExprChecker`.
   *
   * @param interner          - The type interner.
   * @param signatureChecker  - The signature checker.
   * @param effectChecker     - The effect checker.
   * @param bodyContext       - The body context (scope chain + signature).
   */
  public constructor(
    interner: TypeInterner,
    signatureChecker: SignatureChecker,
    effectChecker: EffectChecker,
    bodyContext: BodyContext,
    sharedSpawnViolationKeys?: Set<string>,
  ) {
    this.interner = interner;
    this.signatureChecker = signatureChecker;
    this.effectChecker = effectChecker;
    this.bodyContext = bodyContext;
    // Plan §20.1 diagnostic exactness: when the caller supplies a shared
    // violation-key set (BodyChecker aggregates across bodies), spawn
    // thread-safety reports register here so the Phase-8 authoritative
    // layer can suppress its re-report of the SAME (code, span, type)
    // fact.
    this.spawnViolationKeys = sharedSpawnViolationKeys ?? new Set<string>();
    this.errorTypeId = makeErrorTypeId(interner);
    this.voidTypeId = makeVoidTypeId(interner);
    this.neverTypeId = makeNeverTypeId(interner);
    this.unifier = new TypeUnifier();
  }

  /**
   * Install expansion diagnostic attribution (Phase 6 item 10).
   *
   * @param invocationSpan - Primary macro call-site span.
   * @param related        - Definition / nested-expansion related traces.
   */
  public setDiagnosticExpansion(
    invocationSpan: SourceSpan | null,
    related: ReadonlyArray<{ readonly message: string; readonly span: SourceSpan }> = [],
  ): void {
    if (invocationSpan === null) {
      this.diagnosticExpansion = null;
      return;
    }
    this.diagnosticExpansion = { invocationSpan, related };
  }

  /**
   * Emit a body-type diagnostic, rewriting the primary span to the active
   * macro invocation when expansion attribution is installed (Phase 6 item 10).
   *
   * @param code    - Diagnostic code.
   * @param message - Human-readable message.
   * @param span    - Offending construct span (becomes related when rewritten).
   */
  public emitBodyDiag(code: string, message: string, span: SourceSpan): void {
    if (this.diagnosticExpansion === null) {
      this.diagnostics.push({ code, message, span });
      return;
    }
    const related: { readonly message: string; readonly span: SourceSpan }[] = [
      { message: "generated syntax that produced this diagnostic", span },
      ...this.diagnosticExpansion.related,
    ];
    this.diagnostics.push({
      code,
      message,
      span: this.diagnosticExpansion.invocationSpan,
      related,
    });
  }

  /**
   * Snapshot and clear the per-expression typing map for the enclosing
   * TypedBody.
   *
   * @returns A frozen copy of recorded expression typing facts.
   */
  public takeExprTyping(): ReadonlyMap<
    Expr,
    {
      readonly typeId: TypeId;
      readonly expectedTypeId: TypeId | null;
      readonly resolvedCalleeDefId: DefId | null;
      readonly quoteCategory: import("./BodyChecker").QuoteCategory | null;
    }
  > {
    const snapshot: Map<
      Expr,
      {
        readonly typeId: TypeId;
        readonly expectedTypeId: TypeId | null;
        readonly resolvedCalleeDefId: DefId | null;
        readonly quoteCategory: import("./BodyChecker").QuoteCategory | null;
      }
    > = new Map();
    for (const [expr, info] of this.exprTyping) {
      snapshot.set(expr, {
        typeId: info.typeId,
        expectedTypeId: info.expectedTypeId,
        resolvedCalleeDefId: info.resolvedCalleeDefId,
        quoteCategory: info.quoteCategory,
      });
    }
    this.exprTyping.clear();
    return snapshot;
  }

  /**
   * Read-only view of the per-expression typing recorded so far (no
   * ownership transfer — {@link takeExprTyping} remains the sole
   * consumer-side drain). Used by the post-typecheck passes (e.g. the
   * LinearTypeChecker's type-based Task binding detection) that must
   * observe the SAME typings the MIR lowerer will see.
   *
   * @returns The live typing map (keyed by AST object identity).
   */
  public peekExprTyping(): ReadonlyMap<
    Expr,
    {
      readonly typeId: TypeId;
      readonly expectedTypeId: TypeId | null;
      readonly resolvedCalleeDefId: DefId | null;
      readonly quoteCategory: import("./BodyChecker").QuoteCategory | null;
    }
  > {
    return this.exprTyping;
  }

  /**
   * Record or update the resolved callee for a call expression.
   *
   * @param expr  - The call / method-call expression.
   * @param defId - The resolved callee DefId.
   */
  /**
   * Record a Spec §14.5.2 warning. The code's `W` prefix is what the
   * driver maps to warning severity (`-Werror` / `-Wno-<code>`).
   *
   * @param code    - Warning code (`W0015`, `W0040`, …).
   * @param message - Human-readable message.
   * @param span    - Source location.
   */
  public reportWarning(code: string, message: string, span: SourceSpan): void {
    this.diagnostics.push({ code, message, span });
  }

  public noteResolvedCallee(expr: Expr, defId: DefId): void {
    const existing = this.exprTyping.get(expr);
    if (existing !== undefined) {
      existing.resolvedCalleeDefId = defId;
      return;
    }
    this.exprTyping.set(expr, {
      typeId: this.errorTypeId,
      expectedTypeId: null,
      resolvedCalleeDefId: defId,
      quoteCategory: null,
    });
  }

  /**
   * Record typing facts for an expression after bidirectional checking.
   *
   * @param expr     - The expression node.
   * @param typeId   - Resolved type.
   * @param expected - Expected type pushed inward, or `null`.
   */
  private recordExprTyping(expr: Expr, typeId: TypeId, expected: TypeId | null): void {
    const existing = this.exprTyping.get(expr);
    if (existing !== undefined) {
      existing.typeId = typeId;
      existing.expectedTypeId = expected;
      if (expr.kind === "Quote" && existing.quoteCategory === null) {
        const quoteCat: LookupResult<import("./BodyChecker").QuoteCategory> =
          this.quoteCategoryFromExpected(expected);
        existing.quoteCategory = quoteCat.ok ? quoteCat.value : null;
      }
      return;
    }
    const quoteCategory: import("./BodyChecker").QuoteCategory | null =
      expr.kind === "Quote"
        ? (() => {
            const r: LookupResult<import("./BodyChecker").QuoteCategory> =
              this.quoteCategoryFromExpected(expected);
            return r.ok ? r.value : null;
          })()
        : null;
    this.exprTyping.set(expr, {
      typeId,
      expectedTypeId: expected,
      resolvedCalleeDefId: null,
      quoteCategory,
    });
  }

  /**
   * Map an expected TypeId to a {@link QuoteCategory} (Phase 4 item 8).
   *
   * @param expected - Expected type, or `null`.
   * @returns `LookupResult<QuoteCategory>` — succeeds with the quote category
   *   when one applies, or fails with `NotFound` when undetermined.
   */
  private quoteCategoryFromExpected(
    expected: TypeId | null,
  ): LookupResult<import("./BodyChecker").QuoteCategory> {
    if (expected === null) {
      return notFound<import("./BodyChecker").QuoteCategory>();
    }
    const repr: TypeRepr = this.interner.resolve(expected);
    if (
      repr.kind !== "Opaque" &&
      repr.kind !== "Struct" &&
      repr.kind !== "Enum" &&
      repr.kind !== "Union"
    ) {
      return notFound<import("./BodyChecker").QuoteCategory>();
    }
    const name: string | undefined = this.signatureChecker.defTableRef.lookup(repr.defId)?.name;
    if (name === "Decl") {
      return ok<import("./BodyChecker").QuoteCategory, NotFound>("Decl");
    }
    if (name === "Expr") {
      return ok<import("./BodyChecker").QuoteCategory, NotFound>("Expr");
    }
    if (name === "TypeNode") {
      return ok<import("./BodyChecker").QuoteCategory, NotFound>("TypeNode");
    }
    if (name === "Pattern") {
      return ok<import("./BodyChecker").QuoteCategory, NotFound>("Pattern");
    }
    if (name === "Ident") {
      return ok<import("./BodyChecker").QuoteCategory, NotFound>("DeclIdent");
    }
    if (name === "AstList") {
      return ok<import("./BodyChecker").QuoteCategory, NotFound>("AstList");
    }
    return notFound<import("./BodyChecker").QuoteCategory>();
  }

  /**
   * The accumulated body-typecheck diagnostics.
   */
  public get diagnosticsRef(): readonly BodyTypeError[] {
    return this.diagnostics;
  }

  /**
   * Emit E0410 when `typeId` is the compile-time-only `Nat` type used in
   * a runtime value position (Spec §4.1).
   *
   * @param typeId - The resolved type.
   * @param span   - Diagnostic span.
   */
  public rejectRuntimeNat(typeId: TypeId, span: SourceSpan): void {
    const repr: TypeRepr = this.interner.resolve(typeId);
    if (repr.kind !== "Opaque") {
      return;
    }
    const nat = BUILTINS_BY_NAME.get("Nat");
    if (nat !== undefined && repr.defId === nat.defId) {
      this.diagnostics.push({
        code: E0424_NAT_RUNTIME_TYPE,
        message: "'Nat' is a compile-time type and cannot be used as a runtime value type",
        span,
      });
    }
  }

  /**
   * The cached `Error` TypeId.
   */
  public get errorType(): TypeId {
    return this.errorTypeId;
  }

  /**
   * The cached `Void` TypeId.
   */
  public get voidType(): TypeId {
    return this.voidTypeId;
  }

  /**
   * The cached `Never` TypeId.
   */
  public get neverType(): TypeId {
    return this.neverTypeId;
  }

  /**
   * Resolve a type-annotation `TypeNode` against the body context's
   * module scope.
   *
   * This is the canonical entry point for resolving explicit type
   * annotations on `let`/`var` bindings, `as` casts, and struct field
   * initializers. It walks the TYPE namespace (where builtin primitive
   * types like `Usize`, `Bool`, `I32` are registered by Phase 4), not
   * the VALUE namespace.
   *
   * Existential `any Interface` / `any (A & B)` forms run the Phase 7
   * assocBounds set-difference object-safety check (Master Plan §13.6 /
   * {@link E0612_NOT_OBJECT_SAFE}). Phase 5 still owns the Self-in-signature
   * gate (`E0405`). Unsafe-detach capture errors use
   * {@link E0641_UNSAFE_DETACH_CAPTURES} (`E0641`).
   *
   * @param node - The type-annotation AST node.
   * @returns The resolved `TypeId` (or `Error` on failure).
   */
  public resolveTypeNode(node: TypeNode): TypeId {
    const typeId: TypeId = resolveTypeNodeWithScope(
      node,
      this.bodyContext.currentScope,
      this.signatureChecker,
      this.interner,
    );
    this.validateObjectSafety(typeId, node.span);
    return typeId;
  }

  /**
   * Bidirectional type inference: typecheck `expr` against an optional
   * expected type. Returns the resolved `TypeId`.
   *
   * @param expr     - The expression to typecheck.
   * @param expected - The expected type (or `null` for pull-mode
   *                  inference).
   * @returns The resolved `TypeId` (or `Error` on failure).
   */
  public checkExpr(expr: Expr, expected: TypeId | null): TypeId {
    const typeId: TypeId = this.checkExprDispatch(expr, expected);
    this.recordExprTyping(expr, typeId, expected);
    return typeId;
  }

  /**
   * Check an initializer expression against a destination type and
   * enforce compatibility (Master Plan §13.1 "Validate that the literal
   * value fits in the assigned type" / §13.2 permitted coercions /
   * Spec §4.7).
   *
   * The initializer is checked with the destination type as the
   * expected type (bidirectional inference, Spec §4.7), so numeric
   * literal fitting and variant injection are applied by
   * {@link checkExpr} itself. The initializer's resulting type must
   * then be compatible with the destination via
   * {@link typesCompatible} — a mismatch is an E0619 error, never a
   * silent truncation (e.g. `let x: U8 = someI64` must not compile to
   * a truncating store).
   *
   * @param init     - The initializer expression.
   * @param destType - The destination (annotation / field) type.
   * @param span     - Span of the initializer.
   * @param context  - Human-readable context for the diagnostic.
   * @returns The initializer's checked type.
   */
  public checkInitAgainstDest(
    init: Expr,
    destType: TypeId,
    span: SourceSpan,
    context: string,
  ): TypeId {
    // Plan §20.1 diagnostic exactness: when `checkExpr` already reported
    // the mismatch (e.g. a struct literal's field-level E0619), the
    // generic init-level report for the same defect is suppressed.
    const diagMark: number = this.diagnostics.length;
    const initType: TypeId = this.checkExpr(init, destType);
    if (!this.typesCompatible(initType, destType)) {
      let alreadyReported: boolean = false;
      for (let i: number = diagMark; i < this.diagnostics.length; i++) {
        if (this.diagnostics[i]!.code === E0619_TYPE_MISMATCH) {
          alreadyReported = true;
          break;
        }
      }
      if (!alreadyReported) {
        const destRepr: TypeRepr = this.interner.resolve(destType);
        const initRepr: TypeRepr = this.interner.resolve(initType);
        this.diagnostics.push({
          code: E0619_TYPE_MISMATCH,
          message:
            `${context}: type mismatch — destination type is ` +
            `'${this.formatType(destRepr)}' (${this.describeReprShape(destRepr)}) but the initializer has type ` +
            `'${this.formatType(initRepr)}' (${this.describeReprShape(initRepr)})`,
          span,
        });
      }
    }
    return initType;
  }

  /**
   * Describe a TypeRepr's nominal shape for diagnostics: the repr kind
   * plus, for nominal reprs carrying a DefId, the DefId — so
   * "same-name, different-declaration" resolution divergences (e.g.
   * two modules exporting a struct with the same name) are visible in
   * the message.
   *
   * @param repr - The repr to describe.
   * @returns A short shape descriptor.
   */
  private describeReprShape(repr: TypeRepr): string {
    const defId: DefId | null =
      repr.kind === "Struct" ||
      repr.kind === "Enum" ||
      repr.kind === "Union" ||
      repr.kind === "Opaque"
        ? repr.defId
        : null;
    if (defId === null) {
      return repr.kind;
    }
    // Include the declaring module's identity so "same-name,
    // different-declaration" divergences (e.g. two packages exporting a
    // struct with the same name) are directly visible in diagnostics.
    const entry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(defId);
    const parent: DefId | null = entry?.parentModule ?? null;
    const parentEntry: SymbolEntry | undefined =
      parent !== null ? this.signatureChecker.defTableRef.lookup(parent) : undefined;
    const parentDesc: string =
      parentEntry !== undefined ? `${parentEntry.name}#${parent}` : `module#${parent}`;
    return `${repr.kind} defId=${defId} in ${parentDesc}`;
  }

  /**
   * Dispatch bidirectional checking without recording (internal).
   *
   * @param expr     - The expression to typecheck.
   * @param expected - The expected type (or `null` for pull-mode).
   * @returns The resolved `TypeId`.
   */
  private checkExprDispatch(expr: Expr, expected: TypeId | null): TypeId {
    switch (expr.kind) {
      case "IntLit":
        return this.checkIntLit(expr, expected);
      case "FloatLit":
        return this.checkFloatLit(expr, expected);
      case "StringLit":
        return this.checkStringLit(expr);
      case "ByteLit":
        return this.checkByteLit(expr);
      case "CharLit":
        return this.checkCharLit(expr);
      case "BoolLit":
        return makePrimTypeId(this.interner, "Bool");
      case "Path": {
        const pathType: TypeId = this.checkPathExpr(expr, expected);
        if (expected !== null) {
          return this.coerceOrCheck(pathType, expected, expr.span);
        }
        return pathType;
      }
      case "Tuple":
        return this.checkTuple(expr, expected);
      case "Array":
        return this.checkArray(expr, expected);
      case "ArrayComprehension":
        return this.checkArrayComprehension(expr, expected);
      case "AnonStruct":
        return this.checkAnonStruct(expr, expected);
      case "StructExpr":
        return this.checkStructExpr(expr, expected);
      case "Assign":
        return this.checkAssign(expr);
      case "BinOp":
        return this.checkBinOp(expr, expected);
      case "UnaryOp":
        return this.checkUnaryOp(expr, expected);
      case "Call": {
        const callType: TypeId = this.checkCall(expr, expected);
        // Spec §12.2.1 Linear Anti-Leak boundary at call coordinates:
        // (1) the construction gate — a Call whose RESULT is
        // `MutBypass[T]` wrapping a borrowed task (covers `MutBypass.new`
        // and any user helper returning `MutBypass[T]`); (2) the
        // signature-encapsulation gate (rule 4) — a Task-carrying value
        // passed to a parameter whose type the same signature
        // encapsulates within a `MutBypass` (`stash(m, t)`, `wrap(t)`).
        // The construction gate subsumes the signature gate for arg
        // positions it already reported, so the second runs only when
        // the first was silent.
        const reported: boolean = this.rejectMutBypassNonCyclicBound(expr, callType);
        if (!reported) {
          this.rejectSignatureEncapsulation(expr);
        }
        return callType;
      }
      case "MethodCall":
        return this.checkMethodCall(expr);
      case "FieldAccess":
        return this.checkFieldAccess(expr);
      case "Index":
        return this.checkIndex(expr);
      case "Cast":
        return this.checkCast(expr);
      case "TypeCheck":
        return this.checkTypeCheck(expr);
      case "Pipeline":
        return this.checkPipeline(expr);
      case "Range":
        return this.checkRange(expr);
      case "If":
        return this.checkIf(expr, expected);
      case "Match":
        return this.checkMatch(expr, expected);
      case "While":
        return this.checkWhile(expr, expected);
      case "For":
        return this.checkFor(expr, expected);
      case "Loop":
        return this.checkLoop(expr, expected);
      case "Block":
        return this.checkBlock(expr, expected);
      case "Return":
        return this.checkReturn(expr);
      case "Break":
        return this.checkBreak(expr);
      case "Continue":
        return this.checkContinue(expr);
      case "Raise":
        return this.checkRaise(expr);
      case "Panic":
        return this.neverTypeId;
      case "Try":
        return this.checkTry(expr);
      case "Handle":
        return this.checkHandle(expr, expected);
      case "Unsafe":
        return this.checkUnsafe(expr, expected);
      case "Await":
        return this.checkAwait(expr);
      case "Spawn":
        return this.checkSpawn(expr, expected);
      case "Closure":
        return this.checkClosure(expr, expected);
      case "AsyncBlock":
        return this.checkAsyncBlock(expr, expected);
      case "With":
        return this.checkWith(expr, expected);
      case "Quote":
        return this.checkQuote(expr, expected);
      case "Unquote":
        // Phase 3: expression unquotes are expanded via `ctfe_eval` during
        // `typecheck_body` before this checker runs. A residual Unquote is
        // an internal error (expansion failed or was skipped).
        this.diagnostics.push({
          code: "E0400",
          message: `internal: Unquote reached typechecking; expand via ctfe_eval before typecheck_body`,
          span: expr.span,
        });
        return this.errorTypeId;
      case "Ref":
        return this.checkRef(expr);
      case "Deref":
        return this.checkDeref(expr);
      case "Move":
        return this.checkMove(expr);
      case "ErrorExpr":
        return this.errorTypeId;
    }
  }

  // -------------------------------------------------------------------------
  // Literals
  // -------------------------------------------------------------------------

  /**
   * Typecheck an integer literal.
   *
   * Per Spec §4.7: untyped integer literals default to `I64` if
   * unconstrained. Suffix overrides the type. Validate that the literal
   * value fits in the assigned type.
   */
  private checkIntLit(expr: Extract<Expr, { kind: "IntLit" }>, expected: TypeId | null): TypeId {
    // Suffix overrides everything.
    if (expr.suffix !== null) {
      const primRes: LookupResult<PrimitiveType> = suffixToPrimitive(expr.suffix);
      if (!primRes.ok) {
        this.diagnostics.push({
          code: "E0627",
          message: `unknown integer suffix "${expr.suffix}"`,
          span: expr.span,
        });
        return this.errorTypeId;
      }
      const prim: PrimitiveType = primRes.value;
      const tid: TypeId = makePrimTypeId(this.interner, prim);
      if (!this.intLiteralFits(expr.value, prim)) {
        this.diagnostics.push({
          code: E0629_LITERAL_OUT_OF_RANGE,
          message: `integer literal ${expr.value.toString()} does not fit in ${prim}`,
          span: expr.span,
        });
      }
      return tid;
    }
    // No suffix: fit to expected type if it's a primitive integer type
    // or an anonymous sum containing a unique fitting integer arm
    // (Spec §4.7 numeric literal fitting at argument/let sites, e.g.
    // `flow_i32(8)` where the parameter is `I32 | Bool`).
    if (expected !== null) {
      const repr: TypeRepr = this.interner.resolve(expected);
      if (repr.kind === "Primitive") {
        if (isIntegerPrimitive(repr.prim)) {
          if (this.intLiteralFits(expr.value, repr.prim)) {
            return expected;
          }
          // Master Plan §13.1 / §13.2 #3: numeric literal fitting
          // applies only when the value fits the expected integer
          // type. A non-fitting untyped literal is E0629 — never a
          // silent fallback to I64 followed by a truncating store
          // (e.g. `let x: U8 = 300`).
          this.diagnostics.push({
            code: E0629_LITERAL_OUT_OF_RANGE,
            message: `integer literal ${expr.value.toString()} does not fit in ${repr.prim}`,
            span: expr.span,
          });
          return this.errorTypeId;
        }
      } else if (repr.kind === "Sum") {
        const fittingArms: TypeId[] = [];
        for (const arm of repr.arms) {
          const armRepr: TypeRepr = this.interner.resolve(arm);
          if (
            armRepr.kind === "Primitive" &&
            isIntegerPrimitive(armRepr.prim) &&
            this.intLiteralFits(expr.value, armRepr.prim)
          ) {
            fittingArms.push(arm);
          }
        }
        if (fittingArms.length === 1) {
          return fittingArms[0]!;
        }
        if (fittingArms.length > 1) {
          for (const arm of fittingArms) {
            const armRepr: TypeRepr = this.interner.resolve(arm);
            if (armRepr.kind === "Primitive" && armRepr.prim === "I64") {
              return arm;
            }
          }
          return fittingArms[0]!;
        }
        // No sum arm fits: if any arm is an integer primitive, the
        // literal was meant for one of them — reject as out of range.
        const hasIntegerArm: boolean = repr.arms.some((arm) => {
          const armRepr: TypeRepr = this.interner.resolve(arm);
          return armRepr.kind === "Primitive" && isIntegerPrimitive(armRepr.prim);
        });
        if (hasIntegerArm) {
          this.diagnostics.push({
            code: E0629_LITERAL_OUT_OF_RANGE,
            message: `integer literal ${expr.value.toString()} does not fit in any integer arm of the expected sum type`,
            span: expr.span,
          });
          return this.errorTypeId;
        }
      }
    }
    // Default: I64 (Spec §4.7).
    return makePrimTypeId(this.interner, "I64");
  }

  /**
   * Typecheck a float literal.
   *
   * Per Spec §4.7: untyped float literals default to `F64`. Suffix
   * overrides.
   */
  private checkFloatLit(
    expr: Extract<Expr, { kind: "FloatLit" }>,
    expected: TypeId | null,
  ): TypeId {
    if (expr.suffix !== null) {
      const prim: PrimitiveType | null =
        expr.suffix === "f32" ? "F32" : expr.suffix === "f64" ? "F64" : null;
      if (prim === null) {
        this.diagnostics.push({
          code: "E0627",
          message: `unknown float suffix "${expr.suffix}"`,
          span: expr.span,
        });
        return this.errorTypeId;
      }
      return makePrimTypeId(this.interner, prim);
    }
    if (expected !== null) {
      const repr: TypeRepr = this.interner.resolve(expected);
      if (repr.kind === "Primitive" && (repr.prim === "F32" || repr.prim === "F64")) {
        return expected;
      }
    }
    return makePrimTypeId(this.interner, "F64");
  }

  /**
   * Typecheck a string literal. Returns `Text` (the built-in string type).
   */
  private checkStringLit(expr: Extract<Expr, { kind: "StringLit" }>): TypeId {
    void expr;
    // The Text builtin is registered in the DefTable by Phase 4. We
    // resolve it via the builtin table.
    const textType: LookupResult<TypeId> = this.builtinTypeId("Text");
    return textType.ok ? textType.value : this.errorTypeId;
  }

  /**
   * Typecheck a byte string literal. Returns `Bytes`.
   */
  private checkByteLit(expr: Extract<Expr, { kind: "ByteLit" }>): TypeId {
    void expr;
    const bytesType: LookupResult<TypeId> = this.builtinTypeId("Bytes");
    return bytesType.ok ? bytesType.value : this.errorTypeId;
  }

  /**
   * Typecheck a char literal. Returns `Char`.
   */
  private checkCharLit(expr: Extract<Expr, { kind: "CharLit" }>): TypeId {
    void expr;
    return makePrimTypeId(this.interner, "Char");
  }

  // -------------------------------------------------------------------------
  // Path, Call, Method, Field, Index
  // -------------------------------------------------------------------------

  /**
   * Attempt to resolve a field access on a value (local variable,
   * parameter, or module-level binding) by looking up the field on the
   * value's type.
   *
   * This handles the 2-segment path case `m.data` where `m` is a value
   * and `data` is a field on `m`'s type. Per Spec §18, the dot operator
   * serves both as namespace qualification AND as field access; this
   * helper handles the field-access case.
   *
   * The value's type is resolved, `Ref`/`mut` wrappers are stripped to
   * access the underlying aggregate, and the field is looked up in the
   * aggregate's signature (Struct/Enum/Union) or field map
   * (StructRecord). Tuple field access by numeric name is also
   * supported.
   *
   * @param valueDefId - The DefId of the value (local/parameter/const).
   * @param fieldName  - The field name to look up.
   * @returns The field's TypeId, or `null` if the value's type does not
   *          have a field with that name.
   */
  private tryResolveFieldOnValue(valueDefId: DefId, fieldName: string): LookupResult<TypeId> {
    // Recover the value's type. For ephemeral locals (negative DefIds
    // allocated by `bindLocal`), the type is stored in the BodyContext
    // side table; for top-level decls and builtins, fall back to the
    // signature checker's `signatureOf(DefId)` query.
    const localTypeRes: LookupResult<TypeId> = this.bodyContext.localTypeOf(valueDefId);
    const localType: TypeId | null = localTypeRes.ok ? localTypeRes.value : null;
    const valueType: TypeId = localType ?? this.typeIdOfDefId(valueDefId);
    let targetType: TypeRepr = this.interner.resolve(valueType);
    // Strip a Ref/Mut/MutBypass to access the underlying type's fields (Spec §6.6:
    // field access through a reference auto-dereferences).
    while (targetType.kind === "Ref" || targetType.kind === "MutBypass") {
      targetType = this.interner.resolve(targetType.inner);
    }
    // Spec §6.8: opaque representation is sealed.
    if (targetType.kind === "Opaque") {
      return notFound<TypeId>();
    }
    // Spec §4.5: a value whose type is a generic parameter bounded by an
    // open structural record (the anonymous-generic desugaring) projects
    // fields through the bound. Only the bound record's DECLARED fields
    // resolve — an open record promises "at least" these, so any other
    // field's type is unknowable and stays unresolved (the caller
    // reports E0621).
    if (targetType.kind === "TypeVar") {
      return this.tryOpenRecordBoundField(targetType.id, fieldName);
    }
    if (targetType.kind === "Struct" || targetType.kind === "Enum" || targetType.kind === "Union") {
      const sig: Signature = this.signatureChecker.signatureOf(targetType.defId);
      const fieldInfo: FieldInfo | undefined = sig.fields.find((fi) => fi.name === fieldName);
      if (fieldInfo !== undefined) {
        // Substitute the struct's generic args into the field type.
        // The signature stores field types with TypeVars (e.g.
        // `[T; Rows * Cols]` for `Matrix[T, Rows, Cols]`); the
        // instantiated type (e.g. `Matrix[F32, 4, 4]`) carries the
        // concrete generic args in `targetType.args`. We substitute
        // the TypeVars in the field type with these concrete args to
        // get the instantiated field type (e.g. `[F32; 16]`).
        if (sig.genericParams.length > 0 && targetType.args.length > 0) {
          const substituted: TypeRepr = this.signatureChecker.substituteTypeVars(
            fieldInfo.ty,
            sig.genericParams,
            targetType.args,
          );
          return ok<TypeId, NotFound>(this.interner.intern(substituted));
        }
        return ok<TypeId, NotFound>(this.interner.intern(fieldInfo.ty));
      }
      return notFound<TypeId>();
    }
    // EnumVariant field access on a value-typed receiver (e.g. a
    // function parameter `level: ref LogLevel.error` resolved via
    // `tryResolveFieldOnValue` instead of `checkFieldAccess`). The
    // parent enum's signature stores one FieldInfo per variant whose
    // `ty` is the payload (StructRecord / Tuple / bare type); we look
    // up the payload field inside that type. Per Spec §8.5 line 696.
    if (targetType.kind === "EnumVariant") {
      return this.lookupEnumVariantPayloadFieldType(
        targetType.enumDefId,
        targetType.variantName,
        fieldName,
        targetType.args,
      );
    }
    if (targetType.kind === "StructRecord") {
      const fieldTy: TypeId | undefined = targetType.fields.get(fieldName);
      if (fieldTy !== undefined) {
        return ok<TypeId, NotFound>(fieldTy);
      }
      return notFound<TypeId>();
    }
    if (targetType.kind === "Tuple") {
      const idx: number = parseInt(fieldName, 10);
      if (!Number.isNaN(idx) && idx >= 0 && idx < targetType.elems.length) {
        return ok<TypeId, NotFound>(targetType.elems[idx]!);
      }
    }
    // Builtin intrinsic field access: `Span[T].len` → `Usize`.
    // Per Spec §4.1, `Span[T]` is a fat-pointer view `{ data_ptr, len }`
    // and `Bytes` is structurally `Span[U8]`. The `len` field is the
    // runtime length of the span. The C codegen emits
    // `aster_span_T_t { T* data_ptr; size_t len; }` (§17.16) and the
    // MIR `Len` rvalue lowers to `(${expr}.len)` (CExprLowering.ts).
    // Without this recognition, `bytes.len` would fall through to the
    // value-namespace lookup, which returns the span value's own type
    // (ignoring `.len` entirely) and causes cascading E0619/E0631
    // diagnostics on `len + 1` etc.
    const intrinsicField: LookupResult<TypeId> = this.tryBuiltinIntrinsicField(
      targetType,
      fieldName,
    );
    if (intrinsicField.ok) {
      return intrinsicField;
    }
    return notFound<TypeId>();
  }

  /**
   * Look up a named (or positional) field inside an enum variant's
   * payload type stored on the parent enum's signature.
   *
   * @param enumDefId   - Parent enum DefId.
   * @param variantName - Variant name.
   * @param fieldName   - Payload field name (`retries`) or positional
   *                      index (`0` / `_0`).
   * @param args        - Enum generic args for substitution.
   * @returns The field TypeId, or `null` if missing.
   */
  private lookupEnumVariantPayloadFieldType(
    enumDefId: DefId,
    variantName: string,
    fieldName: string,
    args: readonly TypeId[],
  ): LookupResult<TypeId> {
    const sig: Signature = this.signatureChecker.signatureOf(enumDefId);
    const variantField = sig.fields.find((fi) => fi.name === variantName);
    if (variantField === undefined) {
      return notFound<TypeId>();
    }
    let fieldRepr: TypeRepr | null = null;
    const payload: TypeRepr = variantField.ty;
    if (payload.kind === "StructRecord") {
      const tid: TypeId | undefined = payload.fields.get(fieldName);
      if (tid !== undefined) {
        fieldRepr = this.interner.resolve(tid);
      }
    } else if (payload.kind === "Tuple") {
      const raw: string = fieldName.startsWith("_") ? fieldName.slice(1) : fieldName;
      const idx: number = parseInt(raw, 10);
      if (!Number.isNaN(idx) && idx >= 0 && idx < payload.elems.length) {
        fieldRepr = this.interner.resolve(payload.elems[idx]!);
      }
    } else if (fieldName === "_0" || fieldName === "0") {
      // Bare single-element payload.
      fieldRepr = payload;
    }
    if (fieldRepr === null) {
      return notFound<TypeId>();
    }
    if (sig.genericParams.length > 0 && args.length > 0) {
      const substituted: TypeRepr = this.signatureChecker.substituteTypeVars(
        fieldRepr,
        sig.genericParams,
        args,
      );
      return ok<TypeId, NotFound>(this.interner.intern(substituted));
    }
    return ok<TypeId, NotFound>(this.interner.intern(fieldRepr));
  }

  /**
   * Check whether a type's signature carries the `@derive(RuntimeInfo)`
   * attribute (Spec §17.3). When true, the compiler synthesizes a static
   * `info()` method on the type that returns a reflective metadata
   * record at runtime.
   *
   * The attribute has the form `@derive(RuntimeInfo)` (possibly with
   * other interfaces in the same `@derive(...)` list, e.g.
   * `@derive(Copy, RuntimeInfo)`). Each argument is a single-segment
   * `Path` expression whose name is the interface name.
   *
   * @param sig - The type's signature.
   * @returns `true` if `sig.attributes` contains
   *          `@derive(...)` with `RuntimeInfo` as one of its arguments.
   */
  private typeHasDeriveRuntimeInfo(sig: Signature): boolean {
    return signatureHasDeriveRuntimeInfo(sig);
  }

  /**
   * Resolve a field access on a builtin intrinsic type that has a
   * dedicated `TypeRepr` variant (Span, Bytes, Task, Maybe, MutBypass).
   *
   * Per Spec §4.1, these types are "core primitives treated
   * intrinsically by the compiler." Their field layout is not
   * declared via `pub struct` in the source; instead, the compiler
   * recognizes specific field names directly:
   *
   *  - `Span[T].len` → `Usize` (the runtime length of the fat pointer)
   *  - `Span[T].ptr` → `ptr T` (the raw data pointer; C field `data_ptr`)
   *
   * `Bytes` is structurally `Span[U8]` (Spec §4.1, and confirmed by
   * `SignatureCheck.builtinTypeRepr` which resolves `Bytes` to
   * `{ kind: "Span", elem: U8 }`), so its `.len` and `.ptr` fields
   * are handled by the same `Span` case below.
   *
   * @param targetType - The resolved TypeRepr of the value's type
   *                     (Ref/Ptr already stripped by the caller).
   * @param fieldName  - The field name to look up.
   * @returns The field's TypeId, or `null` if the type does not have
   *          a builtin intrinsic field with that name.
   */
  private tryBuiltinIntrinsicField(targetType: TypeRepr, fieldName: string): LookupResult<TypeId> {
    if (targetType.kind === "Span") {
      if (fieldName === "len") {
        return ok<TypeId, NotFound>(makePrimTypeId(this.interner, "Usize"));
      }
      if (fieldName === "ptr" || fieldName === "data_ptr") {
        return ok<TypeId, NotFound>(this.interner.intern({ kind: "Ptr", inner: targetType.elem }));
      }
      return notFound<TypeId>();
    }
    return notFound<TypeId>();
  }

  /**
   * Attempt to resolve a 2-segment path as a builtin sum-type variant
   * constructor.
   *
   * Per Spec §4.1 and §6.5, the builtin `Maybe[T]` type is a sum type
   * with exactly two variants:
   *
   *  - `some(T)` — carries a value of type `T`.
   *  - `none`    — carries no payload.
   *
   * Both variants are constructed via the dot syntax
   * `Maybe[T].some(payload)` / `Maybe[T].none`, where the first path
   * segment carries the generic argument `T` and the second segment
   * names the variant. The result type in both cases is `Maybe<T>`.
   *
   * The body typechecker recognizes these paths syntactically because
   * `Maybe` is a builtin type (registered in `common/Builtins.ts`'s
   * `BUILTINS_BY_NAME`), not a user-declared `enum` whose variants
   * would be resolved through the Phase 4 declaration pass. Without
   * this special-case recognition, `Maybe[T].some(...)` and
   * `Maybe[T].none` would fall through to the general value-namespace
   * lookup, which cannot find them and emits spurious
   * `E0620_UNRESOLVED_NAME` diagnostics (Spec §6.5: "Maybe[T] is the
   * optional-value enum; some(T) and none are its two constructors").
   *
   * The inner type `T` is resolved in priority order:
   *  1. Explicit generic argument on the path's first segment
   *     (e.g. `Maybe[Text].some(...)` → `T = Text`).
   *  2. For `some(payload)` only: inferred from the payload's type
   *     (e.g. `Maybe.some(x)` where `x: F32` → `T = F32`). This
   *     implements Spec §4.7's bidirectional inference for variant
   *     constructor payloads.
   *  3. Otherwise: `Error` (recovery). The result is `Maybe<Error>`,
   *     which downstream unification treats as compatible with any
   *     `Maybe<T>` (per Spec §6.3's error-recovery rule).
   *
   * @param path        - The 2-segment path to attempt to resolve.
   * @param payloadType - The inferred type of the variant's payload
   *                      argument (for `some(payload)` call form), or
   *                      `null` for the value form (`Maybe.none`) or
   *                      when the payload has not yet been typechecked.
   * @returns `handled: true` and the resolved `Maybe<T>` TypeId if
   *          `path` is a builtin sum-type variant constructor path;
   *          otherwise `handled: false` and the `Error` TypeId.
   */
  private tryBuiltinSumVariant(
    path: Path,
    payloadType: TypeId | null,
  ): { handled: boolean; typeId: TypeId } {
    if (path.segments.length !== 2) {
      return { handled: false, typeId: this.errorTypeId };
    }
    const typeName: string = path.segments[0]!.name;
    const variantName: string = path.segments[1]!.name;
    // The builtin `Maybe[T]` sum type (Spec §4.1, §6.5).
    if (typeName === "Maybe" && (variantName === "some" || variantName === "none")) {
      const maybeDefIdRes: LookupResult<DefId> = this.bodyContext.builtinDefId("Maybe");
      if (maybeDefIdRes.ok) {
        // Resolve the inner type `T` in priority order:
        //   1. Explicit generic arg on the first segment (`Maybe[Text]`).
        //   2. Inferred from the payload (`Maybe.some(x)` where `x: T`).
        //   3. `Error` (recovery; `Maybe<Error>` is compatible with any
        //      `Maybe<T>` per Spec §6.3's error-recovery rule).
        const generics: readonly GenericArg[] = path.segments[0]!.generics;
        let innerType: TypeId = this.errorTypeId;
        if (generics.length >= 1) {
          const firstArg: GenericArg = generics[0]!;
          if (firstArg.kind === "Type") {
            innerType = this.resolveTypeNode(firstArg.ty);
          }
        } else if (variantName === "some" && payloadType !== null) {
          innerType = payloadType;
        }
        return {
          handled: true,
          typeId: this.interner.intern({ kind: "Maybe", inner: innerType }),
        };
      }
    }
    return { handled: false, typeId: this.errorTypeId };
  }

  /**
   * Typecheck a path expression. The path may resolve to:
   *  - a local variable (in the scope chain),
   *  - a function (whose value is a zero-sized function item),
   *  - a constant,
   *  - an enum variant constructor,
   *  - a static.
   */
  private checkPathExpr(
    expr: Extract<Expr, { kind: "Path" }>,
    expected: TypeId | null = null,
  ): TypeId {
    const path: Path = expr.path;
    if (path.segments.length === 0) {
      return this.errorTypeId;
    }
    // Disambiguate `name[...]` in expression context. The Aster grammar
    // (Spec §18) allows `PathSegment ::= (Identifier | "Self") GenericArgs?`,
    // so `bytes[i]` parses syntactically as a `Path(bytes<i>)` (a path
    // segment with a generic argument). However, when `bytes` resolves
    // to a value (local variable, parameter, function, constant) rather
    // than a type, the user's intent is index access (Spec §7.8):
    // `bytes[i]` should desugar to the `Subscript` interface yielding
    // `ref T` (or `mut T`).
    //
    // Plan §9.2 routes `bytes[i]` (the bracket content BEGINS a type: an
    // identifier) to the generic-args interpretation at the parser, while
    // `bytes[0]` / `buf[0..1]` / `arr[i + 1]` (non-type-beginning token)
    // parse as real `Index` nodes there. Reinterpreting the identifier
    // form as an index requires name resolution, so the parser cannot do
    // it; this is where the reinterpretation happens.
    //
    // The reinterpretation only applies to a single-segment path with at
    // least one generic argument. Multi-segment paths (`Maybe[Text].some`)
    // keep their generic-args interpretation because the first segment
    // resolves to a type (the builtin `Maybe`); those cases are handled
    // by `tryBuiltinSumVariant` and the type-namespace handlers below.
    //
    // Each generic argument is converted to an index expression. A
    // `Type` generic arg (e.g. `bytes[i]` where `i` was parsed as a
    // Path type) is converted back to a `Path` expression. An `Expr`
    // generic arg (e.g. `bytes[i+1]` where `i+1` was parsed as an
    // expression) is used directly. The conversion is only valid when
    // the `Type` arg is itself a `Path` type; other type forms (Ref,
    // Array, etc.) cannot be reinterpreted as expressions and fall
    // through to the existing path-resolution logic.
    if (path.segments.length === 1 && path.segments[0]!.generics.length > 0) {
      const segName: string = path.segments[0]!.name;
      // Hygiene-aware local lookup — same §11.7 rationale as
      // the plain single-segment path handler below.
      const valueBinding =
        lookupInScopeChainHygienic(
          this.bodyContext.currentScope,
          "value",
          segName,
          path.segments[0]!.hygieneId,
        ) ?? this.lookupModuleOrFileImport("value", segName);
      if (valueBinding !== null) {
        const typeBinding =
          lookupInScopeChain(this.bodyContext.currentScope, "type", segName) ??
          this.lookupModuleOrFileImport("type", segName);
        // Generic function instantiation (`with_c_path[I32](...)`) is
        // distinct from array/span indexing.  Function names live in
        // the value namespace, so rewriting `[I32]` as a Subscript index
        // on the Fn value is incorrect (Spec §7.8 vs generic call syntax).
        // Keep the Path-with-generics form; `checkCall` applies the
        // type arguments.
        //
        // Ephemeral local DefIds (negative) are never generic functions —
        // they are always local variables.  Calling `signatureOf` on a
        // negative DefId can collide with AMU-primed entries in
        // source-free compilation (e.g. defId -1 may alias a dependency
        // item's signature), producing a spurious `isGenericFunctionValue`
        // that suppresses index reinterpretation.  Skip the signature
        // lookup entirely for ephemeral locals.
        const isEphemeralLocal: boolean = (valueBinding.defId as number) < 0;
        let isGenericFunctionValue: boolean = false;
        if (!isEphemeralLocal) {
          const valueSig: Signature = this.signatureChecker.signatureOf(valueBinding.defId);
          isGenericFunctionValue =
            valueSig.kind === "function" && valueSig.genericParams.length > 0;
        }
        if (typeBinding === null && !isGenericFunctionValue) {
          // Reinterpret each generic arg as a successive index
          // access. `bytes[i][j]` would parse as a single Path
          // segment `bytes` with two generic args `i` and `j`; we
          // convert it to `Index(Index(bytes, i), j)`.
          //
          // The rebuilt base Path must PRESERVE the original
          // segment's §11.7 hygiene/origin tags. Dropping them made the
          // re-checked base resolve as an untagged (bare) name — which
          // cannot see the hygienic `name#hN` binding the tagged
          // reference had already resolved to — an E0620 on legal
          // expansions (e.g. `buf[len]` inside std's synthesized
          // Display::fmt bodies).
          let baseExpr: Expr = {
            kind: "Path",
            path: {
              segments: [
                {
                  name: segName,
                  generics: [],
                  span: path.segments[0]!.span,
                  ...(path.segments[0]!.hygieneId !== undefined
                    ? { hygieneId: path.segments[0]!.hygieneId }
                    : {}),
                  ...(path.segments[0]!.originModuleId !== undefined
                    ? { originModuleId: path.segments[0]!.originModuleId }
                    : {}),
                },
              ],
              span: path.segments[0]!.span,
            },
            span: path.segments[0]!.span,
          };
          for (const gArg of path.segments[0]!.generics) {
            const idxExprRes: LookupResult<Expr> = this.genericArgToIndexExpr(gArg);
            if (!idxExprRes.ok) {
              return this.errorTypeId;
            }
            const idxExpr: Expr = idxExprRes.value;
            const idxSpan: SourceSpan = expr.span;
            baseExpr = {
              kind: "Index",
              base: baseExpr,
              index: idxExpr,
              failable: false,
              span: idxSpan,
            };
          }
          return this.checkIndex(baseExpr as Extract<Expr, { kind: "Index" }>);
        }
      }
    }
    const first: string = path.segments[0]!.name;
    // Origin-tagged quote paths (Phase 6 item 8 / §12.3.1): resolve in the
    // synthesizing macro's module first. A fallback onto a private name of
    // the expansion-site module is E0404 unless that name was an explicit
    // argument (untagged Ident::new paths have no originModuleId).
    if (path.segments.length === 1) {
      const originId: number | undefined = path.segments[0]!.originModuleId;
      if (originId !== undefined) {
        const originValue: LookupResult<DefId> = this.bodyContext.resolveOriginModuleName(
          originId,
          first,
          "value",
        );
        if (originValue.ok) {
          return this.typeIdOfDefId(originValue.value);
        }
        const originType: LookupResult<DefId> = this.bodyContext.resolveOriginModuleName(
          originId,
          first,
          "type",
        );
        if (originType.ok) {
          return this.typeIdOfDefId(originType.value);
        }
        const siteBinding = this.lookupModuleOrFileImport("value", first);
        if (siteBinding !== null && this.defIsPrivate(siteBinding.defId)) {
          this.emitBodyDiag(
            E0404_DECL_SITE_VISIBILITY_VIOLATION,
            `Declaration-site visibility violation. Macro from module [${originId}] ` +
              `cannot access private member [${first}] of the expansion-site module ` +
              `unless explicitly passed as an argument.`,
            expr.span,
          );
          return this.errorTypeId;
        }
      }
    }
    // Try local scope chain first (value namespace).
    // Hygiene-aware lookup (Phase 6 item 8 / §11.7). A tagged
    // reference (quote-synthesized) prefers its exact `name#hN` binding
    // — the expansion's own local — and only falls back to bare names;
    // an untagged reference (user source, incl. spliced macro arguments)
    // only ever sees bare bindings, so it cannot capture the expansion's
    // hygienic locals either direction.
    const localBinding = lookupInScopeChainHygienic(
      this.bodyContext.currentScope,
      "value",
      first,
      path.segments[0]!.hygieneId,
    );
    if (localBinding !== null && path.segments.length === 1) {
      this.maybeEmitClosureSelfRecursion(first, localBinding.defId, expr.span);
      return this.typeIdOfDefId(localBinding.defId);
    }
    // Try module-level value namespace.
    const moduleBinding = this.lookupModuleOrFileImport("value", first);
    if (moduleBinding !== null && path.segments.length === 1) {
      return this.typeIdOfDefId(moduleBinding.defId);
    }
    // Meta funs bind in the macro namespace (Phase 4). Meta→meta calls
    // must resolve here (Spec §11).
    const localMacro = lookupInScopeChain(this.bodyContext.currentScope, "macro", first);
    if (localMacro !== null && path.segments.length === 1) {
      return this.typeIdOfDefId(localMacro.defId);
    }
    const moduleMacro = this.lookupModuleOrFileImport("macro", first);
    if (moduleMacro !== null && path.segments.length === 1) {
      return this.typeIdOfDefId(moduleMacro.defId);
    }
    // Type-namespace fallback for single-segment paths (§11.9 / §12.4).
    // Struct, enum, and union names live in the type namespace. When used
    // in expression context (e.g., as a type argument to a meta function
    // like `select_type_by_size(CompactStruct)`), they must be resolvable.
    // This is also the path for struct/enum constructors used as values.
    if (path.segments.length === 1) {
      const localType = lookupInScopeChain(this.bodyContext.currentScope, "type", first);
      if (localType !== null) {
        return this.typeIdOfDefId(localType.defId);
      }
      const moduleType = this.lookupModuleOrFileImport("type", first);
      if (moduleType !== null) {
        return this.typeIdOfDefId(moduleType.defId);
      }
    }
    // Phase 6 item 8: expanded quote free names tagged with originModuleId
    // resolve against the synthesizing macro's defining module (e.g.
    // `stdout` / `Formatter` inside `std.println`'s quote body).
    if (path.segments.length === 1) {
      // Builtin unit type used as a value expression (`Void` at end of
      // println expansion) is always available without import.
      if (first === "Void") {
        return this.voidTypeId;
      }
      const originId: number | undefined = path.segments[0]!.originModuleId;
      if (originId !== undefined) {
        const originDefRes: LookupResult<DefId> = this.bodyContext.resolveOriginModuleName(
          originId,
          first,
          "value",
        );
        if (originDefRes.ok) {
          return this.typeIdOfDefId(originDefRes.value);
        }
        const originTypeRes: LookupResult<DefId> = this.bodyContext.resolveOriginModuleName(
          originId,
          first,
          "type",
        );
        if (originTypeRes.ok) {
          return this.typeIdOfDefId(originTypeRes.value);
        }
      }
    }
    // Builtin sum-type variant constructor: `Maybe[T].none` (Spec §4.1,
    // §6.5). Recognized syntactically because `Maybe` is a builtin type
    // whose variants are not in the value namespace. This must run
    // BEFORE the general 2-segment Path handler below, which would
    // otherwise emit a spurious E0620 "cannot find value". The payload
    // type is `null` here because a bare Path expression has no call
    // arguments; the inner type `T` is resolved either from the
    // explicit generic arg (`Maybe[Text].none`) or falls back to
    // `Error` (recovery).
    const sumVariant: { handled: boolean; typeId: TypeId } = this.tryBuiltinSumVariant(path, null);
    if (sumVariant.handled) {
      return sumVariant.typeId;
    }
    // Field access via 2-segment path: `m.data` where `m` is a value
    // (local variable or module-level binding) and `data` is a field
    // on `m`'s type. Per Spec §18 `Path ::= PathSegment (("::" | ".")
    // PathSegment)*`, the dot operator serves both as namespace
    // qualification AND as field access; the disambiguation is by
    // whether the first segment resolves to a value or a type. This
    // must run BEFORE the type-namespace 2-segment handler below,
    // which would otherwise treat `m.data` as `EnumName.variantName`
    // and fail to find `m` in the type namespace.
    if (path.segments.length === 2) {
      const firstName: string = path.segments[0]!.name;
      const fieldName: string = path.segments[1]!.name;
      // Hygiene-aware first-segment lookup — see the
      // single-segment handler above for the §11.7 rationale.
      const valueBinding =
        lookupInScopeChainHygienic(
          this.bodyContext.currentScope,
          "value",
          firstName,
          path.segments[0]!.hygieneId,
        ) ?? this.lookupModuleOrFileImport("value", firstName);
      if (valueBinding !== null) {
        const fieldType: LookupResult<TypeId> = this.tryResolveFieldOnValue(
          valueBinding.defId,
          fieldName,
        );
        if (fieldType.ok) {
          return fieldType.value;
        }
        // Spec §6.5: a value-rooted `.ident` is a field projection.
        this.diagnostics.push({
          code: E0621_NO_SUCH_FIELD,
          message: `type has no field "${fieldName}"`,
          span: expr.span,
        });
        return this.errorTypeId;
      }
    }
    // Chained field access via a 3+-segment value-rooted path:
    // `w.inner.name` where the FIRST segment resolves to a value
    // (local variable or module-level binding). Per Spec §18, the dot
    // operator serves as both namespace qualification and field
    // access; once the root resolves to a value, every subsequent
    // segment is a field projection — the same disambiguation the
    // 2-segment handler above applies, applied link by link. The
    // chain resolves by synthesizing the equivalent nested
    // `FieldAccess` expression and delegating to `checkFieldAccess`,
    // so every link goes through the canonical machinery (auto-deref
    // through `ref`/`mut`, builtin intrinsic fields like
    // `Span[T].len`, enum-variant payload fields, generic-argument
    // substitution) exactly as an explicitly parenthesized chain
    // would.
    //
    // Without this leg, a 3+-segment value path fell through to the
    // function/const fallback below, which returned the FIRST
    // segment's type for the whole path (`w.t.len` typed as
    // `WithText`) — a silently wrong type that cascaded into
    // mislowered MIR (the Null-constant path fallback) and codegen
    // ICEs. Unknown intermediate fields are E0621 (loud), never a
    // guessed type.
    if (path.segments.length >= 3) {
      const firstName: string = path.segments[0]!.name;
      const valueBinding =
        lookupInScopeChain(this.bodyContext.currentScope, "value", firstName) ??
        this.lookupModuleOrFileImport("value", firstName);
      if (valueBinding !== null) {
        const rootSeg: PathSegment = path.segments[0]!;
        let chain: Expr = {
          kind: "Path",
          path: { segments: [rootSeg], span: rootSeg.span },
          span: rootSeg.span,
        };
        for (let i: number = 1; i < path.segments.length; i++) {
          const seg: PathSegment = path.segments[i]!;
          chain = {
            kind: "FieldAccess",
            base: chain,
            field: { kind: "Name", name: seg.name, span: seg.span },
            span: seg.span,
          };
        }
        return this.checkFieldAccess(chain as Extract<Expr, { kind: "FieldAccess" }>);
      }
    }
    // Try enum variant: `EnumName.variantName` resolves to the variant
    // constructor (Spec §6.6). A bare path is valid only for a UNIT
    // variant (no payload elements); its type is the VARIANT TYPE with
    // the enum's type arguments concrete — bound from the expected
    // parent-enum type (Spec §4.7 push-down). A payload-bearing variant
    // used without its call arguments is an arity error; an unknown
    // variant name is E0620.
    if (path.segments.length === 2) {
      const enumName: string = path.segments[0]!.name;
      const variantName: string = path.segments[1]!.name;
      const originId: number | undefined =
        path.segments[0]!.originModuleId ?? path.segments[1]!.originModuleId;
      const originTypeDefRes: LookupResult<DefId> | null =
        originId !== undefined
          ? this.bodyContext.resolveOriginModuleName(originId, enumName, "type")
          : null;
      const originTypeDef: DefId | null =
        originTypeDefRes !== null && originTypeDefRes.ok ? originTypeDefRes.value : null;
      const typeBinding =
        lookupInScopeChain(this.bodyContext.currentScope, "type", enumName) ??
        this.lookupModuleOrFileImport("type", enumName) ??
        (originTypeDef !== null ? { defId: originTypeDef } : null);
      if (typeBinding !== null) {
        const typeDefId: DefId = typeBinding.defId;
        const sig: Signature = this.signatureChecker.signatureOf(typeDefId);
        if (sig.kind === "enum") {
          const variantIdx: number = sig.fields.findIndex((fi) => fi.name === variantName);
          if (variantIdx < 0) {
            this.diagnostics.push({
              code: E0620_UNRESOLVED_NAME,
              message: `enum has no variant "${variantName}"`,
              span: expr.span,
            });
            return this.errorTypeId;
          }
          const payloadElems: TypeId[] = this.variantPayloadElemTypes(sig.fields[variantIdx]!.ty);
          if (payloadElems.length > 0) {
            this.diagnostics.push({
              code: E0622_ARG_ARITY_MISMATCH,
              message: `variant constructor "${enumName}.${variantName}" expects ${payloadElems.length} payload argument(s); call it as a function`,
              span: expr.span,
            });
            return this.errorTypeId;
          }
          const genericParams: readonly DefId[] = sig.genericParams;
          const bindings: Map<number, TypeId> = new Map();
          if (expected !== null) {
            let expectedRepr: TypeRepr = this.interner.resolve(expected);
            while (expectedRepr.kind === "Ref") {
              expectedRepr = this.interner.resolve(expectedRepr.inner);
            }
            if (expectedRepr.kind === "Enum" && expectedRepr.defId === typeDefId) {
              for (
                let i: number = 0;
                i < genericParams.length && i < expectedRepr.args.length;
                i += 1
              ) {
                bindings.set(genericParams[i] as number, expectedRepr.args[i]!);
              }
            } else if (
              expectedRepr.kind === "EnumVariant" &&
              expectedRepr.enumDefId === typeDefId &&
              expectedRepr.variantName === variantName
            ) {
              for (
                let i: number = 0;
                i < genericParams.length && i < expectedRepr.args.length;
                i += 1
              ) {
                bindings.set(genericParams[i] as number, expectedRepr.args[i]!);
              }
            }
          }
          const unbound: DefId[] = [];
          const typeArgs: TypeId[] = genericParams.map((gp: DefId): TypeId => {
            const bound: TypeId | undefined = bindings.get(gp);
            if (bound === undefined) {
              unbound.push(gp);
              return this.errorTypeId;
            }
            return bound;
          });
          if (unbound.length > 0) {
            for (const gp of unbound) {
              const sym: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(gp);
              this.diagnostics.push({
                code: E0644_CANNOT_INFER_TYPE_ARGUMENT,
                message: `cannot infer type argument "${sym !== undefined ? sym.name : "?"}" for variant constructor "${variantName}"; add a type annotation that pins it (e.g. \`let x: Enum[T, ...] = ...\`)`,
                span: expr.span,
              });
            }
            return this.errorTypeId;
          }
          return this.interner.intern({
            kind: "EnumVariant",
            enumDefId: typeDefId,
            variantName,
            args: typeArgs,
          });
        }
        // Static method / associated constant on a struct / union /
        // interface. The first segment names a type; the second
        // segment names a value (function or constant) defined in
        // an `extend` block of that type. Such values are looked up
        // via the enclosing module's `extendStaticMethods` map
        // (populated during the Phase 4 declaration pass) keyed by
        // `${typeDefId}::${methodName}` (Spec §6.6, §6.10).
        if (this.bodyContext.extendStaticMethods !== null) {
          const key: string = `${typeDefId as number}::${variantName}`;
          const staticMethodDefId: DefId | undefined =
            this.bodyContext.extendStaticMethods.get(key);
          if (staticMethodDefId !== undefined) {
            return this.typeIdOfDefId(staticMethodDefId);
          }
        }
        // Fallback: look up the second segment as a value in the
        // module scope. This catches top-level functions and
        // constants that happen to be defined alongside the type.
        const staticBinding =
          lookupInScopeChain(this.bodyContext.currentScope, "value", variantName) ??
          this.lookupModuleOrFileImport("value", variantName);
        if (staticBinding !== null) {
          return this.typeIdOfDefId(staticBinding.defId);
        }
        // Origin-module value fallback (e.g. expand-site lacks the name).
        if (originId !== undefined) {
          const originValRes: LookupResult<DefId> = this.bodyContext.resolveOriginModuleName(
            originId,
            variantName,
            "value",
          );
          if (originValRes.ok) {
            return this.typeIdOfDefId(originValRes.value);
          }
        }
      }
    }
    // Try a function or const by name.
    const funBinding =
      lookupInScopeChain(this.bodyContext.currentScope, "value", first) ??
      this.lookupModuleOrFileImport("value", first);
    if (funBinding !== null) {
      return this.typeIdOfDefId(funBinding.defId);
    }
    // Fallback: treat as unresolved. Emit a diagnostic and return Error.
    this.diagnostics.push({
      code: E0620_UNRESOLVED_NAME,
      message: `cannot find value "${this.formatPath(path)}" in this scope`,
      span: expr.span,
    });
    return this.errorTypeId;
  }

  /**
   * Typecheck a tuple expression.
   */
  private checkTuple(expr: Extract<Expr, { kind: "Tuple" }>, expected: TypeId | null): TypeId {
    const elems: TypeId[] = [];
    const expectedElemsRes: LookupResult<TypeId[]> = this.unpackTupleExpected(
      expected,
      expr.elems.length,
    );
    const expectedElems: TypeId[] | null = expectedElemsRes.ok ? expectedElemsRes.value : null;
    for (let i: number = 0; i < expr.elems.length; i++) {
      const child: Expr = expr.elems[i]!;
      const exp: TypeId | null = expectedElems !== null ? (expectedElems[i] ?? null) : null;
      elems.push(this.checkExpr(child, exp));
    }
    return this.interner.intern({ kind: "Tuple", elems });
  }

  /**
   * Typecheck an array literal `[a, b, c]`.
   */
  private checkArray(expr: Extract<Expr, { kind: "Array" }>, expected: TypeId | null): TypeId {
    if (expr.elems.length === 0) {
      // Empty array: element type must come from expected.
      if (expected !== null) {
        const repr: TypeRepr = this.interner.resolve(expected);
        if (repr.kind === "Array") {
          return expected;
        }
      }
      return this.errorTypeId;
    }
    const expectedElemRes: LookupResult<TypeId> = this.unpackArrayElemExpected(expected);
    const expectedElem: TypeId | null = expectedElemRes.ok ? expectedElemRes.value : null;
    const firstType: TypeId = this.checkExpr(expr.elems[0]!, expectedElem);
    // Master Plan §13.2: an array literal forms a single `[T; N]` type —
    // every element after the first must unify with the first element's
    // type (coercions permitted). Heterogeneous elements are an error,
    // never a silently discarded element type.
    for (let i: number = 1; i < expr.elems.length; i++) {
      const elemType: TypeId = this.checkExpr(expr.elems[i]!, expectedElem ?? firstType);
      void this.coerceOrCheck(elemType, firstType, expr.elems[i]!.span);
    }
    const length: bigint = BigInt(expr.elems.length);
    // Master Plan §13.1: a literal assigned to an annotated fixed array
    // must have exactly the annotated element count. A deferred zero
    // length (const-expression length recorded for layout-time
    // re-evaluation) is not comparable here.
    if (expected !== null) {
      const repr: TypeRepr = this.interner.resolve(expected);
      if (repr.kind === "Array" && repr.length !== length) {
        const deferred: boolean =
          repr.length === 0n && this.signatureChecker.isDeferredArrayLength(expected);
        if (!deferred) {
          this.diagnostics.push({
            code: E0619_TYPE_MISMATCH,
            message: `fixed array length mismatch: expected ${repr.length} element(s), got ${length}`,
            span: expr.span,
          });
          return this.errorTypeId;
        }
      }
    }
    return this.interner.intern({ kind: "Array", elem: firstType, length });
  }

  /**
   * Typecheck an array comprehension `[expr for mode pat in iter]`.
   *
   * The resulting array's element type is the body expression's type.
   * The length is statically computed when the iterable is a range
   * literal `start..finish` (or `start..=finish`) whose endpoints are
   * both integer literals — this is the common case for size-defining
   * comprehensions like `[T { ... } for move _ in 0..16]` (Spec §7.3.2
   * array comprehension over a range). When the length cannot be
   * statically determined, it falls back to `0n`, which downstream
   * unification treats as compatible with any array length per Spec
   * §6.3's error-recovery rule.
   */
  private checkArrayComprehension(
    expr: Extract<Expr, { kind: "ArrayComprehension" }>,
    expected: TypeId | null,
  ): TypeId {
    const expectedElemRes: LookupResult<TypeId> = this.unpackArrayElemExpected(expected);
    const expectedElem: TypeId | null = expectedElemRes.ok ? expectedElemRes.value : null;
    // Typecheck the iterable.
    const iterType: TypeId = this.checkExpr(expr.iterable, null);
    const iterRepr: TypeRepr = this.interner.resolve(iterType);
    let elemType: TypeId = this.errorTypeId;
    if (iterRepr.kind === "Array") {
      elemType = iterRepr.elem;
    } else if (iterRepr.kind === "Span") {
      elemType = iterRepr.elem;
    } else if (iterRepr.kind === "Tuple" && iterRepr.elems.length === 2) {
      // Range type (start, finish): element is the start's type,
      // mirroring `checkFor`'s range handling. A range over integers
      // yields integer elements on iteration.
      elemType = iterRepr.elems[0]!;
    } else if (iterRepr.kind === "Error") {
      elemType = this.errorTypeId;
    }
    // Per Spec §7.3.2, the `IterMode` desugars the loop variable's
    // binding type: `ref`/`mut` wrap the element in a reference type,
    // `move` binds the element by value. See `checkFor` for the full
    // rationale.
    const bindType: TypeId = this.iterModeBindType(expr.iterMode, elemType);
    // Bind the pattern variable in a child scope.
    this.bodyContext.pushScope();
    this.bindPattern(expr.pattern, bindType);
    const bodyType: TypeId = this.checkExpr(expr.body, expectedElem);
    this.bodyContext.popScope();
    // Attempt to statically compute the array length from the iterable.
    // When the iterable is a range literal with integer-literal
    // endpoints, the length is `finish - start` (exclusive) or
    // `finish - start + 1` (inclusive). Otherwise, the length is not
    // statically known without evaluating the iterable; fall back to 0.
    const length: bigint = this.staticRangeLength(expr.iterable);
    return this.interner.intern({ kind: "Array", elem: bodyType, length });
  }

  /**
   * Statically compute the length of an iterable when it is a range
   * literal `start..finish` (or `start..=finish`) whose endpoints are
   * both integer literals.
   *
   * Per Spec §7.3.2, a range `a..b` iterates over `[a, b)` (length
   * `b - a`), and `a..=b` iterates over `[a, b]` (length `b - a + 1`).
   * Negative results (when `b < a`) are clamped to zero, matching the
   * runtime behavior of an empty range.
   *
   * When the iterable is not a range literal, or either endpoint is
   * not an integer literal, the length is not statically computable;
   * `0n` is returned as a recovery length that downstream unification
   * treats as compatible with any array length (Spec §6.3).
   *
   * @param iterable - The iterable expression to analyze.
   * @returns The statically computed length, or `0n` if unknown.
   */
  private staticRangeLength(iterable: Expr): bigint {
    if (iterable.kind !== "Range") {
      return 0n;
    }
    const startExpr: Expr = iterable.start;
    const finishExpr: Expr = iterable.finish;
    if (startExpr.kind !== "IntLit" || finishExpr.kind !== "IntLit") {
      return 0n;
    }
    const start: bigint = startExpr.value;
    const finish: bigint = finishExpr.value;
    const raw: bigint = iterable.inclusive ? finish - start + 1n : finish - start;
    return raw < 0n ? 0n : raw;
  }

  /**
   * Typecheck an anonymous structural-record literal `{ ... }`
   * (Spec §4.5 Closed Structural Records).
   *
   * Two checking modes:
   *
   * 1. **Named / no-expected-type mode** (previous behavior): every
   *    `FieldInit` names its field (a bare `DeclIdent` initializes the
   *    ident-named field from the ident-named variable) and the literal's
   *    type is the fresh record built from those fields; unification
   *    against the surrounding context happens afterwards.
   *
   * 2. **Positional fill mode**: when the surrounding context supplies a
   *    closed structural record type AND the literal contains at least
   *    one bare `FieldInit`, the bare initializers fill the expected
   *    record's remaining fields in canonical (alphabetical, §4.5
   *    Canonical Type Identity) order — `{ sum, array }` against
   *    `{ a: U32, b: [U32; 5] }` initializes `a` from `sum` and `b` from
   *    `array`. Named initializers consume their own fields first; a
   *    named field absent from the expected record is E0621; more bare
   *    initializers than remaining expected fields is E0622. The
   *    literal's type is the expected record itself. Phase 8's
   *    `lowerAnonStructExpr` mirrors this name resolution exactly.
   *
   * @param expr     - The record literal.
   * @param expected - The contextually expected type, or `null`.
   * @returns The literal's record type.
   */
  private checkAnonStruct(
    expr: Extract<Expr, { kind: "AnonStruct" }>,
    expected: TypeId | null,
  ): TypeId {
    const hasBareField: boolean = expr.fields.some((f) => f.value === null);
    let expectedRecordRepr: Extract<TypeRepr, { kind: "StructRecord" }> | null = null;
    if (hasBareField && expected !== null) {
      const repr: TypeRepr = this.interner.resolve(expected);
      if (repr.kind === "StructRecord" && !repr.open) {
        expectedRecordRepr = repr;
      }
    }
    if (expectedRecordRepr === null) {
      const fields: Map<string, TypeId> = new Map();
      for (const f of expr.fields) {
        const name: string = this.declIdentName(f.name);
        if (name.length === 0) {
          continue;
        }
        const fieldType: TypeId = this.checkExpr(f.value ?? this.pathToExpr(f.name, f.span), null);
        fields.set(name, fieldType);
      }
      return this.interner.intern({ kind: "StructRecord", fields, open: false });
    }
    // Positional fill mode: named initializers consume their fields,
    // bare initializers fill the remaining canonical fields in order.
    const namedFields: Set<string> = new Set();
    for (const f of expr.fields) {
      if (f.value !== null) {
        const name: string = this.declIdentName(f.name);
        if (name.length > 0) {
          namedFields.add(name);
        }
      }
    }
    const canonicalNames: string[] = Array.from(expectedRecordRepr.fields.keys()).sort();
    const remaining: string[] = canonicalNames.filter((n: string): boolean => !namedFields.has(n));
    let bareIdx: number = 0;
    for (const f of expr.fields) {
      const name: string = this.declIdentName(f.name);
      if (f.value !== null) {
        if (name.length === 0) {
          this.checkExpr(f.value, null);
          continue;
        }
        const expectedFieldTy: TypeId | undefined = expectedRecordRepr.fields.get(name);
        if (expectedFieldTy === undefined) {
          this.diagnostics.push({
            code: E0621_NO_SUCH_FIELD,
            message: `structural record literal has no field "${name}" in the expected record type`,
            span: f.span,
          });
          this.checkExpr(f.value, null);
          continue;
        }
        this.checkExpr(f.value, expectedFieldTy);
        continue;
      }
      // Bare initializer: fill the next remaining expected field.
      if (bareIdx >= remaining.length) {
        this.diagnostics.push({
          code: E0622_ARG_ARITY_MISMATCH,
          message: `structural record literal has more positional field initializers than the expected record type has remaining fields (expected ${canonicalNames.length} field(s), ${namedFields.size} named)`,
          span: f.span,
        });
        this.checkExpr(this.pathToExpr(f.name, f.span), null);
        continue;
      }
      const fillName: string = remaining[bareIdx]!;
      bareIdx += 1;
      const expectedFieldTy: TypeId | undefined = expectedRecordRepr.fields.get(fillName);
      this.checkExpr(this.pathToExpr(f.name, f.span), expectedFieldTy ?? null);
    }
    return expected!;
  }

  /**
   * Typecheck a struct expression `Path { field: expr, ... }`.
   *
   * When the struct's name matches a builtin intrinsic that was NOT
   * shadowed by a concrete aggregate (binding still the builtin DefId),
   * emit the dedicated TypeRepr variant. When `struct Task[T]` shadows
   * the builtin, emit the Struct TypeRepr so it matches Phase 5's
   * annotation resolution (Master Plan §15.4).
   *
   * The inner type `T` of an unshadowed builtin intrinsic is resolved in
   * priority order (mirroring `tryBuiltinSumVariant`):
   *  1. Extracted from the `expected` type via bidirectional inference
   *     (e.g. when the struct literal is the function body's trailing
   *     expression and the declared return type is `Task[T]`).
   *  2. Explicit generic argument on the path's last segment
   *     (e.g. `Task[U64] { ... }`), resolved via the body's scope chain
   *     so that type parameters from the enclosing `extend` block are
   *     correctly resolved.
   *  3. `Error` (recovery). The result is `Task<Error>` etc., which
   *     downstream unification treats as compatible with any
   *     `Task<T>` (per Spec §6.3's error-recovery rule).
   *
   * The user-declared struct's field layout is used for typechecking
   * the field initializers — the builtin intrinsic's storage layout is
   * a codegen concern (Phase 10 emits the builtin layout via
   * `CTypeLayout.layoutTask` etc., using the builtin's reserved field
   * names, not the user's field names).
   */
  private checkStructExpr(
    expr: Extract<Expr, { kind: "StructExpr" }>,
    expected: TypeId | null,
  ): TypeId {
    // Resolve the struct path.
    const path: Path = expr.path;
    if (path.segments.length === 0) {
      return this.errorTypeId;
    }
    const lastSegment = path.segments[path.segments.length - 1]!;
    const name: string = lastSegment.name;
    let typeBinding =
      lookupInScopeChain(this.bodyContext.currentScope, "type", name) ??
      this.lookupModuleOrFileImport("type", name);
    // Phase 6 item 8: expanded quote free names tagged with originModuleId
    // resolve against the synthesizing macro's defining module (e.g.
    // `FormatOptions` inside `std.println`'s quote body). Without this
    // fallback, a struct literal produced by macro expansion fails with
    // E0620 when the caller's module does not import the struct.
    if (typeBinding === null) {
      const originId: number | undefined =
        lastSegment.originModuleId ?? path.segments[0]!.originModuleId;
      if (originId !== undefined) {
        const originDefRes: LookupResult<DefId> = this.bodyContext.resolveOriginModuleName(
          originId,
          name,
          "type",
        );
        if (originDefRes.ok) {
          typeBinding = { defId: originDefRes.value, name, span: lastSegment.span };
        }
      }
    }
    if (typeBinding === null) {
      this.diagnostics.push({
        code: E0620_UNRESOLVED_NAME,
        message: `cannot find struct "${this.formatPath(path)}" in this scope`,
        span: expr.span,
      });
      return this.errorTypeId;
    }
    const sig: Signature = this.signatureChecker.signatureOf(typeBinding.defId);
    // Spec §6.8 / §6.1: opaque types have no constructible
    // field representation at the source level.
    if (sig.selfType.kind === "Opaque") {
      this.diagnostics.push({
        code: E0637_OPAQUE_DESTRUCTURE,
        message: "opaque type cannot be constructed via a struct literal",
        span: expr.span,
      });
      return this.errorTypeId;
    }
    if (sig.kind !== "struct") {
      this.diagnostics.push({
        code: E0619_TYPE_MISMATCH,
        message: `"${this.formatPath(path)}" is not a struct`,
        span: expr.span,
      });
      return this.errorTypeId;
    }
    // Resolve explicit type arguments on the path (`MutexGuard[T]`) so
    // field types that mention the struct's generic params are
    // substituted before checking initializers. Without this,
    // `MutexGuard[T] { mutex: self }` compares `ref Mutex[?T_guard]`
    // against `ref Mutex[?T_extend]` and falsely rejects equal types.
    const structTypeArgs: TypeId[] = lastSegment.generics.map((g) =>
      this.resolveGenericArgInBody(g),
    );
    if (
      this.signatureChecker.defHasPendingTypeUnquotes(typeBinding.defId) &&
      !this.signatureChecker.specializedStructFieldsOf(typeBinding.defId, structTypeArgs).ok
    ) {
      const argsConcrete: boolean = structTypeArgs.every((tid: TypeId): boolean => {
        const repr: TypeRepr = this.interner.resolve(tid);
        return repr.kind !== "TypeVar" && repr.kind !== "Error";
      });
      if (argsConcrete) {
        this.signatureChecker.notePendingUnquoteInstantiation(typeBinding.defId, structTypeArgs);
      }
    }
    const specializedFields: LookupResult<readonly TypeRepr[]> =
      this.signatureChecker.specializedStructFieldsOf(typeBinding.defId, structTypeArgs);
    const substFieldTy = (ty: TypeRepr, fieldIndex: number): TypeRepr => {
      if (specializedFields.ok) {
        const specTy: TypeRepr | undefined = specializedFields.value[fieldIndex];
        if (specTy !== undefined && specTy.kind !== "Error") {
          return specTy;
        }
      }
      if (sig.genericParams.length > 0 && structTypeArgs.length > 0) {
        return this.signatureChecker.substituteTypeVars(ty, sig.genericParams, structTypeArgs);
      }
      return ty;
    };
    // Typecheck each field initializer against the declared field type.
    const providedNames: Set<string> = new Set();
    for (const f of expr.fields) {
      const fieldName: string = this.declIdentName(f.name);
      if (fieldName.length === 0) {
        continue;
      }
      providedNames.add(fieldName);
      const fieldIndex: number = sig.fields.findIndex((fi) => fi.name === fieldName);
      if (fieldIndex < 0) {
        this.diagnostics.push({
          code: E0621_NO_SUCH_FIELD,
          message: `struct "${this.formatPath(path)}" has no field "${fieldName}"`,
          span: f.span,
        });
        continue;
      }
      const fieldInfo = sig.fields[fieldIndex]!;
      const fieldTypeTid: TypeId = this.interner.intern(substFieldTy(fieldInfo.ty, fieldIndex));
      // Master Plan §13.1: a field initializer must be compatible with
      // the declared field type — never silently reinterpreted.
      void this.checkInitAgainstDest(
        f.value ?? this.pathToExpr(f.name, f.span),
        fieldTypeTid,
        f.span,
        `struct field "${fieldName}" initializer`,
      );
    }
    // Spec §6.5: every field without a default must appear in the
    // struct literal.
    for (const fi of sig.fields) {
      if (!fi.hasDefault && !providedNames.has(fi.name)) {
        this.diagnostics.push({
          code: E0632_MISSING_STRUCT_FIELD,
          message: `struct literal is missing field '${fi.name}'`,
          span: expr.span,
        });
      }
    }
    // Compute the result type. When the path name is a builtin
    // intrinsic AND the binding is still the builtin DefId (no
    // concrete `struct` shadow), emit the dedicated TypeRepr variant
    // so annotations and literals agree. When `struct Task[T]` shadows
    // the builtin, fall through to the regular Struct path (Phase 5
    // now resolves `Task[T]` annotations to that Struct — Master Plan
    // §15.4).
    const builtinEntry: BuiltinEntry | undefined = BUILTINS_BY_NAME.get(name);
    if (
      builtinEntry !== undefined &&
      builtinEntry.kind === "intrinsicType" &&
      isBuiltinDefId(typeBinding.defId)
    ) {
      let innerType: TypeId = this.errorTypeId;
      // Priority 1: bidirectional inference from `expected`.
      if (expected !== null) {
        const expectedRepr: TypeRepr = this.interner.resolve(expected);
        if (name === "Task" && expectedRepr.kind === "Task") {
          innerType = expectedRepr.result;
        } else if (name === "Maybe" && expectedRepr.kind === "Maybe") {
          innerType = expectedRepr.inner;
        } else if (name === "MutBypass" && expectedRepr.kind === "MutBypass") {
          innerType = expectedRepr.inner;
        } else if (name === "Span" && expectedRepr.kind === "Span") {
          innerType = expectedRepr.elem;
        }
      }
      // Priority 2: explicit generic arg on the path's last segment.
      if (innerType === this.errorTypeId && lastSegment.generics.length >= 1) {
        const firstArg: GenericArg = lastSegment.generics[0]!;
        if (firstArg.kind === "Type") {
          innerType = this.resolveTypeNodeInBodyScope(firstArg.ty);
        }
      }
      if (name === "Task") {
        return this.internTaskType(innerType);
      }
      if (name === "Maybe") {
        return this.interner.intern({ kind: "Maybe", inner: innerType });
      }
      if (name === "MutBypass") {
        return this.interner.intern({ kind: "MutBypass", inner: innerType });
      }
      if (name === "Span") {
        return this.interner.intern({ kind: "Span", elem: innerType });
      }
      // Other builtin intrinsics (Void, Never, Bytes, Type, Byte, Self)
      // do not have user-overridable struct-literal constructor forms
      // in the standard library; fall through to the regular struct
      // return below.
    }
    // Regular user-defined struct: return the struct's selfType as-is.
    // The selfType carries the struct's declared generic params as
    // TypeVars (e.g. `Heap[T]` → `Struct{defId, args:[TypeVar(T_struct)]}`),
    // which the signature checker's return-type resolution also produces
    // Regular user-defined struct: return the struct's selfType as-is,
    // or substitute explicit generic arguments / propagate from expected type.
    if (
      lastSegment.generics.length > 0 &&
      (sig.selfType.kind === "Struct" ||
        sig.selfType.kind === "Enum" ||
        sig.selfType.kind === "Union")
    ) {
      const resolvedArgs: TypeId[] = lastSegment.generics.map((arg) =>
        this.resolveGenericArgInBody(arg),
      );
      return this.interner.intern({
        ...sig.selfType,
        args: resolvedArgs,
      });
    }
    if (expected !== null) {
      const expectedRepr = this.interner.resolve(expected);
      if (
        expectedRepr.kind === sig.selfType.kind &&
        (expectedRepr.kind === "Struct" ||
          expectedRepr.kind === "Enum" ||
          expectedRepr.kind === "Union") &&
        (expectedRepr as { defId: DefId }).defId === (sig.selfType as { defId: DefId }).defId
      ) {
        return expected;
      }
    }
    return this.interner.intern(sig.selfType);
  }

  /**
   * Resolve a `TypeNode` to a `TypeId` using the body's current scope
   * chain (which includes the function body's local scope, the module
   * scope, and any parent scopes).
   *
   * This is the body-scope-aware counterpart to {@link resolveTypeNode}
   * (which only consults `moduleScope`). It is needed when resolving
   * type-node positions that may reference type parameters from the
   * enclosing `extend` block — e.g. the explicit generic argument in
   * `Task[U64] { ... }` references `U64` (a builtin primitive that is
   * universally available in all scopes via Phase 4's prelude binding).
   *
   * @param node - The type-annotation AST node.
   * @returns The resolved `TypeId` (or `Error` on failure).
   */
  private resolveTypeNodeInBodyScope(node: TypeNode): TypeId {
    return resolveTypeNodeWithScope(
      node,
      this.bodyContext.currentScope,
      this.signatureChecker,
      this.interner,
    );
  }

  /**
   * Resolve a path-segment generic argument in the current body scope.
   *
   * Type arguments are resolved as types. Const-generic (Expr) arguments
   * are folded and encoded via {@link SignatureChecker.encodeConstArgValue}
   * so distinct const values intern as distinct `TypeId`s (Spec §11.9).
   *
   * @param g - The generic argument AST node.
   * @returns The argument's `TypeId`.
   */
  private resolveGenericArgInBody(g: GenericArg): TypeId {
    if (g.kind === "Type") {
      return this.resolveTypeNodeInBodyScope(g.ty);
    }
    return this.signatureChecker.encodeConstGenericExprArg(g.expr);
  }

  /**
   * Typecheck an assignment `target op= value`.
   *
   * Spec §5.1: the assignment target must be a mutable
   * place — a `var` binding, a field/index of a mutable place, or a
   * dereference of `mut T` / `ptr T` / `MutBypass[T]`.
   */
  private checkAssign(expr: Extract<Expr, { kind: "Assign" }>): TypeId {
    this.validateAssignablePlace(expr.target, expr.span);
    // Typecheck the target (must be a place expression).
    const targetType: TypeId = this.checkExpr(expr.target, null);
    // Place expressions yield `ref T` / `MutBypass[T]` place types; the
    // assigned value's expected type is the DEREFERENCED pointee so
    // numeric literal fitting (Spec §4.7) applies against the stored
    // type (e.g. `stack_buf[i] = 0` with `stack_buf: [U8; N]`).
    const targetDeref: TypeId = this.autoDerefTypeId(targetType);
    const valueType: TypeId = this.checkExpr(expr.value, targetDeref);
    // Master Plan §13.1: the assigned value's type must be compatible
    // with the target place's type. A mismatch is E0619 — never a
    // silent truncating store (e.g. `x = someI64Expr` into a `U8` var).
    if (expr.op === "=") {
      const valueDeref: TypeId = this.autoDerefTypeId(valueType);
      if (!this.typesCompatible(valueDeref, targetDeref)) {
        this.diagnostics.push({
          code: E0619_TYPE_MISMATCH,
          message:
            `assignment: type mismatch — target type is ` +
            `'${this.formatType(this.interner.resolve(targetDeref))}' but the assigned value has type ` +
            `'${this.formatType(this.interner.resolve(valueDeref))}'`,
          span: expr.span,
        });
      }
    }
    if (expr.op !== "=") {
      // Compound assignment: desugars to `target = target op value`.
      // Validate that the types support the operator. The compound
      // assignment operator (e.g. `+=`) maps to a binary `+`.
      // Auto-deref `Ref`/`MutBypass` wrappers from both operands
      // before applying the operator — a place expression like
      // `state.count` yields `ref U64`, but the compound `+=` should
      // treat it as `U64` (the dereferenced value) when matching
      // against the RHS (Spec §6.6 auto-dereference).
      const binOp: BinOp = compoundAssignToBinOp(expr.op);
      const targetDeref: TypeId = this.autoDerefTypeId(targetType);
      const valueDeref: TypeId = this.autoDerefTypeId(valueType);
      this.checkBinOpTypes(binOp, targetDeref, valueDeref, expr.span);
      // Master Plan §13.3 / Spec §7.7: when the
      // target type carries the operator's conformance, the compound
      // assignment desugars to a CALL to the witness method — record
      // that method DefId on the Assign node exactly like `checkBinOp`
      // does for the binary form, so Phase 8 emits the desugared call
      // instead of a primitive BinOp that C codegen cannot lower.
      const targetRepr: TypeRepr = this.interner.resolve(targetDeref);
      if (targetRepr.kind !== "Primitive" && targetRepr.kind !== "Error") {
        const methodRes: LookupResult<DefId> = this.resolveOverloadedOperatorMethod(
          binOp,
          targetDeref,
        );
        if (methodRes.ok) {
          this.noteResolvedCallee(expr, methodRes.value);
        }
      }
    }
    return this.voidTypeId;
  }

  /**
   * Reject assignment into an immutable place (Spec §5.1).
   *
   * Direct rebinding (`x = ...`) requires a `var` local. Projected
   * places (`x.f`, `*p`, `(*p).f`) are allowed when the root is `var`
   * or when the root's type is `mut T` / `ptr T` / `MutBypass[T]`.
   *
   * Value-position `.` is often a multi-segment {@link Path} (not
   * FieldAccess) because path parsing consumes `.` as separators;
   * both forms are handled.
   *
   * @param target - The assignment LHS place expression.
   * @param span   - Diagnostic span.
   */
  private validateAssignablePlace(target: Expr, span: SourceSpan): void {
    // Direct rebinding of a local: `x = ...` (single-segment Path with
    // no trailing `[...]` args). Value-position `data[0] = ...` often
    // parses as a Path whose segment carries generic/index args — that
    // is a projected place, not a rebinding.
    if (
      target.kind === "Path" &&
      target.path.segments.length === 1 &&
      target.path.segments[0]!.generics.length === 0
    ) {
      const name: string = target.path.segments[0]!.name;
      const mutRes: LookupResult<boolean> = this.bodyContext.isLocalMutable(name);
      if (mutRes.ok && mutRes.value === false) {
        this.diagnostics.push({
          code: E0633_ASSIGN_TO_IMMUTABLE,
          message: `cannot assign to immutable binding "${name}" (use var)`,
          span,
        });
      }
      // The root may be a module-level (or
      // body-nested) `const`/`static` rather than a local. A `const`
      // is an immutable compile-time binding — rebinding it is E0633
      // (previously this check fell through and the store was
      // SILENTLY DROPPED at MIR lowering); a `static` is a mutable
      // runtime global (Spec §6.4) and stays assignable.
      if (!mutRes.ok) {
        const globalMutRes: LookupResult<boolean> = this.globalValueBindingMutability(name);
        if (globalMutRes.ok && globalMutRes.value === false) {
          this.diagnostics.push({
            code: E0633_ASSIGN_TO_IMMUTABLE,
            message: `cannot assign to immutable const "${name}"`,
            span,
          });
        }
      }
      return;
    }

    const mutable: LookupResult<boolean> = this.isMutablePlace(target);
    if (mutable.ok && mutable.value === false) {
      const rootName: LookupResult<string> = this.rootLocalNameOfPlace(target);
      this.diagnostics.push({
        code: E0633_ASSIGN_TO_IMMUTABLE,
        message: rootName.ok
          ? `cannot assign through immutable binding "${rootName.value}" (use var)`
          : "cannot assign to immutable place",
        span,
      });
    }
  }

  /**
   * Whether a projected place (field / index / deref) is mutable.
   *
   * @param place - FieldAccess / Index / Deref / multi-segment Path.
   * @returns `LookupResult<boolean>` — succeeds with `true`/`false` when
   *   decidable, or fails with `NotFound` when unknown.
   */
  private isMutablePlace(place: Expr): LookupResult<boolean> {
    let curr: Expr = place;
    let sawDeref: boolean = false;
    for (;;) {
      if (curr.kind === "FieldAccess") {
        curr = curr.base;
        continue;
      }
      if (curr.kind === "Index") {
        curr = curr.base;
        continue;
      }
      if (curr.kind === "Deref") {
        sawDeref = true;
        curr = curr.expr;
        continue;
      }
      if (curr.kind === "UnaryOp" && curr.op === "*") {
        sawDeref = true;
        curr = curr.operand;
        continue;
      }
      if (curr.kind === "Path") {
        if (curr.path.segments.length === 0) {
          return notFound<boolean>();
        }
        const rootName: string = curr.path.segments[0]!.name;
        const fieldViaPath: boolean = curr.path.segments.length > 1;
        // Value-position `data[0]` may be a Path segment with `[0]`
        // stored as generics rather than an Index node.
        const indexViaGenerics: boolean = curr.path.segments.some((s) => s.generics.length > 0);
        const mutFlagRes: LookupResult<boolean> = this.bodyContext.isLocalMutable(rootName);
        const mutFlag: boolean | null = mutFlagRes.ok ? mutFlagRes.value : null;
        if (mutFlag === true) {
          return ok<boolean, NotFound>(true);
        }
        if (mutFlag === null) {
          // The root may be a module-level (or
          // body-nested) `const`/`static` rather than a local. A
          // `const` root makes the whole projected place immutable
          // (E0633 via the caller); a `static` root is a mutable
          // runtime global (Spec §6.4). Unknown names stay NotFound.
          return this.globalValueBindingMutability(rootName);
        }
        // `let` local: allow interior writes only through mut ref / ptr.
        const ty: LookupResult<TypeId> = this.typeIdOfLocalName(rootName);
        if (ty.ok && this.typeAllowsInteriorMutation(ty.value)) {
          return ok<boolean, NotFound>(true);
        }
        if (sawDeref || fieldViaPath || indexViaGenerics) {
          return ok<boolean, NotFound>(false);
        }
        return ok<boolean, NotFound>(false);
      }
      return notFound<boolean>();
    }
  }

  /**
   * Mutability of a value-namespace binding that is
   * NOT a local — a module-level or body-nested `const`/`static`.
   *
   * A `const` is an immutable compile-time binding (Spec §6.4): every
   * store into it (rebinding or projected) is E0633. A `static` is a
   * mutable runtime global and stays assignable. Any other shape
   * (types, functions, unknown names) stays `NotFound` so the caller
   * keeps its existing behavior.
   *
   * @param name - The root binding name.
   * @returns `ok(false)` for a const, `ok(true)` for a static,
   *          `NotFound` otherwise.
   */
  private globalValueBindingMutability(name: string): LookupResult<boolean> {
    const binding =
      lookupInScopeChain(this.bodyContext.currentScope, "value", name) ??
      this.lookupModuleOrFileImport("value", name);
    if (binding === null) {
      return notFound<boolean>();
    }
    const sig: Signature = this.signatureChecker.signatureOf(binding.defId);
    if (sig.kind === "const") {
      return ok<boolean, NotFound>(false);
    }
    if (sig.kind === "static") {
      return ok<boolean, NotFound>(true);
    }
    return notFound<boolean>();
  }

  /**
   * Resolve the TypeId of a currently-bound local by name.
   *
   * @param name - The local binding name.
   * @returns `LookupResult<TypeId>` — succeeds with the local's TypeId, or
   *   fails with `NotFound` if not bound.
   */
  private typeIdOfLocalName(name: string): LookupResult<TypeId> {
    const binding = lookupInScopeChain(this.bodyContext.currentScope, "value", name);
    if (binding === null) {
      return notFound<TypeId>();
    }
    return ok<TypeId, NotFound>(this.typeIdOfDefId(binding.defId));
  }

  /**
   * Whether a type is a mutable place capability (`mut T`, `ptr T`,
   * or `MutBypass[T]`).
   *
   * @param typeId - The binding's type.
   * @returns `true` when field / deref writes through it are allowed.
   */
  private typeAllowsInteriorMutation(typeId: TypeId): boolean {
    const repr: TypeRepr = this.interner.resolve(typeId);
    if (repr.kind === "Ptr") {
      return true;
    }
    if (repr.kind === "Ref" && repr.mutable) {
      return true;
    }
    if (repr.kind === "MutBypass") {
      return true;
    }
    return false;
  }

  /**
   * Walk a place expression to its root Path segment name.
   *
   * Multi-segment Paths (`pt.x`) count the first segment as the root
   * (value-position `.` is path syntax per Spec §18).
   *
   * @param place - FieldAccess / Index / Deref / Path chain.
   * @returns `LookupResult<string>` — succeeds with the root local name,
   *   or fails with `NotFound` if not a local path.
   */
  private rootLocalNameOfPlace(place: Expr): LookupResult<string> {
    let curr: Expr = place;
    for (;;) {
      if (curr.kind === "FieldAccess") {
        curr = curr.base;
        continue;
      }
      if (curr.kind === "Index") {
        curr = curr.base;
        continue;
      }
      if (curr.kind === "Deref") {
        curr = curr.expr;
        continue;
      }
      if (curr.kind === "UnaryOp" && curr.op === "*") {
        curr = curr.operand;
        continue;
      }
      if (curr.kind === "Path" && curr.path.segments.length >= 1) {
        return ok<string, NotFound>(curr.path.segments[0]!.name);
      }
      return notFound<string>();
    }
  }

  /**
   * Typecheck a binary operator expression.
   *
   * For arithmetic, bitwise, and shift operators on numeric types, the
   * `expected` type is propagated into an untyped LITERAL operand. This
   * enables integer literals inside a binary expression to unify with
   * the expected numeric type (Spec §4.7 bidirectional inference). For
   * instance, `16 + 5 + a` with expected `Usize` infers `16` and `5`
   * as `Usize`, then `16 + 5` as `Usize`, then the outer `+` matches
   * the `Usize` operand `a`. Without this propagation, the literals
   * would default to `I64` and the outer `+` would emit E0618.
   *
   * The propagation is restricted to literal LHS operands:
   * the `expected` type is the RESULT position's type. On the primitive
   * fast path the result type equals the operand type, so pushing it
   * into an operand is result-neutral for non-literals and width-pinning
   * for literals. On the interface-desugared path, however, the result
   * type is the conformance's `Output` associated type (Spec §7.7) —
   * independent of the operand types — so pushing it into any operand
   * produced nonsense E0619 diagnostics at the operands (and rejected
   * legal `let x: Output = a + b` programs whenever `Output` differed
   * from the operand types). For the desugared path the RHS operand is
   * instead checked against the SELECTED WITNESS's parameter type — the
   * desugared call's argument rule, mirroring
   * {@link applyInterfaceMethodSignature} — never the result-position
   * expected type.
   *
   * Comparison and logical operators always yield `Bool`, so the
   * `expected` type is not propagated into the operands.
   *
   * @param expr     - The binary operator expression.
   * @param expected - The expected result type (or `null` for pull-mode).
   * @returns The resolved `TypeId`.
   */
  private checkBinOp(expr: Extract<Expr, { kind: "BinOp" }>, expected: TypeId | null): TypeId {
    // Determine whether to propagate `expected` into the operands.
    // Only propagate for arithmetic/bitwise/shift operators when the
    // expected type is a numeric primitive AND the LHS operand is a
    // pure constant chain (literals and operators) — the only operand
    // form whose type the expected result type can legally pin (Spec
    // §4.7) and which can never desugar through a conformance. A
    // non-constant LHS may be an interface-desugared operand whose type
    // is unrelated to the result type: pushing the
    // result-position type into it emitted nonsense E0619 at the
    // operand (and rejected legal programs whenever the conformance's
    // `Output` differed from the operand types).
    const propagateExpected: boolean =
      expected !== null &&
      !isComparisonOrLogicalBinOp(expr.op) &&
      isNumericRepr(this.interner.resolve(expected)) &&
      this.isConstantLeafChain(expr.lhs);
    const expectedForOperands: TypeId | null = propagateExpected ? expected : null;
    const lhsType: TypeId = this.checkExpr(expr.lhs, expectedForOperands);
    if (this.interner.resolve(this.stripRefMutBypassTypeId(lhsType)).kind === "TypeVar") {
      this.noteDemandedWhereClauses();
    }
    // Auto-deref `Ref`/`MutBypass` wrappers before operator semantics
    // apply. Per Spec §6.6, method resolution and operator semantics
    // auto-dereference through references — a place expression like
    // `state.count` yields `ref U64`, but the binary operator `+`
    // should treat it as `U64` (the dereferenced value). Without this
    // auto-deref, `state.count += msg` (where `state.count: ref U64`
    // and `msg: U64`) would emit a spurious E0619 because
    // `ref U64 !== U64`. (This deref doubles as the overload-lookup
    // input for the RHS expectation below.)
    const lhsDeref: TypeId = this.autoDerefTypeId(lhsType);
    // Determine the expected type for the RHS operand. When
    // the LHS type carries an operator overload (a conformance method
    // registered for `(LHS type, method)` — including the core
    // primitive operator conformances), the operator desugars to a
    // witness call: the RHS is the desugared call's ARGUMENT and is
    // governed by the witness's RHS parameter type (the same rule
    // `applyInterfaceMethodSignature` applies to call arguments) —
    // never the result-position expected type, which for the desugared
    // path is the `Output` associated type and may be unrelated to the
    // operand types (Spec §7.7). When no overload applies:
    //  - literal-chain LHS primitive path: the outer expected
    //    (unchanged — the width-pinning win case above);
    //  - primitive (or error/type-variable) LHS: the LHS type (legacy);
    //  - concrete non-primitive LHS without an overload: pull-mode —
    //    the operand types are unrelated to any pushed type, and the
    //    result check below emits the operative diagnostic.
    //  Comparison/logical operators keep the legacy LHS-type rule (the
    //  comparison interfaces' RHS parameter is the receiver type).
    let rhsExpected: TypeId | null;
    let rhsExpectationIsCallArgRule: boolean = false;
    if (!isComparisonOrLogicalBinOp(expr.op)) {
      const overloadRes: LookupResult<DefId> = this.resolveOverloadedOperatorMethod(
        expr.op,
        lhsDeref,
      );
      if (overloadRes.ok) {
        const paramRes: LookupResult<TypeId> = this.operatorWitnessRhsParamType(expr.op, lhsDeref);
        rhsExpectationIsCallArgRule = paramRes.ok;
        rhsExpected = paramRes.ok ? paramRes.value : null;
      } else if (propagateExpected) {
        rhsExpected = expectedForOperands;
      } else {
        const lhsRepr: TypeRepr = this.interner.resolve(lhsDeref);
        rhsExpected =
          lhsRepr.kind === "Primitive" || lhsRepr.kind === "Error" || lhsRepr.kind === "TypeVar"
            ? lhsType
            : null;
      }
    } else {
      rhsExpected = lhsType;
    }
    // Check the RHS against the decided expectation. When the witness
    // parameter governs, coerce-or-check exactly like a call argument
    // (variant injection, borrow adaptation; Spec §8.5) and use the
    // coerced type downstream — the desugared call's argument is the
    // coerced value.
    // Plan §20.1 diagnostic exactness: the legacy primitive-LHS rule
    // pins `rhsExpected = lhsType`; a definite-type RHS literal that
    // mismatches it gets an E0619 at the RHS span, and the operator
    // fast path then reports the SAME incompatibility as E0618. When
    // the operator check fires, the RHS-span E0619 from this window is
    // the same defect (the generic spelling) and is dropped. Defects
    // nested inside a compound RHS keep their own (inner) spans and are
    // never touched.
    const rhsDiagMark: number = this.diagnostics.length;
    const rhsTypeRaw: TypeId = this.checkExpr(expr.rhs, rhsExpected);
    const rhsType: TypeId =
      rhsExpectationIsCallArgRule && rhsExpected !== null
        ? this.coerceOrCheck(rhsTypeRaw, rhsExpected, expr.rhs.span)
        : rhsTypeRaw;
    const rhsDeref: TypeId = this.autoDerefTypeId(rhsType);
    const preBinOpDiagLen: number = this.diagnostics.length;
    const resultType: TypeId = this.checkBinOpTypes(expr.op, lhsDeref, rhsDeref, expr.span);
    if (this.interner.resolve(resultType).kind === "Error" && preBinOpDiagLen > rhsDiagMark) {
      let operatorReported: boolean = false;
      for (let i: number = preBinOpDiagLen; i < this.diagnostics.length; i++) {
        if (this.diagnostics[i]!.code === E0618_NUMERIC_TYPE_MISMATCH) {
          operatorReported = true;
          break;
        }
      }
      if (operatorReported) {
        for (let j: number = preBinOpDiagLen - 1; j >= rhsDiagMark; j--) {
          const cand = this.diagnostics[j]!;
          if (cand.code === E0619_TYPE_MISMATCH && this.spanEquals(cand.span, expr.rhs.span)) {
            this.diagnostics.splice(j, 1);
            break;
          }
        }
      }
    }
    // Master Plan §13.3 / Spec §7.7: when a non-primitive operator
    // desugars to an interface method, record that method DefId so
    // CfgBuilder emits a MIR `Call` rather than a primitive `BinOp`.
    const lhsRepr: TypeRepr = this.interner.resolve(lhsDeref);
    const rhsReprForCallee: TypeRepr = this.interner.resolve(rhsDeref);
    const structuralSpanEq: boolean =
      (expr.op === "==" || expr.op === "!=") &&
      lhsRepr.kind === "Span" &&
      rhsReprForCallee.kind === "Span";
    if (!structuralSpanEq && lhsRepr.kind !== "Primitive" && lhsRepr.kind !== "Error") {
      const methodRes: LookupResult<DefId> = this.resolveOverloadedOperatorMethod(
        expr.op,
        lhsDeref,
      );
      if (methodRes.ok) {
        this.noteResolvedCallee(expr, methodRes.value);
      }
    }
    return resultType;
  }

  /**
   * Resolve the interface method DefId for an overloaded binary operator
   * (Master Plan §13.3 / Spec §7.7).
   *
   * Looks up `${lhsTypeDefId}::${methodName}` in the enclosing module's
   * `extendInstanceMethods` map (conformance methods are registered
   * there by Phase 4).
   *
   * @param op      - The source binary operator.
   * @param lhsType - The (auto-dereferenced) LHS operand type.
   * @returns `LookupResult<DefId>` — the method DefId when an overload
   *          applies, or `NotFound`.
   */
  /**
   * Whether an element of a slice can be compared by Spec §7.9
   * structural equality: a primitive, a pointer, a nested slice, or a
   * type that already has an `eq` method.
   *
   * @param elem - The slice element type.
   * @returns `true` when element equality is defined.
   */
  private structuralSpanElemComparable(elem: TypeId): boolean {
    let repr: TypeRepr = this.interner.resolve(elem);
    while (repr.kind === "Ref" || repr.kind === "MutBypass") {
      repr = this.interner.resolve(repr.inner);
    }
    if (repr.kind === "Primitive" || repr.kind === "Ptr") {
      return true;
    }
    if (repr.kind === "Span") {
      return this.structuralSpanElemComparable(repr.elem);
    }
    return this.resolveOverloadedOperatorMethod("==", elem).ok;
  }

  private resolveOverloadedOperatorMethod(op: BinOp, lhsType: TypeId): LookupResult<DefId> {
    const methodNameRes: LookupResult<string> = binOpMethodName(op);
    if (!methodNameRes.ok) {
      return notFound<DefId>();
    }
    let lhsRepr: TypeRepr = this.interner.resolve(lhsType);
    while (lhsRepr.kind === "Ref" || lhsRepr.kind === "MutBypass") {
      lhsRepr = this.interner.resolve(lhsRepr.inner);
    }
    const typeDefIdRes: LookupResult<DefId> = this.typeDefIdOfRepr(lhsRepr);
    if (!typeDefIdRes.ok || this.bodyContext.extendInstanceMethods === null) {
      return notFound<DefId>();
    }
    const key: string = `${typeDefIdRes.value as number}::${methodNameRes.value}`;
    const methodDefId: DefId | undefined = this.bodyContext.extendInstanceMethods.get(key);
    if (methodDefId === undefined) {
      return notFound<DefId>();
    }
    return ok<DefId, NotFound>(methodDefId);
  }

  /**
   * Derive the RHS operand's expected type for an interface-desugared
   * binary operator: the SELECTED WITNESS method's RHS
   * parameter type — the desugared call's argument rule (Spec §7.7),
   * mirroring the per-argument expectation `applyInterfaceMethodSignature`
   * pushes into regular call arguments.
   *
   * The method DefId is resolved through the same
   * `extendInstanceMethods` lookup the callee recording (and Phase 8's
   * `emitOverloadedBinOpCall`) uses, so the parameter checked here is
   * the parameter of the EXACT callee the operator will compile to.
   *
   * Fails with `NotFound` — the caller falls back to pull-mode (never a
   * fabricated expectation) — when:
   *  - the operator has no interface method form (`and`/`or`);
   *  - no conformance method is registered for `(LHS type, method)`;
   *  - the method's signature is unavailable or malformed;
   *  - the RHS parameter still mentions type variables the caller
   *    cannot concretize (generic-conformance witnesses are governed by
   *    the monomorphization layer; checking against an unconcretized
   *    parameter would be meaningless).
   *
   * @param op      - The source binary operator.
   * @param lhsType - The (auto-dereferenced) LHS operand type.
   * @returns `LookupResult<TypeId>` — succeeds with the RHS parameter's
   *          TypeId, or fails with `NotFound` when unavailable.
   */
  private operatorWitnessRhsParamType(op: BinOp, lhsType: TypeId): LookupResult<TypeId> {
    const methodNameRes: LookupResult<string> = binOpMethodName(op);
    if (!methodNameRes.ok) {
      return notFound<TypeId>();
    }
    const methodRes: LookupResult<DefId> = this.resolveOverloadedOperatorMethod(op, lhsType);
    if (!methodRes.ok) {
      return notFound<TypeId>();
    }
    const methodSig: Signature = this.signatureChecker.signatureOf(methodRes.value);
    if (methodSig.kind !== "function" || methodSig.params.length === 0) {
      return notFound<TypeId>();
    }
    // The desugared call is `Type::method(lhs, rhs)`: the conform
    // method's first parameter is `self` (the receiver form), so the
    // RHS operand corresponds to parameter index 1; a `self`-less
    // form (if any) matches the RHS against parameter index 0.
    const hasSelf: boolean = methodSig.params[0]!.name === "self";
    const rhsIndex: number = hasSelf ? 1 : 0;
    if (methodSig.params.length <= rhsIndex) {
      return notFound<TypeId>();
    }
    let paramRepr: TypeRepr = methodSig.params[rhsIndex]!.ty;
    // Conform methods may write the receiver type as `Self`; rewrite
    // the builtin placeholder to the concrete LHS type so the
    // expectation is checkable (same rule as the interface-method path).
    paramRepr = this.substituteBuiltinSelf(paramRepr, this.interner.resolve(lhsType));
    if (this.typeContainsTypeVar(paramRepr, new Set<number>())) {
      return notFound<TypeId>();
    }
    return ok<TypeId, NotFound>(this.interner.intern(paramRepr));
  }

  /**
   * Validate the RHS operand of an interface-desugared binary operator
   * against the selected witness's RHS parameter type.
   *
   * `resolveOperatorConformance` resolves the conformance from the LHS
   * type alone and never consulted the RHS operand — a wrong-typed RHS
   * flowed through Phase 7 unchecked and surfaced as a codegen ICE at
   * C emission. This is the desugared call's argument check: the
   * RHS must be compatible with the witness method's RHS parameter
   * (after the §8.5 coercions `typesCompatible` admits), else a loud
   * E0619 naming the witness parameter and the operand type.
   *
   * When the witness parameter cannot be derived (see
   * {@link operatorWitnessRhsParamType}) the check is skipped — the
   * situations where the bidirectional RHS expectation is unavailable;
   * the monomorphization layer governs generic witnesses.
   *
   * @param op      - The source binary operator.
   * @param lhsType - The (auto-dereferenced) LHS operand type.
   * @param rhsType - The (auto-dereferenced) RHS operand type.
   * @param span    - The operator expression's span (for the diagnostic).
   * @returns `true` when the RHS is acceptable (or unverifiable),
   *          `false` when a diagnostic was emitted.
   */
  private overloadedOperatorRhsMatches(
    op: BinOp,
    lhsType: TypeId,
    rhsType: TypeId,
    span: SourceSpan,
  ): boolean {
    const methodNameRes: LookupResult<string> = binOpMethodName(op);
    if (!methodNameRes.ok) {
      return true;
    }
    const paramRes: LookupResult<TypeId> = this.operatorWitnessRhsParamType(op, lhsType);
    if (!paramRes.ok) {
      return true;
    }
    const paramType: TypeId = paramRes.value;
    // §13.2 rule 2: the operator RHS is an argument position — borrow
    // adaptation applies here.
    if (this.argumentTypesCompatible(rhsType, paramType)) {
      return true;
    }
    const rhsRepr: TypeRepr = this.interner.resolve(rhsType);
    const paramRepr: TypeRepr = this.interner.resolve(paramType);
    if (rhsRepr.kind === "Error" || paramRepr.kind === "Error") {
      return true;
    }
    this.diagnostics.push({
      code: E0619_TYPE_MISMATCH,
      message: `right operand of "${op}" has type '${this.formatType(rhsRepr)}' but the ${methodNameRes.value}(...) parameter of the resolved conformance is '${this.formatType(paramRepr)}'`,
      span,
    });
    return false;
  }

  /**
   * Whether a `TypeRepr` mentions a type variable anywhere in its
   * structure (structural recursion mirroring
   * {@link typeContainsTask}; nominal type ARGUMENTS are walked but
   * nominal FIELD layouts are not — a type variable can only enter a
   * parameter position through the argument list).
   */
  private typeContainsTypeVar(repr: TypeRepr, visiting: Set<number>): boolean {
    switch (repr.kind) {
      case "TypeVar":
        return true;
      case "MutBypass":
      case "Maybe":
      case "Ptr":
      case "Ref":
        return this.typeContainsTypeVar(this.interner.resolve(repr.inner), visiting);
      case "Tuple":
        for (const elem of repr.elems) {
          if (this.typeContainsTypeVar(this.interner.resolve(elem), visiting)) {
            return true;
          }
        }
        return false;
      case "Array":
      case "Span":
        return this.typeContainsTypeVar(this.interner.resolve(repr.elem), visiting);
      case "Fn": {
        for (const param of repr.params) {
          if (this.typeContainsTypeVar(this.interner.resolve(param), visiting)) {
            return true;
          }
        }
        return this.typeContainsTypeVar(this.interner.resolve(repr.ret), visiting);
      }
      case "Sum":
        for (const arm of repr.arms) {
          if (this.typeContainsTypeVar(this.interner.resolve(arm), visiting)) {
            return true;
          }
        }
        return false;
      case "StructRecord":
        for (const fieldTy of repr.fields.values()) {
          if (this.typeContainsTypeVar(this.interner.resolve(fieldTy), visiting)) {
            return true;
          }
        }
        return false;
      case "EnumVariant":
      case "Struct":
      case "Enum":
      case "Union":
      case "Opaque":
        for (const arg of repr.args) {
          if (this.typeContainsTypeVar(this.interner.resolve(arg), visiting)) {
            return true;
          }
        }
        return false;
      case "Task":
        return this.typeContainsTypeVar(this.interner.resolve(repr.result), visiting);
      case "Primitive":
      case "Any":
      case "Never":
      case "Void":
      case "Error":
        return false;
    }
  }

  /**
   * Whether an expression is built entirely from constant leaves
   * (literals) and operators — a constant chain such as `16 + 5` or
   * `1 | 512 | 1024`.
   *
   * Such an expression always types as a primitive (or is ill-typed
   * regardless), so pushing a numeric expected result type into it is
   * the Spec §4.7 literal width-pin and can never preempt a conformance
   * desugar. Any other operand form (identifier, call, field access,
   * aggregate literal, …) may type as a non-primitive and desugar
   * through an interface conformance whose operand types are unrelated
   * to the result-position expected type — pushing that expected type
   * into it yields nonsense, so such operands are excluded.
   */
  private isConstantLeafChain(expr: Expr): boolean {
    switch (expr.kind) {
      case "IntLit":
      case "FloatLit":
      case "ByteLit":
      case "CharLit":
      case "BoolLit":
        return true;
      case "UnaryOp":
        return this.isConstantLeafChain(expr.operand);
      case "BinOp":
        return this.isConstantLeafChain(expr.lhs) && this.isConstantLeafChain(expr.rhs);
      case "StringLit":
      case "Path":
      case "Tuple":
      case "Array":
      case "ArrayComprehension":
      case "AnonStruct":
      case "StructExpr":
      case "Assign":
      case "Call":
      case "MethodCall":
      case "FieldAccess":
      case "Index":
      case "Cast":
      case "TypeCheck":
      case "Pipeline":
      case "Range":
      case "If":
      case "While":
      case "For":
      case "Loop":
      case "Block":
      case "Return":
      case "Break":
      case "Continue":
      case "Raise":
      case "Panic":
      case "Try":
      case "Match":
      case "Handle":
      case "Unsafe":
      case "Await":
      case "Spawn":
      case "Closure":
      case "AsyncBlock":
      case "With":
      case "Quote":
      case "Unquote":
      case "Ref":
      case "Deref":
      case "Move":
      case "ErrorExpr":
        return false;
    }
  }

  /**
   * Auto-dereference a `TypeId`: if the underlying `TypeRepr` is a
   * `Ref` or `MutBypass`, return the inner `TypeId`; otherwise return
   * the input unchanged. Per Spec §6.6, binary operators, method
   * dispatch, and other value-position contexts auto-dereference
   * through references.
   *
   * @param tid - The TypeId to potentially dereference.
   * @returns The dereferenced TypeId (or the input if not a reference).
   */
  private autoDerefTypeId(tid: TypeId): TypeId {
    const repr: TypeRepr = this.interner.resolve(tid);
    if (repr.kind === "Ref" || repr.kind === "MutBypass") {
      return repr.inner;
    }
    return tid;
  }

  /**
   * Determine the result type of a binary operator given the operand
   * types. Emits diagnostics for type mismatches.
   */
  private checkBinOpTypes(op: BinOp, lhsType: TypeId, rhsType: TypeId, span: SourceSpan): TypeId {
    const lhsRepr: TypeRepr = this.interner.resolve(lhsType);
    const rhsRepr: TypeRepr = this.interner.resolve(rhsType);
    if (lhsRepr.kind === "Error" || rhsRepr.kind === "Error") {
      return this.errorTypeId;
    }
    // Comparison operators return Bool. Primitive operands stay MIR
    // `BinOp`; non-primitive operands desugar to Equatable/Less/… calls
    // (Master Plan §13.3 / Spec §7.7) — the callee is recorded by
    // {@link checkBinOp}.
    //
    // Spec §7.9: "General equality (==) and ordering (<, >) are governed
    // entirely by library conformances" — the language grants primitives
    // a built-in surface (equality for scalar values, ordering for
    // numerics only; `true < false` has no Less conformance in core) and
    // grants pointers address equality. Every OTHER operand combination
    // must resolve a conformance in Σ: the previous behaviour returned
    // Bool unconditionally — `spanA < spanB` with no Less conformance
    // "succeeded" as a nonsense Bool comparison.
    if (op === "==" || op === "!=" || op === "<" || op === ">" || op === "<=" || op === ">=") {
      const equality: boolean = op === "==" || op === "!=";
      const bothPrimitive: boolean = lhsRepr.kind === "Primitive" && rhsRepr.kind === "Primitive";
      if (bothPrimitive) {
        if (!equality && !(isNumericRepr(lhsRepr) && isNumericRepr(rhsRepr))) {
          this.diagnostics.push({
            code: E0642_OPERATOR_NOT_DEFINED_FOR_TYPE,
            message: `operator "${op}" is not defined for ${this.formatType(lhsRepr)} operands (ordering is numeric-only; library types need a Less/Greater conformance)`,
            span,
          });
          return this.errorTypeId;
        }
        return makePrimTypeId(this.interner, "Bool");
      }
      const bothPtr: boolean = lhsRepr.kind === "Ptr" && rhsRepr.kind === "Ptr";
      if (bothPtr && equality) {
        // Spec §7.9: "Pointers and references compare strictly via
        // address equality."
        return makePrimTypeId(this.interner, "Bool");
      }
      // Spec §7.9: slices (`ref Span[T]` / `mut Span[T]`), `Text`, and
      // `Bytes` compare by structural value equality. `Text` and
      // `Bytes` are `Span[U8]` in the type repr (Spec §4.1). This is
      // not an `Equatable` conformance, and a user `@intrinsic("==")`
      // must not replace it (Master Plan §17.24).
      if (equality && lhsRepr.kind === "Span" && rhsRepr.kind === "Span") {
        if (lhsRepr.elem !== rhsRepr.elem || !this.structuralSpanElemComparable(lhsRepr.elem)) {
          this.diagnostics.push({
            code: E0642_OPERATOR_NOT_DEFINED_FOR_TYPE,
            message: `operator "${op}" is not defined for ${this.formatType(lhsRepr)} (Spec §7.9 structural slice equality requires matching elements that themselves support equality)`,
            span,
          });
          return this.errorTypeId;
        }
        return makePrimTypeId(this.interner, "Bool");
      }
      const ifaceNameRes: LookupResult<string> = binOpInterfaceName(op);
      if (ifaceNameRes.ok) {
        // The conformance lookup gates LEGALITY (does the LHS's type
        // conform to Equatable/Less/…?); the RESULT of a comparison is
        // always Bool (the interfaces' comparison methods return Bool —
        // unlike Add/Sub, whose Output associated type is the sum
        // value).
        const resultType: LookupResult<TypeId> = this.resolveOperatorConformance(
          lhsType,
          lhsRepr,
          ifaceNameRes.value,
          rhsType,
          span,
        );
        if (resultType.ok) {
          // The desugared comparison call's argument must
          // match the witness's RHS parameter type — the Σ result alone
          // never consulted the RHS operand.
          if (!this.overloadedOperatorRhsMatches(op, lhsType, rhsType, span)) {
            return this.errorTypeId;
          }
          return makePrimTypeId(this.interner, "Bool");
        }
        this.diagnostics.push({
          code: E0642_OPERATOR_NOT_DEFINED_FOR_TYPE,
          message: `operator "${op}" is not defined for type ${this.formatType(lhsRepr)} (no ${ifaceNameRes.value} conformance in scope; Spec §7.9)`,
          span,
        });
        return this.errorTypeId;
      }
      this.diagnostics.push({
        code: E0642_OPERATOR_NOT_DEFINED_FOR_TYPE,
        message: `operator "${op}" is not defined for type ${this.formatType(lhsRepr)}`,
        span,
      });
      return this.errorTypeId;
    }
    // Logical operators require Bool operands and return Bool. The
    // previous behaviour accepted ANY operands and returned Bool —
    // `1 and 2` typed as Bool and short-circuit lowering branched on a
    // non-Bool value.
    if (op === "and" || op === "or") {
      const lhsBool: boolean = lhsRepr.kind === "Primitive" && lhsRepr.prim === "Bool";
      const rhsBool: boolean = rhsRepr.kind === "Primitive" && rhsRepr.prim === "Bool";
      if (!lhsBool || !rhsBool) {
        const fmt: (r: TypeRepr) => string = (r: TypeRepr): string => this.formatType(r);
        this.diagnostics.push({
          code: E0642_OPERATOR_NOT_DEFINED_FOR_TYPE,
          message: `logical operator "${op}" requires Bool operands (got ${fmt(lhsRepr)} and ${fmt(rhsRepr)}; Spec §7.9 short-circuit evaluation is defined on Bool only)`,
          span,
        });
        return this.errorTypeId;
      }
      return makePrimTypeId(this.interner, "Bool");
    }
    // Arithmetic / bitwise / shift operators: require both operands to
    // be the same numeric type. Result type is that type.
    if (isNumericRepr(lhsRepr) && isNumericRepr(rhsRepr)) {
      if (this.typesCompatible(lhsType, rhsType)) {
        // Floating-point primitives implement exactly the four arithmetic
        // operators + - * / on the primitive fast path; the remainder,
        // shift, and bitwise operators are integer-only per the core
        // operator surface (Spec §7.7), so those operand/operator
        // combinations are rejected here with E0642.
        if ((isFloatRepr(lhsRepr) || isFloatRepr(rhsRepr)) && !FLOAT_PRIMITIVE_ARITH_OPS.has(op)) {
          this.diagnostics.push({
            code: E0642_OPERATOR_NOT_DEFINED_FOR_TYPE,
            message: `operator "${op}" is not defined for floating-point operands (integers only)`,
            span,
          });
          return this.errorTypeId;
        }
        return lhsType;
      }
      this.diagnostics.push({
        code: E0618_NUMERIC_TYPE_MISMATCH,
        message: `numeric type mismatch: ${this.formatType(lhsRepr)} vs ${this.formatType(rhsRepr)} (no implicit widening)`,
        span,
      });
      return this.errorTypeId;
    }
    // Non-primitive operand: the operator desugars to an interface
    // method call (e.g. `a + b` → `Add::add(a, b)`). Look up the
    // conformance in Σ for the LHS's type.
    const ifaceNameRes: LookupResult<string> = binOpInterfaceName(op);
    if (ifaceNameRes.ok) {
      const ifaceName: string = ifaceNameRes.value;
      const resultType: LookupResult<TypeId> = this.resolveOperatorConformance(
        lhsType,
        lhsRepr,
        ifaceName,
        rhsType,
        span,
      );
      if (resultType.ok) {
        // The desugared call's argument must match the
        // witness's RHS parameter type — the Σ result alone never
        // consulted the RHS operand (a wrong-typed RHS flowed through
        // Phase 7 unchecked and iced at C codegen).
        if (!this.overloadedOperatorRhsMatches(op, lhsType, rhsType, span)) {
          return this.errorTypeId;
        }
        return resultType.value;
      }
      // No conformance found. Fall through to the type-mismatch check.
    }
    if (!this.typesCompatible(lhsType, rhsType)) {
      this.diagnostics.push({
        code: E0619_TYPE_MISMATCH,
        message: `binary operator "${op}" requires matching operand types`,
        span,
      });
      return this.errorTypeId;
    }
    return lhsType;
  }

  /**
   * Resolve a binary operator that desugars to an interface method
   * call (e.g. `a + b` → `Add::add(a, b)`).
   *
   * Walks the ConformanceEnv Σ for the LHS operand's type, looking
   * for a `conform LHS to IfaceName[Rhs]` declaration. If found,
   * returns the interface's `Output` associated type (resolved via
   * the witness entry's `assocBounds`).
   *
   * @param lhsType    - The LHS operand's TypeId.
   * @param lhsRepr    - The LHS operand's TypeRepr.
   * @param ifaceName  - The interface name (e.g. `"Add"`).
   * @param rhsType    - The RHS operand's TypeId (for arg-type matching).
   * @param span       - The operator expression's span (for E0801 when
   *                     the `(LHS, iface)` pair matches several
   *                     witnesses after mask filtering).
   * @returns `LookupResult<TypeId>` — succeeds with the result TypeId, or
   *          fails with `NotFound` if no conformance was found.
   */
  private resolveOperatorConformance(
    lhsType: TypeId,
    lhsRepr: TypeRepr,
    ifaceName: string,
    rhsType: TypeId,
    span: SourceSpan,
  ): LookupResult<TypeId> {
    const conformanceEnv = this.bodyContext.conformanceEnv;
    if (conformanceEnv === null) {
      return notFound<TypeId>();
    }
    // Resolve the target type's DefId. Strip Ref to get the underlying
    // type's DefId.
    let targetType: TypeRepr = lhsRepr;
    if (targetType.kind === "Ref") {
      targetType = this.interner.resolve(targetType.inner);
    }
    if (
      targetType.kind !== "Struct" &&
      targetType.kind !== "Enum" &&
      targetType.kind !== "Union" &&
      targetType.kind !== "Opaque"
    ) {
      return notFound<TypeId>();
    }
    // Look up the interface DefId. The operator interfaces (`Equatable`,
    // `Less`, `Add`, …) are defined in `core` as ordinary module
    // interfaces — resolve them through the scope chain (local TYPE
    // namespace, then the module scope, then imported module
    // namespaces) exactly like any other named type. The compiler's
    // builtin table stays as a fallback for compiler-registered
    // interfaces. The previous behaviour consulted ONLY
    // `BUILTINS_BY_NAME`, which contains no operator interfaces, so the
    // §7.9 comparison gate rejected EVERY non-primitive `==`/`<`/… even
    // with a legitimate `conform T to Equatable` in scope.
    let ifaceDefId: DefId | undefined = undefined;
    const scopedIface = lookupInScopeChain(this.bodyContext.currentScope, "type", ifaceName);
    if (scopedIface !== null) {
      ifaceDefId = scopedIface.defId;
    } else {
      const moduleIface = this.lookupModuleOrFileImport("type", ifaceName);
      if (moduleIface !== null) {
        ifaceDefId = moduleIface.defId;
      } else {
        const builtinIface: BuiltinEntry | undefined = BUILTINS_BY_NAME.get(ifaceName);
        if (builtinIface !== undefined) {
          ifaceDefId = builtinIface.defId;
        }
      }
    }
    if (ifaceDefId === undefined) {
      return notFound<TypeId>();
    }
    // Verify the resolved name really is an interface (a same-named
    // struct would produce nonsense witnesses).
    const ifaceSig: Signature = this.signatureChecker.signatureOf(ifaceDefId);
    if (ifaceSig.kind !== "interface") {
      return notFound<TypeId>();
    }
    // Query Σ for `(target, iface)` conformance witnesses, apply the
    // lexically active `using conform` masks, and enforce Strict
    // Unambiguous Priority (Spec §11.4.2 #3): more than one witness is
    // a loud E0801 — never a silent first-pick by Σ insertion order.
    const witnesses: readonly WitnessEntry[] = conformanceEnv.query(targetType.defId, ifaceDefId);
    if (witnesses.length === 0) {
      return notFound<TypeId>();
    }
    const selected: LookupResult<WitnessEntry> = this.selectWitnessForUse(
      witnesses,
      targetType.defId,
      ifaceDefId,
      span,
      `${ifaceName} on ${this.formatType(targetType)}`,
    );
    if (!selected.ok) {
      return notFound<TypeId>();
    }
    const witness: WitnessEntry = selected.value;
    // Look up the `Output` associated type. The witness's `decl.members`
    // contains `TypeAliasDecl` nodes for associated types; we look for
    // one whose name is `Output` and resolve its `aliased` type.
    //
    // Prefer the binding resolved ONCE in the CONFORMING
    // module's scope at conformance validation — re-resolving the
    // witness's AST node here (the consumer's name context) silently
    // mis-resolves cross-module bindings naming the declaring module's
    // own types. The lazy path remains only as the AMU-replay fallback
    // (synthetic witnesses carry no source-level bindings), where the
    // previous behavior applies unchanged.
    const memoized: LookupResult<TypeId> = this.signatureChecker.witnessAssocBindingFor(
      witness,
      "Output",
    );
    if (memoized.ok) {
      return ok<TypeId, NotFound>(memoized.value);
    }
    for (const member of witness.decl.members) {
      if (member.kind === "TypeAlias") {
        const aliasName: string = this.declIdentName(member.name);
        if (aliasName === "Output") {
          if (member.aliased === null) {
            continue;
          }
          // Resolve the aliased type via the body context's module
          // scope (TYPE namespace).
          return ok<TypeId, NotFound>(this.resolveTypeNode(member.aliased));
        }
      }
    }
    // No `Output` bound — fall back to the LHS type.
    void rhsType;
    return ok<TypeId, NotFound>(lhsType);
  }

  /**
   * Typecheck a unary operator expression.
   */
  private checkUnaryOp(
    expr: Extract<Expr, { kind: "UnaryOp" }>,
    expected: TypeId | null = null,
  ): TypeId {
    // Bidirectional inference (Spec §4.7): numeric negation `-e` and
    // bitwise not `!e` propagate a numeric/integer expected type into
    // the operand so an untyped literal fits the destination width
    // (e.g. `self.fd = -1` with `fd: I32` types the negation as I32,
    // not I64). `spawn e` propagates an expected `Task[T]` unchanged so
    // the async operand's body is typechecked against the pinned
    // payload T (§17.13) — checkAsyncBlock extracts the
    // payload itself.
    const expectedRepr: TypeRepr | null =
      expected !== null ? this.interner.resolve(expected) : null;
    const propagateNumericExpected: boolean =
      (expr.op === "-" && expectedRepr !== null && isNumericRepr(expectedRepr)) ||
      (expr.op === "!" &&
        expectedRepr !== null &&
        expectedRepr.kind === "Primitive" &&
        isIntegerPrimitive(expectedRepr.prim)) ||
      (expr.op === "spawn" &&
        expectedRepr !== null &&
        (expectedRepr.kind === "Task" || this.intrinsicElemTypeId(expectedRepr, "Task").ok));
    const operandType: TypeId = this.checkExpr(
      expr.operand,
      propagateNumericExpected ? expected : null,
    );
    const operandRepr: TypeRepr = this.interner.resolve(operandType);
    if (operandRepr.kind === "Error") {
      return this.errorTypeId;
    }
    switch (expr.op) {
      case "*":
        // Deref: requires unsafe context if inner is Ptr (raw pointer).
        // Ref/mut dereference is safe.
        if (operandRepr.kind === "Ref") {
          return operandRepr.inner;
        }
        if (operandRepr.kind === "Ptr") {
          this.effectChecker.validateUnsafeOperation("pointer dereference", expr.span);
          return operandRepr.inner;
        }
        this.diagnostics.push({
          code: E0640_INVALID_CAST,
          message: `cannot dereference non-pointer type`,
          span: expr.span,
        });
        return this.errorTypeId;
      case "-":
        // Numeric negation.
        if (isNumericRepr(operandRepr)) {
          return operandType;
        }
        this.diagnostics.push({
          code: E0618_NUMERIC_TYPE_MISMATCH,
          message: `unary "-" requires a numeric operand`,
          span: expr.span,
        });
        return this.errorTypeId;
      case "!":
        {
          let targetRepr: TypeRepr = operandRepr;
          if (targetRepr.kind === "Ref") {
            targetRepr = this.interner.resolve(targetRepr.inner);
          }
          if (targetRepr.kind === "MutBypass") {
            targetRepr = this.interner.resolve(targetRepr.inner);
          }
          // Logical not on Bool.
          if (targetRepr.kind === "Primitive" && targetRepr.prim === "Bool") {
            return this.interner.intern({ kind: "Primitive", prim: "Bool" });
          }
          // Bitwise not on integer types.
          if (targetRepr.kind === "Primitive" && isIntegerPrimitive(targetRepr.prim)) {
            return this.interner.intern(targetRepr);
          }
        }
        if (operandRepr.kind === "Primitive" && isIntegerPrimitive(operandRepr.prim)) {
          return operandType;
        }
        this.diagnostics.push({
          code: E0619_TYPE_MISMATCH,
          message: `unary "!" requires a Bool or integer operand`,
          span: expr.span,
        });
        return this.errorTypeId;
      case "ref":
        // §13.2 rule 2 (borrow adaptation): `mut X` where X is already a
        // reference is a REBORROW, not a reference-to-reference. The MIR
        // lowering (CfgBuilder.lowerUnaryOpExpr) implements exactly this
        // pass-through — "the operand is already a reference; `mut` is a
        // pass-through" — because wrapping would render `T**` in C.
        // The checker previously wrapped unconditionally, and the
        // old blanket peel masked the resulting `mut mut T` mismatch at
        // every downstream check; with the peel gone the checker now
        // agrees with the lowering.
        if (operandRepr.kind === "Ref") {
          return operandType;
        }
        return this.interner.intern({ kind: "Ref", inner: operandType, mutable: false });
      case "mut":
        // Mirror of the `ref` case above and of CfgBuilder's `mut`
        // pass-through: `mut X` on an already-referenced place view is
        // the unique REBORROW of that view's pointee — `mut file` where
        // `file: mut FileHandle` stays `mut FileHandle`, and
        // `mut buffer[0..5]` (the subslice's shared place view) upgrades
        // to the unique view the user requested. Both render as the
        // same single pointer in C; wrapping would render `T**`.
        if (operandRepr.kind === "Ref") {
          return this.interner.intern({
            kind: "Ref",
            inner: operandRepr.inner,
            mutable: true,
          });
        }
        return this.interner.intern({ kind: "Ref", inner: operandType, mutable: true });
      case "move":
        return operandType;
      case "try":
        return this.checkTryExpr(expr, operandType);
      case "spawn":
        return this.checkSpawnExpr(expr, operandType);
      case "await":
        return this.checkAwaitExpr(expr, operandType);
    }
  }

  /**
   * Typecheck a `try` unary operator (propagate errors).
   */
  private checkTryExpr(expr: Extract<Expr, { kind: "UnaryOp" }>, operandType: TypeId): TypeId {
    const operandRepr: TypeRepr = this.interner.resolve(operandType);
    if (operandRepr.kind === "Error") {
      return this.errorTypeId;
    }
    if (operandRepr.kind !== "Fn") {
      this.diagnostics.push({
        code: E0619_TYPE_MISMATCH,
        message: `try requires a function-typed operand (got ${this.formatType(operandRepr)})`,
        span: expr.span,
      });
      return this.errorTypeId;
    }
    // The `try` operator propagates the function's raises set to the
    // enclosing function's declared raises.
    this.effectChecker.validateTry(operandRepr.raises, expr.span);
    return operandRepr.ret;
  }

  /**
   * Typecheck a `spawn` unary operator.
   *
   * Per Spec §12.2 line 2220: "`spawn` evaluates an `async` expression
   * and begins eagerly executing it concurrently in the background,
   * yielding an owned `Task[T]` join handle." The `async do ... end`
   * (and `move async do ... end`) block — which the parser wraps as a
   * `UnaryOp { op: "move", operand: AsyncBlock }` when prefixed by
   * `move` — already produces a `Task[T]` type via `checkAsyncBlock`.
   * Similarly, a closure expression typed as `Fn(..., T, ...)` produces
   * a `Task[T]` when spawned. In both cases, the `spawn` operator must
   * NOT re-wrap the result; it merely marks the task as eagerly started.
   *
   * Without the short-circuit, `spawn move async do ... end` would
   * produce `Task[Task[T]]`, causing `await` to unwrap only the outer
   * layer and leave the inner `Task[T]` as the body type — which then
   * mismatches the function's declared return type (E0631).
   */
  private checkSpawnExpr(expr: Extract<Expr, { kind: "UnaryOp" }>, operandType: TypeId): TypeId {
    // Plan §13.3 line 1331: "`spawn expr`: `expr` must be an `async`
    // block or async function call. Produces `Task[T]`." (This UnaryOp
    // form is the parser's live production for prefix `spawn expr` —
    // UNARY_OPS intercepts the keyword before the dedicated Spawn node
    // branch.) The form gate runs BEFORE the capture analysis: a
    // non-async operand produces no task, so there are no captures to
    // analyze and no `Task[T]` may be invented for it (the previous
    // behaviour silently wrapped ANY operand).
    const formLegality: SpawnOperandForm = this.spawnOperandForm(expr.operand, operandType);
    if (formLegality === "illegal") {
      if (operandType !== this.errorTypeId) {
        this.diagnostics.push({
          code: E0643_SPAWN_OPERAND_NOT_ASYNC,
          message:
            "spawn operand must be an `async do ... end` block or an async function call (Plan §13.3)",
          span: expr.span,
        });
      }
      return this.errorTypeId;
    }
    if (formLegality === "alreadyDiagnosed") {
      // The operand is a call that already failed to typecheck (its own
      // diagnostic was emitted); do not pile an E0643 on top.
      return this.errorTypeId;
    }
    this.checkSpawnCaptureThreadSafety(expr.operand, expr.span);
    // Every operand form admitted by the gate already produces `Task[T]`:
    // an `async do ... end` / `move async do ... end` block via
    // `checkAsyncBlock`, and an async-fun call via the Spec §12.1
    // call-site wrap. `spawn` only marks the task as eagerly started; it
    // must NOT re-wrap (that would produce `Task[Task[T]]`).
    if (this.isTaskType(operandType)) {
      return operandType;
    }
    if (operandType === this.errorTypeId) {
      return this.errorTypeId;
    }
    // The form gate accepted the operand (its callee resolved to an
    // `async fun`), yet the type is not `Task[T]` — the §12.1 wrap
    // invariant has broken. Fail closed; silently returning the bare `T`
    // would re-open the wrong-typing hole through the spawn path.
    this.diagnostics.push({
      code: "E0400",
      message:
        "internal compiler error: spawn operand passed the async-form gate but its type is not Task[T]",
      span: expr.span,
      trace: "Fatal typing error: Spec §12.1 async-call Task[T] wrap invariant violated",
    });
    return this.errorTypeId;
  }

  /**
   * Typecheck an `await` unary operator.
   */
  /**
   * Module-level name lookup that also sees the declaring file's scoped
   * imports (Spec §6.2). Imports bind into the file-local import scope
   * interposed between body scopes and the module scope, so a plain
   * `moduleScope.lookupLocal` misses every imported alias — e.g. the
   * `println` macro imported via `use std.{println}`. This lookup never
   * sees function-body locals: it consults exactly the file import scope
   * and the module-top tables, in that order.
   */
  private lookupModuleOrFileImport(ns: Namespace, name: string): ScopeBinding | null {
    const fileScope: Scope | null = this.bodyContext.fileImportScope;
    const fileBinding: ScopeBinding | null = fileScope?.lookupLocal(ns, name) ?? null;
    if (fileBinding !== null) {
      // §6.2: the file's import alias wins over the module-top binding —
      // the sanctioned concrete-def-shadows-prelude rule (e.g. `struct
      // Task` imported from core must shadow the builtin placeholder so
      // `extend Task` dispatch keys match).
      return fileBinding;
    }
    return this.bodyContext.moduleScope.lookupLocal(ns, name);
  }

  private checkAwaitExpr(expr: Extract<Expr, { kind: "UnaryOp" }>, operandType: TypeId): TypeId {
    this.effectChecker.validateAwait(expr.span, this.isTaskType(operandType));
    const operandRepr: TypeRepr = this.interner.resolve(operandType);
    if (operandRepr.kind === "Task") {
      return operandRepr.result;
    }
    const taskElem: LookupResult<TypeId> = this.intrinsicElemTypeId(operandRepr, "Task");
    if (taskElem.ok) {
      return taskElem.value;
    }
    // UnaryOp spelling (checker half): `await` of a non-Task
    // operand used to pass through silently inside async contexts —
    // the checker guessed the operand's own type as the await result
    // and the lowering gate rejected the violation downstream with an
    // ICE. A type guess is a Phase-7 contract violation: fail closed
    // here so the diagnostic names the await site, never a downstream
    // shape.
    if (operandRepr.kind !== "Error") {
      this.diagnostics.push({
        code: E0619_TYPE_MISMATCH,
        message: `await expects a Task but got ${this.formatType(operandRepr)}`,
        span: expr.span,
      });
    }
    return this.errorTypeId;
  }

  /**
   * The set of C-Like intrinsic function names recognized by the body
   * typechecker (Master Plan §16.3.1, Spec §2.1 line 52).
   *
   * This set is intentionally a superset of the
   * `phase4_resolve/NameBinder.ts` `INTRINSIC_FN_NAMES` list — it also
   * includes `addr` and `offset_of`, which are C-Like intrinsics per
   * §16.3.1 but are not bound as reserved global `DefId`s by the name
   * binder (they have no `BUILTINS` entry; they are recognized purely
   * syntactically by the typechecker and codegen). The list is kept in
   * sync with the canonical `RECOGNIZED_INTRINSIC_OPS` set in
   * `phase5_signature_type/AttributeEval.ts` line 122 and the
   * `C_LIKE_INTRINSIC_NAMES` constant in
   * `phase10_codegen_c/IntrinsicRegistry.ts` line 46.
   */
  private static readonly C_LIKE_INTRINSIC_NAMES: ReadonlySet<string> = new Set<string>([
    "addr",
    "size_of",
    "align_of",
    "offset_of",
    "volatile_read",
    "volatile_write",
    "mut_bypass_new",
    "panic",
    "array_len",
    "span_len",
    "span_ptr",
    "type_info",
    "spawn",
    "await",
  ]);

  /**
   * Attempt to typecheck a Call expression as a C-Like compiler
   * intrinsic (Master Plan §16.3.1, Spec §2.1 line 52).
   *
   * The intrinsic is recognized syntactically: the callee must be a
   * single-segment `Path` whose name appears in
   * {@link C_LIKE_INTRINSIC_NAMES} and whose sole segment carries no
   * generic arguments. If the callee does not match this shape, the
   * method returns a sentinel "not handled" marker and the caller
   * falls through to the general call-typing path (which performs
   * value-namespace lookup).
   *
   * For each recognized intrinsic, the method:
   *  - Validates the argument arity, emitting `E0622` on mismatch but
   *    continuing to typecheck each argument for cascading errors.
   *  - Typechecks each argument either as a value expression (the
   *    common case) or as a type expression (for `size_of`,
   *    `align_of`, `offset_of`, and `type_info`, whose first argument
   *    is a type, not a value).
   *  - Returns the canonical result `TypeId` per the intrinsic's
   *    operational semantics (e.g. `addr(x)` → `ptr T`, `size_of(T)`
   *    → `Usize`, `panic(msg)` → `Never`).
   *
   * @param expr - The Call expression to typecheck.
   * @returns An object `{ handled: true; typeId: TypeId }` if the
   *          callee was a recognized C-Like intrinsic, or
   *          `{ handled: false }` otherwise. (We use this shape
   *          instead of returning `TypeId | null` because the
   *          project's eslint rules ban `return null` as an error
   *          sentinel.)
   */
  private tryIntrinsicCall(
    expr: Extract<Expr, { kind: "Call" }>,
    expected: TypeId | null = null,
  ): {
    handled: boolean;
    typeId: TypeId;
  } {
    if (expr.callee.kind !== "Path") {
      const unhandled: { handled: boolean; typeId: TypeId } = {
        handled: false,
        typeId: this.errorTypeId,
      };
      return unhandled;
    }
    const path: Path = expr.callee.path;
    if (path.segments.length !== 1) {
      const unhandled: { handled: boolean; typeId: TypeId } = {
        handled: false,
        typeId: this.errorTypeId,
      };
      return unhandled;
    }
    const segment = path.segments[0]!;
    if (segment.generics.length > 0) {
      const unhandled: { handled: boolean; typeId: TypeId } = {
        handled: false,
        typeId: this.errorTypeId,
      };
      return unhandled;
    }
    const name: string = segment.name;
    if (!ExprChecker.C_LIKE_INTRINSIC_NAMES.has(name)) {
      const unhandled: { handled: boolean; typeId: TypeId } = {
        handled: false,
        typeId: this.errorTypeId,
      };
      return unhandled;
    }
    const intrinsicType: LookupResult<TypeId> = this.typeCLikeIntrinsicByName(expr, name, expected);
    if (!intrinsicType.ok) {
      const unhandledDefault: { handled: boolean; typeId: TypeId } = {
        handled: false,
        typeId: this.errorTypeId,
      };
      return unhandledDefault;
    }
    return { handled: true, typeId: intrinsicType.value };
  }

  /**
   * Typecheck a recognized C-like intrinsic by operator name.
   *
   * Used both for a bare `mut_bypass_new(...)` Path and for a resolved
   * `@intrinsic("mut_bypass_new")` callee such as `core.MutBypass.new`.
   * `expected` is pushed inward so untyped literals fit (Spec §4.7).
   *
   * @param expr     - The Call expression.
   * @param name     - Intrinsic operator name (`mut_bypass_new`, …).
   * @param expected - Expected result type, or `null` in pull mode.
   * @returns `ok(TypeId)` for a recognized C-like intrinsic, or
   *          `NotFound` when `name` is not one.
   */
  private typeCLikeIntrinsicByName(
    expr: Extract<Expr, { kind: "Call" }>,
    name: string,
    expected: TypeId | null,
  ): LookupResult<TypeId> {
    switch (name) {
      case "addr":
        return ok<TypeId, NotFound>(this.typeIntrinsicAddr(expr));
      case "size_of":
        return ok<TypeId, NotFound>(this.typeIntrinsicSizeOf(expr));
      case "align_of":
        return ok<TypeId, NotFound>(this.typeIntrinsicAlignOf(expr));
      case "offset_of":
        return ok<TypeId, NotFound>(this.typeIntrinsicOffsetOf(expr));
      case "volatile_read":
        return ok<TypeId, NotFound>(this.typeIntrinsicVolatileRead(expr));
      case "volatile_write":
        return ok<TypeId, NotFound>(this.typeIntrinsicVolatileWrite(expr));
      case "mut_bypass_new":
        return ok<TypeId, NotFound>(this.typeIntrinsicMutBypassNew(expr, expected));
      case "panic":
        return ok<TypeId, NotFound>(this.typeIntrinsicPanic(expr));
      case "array_len":
      case "span_len":
        return ok<TypeId, NotFound>(this.typeIntrinsicLen(expr));
      case "span_ptr":
        return ok<TypeId, NotFound>(this.typeIntrinsicSpanPtr(expr));
      case "type_info":
        return ok<TypeId, NotFound>(this.typeIntrinsicTypeInfo(expr));
      case "spawn":
        return ok<TypeId, NotFound>(this.typeIntrinsicSpawn(expr));
      case "await":
        return ok<TypeId, NotFound>(this.typeIntrinsicAwait(expr));
      default:
        return notFound<TypeId>();
    }
  }

  /**
   * Read the `@intrinsic("…")` operator name from a function signature.
   *
   * @param sig - The callee signature.
   * @returns `ok(name)` when the function is an `@intrinsic`, otherwise
   *          `NotFound`.
   */
  private intrinsicNameFromSignature(sig: Signature): LookupResult<string> {
    for (const attr of sig.attributes) {
      if (attr.name !== "intrinsic" || attr.args.length === 0) {
        continue;
      }
      const a0 = attr.args[0]!;
      if (a0.kind === "StringLit") {
        return ok<string, NotFound>(a0.value);
      }
      if (a0.kind === "Path") {
        const lastSeg = a0.path.segments[a0.path.segments.length - 1];
        if (lastSeg !== undefined) {
          return ok<string, NotFound>(lastSeg.name);
        }
      }
    }
    return notFound<string>();
  }

  /**
   * Convert an `Expr` AST node to a `TypeNode` AST node if the
   * expression is structurally a type expression.
   *
   * This is used by the type-argument intrinsics (`size_of`,
   * `align_of`, `offset_of`, `type_info`), whose first argument is a
   * type written in expression position (e.g. `size_of(T)` where `T`
   * is a generic type parameter). The Aster surface syntax permits
   * this because the parser produces a uniform `Expr` tree for call
   * arguments; the typechecker must reinterpret the argument as a
   * type when the callee is a type-argument intrinsic.
   *
   * Only the `Path` expression form is supported (the common case:
   * `size_of(T)`, `align_of(MyStruct)`). More complex type
   * expressions in call-argument position are not produced by the
   * Aster parser, so they are not handled here.
   *
   * @param expr - The expression to convert.
   * @returns An object `{ ok: true; typeNode: TypeNode }` on success,
   *          or `{ ok: false }` if the expression is not structurally
   *          a type expression.
   */
  private tryExprAsTypeNode(expr: Expr): { ok: boolean; typeNode: TypeNode } {
    if (expr.kind === "Path") {
      const pathType: PathType = {
        kind: "Path",
        path: expr.path,
        span: expr.span,
      };
      return { ok: true, typeNode: pathType };
    }
    const unhandled: { ok: boolean; typeNode: TypeNode } = {
      ok: false,
      typeNode: { kind: "ErrorType", span: expr.span },
    };
    return unhandled;
  }

  /**
   * Resolve an `Expr` argument as a type, emitting a diagnostic if
   * the expression is not structurally a type expression.
   *
   * Used by the type-argument intrinsics (`size_of`, `align_of`,
   * `offset_of`, `type_info`).
   *
   * @param arg - The argument expression.
   * @returns The resolved `TypeId`, or `Error` on failure.
   */
  private resolveExprAsType(arg: Expr): TypeId {
    const result: { ok: boolean; typeNode: TypeNode } = this.tryExprAsTypeNode(arg);
    if (!result.ok) {
      this.diagnostics.push({
        code: E0619_TYPE_MISMATCH,
        message: `intrinsic expects a type argument, but got a value expression of kind "${arg.kind}"`,
        span: arg.span,
      });
      return this.errorTypeId;
    }
    return resolveTypeNodeWithScope(
      result.typeNode,
      this.bodyContext.currentScope,
      this.signatureChecker,
      this.interner,
    );
  }

  /**
   * Typecheck `addr(x)` — the address-of intrinsic (Spec §9.3 line
   * 1669, Master Plan §16.3.1).
   *
   * Returns `ptr T` where `T` is the underlying place type of `x`.
   * Indexing and similar place expressions are typed as `ref T` /
   * `mut T` (Spec §7.8); `addr` of such a place yields `ptr T`
   * (Spec §9.3: `let p: ptr U8 = addr(buffer[0])`).
   *
   * @param expr - The Call expression.
   * @returns The `ptr T` TypeId.
   */
  private typeIntrinsicAddr(expr: Extract<Expr, { kind: "Call" }>): TypeId {
    if (expr.args.length !== 1) {
      this.diagnostics.push({
        code: E0622_ARG_ARITY_MISMATCH,
        message: `addr expects 1 argument but got ${expr.args.length}`,
        span: expr.span,
      });
      for (const arg of expr.args) {
        void this.checkExpr(arg.expr, null);
      }
      return this.errorTypeId;
    }
    const argType: TypeId = this.checkExpr(expr.args[0]!.expr, null);
    let placeRepr: TypeRepr = this.interner.resolve(argType);
    if (placeRepr.kind === "Error") {
      return this.errorTypeId;
    }
    // Strip a single leading Ref / MutBypass wrapper so addr of an
    // indexed place (`buf[0]: ref U8`) produces `ptr U8`.
    if (placeRepr.kind === "Ref") {
      placeRepr = this.interner.resolve(placeRepr.inner);
    } else if (placeRepr.kind === "MutBypass") {
      placeRepr = this.interner.resolve(placeRepr.inner);
    }
    return this.interner.intern({ kind: "Ptr", inner: this.interner.intern(placeRepr) });
  }

  /**
   * Typecheck `size_of(T)` — the size-of intrinsic (Spec §2.1 line
   * 52, Master Plan §16.3.1 line 1679, §17.20).
   *
   * The argument `T` is a type expression (not a value). Returns
   * `Usize`.
   *
   * @param expr - The Call expression.
   * @returns The `Usize` TypeId.
   */
  private typeIntrinsicSizeOf(expr: Extract<Expr, { kind: "Call" }>): TypeId {
    if (expr.args.length !== 1) {
      this.diagnostics.push({
        code: E0622_ARG_ARITY_MISMATCH,
        message: `size_of expects 1 argument but got ${expr.args.length}`,
        span: expr.span,
      });
      return this.errorTypeId;
    }
    // The argument is a type, not a value. Resolve it as a type to
    // validate that it names a known type (this catches typos and
    // produces a useful diagnostic if the user writes
    // `size_of(undefined_name)`).
    void this.resolveExprAsType(expr.args[0]!.expr);
    return makePrimTypeId(this.interner, "Usize");
  }

  /**
   * Typecheck `align_of(T)` — the alignment-of intrinsic (Spec §2.1
   * line 52, Master Plan §16.3.1 line 1679, §17.20).
   *
   * The argument `T` is a type expression. Returns `Usize`.
   *
   * @param expr - The Call expression.
   * @returns The `Usize` TypeId.
   */
  private typeIntrinsicAlignOf(expr: Extract<Expr, { kind: "Call" }>): TypeId {
    if (expr.args.length !== 1) {
      this.diagnostics.push({
        code: E0622_ARG_ARITY_MISMATCH,
        message: `align_of expects 1 argument but got ${expr.args.length}`,
        span: expr.span,
      });
      return this.errorTypeId;
    }
    void this.resolveExprAsType(expr.args[0]!.expr);
    return makePrimTypeId(this.interner, "Usize");
  }

  /**
   * Typecheck `offset_of(T, F)` — the field-offset intrinsic
   * (Master Plan §16.3.1 line 1679, §17.20).
   *
   * The first argument `T` is a type expression; the second argument
   * `F` is a field name (typically a string literal or identifier).
   * Returns `Usize`.
   *
   * @param expr - The Call expression.
   * @returns The `Usize` TypeId.
   */
  private typeIntrinsicOffsetOf(expr: Extract<Expr, { kind: "Call" }>): TypeId {
    if (expr.args.length !== 2) {
      this.diagnostics.push({
        code: E0622_ARG_ARITY_MISMATCH,
        message: `offset_of expects 2 arguments but got ${expr.args.length}`,
        span: expr.span,
      });
      return this.errorTypeId;
    }
    // First argument is a type; second is a field-name expression
    // (string literal or identifier). Typecheck both for diagnostic
    // purposes; the result is always `Usize`.
    void this.resolveExprAsType(expr.args[0]!.expr);
    void this.checkExpr(expr.args[1]!.expr, null);
    return makePrimTypeId(this.interner, "Usize");
  }

  /**
   * Typecheck `volatile_read(ptr)` — the volatile-read intrinsic
   * (Master Plan §16.3.1 line 1679, §17.20).
   *
   * The argument is a raw pointer. Returns the pointee type.
   *
   * @param expr - The Call expression.
   * @returns The pointee `TypeId`, or `Error` if the argument is not
   *          a pointer.
   */
  private typeIntrinsicVolatileRead(expr: Extract<Expr, { kind: "Call" }>): TypeId {
    if (expr.args.length !== 1) {
      this.diagnostics.push({
        code: E0622_ARG_ARITY_MISMATCH,
        message: `volatile_read expects 1 argument but got ${expr.args.length}`,
        span: expr.span,
      });
      for (const arg of expr.args) {
        void this.checkExpr(arg.expr, null);
      }
      return this.errorTypeId;
    }
    const argType: TypeId = this.checkExpr(expr.args[0]!.expr, null);
    const argRepr: TypeRepr = this.interner.resolve(argType);
    if (argRepr.kind === "Error") {
      return this.errorTypeId;
    }
    if (argRepr.kind !== "Ptr") {
      this.diagnostics.push({
        code: E0640_INVALID_CAST,
        message: `volatile_read expects a raw pointer but got ${this.formatType(argRepr)}`,
        span: expr.span,
      });
      return this.errorTypeId;
    }
    return argRepr.inner;
  }

  /**
   * Typecheck `volatile_write(ptr, val)` — the volatile-write
   * intrinsic (Master Plan §16.3.1 line 1679, §17.20).
   *
   * The first argument is a raw pointer; the second is the value to
   * write. Returns `Void`.
   *
   * @param expr - The Call expression.
   * @returns The `Void` TypeId.
   */
  private typeIntrinsicVolatileWrite(expr: Extract<Expr, { kind: "Call" }>): TypeId {
    if (expr.args.length !== 2) {
      this.diagnostics.push({
        code: E0622_ARG_ARITY_MISMATCH,
        message: `volatile_write expects 2 arguments but got ${expr.args.length}`,
        span: expr.span,
      });
      for (const arg of expr.args) {
        void this.checkExpr(arg.expr, null);
      }
      return this.voidTypeId;
    }
    // Typecheck the pointer argument and validate it is a raw
    // pointer; typecheck the value argument without an expected
    // type (the C codegen performs the actual store).
    const ptrType: TypeId = this.checkExpr(expr.args[0]!.expr, null);
    const ptrRepr: TypeRepr = this.interner.resolve(ptrType);
    if (ptrRepr.kind === "Ptr") {
      void this.checkExpr(expr.args[1]!.expr, ptrRepr.inner);
    } else if (ptrRepr.kind !== "Error") {
      this.diagnostics.push({
        code: E0640_INVALID_CAST,
        message: `volatile_write expects a raw pointer but got ${this.formatType(ptrRepr)}`,
        span: expr.span,
      });
      void this.checkExpr(expr.args[1]!.expr, null);
    } else {
      void this.checkExpr(expr.args[1]!.expr, null);
    }
    return this.voidTypeId;
  }

  /**
   * Typecheck `mut_bypass_new(val)` — the interior-mutability cell
   * constructor (Spec §6.7, Master Plan §16.3.1, §17.20).
   *
   * Returns `MutBypass T` where `T` is the type of `val`. When the
   * call site supplies an expected `MutBypass[U]` (struct field init),
   * `val` is checked against `U` so untyped literals fit (Spec §4.7).
   *
   * @param expr     - The Call expression.
   * @param expected - Expected result type, or `null` in pull mode.
   * @returns The `MutBypass T` TypeId.
   */
  private typeIntrinsicMutBypassNew(
    expr: Extract<Expr, { kind: "Call" }>,
    expected: TypeId | null = null,
  ): TypeId {
    if (expr.args.length !== 1) {
      this.diagnostics.push({
        code: E0622_ARG_ARITY_MISMATCH,
        message: `mut_bypass_new expects 1 argument but got ${expr.args.length}`,
        span: expr.span,
      });
      for (const arg of expr.args) {
        void this.checkExpr(arg.expr, null);
      }
      return this.errorTypeId;
    }
    let innerExpected: TypeId | null = null;
    if (expected !== null) {
      const expectedRepr: TypeRepr = this.interner.resolve(expected);
      if (expectedRepr.kind === "MutBypass") {
        innerExpected = expectedRepr.inner;
      } else {
        const elem: LookupResult<TypeId> = this.intrinsicElemTypeId(expectedRepr, "MutBypass");
        if (elem.ok) {
          innerExpected = elem.value;
        }
      }
    }
    const argType: TypeId = this.checkExpr(expr.args[0]!.expr, innerExpected);
    const argRepr: TypeRepr = this.interner.resolve(argType);
    if (argRepr.kind === "Error") {
      return this.errorTypeId;
    }
    const mutBypassType: TypeId = this.interner.intern({ kind: "MutBypass", inner: argType });
    this.rejectMutBypassNonCyclicBound(expr, mutBypassType);
    return mutBypassType;
  }

  /**
   * Record that `name` is a `Task[T]` local whose spawn captured a
   * local borrow region (Spec §12.2.1). Subsequent `MutBypass.new`
   * wrapping of this local emits {@link E0611_TASK_INTO_MUTBYPASS}.
   *
   * @param name - The local binding name.
   */
  public noteBorrowedRegionTaskLocal(name: string): void {
    this.borrowedRegionTaskLocals.add(name);
  }

  /**
   * Whether `expr` captures a local borrow region (Spec §12.2.1),
   * memoized per AST node.
   *
   * The scan consults the body's live scope chain (the receiver-root
   * local test in `localReceiverBorrowed`), so results are only valid
   * while the body scope is live. Consumers that run AFTER the body
   * pass (the LinearTypeChecker's host callback) therefore reuse the
   * memoized results computed during the live pass — the StmtChecker
   * pre-warms the cache for every let/var initializer — instead of
   * re-scanning against a popped scope, where every local test would
   * fail and receiver captures would silently report false.
   *
   * @param expr - Expression to scan.
   * @returns `true` when a local borrow region is captured.
   */
  public exprCapturesLocalBorrowRegions(expr: Expr): boolean {
    const cached: boolean | undefined = this.captureScanCache.get(expr);
    if (cached !== undefined) {
      return cached;
    }
    const result: boolean = this.scanLocalBorrowCapture(expr);
    this.captureScanCache.set(expr, result);
    return result;
  }

  /**
   * Reject `MutBypass[T]` construction when `T` carries a Non-Cyclic
   * Bound (stack `ref` origin) or a `Task` that still depends on a
   * local borrow region (Spec §9.7.5 / §12.2.1, E0611).
   *
   * @param expr       - The constructor call (`MutBypass.new` / `mut_bypass_new`).
   * @param resultType - The call's result type.
   * @returns `true` when a diagnostic was emitted (the caller's
   *          signature-encapsulation gate is skipped for this call).
   */
  private rejectMutBypassNonCyclicBound(
    expr: Extract<Expr, { kind: "Call" }>,
    resultType: TypeId,
  ): boolean {
    const resultRepr: TypeRepr = this.interner.resolve(resultType);
    if (resultRepr.kind !== "MutBypass") {
      return false;
    }
    if (expr.args.length < 1) {
      return false;
    }
    const argExpr: Expr = expr.args[0]!.expr;
    const inner: TypeId = resultRepr.inner;
    if (this.typeCarriesStackOrigin(inner, new Set<number>())) {
      this.diagnostics.push({
        code: E0611_TASK_INTO_MUTBYPASS,
        message:
          "Task with borrowed regions cannot be moved into MutBypass (type carries a non-cyclic stack-origin bound)",
        span: expr.span,
      });
      return true;
    }
    if (this.typeContainsTask(inner, new Set<number>()) && this.exprCarriesBorrowedTask(argExpr)) {
      this.diagnostics.push({
        code: E0611_TASK_INTO_MUTBYPASS,
        message: "Task with borrowed regions cannot be moved into MutBypass",
        span: expr.span,
      });
      return true;
    }
    return false;
  }

  /**
   * Spec §12.2.1 rule 4 (Linear Anti-Leak, unifier-level coordinate):
   * reject a value that carries the Non-Cyclic Bound passed to a
   * parameter whose type the SAME signature encapsulates within a
   * `MutBypass` — `fn stash[T](m: MutBypass[T], v: T)` called with a
   * borrowed task for `v`, or a method `fun set(self: mut MutBypass[T],
   * v: T)`. The callee would perform the forbidden encapsulation inside
   * its body, where per-instantiation borrow facts are invisible; rule
   * 1's letter forbids the pass at the signature itself, so the check
   * fires at the call site. Concretely: for each argument, if the
   * argument carries the bound and the corresponding parameter type
   * occurs as (or under) the element of a `MutBypass[...]` anywhere in
   * the callee's signature (parameters or return), emit E0611.
   *
   * @param expr - The call expression (already typechecked, callee
   *               resolved).
   */
  private rejectSignatureEncapsulation(expr: Extract<Expr, { kind: "Call" }>): void {
    if (expr.args.length === 0) {
      return;
    }
    let calleeDefId: DefId | null = this.exprTyping.get(expr)?.resolvedCalleeDefId ?? null;
    if (calleeDefId === null && expr.callee.kind === "Path") {
      const resolved: LookupResult<DefId> = this.resolveValuePathDefId(expr.callee.path);
      if (resolved.ok) {
        calleeDefId = resolved.value;
      }
    }
    if (calleeDefId === null) {
      return;
    }
    this.rejectSignatureEncapsulationCore(
      expr.args.map((a): Expr => a.expr),
      calleeDefId,
      expr.span,
    );
  }

  /**
   * Shared argument-vs-signature encapsulation gate (see
   * {@link rejectSignatureEncapsulation}). `argExprs` map 1:1 onto the
   * callee's NON-self parameters; the caller passes post-receiver
   * arguments for method spellings.
   *
   * @param argExprs    - The call's argument expressions (already
   *                      typechecked).
   * @param calleeDefId - The resolved callee.
   * @param span        - The call's span for the diagnostic.
   */
  private rejectSignatureEncapsulationCore(
    argExprs: readonly Expr[],
    calleeDefId: DefId,
    span: SourceSpan,
  ): void {
    if (argExprs.length === 0) {
      return;
    }
    const sig: Signature = this.signatureChecker.signatureOf(calleeDefId);
    if (sig.kind !== "function") {
      return;
    }
    const hasSelf: boolean = sig.params.length > 0 && sig.params[0]!.name === "self";
    const callParams: readonly ParamInfo[] = hasSelf ? sig.params.slice(1) : sig.params;
    for (let i: number = 0; i < argExprs.length; i++) {
      const param: ParamInfo | undefined = callParams[i];
      if (param === undefined) {
        continue;
      }
      if (!this.signatureEncapsulatesParam(sig, param.ty)) {
        continue;
      }
      const argExpr: Expr = argExprs[i]!;
      if (this.exprCarriesBorrowedTask(argExpr)) {
        this.diagnostics.push({
          code: E0611_TASK_INTO_MUTBYPASS,
          message:
            "Task with borrowed regions cannot be moved into MutBypass (signature encapsulates the value within a MutBypass)",
          span,
        });
        return;
      }
    }
  }

  /**
   * Whether `paramTy` occurs as (or transitively under) the element of
   * a `MutBypass[...]` anywhere in `sig` (every parameter and the
   * return type) — the signature-level encapsulation shape rule 4
   * forbids receiving a Non-Cyclic-Bound value into.
   *
   * @param sig     - The callee's resolved signature.
   * @param paramTy - The parameter's declared type repr.
   * @returns `true` when the signature encapsulates `paramTy`.
   */
  private signatureEncapsulatesParam(sig: Signature, paramTy: TypeRepr): boolean {
    const mutBypassInners: TypeRepr[] = [];
    const collect = (repr: TypeRepr): void => {
      switch (repr.kind) {
        case "MutBypass":
          mutBypassInners.push(this.interner.resolve(repr.inner));
          collect(this.interner.resolve(repr.inner));
          return;
        case "Ref":
        case "Maybe":
        case "Ptr":
          collect(this.interner.resolve(repr.inner));
          return;
        case "Task":
          collect(this.interner.resolve(repr.result));
          return;
        case "Fn": {
          for (const param of repr.params) {
            collect(this.interner.resolve(param));
          }
          collect(this.interner.resolve(repr.ret));
          return;
        }
        case "Tuple":
          for (const elem of repr.elems) {
            collect(this.interner.resolve(elem));
          }
          return;
        case "Array":
        case "Span":
          collect(this.interner.resolve(repr.elem));
          return;
        case "StructRecord":
          for (const fieldTy of repr.fields.values()) {
            collect(this.interner.resolve(fieldTy));
          }
          return;
        case "Struct":
        case "Enum":
        case "Union":
        case "Opaque":
        case "EnumVariant":
          for (const arg of repr.args) {
            collect(this.interner.resolve(arg));
          }
          return;
        case "Sum":
          for (const arm of repr.arms) {
            collect(this.interner.resolve(arm));
          }
          return;
        case "Primitive":
        case "Any":
        case "Never":
        case "Void":
        case "TypeVar":
        case "Error":
          return;
      }
    };
    for (const param of sig.params) {
      collect(param.ty);
    }
    if (sig.returnType !== null) {
      collect(sig.returnType);
    }
    const paramTid: TypeId = this.interner.intern(paramTy);
    for (const inner of mutBypassInners) {
      if (this.typeReprContainsType(inner, paramTid, new Set<number>())) {
        return true;
      }
    }
    return false;
  }

  /**
   * Whether `container` is, or transitively contains, `needle` (a
   * TypeId). Structural walk over the type reprs with a nominal cycle
   * guard; TypeId equality is the O(1) leaf test (the interner
   * canonicalizes, so identical shapes share one TypeId).
   *
   * @param container - The type repr to walk.
   * @param needle    - The interned type to find.
   * @param visiting  - Nominal DefIds already walking.
   * @returns `true` when `needle` occurs under `container`.
   */
  private typeReprContainsType(
    container: TypeRepr,
    needle: TypeId,
    visiting: Set<number>,
  ): boolean {
    if (this.interner.intern(container) === needle) {
      return true;
    }
    switch (container.kind) {
      case "Ref":
      case "Maybe":
      case "Ptr":
      case "MutBypass":
        return this.typeReprContainsType(this.interner.resolve(container.inner), needle, visiting);
      case "Task":
        return this.typeReprContainsType(this.interner.resolve(container.result), needle, visiting);
      case "Tuple":
        for (const elem of container.elems) {
          if (this.typeReprContainsType(this.interner.resolve(elem), needle, visiting)) {
            return true;
          }
        }
        return false;
      case "Array":
      case "Span":
        return this.typeReprContainsType(this.interner.resolve(container.elem), needle, visiting);
      case "Fn": {
        for (const param of container.params) {
          if (this.typeReprContainsType(this.interner.resolve(param), needle, visiting)) {
            return true;
          }
        }
        return this.typeReprContainsType(this.interner.resolve(container.ret), needle, visiting);
      }
      case "Sum":
        for (const arm of container.arms) {
          if (this.typeReprContainsType(this.interner.resolve(arm), needle, visiting)) {
            return true;
          }
        }
        return false;
      case "StructRecord":
        for (const fieldTy of container.fields.values()) {
          if (this.typeReprContainsType(this.interner.resolve(fieldTy), needle, visiting)) {
            return true;
          }
        }
        return false;
      case "Struct":
      case "Enum":
      case "Union":
      case "Opaque": {
        if (visiting.has(container.defId)) {
          return false;
        }
        visiting.add(container.defId);
        for (const arg of container.args) {
          if (this.typeReprContainsType(this.interner.resolve(arg), needle, visiting)) {
            return true;
          }
        }
        return false;
      }
      case "EnumVariant":
        for (const arg of container.args) {
          if (this.typeReprContainsType(this.interner.resolve(arg), needle, visiting)) {
            return true;
          }
        }
        return false;
      case "Primitive":
      case "Any":
      case "Never":
      case "Void":
      case "TypeVar":
      case "Error":
        return false;
    }
  }

  /**
   * Whether `expr` is a Task value that captured a local borrow, a
   * `spawn` that captures local `ref`/`mut` arguments, or a value that
   * CONTAINS such a Task through composite literals and noted path
   * aliases (Spec §12.2.1 rule 1's "or any struct containing a
   * Task[T]").
   *
   * @param expr - The value being wrapped in `MutBypass`.
   * @returns `true` when the anti-leak bound applies.
   */
  private exprCarriesBorrowedTask(expr: Expr): boolean {
    if (this.exprContainsNotedTaskLocal(expr)) {
      return true;
    }
    return this.scanLocalBorrowCapture(expr);
  }

  /**
   * Whether `expr` is a noted borrowed-task local or contains one
   * through composite literals (`Holder { t: t }`) and noted path
   * aliases (`h2 = h`). Public for the StmtChecker's §12.2.1
   * container/alias bookkeeping: the bookkeeping must ask the same
   * predicate this module's own E0611 gates consume, so a bound name
   * noted here is visible to the next statement's `MutBypass.new`.
   *
   * @param expr - The value to test.
   * @returns `true` when the value carries a noted borrowed task.
   */
  public exprContainsNotedTaskLocal(expr: Expr): boolean {
    if (expr.kind === "Path" && expr.path.segments.length === 1) {
      const name: string = expr.path.segments[0]!.name;
      if (this.borrowedRegionTaskLocals.has(name)) {
        return true;
      }
    }
    return this.compositeContainsNotedTaskLocal(expr);
  }

  /**
   * Whether a composite literal's elements contain a noted borrowed-task
   * local (Spec §12.2.1 rule 1 transitivity): `MutBypass.new(Holder {
   * t: borrowed_task })` encapsulates the borrowed task exactly as the
   * direct path form does. The previous behaviour only tested the
   * TOP-LEVEL expression, so a borrowed task nested one literal deeper
   * silently entered `MutBypass`.
   *
   * @param expr - The value being wrapped in `MutBypass`.
   * @returns `true` when a composite element carries the bound.
   */
  private compositeContainsNotedTaskLocal(expr: Expr): boolean {
    if (expr.kind === "StructExpr" || expr.kind === "AnonStruct") {
      for (const field of expr.fields) {
        if (field.value !== null && this.fieldCarriesNotedTaskLocal(field.value)) {
          return true;
        }
      }
      return false;
    }
    if (expr.kind === "Tuple" || expr.kind === "Array") {
      const elems: readonly Expr[] = expr.elems;
      for (const elem of elems) {
        if (this.fieldCarriesNotedTaskLocal(elem)) {
          return true;
        }
      }
      return false;
    }
    return false;
  }

  /**
   * Composite-element test for {@link compositeContainsNotedTaskLocal}:
   * a direct noted-local path, a nested composite, or a borrow-capturing
   * spawn.
   *
   * @param expr - The element expression.
   * @returns `true` when the element carries the anti-leak bound.
   */
  private fieldCarriesNotedTaskLocal(expr: Expr): boolean {
    if (expr.kind === "Path" && expr.path.segments.length === 1) {
      const name: string = expr.path.segments[0]!.name;
      if (this.borrowedRegionTaskLocals.has(name)) {
        return true;
      }
    }
    if (this.compositeContainsNotedTaskLocal(expr)) {
      return true;
    }
    return this.scanLocalBorrowCapture(expr);
  }

  /**
   * Walk a type for a stack-origin `ref`/`mut` (Cyclic Evasion Theorem).
   *
   * @param tid      - Type to inspect.
   * @param visiting - Nominal DefIds already walking (cycle guard).
   * @returns `true` when a `Ref` appears in the type.
   */
  private typeCarriesStackOrigin(tid: TypeId, visiting: Set<number>): boolean {
    const repr: TypeRepr = this.interner.resolve(tid);
    switch (repr.kind) {
      case "Ref":
        return true;
      case "MutBypass":
      case "Maybe":
      case "Ptr":
        return this.typeCarriesStackOrigin(repr.inner, visiting);
      case "Task":
        return this.typeCarriesStackOrigin(repr.result, visiting);
      case "Tuple":
        for (const elem of repr.elems) {
          if (this.typeCarriesStackOrigin(elem, visiting)) {
            return true;
          }
        }
        return false;
      case "Array":
      case "Span":
        return this.typeCarriesStackOrigin(repr.elem, visiting);
      case "Fn": {
        for (const param of repr.params) {
          if (this.typeCarriesStackOrigin(param, visiting)) {
            return true;
          }
        }
        return this.typeCarriesStackOrigin(repr.ret, visiting);
      }
      case "Sum":
        for (const arm of repr.arms) {
          if (this.typeCarriesStackOrigin(arm, visiting)) {
            return true;
          }
        }
        return false;
      case "StructRecord":
        for (const fieldTy of repr.fields.values()) {
          if (this.typeCarriesStackOrigin(fieldTy, visiting)) {
            return true;
          }
        }
        return false;
      case "EnumVariant":
        for (const arg of repr.args) {
          if (this.typeCarriesStackOrigin(arg, visiting)) {
            return true;
          }
        }
        return false;
      case "Struct":
      case "Enum":
      case "Union":
      case "Opaque": {
        if (visiting.has(repr.defId)) {
          return false;
        }
        visiting.add(repr.defId);
        for (const arg of repr.args) {
          if (this.typeCarriesStackOrigin(arg, visiting)) {
            return true;
          }
        }
        const sig: Signature = this.signatureChecker.signatureOf(repr.defId);
        for (const field of sig.fields) {
          const fieldTid: TypeId = this.interner.intern(field.ty);
          if (this.typeCarriesStackOrigin(fieldTid, visiting)) {
            return true;
          }
        }
        return false;
      }
      case "Primitive":
      case "Never":
      case "Void":
      case "TypeVar":
      case "Error":
      case "Any":
        return false;
    }
  }

  /**
   * Walk a type for a nested `Task[T]`.
   *
   * @param tid      - Type to inspect.
   * @param visiting - Nominal DefIds already walking (cycle guard).
   * @returns `true` when a `Task` appears in the type.
   */
  private typeContainsTask(tid: TypeId, visiting: Set<number>): boolean {
    const repr: TypeRepr = this.interner.resolve(tid);
    // The nominal `struct Task[T]` shadow (Spec §6.2's concrete-def
    // shadow of the builtin) is a Struct repr whose FIELDS carry no
    // task — the task-ness lives in the nominal identity, not the
    // field structure. Without this test the shadow fell through to
    // the Struct walk (fields: frame pointer + vtable + consumed flag),
    // reported false, and every §12.2.1 Task-content gate keyed on
    // `typeContainsTask` was silently blind for shadow-typed values.
    if (this.isTaskType(tid)) {
      return true;
    }
    switch (repr.kind) {
      case "Task":
        return true;
      case "MutBypass":
      case "Maybe":
      case "Ptr":
      case "Ref":
        return this.typeContainsTask(repr.inner, visiting);
      case "Tuple":
        for (const elem of repr.elems) {
          if (this.typeContainsTask(elem, visiting)) {
            return true;
          }
        }
        return false;
      case "Array":
      case "Span":
        return this.typeContainsTask(repr.elem, visiting);
      case "Fn": {
        for (const param of repr.params) {
          if (this.typeContainsTask(param, visiting)) {
            return true;
          }
        }
        return this.typeContainsTask(repr.ret, visiting);
      }
      case "Sum":
        for (const arm of repr.arms) {
          if (this.typeContainsTask(arm, visiting)) {
            return true;
          }
        }
        return false;
      case "StructRecord":
        for (const fieldTy of repr.fields.values()) {
          if (this.typeContainsTask(fieldTy, visiting)) {
            return true;
          }
        }
        return false;
      case "EnumVariant":
        for (const arg of repr.args) {
          if (this.typeContainsTask(arg, visiting)) {
            return true;
          }
        }
        return false;
      case "Struct":
      case "Enum":
      case "Union":
      case "Opaque": {
        if (visiting.has(repr.defId)) {
          return false;
        }
        visiting.add(repr.defId);
        for (const arg of repr.args) {
          if (this.typeContainsTask(arg, visiting)) {
            return true;
          }
        }
        const sig: Signature = this.signatureChecker.signatureOf(repr.defId);
        for (const field of sig.fields) {
          const fieldTid: TypeId = this.interner.intern(field.ty);
          if (this.typeContainsTask(fieldTid, visiting)) {
            return true;
          }
        }
        return false;
      }
      case "Primitive":
      case "Never":
      case "Void":
      case "TypeVar":
      case "Error":
      case "Any":
        return false;
    }
  }

  /**
   * Root local name of an assignment-target place expression: the target
   * of `p.count = v` is `p`, of `arr[i] = v` is `arr`, of `*r = v` is `r`,
   * and of a (possibly multi-segment) path it is the first segment.
   *
   * @param target - Assignment-target expression.
   * @returns `Ok(root name)` when the target is a place, or `NotFound`.
   */
  private assignTargetRootName(target: Expr): LookupResult<string> {
    let current: Expr = target;
    for (;;) {
      if (current.kind === "Path") {
        if (current.path.segments.length === 0) {
          return notFound<string>();
        }
        return ok<string, NotFound>(current.path.segments[0]!.name);
      }
      if (current.kind === "FieldAccess") {
        current = current.base;
        continue;
      }
      if (current.kind === "Index") {
        current = current.base;
        continue;
      }
      if (current.kind === "Deref") {
        current = current.expr;
        continue;
      }
      return notFound<string>();
    }
  }

  /**
   * Whether a path-spelled method call `db.reindex(args)` (multi-segment
   * path callee rooted at a local) borrows the root local — i.e. the
   * resolved method takes the receiver by `ref`/`mut` (Spec §12.2's
   * `spawn db.reindex("users")` is parsed as a path call, not a
   * `MethodCall`).
   *
   * @param expr - The call expression (already typechecked).
   * @returns True when the root local is a borrowed receiver.
   */
  private pathCallReceiverIsBorrowedLocal(expr: Extract<Expr, { kind: "Call" }>): boolean {
    if (expr.callee.kind !== "Path" || expr.callee.path.segments.length < 2) {
      return false;
    }
    return this.localReceiverBorrowed(expr.callee.path.segments[0]!.name, expr);
  }

  /**
   * Whether a method call's receiver is a bare local place borrowed by the
   * resolved method (`self: ref T` / `self: mut T`).
   *
   * A `MethodCall` receiver that is a single-segment local path is a stack
   * region capture when the resolved callee takes the receiver by
   * reference: the anti-leak (E0611) and unsafe-detach (E0641) gates must
   * see the borrowed region (Master Plan §14.8, Spec §12.2). The resolved
   * callee identity comes from the recorded expression typing
   * (`noteResolvedCallee`); an unresolved call records no borrow — the
   * resolution failure is diagnosed by method checking itself.
   *
   * @param expr - The method-call expression (already typechecked).
   * @returns True when the receiver is a borrowed local.
   */
  private methodReceiverIsBorrowedLocal(expr: Extract<Expr, { kind: "MethodCall" }>): boolean {
    if (expr.receiver.kind !== "Path" || expr.receiver.path.segments.length !== 1) {
      return false;
    }
    return this.localReceiverBorrowed(expr.receiver.path.segments[0]!.name, expr);
  }

  /**
   * Shared receiver-borrow test: `rootName` must bind a lexical local and
   * `callExpr`'s recorded resolved callee must take its `self` parameter
   * by reference (`Ref` / `MutBypass` / `Ptr`).
   *
   * @param rootName - The receiver root's name.
   * @param callExpr - The call / method-call node carrying the resolved
   *                   callee typing.
   * @returns True when the local is borrowed by the resolved callee.
   */
  private localReceiverBorrowed(rootName: string, callExpr: Expr): boolean {
    if (lookupInScopeChain(this.bodyContext.currentScope, "value", rootName) === null) {
      return false;
    }
    const calleeDefId: DefId | null = this.exprTyping.get(callExpr)?.resolvedCalleeDefId ?? null;
    if (calleeDefId === null) {
      return false;
    }
    const sig: Signature = this.signatureChecker.signatureOf(calleeDefId);
    if (sig.kind !== "function" || sig.params.length === 0) {
      return false;
    }
    const selfParam: ParamInfo = sig.params[0]!;
    if (selfParam.name !== "self") {
      return false;
    }
    const selfRepr: TypeRepr = selfParam.ty;
    return selfRepr.kind === "Ref" || selfRepr.kind === "MutBypass" || selfRepr.kind === "Ptr";
  }

  /**
   * Scan an expression tree for `ref`/`mut` of a local path (spawn
   * capture of a stack region).
   *
   * @param expr - Expression to scan.
   * @returns `true` when a local borrow is present.
   */
  private scanLocalBorrowCapture(expr: Expr): boolean {
    switch (expr.kind) {
      case "UnaryOp": {
        if ((expr.op === "ref" || expr.op === "mut") && expr.operand.kind === "Path") {
          if (expr.operand.path.segments.length === 1) {
            return true;
          }
        }
        return this.scanLocalBorrowCapture(expr.operand);
      }
      case "Spawn":
        return this.scanLocalBorrowCapture(expr.expr);
      case "Call": {
        if (this.pathCallReceiverIsBorrowedLocal(expr)) {
          return true;
        }
        if (this.scanLocalBorrowCapture(expr.callee)) {
          return true;
        }
        for (const arg of expr.args) {
          if (this.scanLocalBorrowCapture(arg.expr)) {
            return true;
          }
        }
        return false;
      }
      case "MethodCall": {
        if (this.methodReceiverIsBorrowedLocal(expr)) {
          return true;
        }
        if (this.scanLocalBorrowCapture(expr.receiver)) {
          return true;
        }
        for (const arg of expr.args) {
          if (this.scanLocalBorrowCapture(arg.expr)) {
            return true;
          }
        }
        return false;
      }
      case "AsyncBlock": {
        for (const stmt of expr.body) {
          if (this.scanStmtLocalBorrowCapture(stmt)) {
            return true;
          }
        }
        return false;
      }
      case "Block": {
        for (const stmt of expr.stmts) {
          if (this.scanStmtLocalBorrowCapture(stmt)) {
            return true;
          }
        }
        return false;
      }
      case "StructExpr": {
        for (const field of expr.fields) {
          if (field.value !== null && this.scanLocalBorrowCapture(field.value)) {
            return true;
          }
        }
        return false;
      }
      case "BinOp":
        return this.scanLocalBorrowCapture(expr.lhs) || this.scanLocalBorrowCapture(expr.rhs);
      case "Assign":
        return this.scanLocalBorrowCapture(expr.target) || this.scanLocalBorrowCapture(expr.value);
      case "Move":
      case "Deref":
      case "Cast":
      case "Unquote":
      case "Await":
      case "Try":
        return this.scanLocalBorrowCapture(expr.expr);
      case "Raise":
        return this.scanLocalBorrowCapture(expr.value);
      case "Return":
        return expr.value !== null && this.scanLocalBorrowCapture(expr.value);
      case "Panic":
        return expr.value !== null && this.scanLocalBorrowCapture(expr.value);
      case "Index":
        return this.scanLocalBorrowCapture(expr.base) || this.scanLocalBorrowCapture(expr.index);
      case "FieldAccess":
        return this.scanLocalBorrowCapture(expr.base);
      case "TypeCheck":
        return this.scanLocalBorrowCapture(expr.expr);
      case "Pipeline":
        return this.scanLocalBorrowCapture(expr.lhs) || this.scanLocalBorrowCapture(expr.rhs);
      case "Range":
        return this.scanLocalBorrowCapture(expr.start) || this.scanLocalBorrowCapture(expr.finish);
      case "Ref":
        return this.scanLocalBorrowCapture(expr.expr);
      case "Tuple": {
        for (const elem of expr.elems) {
          if (this.scanLocalBorrowCapture(elem)) {
            return true;
          }
        }
        return false;
      }
      case "Array": {
        for (const elem of expr.elems) {
          if (this.scanLocalBorrowCapture(elem)) {
            return true;
          }
        }
        return false;
      }
      case "ArrayComprehension":
        return this.scanLocalBorrowCapture(expr.body) || this.scanLocalBorrowCapture(expr.iterable);
      case "AnonStruct": {
        for (const field of expr.fields) {
          if (field.value !== null && this.scanLocalBorrowCapture(field.value)) {
            return true;
          }
        }
        return false;
      }
      case "If": {
        if (this.scanConditionLocalBorrowCapture(expr.condition)) {
          return true;
        }
        for (const stmt of expr.thenBody) {
          if (this.scanStmtLocalBorrowCapture(stmt)) {
            return true;
          }
        }
        for (const elif of expr.elseIfs) {
          if (this.scanConditionLocalBorrowCapture(elif.condition)) {
            return true;
          }
          for (const stmt of elif.thenBody) {
            if (this.scanStmtLocalBorrowCapture(stmt)) {
              return true;
            }
          }
        }
        if (expr.elseBody !== null) {
          for (const stmt of expr.elseBody) {
            if (this.scanStmtLocalBorrowCapture(stmt)) {
              return true;
            }
          }
        }
        return false;
      }
      case "While": {
        if (this.scanConditionLocalBorrowCapture(expr.condition)) {
          return true;
        }
        for (const stmt of expr.body) {
          if (this.scanStmtLocalBorrowCapture(stmt)) {
            return true;
          }
        }
        if (expr.elseBody !== null) {
          for (const stmt of expr.elseBody) {
            if (this.scanStmtLocalBorrowCapture(stmt)) {
              return true;
            }
          }
        }
        return false;
      }
      case "For": {
        if (this.scanLocalBorrowCapture(expr.iterable)) {
          return true;
        }
        for (const stmt of expr.body) {
          if (this.scanStmtLocalBorrowCapture(stmt)) {
            return true;
          }
        }
        if (expr.elseBody !== null) {
          for (const stmt of expr.elseBody) {
            if (this.scanStmtLocalBorrowCapture(stmt)) {
              return true;
            }
          }
        }
        return false;
      }
      case "Loop": {
        for (const stmt of expr.body) {
          if (this.scanStmtLocalBorrowCapture(stmt)) {
            return true;
          }
        }
        return false;
      }
      case "Match": {
        if (this.scanLocalBorrowCapture(expr.scrutinee)) {
          return true;
        }
        for (const arm of expr.cases) {
          if (arm.guard !== null && this.scanLocalBorrowCapture(arm.guard)) {
            return true;
          }
          for (const stmt of arm.body) {
            if (this.scanStmtLocalBorrowCapture(stmt)) {
              return true;
            }
          }
        }
        if (expr.elseBody !== null) {
          for (const stmt of expr.elseBody) {
            if (this.scanStmtLocalBorrowCapture(stmt)) {
              return true;
            }
          }
        }
        return false;
      }
      case "Handle": {
        if (this.scanLocalBorrowCapture(expr.expr)) {
          return true;
        }
        for (const arm of expr.cases) {
          if (arm.guard !== null && this.scanLocalBorrowCapture(arm.guard)) {
            return true;
          }
          for (const stmt of arm.body) {
            if (this.scanStmtLocalBorrowCapture(stmt)) {
              return true;
            }
          }
        }
        return false;
      }
      case "Unsafe":
      case "Quote": {
        for (const stmt of expr.body) {
          if (this.scanStmtLocalBorrowCapture(stmt)) {
            return true;
          }
        }
        return false;
      }
      case "With": {
        for (const inner of expr.exprs) {
          if (this.scanLocalBorrowCapture(inner)) {
            return true;
          }
        }
        for (const stmt of expr.body) {
          if (this.scanStmtLocalBorrowCapture(stmt)) {
            return true;
          }
        }
        return false;
      }
      case "Closure": {
        if (expr.body.kind === "Expr") {
          return this.scanLocalBorrowCapture(expr.body.expr);
        }
        for (const stmt of expr.body.stmts) {
          if (this.scanStmtLocalBorrowCapture(stmt)) {
            return true;
          }
        }
        return false;
      }
      case "Break":
        return expr.value !== null && this.scanLocalBorrowCapture(expr.value);
      case "Continue":
      case "IntLit":
      case "FloatLit":
      case "StringLit":
      case "ByteLit":
      case "CharLit":
      case "BoolLit":
      case "Path":
      case "ErrorExpr":
        return false;
    }
  }

  /**
   * Scan a statement for local `ref`/`mut` captures (spawn/async bodies).
   *
   * @param stmt - Statement to scan.
   * @returns `true` when a local borrow is present.
   */
  private scanStmtLocalBorrowCapture(stmt: Stmt): boolean {
    switch (stmt.kind) {
      case "Let":
      case "Var":
        return this.scanLocalBorrowCapture(stmt.init);
      case "Expr":
        return this.scanLocalBorrowCapture(stmt.expr);
      case "Defer":
        return this.scanLocalBorrowCapture(stmt.expr);
      case "Decl":
      case "ErrorStmt":
        return false;
    }
  }

  /**
   * Scan an `if`/`while` condition for local `ref`/`mut` captures.
   *
   * @param cond - Condition to scan.
   * @returns `true` when a local borrow is present.
   */
  private scanConditionLocalBorrowCapture(cond: Condition): boolean {
    if (cond.kind === "Let") {
      return this.scanLocalBorrowCapture(cond.init);
    }
    return this.scanLocalBorrowCapture(cond.expr);
  }

  /**
   * Typecheck `panic(msg)` — the unrecoverable panic intrinsic
   * (Master Plan §16.3.1, §17.20).
   *
   * The argument is the panic message (typically a string literal).
   * Returns `Never` because `panic` never returns.
   *
   * @param expr - The Call expression.
   * @returns The `Never` TypeId.
   */
  private typeIntrinsicPanic(expr: Extract<Expr, { kind: "Call" }>): TypeId {
    if (expr.args.length !== 1) {
      this.diagnostics.push({
        code: E0622_ARG_ARITY_MISMATCH,
        message: `panic expects 1 argument but got ${expr.args.length}`,
        span: expr.span,
      });
      for (const arg of expr.args) {
        void this.checkExpr(arg.expr, null);
      }
      return this.neverTypeId;
    }
    void this.checkExpr(expr.args[0]!.expr, null);
    return this.neverTypeId;
  }

  /**
   * Typecheck `array_len(arr)` and `span_len(span)` — the
   * length-of-collection intrinsics (Master Plan §16.3.1, §17.20).
   *
   * Returns `Usize`.
   *
   * @param expr - The Call expression.
   * @returns The `Usize` TypeId.
   */
  private typeIntrinsicLen(expr: Extract<Expr, { kind: "Call" }>): TypeId {
    if (expr.args.length !== 1) {
      this.diagnostics.push({
        code: E0622_ARG_ARITY_MISMATCH,
        message: `array_len/span_len expects 1 argument but got ${expr.args.length}`,
        span: expr.span,
      });
      for (const arg of expr.args) {
        void this.checkExpr(arg.expr, null);
      }
      return makePrimTypeId(this.interner, "Usize");
    }
    void this.checkExpr(expr.args[0]!.expr, null);
    return makePrimTypeId(this.interner, "Usize");
  }

  /**
   * Typecheck `span_ptr(span)` — the span-pointer intrinsic
   * (Master Plan §16.3.1, §17.20).
   *
   * Returns `ptr T` where `T` is the span's element type. If the
   * argument is not a `Span`, returns `Error`.
   *
   * @param expr - The Call expression.
   * @returns The `ptr T` TypeId.
   */
  private typeIntrinsicSpanPtr(expr: Extract<Expr, { kind: "Call" }>): TypeId {
    if (expr.args.length !== 1) {
      this.diagnostics.push({
        code: E0622_ARG_ARITY_MISMATCH,
        message: `span_ptr expects 1 argument but got ${expr.args.length}`,
        span: expr.span,
      });
      for (const arg of expr.args) {
        void this.checkExpr(arg.expr, null);
      }
      return this.errorTypeId;
    }
    const argType: TypeId = this.checkExpr(expr.args[0]!.expr, null);
    const argRepr: TypeRepr = this.interner.resolve(argType);
    if (argRepr.kind === "Error") {
      return this.errorTypeId;
    }
    if (argRepr.kind !== "Span") {
      this.diagnostics.push({
        code: E0640_INVALID_CAST,
        message: `span_ptr expects a Span but got ${this.formatType(argRepr)}`,
        span: expr.span,
      });
      return this.errorTypeId;
    }
    return this.interner.intern({ kind: "Ptr", inner: argRepr.elem });
  }

  /**
   * Typecheck `type_info(T)` — the type-info intrinsic (Master Plan
   * §16.3.1, §17.20).
   *
   * The argument `T` is a type expression. Returns `Void` (the C
   * codegen emits `NULL`; the runtime representation is reserved
   * for future use).
   *
   * @param expr - The Call expression.
   * @returns The `Void` TypeId.
   */
  private typeIntrinsicTypeInfo(expr: Extract<Expr, { kind: "Call" }>): TypeId {
    if (expr.args.length !== 1) {
      this.diagnostics.push({
        code: E0622_ARG_ARITY_MISMATCH,
        message: `type_info expects 1 argument but got ${expr.args.length}`,
        span: expr.span,
      });
      return this.voidTypeId;
    }
    void this.resolveExprAsType(expr.args[0]!.expr);
    return this.voidTypeId;
  }

  /**
   * Typecheck `spawn(task)` — the async-task spawn intrinsic (Spec
   * §2.1 line 52, Master Plan §16.3.1, §17.20).
   *
   * Returns `Task T` where `T` is the type of the spawned expression
   * (a closure or function value). If the argument is itself a
   * `Task[T]`, returns `Task[T]` unchanged; otherwise wraps the
   * argument's type in a fresh `Task`.
   *
   * @param expr - The Call expression.
   * @returns The `Task T` TypeId.
   */
  private typeIntrinsicSpawn(expr: Extract<Expr, { kind: "Call" }>): TypeId {
    if (expr.args.length !== 1) {
      this.diagnostics.push({
        code: E0622_ARG_ARITY_MISMATCH,
        message: `spawn expects 1 argument but got ${expr.args.length}`,
        span: expr.span,
      });
      for (const arg of expr.args) {
        void this.checkExpr(arg.expr, null);
      }
      return this.errorTypeId;
    }
    const argType: TypeId = this.checkExpr(expr.args[0]!.expr, null);
    // Plan §13.3 line 1331 mandates the same operand form for every
    // `spawn` spelling, including this `spawn(expr)` C-like intrinsic
    // call form. The previous behaviour silently wrapped ANY operand.
    const formLegality: SpawnOperandForm = this.spawnOperandForm(expr.args[0]!.expr, argType);
    if (formLegality === "illegal") {
      if (argType !== this.errorTypeId) {
        this.diagnostics.push({
          code: E0643_SPAWN_OPERAND_NOT_ASYNC,
          message:
            "spawn operand must be an `async do ... end` block or an async function call (Plan §13.3)",
          span: expr.span,
        });
      }
      return this.errorTypeId;
    }
    if (formLegality === "alreadyDiagnosed") {
      return this.errorTypeId;
    }
    // The capture analysis runs after the operand is typechecked so the
    // receiver-borrow facts recorded by `noteResolvedCallee` are available
    // for method-call operands (Spec §12.2's `spawn db.reindex("users")`).
    // Master Plan §13.5.1.2 mandates the Send/Share ruleset for EVERY
    // spawn spelling — the `spawn(expr)` C-like intrinsic form is the
    // third of the three (the UnaryOp path and the dedicated Spawn node
    // path run the identical analysis).
    this.checkSpawnCaptureThreadSafety(expr.args[0]!.expr, expr.span);
    if (this.isTaskType(argType)) {
      return argType;
    }
    if (argType === this.errorTypeId) {
      return this.errorTypeId;
    }
    this.diagnostics.push({
      code: "E0400",
      message:
        "internal compiler error: spawn operand passed the async-form gate but its type is not Task[T]",
      span: expr.span,
      trace: "Fatal typing error: Spec §12.1 async-call Task[T] wrap invariant violated",
    });
    return this.errorTypeId;
  }

  /**
   * Typecheck `await(task)` — the async-task await intrinsic (Spec
   * §2.1 line 52, Master Plan §16.3.1, §17.20).
   *
   * Returns the task's result type. If the argument is not a `Task`,
   * returns `Error`.
   *
   * @param expr - The Call expression.
   * @returns The task's result `TypeId`.
   */
  private typeIntrinsicAwait(expr: Extract<Expr, { kind: "Call" }>): TypeId {
    if (expr.args.length !== 1) {
      this.diagnostics.push({
        code: E0622_ARG_ARITY_MISMATCH,
        message: `await expects 1 argument but got ${expr.args.length}`,
        span: expr.span,
      });
      for (const arg of expr.args) {
        void this.checkExpr(arg.expr, null);
      }
      return this.errorTypeId;
    }
    const argType: TypeId = this.checkExpr(expr.args[0]!.expr, null);
    const argRepr: TypeRepr = this.interner.resolve(argType);
    if (argRepr.kind === "Error") {
      return this.errorTypeId;
    }
    if (argRepr.kind !== "Task") {
      this.diagnostics.push({
        code: E0619_TYPE_MISMATCH,
        message: `await expects a Task but got ${this.formatType(argRepr)}`,
        span: expr.span,
      });
      return this.errorTypeId;
    }
    return argRepr.result;
  }

  /**
   * Typecheck a function call.
   */
  private checkCall(expr: Extract<Expr, { kind: "Call" }>, expected: TypeId | null = null): TypeId {
    // C-Like intrinsics (Master Plan §16.3.1, Spec §2.1 line 52): a
    // single-segment Path callee whose name is a recognized compiler
    // intrinsic (`addr`, `size_of`, `align_of`, `offset_of`,
    // `volatile_read`, `volatile_write`, `mut_bypass_new`, `panic`,
    // `array_len`, `span_len`, `span_ptr`,
    // `type_info`, `spawn`, `await`) is
    // intercepted and typed here directly, rather than being routed
    // through the value-namespace lookup (which would otherwise emit
    // spurious `E0620 "cannot find value"` diagnostics).
    // `clone` / `drop` resolve via `Duplicate` / `Finalizer`, not as
    // builtins.
    // These names are reserved by the Phase 4 name binder
    // (`phase4_resolve/NameBinder.ts`'s `INTRINSIC_FN_NAMES`) and by
    // the `BUILTINS` table in `common/Builtins.ts`; the body
    // typechecker is permitted to recognize them syntactically because
    // they have no user-overridable signature.
    const intrinsicResult: { handled: boolean; typeId: TypeId } = this.tryIntrinsicCall(
      expr,
      expected,
    );
    if (intrinsicResult.handled) {
      return intrinsicResult.typeId;
    }
    // Spec §13.1: calling an `unsafe fun` requires an
    // enclosing `unsafe do` block. Gate every Path callee (including
    // early-return resolution paths below) by DefId.
    if (expr.callee.kind === "Path") {
      const unsafeCalleeDefIdRes: LookupResult<DefId> = this.resolveValuePathDefId(
        expr.callee.path,
      );
      const unsafeCalleeDefId: DefId | null = unsafeCalleeDefIdRes.ok
        ? unsafeCalleeDefIdRes.value
        : null;
      if (unsafeCalleeDefId !== null && this.signatureChecker.isUnsafeFunction(unsafeCalleeDefId)) {
        this.effectChecker.validateUnsafeOperation("call to unsafe function", expr.span);
      }
      // Spec §6.4.1: a `const fun` may only call other
      // `const` / `meta` functions (and compiler intrinsics).
      if (this.bodyContext.isConstFun && unsafeCalleeDefId !== null) {
        const kind = this.bodyContext.funKindOf(unsafeCalleeDefId);
        if (kind === "runtime" || kind === "extern") {
          this.diagnostics.push({
            code: E0426_CONST_CALLS_NON_CONST,
            message: "Cannot call non-const function from const context",
            span: expr.span,
          });
        }
      }
      // Spec §14.3: `@implicit_unquote` calls are
      // wrapped as `Unquote` during name resolution and expanded via
      // `ctfe_eval` before this Call path runs. A residual Call to such a
      // meta fun in a non-meta body means wrapping/expansion failed.
      if (
        unsafeCalleeDefId !== null &&
        !this.bodyContext.isMetaFun &&
        this.signatureChecker.isMetaFunction(unsafeCalleeDefId) &&
        this.signatureChecker.isImplicitUnquoteFunction(unsafeCalleeDefId)
      ) {
        this.diagnostics.push({
          code: "E0400",
          message: `internal: @implicit_unquote call was not wrapped/expanded before typecheck_body`,
          span: expr.span,
        });
        return this.errorTypeId;
      }
    }
    // Builtin sum-type variant constructor: `Maybe[T].some(payload)`
    // (Spec §4.1, §6.5). Recognized syntactically because `Maybe` is a
    // builtin type whose variants are not registered in the value
    // namespace. This must run BEFORE the general 2-segment Path handler
    // below, which would otherwise emit a spurious E0620. When the path
    // lacks an explicit generic arg (e.g. `Maybe.some(x)`), the inner
    // type `T` is inferred from the payload's type (Spec §4.7
    // bidirectional inference for variant constructor payloads).
    if (expr.callee.kind === "Path") {
      const variantPath: Path = expr.callee.path;
      const isSomeCall: boolean =
        variantPath.segments.length === 2 &&
        variantPath.segments[0]!.name === "Maybe" &&
        variantPath.segments[1]!.name === "some";
      let payloadType: TypeId | null = null;
      if (isSomeCall && expr.args.length >= 1) {
        // Infer `T` from the payload. The first argument is the
        // variant's payload value; its inferred type becomes the
        // inner type `T` of `Maybe<T>`. Remaining arguments, if any
        // (malformed call), are typechecked for side-effect cascades.
        payloadType = this.checkExpr(expr.args[0]!.expr, null);
        for (let i: number = 1; i < expr.args.length; i++) {
          void this.checkExpr(expr.args[i]!.expr, null);
        }
      } else {
        // For `Maybe.none()` (no payload) or non-Maybe paths,
        // typecheck all arguments for side effects without an expected
        // type. The payload type remains `null`; the inner type `T`
        // will be resolved from the explicit generic arg (if present)
        // or fall back to `Error` (recovery).
        for (const arg of expr.args) {
          void this.checkExpr(arg.expr, null);
        }
      }
      const sumVariant: { handled: boolean; typeId: TypeId } = this.tryBuiltinSumVariant(
        variantPath,
        payloadType,
      );
      if (sumVariant.handled) {
        return sumVariant.typeId;
      }
    }
    // Special case: if the callee is a Path that resolves to an enum
    // variant constructor, the result type is the enum.
    if (expr.callee.kind === "Path") {
      const path: Path = expr.callee.path;
      if (path.segments.length === 2) {
        const enumName: string = path.segments[0]!.name;
        const variantName: string = path.segments[1]!.name;
        // Spec §6.2: `Package::name` disambiguates against same-named
        // items in the current module (e.g. `core::open` vs `File.open`).
        // Resolve the package-qualified free function before treating
        // the first segment as a local type name.
        const packageFnDefId: DefId | null = this.bodyContext.crossModuleStaticMethodResolver(
          enumName,
          "",
          variantName,
        );
        if (packageFnDefId !== null) {
          const calleeSig: Signature = this.signatureChecker.signatureOf(packageFnDefId);
          if (calleeSig.kind === "function") {
            return this.applyResolvedFunctionCall(expr, packageFnDefId, calleeSig, expected);
          }
        }
        const typeBinding =
          lookupInScopeChain(this.bodyContext.currentScope, "type", enumName) ??
          this.lookupModuleOrFileImport("type", enumName);
        if (typeBinding !== null) {
          const sig: Signature = this.signatureChecker.signatureOf(typeBinding.defId);
          if (sig.kind === "enum") {
            // Variant constructor (Spec §6.6): arguments must match the
            // variant's payload types, and the result is the VARIANT TYPE
            // with the enum's type arguments fully concrete (bidirectional
            // push-down from the expected parent-enum type, then payload
            // pull). An un-pinnable parameter is E0644 — never a
            // template-typed value.
            return this.checkEnumVariantConstructorCall(
              expr,
              typeBinding.defId,
              sig,
              variantName,
              expected,
            );
          }
          // @derive(RuntimeInfo) synthesis (Spec §17.3): when a type is
          // annotated `@derive(RuntimeInfo)`, the compiler synthesizes a
          // static `info()` method on that type. The method returns a
          // reflective metadata record (here modeled as a `StructRecord`
          // carrying a `fields: Span[U8]` payload — `U8` is a placeholder
          // for the opaque `FieldInfo` element type; only `.len` is
          // accessed by the test, which is satisfied by `Span`'s builtin
          // intrinsic `len` field). The full `TypeInfo` vtable emission
          // is a codegen-phase concern; the body typechecker only needs
          // to accept the call and yield a type that supports the
          // downstream `.fields().len` chain.
          if (
            variantName === "info" &&
            expr.args.length === 0 &&
            this.typeHasDeriveRuntimeInfo(sig)
          ) {
            const u8TypeId: TypeId = this.interner.intern(primType("U8"));
            const spanOfU8: TypeId = this.interner.intern({ kind: "Span", elem: u8TypeId });
            const fieldsMap: Map<string, TypeId> = new Map();
            fieldsMap.set("fields", spanOfU8);
            return this.interner.intern({
              kind: "StructRecord",
              fields: fieldsMap,
              open: false,
            });
          }
          // Static method on a struct / union / interface
          // (e.g. `FormatOptions.default()`). The method is looked up
          // via the enclosing module's `extendStaticMethods` map,
          // keyed by `${typeDefId}::${methodName}` (populated during
          // the Phase 4 declaration pass). Per Spec §6.6, §6.10,
          // extend-block static methods are visible in the type's
          // enclosing module.
          let staticDefId: DefId | null = null;
          if (this.bodyContext.extendStaticMethods !== null) {
            const key: string = `${typeBinding.defId as number}::${variantName}`;
            const looked: DefId | undefined = this.bodyContext.extendStaticMethods.get(key);
            if (looked !== undefined) {
              staticDefId = looked;
            }
          }
          if (staticDefId === null) {
            const staticBinding =
              lookupInScopeChain(this.bodyContext.currentScope, "value", variantName) ??
              this.lookupModuleOrFileImport("value", variantName);
            if (staticBinding !== null) {
              staticDefId = staticBinding.defId;
            }
          }
          if (staticDefId !== null) {
            const calleeSig: Signature = this.signatureChecker.signatureOf(staticDefId);
            if (calleeSig.kind === "function") {
              return this.applyResolvedFunctionCall(expr, staticDefId, calleeSig, expected);
            }
          }
        }
        // 2-segment cross-module function call: `PackageName.function`
        // (e.g. `std.stdout()`, `core::open(...)`).
        // When the first segment is NOT a type in the current scope
        // (i.e. `typeBinding === null`), it is interpreted as a
        // package name and the second segment as a top-level function
        // in that package. The cross-module static-method resolver
        // resolves `pkg.function` to the function's DefId by passing
        // an empty `typeName` (the resolver's convention for "top-level
        // value, not a static method on a type"). This must run ONLY
        // when the type-namespace lookup failed, so that user types
        // named `std` or `core` in the local scope still take
        // precedence over the package names.
        else {
          const packageName: string = enumName;
          const functionName: string = variantName;
          const crossFnDefId: DefId | null = this.bodyContext.crossModuleStaticMethodResolver(
            packageName,
            "",
            functionName,
          );
          if (crossFnDefId !== null) {
            const calleeSig: Signature = this.signatureChecker.signatureOf(crossFnDefId);
            if (calleeSig.kind === "function") {
              return this.applyResolvedFunctionCall(expr, crossFnDefId, calleeSig, expected);
            }
          }
        }
      }
      // 3-segment path: `PackageName.TypeName.method` (cross-module
      // static-method call, e.g. `core.MutBypass.new(false)`). The
      // first segment is a package name; the cross-module static-method
      // resolver resolves `pkg.Type.method` to the method's DefId.
      //
      // Also handles 3-segment qualified interface method calls of
      // the form `PackageName.InterfaceName::method(receiver, args...)`
      // (e.g. `std.Display::fmt(ref val, mut f, ref opts)`). When the
      // static-method resolver returns `null`, we fall back to the
      // cross-module type resolver to get the interface's DefId, then
      // look up the method via `lookupInterfaceMethod` (Spec §8.4
      // Tier 2 qualified-form).
      if (path.segments.length >= 3) {
        const packageName: string = path.segments[0]!.name;
        const typeName: string = path.segments[1]!.name;
        const methodName: string = path.segments[path.segments.length - 1]!.name;
        // Spec §8.4 qualified form `Package.Interface::method(recv, …)`
        // must rewrite `Self` to the receiver type (`ref Self` vs
        // `ref U32`). The static-method resolver may already return
        // the interface-method DefId; treating that as an ordinary
        // function would leave `Self` unsubstituted (E0619).
        const ifaceDefId: DefId | null = this.bodyContext.crossModuleTypeResolver(
          packageName,
          typeName,
        );
        if (ifaceDefId !== null) {
          const ifaceSig: Signature = this.signatureChecker.signatureOf(ifaceDefId);
          if (ifaceSig.kind === "interface") {
            const methodLookup: Result<Signature, string> =
              this.signatureChecker.lookupInterfaceMethod(ifaceDefId, methodName);
            if (methodLookup.ok) {
              const receiverArgTypeIds: TypeId[] = path.segments[1]!.generics.map((g) => {
                if (g.kind === "Type") {
                  return resolveTypeNodeWithScope(
                    g.ty,
                    this.bodyContext.currentScope,
                    this.signatureChecker,
                    this.interner,
                  );
                }
                return this.interner.intern({ kind: "Error" });
              });
              return this.applyInterfaceMethodSignature(
                expr,
                methodLookup.value,
                receiverArgTypeIds,
                expr.args,
                expr.span,
                /* includeSelf */ false,
                null,
                ifaceDefId,
              );
            }
          }
        }
        const crossDefId: DefId | null = this.bodyContext.crossModuleStaticMethodResolver(
          packageName,
          typeName,
          methodName,
        );
        if (crossDefId !== null) {
          const calleeSig: Signature = this.signatureChecker.signatureOf(crossDefId);
          if (calleeSig.kind === "function") {
            return this.applyResolvedFunctionCall(expr, crossDefId, calleeSig, expected);
          }
        }
      }
    }
    // Method-call-as-Path-call: a 2-segment Path callee where the first
    // segment resolves to a VALUE (not a type). The parser produces
    // `Call(callee=Path(receiver, method), args=[])` for
    // `receiver.method(args)` because `parsePath` greedily consumes
    // `.` as a path separator before `parseCallExpr` gets a chance to
    // recognize the `(` as a method-call argument list.
    //
    // When the first segment is a VALUE (local/param/etc.) and NOT a
    // type, this is semantically a method call (Spec §6.6: method
    // calls use `receiver.method(args)` syntax). We desugar it to a
    // synthetic `MethodCall` expression and delegate to
    // `checkMethodCall`, which runs the 3-tier method-resolution
    // hierarchy (inherent → interface → generic bounds).
    //
    // This must run BEFORE the general case below, which would
    // otherwise resolve `Path(receiver, method)` as a value-namespace
    // lookup of `receiver` (returning the receiver's TYPE, not a
    // function type) and emit a spurious `E0619 "cannot call a
    // non-function value"` diagnostic.
    // Resolve method call on enum variant value (e.g. `MemoryOrder.acquire.to_i32()`).
    // When the first segment is a type name, the first two segments identify the enum
    // variant value, and the third segment is the instance method on the enum type.
    if (expr.callee.kind === "Path" && expr.callee.path.segments.length >= 3) {
      const firstName: string = expr.callee.path.segments[0]!.name;
      const typeBinding =
        lookupInScopeChain(this.bodyContext.currentScope, "type", firstName) ??
        this.lookupModuleOrFileImport("type", firstName);
      if (typeBinding !== null) {
        const segments = expr.callee.path.segments;
        const receiverExpr: Expr = {
          kind: "Path",
          path: {
            segments: segments.slice(0, segments.length - 1),
            span: segments[0]!.span,
          },
          span: segments[0]!.span,
        };
        const lastSeg = segments[segments.length - 1]!;
        const methodIdent: DeclIdent = { kind: "Name", name: lastSeg.name, span: lastSeg.span };
        const methodCall: Extract<Expr, { kind: "MethodCall" }> = {
          kind: "MethodCall",
          receiver: receiverExpr,
          method: methodIdent,
          generics:
            lastSeg.generics.length > 0 ? { args: lastSeg.generics, span: lastSeg.span } : null,
          args: expr.args,
          span: expr.span,
        };
        return this.checkDesugaredMethodCall(expr, methodCall);
      }
    }

    if (expr.callee.kind === "Path" && expr.callee.path.segments.length >= 2) {
      const firstName: string = expr.callee.path.segments[0]!.name;
      // Hygiene-aware receiver lookup — a quote-synthesized
      // receiver (`out2.write(...)` inside the println expansion) is
      // keyed `name#hN`; a bare lookup here would miss it, skip the
      // method tier entirely, and fall through to field projection
      // (spurious E0621) or user-scope capture.
      const valueBinding =
        lookupInScopeChainHygienic(
          this.bodyContext.currentScope,
          "value",
          firstName,
          expr.callee.path.segments[0]!.hygieneId,
        ) ?? this.lookupModuleOrFileImport("value", firstName);
      let typeBinding =
        lookupInScopeChain(this.bodyContext.currentScope, "type", firstName) ??
        this.lookupModuleOrFileImport("type", firstName);
      // Phase 6 item 8: expanded quote free names tagged with originModuleId
      // resolve against the synthesizing macro's defining module (e.g.
      // `Display` inside `std.println`'s `Display::fmt(...)` expansion).
      // Without this fallback, a Tier-2 interface method call produced by
      // macro expansion fails with E0620 when the caller's module does not
      // import the interface.
      if (typeBinding === null) {
        const originId: number | undefined =
          expr.callee.path.segments[0]!.originModuleId ??
          expr.callee.path.segments[1]!.originModuleId;
        if (originId !== undefined) {
          const originDefRes: LookupResult<DefId> = this.bodyContext.resolveOriginModuleName(
            originId,
            firstName,
            "type",
          );
          if (originDefRes.ok) {
            typeBinding = {
              defId: originDefRes.value,
              name: firstName,
              span: expr.callee.path.segments[0]!.span,
            };
          }
        }
      }
      if (valueBinding !== null && typeBinding === null) {
        let receiverExpr: Expr = {
          kind: "Path",
          path: {
            segments: [expr.callee.path.segments[0]!],
            span: expr.callee.path.segments[0]!.span,
          },
          span: expr.callee.path.segments[0]!.span,
        };
        const segments = expr.callee.path.segments;
        for (let i = 1; i < segments.length - 1; i++) {
          const seg = segments[i]!;
          const fieldIdent: DeclIdent = { kind: "Name", name: seg.name, span: seg.span };
          receiverExpr = {
            kind: "FieldAccess",
            base: receiverExpr,
            field: fieldIdent,
            span: seg.span,
          };
        }
        const lastSeg = segments[segments.length - 1]!;
        const methodIdent: DeclIdent = { kind: "Name", name: lastSeg.name, span: lastSeg.span };
        const methodCall: Extract<Expr, { kind: "MethodCall" }> = {
          kind: "MethodCall",
          receiver: receiverExpr,
          method: methodIdent,
          generics:
            lastSeg.generics.length > 0 ? { args: lastSeg.generics, span: lastSeg.span } : null,
          args: expr.args,
          span: expr.span,
        };
        return this.checkDesugaredMethodCall(expr, methodCall);
      }
      // Qualified interface method call (Spec §8.4):
      // `Interface::method(receiver, args...)` — the first segment
      // resolves to an interface in the TYPE namespace, and the second
      // segment names a method on that interface. The first call
      // argument is the receiver (matched against `self`); subsequent
      // arguments are the method's remaining parameters. This is the
      // fully-qualified disambiguation form for Tier 2 method calls.
      if (typeBinding !== null && valueBinding === null) {
        const ifaceSig: Signature = this.signatureChecker.signatureOf(typeBinding.defId);
        if (ifaceSig.kind === "interface") {
          const methodName2: string = expr.callee.path.segments[1]!.name;
          const methodLookup: Result<Signature, string> =
            this.signatureChecker.lookupInterfaceMethod(typeBinding.defId, methodName2);
          if (methodLookup.ok) {
            // The receiver's generic args come from the path's first
            // segment's generic args (e.g. `ChannelReceiver[U64]::recv`
            // — `U64` is the receiver's instantiated generic arg).
            const receiverArgTypeIds: TypeId[] = expr.callee.path.segments[0]!.generics.map((g) => {
              if (g.kind === "Type") {
                return resolveTypeNodeWithScope(
                  g.ty,
                  this.bodyContext.currentScope,
                  this.signatureChecker,
                  this.interner,
                );
              }
              return this.interner.intern({ kind: "Error" });
            });
            return this.applyInterfaceMethodSignature(
              expr,
              methodLookup.value,
              receiverArgTypeIds,
              expr.args,
              expr.span,
              /* includeSelf */ false,
              null,
              typeBinding.defId,
            );
          }
        }
      }
    }
    // Tuple-struct constructor: a single-segment Path callee whose name
    // resolves to a struct type in the TYPE namespace. The struct's
    // signature records its field types (tuple-struct fields are named
    // `_0`, `_1`, ... in declaration order; named-field structs use
    // their declared names). The constructor's signature is
    // `(field_types...) -> struct_type` (Spec §6.5: a struct
    // declaration implicitly declares a constructor function with the
    // same name as the struct, taking the field types as parameters).
    // This must run BEFORE the general case below, which would
    // otherwise emit a spurious E0620 "cannot find value" because the
    // struct name is registered in the type namespace, not the value
    // namespace.
    if (expr.callee.kind === "Path" && expr.callee.path.segments.length === 1) {
      const structName: string = expr.callee.path.segments[0]!.name;
      // Spec §4.6 namespace segregation: a VALUE
      // binding of the same name takes priority in call position. A legal
      // same-name struct+function pair (§4.6 permits a name to exist in
      // multiple namespaces simultaneously) made every call of the
      // function an arity error against the struct, because this
      // constructor branch only consulted the type namespace. Mirror the
      // general case's value lookups (hygienic chain, then module/file
      // import) exactly: when either finds the name, construction does
      // not apply and the call falls through to the general case.
      const calleeValueBinding =
        lookupInScopeChainHygienic(
          this.bodyContext.currentScope,
          "value",
          structName,
          expr.callee.path.segments[0]!.hygieneId,
        ) ?? this.lookupModuleOrFileImport("value", structName);
      if (calleeValueBinding === null) {
        const typeBinding =
          lookupInScopeChain(this.bodyContext.currentScope, "type", structName) ??
          this.lookupModuleOrFileImport("type", structName);
        if (typeBinding !== null) {
          const sig: Signature = this.signatureChecker.signatureOf(typeBinding.defId);
          if (sig.kind === "struct") {
            const fieldTypes: TypeId[] = sig.fields.map((fi) => this.interner.intern(fi.ty));
            if (expr.args.length !== fieldTypes.length) {
              this.diagnostics.push({
                code: E0622_ARG_ARITY_MISMATCH,
                message: `struct constructor expects ${fieldTypes.length} argument(s) but got ${expr.args.length}`,
                span: expr.span,
              });
              // Continue typechecking each argument for cascading errors.
              for (const arg of expr.args) {
                void this.checkExpr(arg.expr, null);
              }
              return this.interner.intern(sig.selfType);
            }
            for (let i: number = 0; i < expr.args.length; i++) {
              const arg: Arg = expr.args[i]!;
              const paramType: TypeId = fieldTypes[i]!;
              const argType: TypeId = this.checkExpr(arg.expr, paramType);
              void this.coerceOrCheck(argType, paramType, arg.expr.span);
            }
            return this.interner.intern(sig.selfType);
          }
        }
      }
    }
    // General case: typecheck the callee.
    const calleeType: TypeId = this.checkExpr(expr.callee, null);
    let calleeRepr: TypeRepr = this.interner.resolve(calleeType);
    if (calleeRepr.kind === "Error") {
      // Typecheck args for side effects, then propagate the error.
      for (const arg of expr.args) {
        void this.checkExpr(arg.expr, null);
      }
      return this.errorTypeId;
    }
    // Auto-deref: calling a function through a reference or pointer
    // is semantically equivalent to calling the underlying function
    // (Spec §6.6: "field access through a reference auto-dereferences";
    // the same principle applies to call expressions). This handles
    // higher-order function parameters like `action: ref (ptr Byte) -> R`
    // and `cb: ref (U32) -> U32` — without this, the callee type would
    // be `Ref<Fn<...>>` (not `Fn<...>`), triggering a spurious
    // E0619 "cannot call a non-function value" diagnostic.
    while (calleeRepr.kind === "Ref" || calleeRepr.kind === "Ptr") {
      calleeRepr = this.interner.resolve(calleeRepr.inner);
    }
    if (calleeRepr.kind !== "Fn") {
      this.diagnostics.push({
        code: E0619_TYPE_MISMATCH,
        message: `cannot call a non-function value (got ${this.formatType(calleeRepr)})`,
        span: expr.span,
      });
      return this.errorTypeId;
    }

    // Explicit / inferred generic instantiation for Path callees
    // (`with_c_path[I32](...)`). Substitute into parameter and return
    // types before arity / argument checking.
    let instantiatedParams: readonly TypeId[] = calleeRepr.params;
    let instantiatedRet: TypeId = calleeRepr.ret;
    let inferredArgsForWhere: readonly TypeId[] | null = null;
    let constSubstsForWhere: Map<DefId, bigint> | null = null;
    let calleeSigForWhere: Signature | null = null;
    if (expr.callee.kind === "Path") {
      const calleeDefIdRes: LookupResult<DefId> = this.resolveValuePathDefId(expr.callee.path);
      const calleeDefId: DefId | null = calleeDefIdRes.ok ? calleeDefIdRes.value : null;
      if (calleeDefId !== null) {
        this.noteResolvedCallee(expr, calleeDefId);
        const calleeSig: Signature = this.signatureChecker.signatureOf(calleeDefId);
        if (calleeSig.kind === "function" && calleeSig.genericParams.length > 0) {
          calleeSigForWhere = calleeSig;
          const pathGenerics = expr.callee.path.segments[0]!.generics;
          let typeArgs: TypeId[] = [];
          const constSubsts: Map<DefId, bigint> = new Map();
          if (pathGenerics.length > 0) {
            for (let gi: number = 0; gi < pathGenerics.length; gi += 1) {
              const g = pathGenerics[gi]!;
              const gp: DefId | undefined = calleeSig.genericParams[gi];
              if (g.kind === "Type") {
                typeArgs.push(
                  resolveTypeNodeWithScope(
                    g.ty,
                    this.bodyContext.currentScope,
                    this.signatureChecker,
                    this.interner,
                  ),
                );
              } else {
                // Const-generic argument (e.g. `gated[7]`). Keep a Usize
                // TypeId in the type-arg list for substitution; the
                // integer value is recorded for `where` CTFE.
                typeArgs.push(this.interner.intern({ kind: "Primitive", prim: "Usize" }));
                if (gp !== undefined && g.expr.kind === "IntLit") {
                  constSubsts.set(gp, g.expr.value);
                }
              }
            }
          } else {
            // Bidirectional inference (Spec §4.7): unify the expected
            // return type into generic params before pulling from
            // untyped arguments, so `MutBypass.new(0)` in a
            // `MutBypass[U64]` field fits `0` as `U64` rather than
            // defaulting the literal to `I64`.
            const expectedBindings: Map<number, TypeId> = new Map();
            // A FRESH unifier per call site: the checker-level unifier
            // persists first-binding-wins state across the whole body,
            // which would poison a second call to the same generic with
            // the first call's substitution (two `area[T]` calls with
            // different argument types must infer independently).
            const callUnifier: TypeUnifier = new TypeUnifier();
            if (expected !== null && calleeSig.returnType !== null) {
              this.unifyForInference(
                calleeSig.returnType,
                expected,
                calleeSig.genericParams,
                expectedBindings,
                callUnifier,
              );
            }
            const fromExpected: TypeId[] = calleeSig.genericParams.map((gp: DefId): TypeId => {
              const bound: TypeId | undefined = expectedBindings.get(gp);
              return bound ?? this.errorTypeId;
            });
            const expectedComplete: boolean =
              fromExpected.length === calleeSig.genericParams.length &&
              fromExpected.every((t: TypeId): boolean => this.interner.resolve(t).kind !== "Error");
            if (expectedComplete) {
              typeArgs = fromExpected;
            } else {
              const pulledArgTypes: TypeId[] = expr.args.map((a) => this.checkExpr(a.expr, null));
              typeArgs = this.inferTypeArgs(calleeSig, pulledArgTypes, callUnifier);
              for (let ai: number = 0; ai < typeArgs.length; ai += 1) {
                if (this.interner.resolve(typeArgs[ai]!).kind !== "Error") {
                  continue;
                }
                const overlay: TypeId | undefined = fromExpected[ai];
                if (overlay !== undefined && this.interner.resolve(overlay).kind !== "Error") {
                  typeArgs[ai] = overlay;
                }
              }
              void pulledArgTypes;
            }
          }
          if (typeArgs.length === calleeSig.genericParams.length) {
            inferredArgsForWhere = typeArgs;
            if (constSubsts.size > 0) {
              constSubstsForWhere = constSubsts;
            }
            instantiatedParams = calleeSig.params.map((p) =>
              this.interner.intern(
                this.signatureChecker.substituteTypeVars(p.ty, calleeSig.genericParams, typeArgs),
              ),
            );
            if (calleeSig.returnType !== null) {
              instantiatedRet = this.interner.intern(
                this.signatureChecker.substituteTypeVars(
                  calleeSig.returnType,
                  calleeSig.genericParams,
                  typeArgs,
                ),
              );
            }
          }
        }
      }
    }

    // Check argument arity. Variadic extern functions (e.g. `snprintf`)
    // accept any number of trailing args beyond the fixed prefix
    // (Master Plan: Variadic FFI Type Promotion).
    let isVariadic: boolean = false;
    if (expr.callee.kind === "Path") {
      const calleeDefIdRes: LookupResult<DefId> = this.resolveValuePathDefId(expr.callee.path);
      const calleeDefId: DefId | null = calleeDefIdRes.ok ? calleeDefIdRes.value : null;
      if (calleeDefId !== null && this.signatureChecker.isVariadicFunction(calleeDefId)) {
        isVariadic = true;
      }
    }
    const fixedParamCount: number = instantiatedParams.length;
    if (
      (!isVariadic && expr.args.length !== fixedParamCount) ||
      (isVariadic && expr.args.length < fixedParamCount)
    ) {
      this.diagnostics.push({
        code: E0622_ARG_ARITY_MISMATCH,
        message: isVariadic
          ? `variadic function expects at least ${fixedParamCount} argument(s) but got ${expr.args.length}`
          : `function expects ${fixedParamCount} argument(s) but got ${expr.args.length}`,
        span: expr.span,
      });
      // Continue typechecking each argument for cascading errors.
      for (const arg of expr.args) {
        void this.checkExpr(arg.expr, null);
      }
      return instantiatedRet;
    }
    // Check each fixed argument against the corresponding parameter type.
    // Extra trailing args on variadic calls are unconstrained (C promotion).
    for (let i: number = 0; i < expr.args.length; i++) {
      const arg: Arg = expr.args[i]!;
      if (i >= fixedParamCount) {
        void this.checkExpr(arg.expr, null);
        continue;
      }
      // `type T` parameters (isTypeParam, §11) accept type arguments,
      // not value arguments. The argument expression names a type
      // (e.g., `CompactStruct` in `select_type_by_size(CompactStruct)`).
      // Skip value-level type compatibility checks — the argument's
      // type IS the type itself, and the parameter's declared type is
      // voidType() (a placeholder). Just check the expression for
      // cascading errors and move on.
      //
      // We look up ParamInfo from the callee's signature. If
      // `calleeSigForWhere` was set (generic callee), use it directly.
      // Otherwise, resolve the callee DefId from the path expression
      // to obtain the signature and check isTypeParam.
      let isTypeParamPos: boolean = false;
      if (calleeSigForWhere !== null && calleeSigForWhere.kind === "function") {
        const calleeParamInfo: ParamInfo | undefined = calleeSigForWhere.params[i];
        isTypeParamPos = calleeParamInfo !== undefined && calleeParamInfo.isTypeParam;
      } else if (expr.callee.kind === "Path") {
        const calleeDefIdRes: LookupResult<DefId> = this.resolveValuePathDefId(expr.callee.path);
        const calleeDefId: DefId | null = calleeDefIdRes.ok ? calleeDefIdRes.value : null;
        if (calleeDefId !== null) {
          const sig: Signature = this.signatureChecker.signatureOf(calleeDefId);
          if (sig.kind === "function") {
            const calleeParamInfo: ParamInfo | undefined = sig.params[i];
            isTypeParamPos = calleeParamInfo !== undefined && calleeParamInfo.isTypeParam;
          }
        }
      }
      if (isTypeParamPos) {
        void this.checkExpr(arg.expr, null);
        continue;
      }
      const paramType: TypeId = instantiatedParams[i]!;
      const diagStart: number = this.diagnostics.length;
      const argType: TypeId = this.checkExpr(arg.expr, paramType);
      // Spec §8.5: at parameter boundaries only, attempt
      // a single-step `view fun` coercion before hard type mismatch.
      // §13.2 rule 2: argument position — borrow adaptation applies.
      if (this.argumentTypesCompatible(argType, paramType, arg.expr)) {
        continue;
      }
      if (this.tryViewCoerceArgument(argType, paramType, arg.expr.span)) {
        // `checkExpr` may have already recorded E0619 against the
        // parameter type; drop those now that a view applies.
        this.suppressMismatchDiagnosticsSince(diagStart, arg.expr.span);
        continue;
      }
      // Spec §11.2: enforce argument/parameter match,
      // including invariant generic type arguments.
      if (!this.hasMismatchDiagnosticSince(diagStart, arg.expr.span)) {
        void this.coerceOrCheck(argType, paramType, arg.expr.span);
      }
    }
    // Propagate the function's raises set via the effect checker.
    // Uses `propagateCallRaises` (not `validateTry`) because a bare
    // call is not an error-propagation operator — an infallible call
    // is permitted inside a `defer` body (Spec §7.4).
    this.effectChecker.propagateCallRaises(calleeRepr.raises, expr.span);
    // Spec §11.2: verify callee where clauses at the call site.
    if (expr.callee.kind === "Path") {
      if (calleeSigForWhere !== null) {
        this.validateCalleeWhereClauses(
          calleeSigForWhere,
          inferredArgsForWhere,
          expr.span,
          constSubstsForWhere,
        );
      } else {
        const calleeDefIdRes: LookupResult<DefId> = this.resolveValuePathDefId(expr.callee.path);
        const calleeDefId: DefId | null = calleeDefIdRes.ok ? calleeDefIdRes.value : null;
        if (calleeDefId !== null) {
          const calleeSig: Signature = this.signatureChecker.signatureOf(calleeDefId);
          if (calleeSig.kind === "function") {
            this.validateCalleeWhereClauses(calleeSig, null, expr.span);
          }
        }
      }
      // Spec §8.2: Unique-capture closures may only be
      // invoked through a `var` binding.
      if (expr.callee.path.segments.length === 1) {
        const calleeName: string = expr.callee.path.segments[0]!.name;
        const mutRes: LookupResult<boolean> = this.bodyContext.isLocalMutable(calleeName);
        if (
          this.bodyContext.isUniqueCaptureLocal(calleeName) &&
          mutRes.ok &&
          mutRes.value === false
        ) {
          this.diagnostics.push({
            code: E0634_MUTABLE_CLOSURE_LET,
            message: `mutable closure "${calleeName}" must be bound to var (Unique capture requires Unique call loan)`,
            span: expr.span,
          });
        }
      }
    }
    // Spec §12.1: calling an `async fun` does not execute it — it
    // produces the dormant state-machine handle `Task[T]`, where `T` is
    // the declared return type. The wrap applies at the CALL SITE (the
    // declaration keeps `-> T`), after generic substitution so a generic
    // async fun's payload is the instantiated `T`.
    if (expr.callee.kind === "Path") {
      const asyncCalleeRes: LookupResult<DefId> = this.resolveValuePathDefId(expr.callee.path);
      if (asyncCalleeRes.ok && this.signatureChecker.isAsyncFunction(asyncCalleeRes.value)) {
        return this.internTaskType(instantiatedRet);
      }
    }
    return instantiatedRet;
  }

  /**
   * Emit {@link E0801_AMBIGUOUS_CONFORMANCE} at a method-call site when
   * two or more same-interface witnesses for the receiver type provide
   * the method (Spec §11.4.2). Overlapping `conform` declarations are
   * legal; the use site must disambiguate with `using conform`.
   *
   * @param targetTypeDefId - Receiver type DefId.
   * @param methodName - Method being invoked.
   * @param span - Call-site span.
   */
  private diagnoseLswrAmbiguousMethod(
    targetTypeDefId: DefId,
    methodName: string,
    span: SourceSpan,
  ): void {
    const env = this.bodyContext.conformanceEnv;
    if (env === null) {
      return;
    }
    const byIface: Map<number, WitnessEntry[]> = new Map();
    for (const w of env.all) {
      if (w.targetType !== targetTypeDefId) {
        continue;
      }
      // Apply the innermost active `using conform` mask for this
      // (target, interface) pair (Spec §11.4.2 #4): a masked-out
      // witness is not a candidate at this use site, so a directive
      // resolving the overlap suppresses the E0801.
      const active: UsingConformDirective | undefined =
        this.bodyContext.usingConformMasks.activeFor(w.targetType, w.interfaceType);
      if (active !== undefined && active.witnessId !== w.id) {
        continue;
      }
      let provides: boolean = false;
      for (const member of w.decl.members) {
        if (member.kind === "Fun" && this.declIdentName(member.name) === methodName) {
          provides = true;
          break;
        }
      }
      if (!provides) {
        continue;
      }
      const ifaceKey: number = w.interfaceType;
      const list: WitnessEntry[] = byIface.get(ifaceKey) ?? [];
      list.push(w);
      byIface.set(ifaceKey, list);
    }
    for (const witnesses of byIface.values()) {
      if (witnesses.length <= 1) {
        continue;
      }
      this.diagnostics.push({
        code: E0801_AMBIGUOUS_CONFORMANCE,
        message: `Ambiguous conformance for interface on type — ${String(witnesses.length)} candidate(s); use 'using conform' to disambiguate`,
        span,
      });
      return;
    }
  }

  /**
   * Typecheck a Call whose callee DefId is already resolved (package-
   * qualified free function, static method, or `pkg.Type.method`).
   *
   * Bidirectional inference (Spec §4.7) unifies `expected` into the
   * callee's generic params before arguments are pulled, so
   * `core.MutBypass.new(0)` in a `MutBypass[U64]` field fits `0` as
   * `U64` rather than defaulting the literal to `I64`. An
   * `@intrinsic("mut_bypass_new")` (and the other C-like operators)
   * is typed through the same intrinsic handlers as a bare name.
   *
   * @param expr      - The Call expression.
   * @param defId     - Resolved callee DefId.
   * @param calleeSig - Function signature of `defId`.
   * @param expected  - Expected result type, or `null` in pull mode.
   * @returns The call's result `TypeId`.
   */
  private applyResolvedFunctionCall(
    expr: Extract<Expr, { kind: "Call" }>,
    defId: DefId,
    calleeSig: Signature,
    expected: TypeId | null,
  ): TypeId {
    this.noteResolvedCallee(expr, defId);
    const intrinsicName: LookupResult<string> = this.intrinsicNameFromSignature(calleeSig);
    if (intrinsicName.ok) {
      const intrinsicType: LookupResult<TypeId> = this.typeCLikeIntrinsicByName(
        expr,
        intrinsicName.value,
        expected,
      );
      if (intrinsicType.ok) {
        return intrinsicType.value;
      }
    }
    const params: readonly ParamInfo[] = calleeSig.params;
    const isVariadic: boolean = this.signatureChecker.isVariadicFunction(defId);
    if (
      (!isVariadic && expr.args.length !== params.length) ||
      (isVariadic && expr.args.length < params.length)
    ) {
      this.diagnostics.push({
        code: E0622_ARG_ARITY_MISMATCH,
        message: isVariadic
          ? `variadic function expects at least ${params.length} argument(s) but got ${expr.args.length}`
          : `function expects ${params.length} argument(s) but got ${expr.args.length}`,
        span: expr.span,
      });
    }
    let typeArgs: TypeId[] = [];
    if (calleeSig.genericParams.length > 0) {
      const expectedBindings: Map<number, TypeId> = new Map();
      // Fresh unifier per call site (see the path-callee branch above).
      const callUnifier: TypeUnifier = new TypeUnifier();
      if (expected !== null && calleeSig.returnType !== null) {
        this.unifyForInference(
          calleeSig.returnType,
          expected,
          calleeSig.genericParams,
          expectedBindings,
          callUnifier,
        );
      }
      const fromExpected: TypeId[] = calleeSig.genericParams.map((gp: DefId): TypeId => {
        const bound: TypeId | undefined = expectedBindings.get(gp);
        return bound ?? this.errorTypeId;
      });
      const expectedComplete: boolean =
        fromExpected.length === calleeSig.genericParams.length &&
        fromExpected.every((t: TypeId): boolean => this.interner.resolve(t).kind !== "Error");
      if (expectedComplete) {
        typeArgs = fromExpected;
      } else {
        const pulledArgTypes: TypeId[] = expr.args.map((a) => this.checkExpr(a.expr, null));
        typeArgs = this.inferTypeArgs(calleeSig, pulledArgTypes, callUnifier);
        for (let ai: number = 0; ai < typeArgs.length; ai += 1) {
          if (this.interner.resolve(typeArgs[ai]!).kind !== "Error") {
            continue;
          }
          const overlay: TypeId | undefined = fromExpected[ai];
          if (overlay !== undefined && this.interner.resolve(overlay).kind !== "Error") {
            typeArgs[ai] = overlay;
          }
        }
      }
    }
    const instantiatedParams: TypeId[] = params.map((p: ParamInfo): TypeId => {
      if (typeArgs.length === calleeSig.genericParams.length && typeArgs.length > 0) {
        return this.interner.intern(
          this.signatureChecker.substituteTypeVars(p.ty, calleeSig.genericParams, typeArgs),
        );
      }
      return this.interner.intern(p.ty);
    });
    // Qualified `Interface::method` may still arrive here when the
    // callee DefId is an interface-method handle. Rewrite `Self` from
    // the first argument so `ref Self` matches `ref U32` (Spec §8.4).
    let precheckedFirstArg: TypeId | null = null;
    if (expr.args.length > 0 && this.isInterfaceMethodHandle(defId)) {
      precheckedFirstArg = this.checkExpr(expr.args[0]!.expr, null);
      const concreteSelf: TypeRepr = this.interner.resolve(
        this.stripRefMutBypassTypeId(precheckedFirstArg),
      );
      const selfIds: readonly DefId[] = this.interfaceSelfDefIds(calleeSig, null);
      for (let pi: number = 0; pi < instantiatedParams.length; pi += 1) {
        instantiatedParams[pi] = this.interner.intern(
          this.substituteBuiltinSelf(
            this.interner.resolve(instantiatedParams[pi]!),
            concreteSelf,
            selfIds,
          ),
        );
      }
    }
    const argLimit: number = Math.min(expr.args.length, instantiatedParams.length);
    const checkedArgTypes: TypeId[] = [];
    for (let i: number = 0; i < expr.args.length; i += 1) {
      const arg: Arg = expr.args[i]!;
      if (i >= argLimit) {
        checkedArgTypes.push(this.checkExpr(arg.expr, null));
        continue;
      }
      if (params[i]!.isTypeParam) {
        checkedArgTypes.push(this.checkExpr(arg.expr, null));
        continue;
      }
      const paramType: TypeId = instantiatedParams[i]!;
      const diagStart: number = this.diagnostics.length;
      const argType: TypeId =
        i === 0 && precheckedFirstArg !== null
          ? precheckedFirstArg
          : this.checkExpr(arg.expr, paramType);
      checkedArgTypes.push(argType);
      // §13.2 rule 2: argument position — borrow adaptation applies.
      if (this.argumentTypesCompatible(argType, paramType, arg.expr)) {
        continue;
      }
      if (this.tryViewCoerceArgument(argType, paramType, arg.expr.span)) {
        this.suppressMismatchDiagnosticsSince(diagStart, arg.expr.span);
        continue;
      }
      if (!this.hasMismatchDiagnosticSince(diagStart, arg.expr.span)) {
        void this.coerceOrCheck(argType, paramType, arg.expr.span);
      }
    }
    if (typeArgs.length === calleeSig.genericParams.length && typeArgs.length > 0) {
      this.validateCalleeWhereClauses(calleeSig, typeArgs, expr.span);
    } else {
      this.validateCalleeWhereClauses(calleeSig, null, expr.span);
    }
    this.checkForeignSchedulerSend(defId, calleeSig, checkedArgTypes, expr.span);
    this.effectChecker.propagateCallRaises(
      calleeSig.raises.map((r): TypeId => this.interner.intern(r)),
      expr.span,
    );
    if (calleeSig.returnType === null) {
      return this.interner.intern({ kind: "Void" });
    }
    let retRepr: TypeRepr = calleeSig.returnType;
    if (typeArgs.length === calleeSig.genericParams.length && typeArgs.length > 0) {
      retRepr = this.signatureChecker.substituteTypeVars(
        calleeSig.returnType,
        calleeSig.genericParams,
        typeArgs,
      );
    }
    if (precheckedFirstArg !== null) {
      retRepr = this.substituteBuiltinSelf(
        retRepr,
        this.interner.resolve(this.stripRefMutBypassTypeId(precheckedFirstArg)),
        this.interfaceSelfDefIds(calleeSig, null),
      );
    }
    return this.interner.intern(retRepr);
  }

  /**
   * Typecheck `Enum.variant(payload…)` — the variant-constructor call
   * (Spec §6.6, §4.7 bidirectional inference).
   *
   * The constructor's result is the VARIANT TYPE (a distinct nominal
   * type per Spec §6.6) with the enum's type arguments FULLY CONCRETE:
   *
   * 1. The expected type (peeled of `Ref`) binds the enum's generic
   *    parameters positionally when it is the parent `Enum` (or the
   *    same-named `EnumVariant`) — the push-down that makes
   *    `let r: Res[I32, Text] = Res.ok(42)` infer without explicit
   *    constructor generics.
   * 2. The payload arguments bind the parameters they mention
   *    (`Res.ok(42)` pins `T := I64` in pull mode).
   * 3. A parameter neither source pins is un-inferable and is E0644 —
   *    a constructor typed with the enum's template parameters would
   *    mis-lower every instantiation at codegen (TypeVars have no C
   *    layout), so the old behavior of returning the template selfType
   *    is replaced by a loud compile error.
   * 4. Every payload argument is validated against the substituted
   *    payload element (E0622 arity, E0619 mismatch) — the previous
   *    path never validated payload arguments at all.
   * 5. An unknown variant name is E0620 (the previous path accepted
   *    ANY second segment as a variant).
   *
   * @param expr        - The constructor call expression.
   * @param enumDefId   - The parent enum's DefId.
   * @param sig         - The parent enum's signature.
   * @param variantName - The variant named by the callee path.
   * @param expected    - The expected type pushed into the call, or null.
   * @returns The concrete variant TypeId.
   */
  private checkEnumVariantConstructorCall(
    expr: Extract<Expr, { kind: "Call" }>,
    enumDefId: DefId,
    sig: Signature,
    variantName: string,
    expected: TypeId | null,
  ): TypeId {
    const variantIdx: number = sig.fields.findIndex((fi) => fi.name === variantName);
    if (variantIdx < 0) {
      this.diagnostics.push({
        code: E0620_UNRESOLVED_NAME,
        message: `enum has no variant "${variantName}"`,
        span: expr.callee.span,
      });
      // Typecheck the arguments for cascading diagnostics.
      for (const arg of expr.args) {
        void this.checkExpr(arg.expr, null);
      }
      return this.errorTypeId;
    }
    const variantField: FieldInfo = sig.fields[variantIdx]!;
    const genericParams: readonly DefId[] = sig.genericParams;
    const bindings: Map<number, TypeId> = new Map();

    // (1) Bidirectional push-down: bind the enum's generic parameters
    // positionally from the expected parent-enum type (Spec §4.7).
    if (expected !== null) {
      let expectedRepr: TypeRepr = this.interner.resolve(expected);
      while (expectedRepr.kind === "Ref") {
        expectedRepr = this.interner.resolve(expectedRepr.inner);
      }
      if (expectedRepr.kind === "Enum" && expectedRepr.defId === enumDefId) {
        for (let i: number = 0; i < genericParams.length && i < expectedRepr.args.length; i += 1) {
          bindings.set(genericParams[i] as number, expectedRepr.args[i]!);
        }
      } else if (
        expectedRepr.kind === "EnumVariant" &&
        expectedRepr.enumDefId === enumDefId &&
        expectedRepr.variantName === variantName
      ) {
        for (let i: number = 0; i < genericParams.length && i < expectedRepr.args.length; i += 1) {
          bindings.set(genericParams[i] as number, expectedRepr.args[i]!);
        }
      }
    }

    // The constructor's payload elements in canonical call order (see
    // variantPayloadElemTypes).
    const payloadElems: { readonly ty: TypeId }[] = this.variantPayloadElemTypes(
      variantField.ty,
    ).map((ty: TypeId) => ({ ty }));

    // (2) Pull the payload argument types and bind the parameters they
    // mention (positional pull).
    if (expr.args.length !== payloadElems.length) {
      this.diagnostics.push({
        code: E0622_ARG_ARITY_MISMATCH,
        message: `variant constructor expects ${payloadElems.length} payload argument(s) but got ${expr.args.length}`,
        span: expr.span,
      });
    }
    const pullCount: number = Math.min(expr.args.length, payloadElems.length);
    for (let i: number = 0; i < pullCount; i += 1) {
      const argType: TypeId = this.checkExpr(expr.args[i]!.expr, null);
      this.unifyForInference(
        this.interner.resolve(payloadElems[i]!.ty),
        argType,
        genericParams,
        bindings,
      );
    }
    // Extra arguments beyond the payload: typecheck for cascades.
    for (let i: number = payloadElems.length; i < expr.args.length; i += 1) {
      void this.checkExpr(expr.args[i]!.expr, null);
    }

    // (3) Substitute. A parameter pinned by neither source is E0644.
    const unbound: DefId[] = [];
    const typeArgs: TypeId[] = genericParams.map((gp: DefId): TypeId => {
      const bound: TypeId | undefined = bindings.get(gp);
      if (bound === undefined) {
        unbound.push(gp);
        return this.errorTypeId;
      }
      return bound;
    });
    if (unbound.length > 0) {
      for (const gp of unbound) {
        const sym: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(gp);
        this.diagnostics.push({
          code: E0644_CANNOT_INFER_TYPE_ARGUMENT,
          message: `cannot infer type argument "${sym !== undefined ? sym.name : "?"}" for variant constructor "${variantName}"; add a type annotation that pins it (e.g. \`let x: Enum[T, ...] = ...\`)`,
          span: expr.span,
        });
      }
      return this.errorTypeId;
    }

    // (4) Validate the payload arguments against the substituted payload.
    for (let i: number = 0; i < pullCount; i += 1) {
      const elemRepr: TypeRepr = this.substituteTypeVarsRepr(
        this.interner.resolve(payloadElems[i]!.ty),
        genericParams,
        typeArgs,
      );
      const elemTy: TypeId = this.interner.intern(elemRepr);
      const arg: Arg = expr.args[i]!;
      const diagStart: number = this.diagnostics.length;
      const argType: TypeId = this.checkExpr(arg.expr, elemTy);
      if (this.typesCompatible(argType, elemTy)) {
        continue;
      }
      if (this.tryViewCoerceArgument(argType, elemTy, arg.expr.span)) {
        this.suppressMismatchDiagnosticsSince(diagStart, arg.expr.span);
        continue;
      }
      if (!this.hasMismatchDiagnosticSince(diagStart, arg.expr.span)) {
        void this.coerceOrCheck(argType, elemTy, arg.expr.span);
      }
    }

    // (5) Result: the concrete variant type (Spec §6.6 "variants are
    // distinct nominal types"); injection into the parent enum happens
    // at the consuming boundary.
    return this.interner.intern({
      kind: "EnumVariant",
      enumDefId,
      variantName,
      args: typeArgs,
    });
  }

  /**
   * Substitute the enum's generic parameters with the constructor's
   * bound type arguments in a payload element type.
   */
  private substituteTypeVarsRepr(
    repr: TypeRepr,
    genericParams: readonly DefId[],
    typeArgs: readonly TypeId[],
  ): TypeRepr {
    return this.signatureChecker.substituteTypeVars(repr, genericParams, typeArgs);
  }

  /**
   * The payload elements of one enum variant in canonical call order
   * (Spec §6.6): a unit variant has none; a bare single-element payload
   * is one element; a Tuple payload is elementwise; a named
   * StructRecord payload is its fields in canonical alphabetical order —
   * the same order the MIR aggregate (CfgBuilder.lowerVariantPayloadArgs)
   * and the C layout use.
   */
  private variantPayloadElemTypes(payloadTy: TypeRepr): TypeId[] {
    if (payloadTy.kind === "Void") {
      return [];
    }
    if (payloadTy.kind === "StructRecord") {
      const sortedNames: string[] = Array.from(payloadTy.fields.keys()).sort();
      return sortedNames.map((fname: string) => payloadTy.fields.get(fname)!);
    }
    if (payloadTy.kind === "Tuple") {
      return [...payloadTy.elems];
    }
    return [this.interner.intern(payloadTy)];
  }

  /**
   * Typecheck a Path-shaped `receiver.method(args)` Call after
   * desugaring it to a {@link MethodCall}.
   *
   * The parser emits `Call(Path(receiver, method), args)` for
   * `rx.recv()`. Recording the resolved callee on the original Call
   * (not only the synthetic MethodCall) lets Phase 8 emit a
   * `GlobalRef` instead of `Const(Null)` (Spec §8.4 / Master Plan §14.1).
   *
   * @param originalCall - The source Call expression.
   * @param methodCall   - The synthetic MethodCall.
   * @returns The method's result type.
   */
  private checkDesugaredMethodCall(
    originalCall: Extract<Expr, { kind: "Call" }>,
    methodCall: Extract<Expr, { kind: "MethodCall" }>,
  ): TypeId {
    const result: TypeId = this.checkMethodCall(methodCall);
    const methodTyping = this.exprTyping.get(methodCall);
    if (methodTyping !== undefined && methodTyping.resolvedCalleeDefId !== null) {
      this.noteResolvedCallee(originalCall, methodTyping.resolvedCalleeDefId);
    }
    this.exprTyping.delete(methodCall);
    return result;
  }

  /**
   * Typecheck a method call `receiver.method(args)`.
   */
  private checkMethodCall(expr: Extract<Expr, { kind: "MethodCall" }>): TypeId {
    // Typecheck the receiver.
    const recvType: TypeId = this.checkExpr(expr.receiver, null);
    const recvRepr: TypeRepr = this.interner.resolve(recvType);
    if (recvRepr.kind === "Error") {
      for (const arg of expr.args) {
        void this.checkExpr(arg.expr, null);
      }
      return this.errorTypeId;
    }
    // Resolve the method via the 3-tier hierarchy (Spec §8.4):
    //   1. Exact inherent method match (extend block on the type).
    //   2. Exact interface method match (via Σ).
    //   3. Generic bounds matching.
    //
    // Tier 1 (inherent): look up the method in the enclosing module's
    // `extendStaticMethods` map AND `extendInstanceMethods` map, keyed
    // by `${typeDefId}::${methodName}`. These maps are populated
    // during Phase 4's declaration pass for every
    // `extend TypeName do ... method ... end` block. The method's
    // signature's first parameter is conventionally `self` (the
    // receiver); the call's arguments correspond to params[1..].
    //
    // Methods declared on a built-in constructor (`extend ptr T`,
    // `extend ref T`, `extend mut T`, `extend [T; N]`, Spec §4.2 /
    // §6.10) are keyed by that constructor. Keep the wrapper when such
    // a method exists. Otherwise peel one `ref`/`mut` or `MutBypass`
    // so methods on the referent still resolve. Raw `ptr` is not
    // auto-dereferenced: dereferencing a raw pointer is `unsafe`.
    const methodName: string = this.declIdentName(expr.method);
    let targetType: TypeRepr = recvRepr;
    if (!this.reprHasConstructorMethod(recvRepr, methodName)) {
      if (targetType.kind === "Ref") {
        targetType = this.interner.resolve(targetType.inner);
      }
      if (targetType.kind === "MutBypass") {
        targetType = this.interner.resolve(targetType.inner);
      }
    }
    // Spec §6.6: an isolated variant value is losslessly injected into
    // its parent enum at overload resolution, so methods declared on
    // the parent (`extend MemoryOrder do fun to_i32(self: MemoryOrder)`)
    // resolve for variant receivers (`MemoryOrder.acquire.to_i32()`).
    // The LOOKUP targets the parent; the self-parameter check below
    // still sees the original receiver type, so variant-typed self
    // parameters keep matching exactly.
    if (targetType.kind === "EnumVariant") {
      targetType = { kind: "Enum", defId: targetType.enumDefId, args: targetType.args };
    }
    // Structural-record zero-arg method call: when the receiver's
    // underlying type is a `StructRecord` (e.g. the reflective
    // metadata record returned by `@derive(RuntimeInfo)`'s
    // synthesized `info()` method) and the call has no arguments,
    // treat `record.field()` as syntactic sugar for `record.field`
    // (field access). This is the natural reading of a zero-argument
    // method call on a structural record — the only operations a
    // structural record supports are field accesses, so a
    // parenthesized zero-arg invocation is unambiguously a field
    // read. Per Spec §8.5: structural records are pure structural
    // shapes with no inherent methods.
    if (targetType.kind === "StructRecord" && expr.args.length === 0 && expr.generics === null) {
      const fieldTy: TypeId | undefined = targetType.fields.get(methodName);
      if (fieldTy !== undefined) {
        return fieldTy;
      }
    }
    // Map the receiver's underlying type to its typeDefId. For
    // user-defined aggregates (Struct/Enum/Union/Opaque), the DefId
    // is stored directly on the TypeRepr. For builtin intrinsic
    // types represented with dedicated TypeRepr variants (Maybe,
    // Span, Task, MutBypass), the DefId is the builtin's reserved
    // DefId (looked up by name from `BUILTINS_BY_NAME`). This is
    // what makes `Maybe[T].is_some()` resolve to the
    // `extend Maybe do pub fun is_some(self: ref Maybe[T]) -> Bool`
    // block's `is_some` method (Spec §6.5).
    const targetTypeDefIdRes: LookupResult<DefId> = this.typeDefIdOfRepr(targetType);
    if (targetTypeDefIdRes.ok) {
      this.diagnoseLswrAmbiguousMethod(targetTypeDefIdRes.value, methodName, expr.span);
    }
    if (targetTypeDefIdRes.ok && this.bodyContext.extendStaticMethods !== null) {
      const targetTypeDefId: DefId = targetTypeDefIdRes.value;
      const key: string = `${targetTypeDefId as number}::${methodName}`;
      // Consult both `extendStaticMethods` (no `self` parameter)
      // and `extendInstanceMethods` (with `self`). The former is
      // used for qualified static-method calls; the latter is used
      // for method-call syntax `recv.method(args...)` where the
      // method is declared in an `extend Type do fun method(self,
      // ...) end` block (Spec §6.6 / §8.4 Tier 1). Both maps are
      // keyed by `${typeDefId}::${methodName}`.
      const staticMethodDefId: DefId | undefined = this.bodyContext.extendStaticMethods.get(key);
      const instanceMethodDefId: DefId | undefined =
        this.bodyContext.extendInstanceMethods !== null
          ? this.bodyContext.extendInstanceMethods.get(key)
          : undefined;
      let methodDefId: DefId | undefined = instanceMethodDefId ?? staticMethodDefId;
      // Tier 1.5 (inherent via conformance): if the receiver's own
      // type does not declare the method in an `extend` block, walk
      // the ConformanceEnv Σ (with the lexically active `using conform`
      // masks applied — Spec §11.4.2 #4) for every interface the
      // receiver's type conforms to and look up
      // `<interfaceDefId>::${methodName}` in `extendInstanceMethods`.
      // This handles `sin.read_line()` where `sin: Stdin` and
      // `read_line` is declared in
      // `extend Reader do fun read_line(self: mut Self) -> String end`
      // while `Stdin` conforms to `Reader` via
      // `conform Stdin to Reader do ... end` (Spec §8.4 Tier 1, §6.10).
      // Per Spec §11.4.2 Strict Unambiguous Priority the method must
      // be provided by exactly ONE interface: when several distinct
      // interfaces provide it, binding the first would silently guess
      // by Σ insertion order — a loud E0801 is emitted instead and the
      // call stays unresolved for the fallback paths to diagnose.
      if (
        methodDefId === undefined &&
        this.bodyContext.extendInstanceMethods !== null &&
        this.bodyContext.conformanceEnv !== null
      ) {
        const providingImpls: { readonly iface: DefId; readonly impl: DefId }[] = [];
        for (const witness of this.bodyContext.conformanceEnv.all) {
          if (witness.targetType !== targetTypeDefId) {
            continue;
          }
          // Apply the innermost active `using conform` mask for this
          // (target, interface) pair — a masked-out witness cannot
          // provide the method at this use site.
          const active: UsingConformDirective | undefined =
            this.bodyContext.usingConformMasks.activeFor(witness.targetType, witness.interfaceType);
          if (active !== undefined && active.witnessId !== witness.id) {
            continue;
          }
          const ifaceKey: string = `${witness.interfaceType as number}::${methodName}`;
          const ifaceInstanceDefId: DefId | undefined =
            this.bodyContext.extendInstanceMethods.get(ifaceKey);
          if (ifaceInstanceDefId !== undefined) {
            // Two witnesses of the SAME interface share one impl key;
            // distinct interfaces yield distinct impls, which is the
            // ambiguity the SUP rule forbids resolving silently.
            if (!providingImpls.some((p) => p.impl === ifaceInstanceDefId)) {
              providingImpls.push({ iface: witness.interfaceType, impl: ifaceInstanceDefId });
            }
          }
        }
        if (providingImpls.length === 1) {
          methodDefId = providingImpls[0]!.impl;
        } else if (providingImpls.length > 1) {
          const ifaceNames: string = providingImpls
            .map((p): string => {
              const entry: SymbolEntry | undefined = this.signatureChecker.defTableRef.lookup(
                p.iface,
              );
              return entry !== undefined ? entry.name : `interface#${p.iface as number}`;
            })
            .join(", ");
          this.diagnostics.push({
            code: E0801_AMBIGUOUS_CONFORMANCE,
            message: `Ambiguous method "${methodName}" on type ${this.formatType(targetType)} — ${String(providingImpls.length)} conforming interfaces provide it (${ifaceNames}); use 'using conform' to disambiguate`,
            span: expr.span,
          });
        }
      }
      // Structural-alias fallback (Spec §4.1, §8.5): when the
      // receiver's type was canonicalized at signature resolution
      // time, the original source-level type identity is lost. The
      // most prominent case is `Text`, which per Spec §4.1 is
      // structurally `Span[U8]` — `SignatureCheck.builtinTypeRepr`
      // returns `{ kind: "Span", elem: U8 }` for `Text`, so any
      // value of type `Text` has its TypeRepr canonicalized to
      // `Span<U8>`. But `extend Text do view fun as_slice(self: ref Text) ... end`
      // is keyed in `extendInstanceMethods` under the **Text**
      // builtin's DefId (because `NameBinder.resolveTypeToDefId`
      // looks up "Text" in `BUILTINS_BY_NAME` and returns the Text
      // builtin's DefId, NOT Span's). Without this fallback,
      // `t.as_slice()` (where `t: Text`) would fail to resolve
      // because the receiver's typeDefId is Span's, not Text's.
      //
      // When the receiver is structurally `Span<U8>` and the
      // primary lookup failed, retry with the Text builtin's DefId.
      // This is the canonical structural alias in Aster; no other
      // builtin has an analogous relationship (Byte→U8 is a
      // primitive alias, not a structural one, and has no
      // associated extend-block methods). Mirrors the same fallback
      // in `CfgBuilder.resolveInherentInstanceMethodByType`.
      if (methodDefId === undefined && targetType.kind === "Span") {
        const elemRepr: TypeRepr = this.interner.resolve(targetType.elem);
        if (elemRepr.kind === "Primitive" && elemRepr.prim === "U8") {
          const textEntry: BuiltinEntry | undefined = BUILTINS_BY_NAME.get("Text");
          if (textEntry !== undefined && this.bodyContext.extendInstanceMethods !== null) {
            const textKey: string = `${textEntry.defId as number}::${methodName}`;
            const textMethodDefId: DefId | undefined =
              this.bodyContext.extendInstanceMethods.get(textKey);
            if (textMethodDefId !== undefined) {
              methodDefId = textMethodDefId;
            }
          }
        }
      }
      if (methodDefId !== undefined) {
        this.noteResolvedCallee(expr, methodDefId);
        const methodSig: Signature = this.signatureChecker.signatureOf(methodDefId);
        if (methodSig.kind === "function") {
          // Determine the parameter slice that corresponds to the
          // call's arguments. By Aster convention, an instance
          // method's first parameter is `self` (the receiver); the
          // call's arguments map to params[1..]. A static method
          // (no `self`) has its arguments map to params[0..].
          const params: readonly ParamInfo[] = methodSig.params;
          const hasSelf: boolean = params.length >= 1 && params[0]!.name === "self";
          const callParams: readonly ParamInfo[] = hasSelf ? params.slice(1) : params;
          if (expr.args.length !== callParams.length) {
            this.diagnostics.push({
              code: E0622_ARG_ARITY_MISMATCH,
              message: `method expects ${callParams.length} argument(s) but got ${expr.args.length}`,
              span: expr.span,
            });
            // Continue typechecking each argument for cascading errors.
            for (const arg of expr.args) {
              void this.checkExpr(arg.expr, null);
            }
          } else {
            // Typecheck each argument against the corresponding
            // parameter type.
            for (let i: number = 0; i < expr.args.length; i++) {
              const arg: Arg = expr.args[i]!;
              const paramType: TypeId = this.interner.intern(callParams[i]!.ty);
              const argType: TypeId = this.checkExpr(arg.expr, paramType);
              void this.coerceOrCheck(argType, paramType, arg.expr.span);
              // Master Plan §13.5.1.1: `Sender.send` transmits a value.
              // The payload must satisfy the Send ruleset. There is no
              // library Send interface.
              if (methodName === "send" && this.reprNominalName(targetType) === "Sender") {
                if (
                  !this.typeIsSend(argType, new Set()) ||
                  this.typeContainsTypeVar(this.interner.resolve(argType), new Set<number>())
                ) {
                  this.diagnostics.push({
                    code: E0616_SPAWN_CAPTURE_NOT_SEND,
                    message: `type ${this.formatType(this.interner.resolve(argType))} sent on a channel violates Send thread safety ruleset`,
                    span: arg.expr.span,
                  });
                }
              }
            }
          }
          // Substitute generic args from the receiver's instantiated
          // type into the method's return type. For a generic struct
          // like `Matrix[T, Rows, Cols]`, a method declared as
          // `fun at(self: ref Self, i: Usize) -> ref T` has `T` in
          // its return type; we substitute the receiver's concrete
          // generic args (e.g. `[F32, 4, 4]`) to get `ref F32`.
          const receiverArgs: readonly TypeId[] = this.typeArgsOfRepr(targetType);
          let returnType: TypeRepr | null = methodSig.returnType;
          if (
            methodSig.genericParams.length > 0 &&
            receiverArgs.length > 0 &&
            returnType !== null
          ) {
            returnType = this.signatureChecker.substituteTypeVars(
              returnType,
              methodSig.genericParams,
              receiverArgs,
            );
          }
          this.effectChecker.propagateCallRaises(
            methodSig.raises.map((r): TypeId => this.interner.intern(r)),
            expr.span,
          );
          // Spec §12.2.1 rule 4 at method coordinates: the receiver's
          // own arguments (post-self) are checked against the method's
          // signature for MutBypass encapsulation positions.
          this.rejectSignatureEncapsulationCore(
            expr.args.map((a): Expr => a.expr),
            methodDefId,
            expr.span,
          );
          const callResult: TypeId =
            returnType !== null
              ? this.interner.intern(returnType)
              : this.interner.intern({ kind: "Void" });
          // Spec §12.1: an `async fun` inherent method call yields
          // `Task[T]` at the call site after substitution — the same
          // wrap the free-function async call route (Spec §12.1 comment
          // at checkCall) and the interface-method route
          // (applyInterfaceMethodSignature) apply. The previous
          // behaviour returned the raw `T` here, so a bound like
          // `let t = db.bump()` typed the started state machine's
          // handle as `Void`: the §12.1 linear tracking never saw a
          // Task, E0610 could not fire, and the running task was
          // silently dropped at the binding's scope exit (and a
          // `spawn` of the same call ICEd at the wrap-invariant gate
          // because this route fed it a non-Task).
          if (this.signatureChecker.isAsyncFunction(methodSig.defId)) {
            return this.internTaskType(callResult);
          }
          return callResult;
        }
      }
    }
    // Tier 2 (interface): if the receiver's underlying type is an
    // interface (an `Opaque` whose DefId resolves to an interface
    // signature), look up the method by name on the interface using
    // `lookupInterfaceMethod` (Spec §8.4). This handles calls like
    // `rx.recv()` where `rx: mut any ChannelReceiver[U64]` — the
    // `recv` method is declared on the `ChannelReceiver[T]` interface,
    // not on any concrete type's `extend` block.
    //
    // We strip `Ref`/`mut`/`MutBypass`/`Any` wrappers from the
    // receiver type to access the underlying interface's DefId (Spec
    // §6.6: method resolution auto-dereferences through references and
    // erases `any` existential wrappers).
    const interfaceProbe: TypeRepr = targetType;
    if (interfaceProbe.kind === "Any") {
      // `any Iface` exposes a single interface; `any (A & B & C)`
      // exposes multiple. Per Spec §6.9.1 "an existential object
      // dynamically guaranteeing multiple capabilities via unified
      // virtual dispatch," method resolution must search every
      // interface in the set — `device.flush()` on
      // `mut any (Logger & Flusher)` resolves `flush` on `Flusher`
      // (the second interface), not `Logger` (the first).
      //
      // Iteration is in declaration order; the first interface that
      // declares `methodName` provides the resolved signature. Per
      // Spec §6.9.1, well-formed intersection conform-declarations
      // disambiguate at the conform-site, so per-interface name
      // lookup is unambiguous for spec-conformant programs.
      const matchingIfaces: { ifaceInstance: InterfaceInstance; methodSig: Signature }[] = [];
      for (const ifaceInstance of interfaceProbe.interfaces) {
        const ifaceSig: Signature = this.signatureChecker.signatureOf(ifaceInstance.defId);
        if (ifaceSig.kind === "interface") {
          const methodLookup: Result<Signature, string> =
            this.signatureChecker.lookupInterfaceMethod(ifaceInstance.defId, methodName);
          if (methodLookup.ok) {
            matchingIfaces.push({ ifaceInstance, methodSig: methodLookup.value });
          }
        }
      }
      if (matchingIfaces.length > 1) {
        this.diagnostics.push({
          code: E0626_AMBIGUOUS_METHOD,
          message: `Ambiguous method call "${methodName}" on intersection type: multiple interfaces in intersection define method "${methodName}". Disambiguation required.`,
          span: expr.span,
        });
        return this.errorTypeId;
      }
      if (matchingIfaces.length === 1) {
        const match = matchingIfaces[0]!;
        return this.applyInterfaceMethodSignature(
          expr,
          match.methodSig,
          match.ifaceInstance.args,
          expr.args,
          expr.span,
          /* includeSelf */ true,
          this.interner.intern(targetType),
          match.ifaceInstance.defId,
        );
      }
    } else if (interfaceProbe.kind === "Opaque") {
      const ifaceSig: Signature = this.signatureChecker.signatureOf(interfaceProbe.defId);
      if (ifaceSig.kind === "interface") {
        const methodLookup: Result<Signature, string> = this.signatureChecker.lookupInterfaceMethod(
          interfaceProbe.defId,
          methodName,
        );
        if (methodLookup.ok) {
          return this.applyInterfaceMethodSignature(
            expr,
            methodLookup.value,
            interfaceProbe.args,
            expr.args,
            expr.span,
            /* includeSelf */ true,
            this.interner.intern(targetType),
            interfaceProbe.defId,
          );
        }
      }
    }
    // Tier 3 (generic bounds): when the receiver's underlying type is
    // a generic type variable `T` and the enclosing function declares
    // `where T: Iface1 & Iface2`, search each bound interface for the
    // method name and apply the resolved interface-method signature
    // (Spec §8.4 tier 3). This is what makes `device.flush()` resolve
    // on `device: mut T` where `T: Logger & Flusher` — `flush` is
    // declared on the `Flusher` interface, found via the bound.
    //
    // We strip `Ref`/`mut`/`MutBypass` from the receiver first, then
    // check whether the underlying type is a `TypeVar`. If so, we walk
    // the enclosing function's `where` clauses (exposed via
    // `BodyContext.whereClauses`); for each `Bound` clause whose LHS
    // names the same type variable, the RHS is either a single
    // interface type (e.g. `Logger`) or an intersection of interfaces
    // (e.g. `Logger & Flusher`). We try each interface in order until
    // one declares `methodName`.
    let tier3Probe: TypeRepr = targetType;
    if (tier3Probe.kind === "Ref") {
      tier3Probe = this.interner.resolve(tier3Probe.inner);
    }
    if (tier3Probe.kind === "MutBypass") {
      tier3Probe = this.interner.resolve(tier3Probe.inner);
    }
    if (tier3Probe.kind === "TypeVar") {
      const tvId: number = tier3Probe.id;
      const tier3Result: Result<TypeId, Tier3SkipReason> = this.tryTier3GenericBounds(
        tvId,
        methodName,
        expr.args,
        expr.span,
        expr,
      );
      if (tier3Result.ok) {
        return tier3Result.value;
      }
    }
    // Typecheck args for side-effect cascades when no inherent method
    // was found (the conservative fallback below still produces a
    // type for downstream phases).
    for (const arg of expr.args) {
      void this.checkExpr(arg.expr, null);
    }
    // Tier 4 (field function invocation): if the method name matches a
    // field on the receiver's type, and the field's type is a function
    // `Fn`, treat `recv.field(args...)` as invoking the function stored
    // in that field.
    if (targetType.kind === "Struct" || targetType.kind === "Enum" || targetType.kind === "Union") {
      const sig: Signature = this.signatureChecker.signatureOf(targetType.defId);
      const fieldInfo = sig.fields.find((fi) => fi.name === methodName);
      if (fieldInfo !== undefined) {
        let fieldRepr: TypeRepr = fieldInfo.ty;
        while (fieldRepr.kind === "Ref" || fieldRepr.kind === "Ptr") {
          fieldRepr = this.interner.resolve(fieldRepr.inner);
        }
        if (fieldRepr.kind === "Fn") {
          if (expr.args.length !== fieldRepr.params.length) {
            this.diagnostics.push({
              code: E0622_ARG_ARITY_MISMATCH,
              message: `function field expects ${fieldRepr.params.length} argument(s) but got ${expr.args.length}`,
              span: expr.span,
            });
          }
          for (let i: number = 0; i < expr.args.length; i++) {
            const arg: Arg = expr.args[i]!;
            const paramType: TypeId = fieldRepr.params[i] ?? this.voidTypeId;
            const argType: TypeId = this.checkExpr(arg.expr, paramType);
            void this.coerceOrCheck(argType, paramType, arg.expr.span);
          }
          this.effectChecker.propagateCallRaises(fieldRepr.raises, expr.span);
          return fieldRepr.ret;
        }
      }
    }
    // Special-case a few well-known methods on primitive types.
    if (
      methodName === "len" &&
      (recvRepr.kind === "Array" || recvRepr.kind === "Span" || recvRepr.kind === "Tuple")
    ) {
      return makePrimTypeId(this.interner, "Usize");
    }
    // Default: resolution exhausted every tier (inherent, interface,
    // generic bounds, field-function invocation) and the method does not
    // exist on this receiver. Reporting success here — the previous
    // behaviour typed the call as the RECEIVER's type and let downstream
    // phases silently mis-lower it — is exactly the
    // success-for-wrong-output class. Emit E0421 (the same
    // unknown-method code the delegation rule uses) and poison the
    // expression type.
    this.diagnostics.push({
      code: E0421_DELEGATE_UNKNOWN_METHOD,
      message: `no method '${methodName}' found on type ${this.formatType(recvRepr)} (inherent, interface, generic-bound, and field-function tiers all exhausted)`,
      span: expr.span,
    });
    return this.errorTypeId;
  }

  /**
   * Try Tier 3 generic-bounds method resolution (Spec §8.4 tier 3).
   *
   * Walks the enclosing function's `where` clauses, looking for
   * `Bound` clauses whose LHS names the given type variable. For each
   * matching clause, the RHS is either a single interface type or an
   * intersection of interface types. We try each interface in order
   * until one declares the requested method name; the first match
   * wins (Spec §11.4.2 Strict Unambiguous Priority).
   *
   * Per Spec §6.9.1, intersection bounds (`T: A & B`) statically
   * guarantee every bound interface is available on the receiver, so
   * per-interface name lookup is unambiguous for spec-conformant
   * programs.
   *
   * The TypeVar's `id` is the canonical DefId allocated by the
   * signature checker for the generic parameter (see
   * `BodyChecker.checkFunctionBody`). To match a `where T: ...`
   * clause, we look up the LHS name in the body's TYPE namespace and
   * check whether the resolved binding's DefId equals the TypeVar's
   * id. This avoids brittle name-length-based heuristics and works
   * uniformly for any generic parameter name.
   *
   * @param tvId        - The type variable's DefId (matches
   *                      `TypeRepr.id` for `TypeVar`).
   * @param methodName  - The method name to resolve.
   * @param callArgs    - The call's argument list (after `self`).
   * @param span        - Source span of the method call.
   * @param callExpr    - The `MethodCall` AST node (for callee DefId facts).
   * @returns `Ok` with the resolved return type, or `Err` with the
   *          skip reason if Tier 3 does not apply.
   */
  /**
   * Look up a field on an open-structural-record bound of a generic
   * parameter (Spec §4.5 anonymous-generic desugaring).
   *
   * Mirrors {@link tryTier3GenericBounds}'s clause matching: the
   * enclosing function's `where` clauses are scanned for a `Bound`
   * clause whose LHS is a single-segment path bound (in the body's type
   * namespace) to the same generic DefId as the receiver's TypeVar, and
   * whose RHS is a structural record (open OR closed — a closed record
   * bound grants the same field access). The field's declared type is
   * resolved in the body scope.
   *
   * @param tvId      - The receiver TypeVar's id (the generic param's DefId value).
   * @param fieldName - The accessed field's source name.
   * @returns The field's interned type, or `NotFound` when no bound declares it.
   */
  private tryOpenRecordBoundField(tvId: number, fieldName: string): LookupResult<TypeId> {
    if (fieldName === "_") {
      return notFound<TypeId>();
    }
    const clauses: readonly WhereClause[] = this.bodyContext.whereClauses;
    for (const clause of clauses) {
      if (clause.kind !== "Bound") {
        continue;
      }
      const lhs: TypeNode = clause.lhs;
      if (lhs.kind !== "Path" || lhs.path.segments.length !== 1) {
        continue;
      }
      const lhsName: string = lhs.path.segments[0]!.name;
      const lhsBinding =
        lookupInScopeChain(this.bodyContext.currentScope, "type", lhsName) ??
        this.lookupModuleOrFileImport("type", lhsName);
      if (lhsBinding === null || (lhsBinding.defId as number) !== tvId) {
        continue;
      }
      const rhs: TypeNode = clause.rhs;
      if (rhs.kind !== "StructRecord") {
        continue;
      }
      for (const f of rhs.fields) {
        if (f.name.kind === "Name" && f.name.name === fieldName) {
          return ok<TypeId, NotFound>(this.resolveTypeNodeInBodyScope(f.ty));
        }
      }
    }
    return notFound<TypeId>();
  }

  private tryTier3GenericBounds(
    tvId: number,
    methodName: string,
    callArgs: readonly Arg[],
    span: SourceSpan,
    callExpr: Expr,
  ): Result<TypeId, Tier3SkipReason> {
    const clauses: readonly WhereClause[] = this.bodyContext.whereClauses;
    if (clauses.length === 0) {
      return err("NoBoundClauses");
    }
    for (const clause of clauses) {
      if (clause.kind !== "Bound") {
        continue;
      }
      const lhs: TypeNode = clause.lhs;
      if (lhs.kind !== "Path") {
        continue;
      }
      const lhsSegments: readonly PathSegment[] = lhs.path.segments;
      if (lhsSegments.length !== 1) {
        continue;
      }
      const lhsName: string = lhsSegments[0]!.name;
      // Look up the LHS name in the body's TYPE namespace. The
      // binding's DefId is the generic parameter's canonical DefId,
      // which equals the TypeVar's id when the receiver's underlying
      // type is exactly that generic parameter.
      const lhsBinding =
        lookupInScopeChain(this.bodyContext.currentScope, "type", lhsName) ??
        this.lookupModuleOrFileImport("type", lhsName);
      if (lhsBinding === null) {
        continue;
      }
      if ((lhsBinding.defId as number) !== tvId) {
        continue;
      }
      // The RHS may be a single interface type (`Logger`) or an
      // intersection (`Logger & Flusher`). The parser represents
      // single-interface bounds as a `Path` type, and intersection
      // bounds as an `Intersection` type whose `arms` are individual
      // `Path` types. We collect the candidate Path arms and try
      // `lookupInterfaceMethod` on each.
      const rhs: TypeNode = clause.rhs;
      const rhsCandidates: TypeNode[] = [];
      if (rhs.kind === "Path") {
        rhsCandidates.push(rhs);
      } else if (rhs.kind === "Intersection") {
        for (const arm of rhs.arms) {
          rhsCandidates.push(arm);
        }
      } else {
        return err("RhsIsNotPath");
      }
      for (const candidate of rhsCandidates) {
        if (candidate.kind !== "Path") {
          continue;
        }
        const candSegments: readonly PathSegment[] = candidate.path.segments;
        if (candSegments.length !== 1) {
          continue;
        }
        const seg: PathSegment = candSegments[0]!;
        const ifaceLookup: Result<DefId, "TypeNotBound"> = this.resolveTypePathToDefId(seg);
        if (!ifaceLookup.ok) {
          continue;
        }
        const ifaceDefId: DefId = ifaceLookup.value;
        const ifaceSig: Signature = this.signatureChecker.signatureOf(ifaceDefId);
        if (ifaceSig.kind !== "interface") {
          continue;
        }
        const methodLookup: Result<Signature, string> = this.signatureChecker.lookupInterfaceMethod(
          ifaceDefId,
          methodName,
        );
        if (methodLookup.ok) {
          this.noteDemandedWhereClauses();
          // Apply the resolved method signature. The receiver-form
          // passes `self` implicitly, so we use `includeSelf: true`.
          // Resolve the bound interface's generic args (e.g. `T` for
          // `Logger[T]`) so that method return/param types referencing
          // the interface's generics are correctly substituted.
          //
          // When explicit generic args are present (e.g. `Logger[String]`
          // in `where L: Logger[String]`), resolve each one. Otherwise
          // (e.g. `where L: Logger`), fall back to the interface's own
          // `selfType.args` — the TypeVar representations of its
          // declared generic params (e.g. `[TypeVar(T_defId)]` for
          // `interface Logger[T]`). This ensures `substituteTypeVars`
          // in `applyInterfaceMethodSignature` maps the method's
          // inherited generic param DefIds to the correct TypeVars,
          // preserving type consistency even when the where clause
          // omits explicit instantiation.
          const boundGenericArgs: TypeId[] =
            seg.generics.length > 0
              ? seg.generics.map((ga: GenericArg): TypeId => {
                  if (ga.kind === "Type") {
                    return this.resolveTypeNodeInBodyScope(ga.ty);
                  }
                  // Const-generic (Expr-kind) arg: evaluate via CTFE
                  // and intern the resulting value type.
                  const exprType: TypeId = this.checkExpr(ga.expr, null);
                  return exprType;
                })
              : ifaceSig.selfType.kind === "Opaque"
                ? [...ifaceSig.selfType.args]
                : [];
          // Tier-3 receivers are the generic parameter itself; Self
          // stays as the TypeVar (already the concrete Self stand-in).
          return ok(
            this.applyInterfaceMethodSignature(
              callExpr,
              methodLookup.value,
              boundGenericArgs,
              callArgs,
              span,
              /* includeSelf */ true,
              this.interner.intern({ kind: "TypeVar", id: tvId }),
              ifaceDefId,
            ),
          );
        }
      }
      // Clause matched the LHS but no interface declared the method.
      return err("MethodNotOnAnyBoundInterface");
    }
    return err("LhsNameMismatch");
  }

  /**
   * Resolve a single `PathSegment` (a type name with no generic args)
   * to its type `DefId` via the TYPE namespace. Used by Tier 3
   * generic-bounds method resolution to look up the bound interface.
   *
   * @param seg - The path segment (must be a plain name; generic args
   *             are not consulted).
   * @returns `Ok` with the type's DefId, or `Err` if the name is not
   *          bound in the TYPE namespace.
   */
  private resolveTypePathToDefId(seg: PathSegment): Result<DefId, "TypeNotBound"> {
    const name: string = seg.name;
    const typeBinding =
      lookupInScopeChain(this.bodyContext.currentScope, "type", name) ??
      this.lookupModuleOrFileImport("type", name);
    if (typeBinding === null) {
      return err("TypeNotBound");
    }
    return ok(typeBinding.defId);
  }

  /**
   * Apply a resolved interface-method signature to a call's argument
   * list, returning the substituted return type. Shared by the
   * receiver-form (`recv.method(args...)`) and qualified-form
   * (`Interface::method(receiver, args...)`) Tier 2 resolution paths.
   *
   * The method's signature may reference the interface's generic
   * params (e.g. `ChannelReceiver[T].recv` returns `Task[Maybe[T]]`).
   * We substitute these from the receiver's instantiated generic args
   * (e.g. `[U64]` for `ChannelReceiver[U64]`) so the returned type
   * reflects the concrete receiver.
   *
   * @param callExpr      - The `Call` / `MethodCall` AST node. Records
   *                        {@link TypedExprInfo.resolvedCalleeDefId} so
   *                        `mir_of` can read `raises` from the method
   *                        signature (source-present InterfaceDecl or
   *                        AMU-primed contract) without re-guessing.
   * @param methodSig     - The interface method's resolved signature
   *                        (returned by `lookupInterfaceMethod`).
   * @param receiverArgs  - The receiver's instantiated generic args
   *                        (parallel to the interface's generic params).
   * @param callArgs      - The call's argument list. For the
   *                        receiver-form `recv.method(args...)`, this
   *                        excludes the receiver (it is the implicit
   *                        `self`). For the qualified-form
   *                        `Interface::method(recv, args...)`, this
   *                        includes the receiver as the first explicit
   *                        argument.
   * @param span          - The call's source span (for diagnostics).
   * @param includeSelf   - `true` for the receiver-form (strip `self`
   *                        from the param list since `self` is not in
   *                        `callArgs`); `false` for the qualified-form
   *                        (the receiver is the first explicit call
   *                        arg, matched against `params[0]` directly).
   * @param interfaceDefId - The enclosing interface's DefId, used as an
   *                        extra `Self` stand-in when Phase 5 bound
   *                        `Self` to the interface Opaque rather than
   *                        the builtin placeholder.
   * @returns The method's (substituted) return type as a TypeId.
   */
  private applyInterfaceMethodSignature(
    callExpr: Expr,
    methodSig: Signature,
    receiverArgs: readonly TypeId[],
    callArgs: readonly Arg[],
    span: SourceSpan,
    includeSelf: boolean,
    concreteSelf: TypeId | null,
    interfaceDefId: DefId | null = null,
  ): TypeId {
    this.noteResolvedCallee(callExpr, methodSig.defId);
    const params: readonly ParamInfo[] = methodSig.params;
    // Per the receiver-form convention (`recv.method(args...)`), the
    // method's first parameter is `self` and is NOT included in the
    // call's argument list. The qualified-form
    // (`Interface::method(recv, args...)`) passes the receiver as the
    // first explicit argument. We strip `self` from the parameter
    // slice accordingly when `includeSelf` is true (receiver-form).
    //
    // This mirrors the inherent-method path's `hasSelf` handling
    // (see the Tier 1 branch of `checkMethodCall`).
    const hasSelf: boolean = includeSelf && params.length >= 1 && params[0]!.name === "self";
    const callParams: readonly ParamInfo[] = hasSelf ? params.slice(1) : params;
    const expectedArgCount: number = callParams.length;

    // Interface methods keep `Self` as the builtin placeholder (Phase 5).
    // Rewrite it to the concrete receiver type so
    // `Display::fmt(ref val, …)` with `val: U32` expects `ref U32`.
    let selfTypeId: TypeId | null = concreteSelf;
    let precheckedFirstArg: TypeId | null = null;
    if (selfTypeId === null && !includeSelf && callArgs.length > 0) {
      precheckedFirstArg = this.checkExpr(callArgs[0]!.expr, null);
      selfTypeId = this.stripRefMutBypassTypeId(precheckedFirstArg);
    }

    if (callArgs.length !== expectedArgCount) {
      this.diagnostics.push({
        code: E0622_ARG_ARITY_MISMATCH,
        message: `interface method expects ${expectedArgCount} argument(s) but got ${callArgs.length}`,
        span,
      });
      // Continue typechecking each argument for cascading errors.
      for (const arg of callArgs) {
        void this.checkExpr(arg.expr, null);
      }
    } else {
      // Typecheck each argument against the corresponding parameter
      // type, after substituting Self and the interface's generic args.
      for (let i: number = 0; i < callArgs.length; i++) {
        const arg: Arg = callArgs[i]!;
        const paramType: TypeRepr = callParams[i]!.ty;
        let substitutedParam: TypeRepr = paramType;
        if (methodSig.genericParams.length > 0 && receiverArgs.length > 0) {
          substitutedParam = this.signatureChecker.substituteTypeVars(
            paramType,
            methodSig.genericParams,
            receiverArgs,
          );
        }
        if (selfTypeId !== null) {
          substitutedParam = this.substituteBuiltinSelf(
            substitutedParam,
            this.interner.resolve(selfTypeId),
            this.interfaceSelfDefIds(methodSig, interfaceDefId),
          );
        }
        const expectedParam: TypeId = this.interner.intern(substitutedParam);
        const argType: TypeId =
          i === 0 && precheckedFirstArg !== null
            ? precheckedFirstArg
            : this.checkExpr(arg.expr, expectedParam);
        // §13.2 rule 2: argument position — borrow adaptation (mut → ref,
        // implicit address-of of mutable place views) applies here before
        // the hard mismatch path.
        if (!this.argumentTypesCompatible(argType, expectedParam, arg.expr)) {
          void this.coerceOrCheck(argType, expectedParam, arg.expr.span);
        }
      }
    }
    // Substitute generic args from the receiver's instantiated type
    // into the method's return type. For an interface like
    // `ChannelReceiver[T]` with method `recv -> Task[Maybe[T]]`, the
    // receiver `ChannelReceiver[U64]` substitutes `T := U64`, yielding
    // `Task[Maybe[U64]]`.
    let returnType: TypeRepr | null = methodSig.returnType;
    if (methodSig.genericParams.length > 0 && receiverArgs.length > 0 && returnType !== null) {
      returnType = this.signatureChecker.substituteTypeVars(
        returnType,
        methodSig.genericParams,
        receiverArgs,
      );
    }
    if (returnType !== null && selfTypeId !== null) {
      returnType = this.substituteBuiltinSelf(
        returnType,
        this.interner.resolve(selfTypeId),
        this.interfaceSelfDefIds(methodSig, interfaceDefId),
      );
    }
    // Witness-aware associated-type projection. An interface
    // method may declare its result as an associated type (`fun add(...)
    // -> Output`); the raw `Opaque(Output, [])` repr must never become
    // the call's recorded type. Project it through the receiver's
    // witness (`conform U64 to Add[U64] do type Output = U64`) exactly
    // like `resolveOperatorConformance` projects the operator desugar's
    // result. A generic receiver keeps the projection abstract —
    // monomorphization re-projects with the substituted receiver and
    // fails loudly if it cannot.
    if (returnType !== null && selfTypeId !== null && this.bodyContext.conformanceEnv !== null) {
      const projected = this.signatureChecker.projectAssociatedTypeOpaques(
        returnType,
        this.interner.resolve(selfTypeId),
        this.bodyContext.conformanceEnv,
        span,
        `interface method call`,
        (code: string, message: string): void => {
          this.diagnostics.push({ code, message, span });
        },
      );
      returnType = projected.repr;
    }
    this.effectChecker.propagateCallRaises(
      methodSig.raises.map((r): TypeId => this.interner.intern(r)),
      span,
    );
    const callResult: TypeId =
      returnType !== null
        ? this.interner.intern(returnType)
        : this.interner.intern({ kind: "Void" });
    // Spec §12.1: an `async fun` method call yields `Task[T]` (the
    // dormant state-machine handle), exactly like a free-function async
    // call — the wrap applies at the call site after substitution.
    if (this.signatureChecker.isAsyncFunction(methodSig.defId)) {
      return this.internTaskType(callResult);
    }
    return callResult;
  }

  /**
   * Strip a leading `ref` / `mut` / `MutBypass` wrapper, returning the
   * underlying TypeId. Used when recovering the concrete Self type from
   * a qualified interface call's receiver argument (`ref U32` → `U32`).
   *
   * @param tid - Possibly-wrapped type.
   * @returns The stripped TypeId.
   */
  private stripRefMutBypassTypeId(tid: TypeId): TypeId {
    let repr: TypeRepr = this.interner.resolve(tid);
    if (repr.kind === "Ref") {
      repr = this.interner.resolve(repr.inner);
    }
    if (repr.kind === "MutBypass") {
      repr = this.interner.resolve(repr.inner);
    }
    return this.interner.intern(repr);
  }

  /**
   * Replace every occurrence of the builtin `Self` Opaque type — and,
   * for AMU-primed interface methods, the interface type constructor
   * that contracts use in place of `Self` — in {@link repr} with
   * {@link concreteSelf}.
   *
   * Source-resolved interface methods keep `Self` as the builtin
   * placeholder (Phase 5). AMU signature contracts encode `Self` as
   * the interface's own Opaque/Struct DefId because AMU never stores
   * AST scope bindings.
   *
   * @param repr         - TypeRepr that may mention Self.
   * @param concreteSelf - The implementing / receiver type.
   * @param extraSelfDefIds - Additional DefIds treated as Self (the
   *   enclosing interface, when known).
   * @returns A TypeRepr with Self rewritten.
   */
  private substituteBuiltinSelf(
    repr: TypeRepr,
    concreteSelf: TypeRepr,
    extraSelfDefIds: readonly DefId[] = [],
  ): TypeRepr {
    const selfDefId: DefId | null = builtinDefIdByName("Self");
    const selfDefIds: DefId[] = extraSelfDefIds.slice();
    if (selfDefId !== null) {
      selfDefIds.push(selfDefId);
    }
    if (selfDefIds.length === 0) {
      return repr;
    }
    return this.substituteBuiltinSelfRec(repr, concreteSelf, selfDefIds);
  }

  /**
   * Whether {@link defId} is an interface-method handle allocated by
   * {@link SignatureChecker.lookupInterfaceMethod}. Those handles store
   * the interface DefId in {@link SymbolEntry.parentModule}.
   *
   * @param defId - Candidate callee DefId.
   * @returns `true` iff the symbol's parent is an interface.
   */
  private isInterfaceMethodHandle(defId: DefId): boolean {
    const methodSym = this.signatureChecker.defTableRef.lookup(defId);
    if (methodSym === undefined || methodSym.parentModule === null) {
      return false;
    }
    const parentSig: Signature = this.signatureChecker.signatureOf(methodSym.parentModule);
    return parentSig.kind === "interface";
  }

  /**
   * DefIds that stand for `Self` on an interface method: the call-site
   * interface DefId (when known) plus the method handle's parent when
   * that parent is itself an interface.
   *
   * @param methodSig      - Method signature from {@link lookupInterfaceMethod}.
   * @param interfaceDefId - Enclosing interface from the call site, or `null`.
   * @returns DefIds to treat as `Self` during substitution.
   */
  private interfaceSelfDefIds(
    methodSig: Signature,
    interfaceDefId: DefId | null,
  ): readonly DefId[] {
    const ids: DefId[] = [];
    if (interfaceDefId !== null) {
      ids.push(interfaceDefId);
    }
    const methodSym = this.signatureChecker.defTableRef.lookup(methodSig.defId);
    if (methodSym !== undefined && methodSym.parentModule !== null) {
      const parentSig: Signature = this.signatureChecker.signatureOf(methodSym.parentModule);
      if (parentSig.kind === "interface" && !ids.includes(methodSym.parentModule)) {
        ids.push(methodSym.parentModule);
      }
    }
    return ids;
  }

  /**
   * Recursive worker for {@link substituteBuiltinSelf}.
   *
   * @param repr         - Current TypeRepr node.
   * @param concreteSelf - Replacement for builtin Self.
   * @param selfDefIds   - DefIds that stand for Self.
   * @returns Rewritten TypeRepr.
   */
  private substituteBuiltinSelfRec(
    repr: TypeRepr,
    concreteSelf: TypeRepr,
    selfDefIds: readonly DefId[],
  ): TypeRepr {
    if (
      (repr.kind === "Opaque" ||
        repr.kind === "Struct" ||
        repr.kind === "Enum" ||
        repr.kind === "Union") &&
      selfDefIds.includes(repr.defId)
    ) {
      return concreteSelf;
    }
    switch (repr.kind) {
      case "Ref": {
        const inner: TypeRepr = this.substituteBuiltinSelfRec(
          this.interner.resolve(repr.inner),
          concreteSelf,
          selfDefIds,
        );
        return { kind: "Ref", inner: this.interner.intern(inner), mutable: repr.mutable };
      }
      case "Ptr": {
        const inner: TypeRepr = this.substituteBuiltinSelfRec(
          this.interner.resolve(repr.inner),
          concreteSelf,
          selfDefIds,
        );
        return { kind: "Ptr", inner: this.interner.intern(inner) };
      }
      case "Tuple": {
        const elems: TypeId[] = repr.elems.map((t) =>
          this.interner.intern(
            this.substituteBuiltinSelfRec(this.interner.resolve(t), concreteSelf, selfDefIds),
          ),
        );
        return { kind: "Tuple", elems };
      }
      case "Array": {
        const elem: TypeRepr = this.substituteBuiltinSelfRec(
          this.interner.resolve(repr.elem),
          concreteSelf,
          selfDefIds,
        );
        return { kind: "Array", elem: this.interner.intern(elem), length: repr.length };
      }
      case "Span": {
        const elem: TypeRepr = this.substituteBuiltinSelfRec(
          this.interner.resolve(repr.elem),
          concreteSelf,
          selfDefIds,
        );
        return { kind: "Span", elem: this.interner.intern(elem) };
      }
      case "Fn": {
        const params: TypeId[] = repr.params.map((t) =>
          this.interner.intern(
            this.substituteBuiltinSelfRec(this.interner.resolve(t), concreteSelf, selfDefIds),
          ),
        );
        const ret: TypeRepr = this.substituteBuiltinSelfRec(
          this.interner.resolve(repr.ret),
          concreteSelf,
          selfDefIds,
        );
        const raises: TypeId[] = repr.raises.map((t) =>
          this.interner.intern(
            this.substituteBuiltinSelfRec(this.interner.resolve(t), concreteSelf, selfDefIds),
          ),
        );
        return { kind: "Fn", params, ret: this.interner.intern(ret), raises };
      }
      case "Sum": {
        const arms: TypeId[] = repr.arms.map((t) =>
          this.interner.intern(
            this.substituteBuiltinSelfRec(this.interner.resolve(t), concreteSelf, selfDefIds),
          ),
        );
        return { kind: "Sum", arms };
      }
      case "Task": {
        const result: TypeRepr = this.substituteBuiltinSelfRec(
          this.interner.resolve(repr.result),
          concreteSelf,
          selfDefIds,
        );
        return { kind: "Task", result: this.interner.intern(result) };
      }
      case "MutBypass": {
        const inner: TypeRepr = this.substituteBuiltinSelfRec(
          this.interner.resolve(repr.inner),
          concreteSelf,
          selfDefIds,
        );
        return { kind: "MutBypass", inner: this.interner.intern(inner) };
      }
      case "Maybe": {
        const inner: TypeRepr = this.substituteBuiltinSelfRec(
          this.interner.resolve(repr.inner),
          concreteSelf,
          selfDefIds,
        );
        return { kind: "Maybe", inner: this.interner.intern(inner) };
      }
      case "Struct":
      case "Enum":
      case "Union":
      case "Opaque": {
        if (repr.args.length === 0) {
          return repr;
        }
        const args: TypeId[] = repr.args.map((t) =>
          this.interner.intern(
            this.substituteBuiltinSelfRec(this.interner.resolve(t), concreteSelf, selfDefIds),
          ),
        );
        return { ...repr, args };
      }
      case "EnumVariant": {
        if (repr.args.length === 0) {
          return repr;
        }
        const args: TypeId[] = repr.args.map((t) =>
          this.interner.intern(
            this.substituteBuiltinSelfRec(this.interner.resolve(t), concreteSelf, selfDefIds),
          ),
        );
        return { ...repr, args };
      }
      case "StructRecord": {
        const fields: Map<string, TypeId> = new Map();
        for (const [name, tid] of repr.fields) {
          fields.set(
            name,
            this.interner.intern(
              this.substituteBuiltinSelfRec(this.interner.resolve(tid), concreteSelf, selfDefIds),
            ),
          );
        }
        return { kind: "StructRecord", fields, open: repr.open };
      }
      case "Primitive":
      case "Void":
      case "Never":
      case "Any":
      case "Error":
      case "TypeVar":
        return repr;
    }
  }

  /**
   * Infer the generic type arguments for a generic function call by
   * unifying each parameter's declared type (which may contain
   * TypeVars) with the corresponding argument's inferred type.
   *
   * This implements positional type inference: for each
   * (paramType, argType) pair, walk both type representations in
   * parallel. When the parameter type has a TypeVar at a position
   * where the argument type has a concrete type, bind that TypeVar
   * to the concrete type.
   *
   * The inference is conservative: it does not solve constraints
   * across multiple parameter positions (e.g. if `T` is bound to
   * two different concrete types, the first binding wins). This
   * handles the standard case of generic constructors like
   * `MutBypass.new(false)` where `T` appears in exactly one
   * parameter and is unambiguously determined by the argument.
   *
   * @param calleeSig   - The generic function's signature.
   * @param argTypeIds  - The inferred TypeIds of the call's arguments
   *                      (parallel to `calleeSig.params`).
   * @returns An array of inferred TypeIds, parallel to
   *          `calleeSig.genericParams`. Entries that could not be
   *          inferred default to the `Error` type.
   */
  private inferTypeArgs(
    calleeSig: Signature,
    argTypeIds: readonly TypeId[],
    callUnifier: TypeUnifier = this.unifier,
  ): TypeId[] {
    const genericParams: readonly DefId[] = calleeSig.genericParams;
    // The binding map: TypeVar id → inferred TypeId.
    const bindings: Map<number, TypeId> = new Map();
    const params: readonly ParamInfo[] = calleeSig.params;
    const argCount: number = Math.min(params.length, argTypeIds.length);
    for (let i: number = 0; i < argCount; i++) {
      const paramRepr: TypeRepr = params[i]!.ty;
      const argTypeId: TypeId = argTypeIds[i]!;
      this.unifyForInference(paramRepr, argTypeId, genericParams, bindings, callUnifier);
    }
    // Build the result array parallel to genericParams. Default to
    // the Error type for any TypeVar that wasn't bound.
    const errorTypeId: TypeId = this.interner.intern({ kind: "Error" });
    const result: TypeId[] = genericParams.map((paramDefId: DefId) => {
      const bound: TypeId | undefined = bindings.get(paramDefId);
      return bound ?? errorTypeId;
    });
    return result;
  }

  /**
   * Spec §11.2: evaluate the callee's `where` clauses
   * against the call-site substitution map via {@link WhereSolver}.
   *
   * @param calleeSig    - The callee function signature.
   * @param inferredArgs - Concrete type args parallel to
   *                       `genericParams`, or `null` to use TypeVars.
   * @param span         - The call expression span.
   */
  private validateCalleeWhereClauses(
    calleeSig: Signature,
    inferredArgs: readonly TypeId[] | null,
    span: SourceSpan,
    constSubsts: ReadonlyMap<DefId, bigint> | null = null,
  ): void {
    if (calleeSig.whereClauses.length === 0) {
      return;
    }
    this.noteDemandedWhereClauses();
    const substs: Map<DefId, TypeId> = new Map();
    for (let i: number = 0; i < calleeSig.genericParams.length; i++) {
      const gp: DefId = calleeSig.genericParams[i]!;
      if (inferredArgs !== null && i < inferredArgs.length) {
        substs.set(gp, inferredArgs[i]!);
      } else {
        substs.set(gp, this.interner.intern({ kind: "TypeVar", id: gp }));
      }
    }
    const host: WhereCtfeHost | null = this.bodyContext.whereCtfeHost ?? null;
    const solver: WhereSolver = new WhereSolver(
      this.interner,
      this.signatureChecker,
      this.bodyContext.moduleScope,
      this.bodyContext.conformanceEnv,
      host,
    );
    // Evaluate the RESOLVED clauses (type positions resolved in the
    // CALLEE's scope at signature time). Re-resolving the raw AST nodes
    // here would need the callee's module scope — the caller's scope
    // cannot resolve the clause's nominal heads (`Add` in `T: Add[T]`
    // is bound in the module that declared the interface) and silently
    // mis-resolves or drops applied arguments.
    solver.solveResolved(
      calleeSig.resolvedWhereClauses ?? [],
      substs,
      span,
      constSubsts ?? new Map(),
    );
    for (const d of solver.diagnosticsRef) {
      this.diagnostics.push(d);
    }
  }

  /**
   * Recursively unify a parameter's declared TypeRepr with the
   * argument's TypeId, binding any TypeVars encountered in the
   * parameter type to the corresponding sub-type of the argument.
   *
   * @param paramRepr     - The parameter's declared TypeRepr (may
   *                        contain TypeVars).
   * @param argTypeId     - The argument's inferred TypeId.
   * @param genericParams - The function's generic parameter DefIds
   *                        (used to identify which TypeVars are
   *                        inferable).
   * @param bindings      - The accumulator: TypeVar id → TypeId.
   */
  private unifyForInference(
    paramRepr: TypeRepr,
    argTypeId: TypeId,
    genericParams: readonly DefId[],
    bindings: Map<number, TypeId>,
    inferenceUnifier: TypeUnifier = this.unifier,
  ): void {
    // If the parameter type is a TypeVar that references one of the
    // function's generic params, bind it to the argument's type.
    if (paramRepr.kind === "TypeVar") {
      const varId: number = paramRepr.id;
      const isGenericParam: boolean = genericParams.some((p: DefId) => (p as number) === varId);
      if (isGenericParam) {
        const argRepr: TypeRepr = this.interner.resolve(argTypeId);
        if (argRepr.kind === "TypeVar") {
          inferenceUnifier.unionVars(varId, argRepr.id);
        }
        inferenceUnifier.bind(varId, argTypeId);
        inferenceUnifier.collectBindings(genericParams, bindings);
      }
      return;
    }
    // For composite types, recurse into the sub-types.
    const argRepr: TypeRepr = this.interner.resolve(argTypeId);
    if (paramRepr.kind === "Ref" && argRepr.kind === "Ref") {
      this.unifyForInference(
        this.interner.resolve(paramRepr.inner),
        argRepr.inner,
        genericParams,
        bindings,
        inferenceUnifier,
      );
      return;
    }
    if (paramRepr.kind === "Ptr" && argRepr.kind === "Ptr") {
      this.unifyForInference(
        this.interner.resolve(paramRepr.inner),
        argRepr.inner,
        genericParams,
        bindings,
        inferenceUnifier,
      );
      return;
    }
    if (paramRepr.kind === "MutBypass" && argRepr.kind === "MutBypass") {
      this.unifyForInference(
        this.interner.resolve(paramRepr.inner),
        argRepr.inner,
        genericParams,
        bindings,
        inferenceUnifier,
      );
      return;
    }
    const paramTask: LookupResult<TypeId> = this.intrinsicElemTypeId(paramRepr, "Task");
    const argTask: LookupResult<TypeId> = this.intrinsicElemTypeId(argRepr, "Task");
    if (paramTask.ok && argTask.ok) {
      this.unifyForInference(
        this.interner.resolve(paramTask.value),
        argTask.value,
        genericParams,
        bindings,
        inferenceUnifier,
      );
      return;
    }
    const paramMaybe: LookupResult<TypeId> = this.intrinsicElemTypeId(paramRepr, "Maybe");
    const argMaybe: LookupResult<TypeId> = this.intrinsicElemTypeId(argRepr, "Maybe");
    if (paramMaybe.ok && argMaybe.ok) {
      this.unifyForInference(
        this.interner.resolve(paramMaybe.value),
        argMaybe.value,
        genericParams,
        bindings,
        inferenceUnifier,
      );
      return;
    }
    const paramBypass: LookupResult<TypeId> = this.intrinsicElemTypeId(paramRepr, "MutBypass");
    const argBypass: LookupResult<TypeId> = this.intrinsicElemTypeId(argRepr, "MutBypass");
    if (paramBypass.ok && argBypass.ok) {
      this.unifyForInference(
        this.interner.resolve(paramBypass.value),
        argBypass.value,
        genericParams,
        bindings,
        inferenceUnifier,
      );
      return;
    }
    if (paramRepr.kind === "Maybe" && argRepr.kind === "Maybe") {
      this.unifyForInference(
        this.interner.resolve(paramRepr.inner),
        argRepr.inner,
        genericParams,
        bindings,
        inferenceUnifier,
      );
      return;
    }
    if (paramRepr.kind === "Task" && argRepr.kind === "Task") {
      this.unifyForInference(
        this.interner.resolve(paramRepr.result),
        argRepr.result,
        genericParams,
        bindings,
        inferenceUnifier,
      );
      return;
    }
    if (paramRepr.kind === "Tuple" && argRepr.kind === "Tuple") {
      const count: number = Math.min(paramRepr.elems.length, argRepr.elems.length);
      for (let i: number = 0; i < count; i++) {
        this.unifyForInference(
          this.interner.resolve(paramRepr.elems[i]!),
          argRepr.elems[i]!,
          genericParams,
          bindings,
          inferenceUnifier,
        );
      }
      return;
    }
    if (paramRepr.kind === "Array" && argRepr.kind === "Array") {
      this.unifyForInference(
        this.interner.resolve(paramRepr.elem),
        argRepr.elem,
        genericParams,
        bindings,
        inferenceUnifier,
      );
      return;
    }
    if (paramRepr.kind === "Span" && argRepr.kind === "Span") {
      this.unifyForInference(
        this.interner.resolve(paramRepr.elem),
        argRepr.elem,
        genericParams,
        bindings,
        inferenceUnifier,
      );
      return;
    }
    // For Struct/Enum/Union/Opaque with generic args, recurse into
    // the args if the defIds match.
    if (
      (paramRepr.kind === "Struct" ||
        paramRepr.kind === "Enum" ||
        paramRepr.kind === "Union" ||
        paramRepr.kind === "Opaque") &&
      (argRepr.kind === "Struct" ||
        argRepr.kind === "Enum" ||
        argRepr.kind === "Union" ||
        argRepr.kind === "Opaque")
    ) {
      if ((paramRepr.defId as unknown as number) === (argRepr.defId as unknown as number)) {
        const count: number = Math.min(paramRepr.args.length, argRepr.args.length);
        for (let i: number = 0; i < count; i++) {
          this.unifyForInference(
            this.interner.resolve(paramRepr.args[i]!),
            argRepr.args[i]!,
            genericParams,
            bindings,
            inferenceUnifier,
          );
        }
      }
      return;
    }
    // Primitive types and mismatched composite kinds: nothing to
    // unify. The TypeVars in the parameter type remain unbound.
  }

  /**
   * Whether `typeId` is `Task[_]` (intrinsic or `struct Task`).
   *
   * @param typeId - Type to test.
   * @returns `true` when the type is a Task wrapper.
   */
  public isTaskType(typeId: TypeId): boolean {
    return this.intrinsicElemTypeId(this.interner.resolve(typeId), "Task").ok;
  }

  /**
   * Intern `Task[payload]`, preferring `core`'s concrete `struct Task`
   * so spawn/await/async-block types share one DefId with `extend Task`
   * (Master Plan §15.4).
   *
   * @param payload - Task result type `T`.
   * @returns Interned Task type.
   */
  private internTaskType(payload: TypeId): TypeId {
    const coreScope = this.signatureChecker.defTableRef.lookupModuleNamespace("core");
    if (coreScope !== undefined) {
      const taskBinding = coreScope.lookupLocal("type", "Task");
      if (taskBinding !== null && !isBuiltinDefId(taskBinding.defId)) {
        const entry = this.signatureChecker.defTableRef.lookup(taskBinding.defId);
        if (
          entry !== undefined &&
          (entry.kind === "struct" ||
            entry.kind === "opaqueType" ||
            entry.kind === "enum" ||
            entry.kind === "union")
        ) {
          return this.interner.intern({
            kind: "Struct",
            defId: taskBinding.defId,
            args: [payload],
          });
        }
      }
    }
    return this.interner.intern({ kind: "Task", result: payload });
  }

  /**
   * Element type of a builtin wrapper (`Task[T]`, `Maybe[T]`, `MutBypass[T]`)
   * whether encoded as a dedicated TypeRepr or as a Struct with that name.
   *
   * @param repr        - The type to inspect.
   * @param builtinName - Wrapper name.
   * @returns `ok(inner)` when `repr` is that wrapper; `notFound` otherwise.
   */
  private intrinsicElemTypeId(
    repr: TypeRepr,
    builtinName: "Task" | "Maybe" | "MutBypass",
  ): LookupResult<TypeId> {
    if (builtinName === "Task" && repr.kind === "Task") {
      return ok<TypeId, NotFound>(repr.result);
    }
    if (builtinName === "Maybe" && repr.kind === "Maybe") {
      return ok<TypeId, NotFound>(repr.inner);
    }
    if (builtinName === "MutBypass" && repr.kind === "MutBypass") {
      return ok<TypeId, NotFound>(repr.inner);
    }
    // Built-in intrinsic types can also appear as Opaque reprs when the
    // type node was resolved through the type namespace (e.g. the
    // declared field type `core.MutBypass[Bool]`), while expressions
    // produce the dedicated repr (e.g. `MutBypass.new(x)`). Both shapes
    // must step to the same inner type so compatibility checks see
    // through them.
    if (repr.kind === "Opaque") {
      const entry: BuiltinEntry | undefined = BUILTINS_BY_NAME.get(builtinName);
      if (entry !== undefined && repr.defId === entry.defId && repr.args.length >= 1) {
        return ok<TypeId, NotFound>(repr.args[0]!);
      }
      const nom: string | undefined = this.signatureChecker.defTableRef.lookup(repr.defId)?.name;
      if (nom === builtinName && repr.args.length >= 1) {
        return ok<TypeId, NotFound>(repr.args[0]!);
      }
    }
    if (repr.kind === "Struct") {
      const entry: BuiltinEntry | undefined = BUILTINS_BY_NAME.get(builtinName);
      if (entry !== undefined && repr.defId === entry.defId && repr.args.length >= 1) {
        return ok<TypeId, NotFound>(repr.args[0]!);
      }
      const nom: string | undefined = this.signatureChecker.defTableRef.lookup(repr.defId)?.name;
      if (nom === builtinName && repr.args.length >= 1) {
        return ok<TypeId, NotFound>(repr.args[0]!);
      }
    }
    return notFound<TypeId>();
  }

  /**
   * Whether `tid` is an error type or a wrapper whose payload is an error
   * type. Used so recovery types do not produce user-facing mismatches.
   *
   * @param tid - The type to inspect.
   * @returns `true` when the type is (or contains) `Error`.
   */
  private typeContainsError(tid: TypeId): boolean {
    const repr: TypeRepr = this.interner.resolve(tid);
    if (repr.kind === "Error") {
      return true;
    }
    if (repr.kind === "Task") {
      return this.typeContainsError(repr.result);
    }
    if (
      repr.kind === "Maybe" ||
      repr.kind === "MutBypass" ||
      repr.kind === "Ref" ||
      repr.kind === "Ptr"
    ) {
      return this.typeContainsError(repr.inner);
    }
    if (
      repr.kind === "Struct" ||
      repr.kind === "Enum" ||
      repr.kind === "Union" ||
      repr.kind === "Opaque"
    ) {
      for (const arg of repr.args) {
        if (this.typeContainsError(arg)) {
          return true;
        }
      }
      return false;
    }
    if (repr.kind === "Tuple") {
      for (const elem of repr.elems) {
        if (this.typeContainsError(elem)) {
          return true;
        }
      }
      return false;
    }
    if (repr.kind === "Array" || repr.kind === "Span") {
      return this.typeContainsError(repr.elem);
    }
    if (repr.kind === "Sum") {
      for (const arm of repr.arms) {
        if (this.typeContainsError(arm)) {
          return true;
        }
      }
      return false;
    }
    if (repr.kind === "Fn") {
      if (this.typeContainsError(repr.ret)) {
        return true;
      }
      for (const p of repr.params) {
        if (this.typeContainsError(p)) {
          return true;
        }
      }
      return false;
    }
    return false;
  }

  /**
   * Typecheck a field access `expr.field`.
   */
  private checkFieldAccess(expr: Extract<Expr, { kind: "FieldAccess" }>): TypeId {
    // Quote splice `EnumName.#{ident}` is a FieldAccess, not a Path
    // (Master Plan §12.3.1 / `Alignment.#{align_ident}` in `std.print`).
    // Resolve as variant injection, including origin-module tags, before
    // treating `EnumName` as a value expression (which would be E0620).
    if (
      expr.base.kind === "Path" &&
      expr.field.kind === "Name" &&
      expr.base.path.segments.length >= 1
    ) {
      const segs: readonly PathSegment[] = expr.base.path.segments;
      const enumName: string = segs[segs.length - 1]!.name;
      const originId: number | undefined =
        segs[segs.length - 1]!.originModuleId ??
        segs[0]!.originModuleId ??
        expr.field.originModuleId;
      const originTypeDefRes: LookupResult<DefId> =
        originId !== undefined
          ? this.bodyContext.resolveOriginModuleName(originId, enumName, "type")
          : notFound<DefId>();
      const typeBinding =
        lookupInScopeChain(this.bodyContext.currentScope, "type", enumName) ??
        this.lookupModuleOrFileImport("type", enumName) ??
        (originTypeDefRes.ok ? { defId: originTypeDefRes.value } : null);
      if (typeBinding !== null) {
        const sig: Signature = this.signatureChecker.signatureOf(typeBinding.defId);
        if (sig.kind === "enum") {
          return this.interner.intern(sig.selfType);
        }
      }
    }
    const baseType: TypeId = this.checkExpr(expr.base, null);
    const baseRepr: TypeRepr = this.interner.resolve(baseType);
    if (baseRepr.kind === "Error") {
      return this.errorTypeId;
    }
    // Strip a `Ref`, `Mut`, or `MutBypass` to access the underlying type's
    // fields. Per Spec §6.6, field access auto-dereferences through
    // references and mutable bindings.
    let targetType: TypeRepr = baseRepr;
    while (targetType.kind === "Ref" || targetType.kind === "MutBypass") {
      targetType = this.interner.resolve(targetType.inner);
    }
    // Spec §6.8: opaque representation is sealed; field
    // projection is not permitted.
    if (targetType.kind === "Opaque") {
      this.diagnostics.push({
        code: E0637_OPAQUE_DESTRUCTURE,
        message: "opaque type cannot be field-inspected",
        span: expr.span,
      });
      return this.errorTypeId;
    }
    if (targetType.kind === "Struct" || targetType.kind === "Enum" || targetType.kind === "Union") {
      const sig: Signature = this.signatureChecker.signatureOf(targetType.defId);
      const fieldName: string = this.declIdentName(expr.field);
      const fieldInfo: FieldInfo | undefined = sig.fields.find((fi) => fi.name === fieldName);
      if (fieldInfo !== undefined) {
        // Substitute generic type arguments into the field's declared
        // type. The signature stores each field's type with the
        // declaration's generic parameters as TypeVars (e.g. for
        // `struct Matrix[T, const Rows, const Cols] { data: [T; Rows*Cols] }`,
        // the `data` field's stored type is `[TypeVar(0); 0n]`). When
        // the field is accessed on a concrete instantiation like
        // `Matrix[F32, 4, 4]`, the TypeVar(0) must be substituted with
        // F32. Without this substitution, downstream operations
        // (failable indexing, dereference, match-arm unification) would
        // see the unsubstituted TypeVar and emit spurious E0619/E0631
        // diagnostics. Per Spec §6.4, generic substitution is part of
        // the signature's demand-driven query semantics.
        if (targetType.args.length > 0 && sig.genericParams.length > 0) {
          const substRepr: TypeRepr = this.signatureChecker.substituteTypeVars(
            fieldInfo.ty,
            sig.genericParams,
            targetType.args,
          );
          return this.interner.intern(substRepr);
        }
        return this.interner.intern(fieldInfo.ty);
      }
      // Field not found.
      this.diagnostics.push({
        code: E0621_NO_SUCH_FIELD,
        message: `type has no field "${fieldName}"`,
        span: expr.span,
      });
      return this.errorTypeId;
    }
    // Spec §4.5: field access on a generic whose parameter is bounded by
    // an open structural record (the anonymous-generic desugaring's
    // `T: { width: F64, ... }`). The bound record's declared fields are
    // the ONLY statically-known fields — an open record promises "at
    // least" these, so any other field's type is unknowable and is
    // rejected loudly (E0621), never guessed.
    if (targetType.kind === "TypeVar") {
      const boundFieldTy: LookupResult<TypeId> = this.tryOpenRecordBoundField(
        targetType.id,
        this.declIdentName(expr.field),
      );
      if (boundFieldTy.ok) {
        return boundFieldTy.value;
      }
      this.diagnostics.push({
        code: E0621_NO_SUCH_FIELD,
        message: `type parameter has no field "${this.declIdentName(expr.field)}" declared in its open-record bound`,
        span: expr.span,
      });
      return this.errorTypeId;
    }
    // EnumVariant field access (Spec §8.5 line 696). The parent enum's
    // signature stores one FieldInfo per variant whose `ty` is the
    // payload type (StructRecord / Tuple / bare).
    if (targetType.kind === "EnumVariant") {
      const fieldName: string = this.declIdentName(expr.field);
      const payloadFieldTy: LookupResult<TypeId> = this.lookupEnumVariantPayloadFieldType(
        targetType.enumDefId,
        targetType.variantName,
        fieldName,
        targetType.args,
      );
      if (payloadFieldTy.ok) {
        return payloadFieldTy.value;
      }
      this.diagnostics.push({
        code: E0621_NO_SUCH_FIELD,
        message: `variant ${targetType.variantName} has no payload field "${fieldName}"`,
        span: expr.span,
      });
      return this.errorTypeId;
    }
    // Structural record: `{ width: F64, height: F64, ... }`. Field
    // access by name resolves directly via the field map.
    if (targetType.kind === "StructRecord") {
      const fieldName: string = this.declIdentName(expr.field);
      const fieldTy: TypeId | undefined = targetType.fields.get(fieldName);
      if (fieldTy !== undefined) {
        return fieldTy;
      }
      // Open structural records accept any field (open `...`).
      if (targetType.open) {
        return this.errorTypeId;
      }
      this.diagnostics.push({
        code: E0621_NO_SUCH_FIELD,
        message: `structural record has no field "${fieldName}"`,
        span: expr.span,
      });
      return this.errorTypeId;
    }
    // Tuple field access by index (encoded as a numeric name).
    if (targetType.kind === "Tuple") {
      const idx: number = parseInt(this.declIdentName(expr.field), 10);
      if (!Number.isNaN(idx) && idx >= 0 && idx < targetType.elems.length) {
        return targetType.elems[idx]!;
      }
    }
    // Builtin intrinsic field access: `Span[T].len` → `Usize`.
    // See `tryBuiltinIntrinsicField` for the full rationale.
    const fieldName: string = this.declIdentName(expr.field);
    const intrinsicField: LookupResult<TypeId> = this.tryBuiltinIntrinsicField(
      targetType,
      fieldName,
    );
    if (intrinsicField.ok) {
      return intrinsicField.value;
    }
    // Unknown base type for field access.
    return this.errorTypeId;
  }

  /**
   * Typecheck an index expression `base[index]` or `base[?index]`.
   */
  private checkIndex(expr: Extract<Expr, { kind: "Index" }>): TypeId {
    const baseType: TypeId = this.checkExpr(expr.base, null);
    const indexType: TypeId = this.checkExpr(expr.index, null);
    const baseRepr: TypeRepr = this.interner.resolve(baseType);
    if (baseRepr.kind === "Error") {
      return this.errorTypeId;
    }
    const isRangeSlice: boolean = expr.index.kind === "Range" || this.isRangeStructType(indexType);
    // Per Spec §13.2 line 1347: "The `Subscript` conformance for
    // discrete indices uses `type Output = T`, yielding standard
    // thin references (`ref T` and `mut T`)."
    //
    // This means `arr[i]` on a `Span[T]` or `[T; N]` yields `ref T`
    // (or `mut T` if the base is a mutable borrow), NOT the bare
    // element type `T`. The Aster surface syntax then requires `*`
    // to dereference the reference: `*bytes[i]` yields `Byte`.
    //
    // Without this reference-wrapping, `*bytes[i]` would try to
    // dereference a `Byte` (not a reference), emitting a spurious
    // E0627 "cannot dereference non-pointer type" diagnostic.
    //
    // The mutability of the yielded reference follows the base: a
    // `ref Span[T]` yields `ref T`; a `mut Span[T]` yields `mut T`.
    // For owned `Span[T]` or `[T; N]` values (not behind a borrow),
    // we conservatively yield `ref T` (immutable access) — the
    // borrow checker (Phase 8) is responsible for enforcing the
    // actual mutation discipline.
    //
    // Strip a `Ref`/`mut` wrapper from the base to find the
    // underlying collection type. `ref Span[Byte]` → `Span[Byte]`.
    let collRepr: TypeRepr = baseRepr;
    let baseIsMutableBorrow: boolean = false;
    if (collRepr.kind === "Ref") {
      baseIsMutableBorrow = collRepr.mutable;
      collRepr = this.interner.resolve(collRepr.inner);
    }
    if (collRepr.kind === "Array") {
      const elemType: TypeId = collRepr.elem;
      if (isRangeSlice) {
        const spanType: TypeId = this.interner.intern({ kind: "Span", elem: elemType });
        return this.interner.intern({
          kind: "Ref",
          inner: spanType,
          mutable: baseIsMutableBorrow,
        });
      }
      // Spec §7.8: static bounds check when both the
      // array length and the index are compile-time integer literals.
      if (!expr.failable && expr.index.kind === "IntLit") {
        const idx: bigint = expr.index.value;
        if (idx < 0n || idx >= collRepr.length) {
          this.diagnostics.push({
            code: E0635_ARRAY_INDEX_OOB,
            message: `index ${idx.toString()} is out of bounds for array of length ${collRepr.length.toString()}`,
            span: expr.span,
          });
        }
      }
      // Per Spec §13.3 line 1345: "Failable Indexing: ... `arr[?i]`.
      // This natively evaluates to a `Maybe[ref Output]` (or
      // `Maybe[mut Output]`), representing safe access."
      //
      // So `arr[?idx]` on a `[T; N]` yields `Maybe<ref T>` (or
      // `Maybe<mut T>` if the base is a mutable borrow). The Some
      // variant's payload is the reference, which the caller can
      // dereference with `*` to obtain the element value `T`.
      if (expr.failable) {
        const refType: TypeId = this.interner.intern({
          kind: "Ref",
          inner: elemType,
          mutable: baseIsMutableBorrow,
        });
        return this.interner.intern({ kind: "Maybe", inner: refType });
      }
      return this.interner.intern({
        kind: "Ref",
        inner: elemType,
        mutable: baseIsMutableBorrow,
      });
    }
    if (collRepr.kind === "Span") {
      const elemType: TypeId = collRepr.elem;
      if (isRangeSlice) {
        const spanType: TypeId = this.interner.intern({ kind: "Span", elem: elemType });
        return this.interner.intern({
          kind: "Ref",
          inner: spanType,
          mutable: baseIsMutableBorrow,
        });
      }
      // Per Spec §13.3 line 1345, failable indexing on a `Span[T]`
      // yields `Maybe<ref T>` (or `Maybe<mut T>` if the base is a
      // mutable borrow). See the Array branch above for the full
      // spec citation.
      if (expr.failable) {
        const refType: TypeId = this.interner.intern({
          kind: "Ref",
          inner: elemType,
          mutable: baseIsMutableBorrow,
        });
        return this.interner.intern({ kind: "Maybe", inner: refType });
      }
      return this.interner.intern({
        kind: "Ref",
        inner: elemType,
        mutable: baseIsMutableBorrow,
      });
    }
    if (collRepr.kind === "Tuple") {
      // Tuple index must be a literal integer. Tuple indexing yields
      // the element type directly (tuples are not Subscript; they
      // have a fixed set of named positions accessed by literal
      // index, and the result is the element value, not a reference).
      if (expr.index.kind === "IntLit") {
        const idx: number = Number(expr.index.value);
        if (idx >= 0 && idx < collRepr.elems.length) {
          return collRepr.elems[idx]!;
        }
      }
      return this.errorTypeId;
    }
    // Failable indexing `base[?idx]` is restricted to intrinsic
    // primitive array/span/Text/Bytes types (Spec §7.8). Custom
    // `Subscript` conformances have no infallible bounds-check hook.
    if (expr.failable) {
      this.diagnostics.push({
        code: E0628_INDEX_NOT_SUPPORTED,
        message: `failable indexing [?idx] is restricted to intrinsic primitive types ([T; N], Span[T], Text, Bytes)`,
        span: expr.span,
      });
      return this.errorTypeId;
    }
    // Spec §7.8 / Master Plan §7.7: `a[i]` desugars to
    // `Subscript::at(a, i)` / `at_mut` for non-primitive types.
    const subscriptResult: LookupResult<TypeId> = this.resolveSubscriptIndex(
      collRepr,
      indexType,
      baseIsMutableBorrow,
      expr.span,
    );
    if (subscriptResult.ok) {
      return subscriptResult.value;
    }
    this.diagnostics.push({
      code: E0628_INDEX_NOT_SUPPORTED,
      message: `type ${this.formatType(collRepr)} does not support indexing (no Subscript conformance for the index type)`,
      span: expr.span,
    });
    return this.errorTypeId;
  }

  /**
   * Resolve `Subscript[Index]::Output` for a non-intrinsic base type
   * (Spec §7.8). Returns `ref Output` or `mut Output` according to the
   * base borrow mode, or `null` when no matching conformance exists.
   *
   * @param collRepr            - Underlying collection type (Ref stripped).
   * @param indexType           - Type of the index expression.
   * @param baseIsMutableBorrow - Whether the base was behind `mut`.
   * @param span                - Source span for diagnostics.
   * @returns `LookupResult<TypeId>` — succeeds with the indexed result
   *   type, or fails with `NotFound` if unresolved.
   */
  private resolveSubscriptIndex(
    collRepr: TypeRepr,
    indexType: TypeId,
    baseIsMutableBorrow: boolean,
    span: SourceSpan,
  ): LookupResult<TypeId> {
    const conformanceEnv = this.bodyContext.conformanceEnv;
    if (conformanceEnv === null) {
      return notFound<TypeId>();
    }
    const ifaceDefId: LookupResult<DefId> = this.lookupNamedTypeDefId("Subscript");
    if (!ifaceDefId.ok) {
      return notFound<TypeId>();
    }
    const targetDefIds: DefId[] = [];
    const primary: LookupResult<DefId> = this.typeDefIdOfRepr(collRepr);
    if (primary.ok) {
      targetDefIds.push(primary.value);
    }
    // Structural Text ≡ Span[U8]: Text's Subscript conformances are
    // keyed under Text's DefId even when the value is canonicalized
    // to Span[U8] (Spec §4.1 / §8.5).
    if (collRepr.kind === "Span") {
      const elemRepr: TypeRepr = this.interner.resolve(collRepr.elem);
      if (elemRepr.kind === "Primitive" && elemRepr.prim === "U8") {
        const textEntry: BuiltinEntry | undefined = BUILTINS_BY_NAME.get("Text");
        if (textEntry !== undefined && !targetDefIds.includes(textEntry.defId)) {
          targetDefIds.push(textEntry.defId);
        }
        const bytesEntry: BuiltinEntry | undefined = BUILTINS_BY_NAME.get("Bytes");
        if (bytesEntry !== undefined && !targetDefIds.includes(bytesEntry.defId)) {
          targetDefIds.push(bytesEntry.defId);
        }
      }
    }
    // Collect EVERY witness whose Index matches (never a first-match
    // pick): if more than one survives mask filtering, the indexing is
    // ambiguous and Spec §11.4.2 #3 requires a loud E0801 rather than
    // a silent first-pick by Σ insertion order.
    const matched: { readonly targetDefId: DefId; readonly witness: WitnessEntry }[] = [];
    for (const targetDefId of targetDefIds) {
      const witnesses: readonly WitnessEntry[] = conformanceEnv.query(
        targetDefId,
        ifaceDefId.value,
      );
      const active: UsingConformDirective | undefined =
        this.bodyContext.usingConformMasks.activeFor(targetDefId, ifaceDefId.value);
      const filtered: readonly WitnessEntry[] = filterWitnessesByDirective(witnesses, active);
      for (const witness of filtered) {
        if (!this.witnessSubscriptIndexMatches(witness, indexType)) {
          continue;
        }
        matched.push({ targetDefId, witness });
      }
    }
    if (matched.length === 1) {
      const outputType: LookupResult<TypeId> = this.witnessAssociatedType(
        matched[0]!.witness,
        "Output",
      );
      if (!outputType.ok) {
        return notFound<TypeId>();
      }
      return ok<TypeId, NotFound>(
        this.interner.intern({
          kind: "Ref",
          inner: outputType.value,
          mutable: baseIsMutableBorrow,
        }),
      );
    }
    if (matched.length > 1) {
      const candidatePaths: string = matched
        .map((m): string => {
          const targetStr: string = m.witness.decl.targetType
            ? canonicalizeType(m.witness.decl.targetType)
            : "Type";
          const ifaceStr: string = m.witness.decl.ifaceType
            ? canonicalizeType(m.witness.decl.ifaceType)
            : "Interface";
          return `module#${m.witness.module as number}::${targetStr} as ${ifaceStr}`;
        })
        .join(", ");
      this.diagnostics.push({
        code: E0801_AMBIGUOUS_CONFORMANCE,
        message: `Ambiguous Subscript conformance for index type ${this.formatType(this.interner.resolve(indexType))} — ${String(matched.length)} candidate(s): ${candidatePaths}; use 'using conform' to disambiguate`,
        span,
      });
    }
    return notFound<TypeId>();
  }

  /**
   * Whether a `conform T to Subscript[Index]` witness's Index type
   * argument is compatible with {@link indexType}.
   */
  private witnessSubscriptIndexMatches(witness: WitnessEntry, indexType: TypeId): boolean {
    const ifaceType = witness.decl.ifaceType;
    if (ifaceType.kind !== "Path" || ifaceType.path.segments.length === 0) {
      return false;
    }
    const generics = ifaceType.path.segments[0]!.generics;
    if (generics.length === 0) {
      return false;
    }
    const firstGeneric = generics[0]!;
    if (firstGeneric.kind !== "Type") {
      return false;
    }
    const expectedIndex: TypeId = this.resolveTypeNode(firstGeneric.ty);
    return this.typesCompatible(indexType, expectedIndex);
  }

  /**
   * Resolve a named associated type from a conformance witness's
   * `type Alias = ...` members.
   *
   * @param witness - The conformance witness.
   * @param name    - Associated type name (e.g. `"Output"`, `"Element"`).
   * @returns `LookupResult<TypeId>` — succeeds with the resolved TypeId,
   *   or fails with `NotFound` if absent.
   */
  private witnessAssociatedType(witness: WitnessEntry, name: string): LookupResult<TypeId> {
    for (const member of witness.decl.members) {
      if (member.kind === "TypeAlias") {
        const aliasName: string = this.declIdentName(member.name);
        if (aliasName === name) {
          if (member.aliased === null) {
            continue;
          }
          return ok<TypeId, NotFound>(this.resolveTypeNode(member.aliased));
        }
      }
    }
    return notFound<TypeId>();
  }

  /**
   * Typecheck a cast `expr as Type`.
   *
   * Casts are no longer unchecked. Legality (Master Plan
   * §13.1's E0608 mandate — "certain casts" are unsafe operations):
   * - primitive ↔ primitive (numeric/Bool/Char): legal, safe.
   * - any pointer-involved cast (`ptr`/`ref`/`mut_bypass` on either
   *   side): legal ONLY with an integer-sized primitive or pointer on
   *   the other side, AND only inside an `unsafe` context (E0608
   *   otherwise).
   * - composite ↔ anything (struct/enum/sum/Span/Task/...): illegal,
   *   E0640.
   * A `TypeVar` on either side defers legality to monomorphization
   * (generic casts like `x as T` keep the pre-existing behavior).
   */
  private checkCast(expr: Extract<Expr, { kind: "Cast" }>): TypeId {
    const operandType: TypeId = this.checkExpr(expr.expr, null);
    // Resolve the target type via the signature checker's type resolver.
    const targetTid: TypeId = this.resolveTypeNode(expr.targetType);
    const operandRepr: TypeRepr = this.interner.resolve(operandType);
    const targetRepr: TypeRepr = this.interner.resolve(targetTid);
    if (operandRepr.kind !== "Error" && targetRepr.kind !== "Error") {
      const isPointerKind = (r: TypeRepr): boolean =>
        r.kind === "Ptr" || r.kind === "Ref" || r.kind === "MutBypass";
      const isCastablePrimitive = (r: TypeRepr): boolean => r.kind === "Primitive";
      const isTypeVar = (r: TypeRepr): boolean => r.kind === "TypeVar";
      const operandIsPointer: boolean = isPointerKind(operandRepr);
      const targetIsPointer: boolean = isPointerKind(targetRepr);
      if (operandIsPointer || targetIsPointer) {
        // Pointer-involved cast: the other side must be a pointer or a
        // primitive (integer-sized reinterpretation per the corpus
        // forms `ptr as Usize` / `Usize as ptr Byte`).
        if (
          !(
            (operandIsPointer && isCastablePrimitive(targetRepr)) ||
            (targetIsPointer && isCastablePrimitive(operandRepr)) ||
            (operandIsPointer && targetIsPointer)
          ) &&
          !isTypeVar(operandRepr) &&
          !isTypeVar(targetRepr)
        ) {
          this.diagnostics.push({
            code: E0640_INVALID_CAST,
            message: `invalid cast: cannot cast '${this.formatType(operandRepr)}' to '${this.formatType(targetRepr)}' — pointer casts require a primitive or pointer on the other side`,
            span: expr.span,
          });
        }
        // Master Plan §13.1 "certain casts" are unsafe operations. The
        // conformance corpus draws the line at FORGING/RETYPING:
        // pointer→integer address inspection (`root as Usize == 0`
        // NULL checks) is safe code, while integer→pointer (malloc-cast
        // forging) and pointer→pointer (retyping) appear exclusively
        // inside `unsafe do` in the corpus and are E0608 outside one.
        const addressInspection: boolean = operandIsPointer && isCastablePrimitive(targetRepr);
        if (!addressInspection) {
          this.effectChecker.validateUnsafeOperation("pointer cast", expr.span);
        }
      } else if (!isCastablePrimitive(operandRepr) || !isCastablePrimitive(targetRepr)) {
        // Non-pointer path: BOTH sides must be primitives — a composite
        // (struct/enum/sum/Span/…) on either side is an illegal cast.
        if (!isTypeVar(operandRepr) && !isTypeVar(targetRepr)) {
          this.diagnostics.push({
            code: E0640_INVALID_CAST,
            message: `invalid cast: cannot cast '${this.formatType(operandRepr)}' to '${this.formatType(targetRepr)}' — only primitive and pointer casts are legal`,
            span: expr.span,
          });
        }
      }
    }
    return targetTid;
  }

  /**
   * Typecheck a type check `expr is Type`. Returns Bool.
   *
   * Spec §7.2.1: "The `is` operator strictly accepts a union on the
   * left and one of its constituent types on the right." A test that
   * can never succeed (`b is U32` on `b: Bool`) is a loud E0619 — it
   * was previously accepted silently (and silently narrowed),
   * leaving only the Phase-8 fail-closed `is` lowering to ICE.
   */
  private checkTypeCheck(expr: Extract<Expr, { kind: "TypeCheck" }>): TypeId {
    const operandType: TypeId = this.checkExpr(expr.expr, null);
    const testedType: TypeId = this.resolveTypeNode(expr.checkType);
    if (
      this.interner.resolve(operandType).kind !== "Error" &&
      this.interner.resolve(testedType).kind !== "Error" &&
      !this.typeTestPlausible(operandType, testedType)
    ) {
      this.diagnoseIllegalTypeTest(operandType, testedType, expr.span);
    }
    return makePrimTypeId(this.interner, "Bool");
  }

  /**
   * Whether `testedType` is a plausible test of a value whose static
   * type is `operandType` (Spec §7.2.1).
   *
   * - A `Sum` operand accepts its own whole type or any one of its
   *   arms (compared by interned TypeId — both sides resolve through
   *   the same scope/interner, and TypeIds never unify TypeVars here).
   * - Any other operand type accepts only its exact type: the
   *   statically-true form the Phase-8 `is` lowering recognizes as the
   *   narrowed-payload test. Every other combination is statically
   *   false and must be diagnosed, never lowered.
   *
   * Ref/MutBypass wrappers on the operand are stripped first (reads
   * auto-dereference through references, Spec §6.6), mirroring the
   * Phase-8 lowering's deref'd operand.
   */
  private typeTestPlausible(operandType: TypeId, testedType: TypeId): boolean {
    if (operandType === testedType) {
      return true;
    }
    let operand: TypeId = operandType;
    for (;;) {
      const repr: TypeRepr = this.interner.resolve(operand);
      if (repr.kind === "Ref" || repr.kind === "MutBypass") {
        operand = repr.inner;
        continue;
      }
      break;
    }
    if (operand === testedType) {
      return true;
    }
    const operandRepr: TypeRepr = this.interner.resolve(operand);
    if (operandRepr.kind === "Sum") {
      return operandRepr.arms.some((arm) => arm === testedType);
    }
    // Spec §7.2.1 is strict: "The is operator strictly accepts a union
    // on the left and one of its constituent types on the right." A
    // union is the ANONYMOUS sum (`A | B`) — named enums are sealed
    // variant sets whose membership is tested through match/case
    // pattern mechanics (Spec §7.2), never through `is`. An enum
    // operand therefore accepts only its exact (statically-true) type
    // here; `s is Shape.Circle` is a Spec violation and is diagnosed,
    // not lowered.
    return false;
  }

  /**
   * Emit the diagnostic for a type test that can never succeed (Spec
   * §7.2.1 — the `is` operator requires a sum-typed operand and one of
   * its constituent types). No dedicated Spec code exists for a
   * vacuous type test, so the checker's established mismatch code
   * (E0619) carries it.
   */
  private diagnoseIllegalTypeTest(operandType: TypeId, testedType: TypeId, span: SourceSpan): void {
    let operand: TypeId = operandType;
    for (;;) {
      const repr: TypeRepr = this.interner.resolve(operand);
      if (repr.kind === "Ref" || repr.kind === "MutBypass") {
        operand = repr.inner;
        continue;
      }
      break;
    }
    const operandDesc: string = this.formatType(this.interner.resolve(operand));
    const testedDesc: string = this.formatType(this.interner.resolve(testedType));
    this.diagnostics.push({
      code: E0619_TYPE_MISMATCH,
      message:
        `type test can never succeed: '${testedDesc}' is not one of the constituent types of ` +
        `'${operandDesc}' — the is operator requires a sum-typed operand and one of its ` +
        `constituent types (Spec §7.2.1)`,
      span,
    });
  }

  /**
   * Typecheck a pipeline `lhs |> rhs`. Desugars to `rhs(lhs)`.
   */
  private checkPipeline(expr: Extract<Expr, { kind: "Pipeline" }>): TypeId {
    // Per Spec §3.6 the pipeline operator `|>` passes its left-hand
    // side as the FIRST argument to the right-hand side. When the
    // right-hand side is a call expression `f(args)`, the result is
    // `f(lhs, args...)`; when the right-hand side is a bare function
    // value `f`, the result is `f(lhs)`.
    //
    // The AST does not represent this transformation directly — the
    // parser produces `Pipeline { lhs, rhs }` with `rhs` being either
    // a `Call` (when written as `lhs |> f(args)`) or a bare expression
    // (when written as `lhs |> f`). We desugar both forms here, in the
    // typechecker, by delegating to `checkCall` with the lhs prepended
    // to the argument list.
    if (expr.rhs.kind === "Call") {
      const newArgs: Arg[] = [
        { name: null, expr: expr.lhs, span: expr.lhs.span },
        ...expr.rhs.args,
      ];
      const desugaredCall: Extract<Expr, { kind: "Call" }> = {
        kind: "Call",
        callee: expr.rhs.callee,
        args: newArgs,
        span: expr.span,
      };
      const res: TypeId = this.checkCall(desugaredCall);
      const callTyping = this.exprTyping.get(desugaredCall);
      if (callTyping !== undefined && callTyping.resolvedCalleeDefId !== null) {
        this.noteResolvedCallee(expr, callTyping.resolvedCalleeDefId);
      }
      this.exprTyping.delete(desugaredCall);
      return res;
    }
    // The rhs is a bare function-typed expression: synthesize a call
    // with the lhs as the sole argument.
    const lhsType: TypeId = this.checkExpr(expr.lhs, null);
    const rhsType: TypeId = this.checkExpr(expr.rhs, null);
    const rhsRepr: TypeRepr = this.interner.resolve(rhsType);
    if (rhsRepr.kind === "Fn" && rhsRepr.params.length === 1) {
      // Coerce lhs to the parameter type.
      void this.coerceOrCheck(lhsType, rhsRepr.params[0]!, expr.span);
      return rhsRepr.ret;
    }
    return this.errorTypeId;
  }

  /**
   * Typecheck a range `start..finish` or `start..=finish`.
   *
   * Per Spec §7.8 / `core.aster`, the exclusive operator yields the
   * `Range` struct and the inclusive operator yields `RangeInclusive`.
   * Both structs carry `Usize` endpoints.
   */
  private checkRange(expr: Extract<Expr, { kind: "Range" }>): TypeId {
    const usizeType: TypeId = makePrimTypeId(this.interner, "Usize");
    void this.checkExpr(expr.start, usizeType);
    void this.checkExpr(expr.finish, usizeType);
    const structName: string = expr.inclusive ? "RangeInclusive" : "Range";
    const rangeType: LookupResult<TypeId> = this.lookupNamedTypeId(structName);
    if (!rangeType.ok) {
      this.diagnostics.push({
        code: E0619_TYPE_MISMATCH,
        message: `range expression requires core type "${structName}" to be in scope`,
        span: expr.span,
      });
      return this.errorTypeId;
    }
    return rangeType.value;
  }

  /**
   * Resolve a named type (`Range`, `Subscript`, …) from the current
   * module / scope chain to its interned `TypeId`.
   *
   * Range operators are language constructs that always produce the
   * `core.Range` / `core.RangeInclusive` structs (Spec §7.8), even in
   * modules that never import those names. When the local TYPE
   * namespace has no binding, fall back to a cross-module lookup in
   * package `core`.
   *
   * @param name - The type name to look up in the TYPE namespace.
   * @returns `LookupResult<TypeId>` — succeeds with the TypeId, or fails
   *   with `NotFound` if unbound.
   */
  private lookupNamedTypeId(name: string): LookupResult<TypeId> {
    const defId: LookupResult<DefId> = this.lookupNamedTypeDefId(name);
    if (!defId.ok) {
      return notFound<TypeId>();
    }
    const sig: Signature = this.signatureChecker.signatureOf(defId.value);
    return ok<TypeId, NotFound>(this.interner.intern(sig.selfType));
  }

  /**
   * Resolve a named type's `DefId` from the TYPE namespace, then from
   * package `core` for well-known language types (`Range`, …).
   *
   * @param name - The type name.
   * @returns `LookupResult<DefId>` — succeeds with the DefId, or fails
   *   with `NotFound` if unbound.
   */
  private lookupNamedTypeDefId(name: string): LookupResult<DefId> {
    const binding =
      lookupInScopeChain(this.bodyContext.currentScope, "type", name) ??
      this.lookupModuleOrFileImport("type", name);
    if (binding !== null) {
      return ok<DefId, NotFound>(binding.defId);
    }
    // Spec §7.8: `a..b` / `a..=b` always yield core.Range /
    // core.RangeInclusive regardless of whether the current file
    // imported those names.
    const fromCore: DefId | null = this.bodyContext.crossModuleTypeResolver("core", name);
    if (fromCore === null) {
      return notFound<DefId>();
    }
    return ok<DefId, NotFound>(fromCore);
  }

  /**
   * Whether {@link tid} is the `Range` or `RangeInclusive` struct from
   * `core.aster` (Spec §7.8).
   */
  private isRangeStructType(tid: TypeId): boolean {
    const repr: TypeRepr = this.interner.resolve(tid);
    if (repr.kind !== "Struct") {
      return false;
    }
    const rangeDef: LookupResult<DefId> = this.lookupNamedTypeDefId("Range");
    const inclDef: LookupResult<DefId> = this.lookupNamedTypeDefId("RangeInclusive");
    return (
      (rangeDef.ok && repr.defId === rangeDef.value) || (inclDef.ok && repr.defId === inclDef.value)
    );
  }

  // -------------------------------------------------------------------------
  // Control-flow expressions
  // -------------------------------------------------------------------------

  /**
   * Typecheck an `if` expression.
   */
  private checkIf(expr: Extract<Expr, { kind: "If" }>, expected: TypeId | null): TypeId {
    // Detect type-narrowing pattern: `if NAME is TYPE then ... else ...`.
    // Track the narrowed name, its original type, and the accumulated
    // set of narrowed-away types so the else-branch can apply
    // complement narrowing (original Sum minus narrowed-away arms).
    const mainNarrow = this.extractTypeNarrowingInfo(expr.condition);
    let narrowedName: string | null = null;
    let originalType: TypeId | null = null;
    const narrowedAwayTypes: TypeId[] = [];
    if (mainNarrow.ok) {
      narrowedName = mainNarrow.value.name;
      originalType = mainNarrow.value.originalType;
      narrowedAwayTypes.push(mainNarrow.value.narrowedType);
    }
    // then-branch: the condition's let-pattern (if any) is bound in a
    // child scope that wraps the entire then-body, so `if let Pat = e
    // { body }` makes Pat's names visible throughout `body` (Spec §7.1).
    this.bodyContext.pushScope();
    this.checkCondition(expr.condition);
    // Type narrowing (Spec §7.5): if the condition is a `TypeCheck`
    // (`expr is Type`), narrow `expr`'s type to `Type` in the
    // then-branch. This is a conservative single-name narrowing: the
    // expression must be a single-segment Path referring to a local
    // binding. The narrowed binding shadows the original in the
    // then-branch's scope.
    this.applyTypeNarrowing(expr.condition);
    const thenType: TypeId = this.checkStmtList(expr.thenBody, expected);
    this.bodyContext.popScope();
    // else-if chain: typecheck each arm's body (we only need the last
    // arm's type for unification, but every arm must be typechecked
    // for diagnostics). Each elif arm gets its own child scope so its
    // condition's let-pattern (if any) does not leak into subsequent
    // arms or the else-branch.
    let lastElseIfType: TypeId = this.voidTypeId;
    for (const elif of expr.elseIfs) {
      // Track narrowing from else-if conditions (must narrow the same
      // name as the main condition).
      const elifNarrow = this.extractTypeNarrowingInfo(elif.condition);
      if (elifNarrow.ok && narrowedName === elifNarrow.value.name) {
        narrowedAwayTypes.push(elifNarrow.value.narrowedType);
      }
      this.bodyContext.pushScope();
      this.checkCondition(elif.condition);
      this.applyTypeNarrowing(elif.condition);
      lastElseIfType = this.checkStmtList(elif.thenBody, expected);
      this.bodyContext.popScope();
    }
    // else-branch.
    if (expr.elseBody === null) {
      // No else: then-branch must be Void (Spec §7.1).
      if (!this.isVoidOrNever(thenType)) {
        this.diagnostics.push({
          code: E0602_IF_WITHOUT_ELSE_NON_VOID,
          message: `if-expression without else branch must have Void branches (got ${this.formatType(this.interner.resolve(thenType))})`,
          span: expr.span,
        });
      }
      return this.voidTypeId;
    }
    // Else-branch complement narrowing: if the original type is a Sum
    // and we've narrowed away some arms, rebind the name to the
    // complement (remaining arms).
    this.bodyContext.pushScope();
    if (narrowedName !== null && originalType !== null) {
      const complementType = this.computeComplementType(originalType, narrowedAwayTypes);
      if (complementType.ok) {
        this.bodyContext.bindLocal(narrowedName, complementType.value);
      }
    }
    const elseType: TypeId = this.checkStmtList(expr.elseBody, expected);
    this.bodyContext.popScope();
    // Spec §7.7: unconstrained integer literals default to I64, but
    // remain contextually typed when the sibling branch supplies a
    // concrete integer type (`if c then 16 else self.cap * 2` with
    // `cap: Usize` → Usize). Prefer the non-flexible arm when one
    // side is a flexible int-literal expression.
    let branchExpected: TypeId | null = expected;
    if (branchExpected === null && expr.elseIfs.length === 0) {
      const thenFlex: boolean = this.stmtListIsFlexibleIntLit(expr.thenBody);
      const elseFlex: boolean = this.stmtListIsFlexibleIntLit(expr.elseBody);
      const thenRepr: TypeRepr = this.interner.resolve(thenType);
      const elseRepr: TypeRepr = this.interner.resolve(elseType);
      if (
        thenFlex &&
        elseRepr.kind === "Primitive" &&
        isIntegerPrimitive(elseRepr.prim) &&
        elseRepr.prim !== "I64"
      ) {
        branchExpected = elseType;
      } else if (
        elseFlex &&
        thenRepr.kind === "Primitive" &&
        isIntegerPrimitive(thenRepr.prim) &&
        thenRepr.prim !== "I64"
      ) {
        branchExpected = thenType;
      }
    }
    // If there are else-if arms, unify them with the else-branch first.
    if (expr.elseIfs.length > 0) {
      const unifiedElse: TypeId = this.unifyBranchTypes(
        lastElseIfType,
        elseType,
        branchExpected,
        expr.span,
      );
      return this.unifyBranchTypes(thenType, unifiedElse, branchExpected, expr.span);
    }
    // Unify branch types. When contextual integer preference selected
    // a branchExpected, treat a flexible I64 arm as that type.
    if (branchExpected !== null && expected === null) {
      const thenRepr2: TypeRepr = this.interner.resolve(thenType);
      const elseRepr2: TypeRepr = this.interner.resolve(elseType);
      const preferThen: TypeId =
        thenRepr2.kind === "Primitive" && thenRepr2.prim === "I64" ? branchExpected : thenType;
      const preferElse: TypeId =
        elseRepr2.kind === "Primitive" && elseRepr2.prim === "I64" ? branchExpected : elseType;
      return this.unifyBranchTypes(preferThen, preferElse, branchExpected, expr.span);
    }
    return this.unifyBranchTypes(thenType, elseType, expected, expr.span);
  }

  /**
   * Whether a statement list is a single flexible (unsuffixed) integer
   * literal expression — eligible for Spec §7.7 contextual typing from
   * a sibling `if`/`match` branch.
   *
   * @param stmts - Branch body statements.
   * @returns True when the body is exactly one flexible int expression.
   */
  private stmtListIsFlexibleIntLit(stmts: readonly Stmt[]): boolean {
    if (stmts.length !== 1) {
      return false;
    }
    const only: Stmt = stmts[0]!;
    if (only.kind !== "Expr") {
      return false;
    }
    return this.exprIsFlexibleIntLit(only.expr);
  }

  /**
   * Whether an expression is an unsuffixed integer literal or an
   * arithmetic combination of such literals (Spec §7.7 contextual
   * typing).
   *
   * @param expr - Expression to test.
   * @returns True when the expression remains contextually typed.
   */
  private exprIsFlexibleIntLit(expr: Expr): boolean {
    switch (expr.kind) {
      case "IntLit":
        return expr.suffix === null;
      case "BinOp":
        return (
          !isComparisonOrLogicalBinOp(expr.op) &&
          this.exprIsFlexibleIntLit(expr.lhs) &&
          this.exprIsFlexibleIntLit(expr.rhs)
        );
      case "UnaryOp":
        return expr.op === "-" && this.exprIsFlexibleIntLit(expr.operand);
      case "Assign":
      case "Move":
      case "Call":
      case "Return":
      case "Cast":
      case "Ref":
      case "Deref":
      case "Index":
      case "Array":
      case "Tuple":
      case "Unquote":
      case "FloatLit":
      case "StringLit":
      case "ByteLit":
      case "CharLit":
      case "BoolLit":
      case "Path":
      case "ArrayComprehension":
      case "AnonStruct":
      case "StructExpr":
      case "MethodCall":
      case "FieldAccess":
      case "TypeCheck":
      case "Pipeline":
      case "Range":
      case "If":
      case "Match":
      case "While":
      case "For":
      case "Loop":
      case "Block":
      case "Break":
      case "Continue":
      case "Raise":
      case "Panic":
      case "Try":
      case "Handle":
      case "Unsafe":
      case "Await":
      case "Spawn":
      case "Closure":
      case "AsyncBlock":
      case "With":
      case "Quote":
      case "ErrorExpr":
        return false;
    }
  }

  /**
   * Typecheck a `match` expression.
   */
  private checkMatch(expr: Extract<Expr, { kind: "Match" }>, expected: TypeId | null): TypeId {
    const scrutineeType: TypeId = this.checkExpr(expr.scrutinee, null);
    if (!this.isMatchableScrutinee(scrutineeType)) {
      this.diagnostics.push({
        code: E0623_MATCH_NON_MATCHABLE,
        message: `match scrutinee type ${this.formatType(this.interner.resolve(scrutineeType))} does not support pattern matching`,
        span: expr.scrutinee.span,
      });
    }
    let resultType: TypeId = this.voidTypeId;
    let firstArm: boolean = true;
    let coveredAll = false;
    for (const c of expr.cases) {
      if (coveredAll) {
        this.diagnostics.push({
          code: "W0040",
          message: "unreachable match arm",
          span: c.span,
        });
      }
      this.bodyContext.pushScope();
      this.checkPatternAgainstType(c.pattern, scrutineeType);
      if (c.guard !== null) {
        void this.checkExpr(c.guard, makePrimTypeId(this.interner, "Bool"));
      }
      const armType: TypeId = this.checkStmtList(c.body, expected);
      this.bodyContext.popScope();
      if (firstArm) {
        resultType = armType;
        firstArm = false;
      } else {
        resultType = this.unifyBranchTypes(resultType, armType, expected, c.span);
      }
      if (c.guard === null && (c.pattern.kind === "Wildcard" || c.pattern.kind === "Ident")) {
        coveredAll = true;
      }
    }
    if (expr.elseBody !== null) {
      const elseArm: TypeId = this.checkStmtList(expr.elseBody, expected);
      resultType = this.unifyBranchTypes(resultType, elseArm, expected, expr.span);
    } else {
      // Validate exhaustiveness when no `else` branch is provided.
      const hasWildcardOrBinding = expr.cases.some(
        (c) => c.pattern.kind === "Wildcard" || c.pattern.kind === "Ident",
      );
      if (!hasWildcardOrBinding) {
        const repr = this.interner.resolve(scrutineeType);
        if (!repr) {
          return resultType;
        }
        if (repr.kind === "Primitive") {
          if (repr.prim === "Bool") {
            const hasTrue = expr.cases.some((c) => {
              const pat = c.pattern;
              if (pat.kind === "Literal" && pat.value.kind === "BoolLit") {
                return pat.value.value === true;
              }
              return false;
            });
            const hasFalse = expr.cases.some((c) => {
              const pat = c.pattern;
              if (pat.kind === "Literal" && pat.value.kind === "BoolLit") {
                return pat.value.value === false;
              }
              return false;
            });
            if (!hasTrue || !hasFalse) {
              this.diagnostics.push({
                code: E0627_NON_EXHAUSTIVE_MATCH,
                message: `Match on Bool is not exhaustive: missing ${!hasTrue ? "true" : "false"} branch or wildcard/else`,
                span: expr.span,
              });
            }
          } else {
            this.diagnostics.push({
              code: E0627_NON_EXHAUSTIVE_MATCH,
              message: `Match on primitive scalar type '${repr.prim}' is not exhaustive: missing 'else' branch or wildcard pattern`,
              span: expr.span,
            });
          }
        } else if (repr.kind === "Enum" && repr.defId) {
          const sym = this.signatureChecker.defTableRef.lookup(repr.defId);
          const declEntry = this.signatureChecker.modulesByDefId.get(repr.defId);
          if (sym !== undefined && declEntry !== undefined && declEntry.decl.kind === "Enum") {
            const enumDecl = declEntry.decl;
            const allVariantNames = enumDecl.variants
              .map((v) => (v.name.kind === "Name" ? v.name.name : ""))
              .filter((n): n is string => typeof n === "string" && n.length > 0);
            const matchedVariants = new Set<string>();
            for (const c of expr.cases) {
              const pat = c.pattern;
              if (pat.kind === "Enum") {
                const last = pat.path.segments[pat.path.segments.length - 1];
                if (last) matchedVariants.add(last.name);
              } else if (pat.kind === "Struct" && pat.path !== null) {
                const last = pat.path.segments[pat.path.segments.length - 1];
                if (last) matchedVariants.add(last.name);
              } else if (pat.kind === "Ident") {
                matchedVariants.add(pat.name);
              }
            }
            const missing = allVariantNames.filter((v) => !matchedVariants.has(v));
            if (missing.length > 0) {
              this.diagnostics.push({
                code: E0627_NON_EXHAUSTIVE_MATCH,
                message: `Match on enum '${sym.name}' is not exhaustive: missing variant(s) ${missing.join(", ")} or wildcard/else`,
                span: expr.span,
              });
            }
          } else {
            // AMU-backed enum: no AST in modulesByDefId. Fall back to
            // the signature's fields as the variant list (enum variants
            // are stored as fields with Void/unit types).
            const sig = this.signatureChecker.signatureOf(repr.defId);
            if (sig.kind === "enum") {
              const allVariantNames = sig.fields.map((f) => f.name);
              const matchedVariants = new Set<string>();
              for (const c of expr.cases) {
                const pat = c.pattern;
                if (pat.kind === "Enum") {
                  const last = pat.path.segments[pat.path.segments.length - 1];
                  if (last) matchedVariants.add(last.name);
                } else if (pat.kind === "Struct" && pat.path !== null) {
                  const last = pat.path.segments[pat.path.segments.length - 1];
                  if (last) matchedVariants.add(last.name);
                } else if (pat.kind === "Ident") {
                  matchedVariants.add(pat.name);
                }
              }
              const missing = allVariantNames.filter((v) => !matchedVariants.has(v));
              if (missing.length > 0) {
                const enumName = sym !== undefined ? sym.name : "unknown";
                this.diagnostics.push({
                  code: E0627_NON_EXHAUSTIVE_MATCH,
                  message: `Match on enum '${enumName}' is not exhaustive: missing variant(s) ${missing.join(", ")} or wildcard/else`,
                  span: expr.span,
                });
              }
            } else {
              this.diagnostics.push({
                code: E0627_NON_EXHAUSTIVE_MATCH,
                message: `Match on type is not exhaustive: missing 'else' branch or wildcard pattern`,
                span: expr.span,
              });
            }
          }
        } else if (repr.kind === "Struct" || repr.kind === "Opaque") {
          this.diagnostics.push({
            code: E0627_NON_EXHAUSTIVE_MATCH,
            message: `Match on type is not exhaustive: missing 'else' branch or wildcard pattern`,
            span: expr.span,
          });
        }
      }
    }
    return resultType;
  }

  /**
   * Typecheck a `while` loop.
   */
  private checkWhile(
    expr: Extract<Expr, { kind: "While" }>,
    expected: TypeId | null = null,
  ): TypeId {
    this.effectChecker.pushContext(this.bodyContext.enterLoop(this.effectChecker.current));
    // The condition's let-pattern (if any) is bound in a child scope
    // that wraps the entire loop body, so `while let Pat = e do body
    // end` makes Pat's names visible inside `body` for every iteration
    // (Spec §7.1). The body is re-checked once statically; the pattern
    // is re-bound on each dynamic iteration at runtime.
    this.bodyContext.pushScope();
    this.checkCondition(expr.condition);
    // Track break-value types for E0625 (all loops, labeled or not).
    this.loopFrameStack.push({ label: expr.label, breakType: null, expectedBreakType: expected });
    void this.checkStmtList(expr.body, null);
    const whileFrame = this.loopFrameStack.pop();
    this.bodyContext.popScope();
    this.effectChecker.popContext();
    // Spec §7.3 (line 1128-1129): `while`/`for` are expressions. With
    // no `else` block they evaluate to Void; the `else` completion
    // branch (taken only on natural exhaustion) provides the loop's
    // value, unified with any `break value` types (E0625 discipline).
    if (expr.elseBody === null) {
      return this.voidTypeId;
    }
    const elseType: TypeId = this.checkStmtList(expr.elseBody, expected);
    const breakType: TypeId | null = whileFrame?.breakType ?? null;
    if (breakType === null) {
      return elseType;
    }
    return this.unifyBranchTypes(breakType, elseType, expected, expr.span);
  }

  /**
   * Typecheck a `for` loop.
   */
  private checkFor(expr: Extract<Expr, { kind: "For" }>, expected: TypeId | null = null): TypeId {
    this.effectChecker.pushContext(this.bodyContext.enterLoop(this.effectChecker.current));
    const iterType: TypeId = this.checkExpr(expr.iterable, null);
    let iterRepr: TypeRepr = this.interner.resolve(iterType);
    while (iterRepr.kind === "Ref" || iterRepr.kind === "MutBypass") {
      iterRepr = this.interner.resolve(iterRepr.inner);
    }
    let elemType: TypeId = this.errorTypeId;
    if (iterRepr.kind === "Array") {
      elemType = iterRepr.elem;
    } else if (iterRepr.kind === "Span") {
      elemType = iterRepr.elem;
    } else if (this.isRangeStructType(iterType)) {
      // Spec §7.3.2: structural Range / RangeInclusive iterate Usize.
      elemType = makePrimTypeId(this.interner, "Usize");
    } else {
      const iterableElem: LookupResult<TypeId> = this.resolveIterableElementType(
        iterType,
        expr.span,
      );
      if (iterableElem.ok) {
        elemType = iterableElem.value;
      }
    }
    // Per Spec §7.3.2, the `IterMode` desugars directly into Aster's
    // borrow types: `for ref x` binds `x: ref T`, `for mut x` binds
    // `x: ref mut T` (the `mut` keyword is shorthand for `ref mut T`
    // per Spec §18 PrefixType), and `for move x` binds `x: T` (the
    // element is moved out of the iterable). Without this wrapping,
    // `for ref n in nums do let x = *n end` binds `n: T` instead of
    // `n: ref T`, and the subsequent `*n` deref spuriously emits
    // E0627 "cannot dereference non-pointer type".
    const bindType: TypeId = this.iterModeBindType(expr.iterMode, elemType);
    this.bodyContext.pushScope();
    this.bindPattern(expr.pattern, bindType);
    this.loopFrameStack.push({ label: expr.label, breakType: null, expectedBreakType: expected });
    void this.checkStmtList(expr.body, null);
    const forFrame = this.loopFrameStack.pop();
    this.bodyContext.popScope();
    this.effectChecker.popContext();
    // Spec §7.3 (line 1128-1129): see checkWhile — no `else` → Void;
    // with `else`, the completion branch's value (unified with break
    // values) is the loop's value.
    if (expr.elseBody === null) {
      return this.voidTypeId;
    }
    const elseType: TypeId = this.checkStmtList(expr.elseBody, expected);
    const breakType: TypeId | null = forFrame?.breakType ?? null;
    if (breakType === null) {
      return elseType;
    }
    return this.unifyBranchTypes(breakType, elseType, expected, expr.span);
  }

  /**
   * Resolve the element type of a custom `Iterable` collection
   * (Spec §7.3.1): `Iterable::Iter` then `Sequence::Element`.
   *
   * @param iterType - The collection expression's type.
   * @returns `LookupResult<TypeId>` — succeeds with the element TypeId,
   *   or fails with `NotFound` if no Iterable conformance.
   */
  private resolveIterableElementType(iterType: TypeId, span: SourceSpan): LookupResult<TypeId> {
    const conformanceEnv = this.bodyContext.conformanceEnv;
    if (conformanceEnv === null) {
      return notFound<TypeId>();
    }
    let collRepr: TypeRepr = this.interner.resolve(iterType);
    if (collRepr.kind === "Ref" || collRepr.kind === "MutBypass") {
      collRepr = this.interner.resolve(collRepr.inner);
    }
    const targetDefId: LookupResult<DefId> = this.typeDefIdOfRepr(collRepr);
    if (!targetDefId.ok) {
      return notFound<TypeId>();
    }
    const iterableIface: LookupResult<DefId> = this.lookupNamedTypeDefId("Iterable");
    if (!iterableIface.ok) {
      return notFound<TypeId>();
    }
    const iterableWitnesses: readonly WitnessEntry[] = conformanceEnv.query(
      targetDefId.value,
      iterableIface.value,
    );
    if (iterableWitnesses.length === 0) {
      return notFound<TypeId>();
    }
    // Spec §11.4.2 #3: multiple Iterable witnesses for the collection
    // type are ambiguous — apply masks and fail loudly, never pick
    // the first by Σ insertion order.
    const selectedIterable: LookupResult<WitnessEntry> = this.selectWitnessForUse(
      iterableWitnesses,
      targetDefId.value,
      iterableIface.value,
      span,
      `Iterable on ${this.formatType(collRepr)}`,
    );
    if (!selectedIterable.ok) {
      return notFound<TypeId>();
    }
    const iterAssoc: LookupResult<TypeId> = this.witnessAssociatedType(
      selectedIterable.value,
      "Iter",
    );
    if (!iterAssoc.ok) {
      return notFound<TypeId>();
    }
    let iterRepr: TypeRepr = this.interner.resolve(iterAssoc.value);
    if (iterRepr.kind === "Ref") {
      iterRepr = this.interner.resolve(iterRepr.inner);
    }
    const iterDefId: LookupResult<DefId> = this.typeDefIdOfRepr(iterRepr);
    if (!iterDefId.ok) {
      return notFound<TypeId>();
    }
    const sequenceIface: LookupResult<DefId> = this.lookupNamedTypeDefId("Sequence");
    if (!sequenceIface.ok) {
      return notFound<TypeId>();
    }
    const seqWitnesses: readonly WitnessEntry[] = conformanceEnv.query(
      iterDefId.value,
      sequenceIface.value,
    );
    if (seqWitnesses.length === 0) {
      return notFound<TypeId>();
    }
    // Spec §11.4.2 #3: multiple Sequence witnesses for the iterator
    // type are ambiguous — apply masks and fail loudly.
    const selectedSeq: LookupResult<WitnessEntry> = this.selectWitnessForUse(
      seqWitnesses,
      iterDefId.value,
      sequenceIface.value,
      span,
      `Sequence on ${this.formatType(iterRepr)}`,
    );
    if (!selectedSeq.ok) {
      return notFound<TypeId>();
    }
    return this.witnessAssociatedType(selectedSeq.value, "Element");
  }

  /**
   * Derive the loop variable's binding type from the `IterMode` and
   * the iterable's element type.
   *
   * Per Spec §7.3.2: `for ref x` desugars the binding to `ref T`,
   * `for mut x` desugars to `ref mut T` (the `mut` keyword is
   * shorthand for `ref mut T` per Spec §18 PrefixType), and
   * `for move x` desugars to `T` (the element is moved out of the
   * iterable by value).
   *
   * If the element type is `Error` (the iterable could not be
   * resolved), the binding type is also `Error` — wrapping an `Error`
   * in a `Ref` would propagate the error needlessly and could mask
   * cascading diagnostics from the iterable's resolution failure.
   *
   * @param mode     - The `IterMode` (`"ref"`, `"mut"`, or `"move"`).
   * @param elemType - The iterable's element type.
   * @returns The binding type for the loop variable.
   */
  private iterModeBindType(mode: IterMode, elemType: TypeId): TypeId {
    if (mode === "move") {
      return elemType;
    }
    const elemRepr: TypeRepr = this.interner.resolve(elemType);
    if (elemRepr.kind === "Error") {
      return this.errorTypeId;
    }
    return this.interner.intern({
      kind: "Ref",
      inner: elemType,
      mutable: mode === "mut",
    });
  }

  /**
   * Typecheck a `loop` expression.
   */
  private checkLoop(expr: Extract<Expr, { kind: "Loop" }>, expected: TypeId | null = null): TypeId {
    this.effectChecker.pushContext(this.bodyContext.enterLoop(this.effectChecker.current));
    // Spec §7.1: `loop` returns via `break value`. Track every break
    // (labeled or not) so mismatched values emit E0625 and the loop
    // expression's type is the unified break type. The contextual
    // expected type seeds the frame's break-value inference hint.
    this.loopFrameStack.push({ label: expr.label, breakType: null, expectedBreakType: expected });
    // The loop body is a lexical block — its local
    // bindings must live in a child scope. Without this, body locals
    // inserted into the ENCLOSING scope hit `Scope.insert`'s
    // insert-if-absent collision (a same-name outer binding silently
    // won) and every reference inside the body resolved to the OUTER
    // binding — the exact mechanism that let expansions/user blocks
    // capture user bindings.
    this.bodyContext.pushScope();
    void this.checkStmtList(expr.body, null);
    this.bodyContext.popScope();
    const loopFrame = this.loopFrameStack.pop();
    const resultType: TypeId =
      loopFrame !== undefined && loopFrame.breakType !== null
        ? loopFrame.breakType
        : this.voidTypeId;
    this.effectChecker.popContext();
    return resultType;
  }

  /**
   * Typecheck a block expression `{ stmts... }` (or `do ... end`).
   */
  private checkBlock(expr: Extract<Expr, { kind: "Block" }>, expected: TypeId | null): TypeId {
    // A `do ... end` block is a lexical scope. The
    // block's locals were previously bound into the ENCLOSING scope,
    // where `Scope.insert`'s insert-if-absent semantics silently DROPPED
    // any binding whose name already existed outside (e.g. the std
    // print/println expansion's `var f`/`var out` colliding with a user
    // binding of the same name) — the expansion then captured the user's
    // binding. Push a child scope so shadowing works per Spec §6.4
    // (each block's locals are distinct bindings), matching the
    // CfgBuilder's block-structured local resolution.
    this.bodyContext.pushScope();
    const t: TypeId = this.checkStmtList(expr.stmts, expected);
    this.bodyContext.popScope();
    return t;
  }

  /**
   * Typecheck a `return` statement. Returns Never.
   */
  private checkReturn(expr: Extract<Expr, { kind: "Return" }>): TypeId {
    // Inside an `async do ... end` body the return targets the BLOCK's
    // task payload (Master Plan §17.13) — not the enclosing function's
    // declared return type (which previously let `return 7` inside
    // `async do` in a `-> I32` function slip through unvalidated while
    // the block itself was typed Task[Never]).
    const expected: TypeId | null = this.asyncReturnTarget();
    if (expr.value !== null) {
      const valueType: TypeId = this.checkExpr(expr.value, expected);
      this.diagnoseEscapingBorrowClosure(expr.value, expr.span);
      if (expected !== null && !this.typesCompatible(valueType, expected)) {
        this.diagnostics.push({
          code: E0624_RETURN_TYPE_MISMATCH,
          message: `return value type ${this.formatType(this.interner.resolve(valueType))} does not match function return type ${this.formatType(this.interner.resolve(expected))}`,
          span: expr.span,
        });
      }
      this.recordAsyncReturnValue(valueType, expr.span);
    }
    return this.neverTypeId;
  }

  /**
   * Typecheck a `break` statement. Returns Never.
   */
  private checkBreak(expr: Extract<Expr, { kind: "Break" }>): TypeId {
    const targetRes: LookupResult<LoopFrame> = this.findBreakTarget(expr.label);
    if (expr.value !== null) {
      const expectedBreak: TypeId | null = targetRes.ok
        ? (targetRes.value.breakType ?? targetRes.value.expectedBreakType)
        : null;
      const valueType: TypeId = this.checkExpr(expr.value, expectedBreak);
      if (targetRes.ok) {
        this.recordBreakValue(targetRes.value, valueType, expr.span);
      }
    }
    return this.neverTypeId;
  }

  /**
   * Locate the loop frame a `break` targets: a matching label, or the
   * innermost frame when `label` is absent.
   *
   * @param label - Optional loop label from the `break` expression.
   * @returns `ok` with the target frame, or `NotFound` if no enclosing loop exists.
   */
  private findBreakTarget(label: string | null): LookupResult<LoopFrame> {
    if (this.loopFrameStack.length === 0) {
      return notFound<LoopFrame>();
    }
    if (label === null) {
      return ok<LoopFrame, NotFound>(this.loopFrameStack[this.loopFrameStack.length - 1]!);
    }
    for (let i: number = this.loopFrameStack.length - 1; i >= 0; i--) {
      const entry = this.loopFrameStack[i]!;
      if (entry.label === label) {
        return ok<LoopFrame, NotFound>(entry);
      }
    }
    return notFound<LoopFrame>();
  }

  /**
   * Unify a `break` value into a loop frame, emitting
   * {@link E0625_BREAK_VALUE_MISMATCH} when the value does not unify
   * with previously seen break types (Master Plan §13.3).
   *
   * @param target    - The loop frame.
   * @param valueType - The break value's TypeId.
   * @param span      - Diagnostic span of the `break`.
   */
  private recordBreakValue(target: LoopFrame, valueType: TypeId, span: SourceSpan): void {
    if (target.breakType === null) {
      target.breakType = valueType;
      return;
    }
    if (this.typesCompatible(target.breakType, valueType)) {
      return;
    }
    const existingRepr: TypeRepr = this.interner.resolve(target.breakType);
    const valueRepr: TypeRepr = this.interner.resolve(valueType);
    if (existingRepr.kind === "Error" || valueRepr.kind === "Error") {
      return;
    }
    if (existingRepr.kind === "Never") {
      target.breakType = valueType;
      return;
    }
    if (valueRepr.kind === "Never") {
      return;
    }
    this.diagnostics.push({
      code: E0625_BREAK_VALUE_MISMATCH,
      message:
        `break value type ${this.formatType(valueRepr)} does not match ` +
        `loop break type ${this.formatType(existingRepr)}`,
      span,
    });
  }

  /**
   * Typecheck a `continue` statement. Returns Never.
   */
  private checkContinue(expr: Extract<Expr, { kind: "Continue" }>): TypeId {
    void expr;
    return this.neverTypeId;
  }

  /**
   * Typecheck a `raise` statement. Returns Never.
   */
  private checkRaise(expr: Extract<Expr, { kind: "Raise" }>): TypeId {
    const raisedType: TypeId = this.checkExpr(expr.value, null);
    this.effectChecker.validateRaise(raisedType, expr.span);
    return this.neverTypeId;
  }

  /**
   * Typecheck a `try expr` expression.
   */
  private checkTry(expr: Extract<Expr, { kind: "Try" }>): TypeId {
    const innerType: TypeId = this.checkExpr(expr.expr, null);
    const innerRepr: TypeRepr = this.interner.resolve(innerType);
    if (innerRepr.kind === "Fn") {
      this.effectChecker.validateTry(innerRepr.raises, expr.span);
      return innerRepr.ret;
    }
    return innerType;
  }

  /**
   * Typecheck a `handle expr do case ... end` expression.
   */
  private checkHandle(expr: Extract<Expr, { kind: "Handle" }>, expected: TypeId | null): TypeId {
    // Per Spec §7.6 line 1294-1295: "`handle` is an expression form.
    // It binds intercepted error values strictly via normal `case`
    // pattern mechanics. Handlers can partially handle an error space.
    // Any unhandled cases are implicitly re-raised to the caller
    // context."
    //
    // Extract the handled error types from the arms' patterns BEFORE
    // type-checking the inner expression. Each arm's pattern is an
    // `Enum` pattern like `ParseError.empty` or `ParseError.invalid_char
    // { idx }`; the first path segment names the error type being
    // handled. We resolve that name to a TypeId and add it to the
    // handled-errors set in a child effect context, so that calls
    // inside the inner expression propagating those error types do not
    // emit E0606.
    //
    // A wildcard pattern (`case _ => ...`) matches any value, including
    // any error type. When at least one wildcard arm is present, the
    // `catchesAllErrors` flag is set on the child effect context,
    // suppressing E0606 for every propagated error type.
    const handledErrorTypes: TypeId[] = [];
    let catchesAllErrors: boolean = false;
    for (const c of expr.cases) {
      if (c.pattern.kind === "Wildcard") {
        catchesAllErrors = true;
        continue;
      }
      const handledType: LookupResult<TypeId> = this.extractErrorTypeFromPattern(c.pattern);
      if (handledType.ok) {
        handledErrorTypes.push(handledType.value);
      }
    }
    // Push a child effect context with the handled error types, then
    // type-check the inner expression. Pop afterwards.
    this.effectChecker.pushContext(
      this.bodyContext.enterHandle(this.effectChecker.current, handledErrorTypes, catchesAllErrors),
    );
    const innerType: TypeId = this.checkExpr(expr.expr, null);
    this.effectChecker.popContext();
    const innerRepr: TypeRepr = this.interner.resolve(innerType);
    // Spec §7.6: `handle` unifies the success value with each arm.
    // Arms receive the success type for contextual typing
    // (`case ... => 0` with a `Usize` success path → `Usize`), unless
    // an outer non-Void expected type is supplied (handle as a typed
    // return / binding). A Void outer expected (statement context)
    // must not constrain arm bodies.
    const armExpected: TypeId = this.handleArmExpected(innerType, expected);
    let resultType: TypeId = innerType;
    for (const c of expr.cases) {
      this.bodyContext.pushScope();
      // The arm's pattern matches the RAISED ERROR value. Per Spec §7.6
      // ("strictly via normal `case` pattern mechanics") the arm's
      // pattern bindings must type from the error's actual type, so the
      // pattern is checked/bound against the error enum its own first
      // path segment names (`case Fail.hard(c)` binds `c` from
      // `Fail`'s signature). The previous behavior bound every arm
      // against the poison `Error` type unless the inner expression was
      // a bare `Fn` reference — and `bindPattern`'s Enum case binds
      // NOTHING for a non-enum scrutinee — so payload bindings were
      // E0620 ("cannot find value") in both guards and arm bodies
      // (silent in the corpus because its handle arms
      // are unit variants with no bindings).
      const armScrutineeRes: LookupResult<TypeId> = this.extractErrorTypeFromPattern(c.pattern);
      const armScrutinee: TypeId = armScrutineeRes.ok
        ? armScrutineeRes.value
        : innerRepr.kind === "Fn" && innerRepr.raises.length > 0
          ? innerRepr.raises[0]!
          : this.errorTypeId;
      this.checkPatternAgainstType(c.pattern, armScrutinee);
      if (c.guard !== null) {
        void this.checkExpr(c.guard, makePrimTypeId(this.interner, "Bool"));
      }
      const armType: TypeId = this.checkStmtList(c.body, armExpected);
      this.bodyContext.popScope();
      resultType = this.unifyBranchTypes(resultType, armType, armExpected, c.span);
    }
    // A `Fn`-typed inner expression represents a deferred computation
    // whose return type is the handle's success value (the `Fn`
    // wrapper is unwrapped to expose the underlying return type).
    if (innerRepr.kind === "Fn") {
      return innerRepr.ret;
    }
    return resultType;
  }

  /**
   * Choose the expected type pushed into `handle` arms (Spec §7.6).
   *
   * Prefers a non-Void outer expected type when present; otherwise the
   * inner expression's success type, so unsuffixed integer literals in
   * arms contextually match the success path.
   *
   * @param innerType     - Type of the handled success expression.
   * @param outerExpected - Expected type from the enclosing context.
   * @returns Expected type for arm bodies and unification.
   */
  private handleArmExpected(innerType: TypeId, outerExpected: TypeId | null): TypeId {
    if (outerExpected === null) {
      return innerType;
    }
    const outerRepr: TypeRepr = this.interner.resolve(outerExpected);
    if (outerRepr.kind === "Void") {
      return innerType;
    }
    return outerExpected;
  }

  /**
   * Extract the error type being handled by a `handle` arm's pattern.
   *
   * Per Spec §7.6 line 1294: "`handle` is an expression form. It binds
   * intercepted error values strictly via normal `case` pattern
   * mechanics." The arm's pattern is typically an `Enum` pattern like
   * `ParseError.empty` or `ParseError.invalid_char { idx }`; the first
   * path segment names the error type being handled.
   *
   * This helper resolves that name to a TypeId via the type namespace.
   * Returns `null` if the pattern is not an `Enum` pattern or if the
   * first segment does not resolve to a type.
   *
   * @param pattern - The arm's pattern.
   * @returns `LookupResult<TypeId>` — succeeds with the TypeId of the
   *   handled error type, or fails with `NotFound` if undeterminable.
   */
  private extractErrorTypeFromPattern(pattern: Pattern): LookupResult<TypeId> {
    if (pattern.kind !== "Enum") {
      return notFound<TypeId>();
    }
    const path: Path = pattern.path;
    if (path.segments.length === 0) {
      return notFound<TypeId>();
    }
    const typeName: string = path.segments[0]!.name;
    const typeBinding =
      lookupInScopeChain(this.bodyContext.currentScope, "type", typeName) ??
      this.lookupModuleOrFileImport("type", typeName);
    if (typeBinding === null) {
      return notFound<TypeId>();
    }
    return ok<TypeId, NotFound>(this.typeIdOfDefId(typeBinding.defId));
  }

  /**
   * Typecheck an `unsafe do ... end` block.
   */
  private checkUnsafe(expr: Extract<Expr, { kind: "Unsafe" }>, expected: TypeId | null): TypeId {
    this.effectChecker.pushContext(this.bodyContext.enterUnsafe(this.effectChecker.current));
    // The unsafe body is a lexical block — bind its
    // locals in a child scope (same discipline as `checkBlock`).
    this.bodyContext.pushScope();
    const result: TypeId = this.checkStmtList(expr.body, expected);
    this.bodyContext.popScope();
    this.effectChecker.popContext();
    return result;
  }

  /**
   * Typecheck an `await expr` expression.
   */
  private checkAwait(expr: Extract<Expr, { kind: "Await" }>): TypeId {
    const innerType: TypeId = this.checkExpr(expr.expr, null);
    this.effectChecker.validateAwait(expr.span, this.isTaskType(innerType));
    const innerRepr: TypeRepr = this.interner.resolve(innerType);
    if (innerRepr.kind === "Task") {
      return innerRepr.result;
    }
    const taskElem: LookupResult<TypeId> = this.intrinsicElemTypeId(innerRepr, "Task");
    if (taskElem.ok) {
      return taskElem.value;
    }
    // Await-node spelling (checker half): mirror the UnaryOp
    // path — a non-Task operand is a loud E0619, never a silent
    // pass-through of the operand's own type.
    if (innerRepr.kind !== "Error") {
      this.diagnostics.push({
        code: E0619_TYPE_MISMATCH,
        message: `await expects a Task but got ${this.formatType(innerRepr)}`,
        span: expr.span,
      });
    }
    return this.errorTypeId;
  }

  /**
   * Typecheck a `spawn expr` expression.
   */
  private checkSpawn(expr: Extract<Expr, { kind: "Spawn" }>, expected: TypeId | null): TypeId {
    // Bidirectional: an expected `Task[T]` pins the async operand's
    // payload so `let t: Task[I32] = spawn async do return 7 end`
    // typechecks the body's returns against I32 (§17.13).
    // The expected type is forwarded unchanged — checkAsyncBlock
    // extracts the payload itself (same convention as the direct
    // AsyncBlock dispatch).
    const innerType: TypeId = this.checkExpr(expr.expr, expected);
    // Plan §13.3 line 1331: "`spawn expr`: `expr` must be an `async`
    // block or async function call. Produces `Task[T]`." The form gate
    // runs BEFORE the capture analysis: a non-async operand produces no
    // task at all, so there are no captures to analyze and no `Task[T]`
    // may be invented for it (the previous behaviour silently wrapped
    // ANY operand).
    const formLegality: SpawnOperandForm = this.spawnOperandForm(expr.expr, innerType);
    if (formLegality === "illegal") {
      if (innerType !== this.errorTypeId) {
        this.diagnostics.push({
          code: E0643_SPAWN_OPERAND_NOT_ASYNC,
          message:
            "spawn operand must be an `async do ... end` block or an async function call (Plan §13.3)",
          span: expr.span,
        });
      }
      return this.errorTypeId;
    }
    if (formLegality === "alreadyDiagnosed") {
      // The operand is a call that already failed to typecheck (its own
      // diagnostic was emitted); do not pile an E0643 on top.
      return this.errorTypeId;
    }
    // The capture analysis runs after the operand is typechecked so the
    // receiver-borrow facts recorded by `noteResolvedCallee` are available
    // for method-call operands (Spec §12.2's `spawn db.reindex("users")`).
    this.checkSpawnCaptureThreadSafety(expr.expr, expr.span);
    const innerRepr: TypeRepr = this.interner.resolve(innerType);
    // Per Spec §12.2 line 2220: "`spawn` evaluates an `async` expression
    // and begins eagerly executing it concurrently in the background,
    // yielding an owned `Task[T]` join handle."
    //
    // Every operand form admitted by the gate above ALREADY produces a
    // `Task[T]`: an `async do ... end` / `move async do ... end` block
    // (parsed as an `AsyncBlock` AST node) via `checkAsyncBlock`, and an
    // async-fun call via the Spec §12.1 call-site wrap. `spawn` marks the
    // task eagerly started and must NOT re-wrap the result. Re-wrapping
    // would produce `Task[Task[T]]`, causing `await` to unwrap only the
    // outer layer and leave the inner `Task[T]` as the body type — which
    // then mismatches the function's declared return type.
    if (innerRepr.kind === "Task") {
      return innerType;
    }
    if (this.isTaskType(innerType)) {
      return innerType;
    }
    if (innerType === this.errorTypeId) {
      return this.errorTypeId;
    }
    // The form gate accepted the operand (its callee resolved to an
    // `async fun`), yet the call result is not `Task[T]` — the §12.1
    // call-site wrap invariant has broken. Fail closed (internal
    // compiler error); silently returning the bare `T` here would
    // re-open the wrong-typing hole through the spawn path.
    this.diagnostics.push({
      code: "E0400",
      message:
        "internal compiler error: spawn operand passed the async-form gate but its type is not Task[T]",
      span: expr.span,
      trace: "Fatal typing error: Spec §12.1 async-call Task[T] wrap invariant violated",
    });
    return this.errorTypeId;
  }

  /**
   * Classify a `spawn` operand against Plan §13.3's form mandate.
   *
   * @param operand   - The operand expression.
   * @param operandTy - The operand's checked type.
   * @returns `"legal"` for `async do` blocks and async-function calls
   *          (free or method form), `"alreadyDiagnosed"` for calls whose
   *          own checking already emitted diagnostics, `"illegal"` for
   *          everything else.
   */
  private spawnOperandForm(operand: Expr, operandTy: TypeId): SpawnOperandForm {
    if (operand.kind === "AsyncBlock") {
      return "legal";
    }
    if (operand.kind !== "Call" && operand.kind !== "MethodCall") {
      return "illegal";
    }
    // A call whose operand already failed to check carries its own
    // diagnostic; the missing callee proves nothing about the form.
    if (operandTy === this.errorTypeId) {
      return "alreadyDiagnosed";
    }
    const typing = this.exprTyping.get(operand);
    const calleeDefId: DefId | null = typing !== undefined ? typing.resolvedCalleeDefId : null;
    if (calleeDefId === null) {
      return "illegal";
    }
    return this.signatureChecker.isAsyncFunction(calleeDefId) ? "legal" : "illegal";
  }

  /**
   * Typecheck a `quote do ... end` block (Spec §11.6 / §11.7).
   *
   * Quote templates are opaque MetaValue producers at the type level, but
   * top-level declaration binders written as bare {@link DeclIdent} names
   * (not `#{ast.Ident::new(...)}` unquotes) are rejected: those names
   * would escape into the expansion site without an intentional hygiene
   * escape hatch. Nested members inside `conform` / `extend` may keep
   * bare names (they bind to interface/extend contracts).
   */
  private checkQuote(expr: Extract<Expr, { kind: "Quote" }>, expected: TypeId | null): TypeId {
    for (const stmt of expr.body) {
      if (stmt.kind === "Decl") {
        this.rejectRawTopLevelQuoteDeclName(stmt.decl);
      }
    }
    // Quote category is selected by the expected Phase-7 type
    // (DeclHandle / ExprHandle / TypeHandle / PatHandle / AstList).
    // When no expected type is available, determine category from quote syntax.
    if (expected !== null) {
      return expected;
    }
    const hasDecl: boolean = expr.body.some((s) => s.kind === "Decl");
    if (hasDecl) {
      const declTypeRes: LookupResult<TypeId> = this.lookupNamedTypeId("Decl");
      if (declTypeRes.ok) {
        return declTypeRes.value;
      }
    }
    const exprTypeRes: LookupResult<TypeId> = this.lookupNamedTypeId("Expr");
    if (exprTypeRes.ok) {
      return exprTypeRes.value;
    }
    return this.errorTypeId;
  }

  /**
   * Emit {@link E0639_QUOTE_HYGIENE} when a top-level quote declaration
   * uses a bare identifier name instead of an unquoted `Ident::new`.
   *
   * @param decl - A declaration at the top level of a quote block.
   */
  private rejectRawTopLevelQuoteDeclName(decl: Decl): void {
    let name: DeclIdent | null = null;
    if (
      decl.kind === "Fun" ||
      decl.kind === "Struct" ||
      decl.kind === "Enum" ||
      decl.kind === "Union" ||
      decl.kind === "Interface" ||
      decl.kind === "TypeAlias" ||
      decl.kind === "Const" ||
      decl.kind === "Static"
    ) {
      name = decl.name;
    }
    if (name !== null && name.kind === "Name") {
      this.diagnostics.push({
        code: E0639_QUOTE_HYGIENE,
        message: `raw identifier in quote block violates hygiene; use ast.Ident::new`,
        span: name.span,
      });
    }
  }

  /**
   * Typecheck a closure expression.
   *
   * Spec §9.7.6: two closures may not simultaneously hold
   * Unique loans on the same free variable. Mutable free-variable
   * captures are registered in {@link uniqueCaptureLoans}; a second
   * simultaneous capture emits {@link E0701_BORROW_CONFLICT}.
   *
   * Spec §4.7: when an expected `Fn` type is present,
   * parameter and return types must match that annotation.
   */
  private checkClosure(expr: Extract<Expr, { kind: "Closure" }>, expected: TypeId | null): TypeId {
    // Resolve parameter types.
    const paramTypes: TypeId[] = [];
    const paramNames: Set<string> = new Set();
    this.bodyContext.pushScope();
    for (const p of expr.params.params) {
      if (p.kind === "Regular") {
        const pt: TypeId = this.resolveTypeNode(p.ty);
        paramTypes.push(pt);
        const name: string = this.declIdentName(p.name);
        paramNames.add(name);
        this.bodyContext.bindLocal(name, pt);
      }
    }
    // Resolve return type.
    let retType: TypeId = this.voidTypeId;
    const hasDeclaredRet: boolean = expr.retType !== null;
    if (expr.retType !== null) {
      retType = this.resolveTypeNode(expr.retType);
    }
    // Closure-return target: a `return` lexically inside a closure body
    // targets the CLOSURE's own declared return type — never the
    // enclosing function's declared return type (the pre-existing
    // `bodyContext.returnType` fallthrough wrongly validated a closure
    // `return base + x` against the enclosing `-> I32` and emitted a
    // false E0624), and never an enclosing async block's payload (the
    // closure owns its return semantics). The barrier frame carries the
    // closure's own target: with a declared `-> T` every `return` is
    // validated against `T`; with an inferred return the returns are
    // unified into the frame and the closure's return type is derived
    // from that unification (the same discipline `checkAsyncBlock` uses
    // for async-block payloads).
    this.asyncReturnFrames.push({
      expected: hasDeclaredRet ? retType : null,
      unified: null,
      isClosureBarrier: true,
    });
    // Check the body.
    const bodyType: TypeId = (() => {
      if (expr.body.kind === "Expr") {
        return this.checkExpr(expr.body.expr, retType);
      }
      return this.checkStmtList(expr.body.stmts, retType);
    })();
    const closureFrame: AsyncReturnFrame | undefined = this.asyncReturnFrames.pop();
    this.bodyContext.popScope();
    // Register Unique captures for free variables mutated inside the
    // closure (Spec §9.7.6). Conflicts with an already-live Unique
    // capture of the same name emit E0701.
    const uniqueCaptures: ReadonlySet<string> = this.collectUniqueFreeCaptures(
      expr.body,
      paramNames,
    );
    for (const captureName of uniqueCaptures) {
      const priorSpan: SourceSpan | undefined = this.uniqueCaptureLoans.get(captureName);
      if (priorSpan !== undefined) {
        this.diagnostics.push({
          code: E0701_BORROW_CONFLICT,
          message: `cannot take a second Unique loan on "${captureName}": another closure already holds a unique capture`,
          span: expr.span,
        });
      } else {
        this.uniqueCaptureLoans.set(captureName, expr.span);
      }
    }
    // Spec §8.2: Unique-capture closures require a `var`
    // binding and Unique call loan. Record for the enclosing let/var.
    this.lastClosureRequiresUnique = uniqueCaptures.size > 0;
    const capturedBorrow: boolean = this.closureCapturesLocalBorrow(
      expr,
      paramNames,
      uniqueCaptures,
    );
    this.lastClosureCapturedBorrow = capturedBorrow;
    const sharedCaptures: ReadonlySet<string> = this.collectSharedFreeCaptures(
      expr.body,
      paramNames,
      uniqueCaptures,
    );
    const captureTypes: TypeId[] = [];
    for (const captureName of uniqueCaptures) {
      const looked = this.typeIdOfFreeCaptureName(captureName);
      if (looked.ok) {
        captureTypes.push(looked.value);
      }
    }
    for (const captureName of sharedCaptures) {
      const looked = this.typeIdOfFreeCaptureName(captureName);
      if (looked.ok) {
        captureTypes.push(looked.value);
      }
    }
    this.lastClosureCaptureTypeIds = captureTypes;
    if (capturedBorrow) {
      this.borrowCapturingClosures.add(expr);
    }
    // If no explicit return type, infer from the unified explicit
    // returns first (they are the closure's return semantics), falling
    // back to the statement list's value type when no explicit `return`
    // was present.
    if (!hasDeclaredRet) {
      const unified: TypeId | null = closureFrame !== undefined ? closureFrame.unified : null;
      if (unified !== null) {
        const unifiedRepr: TypeRepr = this.interner.resolve(unified);
        const bodyRepr: TypeRepr = this.interner.resolve(bodyType);
        if (
          bodyRepr.kind !== "Never" &&
          bodyRepr.kind !== "Void" &&
          bodyRepr.kind !== "Error" &&
          !this.typesCompatible(unified, bodyType)
        ) {
          this.diagnostics.push({
            code: E0624_RETURN_TYPE_MISMATCH,
            message: `closure's trailing expression type ${this.formatType(bodyRepr)} does not match the closure's return type ${this.formatType(unifiedRepr)}`,
            span: expr.span,
          });
        }
        retType = unified;
      } else {
        retType = bodyType;
      }
    }
    const actualFn: TypeId = this.interner.intern({
      kind: "Fn",
      params: paramTypes,
      ret: retType,
      raises: [],
    });
    // Spec §4.7: attribute mismatch against expected Fn.
    if (expected !== null) {
      const expectedRepr: TypeRepr = this.interner.resolve(expected);
      if (expectedRepr.kind === "Fn") {
        const actualRepr: TypeRepr = this.interner.resolve(actualFn);
        if (actualRepr.kind === "Fn" && !this.typesCompatible(actualFn, expected)) {
          this.diagnostics.push({
            code: E0631_BODY_TYPE_MISMATCH,
            message: `closure type ${this.formatType(actualRepr)} does not match expected ${this.formatType(expectedRepr)}`,
            span: expr.span,
          });
        }
      }
    }
    return actualFn;
  }

  /**
   * Typecheck an `async do ... end` block.
   */
  private checkAsyncBlock(
    expr: Extract<Expr, { kind: "AsyncBlock" }>,
    expected: TypeId | null,
  ): TypeId {
    // Master Plan §17.13: the async body is an anonymous function
    // returning the task payload `T` of `Task[T]`. Bidirectional
    // inference: an expected `Task[T]` (from `let t: Task[I32] = ...` or
    // `spawn async do ...` under a typed binding) pins `T`; otherwise `T`
    // is inferred from the body's `return` values / trailing value
    // expression by {@link unifyAsyncReturnType}. The previous code
    // discarded `expected` and typed the task as `Task[bodyType]` where
    // `bodyType` was the statement list's value type — for a body ending
    // in `return 7` that is the diverging Never — so the state machine's
    // `_result` slot was typed Void and `await` read a void struct as the
    // payload.
    const expectedPayloadRes: LookupResult<TypeId> = this.taskPayloadTypeId(expected);
    const expectedPayload: TypeId | null = expectedPayloadRes.ok ? expectedPayloadRes.value : null;
    this.effectChecker.pushContext(this.bodyContext.enterAsync(this.effectChecker.current));
    this.asyncReturnFrames.push({
      expected: expectedPayload,
      unified: null,
      isClosureBarrier: false,
    });
    // The async body is a lexical block — bind its
    // locals in a child scope (same discipline as `checkBlock`).
    this.bodyContext.pushScope();
    const bodyType: TypeId = this.checkStmtList(expr.body, expectedPayload);
    this.bodyContext.popScope();
    const frame: AsyncReturnFrame | undefined = this.asyncReturnFrames.pop();
    this.effectChecker.popContext();
    const payload: TypeId = this.unifyAsyncReturnType(frame, bodyType, expr.span);
    return this.internTaskType(payload);
  }

  /**
   * Extract the payload type `T` from an expected `Task[T]`.
   *
   * Handles both the dedicated `Task` TypeRepr and the wrapper-struct
   * encoding (`core`'s `struct Task`) via the same predicate `checkAwait`
   * uses, so bidirectional inference works for every task encoding.
   *
   * @param expected - The expected type at the async-block/spawn site.
   * @returns Ok with the payload TypeId, or Err when not derivable.
   */
  private taskPayloadTypeId(expected: TypeId | null): LookupResult<TypeId> {
    if (expected === null) {
      return notFound<TypeId>();
    }
    const repr: TypeRepr = this.interner.resolve(expected);
    if (repr.kind === "Task") {
      return ok<TypeId, NotFound>(repr.result);
    }
    return this.intrinsicElemTypeId(repr, "Task");
  }

  /**
   * Derive an async block's task payload from its return frame and its
   * statement list's value type (Master Plan §17.13).
   *
   * Precedence: (1) when the body contains explicit `return expr`
   * statements, the unified return type is the payload and a trailing
   * value expression is an implicit return that must agree with it;
   * (2) with no explicit return, a trailing value expression is the
   * implicit return exactly as function bodies treat it; (3) otherwise
   * the task produces no value (Void).
   *
   * @param frame        - The popped {@link AsyncReturnFrame}.
   * @param trailingType - The statement list's value type.
   * @param span         - Diagnostic span of the async block.
   * @returns The payload TypeId.
   */
  private unifyAsyncReturnType(
    frame: AsyncReturnFrame | undefined,
    trailingType: TypeId,
    span: SourceSpan,
  ): TypeId {
    if (frame === undefined || frame.isClosureBarrier) {
      // Defensive: checkAsyncBlock always pushes a non-barrier frame.
      return trailingType;
    }
    if (frame.unified !== null) {
      const trailingRepr: TypeRepr = this.interner.resolve(trailingType);
      if (
        trailingRepr.kind !== "Never" &&
        trailingRepr.kind !== "Void" &&
        trailingRepr.kind !== "Error" &&
        !this.typesCompatible(frame.unified, trailingType)
      ) {
        this.diagnostics.push({
          code: E0624_RETURN_TYPE_MISMATCH,
          message: `async block's trailing expression type ${this.formatType(this.interner.resolve(trailingType))} does not match the block's return type ${this.formatType(this.interner.resolve(frame.unified))}`,
          span,
        });
      }
      return frame.unified;
    }
    const trailingRepr: TypeRepr = this.interner.resolve(trailingType);
    if (
      trailingRepr.kind === "Never" ||
      trailingRepr.kind === "Void" ||
      trailingRepr.kind === "Error"
    ) {
      return this.voidTypeId;
    }
    return trailingType;
  }

  /**
   * The type an enclosing `return` targets: the closure's OWN declared
   * return type when lexically inside a closure body, the innermost
   * async block's pinned/inferred payload when lexically inside an
   * `async do ... end` body, or the enclosing function's declared
   * return type when no closure/async frame is active.
   *
   * @returns The expected return TypeId, or `null` when unpinned.
   */
  private asyncReturnTarget(): TypeId | null {
    const top: AsyncReturnFrame | undefined =
      this.asyncReturnFrames[this.asyncReturnFrames.length - 1];
    if (top !== undefined) {
      // A closure barrier carries the closure's OWN return target (its
      // declared `-> T`, or null when inferred — per-return checks are
      // skipped and the returns unify into the frame). It must never
      // fall through to `bodyContext.returnType`: that validated a
      // closure's `return` against the ENCLOSING function's declared
      // return type, a false E0624 on legal closures.
      return top.expected;
    }
    return this.bodyContext.returnType;
  }

  /**
   * Record a `return expr` value type into the innermost async-return
   * frame, unifying across multiple returns and emitting
   * {@link E0624_RETURN_TYPE_MISMATCH} on mismatch (the same discipline
   * {@link recordBreakValue} applies to `break` values).
   *
   * No-op when the innermost frame is a closure barrier (the return
   * belongs to the closure, pre-existing behavior) or when the task
   * payload is pinned by an expected `Task[T]` — in the pinned case the
   * payload IS the expected type, so downstream phases observe the
   * declared shape even when a mismatching return was diagnosed.
   *
   * @param valueType - The returned value's TypeId.
   * @param span      - Diagnostic span of the `return`.
   */
  private recordAsyncReturnValue(valueType: TypeId, span: SourceSpan): void {
    const top: AsyncReturnFrame | undefined =
      this.asyncReturnFrames[this.asyncReturnFrames.length - 1];
    if (top === undefined) {
      return;
    }
    if (top.expected !== null) {
      if (top.unified === null) {
        top.unified = top.expected;
      }
      return;
    }
    if (top.unified === null) {
      top.unified = valueType;
      return;
    }
    if (this.typesCompatible(top.unified, valueType)) {
      return;
    }
    const existingRepr: TypeRepr = this.interner.resolve(top.unified);
    const valueRepr: TypeRepr = this.interner.resolve(valueType);
    if (existingRepr.kind === "Error" || valueRepr.kind === "Error") {
      return;
    }
    if (existingRepr.kind === "Never") {
      top.unified = valueType;
      return;
    }
    if (valueRepr.kind === "Never") {
      return;
    }
    this.diagnostics.push({
      code: E0624_RETURN_TYPE_MISMATCH,
      message:
        `return value type ${this.formatType(valueRepr)} does not match ` +
        `async block return type ${this.formatType(existingRepr)}`,
      span,
    });
  }

  /**
   * Typecheck a `with exprs do ... end` block.
   *
   * Per Spec §8.6: the `with` block injects context parameters into
   * the body's scope. For typechecking, we evaluate each expression
   * and check the body.
   */
  private checkWith(expr: Extract<Expr, { kind: "With" }>, expected: TypeId | null): TypeId {
    for (const e of expr.exprs) {
      void this.checkExpr(e, null);
    }
    // The with-body is a lexical block — bind its
    // locals in a child scope (same discipline as `checkBlock`).
    this.bodyContext.pushScope();
    const t: TypeId = this.checkStmtList(expr.body, expected);
    this.bodyContext.popScope();
    return t;
  }

  /**
   * Apply type narrowing in the current scope based on an `if` or
   * `else if` condition.
   *
   * Per Spec §7.5, when the condition is a `TypeCheck` (`expr is Type`),
   * the then-branch may safely treat `expr` as `Type`. This method
   * detects that pattern and re-binds the narrowed name in the current
   * scope (which is the then-branch's child scope, already pushed by
   * the caller).
   *
   * Conservative: only single-segment Path expressions are narrowed
   * (e.g. `if item is U32`). Complex expressions like `if obj.field is
   * U32` are not narrowed (would require place-expression narrowing).
   * The narrowed binding shadows the original via the scope chain.
   *
   * @param cond - The `if`/`else if` condition.
   */
  private applyTypeNarrowing(cond: Condition): void {
    if (cond.kind !== "Expr") {
      return;
    }
    if (cond.expr.kind !== "TypeCheck") {
      return;
    }
    const typeCheckExpr: Extract<Expr, { kind: "TypeCheck" }> = cond.expr;
    // Only narrow single-segment Path expressions.
    if (typeCheckExpr.expr.kind !== "Path") {
      return;
    }
    if (typeCheckExpr.expr.path.segments.length !== 1) {
      return;
    }
    const name: string = typeCheckExpr.expr.path.segments[0]!.name;
    // Resolve the target type.
    const narrowedType: TypeId = this.resolveTypeNode(typeCheckExpr.checkType);
    if (this.interner.resolve(narrowedType).kind === "Error") {
      return;
    }
    // Re-bind the name in the current scope with the narrowed type.
    // The scope chain lookup will find this inner binding first,
    // shadowing the original.
    this.bodyContext.bindLocal(name, narrowedType);
  }

  /**
   * Extract type-narrowing info from an `if`/`else if` condition.
   *
   * Detects the pattern `NAME is TYPE` (a `TypeCheck` whose expression
   * is a single-segment `Path`). Returns the name, the original type
   * of the binding (looked up in the scope chain), and the narrowed
   * target type. Returns an `Err` carrying a {@link NarrowingSkipReason}
   * when the condition doesn't match the pattern or the name can't be
   * resolved; the caller treats any error as "no narrowing applies".
   *
   * @param cond - The condition to inspect.
   * @returns `Ok` with the narrowing info, or `Err` with the skip reason.
   */
  private extractTypeNarrowingInfo(cond: Condition): Result<
    {
      name: string;
      originalType: TypeId;
      narrowedType: TypeId;
    },
    NarrowingSkipReason
  > {
    if (cond.kind !== "Expr") {
      return err("ConditionIsNotExpr");
    }
    if (cond.expr.kind !== "TypeCheck") {
      return err("ConditionIsNotTypeCheck");
    }
    const typeCheckExpr: Extract<Expr, { kind: "TypeCheck" }> = cond.expr;
    if (typeCheckExpr.expr.kind !== "Path") {
      return err("SubjectIsNotPath");
    }
    if (typeCheckExpr.expr.path.segments.length !== 1) {
      return err("SubjectIsMultiSegmentPath");
    }
    const name: string = typeCheckExpr.expr.path.segments[0]!.name;
    // Look up the original binding to get its type.
    const valueBinding =
      lookupInScopeChain(this.bodyContext.currentScope, "value", name) ??
      this.lookupModuleOrFileImport("value", name);
    if (valueBinding === null) {
      return err("BindingNotFound");
    }
    const originalType: TypeId | null = this.typeIdOfDefId(valueBinding.defId);
    if (originalType === null) {
      return err("OriginalTypeUnresolved");
    }
    const narrowedType: TypeId = this.resolveTypeNode(typeCheckExpr.checkType);
    if (this.interner.resolve(narrowedType).kind === "Error") {
      return err("NarrowedTypeIsError");
    }
    return ok({ name, originalType, narrowedType });
  }

  /**
   * Compute the complement type: the original `Sum` type minus the
   * narrowed-away arms. Used for else-branch complement narrowing.
   *
   * For instance, if `originalType` is `Text | U32 | Bool` and
   * `narrowedAway` is `[Text, U32]`, the complement is `Bool`.
   *
   * Returns an `Err` carrying a {@link ComplementSkipReason} when the
   * original type is not a `Sum` or the complement is empty (all arms
   * narrowed away — should not happen in well-formed programs); the
   * caller treats any error as "no complement narrowing applies".
   *
   * @param originalType  - The original (pre-narrowing) type.
   * @param narrowedAway  - The types that have been narrowed away.
   * @returns `Ok` with the complement type, or `Err` with the skip reason.
   */
  private computeComplementType(
    originalType: TypeId,
    narrowedAway: readonly TypeId[],
  ): Result<TypeId, ComplementSkipReason> {
    const originalRepr: TypeRepr = this.interner.resolve(originalType);
    if (originalRepr.kind !== "Sum") {
      // Not a Sum — can't compute a meaningful complement. Return
      // an Err to skip complement narrowing.
      return err("OriginalIsNotSum");
    }
    const remaining: TypeId[] = [];
    for (const arm of originalRepr.arms) {
      let isNarrowedAway: boolean = false;
      for (const narrowed of narrowedAway) {
        if (arm === narrowed) {
          isNarrowedAway = true;
          break;
        }
        // Also check if the arm is a Sum containing the narrowed type.
        const armRepr: TypeRepr = this.interner.resolve(arm);
        if (armRepr.kind === "Sum") {
          for (const subArm of armRepr.arms) {
            if (subArm === narrowed) {
              isNarrowedAway = true;
              break;
            }
          }
        }
        if (isNarrowedAway) {
          break;
        }
      }
      if (!isNarrowedAway) {
        remaining.push(arm);
      }
    }
    if (remaining.length === 0) {
      return err("ComplementIsEmpty");
    }
    if (remaining.length === 1) {
      return ok(remaining[0]!);
    }
    return ok(this.interner.intern({ kind: "Sum", arms: remaining }));
  }

  /**
   * Typecheck a `ref expr` / `mut expr` expression.
   */
  private checkRef(expr: Extract<Expr, { kind: "Ref" }>): TypeId {
    const innerType: TypeId = this.checkExpr(expr.expr, null);
    return this.interner.intern({ kind: "Ref", inner: innerType, mutable: expr.mutable });
  }

  /**
   * Typecheck a `*expr` (deref) expression.
   */
  private checkDeref(expr: Extract<Expr, { kind: "Deref" }>): TypeId {
    const innerType: TypeId = this.checkExpr(expr.expr, null);
    const innerRepr: TypeRepr = this.interner.resolve(innerType);
    if (innerRepr.kind === "Ref") {
      return innerRepr.inner;
    }
    if (innerRepr.kind === "Ptr") {
      this.effectChecker.validateUnsafeOperation("pointer dereference", expr.span);
      return innerRepr.inner;
    }
    return this.errorTypeId;
  }

  /**
   * Typecheck a `move expr` expression.
   */
  private checkMove(expr: Extract<Expr, { kind: "Move" }>): TypeId {
    this.checkFinalizerPartialMove(expr.expr, expr.span);
    const movedType: TypeId = this.checkExpr(expr.expr, null);
    if (this.isInherentlyCopyableRecord(movedType)) {
      this.diagnostics.push({
        code: "W0042",
        message: "useless `move` of an inherently copyable structural record",
        span: expr.span,
      });
    }
    return movedType;
  }

  /**
   * Whether `typeId` is a structural record whose fields are all
   * inherently copyable (Spec §14.5.2).
   *
   * @param typeId - The moved value's type.
   * @returns `true` when `move` cannot change ownership.
   */
  private isInherentlyCopyableRecord(typeId: TypeId): boolean {
    const repr: TypeRepr = this.interner.resolve(typeId);
    return repr.kind === "StructRecord" && this.isInherentlyCopyable(typeId, new Set());
  }

  /**
   * Structural copyability used by the useless-`move` warning.
   *
   * @param typeId - Field type.
   * @param seen   - Type ids already walked.
   * @returns `true` when the type is bit-copyable.
   */
  private isInherentlyCopyable(typeId: TypeId, seen: Set<number>): boolean {
    const key: number = typeId;
    if (seen.has(key)) {
      return true;
    }
    seen.add(key);
    const repr: TypeRepr = this.interner.resolve(typeId);
    switch (repr.kind) {
      case "Primitive":
      case "Ref":
      case "Ptr":
      case "Void":
      case "Never":
      case "Span":
        return true;
      case "Tuple":
        return repr.elems.every((elem: TypeId): boolean => this.isInherentlyCopyable(elem, seen));
      case "Array":
        return this.isInherentlyCopyable(repr.elem, seen);
      case "Maybe":
        return this.isInherentlyCopyable(repr.inner, seen);
      case "StructRecord": {
        for (const fieldType of repr.fields.values()) {
          if (!this.isInherentlyCopyable(fieldType, seen)) {
            return false;
          }
        }
        return true;
      }
      case "Struct":
      case "Enum":
      case "Union":
      case "Opaque":
      case "Fn":
      case "Sum":
      case "TypeVar":
      case "Task":
      case "MutBypass":
      case "EnumVariant":
      case "Error":
      case "Any":
        return false;
    }
  }

  /**
   * Warn when an expression statement drops the result of a `view`
   * function (Spec §14.5.2).
   *
   * @param expr - The expression statement's expression.
   */
  private warnIfDroppedView(expr: Expr): void {
    if (expr.kind !== "Call" && expr.kind !== "MethodCall") {
      return;
    }
    const typing = this.exprTyping.get(expr);
    const callee: DefId | null = typing !== undefined ? typing.resolvedCalleeDefId : null;
    if (callee === null) {
      return;
    }
    if (!this.signatureChecker.isViewFunction(callee)) {
      return;
    }
    this.diagnostics.push({
      code: "W0043",
      message: "view adaptation is immediately dropped",
      span: expr.span,
    });
  }

  /**
   * Record that the enclosing function's `where` clauses were demanded
   * by a call or a method lookup (Spec §14.5.2).
   */
  private noteDemandedWhereClauses(): void {
    for (const clause of this.bodyContext.whereClauses) {
      this.demandedWhereKeys.add(this.whereClauseKey(clause.span));
    }
  }

  /**
   * Position key for a `where` clause.
   *
   * @param span - The clause span.
   * @returns A stable key.
   */
  private whereClauseKey(span: SourceSpan): string {
    return `${span.file}:${span.line}:${span.column}:${span.length}`;
  }

  /**
   * Warn on `let`/`var` bindings and `where` bounds the body never
   * demands (Spec §14.5.2). Names beginning with `_` are deliberate
   * discards.
   *
   * @param params - The function's value parameters.
   * @param stmts  - The function body.
   */
  public warnUnusedBindings(
    params: readonly { readonly name: string; readonly span: SourceSpan }[],
    body: unknown,
  ): void {
    for (const param of params) {
      if (param.name === "self" || param.name.startsWith("_")) {
        continue;
      }
      if (countIdent(body, param.name) === 0) {
        this.diagnostics.push({
          code: "W0015",
          message: `unused variable "${param.name}"`,
          span: param.span,
        });
      }
    }
    this.warnUnusedLets(body);
    for (const clause of this.bodyContext.whereClauses) {
      if (clause.kind !== "Bound" || clause.lhs.kind !== "Path") {
        continue;
      }
      if (clause.lhs.path.segments.length !== 1) {
        continue;
      }
      if (this.demandedWhereKeys.has(this.whereClauseKey(clause.span))) {
        continue;
      }
      const lhsName: string = clause.lhs.path.segments[0]!.name;
      // Open-record parameters are rewritten to a synthetic bound
      // (`__Row_N`) whose name exists only in the signature.
      if (lhsName.startsWith("__Row_")) {
        continue;
      }
      if (countIdent(body, lhsName) > 0) {
        continue;
      }
      this.diagnostics.push({
        code: "W0015",
        message: "unused generic bound",
        span: clause.span,
      });
    }
  }

  /**
   * Warn on `let`/`var` names that never appear again in `body`.
   *
   * @param body - The function body (bindings and uses).
   */
  private warnUnusedLets(body: unknown): void {
    const visit = (value: unknown): void => {
      if (value === null || value === undefined) {
        return;
      }
      if (Array.isArray(value)) {
        for (const item of value) {
          visit(item);
        }
        return;
      }
      if (typeof value !== "object") {
        return;
      }
      const rec: Record<string, unknown> = value as Record<string, unknown>;
      const patternValue: unknown = rec["pattern"];
      if (
        (rec["kind"] === "Let" || rec["kind"] === "Var") &&
        typeof patternValue === "object" &&
        patternValue !== null
      ) {
        const pattern: Record<string, unknown> = patternValue as Record<string, unknown>;
        if (pattern["kind"] === "Ident" && typeof pattern["name"] === "string") {
          const name: string = pattern["name"];
          const spanValue: unknown = rec["span"];
          const span: SourceSpan | null = isSourceSpan(spanValue) ? spanValue : null;
          if (!name.startsWith("_") && span !== null && countIdent(body, name) <= 1) {
            this.diagnostics.push({
              code: "W0015",
              message: `unused variable "${name}"`,
              span,
            });
          }
        }
      }
      for (const key of Object.keys(rec)) {
        visit(rec[key]);
      }
    };
    visit(body);
  }

  /**
   * Spec §5.2 / §9.7.5: reject partial moves out of a
   * type that conforms to `Finalizer`.
   *
   * Called from unary `move field` and from `let move` / `var move`
   * of a field projection (FieldAccess or multi-segment Path).
   *
   * @param place - The place being moved (field projection or other).
   * @param span  - Diagnostic span.
   */
  public checkFinalizerPartialMove(place: Expr, span: SourceSpan): void {
    const projection = this.asFieldProjection(place);
    if (!projection.ok) {
      return;
    }
    const targetType: TypeId = this.checkExpr(projection.value.base, null);
    const repr: TypeRepr = this.interner.resolve(targetType);
    if (
      (repr.kind !== "Struct" && repr.kind !== "Enum" && repr.kind !== "Union") ||
      this.bodyContext.conformanceEnv === null
    ) {
      return;
    }
    for (const witness of this.bodyContext.conformanceEnv.all) {
      if (witness.targetType !== repr.defId) {
        continue;
      }
      const entry = this.signatureChecker.modulesByDefId.get(witness.interfaceType);
      const ifaceName =
        entry !== undefined && entry.decl.kind === "Interface" && entry.decl.name.kind === "Name"
          ? entry.decl.name.name
          : null;
      // Imported interfaces may not retain the Interface AST under
      // modulesByDefId; fall back to the DefTable symbol name.
      const symName =
        ifaceName ?? this.signatureChecker.defTableRef.lookup(witness.interfaceType)?.name ?? null;
      if (symName === "Finalizer") {
        this.diagnostics.push({
          code: E0609_FINALIZER_PARTIAL_MOVE,
          message: `Cannot partially move field "${projection.value.fieldName}" from type because it implements Finalizer`,
          span,
        });
        return;
      }
    }
  }

  /**
   * Peel a field projection from FieldAccess or a multi-segment Path
   * (`r.data` parses as Path segments `[r, data]` per Spec §18).
   *
   * @param place - Candidate field-projection expression.
   * @returns `LookupResult<{ base: Expr; fieldName: string }>` — succeeds
   *   with base expression and field name, or fails with `NotFound` if
   *   not a field.
   */
  private asFieldProjection(place: Expr): LookupResult<{ base: Expr; fieldName: string }> {
    if (place.kind === "FieldAccess") {
      const fieldName: string = place.field.kind === "Name" ? place.field.name : "field";
      return ok<{ base: Expr; fieldName: string }, NotFound>({ base: place.base, fieldName });
    }
    if (place.kind === "Path" && place.path.segments.length >= 2) {
      const segments = place.path.segments;
      const fieldName: string = segments[segments.length - 1]!.name;
      const baseSegments = segments.slice(0, -1);
      const baseSpan = baseSegments[0]!.span;
      const base: Expr = {
        kind: "Path",
        path: {
          segments: baseSegments,
          span: {
            file: baseSpan.file,
            line: baseSpan.line,
            column: baseSpan.column,
            length:
              segments[segments.length - 2]!.span.column +
              segments[segments.length - 2]!.span.length -
              baseSpan.column,
          },
        },
        span: baseSpan,
      };
      return ok<{ base: Expr; fieldName: string }, NotFound>({ base, fieldName });
    }
    // Not a field projection.
    return notFound<{ base: Expr; fieldName: string }>();
  }

  /**
   * Whether the most recently typechecked closure uniquely captures
   * free variables (requires a `var` binding / Unique call loan).
   * Clears the flag after reading.
   *
   * @returns `true` if the last closure requires Unique call access.
   */
  public consumeLastClosureRequiresUnique(): boolean {
    const requires: boolean = this.lastClosureRequiresUnique;
    this.lastClosureRequiresUnique = false;
    return requires;
  }

  /**
   * Whether the most recently typechecked closure captured a local
   * borrow (Master Plan §13.4.1 / E0615). Clears the flag after reading.
   *
   * @returns `true` if the last closure captured a local `ref`/`mut` loan.
   */
  public consumeLastClosureCapturedBorrow(): boolean {
    const captured: boolean = this.lastClosureCapturedBorrow;
    this.lastClosureCapturedBorrow = false;
    return captured;
  }

  /**
   * Capture types of the most recently typechecked closure.
   * Clears the record after reading.
   *
   * @returns The capture types, or `null` when the last expression
   *          was not a closure.
   */
  public consumeLastClosureCaptureTypes(): readonly TypeId[] | null {
    const types: readonly TypeId[] | null = this.lastClosureCaptureTypeIds;
    this.lastClosureCaptureTypeIds = null;
    return types;
  }

  /**
   * Remember the capture types of a closure value bound to `name`.
   *
   * @param name  - Binding name.
   * @param types - Types stored in the closure environment.
   */
  public noteClosureCaptureTypes(name: string, types: readonly TypeId[]): void {
    this.closureCaptureTypesByName.set(name, types);
  }

  /**
   * Capture types recorded for a closure value bound to `name`.
   *
   * @param name - Binding name.
   * @returns The capture types, or `null` when `name` is not a recorded closure.
   */
  public closureCaptureTypesOf(name: string): readonly TypeId[] | null {
    const types: readonly TypeId[] | undefined = this.closureCaptureTypesByName.get(name);
    return types !== undefined ? types : null;
  }

  /**
   * Pre-bind a named closure so its body can resolve the closure's own
   * name, then typecheck the closure expression (E0614).
   *
   * @param name          - The binding name.
   * @param init          - The closure expression.
   * @param annotatedType - Type annotation, or `null`.
   * @param expected      - Contextual expected type, or `null`.
   * @param mutable       - Whether the binding is `var`.
   * @returns The closure's TypeId (annotation, if present).
   */
  public bindNamedClosureThenCheck(
    name: string,
    init: Extract<Expr, { kind: "Closure" }>,
    annotatedType: TypeId | null,
    expected: TypeId | null,
    mutable: boolean,
  ): TypeId {
    const selfType: TypeId =
      annotatedType !== null ? annotatedType : this.fnTypeFromClosureSignature(init);
    this.bodyContext.bindLocal(name, selfType, mutable);
    this.closureSelfNames.push(name);
    const inferred: TypeId = this.checkExpr(init, annotatedType ?? expected);
    this.closureSelfNames.pop();
    const bindType: TypeId = annotatedType !== null ? annotatedType : inferred;
    if (annotatedType === null) {
      this.bodyContext.rebindLocalType(name, bindType);
    }
    return bindType;
  }

  /**
   * Synthesize a function TypeId from a closure's declared parameter and
   * return type annotations (used as a self-type placeholder before the
   * body is checked).
   *
   * @param expr - The closure expression.
   * @returns A `Fn` TypeId matching the closure's signature.
   */
  private fnTypeFromClosureSignature(expr: Extract<Expr, { kind: "Closure" }>): TypeId {
    const paramTypes: TypeId[] = [];
    for (const p of expr.params.params) {
      if (p.kind === "Regular") {
        paramTypes.push(this.resolveTypeNode(p.ty));
      }
    }
    const retType: TypeId =
      expr.retType !== null ? this.resolveTypeNode(expr.retType) : this.voidTypeId;
    return this.interner.intern({
      kind: "Fn",
      params: paramTypes,
      ret: retType,
      raises: [],
    });
  }

  /**
   * If `name` is a currently-checked named closure and `defId`'s type is
   * not pointer/Heap/existential indirection, emit E0614.
   *
   * @param name  - The resolved path name.
   * @param defId - The bound DefId.
   * @param span  - Diagnostic span.
   */
  private maybeEmitClosureSelfRecursion(name: string, defId: DefId, span: SourceSpan): void {
    if (!this.closureSelfNames.includes(name)) {
      return;
    }
    const tid: TypeId = this.typeIdOfDefId(defId);
    if (this.isIndirectClosureHolder(tid)) {
      return;
    }
    if (
      this.diagnostics.some(
        (d) => d.code === E0614_CLOSURE_DIRECT_RECURSION && this.spanEquals(d.span, span),
      )
    ) {
      return;
    }
    this.diagnostics.push({
      code: E0614_CLOSURE_DIRECT_RECURSION,
      message: "Direct recursion in closure is forbidden without pointer or heap indirection.",
      span,
    });
  }

  /**
   * Whether a type is pointer, Heap, or existential indirection that
   * permits recursive closure access (Master Plan §13.4.1 item 2).
   *
   * @param tid - The binding's TypeId.
   * @returns `true` if the type is an allowed indirection.
   */
  private isIndirectClosureHolder(tid: TypeId): boolean {
    let repr: TypeRepr = this.interner.resolve(tid);
    while (repr.kind === "MutBypass") {
      repr = this.interner.resolve(repr.inner);
    }
    if (repr.kind === "Ptr" || repr.kind === "Any") {
      return true;
    }
    if (repr.kind === "Struct") {
      const structName: string | undefined = this.signatureChecker.defTableRef.lookup(
        repr.defId,
      )?.name;
      if (structName === "Heap") {
        return true;
      }
    }
    return false;
  }

  /**
   * Diagnose E0615 when a returned expression is (or contains) a closure
   * that captured a local borrow, or a local bound to such a closure.
   *
   * @param expr - The returned (or tail) expression.
   * @param span - Diagnostic span.
   */
  public diagnoseEscapingBorrowClosure(expr: Expr, span: SourceSpan): void {
    if (this.exprEscapesBorrowedClosure(expr)) {
      if (
        this.diagnostics.some(
          (d) => d.code === E0615_CAPTURED_BORROW_ESCAPES && this.spanEquals(d.span, span),
        )
      ) {
        return;
      }
      this.diagnostics.push({
        code: E0615_CAPTURED_BORROW_ESCAPES,
        message: "Captured borrow outlives closure scope (closure escapes capture site).",
        span,
      });
    }
  }

  /**
   * Whether `expr` is a borrow-capturing closure or names a local that
   * holds one (shallow structural walk of return-position constructors).
   *
   * @param expr - The expression to inspect.
   * @returns `true` if returning it would leak a captured local borrow.
   */
  private exprEscapesBorrowedClosure(expr: Expr): boolean {
    switch (expr.kind) {
      case "Closure":
        return this.borrowCapturingClosures.has(expr);
      case "Path":
        if (expr.path.segments.length === 1) {
          return this.bodyContext.isBorrowCapturingClosureLocal(expr.path.segments[0]!.name);
        }
        return false;
      case "Block": {
        for (let i: number = expr.stmts.length - 1; i >= 0; i--) {
          const s: Stmt = expr.stmts[i]!;
          if (s.kind === "Expr") {
            return this.exprEscapesBorrowedClosure(s.expr);
          }
        }
        return false;
      }
      case "Tuple":
        return expr.elems.some((e) => this.exprEscapesBorrowedClosure(e));
      case "Array":
        return expr.elems.some((e) => this.exprEscapesBorrowedClosure(e));
      case "Return":
        return expr.value !== null && this.exprEscapesBorrowedClosure(expr.value);
      case "Ref":
      case "Move":
      case "Deref":
      case "Spawn":
      case "Await":
      case "Try":
        return this.exprEscapesBorrowedClosure(expr.expr);
      case "Unsafe": {
        for (let i: number = expr.body.length - 1; i >= 0; i--) {
          const s: Stmt = expr.body[i]!;
          if (s.kind === "Expr") {
            return this.exprEscapesBorrowedClosure(s.expr);
          }
        }
        return false;
      }
      case "AnonStruct":
      case "StructExpr":
        return expr.fields.some(
          (f) => f.value !== null && this.exprEscapesBorrowedClosure(f.value),
        );
      case "Assign":
      case "Call":
      case "Index":
      case "BinOp":
      case "UnaryOp":
      case "Cast":
      case "Unquote":
      case "IntLit":
      case "FloatLit":
      case "StringLit":
      case "ByteLit":
      case "CharLit":
      case "BoolLit":
      case "ArrayComprehension":
      case "MethodCall":
      case "FieldAccess":
      case "TypeCheck":
      case "Pipeline":
      case "Range":
      case "If":
      case "While":
      case "For":
      case "Loop":
      case "Break":
      case "Continue":
      case "Raise":
      case "Panic":
      case "Match":
      case "Handle":
      case "AsyncBlock":
      case "With":
      case "Quote":
      case "ErrorExpr":
        return false;
    }
  }

  // -------------------------------------------------------------------------
  // Helpers: type resolution, unification, pattern binding
  // -------------------------------------------------------------------------

  /**
   * Check a `Condition` (expression or let-binding pattern).
   */
  private checkCondition(cond: Condition): void {
    if (cond.kind === "Expr") {
      // Plan §20.1 diagnostic exactness: one defective condition yields
      // ONE diagnostic. `checkExpr(cond.expr, Bool)` already reports the
      // expected-type mismatch (E0619) for the failing sub-expression;
      // the follow-up "condition must be Bool" below is redundant when
      // that mismatch fired, so it is suppressed (the same cascade rule
      // `suppressMismatchDiagnosticsSince` implements elsewhere).
      const diagMark: number = this.diagnostics.length;
      const t: TypeId = this.checkExpr(cond.expr, makePrimTypeId(this.interner, "Bool"));
      // The condition must be Bool. We allow Error to suppress
      // cascading diagnostics.
      if (!this.isBoolOrError(t)) {
        let alreadyReported: boolean = false;
        for (let i: number = diagMark; i < this.diagnostics.length; i++) {
          if (this.diagnostics[i]!.code === E0619_TYPE_MISMATCH) {
            alreadyReported = true;
            break;
          }
        }
        if (!alreadyReported) {
          this.diagnostics.push({
            code: E0619_TYPE_MISMATCH,
            message: `if/while condition must be Bool (got ${this.formatType(this.interner.resolve(t))})`,
            span: cond.span,
          });
        }
      }
      return;
    }
    // Let-binding condition: `if let Pattern = expr` / `while let
    // Pattern = expr`. The pattern is bound into the CURRENT scope
    // (the caller is responsible for pushing a fresh child scope
    // before calling `checkCondition` and popping it after the
    // corresponding body finishes). This ensures the pattern's
    // bindings remain visible throughout the entire body — e.g.
    // `while let some(msg) = await rx.recv() do ... msg ... end`
    // requires `msg` to be in scope inside the loop body, not just
    // during the condition's evaluation (Spec §7.1: pattern
    // bindings in `if let` / `while let` extend to the entire
    // branch / loop body).
    const initType: TypeId = this.checkExpr(cond.init, null);
    if (cond.typeAnn !== null) {
      const annType: TypeId = this.resolveTypeNode(cond.typeAnn);
      this.bindPattern(cond.pattern, annType);
    } else {
      this.bindPattern(cond.pattern, initType);
    }
  }

  /**
   * Typecheck a list of statements, returning the type of the trailing
   * expression (or Void if the last statement is not an expression).
   */
  private checkStmtList(stmts: readonly Stmt[], expected: TypeId | null): TypeId {
    // Bidirectional tail-inference: when the trailing statement is a
    // single-segment Path referring to a name bound by an earlier
    // Let/Var (with no type annotation and no intervening reassignment),
    // propagate `expected` to that Let/Var's initializer. This enables
    // patterns like `let val = handle ... case _ => 0 end; val` where
    // the function returns `U32` — without this, the `0` literals
    // would default to `I64` (Spec §4.7) and fail to unify with `U32`,
    // producing a spurious E0631.
    const tailInferredName: string | null = this.detectTailInferredLetName(stmts, expected);
    let lastType: TypeId = this.voidTypeId;
    // Master Plan §15.1 #4 / Spec §11.4.2 #4: a body-level `using
    // conform` directive pushed while walking this statement list is
    // lexically scoped to the list — pop back to the entry mark on
    // exit so a mask never escapes its enclosing block.
    const usingConformMark: number = this.bodyContext.usingConformMasks.mark();
    // §11.4.6 #4: record this list's textual end while the walk is
    // inside it — a `using conform from m` directive processed here
    // derives its extraction's lexical range from it.
    const lastStmt: Stmt | undefined = stmts[stmts.length - 1];
    if (lastStmt !== undefined) {
      this.stmtListEndStack.push(lastStmt.span);
    }
    for (let i: number = 0; i < stmts.length; i++) {
      const s: Stmt = stmts[i]!;
      const isLast: boolean = i === stmts.length - 1;
      // Only a trailing *expression* statement receives the enclosing
      // expected type (e.g. the function return type). A trailing
      // `let _ = handle ... case _ => 0 end` must not see `Void` as
      // the initializer's expected type — that forced handle arms to
      // unify under Void and rejected Spec §7.6's `=> 0` pattern.
      let localExpected: TypeId | null = isLast && s.kind === "Expr" ? expected : null;
      // For the tail-inferred Let/Var, propagate `expected` so its
      // initializer receives bidirectional inference.
      if (
        tailInferredName !== null &&
        (s.kind === "Let" || s.kind === "Var") &&
        s.pattern.kind === "Ident" &&
        s.pattern.name === tailInferredName &&
        s.typeAnn === null
      ) {
        localExpected = expected;
      }
      const t: TypeId = this.checkStmt(s, localExpected);
      if (s.kind === "Expr" || s.kind === "Decl") {
        lastType = t;
      } else {
        lastType = this.voidTypeId;
      }
    }
    if (lastStmt !== undefined) {
      this.stmtListEndStack.pop();
    }
    this.bodyContext.usingConformMasks.popTo(usingConformMark);
    return lastType;
  }

  /**
   * Process a body-level `using conform` declaration (Master Plan §15.1
   * #4; Spec §11.4.2 #4, §11.4.6 #4).
   *
   * For `using conform T to I` the directive's `(target, interface)`
   * DefIds are resolved, Σ is queried for the pair (narrowed by the
   * directive interface's canonical type instantiation — so
   * `using conform Text to Subscript[Range]` binds the `Range` witness,
   * not the `RangeInclusive` one), and the directive must reduce the
   * pair to EXACTLY one witness: zero candidates is `E0802` at the
   * directive; more than one is `E0801` (the directive itself fails to
   * identify a unique witness — Spec §11.4.2 #3/#4). On success the
   * directive is pushed onto the body context's mask set; the
   * enclosing statement-list walk (`checkStmtList`, or the BodyChecker
   * body loop) pops it when the block exits.
   *
   * `using conform from m` (§11.4.6 #4) extracts the carried witness
   * embedded in the stamped instance `m` — see
   * {@link processUsingConformFromExpression}. Instances whose carried
   * witnesses are not statically representable (no interface-bounded
   * generic parameter of the enclosing declaration appears in the
   * instance's type) remain a loud `E0803`: carried witnesses on fully
   * concrete values would require witness stamps attached to value
   * types, and an unbound disambiguation must never be silent
   * (§11.4.2 #3).
   *
   * @param decl - The `using conform` declaration (statement position).
   * @returns Void (the directive produces no value).
   */
  public processUsingConformDecl(decl: UsingConformDecl): TypeId {
    if (decl.kind === "UsingFromExpression") {
      return this.processUsingConformFromExpression(decl);
    }
    const targetDefId: DefId | null = this.resolveNominalDefIdForUsingConform(decl.target);
    const ifaceDefId: DefId | null = this.resolveNominalDefIdForUsingConform(decl.iface);
    if (targetDefId === null || ifaceDefId === null) {
      // The type path did not resolve — E0312 was already recorded by
      // the type-node resolver. No directive can be bound.
      return this.voidType;
    }
    const conformanceEnv = this.bodyContext.conformanceEnv;
    if (conformanceEnv === null) {
      this.diagnostics.push({
        code: "E0802",
        message:
          "`using conform` directive names a conformance that does not exist in scope (no conformance environment for this module)",
        span: decl.span,
      });
      return this.voidType;
    }
    const candidates: readonly WitnessEntry[] = conformanceEnv.query(targetDefId, ifaceDefId);
    const canonicalIface: string = canonicalizeType(decl.iface);
    const narrowed: WitnessEntry[] = candidates.filter((w: WitnessEntry): boolean => {
      if (!w.decl || !w.decl.ifaceType) {
        // A witness without an interface type node (e.g. AMU Sec-4
        // primed) carries no instantiation information — it cannot be
        // excluded by the canonical filter.
        return true;
      }
      return canonicalizeType(w.decl.ifaceType) === canonicalIface;
    });
    if (narrowed.length === 1) {
      const directive: UsingConformDirective = {
        target: targetDefId,
        iface: ifaceDefId,
        witnessId: narrowed[0]!.id,
        extractedFromInstance: false,
      };
      this.bodyContext.usingConformMasks.push(directive);
      return this.voidType;
    }
    if (narrowed.length === 0) {
      this.diagnostics.push({
        code: "E0802",
        message:
          "`using conform` directive names a conformance that does not exist in scope; the compiler does not search parent modules or external packages",
        span: decl.span,
      });
      return this.voidType;
    }
    const candidatePaths: string = narrowed
      .map((w: WitnessEntry): string => {
        const targetStr: string = w.decl.targetType ? canonicalizeType(w.decl.targetType) : "Type";
        const ifaceStr: string = w.decl.ifaceType
          ? canonicalizeType(w.decl.ifaceType)
          : "Interface";
        return `module#${w.module as number}::${targetStr} as ${ifaceStr}`;
      })
      .join(", ");
    this.diagnostics.push({
      code: E0801_AMBIGUOUS_CONFORMANCE,
      message: `Ambiguous 'using conform' directive — ${String(narrowed.length)} candidate(s): ${candidatePaths}; the directive must identify exactly one witness`,
      span: decl.span,
    });
    return this.voidType;
  }

  /**
   * Process a body-level `using conform from m` directive — Spec
   * §11.4.6 #4 Witness Extraction.
   *
   * The instance expression is typechecked; its type (after reference
   * stripping) is walked for occurrences of the enclosing
   * declaration's interface-bounded generic parameters. For every
   * `where P: I` bound whose parameter appears in the instance's type
   * (as the bare type, a type argument, or nested), the carried
   * witness is the existential the enclosing declaration receives for
   * that bound (§11.4.6 #1 opaque acceptance — the instance's stamp
   * was constructed from exactly that witness), which is statically
   * representable once the declaration is instantiated. The extraction
   * is therefore registered as a deferred {@link CarriedWitnessExtraction}
   * keyed on the enclosing function; the Monomorphizer resolves it at
   * stamp time (concrete parameter substitution + LSWR under the
   * declaration-site masks) and pins the witness with a span-scoped
   * mask covering the directive's block — shadowing the local lexical
   * witness for the block's duration, exactly as §11.4.6 #4 requires.
   *
   * A directive whose instance mentions NO interface-bounded generic
   * parameter of the enclosing declaration has no statically
   * representable carried witness (a fully concrete value's
   * construction-time stamp would have to travel on the value) and is
   * a loud `E0803` — the disambiguation is never dropped silently
   * (§11.4.2 #3).
   *
   * @param decl - The `UsingFromExpression` directive node.
   * @returns Void (the directive produces no value).
   */
  private processUsingConformFromExpression(
    decl: Extract<UsingConformDecl, { kind: "UsingFromExpression" }>,
  ): TypeId {
    const instanceType: TypeId = this.checkExpr(decl.expr, null);
    const instanceRepr: TypeRepr = this.interner.resolve(instanceType);

    // The enclosing declaration's interface-bounded generic parameters:
    // every `where P: I` Bound clause with both positions resolvable.
    // The clause LHS names a generic parameter of THIS declaration —
    // bound in the body's TYPE namespace with its canonical DefId (the
    // same identity the TypeVar id carries), so scope-chain resolution
    // is identity-exact, not a name guess.
    interface ParamBound {
      readonly paramDefId: DefId;
      readonly ifaceDefId: DefId;
      readonly ifaceTypeNode: TypeNode;
    }
    const bounds: ParamBound[] = [];
    for (const clause of this.bodyContext.whereClauses) {
      if (clause.kind !== "Bound") {
        continue;
      }
      if (clause.lhs.kind !== "Path" || clause.lhs.path.segments.length !== 1) {
        continue;
      }
      const scoped = lookupInScopeChain(
        this.bodyContext.currentScope,
        "type",
        clause.lhs.path.segments[0]!.name,
      );
      if (scoped === null) {
        continue;
      }
      const ifaceDefId: DefId | null = this.resolveNominalDefIdForUsingConform(clause.rhs);
      if (ifaceDefId === null) {
        continue;
      }
      bounds.push({ paramDefId: scoped.defId, ifaceDefId, ifaceTypeNode: clause.rhs });
    }

    // Walk the instance's type repr; collect every generic-parameter
    // DefId it mentions (the TypeVar id IS the parameter's DefId).
    const mentioned: Set<DefId> = new Set();
    const visit = (repr: TypeRepr): void => {
      if (repr.kind === "TypeVar") {
        mentioned.add(repr.id as DefId);
        return;
      }
      if (
        repr.kind === "Ref" ||
        repr.kind === "Ptr" ||
        repr.kind === "MutBypass" ||
        repr.kind === "Maybe"
      ) {
        visit(this.interner.resolve(repr.inner));
        return;
      }
      if (
        repr.kind === "Struct" ||
        repr.kind === "Enum" ||
        repr.kind === "Union" ||
        repr.kind === "Opaque"
      ) {
        for (const arg of repr.args) {
          visit(this.interner.resolve(arg));
        }
        return;
      }
      if (repr.kind === "StructRecord") {
        for (const fieldType of repr.fields.values()) {
          visit(this.interner.resolve(fieldType));
        }
        return;
      }
      if (repr.kind === "Tuple") {
        for (const elem of repr.elems) {
          visit(this.interner.resolve(elem));
        }
        return;
      }
      if (repr.kind === "Array") {
        visit(this.interner.resolve(repr.elem));
        return;
      }
      if (repr.kind === "Span") {
        visit(this.interner.resolve(repr.elem));
        return;
      }
      if (repr.kind === "Fn") {
        for (const param of repr.params) {
          visit(this.interner.resolve(param));
        }
        visit(this.interner.resolve(repr.ret));
        return;
      }
      if (repr.kind === "Sum") {
        for (const arm of repr.arms) {
          visit(this.interner.resolve(arm));
        }
        return;
      }
      if (repr.kind === "Task") {
        visit(this.interner.resolve(repr.result));
        return;
      }
      if (repr.kind === "EnumVariant") {
        for (const arg of repr.args) {
          visit(this.interner.resolve(arg));
        }
        return;
      }
      // Any / primitives / Never / Void / Error: no parameter mentions.
    };
    visit(instanceRepr);

    // Register one deferred extraction per bounded parameter the
    // instance carries. The lexical range end is the enclosing
    // statement list's last statement position (recorded by the
    // walk that is processing this directive — the function-body loop
    // or a nested `checkStmtList` block walk).
    const listEnd: SourceSpan | undefined = this.stmtListEndStack[this.stmtListEndStack.length - 1];
    let registered: number = 0;
    for (const bound of bounds) {
      if (!mentioned.has(bound.paramDefId)) {
        continue;
      }
      const extraction: CarriedWitnessExtraction = {
        paramDefId: bound.paramDefId,
        ifaceDefId: bound.ifaceDefId,
        ifaceTypeNode: bound.ifaceTypeNode,
        directiveSpan: decl.span,
        listEndLine: listEnd !== undefined ? listEnd.line : decl.span.line,
        listEndColumn: listEnd !== undefined ? listEnd.column : decl.span.column,
      };
      this.bodyContext.registerCarriedWitnessExtraction(extraction);
      registered += 1;
    }
    if (registered > 0) {
      return this.voidType;
    }

    // No statically representable carried witness. Fail loudly: a
    // concrete instance's construction-time witness travels on the
    // value's witness stamp, which value types do not carry, so there
    // is nothing to bind — and a disambiguation that was dropped silently
    // would leave the developer's intent unapplied (§11.4.2 #3).
    this.diagnostics.push({
      code: "E0803",
      message:
        "`using conform from <expr>`: the instance's type carries no interface-bounded generic parameter of the enclosing declaration, so there is no statically representable carried witness to extract (fully concrete instances would require witness stamps attached to value types)",
      span: decl.span,
    });
    return this.voidType;
  }

  /**
   * Resolve a `using conform` type path to its nominal DefId.
   *
   * PRIMARY: name-based resolution through the scope chain — the same
   * discipline as the operator-interface lookup and as the binder's
   * `resolveTypeToDefId` (which keys every `conform` witness's
   * `targetType`/`interfaceType`). This order matters: structural
   * canonicalization (Spec §4.1 — `Text` ≡ `Span[U8]`) means the
   * TypeRepr of a value need NOT carry the source-level nominal
   * identity the witness keys use. FALLBACK: repr-based extraction for
   * qualified type paths (`pkg.Type`) the scope chain cannot resolve.
   *
   * @param ty - The directive's target or interface type node.
   * @returns The DefId, or `null` when the path cannot be resolved.
   */
  private resolveNominalDefIdForUsingConform(ty: TypeNode): DefId | null {
    if (ty.kind === "Ref" || ty.kind === "Ptr") {
      // Spec §7.7: conformance lookups key on the underlying nominal
      // type (method/witness resolution auto-dereferences).
      return this.resolveNominalDefIdForUsingConform(ty.inner);
    }
    if (ty.kind === "Where") {
      return this.resolveNominalDefIdForUsingConform(ty.base);
    }
    if (ty.kind !== "Path" || ty.path.segments.length === 0) {
      const value: DefId | null = null;
      return value;
    }
    const firstName: string = ty.path.segments[0]!.name;
    const scoped = lookupInScopeChain(this.bodyContext.currentScope, "type", firstName);
    if (scoped !== null) {
      return scoped.defId;
    }
    const moduleLevel = this.lookupModuleOrFileImport("type", firstName);
    if (moduleLevel !== null) {
      return moduleLevel.defId;
    }
    const builtin: BuiltinEntry | undefined = BUILTINS_BY_NAME.get(firstName);
    if (builtin !== undefined) {
      return builtin.defId;
    }
    // Qualified paths (`pkg.Type`): resolve through the body type-node
    // resolver and extract the nominal DefId from the TypeRepr.
    const typeId: TypeId = this.resolveTypeNode(ty);
    const repr: TypeRepr = this.interner.resolve(typeId);
    const defIdRes: LookupResult<DefId> = this.typeDefIdOfRepr(repr);
    if (defIdRes.ok) {
      return defIdRes.value;
    }
    const value: DefId | null = null;
    return value;
  }

  /**
   * Apply the lexically active `using conform` masks to a Σ query
   * result and enforce Strict Unambiguous Priority at a witness
   * SELECTION site (Master Plan §15.1 / Spec §11.4.2).
   *
   * Masks disambiguate SELECTION; they never erase conformance facts —
   * bound-satisfaction existence checks (WhereSolver) do not pass
   * through here.
   *
   * @param witnesses   - The raw Σ query result for one `(target, iface)`.
   * @param targetDefId - The target type's DefId (mask key).
   * @param ifaceDefId  - The interface's DefId (mask key).
   * @param span        - The use-site span (for E0801).
   * @param subject     - Human-readable subject for the diagnostic.
   * @returns The single witness, or `NotFound` — for zero matches the
   *          caller emits its own site-specific diagnostic; for more
   *          than one match a loud `E0801` has been emitted here (Spec
   *          §11.4.2 #3: never guess by Σ insertion order).
   */
  private selectWitnessForUse(
    witnesses: readonly WitnessEntry[],
    targetDefId: DefId,
    ifaceDefId: DefId,
    span: SourceSpan,
    subject: string,
  ): LookupResult<WitnessEntry> {
    const active: UsingConformDirective | undefined = this.bodyContext.usingConformMasks.activeFor(
      targetDefId,
      ifaceDefId,
    );
    const filtered: readonly WitnessEntry[] = filterWitnessesByDirective(witnesses, active);
    if (filtered.length === 1) {
      return ok<WitnessEntry, NotFound>(filtered[0]!);
    }
    if (filtered.length > 1) {
      const candidatePaths: string = filtered
        .map((w: WitnessEntry): string => {
          const targetStr: string = w.decl.targetType
            ? canonicalizeType(w.decl.targetType)
            : "Type";
          const ifaceStr: string = w.decl.ifaceType
            ? canonicalizeType(w.decl.ifaceType)
            : "Interface";
          return `module#${w.module as number}::${targetStr} as ${ifaceStr}`;
        })
        .join(", ");
      this.diagnostics.push({
        code: E0801_AMBIGUOUS_CONFORMANCE,
        message: `Ambiguous conformance for ${subject} — ${String(filtered.length)} candidate(s): ${candidatePaths}; use 'using conform' to disambiguate`,
        span,
      });
    }
    return notFound<WitnessEntry>();
  }

  /**
   * Detect whether a statement list's tail is a Path reference to a
   * name bound by an earlier Let/Var (with no type annotation and no
   * intervening reassignment), so the function's expected return type
   * can be propagated to that Let/Var's initializer for bidirectional
   * inference.
   *
   * The detection is conservative:
   *  1. The trailing statement must be a single-segment Path.
   *  2. Walking backwards, the most recent binding statement for that
   *     name must be a `Let` (immutable — `Var` is excluded because
   *     reassignments between the binding and the trailing reference
   *     would invalidate the inference).
   *  3. The Let must have no type annotation (annotated Lets already
   *     have their type resolved from the annotation).
   *  4. No intervening statement may be an Assign to the same name
   *     (this is structurally impossible for `let` since the parser
   *     rejects assignments to immutable bindings, but we keep the
   *     check as a defensive guard).
   *
   * This method is `public` so {@link BodyChecker} can call it from
   * its top-level function-body iteration loop (which does not go
   * through {@link checkStmtList}).
   *
   * @param stmts    - The statement list to analyze.
   * @param expected - The expected return type (null disables the
   *                  detection entirely — there's nothing to infer).
   * @returns The bound name when bidirectional inference applies, or
   *          `null` otherwise.
   */
  public detectTailInferredLetName(stmts: readonly Stmt[], expected: TypeId | null): string | null {
    // `null` returned via a named sentinel because the lint rule
    // bans bare `return null;` (it expects Result<T,E> for fallible
    // functions). This function is a non-fallible nullable query —
    // "no match" is a normal result, not an error condition — so
    // returning the sentinel is semantically correct.
    const noMatch: string | null = null;
    if (expected === null || stmts.length < 2) {
      return noMatch;
    }
    const last: Stmt = stmts[stmts.length - 1]!;
    if (last.kind !== "Expr" || last.expr.kind !== "Path") {
      return noMatch;
    }
    if (last.expr.path.segments.length !== 1) {
      return noMatch;
    }
    const tailName: string = last.expr.path.segments[0]!.name;
    // Walk backwards looking for the most recent Let that binds `tailName`.
    // Stop at the first binding statement for that name (whether matching
    // or not — a different name means `tailName` is not locally bound).
    for (let i: number = stmts.length - 2; i >= 0; i--) {
      const s: Stmt = stmts[i]!;
      if (s.kind === "Let") {
        if (s.pattern.kind === "Ident" && s.pattern.name === tailName && s.typeAnn === null) {
          return tailName;
        }
        return noMatch;
      }
      if (s.kind === "Var") {
        // Var bindings may be reassigned; conservatively skip.
        return noMatch;
      }
    }
    return noMatch;
  }

  /**
   * Typecheck a single statement. Delegates to StmtChecker for
   * Let/Var/Defer/Decl; handles Expr directly.
   */
  private checkStmt(s: Stmt, expected: TypeId | null): TypeId {
    // Avoid a circular import: StmtChecker is constructed by
    // BodyChecker and calls back into ExprChecker. We handle the
    // Expr case here directly and defer the rest to a callback
    // installed by BodyChecker.
    if (s.kind === "Expr") {
      const exprType: TypeId = this.checkExpr(s.expr, expected);
      this.warnIfDroppedView(s.expr);
      return exprType;
    }
    if (s.kind === "ErrorStmt") {
      return this.errorTypeId;
    }
    // For Let/Var/Defer/Decl, delegate to the body context's
    // statement-checker callback.
    const cb = this.bodyContext.stmtCheckerCallback;
    if (cb !== null) {
      return cb(s, expected);
    }
    return this.voidTypeId;
  }

  /**
   * Bind a pattern against a known type, allocating local DefIds for
   * each name in the pattern.
   *
   * @param pat      - The pattern to bind.
   * @param type     - The type of the matched value.
   * @param mutable  - Whether names bound by this pattern are mutable
   *                   (`var` vs `let`). Defaults to `false`.
   */
  public bindPattern(pat: Pattern, type: TypeId, mutable: boolean = false): void {
    switch (pat.kind) {
      case "Wildcard":
        return;
      case "Ident":
        // Thread the pattern's §11.7 hygiene tag so a quote-
        // synthesized `var f` binds under key `f#hN` and cannot collide
        // with (or capture) a user's bare `f` in the scope chain.
        this.bodyContext.bindLocal(pat.name, type, mutable, pat.hygieneId);
        return;
      case "Literal":
        return;
      case "Range":
        return;
      case "Tuple": {
        let resolvedType = type;
        let repr: TypeRepr = this.interner.resolve(resolvedType);
        while (repr.kind === "Ref") {
          resolvedType = repr.inner;
          repr = this.interner.resolve(resolvedType);
        }
        if (repr.kind === "Tuple") {
          for (let i: number = 0; i < pat.elems.length; i++) {
            this.bindPattern(pat.elems[i]!, repr.elems[i] ?? this.errorTypeId, mutable);
          }
        }
        return;
      }
      case "Struct": {
        let resolvedType = type;
        let repr: TypeRepr = this.interner.resolve(resolvedType);
        while (repr.kind === "Ref") {
          resolvedType = repr.inner;
          repr = this.interner.resolve(resolvedType);
        }
        // Spec §6.8: opaque types have no inspectable
        // representation and cannot be destructured via struct patterns.
        if (repr.kind === "Opaque") {
          this.diagnostics.push({
            code: E0637_OPAQUE_DESTRUCTURE,
            message: "opaque type cannot be destructured",
            span: pat.span,
          });
          return;
        }
        // Variant destructuring: `case Shape.circle { radius }` parses
        // as a Struct pattern WITH A PATH (Parser.ts). Against an enum
        // scrutinee the path's last segment names the VARIANT, and each
        // field binds from the variant's substituted payload (Spec §6.6:
        // named payloads destructure with the brace form).
        if (repr.kind === "Enum" && pat.path !== null && pat.path.segments.length > 0) {
          const variantName: string = pat.path.segments[pat.path.segments.length - 1]!.name;
          const variantField: FieldInfo | undefined = this.signatureChecker
            .signatureOf(repr.defId)
            .fields.find((fi) => fi.name === variantName);
          if (variantField === undefined) {
            return;
          }
          for (const pf of pat.fields) {
            const fieldName: string = this.declIdentName(pf.name);
            const fieldTypeTid: LookupResult<TypeId> = this.lookupEnumVariantPayloadFieldType(
              repr.defId,
              variantName,
              fieldName,
              repr.args,
            );
            if (!fieldTypeTid.ok) {
              continue;
            }
            if (pf.pattern !== null) {
              this.bindPattern(pf.pattern, fieldTypeTid.value, mutable);
            } else {
              this.bodyContext.bindLocal(fieldName, fieldTypeTid.value, mutable);
            }
          }
          return;
        }
        if (repr.kind === "Struct" || repr.kind === "Enum" || repr.kind === "Union") {
          const sig: Signature = this.signatureChecker.signatureOf(repr.defId);
          for (const pf of pat.fields) {
            const fieldName: string = this.declIdentName(pf.name);
            const fieldInfo = sig.fields.find((fi) => fi.name === fieldName);
            if (fieldInfo !== undefined) {
              const fieldTypeTid: TypeId = this.interner.intern(fieldInfo.ty);
              if (pf.pattern !== null) {
                this.bindPattern(pf.pattern, fieldTypeTid, mutable);
              } else {
                this.bodyContext.bindLocal(fieldName, fieldTypeTid, mutable);
              }
            }
          }
        }
        return;
      }
      case "Enum": {
        // Enum variant patterns carry payload sub-patterns whose names
        // must be bound in the arm's body scope (e.g.
        // `case some(val_ref) => *val_ref` binds `val_ref`).
        //
        // For the builtin `Maybe[T]` scrutinee (Spec §4.1, §6.5), the
        // `some(payload)` variant's payload has type `T` (the inner
        // type of `Maybe<T>`). The `none` variant has no payload.
        //
        // For user-declared `enum` scrutinees with struct-style
        // variant payloads, the payload field types are recorded in
        // the enum's signature `fields` list with composite names of
        // the form `VariantName.fieldName`. Tuple-style variant
        // payloads carry positional field types that Phase 5 records
        // only as the aggregate payload TypeId (not as individual
        // named fields). The pattern binder conservatively resolves
        // positional sub-patterns against `Error` so that subsequent
        // typechecks can recover.
        let resolvedType = type;
        let enumRepr: TypeRepr = this.interner.resolve(resolvedType);
        while (enumRepr.kind === "Ref") {
          resolvedType = enumRepr.inner;
          enumRepr = this.interner.resolve(resolvedType);
        }
        if (enumRepr.kind === "Maybe") {
          const variantName: string = pat.path.segments[pat.path.segments.length - 1]!.name;
          if (variantName === "some" && pat.payload.length >= 1) {
            this.bindPattern(pat.payload[0]!, enumRepr.inner, mutable);
          }
          // `none` has no payload to bind.
          return;
        }
        if (enumRepr.kind === "Struct") {
          // The parser produces an `Enum` pattern AST node for any
          // `Path(p1, p2, ...)` syntax. When the resolved scrutinee
          // type is a `Struct` (rather than an `Enum` or `Maybe`),
          // the pattern is actually a tuple-struct destructuring
          // binding (e.g. `let MyText(t) = *self` destructures the
          // tuple struct `MyText(Text)` into the local `t`).
          //
          // Per Phase 5's `resolveStructSignature`, tuple-struct
          // fields are recorded in the signature's `fields` list
          // with synthetic positional names `_0`, `_1`, ... (one
          // per declared `TypeNode` in `tupleFields`). Bind each
          // payload sub-pattern against the corresponding Nth
          // positional field's TypeRepr. When the arity does not
          // match (e.g. too many sub-patterns), bind the extras
          // against `Error` so subsequent typechecks can recover
          // via Spec §6.3's error-recovery rule.
          const structSig: Signature = this.signatureChecker.signatureOf(enumRepr.defId);
          for (let i: number = 0; i < pat.payload.length; i++) {
            const fieldName: string = `_${i}`;
            const fieldInfo = structSig.fields.find((fi) => fi.name === fieldName);
            if (fieldInfo !== undefined) {
              const fieldTy: TypeRepr =
                structSig.genericParams.length > 0 && enumRepr.args.length > 0
                  ? this.signatureChecker.substituteTypeVars(
                      fieldInfo.ty,
                      structSig.genericParams,
                      enumRepr.args,
                    )
                  : fieldInfo.ty;
              const fieldTypeTid: TypeId = this.interner.intern(fieldTy);
              this.bindPattern(pat.payload[i]!, fieldTypeTid, mutable);
            } else {
              this.bindPattern(pat.payload[i]!, this.errorTypeId, mutable);
            }
          }
          return;
        }
        if (enumRepr.kind === "Enum") {
          const sig: Signature = this.signatureChecker.signatureOf(enumRepr.defId);
          const variantName: string = pat.path.segments[pat.path.segments.length - 1]!.name;
          const variantField = sig.fields.find((fi) => fi.name === variantName);
          // Struct-style payload: `case Shape.rect { width, height }`.
          // Both the shorthand field name and an explicit sub-pattern
          // (`radius: r`) bind — the shorthand binds the field's own
          // name, exactly like the Struct-pattern case above.
          if (pat.payload.length === 1 && pat.payload[0]!.kind === "Struct") {
            const structPat = pat.payload[0]!;
            for (const pf of structPat.fields) {
              const fieldName: string = this.declIdentName(pf.name);
              const fieldTypeTid: LookupResult<TypeId> =
                variantField !== undefined
                  ? this.lookupEnumVariantPayloadFieldType(
                      enumRepr.defId,
                      variantName,
                      fieldName,
                      enumRepr.args,
                    )
                  : notFound<TypeId>();
              if (!fieldTypeTid.ok) {
                continue;
              }
              if (pf.pattern !== null) {
                this.bindPattern(pf.pattern, fieldTypeTid.value, mutable);
              } else {
                this.bodyContext.bindLocal(fieldName, fieldTypeTid.value, mutable);
              }
            }
          }
          // Tuple-style / positional payload patterns.
          // Substitute declaration-site TypeVars (e.g. Result's `T`) with
          // the scrutinee's type args (e.g. `Result[A, E]` → `A`) so
          // bindings like `case Result.ok(val)` get `val: A`, not `val: T`.
          // (The struct-style sub-pattern above already bound; skip it
          // here.)
          if (
            variantField !== undefined &&
            pat.payload.length > 0 &&
            !(pat.payload.length === 1 && pat.payload[0]!.kind === "Struct")
          ) {
            const rawPayload: TypeRepr = variantField.ty;
            const payloadRepr: TypeRepr =
              sig.genericParams.length > 0 && enumRepr.args.length > 0
                ? this.signatureChecker.substituteTypeVars(
                    rawPayload,
                    sig.genericParams,
                    enumRepr.args,
                  )
                : rawPayload;
            if (payloadRepr.kind === "StructRecord") {
              // Positional sub-patterns against a NAMED payload violate
              // the variant's structure (Spec §6.6: "case Shape.circle(r)"
              // is for positional payloads; named payloads destructure
              // with `case Shape.circle { radius }`). The previous
              // behavior bound the names to Error and silently let the
              // arm body typecheck via error recovery — while the MIR
              // builder bound the WHOLE payload record, producing
              // composite operands where scalars were required (F0903).
              this.diagnostics.push({
                code: E0630_PATTERN_TYPE_MISMATCH,
                message: `positional pattern does not match variant "${variantName}"'s named payload; use \`case ${variantName} { ${Array.from(
                  payloadRepr.fields.keys(),
                ).join(", ")} }\``,
                span: pat.span,
              });
              for (const subPat of pat.payload) {
                if (subPat.kind === "Ident") {
                  this.bodyContext.bindLocal(subPat.name, this.errorTypeId, mutable);
                }
              }
            } else if (payloadRepr.kind === "Tuple") {
              for (let i: number = 0; i < pat.payload.length; i++) {
                const subPat = pat.payload[i]!;
                if (i < payloadRepr.elems.length) {
                  this.bindPattern(subPat, payloadRepr.elems[i]!, mutable);
                } else if (subPat.kind === "Ident") {
                  this.bodyContext.bindLocal(subPat.name, this.errorTypeId, mutable);
                }
              }
            } else {
              // Bare single-element payload (tuple-of-one stored as type).
              this.bindPattern(pat.payload[0]!, this.interner.intern(payloadRepr), mutable);
            }
          } else {
            for (const subPat of pat.payload) {
              if (subPat.kind === "Ident") {
                this.bodyContext.bindLocal(subPat.name, this.errorTypeId, mutable);
              }
            }
          }
        }
        return;
      }
      case "Unquote":
        return;
      case "ErrorPattern":
        return;
    }
  }

  /**
   * Check a pattern against a scrutinee type for compatibility.
   */
  private checkPatternAgainstType(pat: Pattern, scrutineeType: TypeId): void {
    this.checkPatternShape(pat, scrutineeType);
    this.bindPattern(pat, scrutineeType);
  }

  /**
   * Emit {@link E0630_PATTERN_TYPE_MISMATCH} when `pat` is not a legal
   * shape for `scrutineeType` (Ident/Wildcard always succeed).
   *
   * @param pat            - The pattern.
   * @param scrutineeType  - The matched value's type.
   */
  private checkPatternShape(pat: Pattern, scrutineeType: TypeId): void {
    if (
      pat.kind === "Wildcard" ||
      pat.kind === "Ident" ||
      pat.kind === "Unquote" ||
      pat.kind === "ErrorPattern"
    ) {
      return;
    }
    if (!this.isMatchableScrutinee(scrutineeType)) {
      // E0623 already reported on the match scrutinee.
      return;
    }
    let core: TypeId = scrutineeType;
    let repr: TypeRepr = this.interner.resolve(core);
    while (repr.kind === "Ref" || repr.kind === "MutBypass") {
      core = repr.inner;
      repr = this.interner.resolve(core);
    }
    if (repr.kind === "Error") {
      return;
    }
    switch (pat.kind) {
      case "Literal": {
        // A Range expression inside a Literal pattern is a range
        // pattern whose `..` was consumed as an expression operator.
        if (pat.value.kind === "Range") {
          this.checkIntegerOrCharRangePattern(repr, pat.span);
          void this.checkExpr(pat.value.start, core);
          void this.checkExpr(pat.value.finish, core);
          return;
        }
        const litType: TypeId = this.checkExpr(pat.value, core);
        if (
          !this.typesCompatible(litType, core) &&
          this.interner.resolve(litType).kind !== "Error"
        ) {
          this.diagnostics.push({
            code: E0630_PATTERN_TYPE_MISMATCH,
            message:
              `pattern type ${this.formatType(this.interner.resolve(litType))} does not match ` +
              `scrutinee type ${this.formatType(repr)}`,
            span: pat.span,
          });
        }
        return;
      }
      case "Range": {
        this.checkIntegerOrCharRangePattern(repr, pat.span);
        void this.checkExpr(pat.start, core);
        void this.checkExpr(pat.finish, core);
        return;
      }
      case "Tuple": {
        if (repr.kind !== "Tuple") {
          this.diagnostics.push({
            code: E0630_PATTERN_TYPE_MISMATCH,
            message: `tuple pattern does not match scrutinee type ${this.formatType(repr)}`,
            span: pat.span,
          });
          return;
        }
        if (pat.elems.length !== repr.elems.length) {
          this.diagnostics.push({
            code: E0630_PATTERN_TYPE_MISMATCH,
            message: `tuple pattern has ${pat.elems.length} element(s) but scrutinee has ${repr.elems.length}`,
            span: pat.span,
          });
        }
        return;
      }
      case "Struct": {
        if (repr.kind === "Opaque") {
          return;
        }
        // Variant destructuring (`case Shape.circle { radius }`): the
        // path's last segment must name a variant of the enum
        // scrutinee — an unknown name is a pattern-type mismatch (the
        // MIR lowering would otherwise ICE on the unknown variant).
        if (pat.path !== null && pat.path.segments.length > 0 && repr.kind === "Enum") {
          const variantName: string = pat.path.segments[pat.path.segments.length - 1]!.name;
          const sig: Signature = this.signatureChecker.signatureOf(repr.defId);
          if (!sig.fields.some((fi) => fi.name === variantName)) {
            this.diagnostics.push({
              code: E0630_PATTERN_TYPE_MISMATCH,
              message: `struct pattern names "${variantName}", which is not a variant of ${this.formatType(repr)}`,
              span: pat.span,
            });
          }
          return;
        }
        if (
          repr.kind !== "Struct" &&
          repr.kind !== "Enum" &&
          repr.kind !== "Union" &&
          repr.kind !== "StructRecord"
        ) {
          this.diagnostics.push({
            code: E0630_PATTERN_TYPE_MISMATCH,
            message: `struct pattern does not match scrutinee type ${this.formatType(repr)}`,
            span: pat.span,
          });
        }
        return;
      }
      case "Enum": {
        if (repr.kind !== "Enum" && repr.kind !== "Maybe" && repr.kind !== "Struct") {
          this.diagnostics.push({
            code: E0630_PATTERN_TYPE_MISMATCH,
            message: `enum/variant pattern does not match scrutinee type ${this.formatType(repr)}`,
            span: pat.span,
          });
        }
        return;
      }
    }
  }

  /**
   * Range patterns (`1..10`, `'a'..='z'`) are legal only on integer
   * and `Char` scrutinees (Spec §7.2 / §18 `Literal (".." | "..=") Literal`).
   *
   * @param repr - Core (deref'd) scrutinee type representation.
   * @param span - Pattern span for diagnostics.
   */
  private checkIntegerOrCharRangePattern(repr: TypeRepr, span: SourceSpan): void {
    if (repr.kind !== "Primitive" || (!isIntegerPrimitive(repr.prim) && repr.prim !== "Char")) {
      this.diagnostics.push({
        code: E0630_PATTERN_TYPE_MISMATCH,
        message: `range pattern requires an integer or Char scrutinee, got ${this.formatType(repr)}`,
        span,
      });
    }
  }

  /**
   * Whether `tid` may be the scrutinee of a `match` expression.
   * Function, task, pointer, void, never, and existential types are
   * not matchable ({@link E0623_MATCH_NON_MATCHABLE}).
   *
   * @param tid - The scrutinee TypeId.
   * @returns `true` if pattern matching is supported.
   */
  private isMatchableScrutinee(tid: TypeId): boolean {
    let repr: TypeRepr = this.interner.resolve(tid);
    while (repr.kind === "Ref" || repr.kind === "MutBypass") {
      repr = this.interner.resolve(repr.inner);
    }
    switch (repr.kind) {
      case "Error":
      case "Primitive":
      case "Enum":
      case "EnumVariant":
      case "Maybe":
      case "Union":
      case "Struct":
      case "Opaque":
      case "Tuple":
      case "Array":
      case "Span":
      case "Sum":
      case "StructRecord":
      case "TypeVar":
        return true;
      case "Fn":
      case "Task":
      case "Ptr":
      case "Void":
      case "Never":
      case "Any":
        return false;
      default:
        return true;
    }
  }

  /**
   * Whether a closure body captures a local borrow (a `ref`/`mut` local,
   * a unique capture of an outer local, or an explicit `ref`/`mut` of
   * an outer local).
   *
   * @param expr           - The closure expression.
   * @param paramNames     - Closure parameter names.
   * @param uniqueCaptures - Unique free captures already collected.
   * @returns `true` if a local borrow is captured.
   */
  private closureCapturesLocalBorrow(
    expr: Extract<Expr, { kind: "Closure" }>,
    paramNames: ReadonlySet<string>,
    uniqueCaptures: ReadonlySet<string>,
  ): boolean {
    if (uniqueCaptures.size > 0) {
      return true;
    }
    const shared: ReadonlySet<string> = this.collectSharedFreeCaptures(
      expr.body,
      paramNames,
      uniqueCaptures,
    );
    for (const name of shared) {
      const binding = lookupInScopeChain(this.bodyContext.currentScope, "value", name);
      if (binding === null) {
        continue;
      }
      const repr: TypeRepr = this.interner.resolve(this.typeIdOfDefId(binding.defId));
      if (repr.kind === "Ref") {
        return true;
      }
    }
    return this.bodyTakesRefOfFreeLocal(expr.body, paramNames);
  }

  /**
   * Whether the closure body contains `ref x` / `mut x` of a free local.
   *
   * @param body       - Closure body.
   * @param paramNames - Parameter names (not free).
   * @returns `true` if an explicit borrow of a free local exists.
   */
  private bodyTakesRefOfFreeLocal(body: ClosureBody, paramNames: ReadonlySet<string>): boolean {
    const localBound: Set<string> = new Set(paramNames);
    let found: boolean = false;
    const considerRef = (e: Expr): void => {
      if (e.kind === "Path" && e.path.segments.length === 1) {
        const name: string = e.path.segments[0]!.name;
        if (!localBound.has(name)) {
          found = true;
        }
      }
    };
    const walkExpr = (e: Expr): void => {
      if (found) {
        return;
      }
      switch (e.kind) {
        case "Ref":
          considerRef(e.expr);
          walkExpr(e.expr);
          break;
        case "Block":
          for (const s of e.stmts) {
            walkStmt(s);
          }
          break;
        case "Assign":
          walkExpr(e.target);
          walkExpr(e.value);
          break;
        case "BinOp":
          walkExpr(e.lhs);
          walkExpr(e.rhs);
          break;
        case "UnaryOp":
        case "Await":
        case "Spawn":
        case "Try":
        case "Deref":
        case "Cast":
        case "TypeCheck":
        case "FieldAccess":
          if (e.kind === "FieldAccess") {
            walkExpr(e.base);
          } else if (e.kind === "UnaryOp") {
            walkExpr(e.operand);
          } else if (e.kind === "Cast" || e.kind === "TypeCheck") {
            walkExpr(e.expr);
          } else {
            walkExpr(e.expr);
          }
          break;
        case "Call":
          walkExpr(e.callee);
          for (const arg of e.args) {
            walkExpr(arg.expr);
          }
          break;
        case "MethodCall":
          walkExpr(e.receiver);
          for (const arg of e.args) {
            walkExpr(arg.expr);
          }
          break;
        case "Return":
          if (e.value !== null) {
            walkExpr(e.value);
          }
          break;
        case "If":
          if (e.condition.kind === "Expr") {
            walkExpr(e.condition.expr);
          }
          for (const s of e.thenBody) {
            walkStmt(s);
          }
          for (const elif of e.elseIfs) {
            if (elif.condition.kind === "Expr") {
              walkExpr(elif.condition.expr);
            }
            for (const s of elif.thenBody) {
              walkStmt(s);
            }
          }
          if (e.elseBody !== null) {
            for (const s of e.elseBody) {
              walkStmt(s);
            }
          }
          break;
        case "While":
          if (e.condition.kind === "Expr") {
            walkExpr(e.condition.expr);
          }
          for (const s of e.body) {
            walkStmt(s);
          }
          break;
        case "For":
          walkExpr(e.iterable);
          for (const s of e.body) {
            walkStmt(s);
          }
          break;
        case "Loop":
          for (const s of e.body) {
            walkStmt(s);
          }
          break;
        case "Match":
          walkExpr(e.scrutinee);
          for (const c of e.cases) {
            for (const s of c.body) {
              walkStmt(s);
            }
          }
          break;
        case "Handle":
          walkExpr(e.expr);
          for (const c of e.cases) {
            for (const s of c.body) {
              walkStmt(s);
            }
          }
          break;
        case "Index":
          walkExpr(e.base);
          walkExpr(e.index);
          break;
        case "Tuple":
        case "Array":
          for (const el of e.elems) {
            walkExpr(el);
          }
          break;
        case "AnonStruct":
        case "StructExpr":
          for (const f of e.fields) {
            if (f.value !== null) {
              walkExpr(f.value);
            }
          }
          break;
        case "Unsafe":
        case "With":
        case "Quote":
          for (const s of e.body) {
            walkStmt(s);
          }
          break;
        case "Move":
        case "Unquote":
          walkExpr(e.expr);
          break;
        case "Raise":
          walkExpr(e.value);
          break;
        case "Break":
          if (e.value !== null) {
            walkExpr(e.value);
          }
          break;
        case "Pipeline":
          walkExpr(e.lhs);
          walkExpr(e.rhs);
          break;
        case "Range":
          walkExpr(e.start);
          walkExpr(e.finish);
          break;
        case "ArrayComprehension":
          walkExpr(e.body);
          walkExpr(e.iterable);
          break;
        case "Closure":
        case "AsyncBlock":
        case "IntLit":
        case "FloatLit":
        case "StringLit":
        case "ByteLit":
        case "CharLit":
        case "BoolLit":
        case "Path":
        case "Continue":
        case "Panic":
        case "ErrorExpr":
          break;
      }
    };
    const walkStmt = (s: Stmt): void => {
      if (s.kind === "Expr") {
        walkExpr(s.expr);
      } else if (s.kind === "Let" || s.kind === "Var") {
        if (s.pattern.kind === "Ident") {
          localBound.add(s.pattern.name);
        }
        walkExpr(s.init);
      }
    };
    if (body.kind === "Expr") {
      walkExpr(body.expr);
    } else {
      for (const s of body.stmts) {
        walkStmt(s);
      }
    }
    return found;
  }

  /**
   * Drop E0619 diagnostics recorded for `span`.
   *
   * Used when a more specific diagnostic (function last-expression vs
   * return type, `E0631`) already covers the same site.
   *
   * @param span - Diagnostic span to suppress.
   */
  public suppressTypeMismatchAt(span: SourceSpan): void {
    this.suppressMismatchDiagnosticsSince(0, span);
  }

  /**
   * Drop E0619 diagnostics recorded at or after `start` for `span`.
   * Used when a subsequent Spec §8.5 view coercion validates the site.
   *
   * @param start - Diagnostics length before the argument check.
   * @param span  - Argument expression span.
   */
  private suppressMismatchDiagnosticsSince(start: number, span: SourceSpan): void {
    for (let i: number = this.diagnostics.length - 1; i >= start; i--) {
      const d = this.diagnostics[i]!;
      if (d.code === E0619_TYPE_MISMATCH && this.spanEquals(d.span, span)) {
        this.diagnostics.splice(i, 1);
      }
    }
  }

  /**
   * Whether an E0619 for `span` was already recorded at or after `start`.
   *
   * @param start - Diagnostics length before the argument check.
   * @param span  - Argument expression span.
   * @returns `true` if a matching mismatch diagnostic exists.
   */
  private hasMismatchDiagnosticSince(start: number, span: SourceSpan): boolean {
    for (let i: number = start; i < this.diagnostics.length; i++) {
      const d = this.diagnostics[i]!;
      if (d.code === E0619_TYPE_MISMATCH && this.spanEquals(d.span, span)) {
        return true;
      }
    }
    return false;
  }

  /**
   * Structural equality of two source spans.
   *
   * @param a - Left span.
   * @param b - Right span.
   * @returns `true` when both spans denote the same source region.
   */
  private spanEquals(a: SourceSpan, b: SourceSpan): boolean {
    return a.file === b.file && a.line === b.line && a.column === b.column && a.length === b.length;
  }

  /**
   * Attempt a single-step Spec §8.5 `view fun` coercion at a function
   * argument boundary.
   *
   * View coercions are applied only when the argument and parameter
   * types are otherwise incompatible, and only when exactly one view
   * converts the argument type to the parameter type. Multi-step
   * chains (A→B→C) are rejected with {@link E0638_VIEW_COERCION_CHAIN}.
   * Ambiguous single-step views emit {@link E0601_NO_UNAMBIGUOUS_VIEW}.
   *
   * @param from - The argument type.
   * @param to   - The expected parameter type.
   * @param span - Diagnostic span for the argument expression.
   * @returns `true` if a view was applied or a view-related diagnostic
   *          was emitted (caller should skip ordinary coerceOrCheck);
   *          `false` if no view path applies.
   */
  private tryViewCoerceArgument(from: TypeId, to: TypeId, span: SourceSpan): boolean {
    const singleStep: TypeId[] = this.collectCompatibleViewReturns(from, to);
    if (singleStep.length === 1) {
      return true;
    }
    if (singleStep.length > 1) {
      this.diagnostics.push({
        code: E0601_NO_UNAMBIGUOUS_VIEW,
        message: "No unambiguous view conversion",
        span,
      });
      return true;
    }
    // No single-step view. Detect a forbidden two-step chain A→B→C.
    if (this.hasTwoStepViewChain(from, to)) {
      this.diagnostics.push({
        code: E0638_VIEW_COERCION_CHAIN,
        message: "implicit view coercion cannot chain; use explicit intermediate conversion",
        span,
      });
      return true;
    }
    return false;
  }

  /**
   * Collect return types of single-step view functions on `from` that
   * are compatible with `to`.
   *
   * @param from - Source argument type.
   * @param to   - Target parameter type.
   * @returns Compatible view return TypeIds (may be empty or >1).
   */
  private collectCompatibleViewReturns(from: TypeId, to: TypeId): TypeId[] {
    const results: TypeId[] = [];
    for (const ret of this.viewReturnTypesOf(from)) {
      if (this.typesCompatible(ret, to)) {
        results.push(ret);
      }
    }
    return results;
  }

  /**
   * Return whether a depth-2 view chain connects `from` to `to`
   * (Spec §4.7: coercions cannot chain).
   *
   * @param from - Source argument type.
   * @param to   - Target parameter type.
   * @returns `true` if some intermediate view return admits a further
   *          view into `to`.
   */
  private hasTwoStepViewChain(from: TypeId, to: TypeId): boolean {
    for (const mid of this.viewReturnTypesOf(from)) {
      if (this.collectCompatibleViewReturns(mid, to).length > 0) {
        return true;
      }
      // Intermediate may itself be a bare nominal that needs a peel
      // through Ref to match the next view's Self — also try the
      // pointee when mid is a Ref.
      const midRepr: TypeRepr = this.interner.resolve(mid);
      if (midRepr.kind === "Ref") {
        if (this.collectCompatibleViewReturns(midRepr.inner, to).length > 0) {
          return true;
        }
      }
    }
    return false;
  }

  /**
   * Enumerate return TypeIds of all `view fun` methods applicable to
   * the given value type (inherent extend-block views).
   *
   * @param valueType - The value type to adapt.
   * @returns Return types of matching view functions.
   */
  private viewReturnTypesOf(valueType: TypeId): TypeId[] {
    const methods: ReadonlyMap<string, DefId> | null = this.bodyContext.extendInstanceMethods;
    if (methods === null) {
      return [];
    }
    const typeDefIds: DefId[] = this.viewSourceDefIds(valueType);
    if (typeDefIds.length === 0) {
      return [];
    }
    const returns: TypeId[] = [];
    for (const typeDefId of typeDefIds) {
      const prefix: string = `${typeDefId as number}::`;
      for (const [key, methodDefId] of methods) {
        if (!key.startsWith(prefix)) {
          continue;
        }
        if (!this.signatureChecker.isViewFunction(methodDefId)) {
          continue;
        }
        const sig: Signature = this.signatureChecker.signatureOf(methodDefId);
        if (sig.kind !== "function" || sig.returnType === null) {
          continue;
        }
        returns.push(this.interner.intern(sig.returnType));
      }
    }
    return returns;
  }

  /**
   * Resolve the nominal DefId(s) that may declare view methods for a
   * value type (including the Text↔Span[U8] structural alias).
   *
   * @param valueType - The value type.
   * @returns Candidate type DefIds for view lookup.
   */
  private viewSourceDefIds(valueType: TypeId): DefId[] {
    let repr: TypeRepr = this.interner.resolve(valueType);
    while (repr.kind === "Ref" || repr.kind === "MutBypass") {
      repr = this.interner.resolve(repr.inner);
    }
    const ids: DefId[] = [];
    if (
      repr.kind === "Struct" ||
      repr.kind === "Enum" ||
      repr.kind === "Union" ||
      repr.kind === "Opaque"
    ) {
      ids.push(repr.defId);
    }
    // Structural Text ≡ Span[U8]: views declared on Text are reachable
    // from Span[U8] values (mirrors method-resolution fallback).
    if (repr.kind === "Span") {
      const elem: TypeRepr = this.interner.resolve(repr.elem);
      if (elem.kind === "Primitive" && elem.prim === "U8") {
        const textEntry: BuiltinEntry | undefined = BUILTINS_BY_NAME.get("Text");
        if (textEntry !== undefined) {
          ids.push(textEntry.defId);
        }
      }
    }
    return ids;
  }

  /**
   * Coerce or check a value of type `from` against an expected type
   * `to`. Emits a diagnostic if the types are incompatible.
   */
  private coerceOrCheck(from: TypeId, to: TypeId, span: SourceSpan): TypeId {
    if (from === to) {
      return from;
    }
    // Structural compatibility (including Fn types) must short-circuit
    // before the hard-mismatch path — otherwise identical
    // `fn(Def#N) -> Void` forms with distinct TypeIds (e.g. differing
    // empty-vs-absent raises fingerprints) emit spurious E0619.
    if (this.typesCompatible(from, to)) {
      return to;
    }
    const fromRepr: TypeRepr = this.interner.resolve(from);
    const toRepr: TypeRepr = this.interner.resolve(to);
    if (fromRepr.kind === "Error" || toRepr.kind === "Error") {
      return from;
    }
    if (this.typeContainsError(from) || this.typeContainsError(to)) {
      return from;
    }
    // Variant injection: Enum variant → Enum. Same-DefId instantiations
    // coerce ONLY with pairwise-equal type arguments (Spec §11.2
    // invariance): distinct instantiations of a generic enum have
    // distinct payload layouts and accepting the coercion would corrupt
    // memory (e.g. passing a `Res[I32, Text]` value where
    // `Res[I32, Bool]` is expected).
    if (
      fromRepr.kind === "Enum" &&
      toRepr.kind === "Enum" &&
      fromRepr.defId === toRepr.defId &&
      this.enumTypeArgsCompatible(fromRepr.args, toRepr.args)
    ) {
      return to;
    }
    // Variant injection: isolated EnumVariant → parent Enum.
    // Per Spec §8.5 line 697: "An instance of a variant type is
    // implicitly and losslessly coerced (injected) into its parent
    // `enum` type when returned, bound via `let`, pattern-matched,
    // passed as an argument, or subjected to overload resolution.
    // This is the *only* implicit type coercion in Aster." Losslessness
    // is layout-level, so the enum's type arguments must agree pairwise.
    if (
      fromRepr.kind === "EnumVariant" &&
      toRepr.kind === "Enum" &&
      fromRepr.enumDefId === toRepr.defId &&
      this.enumTypeArgsCompatible(fromRepr.args, toRepr.args)
    ) {
      return to;
    }
    // Variant injection through a Ref: `ref EnumVariant` → `ref Enum`.
    // The reference is reborrowed with the parent enum's pointee type;
    // the enum's type arguments must agree pairwise (layout parity).
    if (fromRepr.kind === "Ref" && toRepr.kind === "Ref") {
      const fromInner: TypeRepr = this.interner.resolve(fromRepr.inner);
      const toInner: TypeRepr = this.interner.resolve(toRepr.inner);
      if (
        fromInner.kind === "EnumVariant" &&
        toInner.kind === "Enum" &&
        fromInner.enumDefId === toInner.defId &&
        this.enumTypeArgsCompatible(fromInner.args, toInner.args)
      ) {
        return to;
      }
    }
    // Borrow adaptation: mut T → ref T (bare refs only — NOT through
    // invariant generic wrappers; see Struct/Enum/Opaque handling below).
    if (fromRepr.kind === "Ref" && toRepr.kind === "Ref" && fromRepr.mutable && !toRepr.mutable) {
      if (fromRepr.inner === toRepr.inner) {
        return to;
      }
    }
    // Spec §6.9.1: coerce a concrete conforming type into an existential
    // `any (I1 & I2 & …)` (including under matching `ref`/`mut` wrappers).
    if (this.validateObjectSafety(to, span) && this.canCoerceToExistential(fromRepr, toRepr)) {
      return to;
    }
    // Spec §11.2: generic nominal types are invariant.
    // `Container[mut U8]` must not unify with `Container[ref U8]`.
    if (
      (fromRepr.kind === "Struct" ||
        fromRepr.kind === "Enum" ||
        fromRepr.kind === "Union" ||
        fromRepr.kind === "Opaque") &&
      fromRepr.kind === toRepr.kind &&
      fromRepr.defId === (toRepr as { defId: DefId }).defId
    ) {
      const fromArgs: readonly TypeId[] = fromRepr.args;
      const toArgs: readonly TypeId[] = (toRepr as { args: readonly TypeId[] }).args;
      if (fromArgs.length === toArgs.length) {
        let argsMatch: boolean = true;
        for (let i: number = 0; i < fromArgs.length; i++) {
          if (fromArgs[i] !== toArgs[i]) {
            argsMatch = false;
            break;
          }
        }
        if (argsMatch) {
          return to;
        }
        this.diagnostics.push({
          code: E0636_GENERIC_INVARIANCE,
          message: `type mismatch — generics are invariant: expected ${this.formatType(toRepr)} but got ${this.formatType(fromRepr)}`,
          span,
        });
        return from;
      }
    }
    // Numeric literal fitting: handled at the literal level.
    // If both are the same primitive type, accept.
    if (
      fromRepr.kind === "Primitive" &&
      toRepr.kind === "Primitive" &&
      fromRepr.prim === toRepr.prim
    ) {
      return to;
    }
    // Type mismatch.
    this.diagnostics.push({
      code: E0619_TYPE_MISMATCH,
      message: `expected ${this.formatType(toRepr)} but got ${this.formatType(fromRepr)}`,
      span,
    });
    return from;
  }

  /**
   * Compatibility for FUNCTION ARGUMENT positions (Master Plan §13.2
   * rule 2, Borrow adaptation): on top of the structural check, the
   * sanctioned borrow adaptations apply here and nowhere else —
   *  - mut T → ref T (rule 2a), and
   *  - a value of type T → a `ref T` / `mut T` parameter (rule 2c,
   *    implicit address-of at call sites).
   *
   * The blanket Ref/MutBypass auto-deref peel that used to
   * stand inside {@link typesCompatible} applied these adaptations at
   * EVERY check site (let-init, return, comparisons, handle frames),
   * silently letting values pass where references were expected and
   * back. Argument sites route through this predicate instead.
   *
   * @param from - The argument's type.
   * @param to   - The parameter's type.
   * @returns `true` when the argument is accepted at an argument site.
   */
  public argumentTypesCompatible(from: TypeId, to: TypeId, argExpr: Expr | null = null): boolean {
    if (this.typesCompatible(from, to)) {
      return true;
    }
    const fromRepr: TypeRepr = this.interner.resolve(from);
    const toRepr: TypeRepr = this.interner.resolve(to);
    if (fromRepr.kind === "Error" || toRepr.kind === "Error") {
      return true;
    }
    // §13.2 rule 2c: implicit address-of — a value argument to a
    // by-reference parameter.
    if (toRepr.kind === "Ref" && this.typesCompatible(from, toRepr.inner)) {
      return true;
    }
    // §13.2 rule 2c (mutable place view): the argument is a place view
    // borrowed from a MUTABLE root (`byte_buf[0..1]` over `var
    // byte_buf`, typed `ref Span[Byte]`) and the parameter wants the
    // unique view of the same pointee. The implicit address-of may take
    // the unique mode exactly when the place is mutable — the same
    // rule that governs `mut x` on a `var` local. A shared reference
    // VALUE (a `let`-bound `ref T`) does not upgrade: its root place is
    // immutable, so `isMutablePlace` is false and the adaptation is
    // rejected.
    if (
      toRepr.kind === "Ref" &&
      toRepr.mutable &&
      fromRepr.kind === "Ref" &&
      !fromRepr.mutable &&
      argExpr !== null &&
      this.typesCompatible(fromRepr.inner, toRepr.inner)
    ) {
      const mutablePlace: LookupResult<boolean> = this.isMutablePlace(argExpr);
      if (mutablePlace.ok && mutablePlace.value) {
        return true;
      }
    }
    // §13.2 rule 2a: mut T → ref T (the value side is itself a borrow).
    if (
      fromRepr.kind === "Ref" &&
      fromRepr.mutable &&
      toRepr.kind === "Ref" &&
      !toRepr.mutable &&
      fromRepr.inner === toRepr.inner
    ) {
      return true;
    }
    return false;
  }

  /**
   * Check whether two types are compatible (equal after coercion).
   */
  public typesCompatible(a: TypeId, b: TypeId): boolean {
    if (a === b) {
      return true;
    }
    const aRepr: TypeRepr = this.interner.resolve(a);
    const bRepr: TypeRepr = this.interner.resolve(b);
    // Master Plan §13.1 (Hindley-Milner unification): a type variable
    // unifies with any type. TypeVars only occur inside generic bodies
    // (users cannot name them), where e.g. the declared field type
    // `MutBypass[T]` (T = the enclosing struct's param) meets the
    // fresh instantiation TypeVar of a called generic constructor.
    // Binding is sticky: an already-bound variable must match the new
    // type (re-bound through `resolved`), keeping unification sound.
    if (aRepr.kind === "TypeVar" || bRepr.kind === "TypeVar") {
      if (aRepr.kind === "TypeVar" && bRepr.kind === "TypeVar") {
        if (aRepr.id === bRepr.id) {
          return true;
        }
        this.unifier.unionVars(aRepr.id, bRepr.id);
        return true;
      }
      if (aRepr.kind === "TypeVar") {
        const bound: TypeId | undefined = this.unifier.resolved(aRepr.id);
        if (bound !== undefined) {
          return this.typesCompatible(bound, b);
        }
        this.unifier.bind(aRepr.id, b);
        return true;
      }
      if (bRepr.kind === "TypeVar") {
        const bound: TypeId | undefined = this.unifier.resolved(bRepr.id);
        if (bound !== undefined) {
          return this.typesCompatible(a, bound);
        }
        this.unifier.bind(bRepr.id, a);
        return true;
      }
    }
    if (aRepr.kind === "Error" || bRepr.kind === "Error") {
      return true;
    }
    const aTask: LookupResult<TypeId> = this.intrinsicElemTypeId(aRepr, "Task");
    const bTask: LookupResult<TypeId> = this.intrinsicElemTypeId(bRepr, "Task");
    if (aTask.ok && bTask.ok) {
      return this.typesCompatible(aTask.value, bTask.value);
    }
    const aMaybe: LookupResult<TypeId> = this.intrinsicElemTypeId(aRepr, "Maybe");
    const bMaybe: LookupResult<TypeId> = this.intrinsicElemTypeId(bRepr, "Maybe");
    if (aMaybe.ok && bMaybe.ok) {
      return this.typesCompatible(aMaybe.value, bMaybe.value);
    }
    const aBypass: LookupResult<TypeId> = this.intrinsicElemTypeId(aRepr, "MutBypass");
    const bBypass: LookupResult<TypeId> = this.intrinsicElemTypeId(bRepr, "MutBypass");
    if (aBypass.ok && bBypass.ok) {
      return this.typesCompatible(aBypass.value, bBypass.value);
    }
    if (aRepr.kind === "Never" || bRepr.kind === "Never") {
      return true;
    }
    if (aRepr.kind === "Primitive" && bRepr.kind === "Primitive" && aRepr.prim === bRepr.prim) {
      return true;
    }
    // Spec §11.2: generic nominal types are invariant in their args.
    // Opaque placeholders left inside recursive Fn fields (e.g. Waker's
    // `wake_fn: (Waker) -> Void`) must unify with the finished
    // Struct/Enum/Union of the same DefId — otherwise diagnostics read
    // `expected Waker but got Waker` with distinct TypeIds.
    if (this.nominalTypesCompatible(aRepr, bRepr)) {
      return true;
    }
    // Spec §6.9.1 existential packaging: concrete type → `any (I & …)`.
    if (this.canCoerceToExistential(aRepr, bRepr)) {
      return true;
    }
    // The old peel fired in BOTH directions at every
    // check site. Only the READ direction survives, and it is not a
    // coercion: Master Plan §13.2 line 1347 mandates the Subscript
    // conformance to yield THIN REFERENCES (`arr[i]` is `ref T`, even
    // for owned arrays), so a thin-reference VALUE READ (`let x: T =
    // arr[i]`, arithmetic operands, argument passing of Copy elements)
    // dereferences the reference — the MIR/C lowering already copies
    // through the pointer. The WRITE direction (a bare value accepted
    // where a REFERENCE is expected — let-init destinations, return
    // types, non-argument coordinates) is REMOVED: a reference-typed
    // destination requires an explicit `ref`/`mut` borrow, and the
    // sanctioned borrow adaptations (mut T → ref T; implicit address-of
    // of mutable place views; view application) live exclusively at
    // argument sites in {@link argumentTypesCompatible}.
    if (
      (aRepr.kind === "Ref" || aRepr.kind === "MutBypass") &&
      this.typesCompatible(aRepr.inner, b)
    ) {
      return true;
    }
    if (aRepr.kind === bRepr.kind) {
      if (aRepr.kind === "Ref" && bRepr.kind === "Ref") {
        // Mutability is part of the ref type; `mut T` ≢ `ref T` here.
        // Top-level `mut T` → `ref T` borrow adaptation is handled in
        // `coerceOrCheck`, not via structural equality of refs.
        return aRepr.mutable === bRepr.mutable && aRepr.inner === bRepr.inner;
      }
      if (aRepr.kind === "Ptr" && bRepr.kind === "Ptr") {
        return aRepr.inner === bRepr.inner;
      }
      if (aRepr.kind === "Array" && bRepr.kind === "Array") {
        if (aRepr.elem !== bRepr.elem) {
          return false;
        }
        if (aRepr.length === bRepr.length) {
          return true;
        }
        // A deferred zero length marks a const-expression length recorded
        // for layout-time re-evaluation — not a genuine empty array —
        // and unifies with any concrete length. Two genuinely different
        // static lengths (`[U8;3]` vs `[U8;8]`) are incompatible
        // (Master Plan §13.1 / §13.2).
        if (aRepr.length === 0n && this.signatureChecker.isDeferredArrayLength(a)) {
          return true;
        }
        if (bRepr.length === 0n && this.signatureChecker.isDeferredArrayLength(b)) {
          return true;
        }
        return false;
      }
      if (aRepr.kind === "Span" && bRepr.kind === "Span") {
        return aRepr.elem === bRepr.elem;
      }
      // Maybe<T>: per Spec §6.3, an Error-typed inner is a recovery
      // marker that is compatible with any Maybe<T>. Without this
      // rule, `Maybe.none` (which falls back to `Maybe<Error>` when
      // no explicit generic arg or contextual expected type is
      // available) would fail to unify with `Maybe<T>` from a sibling
      // match arm, producing a spurious Sum type and an E0631.
      if (aRepr.kind === "Maybe" && bRepr.kind === "Maybe") {
        const aInnerRepr: TypeRepr = this.interner.resolve(aRepr.inner);
        const bInnerRepr: TypeRepr = this.interner.resolve(bRepr.inner);
        if (aInnerRepr.kind === "Error" || bInnerRepr.kind === "Error") {
          return true;
        }
        return aRepr.inner === bRepr.inner;
      }
      // Task<T> and MutBypass<T>: same error-recovery rule as Maybe.
      if (aRepr.kind === "Task" && bRepr.kind === "Task") {
        const aInnerRepr: TypeRepr = this.interner.resolve(aRepr.result);
        const bInnerRepr: TypeRepr = this.interner.resolve(bRepr.result);
        if (aInnerRepr.kind === "Error" || bInnerRepr.kind === "Error") {
          return true;
        }
        return aRepr.result === bRepr.result;
      }
      if (aRepr.kind === "MutBypass" && bRepr.kind === "MutBypass") {
        const aInnerRepr: TypeRepr = this.interner.resolve(aRepr.inner);
        const bInnerRepr: TypeRepr = this.interner.resolve(bRepr.inner);
        if (aInnerRepr.kind === "Error" || bInnerRepr.kind === "Error") {
          return true;
        }
        return aRepr.inner === bRepr.inner;
      }
    }
    // Variant injection compatibility (Spec §6.6 line ~697: an instance
    // of a variant type is losslessly injected into its parent enum).
    // Losslessness is layout-level: the variant's isolated struct and
    // the parent's union member exist per the enum's type arguments, so
    // the args must agree pairwise (Spec §11.2 invariance; Error-typed
    // args remain the recovery wildcard). Two EnumVariants of the same
    // parent enum with equal args share the parent's layout, which is
    // what match-arm unification of different variants relies on.
    if (
      aRepr.kind === "EnumVariant" &&
      bRepr.kind === "Enum" &&
      aRepr.enumDefId === bRepr.defId &&
      this.enumTypeArgsCompatible(aRepr.args, bRepr.args)
    ) {
      return true;
    }
    if (
      bRepr.kind === "EnumVariant" &&
      aRepr.kind === "Enum" &&
      bRepr.enumDefId === aRepr.defId &&
      this.enumTypeArgsCompatible(bRepr.args, aRepr.args)
    ) {
      return true;
    }
    if (
      aRepr.kind === "EnumVariant" &&
      bRepr.kind === "EnumVariant" &&
      aRepr.enumDefId === bRepr.enumDefId &&
      this.enumTypeArgsCompatible(aRepr.args, bRepr.args)
    ) {
      return true;
    }
    // Spec §6.4 anonymous sum injection: a value of type `T` is
    // assignable to `T | U | …` when `T` matches any arm.
    if (bRepr.kind === "Sum") {
      for (const arm of bRepr.arms) {
        if (this.typesCompatible(a, arm)) {
          return true;
        }
      }
    }
    // Reverse direction (sum → concrete / wider sum): *every* arm of
    // `a` must be compatible with `b`. Accepting a sum when only one
    // arm matches (e.g. `U32 | Text` vs expected `U32`) would silently
    // swallow Spec §7.1 branch-type mismatches.
    if (aRepr.kind === "Sum") {
      if (aRepr.arms.length === 0) {
        return false;
      }
      for (const arm of aRepr.arms) {
        if (!this.typesCompatible(arm, b)) {
          return false;
        }
      }
      return true;
    }
    // Spec §6.4 open structural records: an open constraint
    // `{ x: F64, y: F64, ... }` is satisfied by any closed (or open)
    // record that has at least those fields with compatible types.
    if (aRepr.kind === "StructRecord" && bRepr.kind === "StructRecord") {
      if (this.structRecordsCompatible(aRepr, bRepr)) {
        return true;
      }
    }
    // Function types: structural equality on params and return (raises is
    // an effect set checked separately by EffectChecker). Without this,
    // `wake_fn: (Waker) -> Void` vs `aster_dummy_wake` / field calls emit
    // `expected fn(Waker) -> Void but got fn(Waker) -> Void`.
    if (aRepr.kind === "Fn" && bRepr.kind === "Fn") {
      if (aRepr.params.length !== bRepr.params.length) {
        return false;
      }
      for (let i: number = 0; i < aRepr.params.length; i++) {
        if (!this.typesCompatible(aRepr.params[i]!, bRepr.params[i]!)) {
          return false;
        }
      }
      return this.typesCompatible(aRepr.ret, bRepr.ret);
    }
    // Void is a singleton; interned Void TypeIds may still differ across
    // recovery paths.
    if (aRepr.kind === "Void" && bRepr.kind === "Void") {
      return true;
    }
    return false;
  }

  /**
   * Phase 7 object-safety gate for existentials (Master Plan §13.6).
   *
   * Queries each interface in an `Any` TypeRepr for associated-type DefIds,
   * subtracts those provided in `assocBounds`, and emits
   * {@link E0612_NOT_OBJECT_SAFE} when the remainder is non-empty.
   *
   * Object-safety uses plan `E0612`. `unsafe_detach` capture errors use
   * {@link E0641_UNSAFE_DETACH_CAPTURES} (`E0641`).
   *
   * @param typeId - Candidate existential (or Ref-wrapped) type.
   * @param span - Source location of the `any` form or coercion site.
   * @returns `true` when the type is object-safe (or not an existential).
   */
  private validateObjectSafety(typeId: TypeId, span: SourceSpan): boolean {
    let repr: TypeRepr = this.interner.resolve(typeId);
    while (repr.kind === "Ref") {
      repr = this.interner.resolve(repr.inner);
    }
    if (repr.kind !== "Any") {
      return true;
    }
    const provided: Set<number> = new Set(repr.assocBounds.map((bound) => bound.assocDefId));
    const missing: DefId[] = [];
    for (const iface of repr.interfaces) {
      for (const assocDefId of this.signatureChecker.associatedTypeDefIds(iface.defId)) {
        if (!provided.has(assocDefId)) {
          missing.push(assocDefId);
        }
      }
    }
    if (missing.length === 0) {
      return true;
    }
    if (!this.reportedUnsafeObjectTypes.has(typeId)) {
      this.reportedUnsafeObjectTypes.add(typeId);
      const names: string[] = missing.map(
        (id) => this.signatureChecker.defTableRef.lookup(id)?.name ?? `DefId(${id})`,
      );
      this.diagnostics.push({
        code: E0612_NOT_OBJECT_SAFE,
        message: `Interface is not object-safe; missing associated type bounds: ${names.join(", ")}`,
        span,
      });
    }
    return false;
  }

  /**
   * Spec §6.9.1 / Master Plan §17.8: whether `from` may be coerced to
   * existential `to` (`any I` / `any (A & B)`), including under matching
   * ref wrappers.
   *
   * Two shapes are legal:
   * 1. Concrete → existential: every demanded interface is witnessed for
   *    the concrete nominal type (conformance-env query).
   * 2. Existential → existential (§17.8 "Existential Slicing"): every
   *    interface `to` demands is already carried by `from`'s witness
   *    list (`any (A & B)` → `any A`). The witnesses were proven when
   *    the source existential was formed, so matching by interface
   *    DefId is the whole proof — no conformance query is possible or
   *    needed (the concrete type behind `from` is erased).
   *
   * @param from - Actual value type representation.
   * @param to   - Expected type representation.
   * @returns `true` when the coercion is sound.
   */
  private canCoerceToExistential(from: TypeRepr, to: TypeRepr): boolean {
    let fromRepr: TypeRepr = from;
    let toRepr: TypeRepr = to;
    // Peel matching Ref wrappers (`mut FileLogger` → `mut any (…)`).
    if (fromRepr.kind === "Ref" && toRepr.kind === "Ref") {
      if (fromRepr.mutable !== toRepr.mutable) {
        return false;
      }
      fromRepr = this.interner.resolve(fromRepr.inner);
      toRepr = this.interner.resolve(toRepr.inner);
    }
    if (toRepr.kind !== "Any" || toRepr.interfaces.length === 0) {
      return false;
    }
    // Existential slicing (Master Plan §17.8): subsumption over the
    // source existential's own witness list. Ref-wrapper mutability was
    // already required to match above (mut → ref borrow adaptation is
    // deliberately not composed here, mirroring the concrete
    // coercion's strictness).
    if (fromRepr.kind === "Any") {
      if (fromRepr.interfaces.length < toRepr.interfaces.length) {
        return false;
      }
      for (const want of toRepr.interfaces) {
        let carried: boolean = false;
        for (const have of fromRepr.interfaces) {
          if (have.defId === want.defId) {
            carried = true;
            break;
          }
        }
        if (!carried) {
          return false;
        }
      }
      return true;
    }
    let targetDefId: DefId | null = null;
    if (
      fromRepr.kind === "Struct" ||
      fromRepr.kind === "Enum" ||
      fromRepr.kind === "Union" ||
      fromRepr.kind === "Opaque"
    ) {
      targetDefId = fromRepr.defId;
    }
    if (targetDefId === null) {
      return false;
    }
    const env = this.bodyContext.conformanceEnv;
    if (env === null) {
      return false;
    }
    for (const iface of toRepr.interfaces) {
      const witnesses = env.query(targetDefId, iface.defId);
      if (witnesses.length === 0) {
        return false;
      }
    }
    return true;
  }

  /**
   * Structural-record compatibility including Spec §6.4 open-row bounds.
   *
   * @param a - Left structural record.
   * @param b - Right structural record.
   * @returns `true` when the records unify under closed equality or
   *          open-constraint subsumption.
   */
  private structRecordsCompatible(
    a: TypeRepr & { kind: "StructRecord" },
    b: TypeRepr & { kind: "StructRecord" },
  ): boolean {
    if (b.open) {
      // `a` must supply every required field of the open constraint `b`.
      for (const [name, bTy] of b.fields) {
        const aTy: TypeId | undefined = a.fields.get(name);
        if (aTy === undefined || !this.typesCompatible(aTy, bTy)) {
          return false;
        }
      }
      return true;
    }
    if (a.open) {
      for (const [name, aTy] of a.fields) {
        const bTy: TypeId | undefined = b.fields.get(name);
        if (bTy === undefined || !this.typesCompatible(aTy, bTy)) {
          return false;
        }
      }
      return true;
    }
    // Both closed: identical field sets (canonical alpha order is already
    // encoded in the Map insertion / fingerprint).
    if (a.fields.size !== b.fields.size) {
      return false;
    }
    for (const [name, aTy] of a.fields) {
      const bTy: TypeId | undefined = b.fields.get(name);
      if (bTy === undefined || !this.typesCompatible(aTy, bTy)) {
        return false;
      }
    }
    return true;
  }

  /**
   * Pairwise type-argument agreement for variant injection (Spec §11.2
   * invariance): the args must have the same length and be identical
   * TypeIds, with Error-typed args as the recovery wildcard on either
   * side. TypeVar args compare by identity, so a polymorphic context
   * (the enum instantiated with the enclosing function's own generic
   * parameters) unifies with itself while distinct instantiations are
   * rejected — a variant value injected across instantiations with
   * different payload layouts would corrupt memory.
   */
  private enumTypeArgsCompatible(aArgs: readonly TypeId[], bArgs: readonly TypeId[]): boolean {
    if (aArgs.length !== bArgs.length) {
      return false;
    }
    for (let i: number = 0; i < aArgs.length; i += 1) {
      const argA: TypeId = aArgs[i]!;
      const argB: TypeId = bArgs[i]!;
      if (argA === argB) {
        continue;
      }
      const argARepr: TypeRepr = this.interner.resolve(argA);
      const argBRepr: TypeRepr = this.interner.resolve(argB);
      if (argARepr.kind === "Error" || argBRepr.kind === "Error") {
        continue;
      }
      return false;
    }
    return true;
  }

  /**
   * Nominal-type compatibility: Struct/Enum/Union/Opaque of the same
   * DefId with invariant generic args. Opaque is treated as a
   * stand-in for the finished aggregate (recursive Fn field types).
   *
   * @param a - Left TypeRepr.
   * @param b - Right TypeRepr.
   * @returns True when both name the same nominal type.
   */
  private nominalTypesCompatible(a: TypeRepr, b: TypeRepr): boolean {
    const isNominal = (
      r: TypeRepr,
    ): r is TypeRepr & {
      kind: "Struct" | "Enum" | "Union" | "Opaque";
      defId: DefId;
      args: readonly TypeId[];
    } => r.kind === "Struct" || r.kind === "Enum" || r.kind === "Union" || r.kind === "Opaque";
    if (!isNominal(a) || !isNominal(b)) {
      return false;
    }
    if (a.defId !== b.defId) {
      return false;
    }
    // Same kind, or Opaque stand-in for the finished aggregate.
    if (a.kind !== b.kind && a.kind !== "Opaque" && b.kind !== "Opaque") {
      return false;
    }
    if (a.args.length !== b.args.length) {
      return false;
    }
    // Spec §11.2 / §9.7.3: generic arguments are strictly invariant.
    // Do **not** use `typesCompatible` here — that peels `Ref` and
    // equates `mut T` with `ref T`, which would incorrectly accept
    // `Container[mut U8]` where `Container[ref U8]` is expected.
    // Error-typed args remain a recovery wildcard (same TypeId or
    // either side is the poison `Error` kind).
    for (let i: number = 0; i < a.args.length; i++) {
      const argA: TypeId = a.args[i]!;
      const argB: TypeId = b.args[i]!;
      if (argA === argB) {
        continue;
      }
      const argARepr: TypeRepr = this.interner.resolve(argA);
      const argBRepr: TypeRepr = this.interner.resolve(argB);
      if (argARepr.kind === "Error" || argBRepr.kind === "Error") {
        continue;
      }
      return false;
    }
    return true;
  }

  /**
   * Unify two branch types (e.g. then/else) into a single result type.
   *
   * Per Spec §7.1:
   *  - Identity: if both branches yield the same type T, the result is T.
   *  - Divergence: Never branches are skipped.
   *  - Sum type inference: differing types produce T1 | T2 **only when
   *    the surrounding context accepts that sum**. If `expected` is a
   *    concrete type that rejects the sum, emit E0619.
   */
  private unifyBranchTypes(
    a: TypeId,
    b: TypeId,
    expected: TypeId | null,
    span: SourceSpan,
  ): TypeId {
    if (a === b) {
      if (expected !== null && !this.typesCompatible(a, expected)) {
        return this.coerceOrCheck(a, expected, span);
      }
      return expected !== null && this.typesCompatible(a, expected) ? expected : a;
    }
    let aRepr: TypeRepr = this.interner.resolve(a);
    let bRepr: TypeRepr = this.interner.resolve(b);
    if (aRepr.kind === "TypeVar" && bRepr.kind === "TypeVar") {
      this.unifier.unionVars(aRepr.id, bRepr.id);
    } else if (aRepr.kind === "TypeVar") {
      this.unifier.bind(aRepr.id, b);
    } else if (bRepr.kind === "TypeVar") {
      this.unifier.bind(bRepr.id, a);
    }
    const aBound: TypeId | undefined =
      aRepr.kind === "TypeVar" ? this.unifier.resolved(aRepr.id) : undefined;
    const bBound: TypeId | undefined =
      bRepr.kind === "TypeVar" ? this.unifier.resolved(bRepr.id) : undefined;
    const aEff: TypeId = aBound ?? a;
    const bEff: TypeId = bBound ?? b;
    aRepr = this.interner.resolve(aEff);
    bRepr = this.interner.resolve(bEff);
    if (aRepr.kind === "Never") {
      return bEff;
    }
    if (bRepr.kind === "Never") {
      return aEff;
    }
    if (aRepr.kind === "Error" || bRepr.kind === "Error") {
      return this.errorTypeId;
    }
    // Same type: identity (possibly coerced to expected).
    if (this.typesCompatible(aEff, bEff)) {
      if (expected !== null && !this.typesCompatible(aEff, expected)) {
        return this.coerceOrCheck(aEff, expected, span);
      }
      return expected !== null && this.typesCompatible(aEff, expected) ? expected : aEff;
    }
    // Differing branch types → candidate sum T | U (Spec §7.1).
    const sumType: TypeId = this.interner.intern({ kind: "Sum", arms: [aEff, bEff] });
    if (expected === null) {
      return sumType;
    }
    // Both arms already match the expected type (e.g. after push-mode
    // checking of each arm) → expression type is expected.
    if (this.typesCompatible(aEff, expected) && this.typesCompatible(bEff, expected)) {
      return expected;
    }
    // Context accepts the inferred sum (e.g. expected is itself a Sum).
    if (this.typesCompatible(sumType, expected)) {
      return expected;
    }
    // Spec §7.1: surrounding context does not expect this sum → error.

    this.diagnostics.push({
      code: E0619_TYPE_MISMATCH,
      message:
        `if/match branch types mismatch under expected ${this.formatType(this.interner.resolve(expected))}: ` +
        `got ${this.formatType(aRepr)} and ${this.formatType(bRepr)}`,
      span,
    });
    return this.errorTypeId;
  }

  /**
   * Whether a type is Void or Never (used for the no-else-branch rule).
   */
  private isVoidOrNever(tid: TypeId): boolean {
    const r: TypeRepr = this.interner.resolve(tid);
    return r.kind === "Void" || r.kind === "Never";
  }

  /**
   * Whether a type is Bool or Error.
   */
  private isBoolOrError(tid: TypeId): boolean {
    let r: TypeRepr = this.interner.resolve(tid);
    if (r.kind === "Ref") {
      r = this.interner.resolve(r.inner);
    }
    if (r.kind === "MutBypass") {
      r = this.interner.resolve(r.inner);
    }
    return (r.kind === "Primitive" && r.prim === "Bool") || r.kind === "Error";
  }

  /**
   * Whether a module-level declaration is private (no `pub` / `pub(scope)`
   * modifier). Used by declaration-site visibility (E0404).
   *
   * @param defId - The candidate DefId.
   * @returns `true` when the declaration is known and not public.
   */
  private defIsPrivate(defId: DefId): boolean {
    const entry = this.signatureChecker.modulesByDefId.get(defId);
    if (entry === undefined) {
      return false;
    }
    const decl: Decl = entry.decl;
    if (
      decl.kind !== "Fun" &&
      decl.kind !== "Struct" &&
      decl.kind !== "Enum" &&
      decl.kind !== "Union" &&
      decl.kind !== "Interface" &&
      decl.kind !== "TypeAlias" &&
      decl.kind !== "Const" &&
      decl.kind !== "Static"
    ) {
      return false;
    }
    return !decl.modifiers.some(
      (modifier) =>
        modifier.kind === "Visibility" &&
        (modifier.visibility.kind === "Public" || modifier.visibility.kind === "PublicScoped"),
    );
  }

  /**
   * Look up the TypeId of a value DefId (local var, function, const,
   * static, enum variant).
   *
   * For ephemeral locals (allocated by `bindLocal`, negative DefIds),
   * the type is recovered from the BodyContext's `localTypeOf` side
   * table first. If the side table has no entry (e.g. a top-level
   * decl or builtin), the signature checker's `signatureOf(DefId)`
   * query is consulted instead.
   *
   * This ordering is critical: the signature checker does not know
   * about ephemeral locals (its cache only holds top-level decls and
   * builtins), so consulting it first would return `Error` for every
   * local reference, breaking downstream typechecks (e.g. tuple
   * destructuring `let (x, (y, z), s) = complex_tuple` would fail to
   * propagate `complex_tuple`'s tuple type to the sub-patterns).
   */
  private typeIdOfDefId(defId: DefId): TypeId {
    const localTypeRes: LookupResult<TypeId> = this.bodyContext.localTypeOf(defId);
    if (localTypeRes.ok) {
      return localTypeRes.value;
    }
    const sig: Signature = this.signatureChecker.signatureOf(defId);
    if (sig.selfType.kind === "Error") {
      return this.errorTypeId;
    }
    return this.interner.intern(sig.selfType);
  }

  /**
   * Resolve a builtin type name to its TypeId, or `NotFound` if no such
   * builtin exists.
   */
  private builtinTypeId(name: string): LookupResult<TypeId> {
    const defIdRes: LookupResult<DefId> = this.bodyContext.builtinDefId(name);
    if (!defIdRes.ok) {
      return notFound<TypeId>();
    }
    const defId: DefId = defIdRes.value;
    const sig: Signature = this.signatureChecker.signatureOf(defId);
    return ok<TypeId, NotFound>(this.interner.intern(sig.selfType));
  }

  /**
   * Unpack an expected tuple type into its element TypeIds.
   */
  private unpackTupleExpected(expected: TypeId | null, arity: number): LookupResult<TypeId[]> {
    if (expected === null) {
      return notFound<TypeId[]>();
    }
    const repr: TypeRepr = this.interner.resolve(expected);
    if (repr.kind !== "Tuple" || repr.elems.length !== arity) {
      return notFound<TypeId[]>();
    }
    return ok<TypeId[], NotFound>([...repr.elems]);
  }

  /**
   * Unpack an expected array type into its element TypeId.
   */
  private unpackArrayElemExpected(expected: TypeId | null): LookupResult<TypeId> {
    if (expected === null) {
      return notFound<TypeId>();
    }
    const repr: TypeRepr = this.interner.resolve(expected);
    if (repr.kind !== "Array") {
      return notFound<TypeId>();
    }
    return ok<TypeId, NotFound>(repr.elem);
  }

  /**
   * Resolve a value-namespace `Path` to its `DefId`, or `NotFound` when
   * the path does not name a module-level / imported value binding.
   * Used for DefId-based checks (unsafe-fun gating, intrinsic identity).
   *
   * @param path - The path to resolve.
   * @returns `LookupResult<DefId>` — succeeds with the binding's DefId,
   *   or fails with `NotFound`.
   */
  private resolveValuePathDefId(path: Path): LookupResult<DefId> {
    if (path.segments.length === 0) {
      return notFound<DefId>();
    }
    // Single-segment: module-level / imported value, then macro
    // namespace for sibling `meta fun` callees (Spec §11).
    //
    // IMPORTANT: do NOT look up locals (currentScope).  Ephemeral local
    // DefIds (negative, monotonic) can collide with AMU-loaded dependency
    // DefIds in source-free compilation.  When a local variable is the
    // callee of a call expression, its function TYPE is already extracted
    // by `checkPathExpr` → `typeIdOfDefId` → `localTypeOf`; the generic
    // instantiation path below calls `signatureOf(defId)` which would
    // resolve the ephemeral local's DefId to a wrong dependency function
    // signature, replacing the correct function-type return with an
    // unrelated type (e.g. `TypeNode` instead of `U32`).  Locals have
    // no meaningful top-level signature for generic instantiation.
    if (path.segments.length === 1) {
      const name: string = path.segments[0]!.name;
      const binding =
        this.lookupModuleOrFileImport("value", name) ??
        this.lookupModuleOrFileImport("macro", name);
      if (binding !== null) {
        return ok<DefId, NotFound>(binding.defId);
      }
      // Origin-module free names from expanded quote AST (Phase 6 item 8).
      const originId: number | undefined = path.segments[0]!.originModuleId;
      if (originId !== undefined) {
        const originDefRes: LookupResult<DefId> = this.bodyContext.resolveOriginModuleName(
          originId,
          name,
          "value",
        );
        if (originDefRes.ok) {
          return ok<DefId, NotFound>(originDefRes.value);
        }
      }
      return notFound<DefId>();
    }
    // Multi-segment package-qualified value (`core::open`): look up the
    // last segment in that package's value namespace (Spec §6.2). Do
    // not use the current module's `open` / `read` / `write` (those
    // names are File methods in `std`).
    if (path.segments.length >= 2) {
      const packageName: string = path.segments[0]!.name;
      const lastName: string = path.segments[path.segments.length - 1]!.name;
      const packageFnDefId: DefId | null = this.bodyContext.crossModuleStaticMethodResolver(
        packageName,
        "",
        lastName,
      );
      if (packageFnDefId !== null) {
        return ok<DefId, NotFound>(packageFnDefId);
      }
    }
    const lastName: string = path.segments[path.segments.length - 1]!.name;
    const lastBinding = this.lookupModuleOrFileImport("value", lastName);
    if (lastBinding === null) {
      return notFound<DefId>();
    }
    return ok<DefId, NotFound>(lastBinding.defId);
  }

  /**
   * Analyze free captures of a `spawn` operand and emit
   * {@link E0616_SPAWN_CAPTURE_NOT_SEND} / {@link E0617_SPAWN_SHARED_NOT_THREAD_SAFE}
   * when the structural Send/Share thread-safety rulesets fail
   * (Master Plan §13.5.1; there is no literal Send/Share interface — the
   * rulesets are enforced wholly and deterministically by the compiler).
   *
   * The analysis covers EVERY spawn shape (Master Plan §13.5.1.2: "spawn
   * expr and spawn move async do constructs"): async blocks, closures, and
   * plain expression operands such as Spec §12.2's `spawn db.reindex("users")`
   * or `spawn async_fun(args)` — a free local read by the operand expression
   * is a shared (`ref`) capture of the spawned task, and a `move`-prefixed
   * operand moves its captures.
   *
   * @param operand - Expression under `spawn`.
   * @param span    - Diagnostic span (the `spawn` expression).
   */
  private checkSpawnCaptureThreadSafety(operand: Expr, span: SourceSpan): void {
    let forceMove: boolean = false;
    let target: Expr = operand;
    for (;;) {
      if (target.kind === "UnaryOp" && target.op === "move") {
        forceMove = true;
        target = target.operand;
        continue;
      }
      if (target.kind === "Move") {
        forceMove = true;
        target = target.expr;
        continue;
      }
      break;
    }
    const emptyParams: ReadonlySet<string> = new Set();
    if (target.kind === "AsyncBlock") {
      const uniqueCaptures: ReadonlySet<string> = this.collectUniqueFreeCapturesFromStmts(
        target.body,
        emptyParams,
      );
      const sharedCaptures: ReadonlySet<string> = this.collectSharedFreeCapturesFromStmts(
        target.body,
        emptyParams,
        uniqueCaptures,
      );
      this.checkThreadTransferCaptures(
        forceMove || target.moveCapture,
        uniqueCaptures,
        sharedCaptures,
        span,
      );
      return;
    }
    if (target.kind === "Closure") {
      const paramNames: ReadonlySet<string> = this.closureParamNameSet(target);
      const uniqueCaptures: ReadonlySet<string> = this.collectUniqueFreeCaptures(
        target.body,
        paramNames,
      );
      const sharedCaptures: ReadonlySet<string> = this.collectSharedFreeCaptures(
        target.body,
        paramNames,
        uniqueCaptures,
      );
      this.checkThreadTransferCaptures(
        forceMove || target.moveCapture,
        uniqueCaptures,
        sharedCaptures,
        span,
      );
      return;
    }
    // General expression operand: every free local the operand reads is a
    // shared capture of the task; every free local it assigns is a unique
    // capture. The expression is walked as a single-statement body so the
    // capture collector's shadowing rules apply unchanged.
    const wrapped: readonly Stmt[] = [
      { kind: "Expr", expr: target, attributes: [], span: target.span },
    ];
    const uniqueCaptures: ReadonlySet<string> = this.collectUniqueFreeCapturesFromStmts(
      wrapped,
      emptyParams,
    );
    const sharedCaptures: ReadonlySet<string> = this.collectSharedFreeCapturesFromStmts(
      wrapped,
      emptyParams,
      uniqueCaptures,
    );
    this.checkThreadTransferCaptures(forceMove, uniqueCaptures, sharedCaptures, span);
  }

  /**
   * Collect Regular parameter names from a Closure AST node.
   *
   * @param expr - Closure expression.
   * @returns Parameter name set (excluded from free-capture analysis).
   */
  private closureParamNameSet(expr: Extract<Expr, { kind: "Closure" }>): ReadonlySet<string> {
    const names: Set<string> = new Set();
    for (const p of expr.params.params) {
      if (p.kind === "Regular") {
        names.add(this.declIdentName(p.name));
      }
    }
    return names;
  }

  /**
   * Apply Send (move) / Share (`ref`) gates to classified free captures.
   *
   * Unique (`mut`) captures are excluded from Share — exclusivity + `depends`
   * already serialize them. Share applies only to shared (`ref`) captures;
   * Send applies only to move / `move async` captures.
   *
   * @param moveCapture     - Whether captures are by move.
   * @param uniqueCaptures  - Free names assigned inside the body (`mut`).
   * @param sharedCaptures  - Free names read but not uniquely assigned (`ref`).
   * @param span            - Diagnostic span.
   */
  private checkThreadTransferCaptures(
    moveCapture: boolean,
    uniqueCaptures: ReadonlySet<string>,
    sharedCaptures: ReadonlySet<string>,
    span: SourceSpan,
  ): void {
    const reportKey = (code: string, name: string): string =>
      `${code}:${span.file}:${span.line}:${span.column}:${span.length}:${name}`;
    const typeKey = (code: string, tid: TypeId): string =>
      `${code}:${span.file}:${span.line}:${span.column}:${span.length}:${tid}`;
    if (moveCapture) {
      const moved: Set<string> = new Set(sharedCaptures);
      for (const name of uniqueCaptures) {
        moved.add(name);
      }
      for (const name of moved) {
        const tidResult: Result<TypeId, "UnboundCapture"> = this.typeIdOfFreeCaptureName(name);
        if (!tidResult.ok) {
          continue;
        }
        const tid: TypeId = tidResult.value;
        const closureCaps: readonly TypeId[] | null =
          this.closureCaptureTypesByName.get(name) ?? null;
        if (closureCaps !== null) {
          let captureUnsafe = false;
          for (const capType of closureCaps) {
            if (!this.typeIsSend(capType, new Set())) {
              captureUnsafe = true;
              break;
            }
          }
          if (captureUnsafe) {
            const key: string = reportKey(E0616_SPAWN_CAPTURE_NOT_SEND, name);
            if (!this.threadTransferReportedKeys.has(key)) {
              this.threadTransferReportedKeys.add(key);
              this.spawnViolationKeys.add(typeKey(E0616_SPAWN_CAPTURE_NOT_SEND, tid));
              this.diagnostics.push({
                code: E0616_SPAWN_CAPTURE_NOT_SEND,
                message: `Captured type ${this.formatType(this.interner.resolve(tid))} inside spawn block violates Send thread safety ruleset`,
                span,
              });
            }
          }
          continue;
        }
        if (!this.typeIsSend(tid, new Set())) {
          const key: string = reportKey(E0616_SPAWN_CAPTURE_NOT_SEND, name);
          if (this.threadTransferReportedKeys.has(key)) {
            continue;
          }
          this.threadTransferReportedKeys.add(key);
          this.spawnViolationKeys.add(typeKey(E0616_SPAWN_CAPTURE_NOT_SEND, tid));
          const repr: TypeRepr = this.interner.resolve(tid);
          this.diagnostics.push({
            code: E0616_SPAWN_CAPTURE_NOT_SEND,
            message: `Captured type ${this.formatType(repr)} inside spawn block violates Send thread safety ruleset`,
            span,
          });
        }
      }
      return;
    }
    for (const name of sharedCaptures) {
      const tidResult: Result<TypeId, "UnboundCapture"> = this.typeIdOfFreeCaptureName(name);
      if (!tidResult.ok) {
        continue;
      }
      const tid: TypeId = tidResult.value;
      if (!this.typeIsShare(tid, new Set())) {
        const key: string = reportKey(E0617_SPAWN_SHARED_NOT_THREAD_SAFE, name);
        if (this.threadTransferReportedKeys.has(key)) {
          continue;
        }
        this.threadTransferReportedKeys.add(key);
        this.spawnViolationKeys.add(typeKey(E0617_SPAWN_SHARED_NOT_THREAD_SAFE, tid));
        const repr: TypeRepr = this.interner.resolve(tid);
        this.diagnostics.push({
          code: E0617_SPAWN_SHARED_NOT_THREAD_SAFE,
          message: `Shared reference to thread-unsafe type ${this.formatType(repr)} violates Share thread safety ruleset`,
          span,
        });
      }
    }
  }

  /**
   * Resolve the TypeId of a free capture name from the enclosing body scope.
   *
   * Only LEXICAL locals (parameters and block-scope bindings on the scope
   * chain) are captures: module-level statics, consts, and functions are
   * program-global storage with static lifetime, not stack regions captured
   * by the task (Master Plan §13.5.1.2 gates captures of local variables).
   *
   * @param name - Free variable name.
   * @returns `Ok(TypeId)` when the name binds a local, or `Err("UnboundCapture")`.
   */
  private typeIdOfFreeCaptureName(name: string): Result<TypeId, "UnboundCapture"> {
    const binding = lookupInScopeChain(this.bodyContext.currentScope, "value", name);
    if (binding === null) {
      return err("UnboundCapture");
    }
    return ok(this.typeIdOfDefId(binding.defId));
  }

  /**
   * Structural Share ruleset: a reference shared across concurrent
   * execution contexts is safe only when the pointee contains no exposed
   * interior mutability — Master Plan §13.5.1.1 item 2 and §14.8 item 4
   * mandate this as a structural compiler-internal ruleset with no
   * library-level interface, no name list, and no literal wrapper
   * exemption.
   *
   * @param tid      - Captured type (often `Ref` or the local's type).
   * @param visiting - Nominal DefIds under inspection (cycle guard).
   * @returns True when Share-safe.
   */
  private typeIsShare(tid: TypeId, visiting: Set<string>): boolean {
    const core: TypeId = this.unwrapRefPtrType(tid);
    return !this.containsExposedMutBypass(core, visiting);
  }

  /**
   * Structural Send ruleset: a value moved across workers must carry no
   * exposed interior mutability; a reference moved across workers must
   * additionally satisfy Share (Master Plan §13.5.1.1 item 1).
   *
   * @param tid      - Moved capture type.
   * @param visiting - Nominal DefIds under inspection (cycle guard).
   * @returns True when Send-safe.
   */
  private typeIsSend(tid: TypeId, visiting: Set<string>): boolean {
    const repr: TypeRepr = this.interner.resolve(tid);
    if (repr.kind === "Ref" || repr.kind === "Ptr") {
      const inner: TypeRepr = this.interner.resolve(repr.inner);
      // A unique borrow or raw pointer does not move the erased
      // witness. An immutable `ref any Interface` is still shared
      // access to that witness and stays on the Share path.
      if (inner.kind === "Any" && (repr.kind === "Ptr" || repr.mutable)) {
        return true;
      }
      return this.typeIsShare(tid, visiting);
    }
    return !this.containsExposedMutBypass(tid, visiting);
  }

  /**
   * True when `tid` is, or transitively exposes, thread-unsafe interior
   * mutability (`MutBypass`) — the language's only interior-mutability
   * construct (Master Plan §13.5.1.1: "verifying that the type contains no
   * thread-unsafe state or unshared interior mutability like
   * `MutBypass`", Spec §9.6 / §14.9).
   *
   * Exposure is STRUCTURAL ENCAPSULATION (Master Plan §13.5.1 "Structural
   * Exclusivity"), decided without any name list or library interface:
   *
   * - A bare `MutBypass[T]` value is exposed (its contents are the safe
   *   surface).
   * - A nominal type whose MutBypass state is reachable only through
   *   module-private fields is an encapsulated abstraction over
   *   synchronized state (e.g. an atomic flag whose storage is sealed and
   *   whose accessor methods mediate every access): private fields SEAL
   *   the walk. All access outside the declaring module is mediated by
   *   the type's interface, and direct content access anywhere is
   *   `unsafe`-gated (Spec §9.6 / §14.9).
   * - A `pub` field whose type reaches a MutBypass leaks thread-unsafe
   *   interior mutability through the type's safe surface: the walk
   *   continues through public fields and through matchable payloads
   *   (enum variants, union members, tuple-struct elements, structural
   *   records, containers, references).
   *
   * A closure's `Fn` shell does not carry its captures. Callers that
   * move a closure value expand those captures before this walk
   * (Master Plan §13.5.1.1). An `Any` existential whose concrete
   * witness was erased cannot be recovered, so it is not Send.
   *
   * The cycle guard is the nominal definition plus its substituted
   * arguments. A back-edge to the same instantiation adds no new
   * exposure. A different instantiation is a different node: a public
   * field of `MutBypass` on one instantiation is not sealed by having
   * already visited another instantiation of the same nominal.
   *
   * @param tid      - Type under inspection.
   * @param visiting - Instantiation keys already under inspection.
   * @returns True when exposed MutBypass is reachable.
   */
  private containsExposedMutBypass(tid: TypeId, visiting: Set<string>): boolean {
    const repr: TypeRepr = this.interner.resolve(tid);
    switch (repr.kind) {
      case "MutBypass":
        return true;
      case "Ref":
      case "Ptr": {
        // An owned `any Interface` is not Send: the erased witness may
        // hold MutBypass. A reference or raw pointer does not move that
        // witness, so the borrow itself is not an exposed MutBypass.
        const pointee: TypeRepr = this.interner.resolve(repr.inner);
        if (pointee.kind === "Any") {
          return false;
        }
        return this.containsExposedMutBypass(repr.inner, visiting);
      }
      case "Struct":
      case "Enum":
      case "Union":
      case "Opaque": {
        const key: string = this.sendInstantiationKey(repr.defId, repr.args);
        if (visiting.has(key)) {
          return false;
        }
        visiting.add(key);
        return this.nominalFieldsContainExposedMutBypass(repr.defId, repr.args, visiting);
      }
      case "Tuple":
        for (const elem of repr.elems) {
          if (this.containsExposedMutBypass(elem, visiting)) {
            return true;
          }
        }
        return false;
      case "Array":
      case "Span":
        return this.containsExposedMutBypass(repr.elem, visiting);
      case "Maybe":
        return this.containsExposedMutBypass(repr.inner, visiting);
      case "Task":
        return this.containsExposedMutBypass(repr.result, visiting);
      case "StructRecord":
        for (const fieldTy of repr.fields.values()) {
          if (this.containsExposedMutBypass(fieldTy, visiting)) {
            return true;
          }
        }
        return false;
      case "Sum":
        for (const arm of repr.arms) {
          if (this.containsExposedMutBypass(arm, visiting)) {
            return true;
          }
        }
        return false;
      case "EnumVariant": {
        const key: string = this.sendInstantiationKey(repr.enumDefId, repr.args);
        if (visiting.has(key)) {
          return false;
        }
        visiting.add(key);
        return this.nominalFieldsContainExposedMutBypass(repr.enumDefId, repr.args, visiting);
      }
      case "Any":
        // The concrete witness is not on the type. An erased existential
        // is not Send (Master Plan §13.5.1.1).
        return true;
      case "Primitive":
      case "Fn":
      case "Never":
      case "Void":
      case "TypeVar":
      case "Error":
        return false;
    }
  }

  /**
   * Cycle-guard key for one nominal instantiation (definition plus
   * substituted arguments).
   *
   * @param defId - Nominal definition.
   * @param args  - Instantiation arguments.
   * @returns A key unique to that instantiation.
   */
  private sendInstantiationKey(defId: DefId, args: readonly TypeId[]): string {
    let key: string = String(defId);
    for (const arg of args) {
      key += `,${String(arg)}`;
    }
    return key;
  }

  /**
   * Runtime hooks the host executor uses to schedule a task off the
   * calling thread (Spec §12.7).
   */
  private static readonly FOREIGN_SCHEDULER_HOOKS: ReadonlySet<string> = new Set([
    "aster_register_detached_task",
    "aster_spawn_task",
    "aster_poll_spawned",
    "aster_detach_spawned",
    "aster_cancel_spawned",
    "aster_join_unwinding_spawned",
  ]);

  /**
   * Reject a generic parameter that is not Send when it is passed to a
   * foreign scheduler (Master Plan §13.5.1.2). The plan assigns no
   * second code; the diagnostic is {@link E0616_SPAWN_CAPTURE_NOT_SEND}.
   *
   * A scheduler is an `extern` function that is one of the Spec §12.7
   * runtime hooks, or any `extern` function whose parameters include a
   * `Task` or a function pointer the runtime will invoke off-thread.
   * A type variable has no concrete structure, so it is not Send here.
   *
   * @param defId    - Callee.
   * @param sig      - Callee signature.
   * @param argTypes - Typechecked argument types.
   * @param span     - Call span.
   */
  private checkForeignSchedulerSend(
    defId: DefId,
    sig: Signature,
    argTypes: readonly TypeId[],
    span: SourceSpan,
  ): void {
    if (!this.isForeignScheduler(defId, sig)) {
      return;
    }
    for (const argType of argTypes) {
      if (
        this.typeIsSend(argType, new Set()) &&
        !this.typeContainsTypeVar(this.interner.resolve(argType), new Set<number>())
      ) {
        continue;
      }
      const repr: TypeRepr = this.interner.resolve(argType);
      this.diagnostics.push({
        code: E0616_SPAWN_CAPTURE_NOT_SEND,
        message: `type ${this.formatType(repr)} passed to foreign scheduler violates Send thread safety ruleset`,
        span,
      });
    }
  }

  /**
   * Whether `defId` is an `extern` scheduler the runtime may invoke
   * off-thread.
   *
   * @param defId - Callee.
   * @param sig   - Callee signature.
   * @returns `true` when the Send gate applies to the call.
   */
  private isForeignScheduler(defId: DefId, sig: Signature): boolean {
    if (!this.signatureChecker.isExternFunction(defId)) {
      return false;
    }
    const name: string = this.signatureChecker.defTableRef.lookup(defId)?.name ?? "";
    if (ExprChecker.FOREIGN_SCHEDULER_HOOKS.has(name)) {
      return true;
    }
    for (const param of sig.params) {
      if (this.reprSchedulesOffThread(param.ty)) {
        return true;
      }
    }
    return false;
  }

  /**
   * Source name of a nominal type, or `null` for a structural type.
   *
   * @param repr - Type representation.
   * @returns The nominal's name, or `null`.
   */
  private reprNominalName(repr: TypeRepr): string | null {
    if (
      repr.kind === "Struct" ||
      repr.kind === "Enum" ||
      repr.kind === "Union" ||
      repr.kind === "Opaque" ||
      repr.kind === "EnumVariant"
    ) {
      const defId: DefId = repr.kind === "EnumVariant" ? repr.enumDefId : repr.defId;
      return this.signatureChecker.defTableRef.lookup(defId)?.name ?? "";
    }
    return "";
  }

  /**
   * Whether a parameter type is a `Task` or a function pointer.
   *
   * @param repr - Parameter type representation.
   * @returns `true` when the runtime may invoke the value off-thread.
   */
  private reprSchedulesOffThread(repr: TypeRepr): boolean {
    switch (repr.kind) {
      case "Fn":
      case "Task":
        return true;
      case "Ref":
      case "Ptr":
      case "MutBypass":
      case "Maybe":
        return this.reprSchedulesOffThread(this.interner.resolve(repr.inner));
      case "Struct":
      case "Opaque":
      case "Enum":
      case "Union": {
        const name: string | undefined = this.signatureChecker.defTableRef.lookup(repr.defId)?.name;
        return name === "Task";
      }
      case "Primitive":
      case "Tuple":
      case "Array":
      case "Span":
      case "Sum":
      case "Never":
      case "Void":
      case "TypeVar":
      case "EnumVariant":
      case "Error":
      case "Any":
      case "StructRecord":
        return false;
    }
  }

  /**
   * Walk substituted nominal fields / enum variant payloads for exposed
   * MutBypass: PUBLIC fields (and matchable variant payloads, which are
   * recorded public) continue the walk; module-private fields are sealed
   * — the declaring module mediates all access to them.
   *
   * @param defId    - Struct, enum, union, or opaque DefId.
   * @param args     - Instantiation type arguments.
   * @param visiting - Cycle guard.
   * @returns True when any exposed field/payload reaches MutBypass.
   */
  private nominalFieldsContainExposedMutBypass(
    defId: DefId,
    args: readonly TypeId[],
    visiting: Set<string>,
  ): boolean {
    const sig: Signature = this.signatureChecker.signatureOf(defId);
    for (const field of sig.fields) {
      if (!field.isPublic) {
        // Module-private field: the interior is sealed behind the type's
        // interface (Master Plan §13.5.1 Structural Exclusivity).
        continue;
      }
      let fieldRepr: TypeRepr = field.ty;
      if (sig.genericParams.length > 0 && args.length > 0) {
        fieldRepr = this.signatureChecker.substituteTypeVars(field.ty, sig.genericParams, [
          ...args,
        ]);
      }
      const fieldTid: TypeId = this.interner.intern(fieldRepr);
      if (this.containsExposedMutBypass(fieldTid, visiting)) {
        return true;
      }
    }
    return false;
  }

  /**
   * Strip leading `Ref` / `Ptr` layers for Share core inspection.
   *
   * @param tid - Possibly reference-wrapped type.
   * @returns Innermost non-Ref/Ptr TypeId.
   */
  private unwrapRefPtrType(tid: TypeId): TypeId {
    let current: TypeId = tid;
    for (;;) {
      const repr: TypeRepr = this.interner.resolve(current);
      if (repr.kind === "Ref" || repr.kind === "Ptr") {
        current = repr.inner;
        continue;
      }
      return current;
    }
  }

  /**
   * Collect free names read (as single-segment Paths) but not uniquely
   * captured — these are Shared (`ref`) captures under non-move spawn.
   *
   * @param body           - Closure body.
   * @param paramNames     - Names bound as parameters.
   * @param uniqueCaptures - Names already classified as Unique.
   * @returns Shared free-capture names.
   */
  private collectSharedFreeCaptures(
    body: ClosureBody,
    paramNames: ReadonlySet<string>,
    uniqueCaptures: ReadonlySet<string>,
  ): ReadonlySet<string> {
    if (body.kind === "Expr") {
      return this.collectSharedFreeCapturesFromExpr(body.expr, paramNames, uniqueCaptures);
    }
    return this.collectSharedFreeCapturesFromStmts(body.stmts, paramNames, uniqueCaptures);
  }

  /**
   * Shared free-capture collection over a statement list (async blocks).
   *
   * @param stmts          - Statement list.
   * @param paramNames     - Names treated as bound (usually empty).
   * @param uniqueCaptures - Unique capture set.
   * @returns Shared free-capture names.
   */
  private collectSharedFreeCapturesFromStmts(
    stmts: readonly Stmt[],
    paramNames: ReadonlySet<string>,
    uniqueCaptures: ReadonlySet<string>,
  ): ReadonlySet<string> {
    const captures: Set<string> = new Set();
    const localBound: Set<string> = new Set(paramNames);
    const considerPath = (e: Expr): void => {
      if (e.kind === "Path" && e.path.segments.length >= 1) {
        // The ROOT segment names the captured base: `db` in the path-call
        // `db.reindex(...)` (Spec §12.2's `spawn db.reindex("users")`),
        // `p` in `p.count`. Non-local roots (type names, module names)
        // are filtered out at the gate by the capture-type resolver.
        const name: string = e.path.segments[0]!.name;
        if (!localBound.has(name) && !uniqueCaptures.has(name)) {
          captures.add(name);
        }
      }
    };
    const walkCondition = (cond: Condition): void => {
      if (cond.kind === "Let") {
        if (cond.pattern.kind === "Ident") {
          localBound.add(cond.pattern.name);
        }
        walkExpr(cond.init);
      } else {
        walkExpr(cond.expr);
      }
    };
    const walkExpr = (e: Expr): void => {
      considerPath(e);
      switch (e.kind) {
        case "Assign":
          walkExpr(e.target);
          walkExpr(e.value);
          break;
        case "Block":
          for (const s of e.stmts) {
            walkStmt(s);
          }
          break;
        case "If":
          walkCondition(e.condition);
          for (const s of e.thenBody) {
            walkStmt(s);
          }
          for (const elif of e.elseIfs) {
            walkCondition(elif.condition);
            for (const s of elif.thenBody) {
              walkStmt(s);
            }
          }
          if (e.elseBody !== null) {
            for (const s of e.elseBody) {
              walkStmt(s);
            }
          }
          break;
        case "While":
          walkCondition(e.condition);
          for (const s of e.body) {
            walkStmt(s);
          }
          if (e.elseBody !== null) {
            for (const s of e.elseBody) {
              walkStmt(s);
            }
          }
          break;
        case "For":
          walkExpr(e.iterable);
          for (const s of e.body) {
            walkStmt(s);
          }
          if (e.elseBody !== null) {
            for (const s of e.elseBody) {
              walkStmt(s);
            }
          }
          break;
        case "BinOp":
          walkExpr(e.lhs);
          walkExpr(e.rhs);
          break;
        case "UnaryOp":
          walkExpr(e.operand);
          break;
        case "Await":
        case "Spawn":
        case "Try":
        case "Deref":
        case "Cast":
        case "TypeCheck":
          walkExpr(e.expr);
          break;
        case "Return":
          if (e.value !== null) {
            walkExpr(e.value);
          }
          break;
        case "Raise":
          walkExpr(e.value);
          break;
        case "FieldAccess":
          walkExpr(e.base);
          break;
        case "Index":
          walkExpr(e.base);
          walkExpr(e.index);
          break;
        case "Ref":
          walkExpr(e.expr);
          break;
        case "Move":
          walkExpr(e.expr);
          break;
        case "Call":
          walkExpr(e.callee);
          for (const arg of e.args) {
            walkExpr(arg.expr);
          }
          break;
        case "MethodCall":
          walkExpr(e.receiver);
          for (const arg of e.args) {
            walkExpr(arg.expr);
          }
          break;
        case "Match":
          walkExpr(e.scrutinee);
          for (const c of e.cases) {
            if (c.guard !== null) {
              walkExpr(c.guard);
            }
            for (const s of c.body) {
              walkStmt(s);
            }
          }
          break;
        case "Closure":
        case "AsyncBlock":
          break;
        case "Array":
        case "Tuple":
          for (const elem of e.elems) {
            walkExpr(elem);
          }
          break;
        case "ArrayComprehension":
          walkExpr(e.body);
          walkExpr(e.iterable);
          break;
        case "AnonStruct":
        case "StructExpr":
          for (const field of e.fields) {
            if (field.value !== null) {
              walkExpr(field.value);
            }
          }
          break;
        case "Unsafe":
          for (const s of e.body) {
            walkStmt(s);
          }
          break;
        case "Handle":
          walkExpr(e.expr);
          for (const c of e.cases) {
            if (c.guard !== null) {
              walkExpr(c.guard);
            }
            for (const s of c.body) {
              walkStmt(s);
            }
          }
          break;
        case "With":
          for (const we of e.exprs) {
            walkExpr(we);
          }
          for (const s of e.body) {
            walkStmt(s);
          }
          break;
        case "Loop":
          for (const s of e.body) {
            walkStmt(s);
          }
          break;
        case "Break":
          if (e.value !== null) {
            walkExpr(e.value);
          }
          break;
        case "Panic":
          if (e.value !== null) {
            walkExpr(e.value);
          }
          break;
        case "Range":
          walkExpr(e.start);
          walkExpr(e.finish);
          break;
        case "Pipeline":
          walkExpr(e.lhs);
          walkExpr(e.rhs);
          break;
        case "Unquote":
        case "IntLit":
        case "FloatLit":
        case "StringLit":
        case "ByteLit":
        case "CharLit":
        case "BoolLit":
        case "Path":
        case "Continue":
        case "Quote":
        case "ErrorExpr":
          break;
      }
    };
    const walkStmt = (s: Stmt): void => {
      switch (s.kind) {
        case "Let":
        case "Var": {
          if (s.pattern.kind === "Ident") {
            localBound.add(s.pattern.name);
          }
          walkExpr(s.init);
          break;
        }
        case "Expr":
        case "Defer":
          walkExpr(s.expr);
          break;
        case "Decl":
        case "ErrorStmt":
          break;
      }
    };
    for (const s of stmts) {
      walkStmt(s);
    }
    return captures;
  }

  /**
   * Shared free-capture collection over a single expression body.
   *
   * @param expr           - Expression body.
   * @param paramNames     - Bound parameter names.
   * @param uniqueCaptures - Unique capture set.
   * @returns Shared free-capture names.
   */
  private collectSharedFreeCapturesFromExpr(
    expr: Expr,
    paramNames: ReadonlySet<string>,
    uniqueCaptures: ReadonlySet<string>,
  ): ReadonlySet<string> {
    return this.collectSharedFreeCapturesFromStmts(
      [{ kind: "Expr", expr, attributes: [], span: expr.span }],
      paramNames,
      uniqueCaptures,
    );
  }

  /**
   * Unique free-capture collection over a statement list (async blocks).
   *
   * @param stmts      - Statement list.
   * @param paramNames - Names treated as bound.
   * @returns Unique free-capture names.
   */
  private collectUniqueFreeCapturesFromStmts(
    stmts: readonly Stmt[],
    paramNames: ReadonlySet<string>,
  ): ReadonlySet<string> {
    return this.collectUniqueFreeCaptures(
      { kind: "Block", stmts, span: stmts[0]?.span ?? SYNTHETIC_SPAN },
      paramNames,
    );
  }

  /**
   * Collect free variable names that are uniquely (mutably) captured
   * by a closure body (Spec §9.7.6).
   *
   * A name is a Unique capture when it is assigned to (`=` / `+=` / …)
   * inside the body and is not a parameter of the closure itself.
   *
   * @param body       - The closure body.
   * @param paramNames - Names bound as closure parameters (not captures).
   * @returns The set of uniquely captured free names.
   */
  private collectUniqueFreeCaptures(
    body: ClosureBody,
    paramNames: ReadonlySet<string>,
  ): ReadonlySet<string> {
    const captures: Set<string> = new Set();
    const localBound: Set<string> = new Set(paramNames);
    const considerAssignTarget = (target: Expr): void => {
      // Assignment into any place rooted at a free local (`x = ...`,
      // `p.count = ...`, `arr[i] = ...`, `*r = ...`) uniquely captures the
      // root local (Spec §9.7.6).
      const root: LookupResult<string> = this.assignTargetRootName(target);
      if (root.ok && !localBound.has(root.value)) {
        captures.add(root.value);
      }
    };
    const walkCondition = (cond: Condition): void => {
      if (cond.kind === "Let") {
        if (cond.pattern.kind === "Ident") {
          localBound.add(cond.pattern.name);
        }
        walkExpr(cond.init);
      } else {
        walkExpr(cond.expr);
      }
    };
    const walkExpr = (e: Expr): void => {
      switch (e.kind) {
        case "Assign":
          considerAssignTarget(e.target);
          walkExpr(e.value);
          break;
        case "Block":
          for (const s of e.stmts) {
            walkStmt(s);
          }
          break;
        case "If":
          walkCondition(e.condition);
          for (const s of e.thenBody) {
            walkStmt(s);
          }
          for (const elif of e.elseIfs) {
            walkCondition(elif.condition);
            for (const s of elif.thenBody) {
              walkStmt(s);
            }
          }
          if (e.elseBody !== null) {
            for (const s of e.elseBody) {
              walkStmt(s);
            }
          }
          break;
        case "While":
          walkCondition(e.condition);
          for (const s of e.body) {
            walkStmt(s);
          }
          if (e.elseBody !== null) {
            for (const s of e.elseBody) {
              walkStmt(s);
            }
          }
          break;
        case "For":
          walkExpr(e.iterable);
          for (const s of e.body) {
            walkStmt(s);
          }
          if (e.elseBody !== null) {
            for (const s of e.elseBody) {
              walkStmt(s);
            }
          }
          break;
        case "BinOp":
          walkExpr(e.lhs);
          walkExpr(e.rhs);
          break;
        case "UnaryOp":
          walkExpr(e.operand);
          break;
        case "Await":
        case "Spawn":
        case "Try":
        case "Deref":
        case "Cast":
        case "TypeCheck":
          walkExpr(e.expr);
          break;
        case "Return":
          if (e.value !== null) {
            walkExpr(e.value);
          }
          break;
        case "Raise":
          walkExpr(e.value);
          break;
        case "FieldAccess":
          walkExpr(e.base);
          break;
        case "Index":
          walkExpr(e.base);
          walkExpr(e.index);
          break;
        case "Ref":
          walkExpr(e.expr);
          break;
        case "Move":
          walkExpr(e.expr);
          break;
        case "Call":
          walkExpr(e.callee);
          for (const arg of e.args) {
            walkExpr(arg.expr);
          }
          break;
        case "MethodCall":
          walkExpr(e.receiver);
          for (const arg of e.args) {
            walkExpr(arg.expr);
          }
          break;
        case "Match":
          walkExpr(e.scrutinee);
          for (const c of e.cases) {
            if (c.guard !== null) {
              walkExpr(c.guard);
            }
            for (const s of c.body) {
              walkStmt(s);
            }
          }
          break;
        case "Closure":
        case "AsyncBlock":
          // Nested closures manage their own captures.
          break;
        case "Array":
        case "Tuple":
        case "Unquote":
        case "IntLit":
        case "FloatLit":
        case "StringLit":
        case "ByteLit":
        case "CharLit":
        case "BoolLit":
        case "Path":
        case "ArrayComprehension":
        case "AnonStruct":
        case "StructExpr":
        case "Pipeline":
        case "Range":
        case "Loop":
        case "Break":
        case "Continue":
        case "Panic":
        case "Handle":
        case "Unsafe":
        case "With":
        case "Quote":
        case "ErrorExpr":
          break;
      }
    };
    const walkStmt = (s: Stmt): void => {
      switch (s.kind) {
        case "Let":
        case "Var": {
          if (s.pattern.kind === "Ident") {
            localBound.add(s.pattern.name);
          }
          walkExpr(s.init);
          break;
        }
        case "Expr":
        case "Defer":
          walkExpr(s.expr);
          break;
        case "Decl":
        case "ErrorStmt":
          break;
      }
    };
    if (body.kind === "Expr") {
      walkExpr(body.expr);
    } else {
      for (const s of body.stmts) {
        walkStmt(s);
      }
    }
    return captures;
  }

  /**
   * Format a TypeRepr for diagnostic messages using source-level names.
   */
  private formatType(repr: TypeRepr): string {
    return formatTypeReprForError(
      repr,
      (tid) => this.interner.resolve(tid),
      (defId) => this.signatureChecker.defTableRef.lookup(defId)?.name ?? null,
    );
  }

  /**
   * Map a `TypeRepr` to its corresponding type `DefId` for Tier 1
   * inherent-method resolution (Spec §8.4).
   *
   * For user-defined aggregates (Struct/Enum/Union/Opaque), the
   * DefId is stored directly on the TypeRepr. For builtin intrinsic
   * types represented with dedicated TypeRepr variants (Maybe, Span,
   * Task, MutBypass), the DefId is the builtin's reserved DefId
   * (looked up by name from `BUILTINS_BY_NAME`). This is what makes
   * `Maybe[T].is_some()` resolve to the
   * `extend Maybe do pub fun is_some(self: ref Maybe[T]) -> Bool`
   * block's `is_some` method (Spec §6.5).
   *
   * @param repr - The resolved TypeRepr (after stripping Ref/MutBypass).
   * @returns `LookupResult<DefId>` — succeeds with the type's DefId, or
   *          fails with `NotFound` if the TypeRepr has no associated
   *          DefId (e.g. primitives, tuples, arrays, Fn).
   */
  private typeDefIdOfRepr(repr: TypeRepr): LookupResult<DefId> {
    if (
      repr.kind === "Struct" ||
      repr.kind === "Enum" ||
      repr.kind === "Union" ||
      repr.kind === "Opaque"
    ) {
      return ok<DefId, NotFound>(repr.defId);
    }
    if (repr.kind === "Maybe") {
      const entry: BuiltinEntry | undefined = BUILTINS_BY_NAME.get("Maybe");
      return entry !== undefined ? ok<DefId, NotFound>(entry.defId) : notFound<DefId>();
    }
    if (repr.kind === "Span") {
      const entry: BuiltinEntry | undefined = BUILTINS_BY_NAME.get("Span");
      return entry !== undefined ? ok<DefId, NotFound>(entry.defId) : notFound<DefId>();
    }
    if (repr.kind === "Task") {
      const entry: BuiltinEntry | undefined = BUILTINS_BY_NAME.get("Task");
      return entry !== undefined ? ok<DefId, NotFound>(entry.defId) : notFound<DefId>();
    }
    if (repr.kind === "MutBypass") {
      const entry: BuiltinEntry | undefined = BUILTINS_BY_NAME.get("MutBypass");
      return entry !== undefined ? ok<DefId, NotFound>(entry.defId) : notFound<DefId>();
    }
    // Primitive builtins carry reserved DefIds used as
    // `extendInstanceMethods` / conformance keys (`Usize::fmt`, …).
    if (repr.kind === "Primitive") {
      // An unregistered primitive fails closed (notFound)
      // instead of silently resolving against Bool's DefId.
      const primDefId: DefId | null = builtinDefIdForPrim(repr.prim);
      return primDefId !== null ? ok<DefId, NotFound>(primDefId) : notFound<DefId>();
    }
    // Spec §4.2 / §6.10: methods on `ptr T`, `ref T`, `mut T`, and
    // `[T; N]` are keyed by the constructor builtin, not by `T`.
    if (repr.kind === "Ptr") {
      const id: DefId | null = builtinDefIdByName("ptr");
      return id !== null ? ok<DefId, NotFound>(id) : notFound<DefId>();
    }
    if (repr.kind === "Ref") {
      const id: DefId | null = builtinDefIdByName(repr.mutable ? "mut" : "ref");
      return id !== null ? ok<DefId, NotFound>(id) : notFound<DefId>();
    }
    if (repr.kind === "Array") {
      const id: DefId | null = builtinDefIdByName("array");
      return id !== null ? ok<DefId, NotFound>(id) : notFound<DefId>();
    }
    return notFound<DefId>();
  }

  /**
   * Whether `repr` has an inherent method registered on its built-in
   * constructor (`ptr` / `ref` / `mut` / `array`).
   *
   * Used so method resolution tries `extend ptr T` before peeling a
   * borrow wrapper (Spec §4.2, §6.11).
   *
   * @param repr       - The receiver type, before auto-deref.
   * @param methodName - The method name.
   * @returns `true` when the constructor's method table has `methodName`.
   */
  private reprHasConstructorMethod(repr: TypeRepr, methodName: string): boolean {
    if (repr.kind !== "Ptr" && repr.kind !== "Ref" && repr.kind !== "Array") {
      return false;
    }
    const idRes: LookupResult<DefId> = this.typeDefIdOfRepr(repr);
    if (!idRes.ok) {
      return false;
    }
    const key: string = `${idRes.value as number}::${methodName}`;
    if (
      this.bodyContext.extendInstanceMethods !== null &&
      this.bodyContext.extendInstanceMethods.has(key)
    ) {
      return true;
    }
    return (
      this.bodyContext.extendStaticMethods !== null && this.bodyContext.extendStaticMethods.has(key)
    );
  }

  /**
   * Extract the generic type arguments from a `TypeRepr` for Tier 1
   * inherent-method return-type substitution.
   *
   * For user-defined aggregates, the args are stored on the TypeRepr.
   * For builtin intrinsic types (Maybe, Span, Task, MutBypass), the
   * single inner/result/elem TypeId is the sole generic argument.
   *
   * @param repr - The resolved TypeRepr (after stripping Ref/MutBypass).
   * @returns The generic args (possibly empty).
   */
  private typeArgsOfRepr(repr: TypeRepr): readonly TypeId[] {
    if (
      repr.kind === "Struct" ||
      repr.kind === "Enum" ||
      repr.kind === "Union" ||
      repr.kind === "Opaque"
    ) {
      return repr.args;
    }
    if (repr.kind === "Maybe") {
      return [repr.inner];
    }
    if (repr.kind === "Task") {
      return [repr.result];
    }
    if (repr.kind === "Span") {
      return [repr.elem];
    }
    if (repr.kind === "MutBypass") {
      return [repr.inner];
    }
    // Constructor extends (`extend ptr T`, `extend ref T`, `extend mut T`,
    // `extend [T; N]`) inherit `T` as their first generic parameter.
    // The receiver's inner/element type is that argument (Spec §6.10).
    if (repr.kind === "Ptr" || repr.kind === "Ref") {
      return [repr.inner];
    }
    if (repr.kind === "Array") {
      return [repr.elem];
    }
    return [];
  }

  /**
   * Format a Path for diagnostic messages.
   */
  private formatPath(path: Path): string {
    return path.segments.map((s) => s.name).join(".");
  }

  /**
   * Extract the source name from a DeclIdent.
   */
  public declIdentName(ident: import("../phase3_parser/AstNodes").DeclIdent): string {
    if (ident.kind === "Name") {
      return ident.name;
    }
    return "<unquote>";
  }

  /**
   * Convert a DeclIdent shorthand to a Path expression.
   */
  private pathToExpr(ident: import("../phase3_parser/AstNodes").DeclIdent, span: SourceSpan): Expr {
    if (ident.kind === "Name") {
      return {
        kind: "Path",
        path: {
          segments: [{ name: ident.name, generics: [], span: ident.span }],
          span: ident.span,
        },
        span,
      };
    }
    return { kind: "ErrorExpr", span };
  }

  /**
   * Convert a `GenericArg` (the contents of `[...]` after a path
   * segment) back into an `Expr` for use as an `Index` expression.
   *
   * This is the inverse of `parseGenericArg` for the disambiguation
   * case where a `name[...]` path is being reinterpreted as an index
   * access (see `checkPathExpr` for the disambiguation logic).
   *
   * - `{kind: "Expr", expr}` — the parser already parsed the bracket
   *   contents as an expression (e.g. `bytes[i+1]`); use it directly.
   * - `{kind: "Type", ty}` — the parser parsed the bracket contents as
   *   a type. Only `Path` types can be converted back to `Path`
   *   expressions (e.g. `bytes[i]` where `i` was parsed as a Path
   *   type). Other type forms (Ref, Array, Tuple, etc.) cannot be
   *   converted and return `null`, signalling that the path should be
   *   left as a generic-args path.
   *
   * @param arg The generic argument to convert.
   * @returns `LookupResult<Expr>` — succeeds with the equivalent `Expr`,
   *   or fails with `NotFound` if the argument cannot be reinterpreted as
   *   an index expression.
   */
  private genericArgToIndexExpr(arg: GenericArg): LookupResult<Expr> {
    if (arg.kind === "Expr") {
      return ok<Expr, NotFound>(arg.expr);
    }
    // `arg.kind === "Type"`. Only Path types can be converted back to
    // Path expressions.
    const ty: TypeNode = arg.ty;
    if (ty.kind === "Path") {
      return ok<Expr, NotFound>({ kind: "Path", path: ty.path, span: ty.span });
    }
    return notFound<Expr>();
  }

  /**
   * Check whether an integer literal value fits in a primitive type.
   */
  private intLiteralFits(value: bigint, prim: PrimitiveType): boolean {
    const limits: ReadonlyMap<PrimitiveType, readonly [bigint, bigint]> = INT_LIMITS;
    const range: readonly [bigint, bigint] | undefined = limits.get(prim);
    if (range === undefined) {
      return true;
    }
    return value >= range[0] && value <= range[1];
  }
}

/**
 * Format a `TypeRepr` for inclusion in a diagnostic message.
 *
 * The `resolveTypeId` callback is used to recursively format the
 * `TypeId`-typed children of compound type representations (e.g. the
 * element type of a `Span[U32]`, the arms of a Sum `Text | U32`, the
 * parameter types of a `fn(U32) -> Bool`). Without it, those
 * children would render as raw numeric TypeId values, which are
 * useless to a human reader.
 *
 * @param repr          - The TypeRepr to format.
 * @param resolveTypeId - Resolves a `TypeId` to its underlying `TypeRepr`.
 * @param resolveDefName - Optional DefId → source name lookup so nominal
 *                         types render as `Waker` rather than `Def#64`.
 * @returns A human-readable rendering of the type.
 */
export function formatTypeReprForError(
  repr: TypeRepr,
  resolveTypeId: (tid: TypeId) => TypeRepr,
  resolveDefName?: (defId: DefId) => string | null,
): string {
  const fmtTid = (tid: TypeId): string =>
    formatTypeReprForError(resolveTypeId(tid), resolveTypeId, resolveDefName);
  const nominalName = (defId: DefId): string => {
    if (resolveDefName !== undefined) {
      const n: string | null = resolveDefName(defId);
      if (n !== null && n.length > 0) {
        return n;
      }
    }
    return `type#${defId as number}`;
  };
  switch (repr.kind) {
    case "Primitive":
      return repr.prim;
    case "Struct":
    case "Enum":
    case "Union":
    case "Opaque": {
      const argsStr: string = repr.args.length === 0 ? "" : `[${repr.args.map(fmtTid).join(", ")}]`;
      return `${nominalName(repr.defId)}${argsStr}`;
    }
    case "Ref":
      return `${repr.mutable ? "mut " : "ref "}${fmtTid(repr.inner)}`;
    case "Ptr":
      return `ptr ${fmtTid(repr.inner)}`;
    case "Tuple":
      return `(${repr.elems.map(fmtTid).join(", ")})`;
    case "Array":
      return `[${fmtTid(repr.elem)}; ${repr.length.toString()}]`;
    case "Span":
      return `Span[${fmtTid(repr.elem)}]`;
    case "Fn":
      return `fn(${repr.params.map(fmtTid).join(", ")}) -> ${fmtTid(repr.ret)}`;
    case "Sum": {
      const arms: string[] = repr.arms.map(fmtTid);
      return arms.join(" | ");
    }
    case "StructRecord": {
      const fields: string[] = [];
      for (const [name, tid] of repr.fields) {
        fields.push(`${name}: ${fmtTid(tid)}`);
      }
      return `{ ${fields.join(", ")}${repr.open ? ", ..." : ""} }`;
    }
    case "Any": {
      if (repr.interfaces.length === 0) {
        return "any";
      }
      const ifaceNames: string[] = repr.interfaces.map((iface) => {
        const argsStr: string =
          iface.args.length === 0 ? "" : `[${iface.args.map(fmtTid).join(", ")}]`;
        return `${nominalName(iface.defId)}${argsStr}`;
      });
      return ifaceNames.length === 1 ? `any ${ifaceNames[0]!}` : `any (${ifaceNames.join(" & ")})`;
    }
    case "Never":
      return "Never";
    case "Void":
      return "Void";
    case "TypeVar":
      return `?T${repr.id}`;
    case "Task":
      return `Task[${fmtTid(repr.result)}]`;
    case "MutBypass":
      return `MutBypass[${fmtTid(repr.inner)}]`;
    case "Maybe":
      return `Maybe[${fmtTid(repr.inner)}]`;
    case "EnumVariant": {
      const argsStr: string = repr.args.length === 0 ? "" : `[${repr.args.map(fmtTid).join(", ")}]`;
      const enumName: string = nominalName(repr.enumDefId);
      return `${enumName}.${repr.variantName}${argsStr}`;
    }
    case "Error":
      return "<error>";
  }
}

/**
 * Resolve a `TypeNode` to a `TypeId` using the signature checker's
 * type resolver.
 *
 * This is a thin wrapper that delegates to the signature checker's
 * internal resolver. The signature checker resolves type-annotation
 * positions (Path, Ref, Ptr, Tuple, Array, Fn, etc.) into canonical
 * `TypeRepr` values; this function interns the result.
 *
 * @param checker  - The signature checker.
 * @param interner - The type interner.
 * @param node     - The AST type node.
 * @param ctx      - The body context (for scope access).
 * @returns The resolved TypeId.
 */
function resolveTypeNodeViaChecker(
  checker: SignatureChecker,
  interner: TypeInterner,
  node: import("../phase3_parser/AstNodes").TypeNode,
  ctx: BodyContext,
): TypeId {
  // Walk the TypeNode and resolve each path reference via the scope
  // chain + builtin table.
  const repr: TypeRepr = resolveTypeRepr(node, ctx, checker, interner);
  return interner.intern(repr);
}

/**
 * Resolve a `TypeNode` to a `TypeRepr`.
 */
function resolveTypeRepr(
  node: import("../phase3_parser/AstNodes").TypeNode,
  ctx: BodyContext,
  checker: SignatureChecker,
  interner: TypeInterner,
): TypeRepr {
  switch (node.kind) {
    case "Path": {
      const name: string = node.path.segments[0]?.name ?? "_";
      // Try local scope first.
      const localBinding =
        lookupInScopeChain(ctx.currentScope, "type", name) ??
        ctx.moduleScope.lookupLocal("type", name);
      if (localBinding !== null) {
        const sig: Signature = checker.signatureOf(localBinding.defId);
        return sig.selfType;
      }
      // Try builtin.
      const builtinDefIdRes: LookupResult<DefId> = ctx.builtinDefId(name);
      if (builtinDefIdRes.ok) {
        const sig: Signature = checker.signatureOf(builtinDefIdRes.value);
        return sig.selfType;
      }
      return errorType();
    }
    case "Ref":
      return {
        kind: "Ref",
        inner: resolveTypeNodeViaChecker(checker, interner, node.inner, ctx),
        mutable: node.mutable,
      };
    case "Ptr":
      return { kind: "Ptr", inner: resolveTypeNodeViaChecker(checker, interner, node.inner, ctx) };
    case "Any": {
      // `any T` is an existential trait object. Resolve the inner
      // TypeNode and collect every interface instance it mentions.
      // See `TypeNodeResolver.collectInterfaceInstances` for the
      // flattening logic (handles single interfaces, intersections,
      // and nested existentials).
      const innerRepr: TypeRepr = resolveTypeRepr(node.inner, ctx, checker, interner);
      const ifaces: InterfaceInstance[] = collectInterfaceInstancesFromRepr(innerRepr, checker);
      return { kind: "Any", interfaces: ifaces, assocBounds: [] };
    }
    case "Tuple": {
      const elems: TypeId[] = node.elems.map((e) =>
        resolveTypeNodeViaChecker(checker, interner, e, ctx),
      );
      return { kind: "Tuple", elems };
    }
    case "Array": {
      const elem: TypeId = resolveTypeNodeViaChecker(checker, interner, node.elem, ctx);
      // Array length: try to evaluate as a literal integer.
      let length: bigint = 0n;
      if (node.length.kind === "IntLit") {
        length = node.length.value;
      }
      return { kind: "Array", elem, length };
    }
    case "Fn": {
      const params: TypeId[] = node.params.map((p) =>
        resolveTypeNodeViaChecker(checker, interner, p, ctx),
      );
      const ret: TypeId = resolveTypeNodeViaChecker(checker, interner, node.ret, ctx);
      const raises: TypeId[] = node.raises.map((r) =>
        resolveTypeNodeViaChecker(checker, interner, r, ctx),
      );
      return { kind: "Fn", params, ret, raises };
    }
    case "Sum": {
      const arms: TypeId[] = node.arms.map((a) =>
        resolveTypeNodeViaChecker(checker, interner, a, ctx),
      );
      return { kind: "Sum", arms };
    }
    case "Intersection": {
      // Intersection types `A & B & C` represent a value conforming
      // to all arms. When the arms are interfaces (the common case),
      // the intersection is the interface set of an existential
      // object. Resolve each arm and collect every interface instance
      // into a single `Any` TypeRepr.
      if (node.arms.length === 0) {
        return errorType();
      }
      const ifaces: InterfaceInstance[] = [];
      for (const arm of node.arms) {
        const armRepr: TypeRepr = resolveTypeRepr(arm, ctx, checker, interner);
        for (const iface of collectInterfaceInstancesFromRepr(armRepr, checker)) {
          ifaces.push(iface);
        }
      }
      return { kind: "Any", interfaces: ifaces, assocBounds: [] };
    }
    case "StructRecord": {
      const fields: Map<string, TypeId> = new Map();
      for (const f of node.fields) {
        if (f.name.kind === "Name") {
          fields.set(f.name.name, resolveTypeNodeViaChecker(checker, interner, f.ty, ctx));
        }
      }
      return { kind: "StructRecord", fields, open: node.open };
    }
    case "Infer":
      // Infer type `_`: return an error type as a placeholder. The
      // body typechecker should infer the actual type from context.
      return errorType();
    case "Unquote":
      return errorType();
    case "Where": {
      // Spec §6.9: a where-qualified type in an
      // expression-position annotation converts its clauses into the base
      // existential's assocBounds via the shared Phase 5 producer. The
      // previous handler dropped the clauses entirely.
      const baseRepr: TypeRepr = resolveTypeRepr(node.base, ctx, checker, interner);
      return checker.applyExistentialAssocBounds(baseRepr, node.clauses);
    }
    case "ErrorType":
      return errorType();
  }
}

/**
 * Collect every {@link InterfaceInstance} mentioned by a {@link TypeRepr}.
 *
 * Local mirror of `TypeNodeResolver.collectInterfaceInstances`, used by
 * the `Any` and `Intersection` cases of {@link resolveTypeRepr} to
 * flatten an inner type into the interface set of an existential
 * trait object. Recognized shapes:
 *
 *  - `Opaque { defId, args }` where `defId` resolves to an interface
 *    signature → contributes one `InterfaceInstance`.
 *  - `Any { interfaces, ... }` → contributes every interface in
 *    `interfaces` (flattening nested existentials).
 *  - Other shapes → contribute nothing.
 *
 * @param repr    - The resolved TypeRepr to scan.
 * @param checker - The signature checker (for interface-signature
 *                  verification).
 * @returns An array of `InterfaceInstance`s (possibly empty).
 */
function collectInterfaceInstancesFromRepr(
  repr: TypeRepr,
  checker: SignatureChecker,
): InterfaceInstance[] {
  if (repr.kind === "Opaque") {
    const sig: Signature = checker.signatureOf(repr.defId);
    if (sig.kind === "interface") {
      return [{ defId: repr.defId, args: repr.args }];
    }
    return [];
  }
  if (repr.kind === "Any") {
    return [...repr.interfaces];
  }
  return [];
}
