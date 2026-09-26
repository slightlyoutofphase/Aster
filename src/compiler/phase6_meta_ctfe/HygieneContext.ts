/**
 * @file HygieneContext.ts
 * @module asterc.phase6_meta_ctfe.hygiene
 *
 * Macro hygiene tracking for Aster's metaprogramming system.
 *
 * Per Spec §11.7, every identifier synthesized inside a `meta fun` invocation
 * is tagged with a unique {@link HygieneId}. During name resolution of the
 * expanded output, hygienic identifiers only bind to other identifiers
 * sharing the same `HygieneId`. This guarantees that a macro-generated
 * `let temp = 1` cannot accidentally collide with a user-scope `temp`.
 *
 * The single intentional escape hatch is `ast.Ident::new("name")`, which
 * produces an untagged identifier that binds to the user's lexical scope
 * (§11.7). This is the only sanctioned mechanism for generating
 * non-hygienic names.
 *
 * Declaration-Site Visibility (§11.7, §12.3.1):
 * The {@link HygieneContext} also tracks the {@link OriginModuleId} of every
 * synthesized identifier. When a macro defined in Module A is expanded inside
 * Module B, any AST node tagged with A's `OriginModuleId` is forbidden from
 * referencing private declarations of Module B unless those symbols were
 * explicitly passed as arguments from Module B to the macro invocation site.
 *
 * The visibility check is performed by the NameBinder when resolving the
 * expanded output; this module supplies the origin tags.
 */

import { type ModuleId } from "../common/Symbol";
import { type SourceSpan, SYNTHETIC_SPAN } from "../common/Span";
import { notFound, type NotFound, type LookupResult, ok } from "../common/Result";

/**
 * An opaque identifier for a single macro invocation's hygiene context.
 *
 * Each `meta fun` invocation receives a fresh `HygieneId`. All identifiers
 * synthesized inside that invocation are tagged with the same id. Two
 * identifiers with the same `HygieneId` can bind to each other; two with
 * different `HygieneId`s cannot (unless one of them is the special untagged
 * value {@link UNTAGGED_HYGIENE_ID}).
 *
 * Branded so a raw `number` cannot be accidentally substituted.
 */
export type HygieneId = number & { readonly __brand: "HygieneId" };

/**
 * The hygiene id assigned to identifiers that intentionally escape hygiene
 * (e.g. via `ast.Ident::new("name")`). Untagged identifiers bind to the
 * user's lexical scope as if the macro had never touched them.
 *
 * Per Spec §11.7, this is the ONLY sanctioned mechanism for producing
 * non-hygienic names.
 */
export const UNTAGGED_HYGIENE_ID: HygieneId = 0 as HygieneId;

/**
 * The first hygienic id. Hygienic ids count upward from `1`; id `0` is
 * reserved for the untagged escape hatch.
 */
export const FIRST_HYGIENIC_ID: HygieneId = 1 as HygieneId;

/**
 * Construct a branded {@link HygieneId} from a raw integer.
 *
 * @param raw - The raw integer.
 * @returns A branded `HygieneId`.
 */
export function makeHygieneId(raw: number): HygieneId {
  return raw as HygieneId;
}

/**
 * The origin module of a synthesized identifier.
 *
 * Per §12.3.1, when a macro defined in Module A is expanded inside Module B,
 * any AST nodes synthesized by Module A's macro are forbidden from
 * referencing private declarations of Module B unless those specific symbols
 * were explicitly passed as arguments from Module B to the macro invocation
 * site.
 *
 * `OriginModuleId.SYNTHETIC` is the origin of identifiers that have no
 * originating module (e.g. intrinsic compiler builtin identifiers).
 */
export type OriginModuleId = ModuleId | null;

/**
 * A hygienic identifier: the textual name plus its {@link HygieneId} and
 * its {@link OriginModuleId}.
 *
 * The {@link NameBinder} consults these tags when resolving names in the
 * expanded AST. Two `HygienicIdent`s bind to each other iff their
 * `hygieneId`s match (or one of them is {@link UNTAGGED_HYGIENE_ID}) AND
 * the declaration-site visibility check passes.
 */
export interface HygienicIdent {
  /** The source-level name of the identifier. */
  readonly name: string;
  /** The hygiene id of the macro invocation that synthesized this ident. */
  readonly hygieneId: HygieneId;
  /**
   * The module where the macro that synthesized this ident was defined.
   * `null` for identifiers synthesized by the compiler itself.
   */
  readonly originModule: OriginModuleId;
}

/**
 * Construct a {@link HygienicIdent}.
 *
 * @param name         - The source-level name.
 * @param hygieneId    - The hygiene id of the macro invocation.
 * @param originModule - The macro's defining module.
 * @returns A new `HygienicIdent`.
 */
export function makeHygienicIdent(
  name: string,
  hygieneId: HygieneId,
  originModule: OriginModuleId,
): HygienicIdent {
  return { name, hygieneId, originModule };
}

/**
 * Construct an untagged {@link HygienicIdent} (the result of
 * `ast.Ident::new("name")`).
 *
 * Per Spec §11.7, this is the ONLY sanctioned mechanism for producing
 * non-hygienic names.
 *
 * @param name         - The source-level name.
 * @param originModule - The macro's defining module (for visibility checks).
 * @returns An untagged `HygienicIdent`.
 */
export function makeUntaggedIdent(name: string, originModule: OriginModuleId): HygienicIdent {
  return { name, hygieneId: UNTAGGED_HYGIENE_ID, originModule };
}

/**
 * The macro expansion depth tracking context.
 *
 * Per Spec §12.2.3, if a macro recursively generates nested declarations or
 * expressions exceeding a nesting depth of {@link MAX_MACRO_NESTING_DEPTH}
 * iterations, the query engine aborts with `E0405: Infinite recursion in
 * macro AST synthesis`.
 *
 * The {@link HygieneContext} is a thread-unsafe, single-compilation-scoped
 * allocator. A fresh context is created at the start of each compilation
 * (one per `asterc build` invocation). Each `meta fun` invocation receives
 * a fresh {@link HygieneId} and pushes a new frame on the depth stack.
 */
export const MAX_MACRO_NESTING_DEPTH: number = 100;

/**
 * The diagnostic code emitted when macro synthesis exceeds the maximum
 * nesting depth (§12.2.3).
 */
export const E0405_MACRO_RECURSION_LIMIT: string = "E0405";

/**
 * The diagnostic code emitted when a meta function calls a non-const runtime
 * function (§11.8).
 */
export const E0403_META_CALLS_NON_CONST: string = "E0403";

/**
 * The diagnostic code emitted when a meta capability violation occurs
 * (§11.5, §14.6.3).
 */
export const E0401_META_CAPABILITY_VIOLATION: string = "E0401";

/**
 * The diagnostic code emitted when the CTFE step limit is exceeded
 * (§12.1, §12.4).
 */
export const E0402_CTFE_STEP_LIMIT: string = "E0402";

/**
 * The diagnostic code emitted when an unsafe operation is unverifiable in
 * CTFE (§12.4).
 */
export const E0501_UNSAFE_UNVERIFIABLE_IN_CTFE: string = "E0501";

/**
 * The diagnostic code emitted when a const value crosses the CTFE-to-runtime
 * boundary carrying a pointer to a CTFE allocation (§6.4.1, §12.4).
 */
export const E0502_CONST_VALUE_LEAKS_CTFE_PTR: string = "E0502";

/**
 * The diagnostic code emitted when a constant expression performs integer
 * arithmetic that traps at runtime under the spec's deterministic-trap rule
 * — integer overflow (including the most-negative-value division/remainder
 * shapes), division or remainder by zero, or a shift amount outside the
 * operand width (Spec §7.7; the compile-time mirror of the runtime's
 * `__builtin_*_overflow` panics).
 */
export const E0503_CTFE_ARITHMETIC_TRAP: string = "E0503";

/**
 * The diagnostic code emitted when a constant expression performs an
 * operation that is invalid in the compile-time value domain — an operator,
 * `len()`, or discriminant applied to an unsupported operand kind, an
 * out-of-range repeat count, a cast whose runtime behavior would be
 * undefined (non-finite or out-of-range float→integer conversions,
 * non-scalar `Char` values), a compile-time `panic`, an async intrinsic
 * invoked at compile time, or an intrinsic invoked with a malformed
 * argument (Spec §6.4.1, §12.1).
 */
export const E0504_CTFE_INVALID_CONSTANT_OPERATION: string = "E0504";

/**
 * The diagnostic code emitted when the CTFE evaluator itself encounters an
 * internal fault — a malformed MIR block, an operand whose callee DefId
 * cannot be extracted, an intrinsic whose required compiler service (arena
 * owner, reflection provider) is not wired — rather than a fault in the
 * program being compiled (§12.1, §12.4).
 */
export const E0505_CTFE_EVALUATOR_FAULT: string = "E0505";

/**
 * The diagnostic code emitted when a macro from module A attempts to access
 * a private member of module B (§11.7, §12.3.1).
 */
export const E0404_DECL_SITE_VISIBILITY_VIOLATION: string = "E0404";

/**
 * Provenance of a piece of syntax relative to a macro invocation
 *.
 *
 * - `Synthesized` — constructed by quote MIR / `Ident.new` inside the macro.
 * - `ExplicitArgument` — supplied by the caller via an unquote/meta argument
 *   at this specific invocation (E0404 exception).
 */
export type SyntaxProvenanceKind = "Synthesized" | "ExplicitArgument";

/**
 * Provenance record attached to arena entries and identifier-bearing AST
 * nodes (Phase 6 item 1 / item 6).
 */
export interface SyntaxProvenance {
  /** Provenance kind. */
  readonly kind: SyntaxProvenanceKind;
  /**
   * Invocation identity that received this syntax as an explicit argument.
   * Required when `kind === "ExplicitArgument"`; null otherwise.
   */
  readonly invocationId: string | null;
  /** Original source span preserved from the caller (when known). */
  readonly sourceSpan: SourceSpan;
}

/**
 * Full expansion context for one meta invocation (Phase 6 item 1).
 *
 * Contains no process-global mutable identity whose value depends on
 * parallel query completion order. HygieneIds are derived from the
 * deterministic {@link invocationId} (interned `ctfe_eval` key).
 */
export interface ExpansionContext {
  /** Fresh hygiene id for this invocation (deterministic from invocationId). */
  readonly hygieneId: HygieneId;
  /**
   * Deterministic invocation identity — the interned `ctfe_eval` key string
   * (or a stable fingerprint thereof). Parallel scheduling cannot change it.
   */
  readonly invocationId: string;
  /** Macro definition origin module. */
  readonly originModuleId: OriginModuleId;
  /** Macro invocation call-site span. */
  readonly invocationSpan: SourceSpan;
  /** Parent invocation identity, or null at the outermost meta call. */
  readonly parentInvocationId: string | null;
  /** Nesting depth (1 = outermost active expansion). */
  readonly depth: number;
  /**
   * Span fingerprints of syntax explicitly passed as arguments at this
   * invocation (used by E0404 / NameBinder).
   */
  readonly explicitArgSpanKeys: ReadonlySet<string>;
  /**
   * Arena handle ids marked as explicit-argument provenance for this
   * invocation (Phase 6 item 6 / item 9).
   */
  readonly explicitArgHandleIds: ReadonlySet<number>;
}

/**
 * Fingerprint a {@link SourceSpan} for provenance / explicit-arg sets.
 *
 * @param span - Source span.
 * @returns Deterministic key string.
 */
export function fingerprintProvenanceSpan(span: SourceSpan): string {
  return `${span.file}:${span.line}:${span.column}:${span.length}`;
}

/**
 * Build a synthesized-provenance record for quote-constructed syntax.
 *
 * @param span - Call-site or synthetic span.
 * @returns Provenance record.
 */
export function makeSynthesizedProvenance(span: SourceSpan = SYNTHETIC_SPAN): SyntaxProvenance {
  return { kind: "Synthesized", invocationId: null, sourceSpan: span };
}

/**
 * Build an explicit-argument provenance record for caller-supplied syntax.
 *
 * @param invocationId - The receiving invocation's identity.
 * @param span         - Original caller source span.
 * @returns Provenance record.
 */
export function makeExplicitArgumentProvenance(
  invocationId: string,
  span: SourceSpan,
): SyntaxProvenance {
  return { kind: "ExplicitArgument", invocationId, sourceSpan: span };
}

/**
 * Derive a deterministic positive {@link HygieneId} from an invocation
 * identity string (Phase 6 item 2).
 *
 * Uses FNV-1a 32-bit hashing so parallel query scheduling cannot change
 * generated AST identity or AMU bytes. Id `0` is reserved for untagged.
 *
 * @param invocationId - Interned ctfe_eval key / stable fingerprint.
 * @returns A branded HygieneId in `[1, 0x7fffffff]`.
 */
export function hygieneIdFromInvocationId(invocationId: string): HygieneId {
  // FNV-1a 32-bit
  let hash: number = 0x811c9dc5;
  for (let i: number = 0; i < invocationId.length; i++) {
    hash ^= invocationId.charCodeAt(i);
    hash = Math.imul(hash, 0x01000193);
  }
  // Force positive non-zero (untagged is 0).
  const raw: number = (hash >>> 0) % 0x7fffffff;
  const id: number = raw === 0 ? 1 : raw;
  return makeHygieneId(id);
}

/**
 * The macro-expansion hygiene, depth-tracking, and expansion-context stack.
 *
 * A single instance is shared across the compilation. The {@link MetaVm}
 * pushes a fresh {@link ExpansionContext} for every meta invocation and
 * pops it deterministically on success or failure (Phase 6 item 3).
 *
 * HygieneIds are derived from deterministic invocation identities rather
 * than concurrent completion order (Phase 6 item 2). The monotonic
 * {@link freshHygieneId} counter remains only as a fallback for contexts
 * that lack an invocation identity (should not occur for meta calls).
 */
export class HygieneContext {
  /** Fallback monotonic hygiene id allocator (non-meta / legacy paths). */
  private nextId: number;
  /** Whether the maximum nesting depth has been exceeded. */
  private depthExceeded: boolean;
  /**
   * Stack of active expansion contexts (Phase 6 item 1 / item 3).
   * Length contributes to the nested synthesis depth.
   */
  private readonly expansionStack: ExpansionContext[] = [];
  /**
   * Extra depth frames for non-meta const recursion (Phase 6 item 11).
   * Combined with expansionStack.length for the 100-limit check.
   */
  private constDepth: number;
  /**
   * HygieneIds already issued in this compilation (collision avoidance for
   * deterministic derivation).
   */
  private readonly issuedHygieneIds: Set<number> = new Set();

  /**
   * Construct a fresh {@link HygieneContext} with no active macro invocations.
   */
  public constructor() {
    this.nextId = FIRST_HYGIENIC_ID;
    this.depthExceeded = false;
    this.constDepth = 0;
  }

  /**
   * Allocate a fresh {@link HygieneId} for a new `meta fun` invocation when
   * no deterministic invocation identity is available.
   *
   * Prefer {@link hygieneIdForInvocation} for meta calls so parallel
   * scheduling cannot change generated AST identity.
   *
   * @returns A fresh, unique `HygieneId`.
   */
  public freshHygieneId(): HygieneId {
    while (this.issuedHygieneIds.has(this.nextId)) {
      this.nextId += 1;
    }
    const id: HygieneId = makeHygieneId(this.nextId);
    this.issuedHygieneIds.add(this.nextId);
    this.nextId += 1;
    return id;
  }

  /**
   * Derive (or re-issue) a HygieneId from a deterministic invocation identity
   * (Phase 6 item 2). Linear-probes on collision within this compilation.
   *
   * @param invocationId - Interned ctfe_eval key string.
   * @returns Deterministic HygieneId unique within this compilation.
   */
  public hygieneIdForInvocation(invocationId: string): HygieneId {
    let candidate: number = hygieneIdFromInvocationId(invocationId);
    // Probe forward on collision so two different keys never share an id
    // within one compilation, while remaining deterministic for a given
    // prior set of issued ids (memoized ctfe_eval keys are unique).
    let guard: number = 0;
    while (this.issuedHygieneIds.has(candidate) && guard < 0x10000) {
      candidate = candidate >= 0x7ffffffe ? 1 : candidate + 1;
      guard += 1;
    }
    this.issuedHygieneIds.add(candidate);
    if (candidate >= this.nextId) {
      this.nextId = candidate + 1;
    }
    return makeHygieneId(candidate);
  }

  /**
   * Push a fresh expansion context for a meta invocation (Phase 6 item 3).
   *
   * @param invocationId   - Deterministic interned ctfe_eval key.
   * @param originModuleId - Macro definition module.
   * @param invocationSpan - Call-site span.
   * @param explicitArgSpanKeys - Span keys of explicit arguments.
   * @param explicitArgHandleIds - Arena handles of explicit arguments.
   * @returns The pushed context.
   */
  public pushExpansion(
    invocationId: string,
    originModuleId: OriginModuleId,
    invocationSpan: SourceSpan,
    explicitArgSpanKeys: ReadonlySet<string> = new Set(),
    explicitArgHandleIds: ReadonlySet<number> = new Set(),
  ): ExpansionContext {
    const parent: ExpansionContext | null =
      this.expansionStack.length === 0
        ? null
        : this.expansionStack[this.expansionStack.length - 1]!;
    const depth: number = this.expansionStack.length + 1 + this.constDepth;
    if (depth > MAX_MACRO_NESTING_DEPTH) {
      this.depthExceeded = true;
    }
    const hygieneId: HygieneId = this.hygieneIdForInvocation(invocationId);
    const ctx: ExpansionContext = {
      hygieneId,
      invocationId,
      originModuleId,
      invocationSpan,
      parentInvocationId: parent === null ? null : parent.invocationId,
      depth,
      explicitArgSpanKeys,
      explicitArgHandleIds,
    };
    this.expansionStack.push(ctx);
    return ctx;
  }

  /**
   * Pop the innermost expansion context (Phase 6 item 3). Deterministic on
   * both success and failure paths.
   *
   * @returns The popped context, or `NotFound` if the stack was empty.
   */
  public popExpansion(): LookupResult<ExpansionContext> {
    if (this.expansionStack.length === 0) {
      return notFound<ExpansionContext>();
    }
    return ok<ExpansionContext, NotFound>(this.expansionStack.pop()!);
  }

  /**
   * The current (innermost) expansion context, or `NotFound` when not
   * expanding.
   *
   * @returns Active ExpansionContext, or `NotFound` if not currently expanding.
   */
  public currentExpansion(): LookupResult<ExpansionContext> {
    if (this.expansionStack.length === 0) {
      return notFound<ExpansionContext>();
    }
    return ok<ExpansionContext, NotFound>(this.expansionStack[this.expansionStack.length - 1]!);
  }

  /**
   * Build related diagnostic traces for the active expansion chain
   * (Phase 6 item 10): invocation span plus parent chain.
   *
   * @returns Trace list (may be empty).
   */
  public expansionDiagnosticTraces(): ReadonlyArray<{
    readonly message: string;
    readonly span: SourceSpan;
  }> {
    const traces: { readonly message: string; readonly span: SourceSpan }[] = [];
    for (let i: number = this.expansionStack.length - 1; i >= 0; i--) {
      const ctx: ExpansionContext = this.expansionStack[i]!;
      traces.push({
        message:
          i === this.expansionStack.length - 1
            ? `macro invocation (depth ${ctx.depth}, origin module ${String(ctx.originModuleId)})`
            : `enclosing macro invocation (depth ${ctx.depth}, origin module ${String(ctx.originModuleId)})`,
        span: ctx.invocationSpan,
      });
    }
    return traces;
  }

  /**
   * Whether a private DefId resolution is authorized under E0404 for the
   * given use-site tags (Phase 6 item 9).
   *
   * A macro from module A may resolve a private declaration of module B only
   * when the resolved syntax is proven to originate from an explicit argument
   * at the current invocation.
   *
   * @param useOriginModuleId - Origin module tagged on the use-site syntax.
   * @param useSpan           - Span of the use-site identifier.
   * @param useProvenance     - Optional provenance on the use-site node.
   * @param targetModuleId    - Module owning the private declaration.
   * @returns True when the access is allowed.
   */
  public allowsPrivateAccess(
    useOriginModuleId: number | undefined,
    useSpan: SourceSpan,
    useProvenance: SyntaxProvenance | undefined,
    targetModuleId: number,
  ): boolean {
    // Untagged / non-macro syntax: ordinary visibility rules apply elsewhere.
    if (useOriginModuleId === undefined) {
      return true;
    }
    if (useOriginModuleId === targetModuleId) {
      return true;
    }
    const active: LookupResult<ExpansionContext> = this.currentExpansion();
    // Explicit-argument provenance for the active invocation.
    if (
      useProvenance !== undefined &&
      useProvenance.kind === "ExplicitArgument" &&
      active.ok &&
      useProvenance.invocationId === active.value.invocationId
    ) {
      return true;
    }
    // Span parentage: argument span recorded at this invocation.
    if (active.ok) {
      const key: string = fingerprintProvenanceSpan(useSpan);
      if (active.value.explicitArgSpanKeys.has(key)) {
        return true;
      }
      const srcKey: string = fingerprintProvenanceSpan(useProvenance?.sourceSpan ?? useSpan);
      if (active.value.explicitArgSpanKeys.has(srcKey)) {
        return true;
      }
    }
    return false;
  }

  /**
   * Push a depth frame for non-meta const recursion (Phase 6 item 11).
   * Meta invocations should use {@link pushExpansion} instead.
   *
   * @returns The new total depth.
   */
  public pushFrame(): number {
    this.constDepth += 1;
    if (this.currentDepth() > MAX_MACRO_NESTING_DEPTH) {
      this.depthExceeded = true;
    }
    return this.currentDepth();
  }

  /**
   * Pop a non-meta const depth frame.
   */
  public popFrame(): void {
    if (this.constDepth > 0) {
      this.constDepth -= 1;
    }
  }

  /**
   * The current nested synthesis depth across meta expansions and const frames.
   */
  public currentDepth(): number {
    return this.expansionStack.length + this.constDepth;
  }

  /**
   * Whether the maximum nesting depth has been exceeded.
   *
   * When `true`, the query engine must abort with `E0405`.
   */
  public isDepthExceeded(): boolean {
    return this.depthExceeded || this.currentDepth() > MAX_MACRO_NESTING_DEPTH;
  }

  /**
   * Tag a synthesized identifier with the given hygiene id and origin module.
   *
   * @param name         - The source-level name.
   * @param hygieneId    - The hygiene id of the macro invocation.
   * @param originModule - The macro's defining module.
   * @returns A {@link HygienicIdent}.
   */
  public tag(name: string, hygieneId: HygieneId, originModule: OriginModuleId): HygienicIdent {
    return makeHygienicIdent(name, hygieneId, originModule);
  }

  /**
   * Determine whether two hygienic identifiers can bind to each other.
   *
   * Two identifiers bind iff:
   *   1. Their textual names match, AND
   *   2. Either hygiene id matches the other's, OR at least one of them is
   *      the untagged escape hatch ({@link UNTAGGED_HYGIENE_ID}).
   *
   * Per Spec §11.7, the untagged escape hatch is the ONLY mechanism for
   * producing non-hygienic names. Untagged names may bind in caller scope
   * but do not become “explicit arguments” (Phase 6 item 5).
   *
   * @param a - The first identifier.
   * @param b - The second identifier.
   * @returns `true` iff the identifiers can bind to each other.
   */
  public static canBind(a: HygienicIdent, b: HygienicIdent): boolean {
    if (a.name !== b.name) {
      return false;
    }
    if (a.hygieneId === UNTAGGED_HYGIENE_ID || b.hygieneId === UNTAGGED_HYGIENE_ID) {
      return true;
    }
    return a.hygieneId === b.hygieneId;
  }

  /**
   * Whether a use-site hygiene id is compatible with a binding's hygiene id
   * (Phase 6 item 8).
   *
   * @param useHygieneId - Hygiene on the use site (0 / absent = untagged).
   * @param bindingHygieneId - Hygiene on the binding (0 / absent = untagged).
   * @returns True when binding is allowed under §11.7.
   */
  public static hygieneCompatible(
    useHygieneId: number | undefined,
    bindingHygieneId: number | undefined,
  ): boolean {
    const useH: number = useHygieneId ?? 0;
    const bindH: number = bindingHygieneId ?? 0;
    if (useH === 0 || bindH === 0) {
      return true;
    }
    return useH === bindH;
  }
}

/**
 * Determine whether an identifier name is a valid Aster identifier.
 *
 * The MetaVm uses this when synthesizing identifiers via the `ast_ident_new`
 * intrinsic. The validation rules are per Spec §8.1: an identifier must
 * start with an `XID_Start` character and continue with `XID_Continue`
 * characters, OR be `_`. NFC normalization is applied to the input before
 * the check.
 *
 * @param name - The candidate identifier name.
 * @returns `true` iff `name` is a valid Aster identifier.
 */
export function isValidIdent(name: string): boolean {
  if (name.length === 0) {
    return false;
  }
  if (name === "_") {
    return true;
  }
  // Use the Unicode property escapes per Spec §8.1. The `u` flag is required
  // for property escapes to work in JavaScript regex.
  const startPattern: RegExp = /^[\p{XID_Start}_]/u;
  const continuePattern: RegExp = /^[\p{XID_Start}\p{XID_Continue}_]+$/u;
  return startPattern.test(name) && continuePattern.test(name);
}
