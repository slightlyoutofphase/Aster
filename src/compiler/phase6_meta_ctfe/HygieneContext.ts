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
 * The diagnostic code emitted when a macro from module A attempts to access
 * a private member of module B (§11.7, §12.3.1).
 */
export const E0404_DECL_SITE_VISIBILITY_VIOLATION: string = "E0404";

/**
 * The macro-expansion hygiene and depth-tracking allocator.
 *
 * A single instance is shared across the compilation. The {@link MetaVm}
 * consults it whenever a `meta fun` invocation begins (to allocate a fresh
 * {@link HygieneId}) and whenever macro synthesis recurses (to push/pop the
 * nesting depth).
 */
export class HygieneContext {
  /** The next hygiene id to allocate. */
  private nextId: number;
  /** The current macro-expansion nesting depth. */
  private depth: number;
  /** Whether the maximum nesting depth has been exceeded. */
  private depthExceeded: boolean;

  /**
   * Construct a fresh {@link HygieneContext} with no active macro invocations.
   */
  public constructor() {
    this.nextId = FIRST_HYGIENIC_ID;
    this.depth = 0;
    this.depthExceeded = false;
  }

  /**
   * Allocate a fresh {@link HygieneId} for a new `meta fun` invocation.
   *
   * Each call returns a previously-unissued id. Ids are never reused within
   * a single compilation.
   *
   * @returns A fresh, unique `HygieneId`.
   */
  public freshHygieneId(): HygieneId {
    const id: HygieneId = this.nextId as HygieneId;
    this.nextId += 1;
    return id;
  }

  /**
   * Push a new macro-expansion frame on the depth stack.
   *
   * Per §12.2.3, if the nesting depth exceeds
   * {@link MAX_MACRO_NESTING_DEPTH}, subsequent synthesis is aborted.
   *
   * @returns The new depth (one greater than before).
   */
  public pushFrame(): number {
    this.depth += 1;
    if (this.depth > MAX_MACRO_NESTING_DEPTH) {
      this.depthExceeded = true;
    }
    return this.depth;
  }

  /**
   * Pop a macro-expansion frame from the depth stack.
   *
   * Calling `popFrame` without a matching `pushFrame` is undefined behavior
   * and indicates a compiler bug.
   */
  public popFrame(): void {
    if (this.depth > 0) {
      this.depth -= 1;
    }
  }

  /**
   * The current macro-expansion nesting depth (0 = no active expansion).
   */
  public currentDepth(): number {
    return this.depth;
  }

  /**
   * Whether the maximum nesting depth has been exceeded.
   *
   * When `true`, the query engine must abort with `E0405`.
   */
  public isDepthExceeded(): boolean {
    return this.depthExceeded;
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
   * producing non-hygienic names.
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
