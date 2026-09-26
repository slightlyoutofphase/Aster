/**
 * @file UsingConformMasks.ts
 * @module asterc.phase4_resolve.using_conform_masks
 *
 * `using conform` lexical mask infrastructure (Master Plan §15.1 #4,
 * §15.3; Spec §11.4.2 #4, §11.4.6 #4).
 *
 * Per Spec §11.4.2 (Strict Unambiguous Priority), when `|W_match| > 1`
 * for a `(T, I)` query the compiler emits `E0801` — it never guesses.
 * The ONLY recovery path is the developer's explicit
 * `using conform Path to I` directive at the conflict site, which
 * "forcefully masks all other overlapping witnesses in `W_match` for
 * its lexical duration, reducing `|W_match|` to exactly 1".
 *
 * This module carries the resolved directives from the phases that
 * see them (Phase 4 for module-level `using conform`, Phase 7 for
 * body-level `using conform` statements) to the phases that must
 * honor them (Phase 7 witness-selection sites; Phase 9
 * `LswrResolver` via {@link LswrResolver.pushMask}).
 *
 * ## Semantics
 *
 *  - A directive is **lexically scoped**: it applies from its own
 *    source position to the end of its enclosing block (module file
 *    for top-level directives; the enclosing statement list for
 *    body-level directives). It never applies to source that precedes
 *    it, and never escapes its enclosing block.
 *  - A directive binds exactly ONE witness. If the directive's
 *    `(target, interface)` pair — after narrowing by the interface's
 *    canonical type instantiation — does not reduce Σ to exactly one
 *    witness, the directive itself is a loud `E0801`/`E0802` error at
 *    the directive's span.
 *  - Masks **disambiguate selection**; they do not erase conformance
 *    facts. Bound-satisfaction checks (`where T: I` existence tests)
 *    still see the full Σ — a mask only decides WHICH witness
 *    implements an invoked interface operation.
 *  - Innermost directive wins: when several directives for the same
 *    `(T, I)` are lexically active, the most recently entered one
 *    (innermost scope) shadows the outer ones, mirroring the
 *    "shadows the local lexical witness" wording of §11.4.6 #4.
 */

import type { WitnessEntry, WitnessId } from "./ConformanceEnv";
import type { DefId } from "../common/Symbol";

/**
 * One resolved `using conform T to I` directive.
 *
 * Collected by Phase 4 (module-level directives — lexical scope is the
 * remainder of the file) or Phase 7 (body-level directives — lexical
 * scope is the remainder of the enclosing block). The `witnessId` is
 * the single Σ witness the directive binds.
 */
export interface UsingConformDirective {
  /** The target type's DefId (the `T` in `using conform T to I`). */
  readonly target: DefId;
  /** The interface's DefId (the `I` in `using conform T to I`). */
  readonly iface: DefId;
  /** The witness bound by the directive (the only one not masked). */
  witnessId: WitnessId;
  /** Whether this mask was extracted from a stamped instance (`using conform from m`, §11.4.6 #4). */
  readonly extractedFromInstance: boolean;
}

/**
 * The active `using conform` mask set for one function body.
 *
 * Phase 7 walks bodies in source order, so lexical duration is
 * maintained exactly with a stack: entering a statement list records a
 * stack mark; a `using conform` statement pushes its directive;
 * leaving the statement list pops back to the mark. Module-level
 * directives (which precede the function's declaration and therefore
 * cover its whole body) are pushed by the {@link BodyChecker} before
 * the body walk and popped after it.
 *
 * Witness-selection sites consult {@link activeFor} to obtain the
 * innermost active directive for a `(target, iface)` pair.
 */
export class UsingConformMaskSet {
  /** The stack of active directives (top of stack is innermost). */
  private readonly stack: UsingConformDirective[] = [];

  /**
   * Push a directive onto the active set.
   *
   * @param directive - The resolved `using conform` directive.
   */
  public push(directive: UsingConformDirective): void {
    this.stack.push(directive);
  }

  /**
   * Pop directives down to a previously recorded mark.
   *
   * @param mark - A mark previously returned by {@link mark}.
   */
  public popTo(mark: number): void {
    if (mark < 0 || mark > this.stack.length) {
      return;
    }
    this.stack.length = mark;
  }

  /**
   * Record the current stack depth (a restore point for a statement
   * list's lexical extent).
   *
   * @returns The current stack depth.
   */
  public mark(): number {
    return this.stack.length;
  }

  /**
   * The number of active directives.
   */
  public get depth(): number {
    return this.stack.length;
  }

  /**
   * Find the innermost active directive for a `(target, iface)` pair.
   *
   * @param target - The target type's DefId.
   * @param iface  - The interface's DefId.
   * @returns The innermost matching directive, or `undefined`.
   */
  public activeFor(target: DefId, iface: DefId): UsingConformDirective | undefined {
    for (let i: number = this.stack.length - 1; i >= 0; i -= 1) {
      const d: UsingConformDirective = this.stack[i]!;
      if (d.target === target && d.iface === iface) {
        return d;
      }
    }
    const absent: UsingConformDirective | undefined = undefined;
    return absent;
  }

  /**
   * Whether any directive is active for a `(target, iface)` pair.
   *
   * @param target - The target type's DefId.
   * @param iface  - The interface's DefId.
   */
  public hasActiveFor(target: DefId, iface: DefId): boolean {
    return this.activeFor(target, iface) !== undefined;
  }
}

/**
 * One deferred `using conform from m` extraction (Spec §11.4.6 #4).
 *
 * Registered by Phase 7 when the directive's instance expression has a
 * type whose arguments (or the bare type itself) mention a generic
 * parameter of the enclosing declaration that carries an interface
 * bound (`where K: Hash`): the witness "carried" by the instance for
 * that bound is the existential witness the enclosing declaration
 * receives for it (§11.4.6 #1 opaque acceptance) — statically
 * unknowable at Phase 7 (the parameter is still a TypeVar) and
 * resolved at Phase 9 stamp time, when the monomorphizer substitutes
 * the concrete type argument and resolves the bound through LSWR
 * under the declaration-site masks.
 */
export interface CarriedWitnessExtraction {
  /** The generic parameter whose witness the instance carries (`K`). */
  readonly paramDefId: DefId;
  /** The interface bound carried for that parameter (`Hash`). */
  readonly ifaceDefId: DefId;
  /**
   * The bound's RHS type node as written (`Subscript[Range]`) —
   * parameterized-interface witness matching needs it to discriminate
   * instantiations exactly like the where-bound stamp query does.
   */
  readonly ifaceTypeNode: import("../phase3_parser/AstNodes").TypeNode;
  /** The directive's own span (diagnostics + lexical range start). */
  readonly directiveSpan: import("../common/Span").SourceSpan;
  /**
   * The textual end of the directive's enclosing statement list: the
   * extraction's mask applies only to witness queries whose spans fall
   * within `[directiveSpan, listEnd]` in the same file (§11.4.6 #4
   * "for the duration of the block" — never to preceding source, never
   * past the enclosing block).
   */
  readonly listEndLine: number;
  readonly listEndColumn: number;
}

/**
 * Filter a Σ witness list by the innermost active mask for the pair.
 *
 * This is the single filtering discipline shared by every
 * witness-selection site (Phase 7 method/associated-type/Subscript/
 * Iterable resolution; Phase 9 `LswrResolver.resolve`): when a
 * `using conform` directive is lexically active for `(target, iface)`,
 * only the directive's witness survives. Without an active directive
 * the witness list is returned unchanged.
 *
 * @param witnesses - The raw Σ query result for one `(target, iface)`.
 * @param active    - The innermost active directive for the pair, or
 *                    `undefined` when no mask is in force.
 * @returns The filtered witness list.
 */
export function filterWitnessesByDirective(
  witnesses: readonly WitnessEntry[],
  active: UsingConformDirective | undefined,
): readonly WitnessEntry[] {
  if (active === undefined) {
    return witnesses;
  }
  return witnesses.filter((w: WitnessEntry): boolean => w.id === active.witnessId);
}
