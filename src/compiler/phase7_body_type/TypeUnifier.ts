/**
 * @file TypeUnifier.ts
 * @module asterc.phase7_body_type.type_unifier
 *
 * Hindley–Milner union-find unifier (Master Plan §13.1).
 *
 * Body typechecking generates type equations from expression structure
 * and unifies type variables with a path-compressed, union-by-rank
 * disjoint set keyed by type-variable id. Generic instantiation at a
 * call site binds a fresh TypeVar (the generic parameter id at that
 * site) to the corresponding argument type through {@link bind}.
 *
 * Structural walking of Ref/Ptr/Tuple/… remains in the caller
 * ({@link ExprChecker.unifyForInference}); this module owns the
 * union-find parent map and the TypeVar → TypeId binding table.
 */

import type { DefId } from "../common/Symbol";
import type { TypeId } from "../common/Types";

/**
 * Union-find unifier for Aster type variables.
 *
 * Each TypeVar id is a disjoint-set node. `find` path-compresses.
 * `unionVars` links two TypeVars. `bind` attaches a concrete TypeId
 * to a TypeVar's root (first binding wins, matching the conservative
 * inference rule already used at generic call sites).
 */
export class TypeUnifier {
  /** Parent pointer for each TypeVar id (missing entries are self-roots). */
  private readonly parent: Map<number, number> = new Map();
  /** Rank (approximate tree depth) for union-by-rank. */
  private readonly rank: Map<number, number> = new Map();
  /** Concrete binding attached to a *root* TypeVar id. */
  private readonly binding: Map<number, TypeId> = new Map();

  /**
   * Path-compressed find of the disjoint-set root for `varId`.
   *
   * @param varId - TypeVar id (generic-parameter DefId as number).
   * @returns The root TypeVar id.
   */
  public find(varId: number): number {
    const parent: number | undefined = this.parent.get(varId);
    if (parent === undefined) {
      this.parent.set(varId, varId);
      this.rank.set(varId, 0);
      return varId;
    }
    if (parent !== varId) {
      const root: number = this.find(parent);
      this.parent.set(varId, root);
      return root;
    }
    return varId;
  }

  /**
   * Union two TypeVar ids. Bindings on either root are kept; if both
   * roots already have a binding, the left-hand binding wins.
   *
   * @param a - First TypeVar id.
   * @param b - Second TypeVar id.
   */
  public unionVars(a: number, b: number): void {
    const rootA: number = this.find(a);
    const rootB: number = this.find(b);
    if (rootA === rootB) {
      return;
    }
    const rankA: number = this.rank.get(rootA) ?? 0;
    const rankB: number = this.rank.get(rootB) ?? 0;
    let newRoot: number;
    let oldRoot: number;
    if (rankA > rankB) {
      this.parent.set(rootB, rootA);
      newRoot = rootA;
      oldRoot = rootB;
    } else if (rankB > rankA) {
      this.parent.set(rootA, rootB);
      newRoot = rootB;
      oldRoot = rootA;
    } else {
      this.parent.set(rootB, rootA);
      this.rank.set(rootA, rankA + 1);
      newRoot = rootA;
      oldRoot = rootB;
    }
    const oldBind: TypeId | undefined = this.binding.get(oldRoot);
    if (oldBind !== undefined && !this.binding.has(newRoot)) {
      this.binding.set(newRoot, oldBind);
    }
    this.binding.delete(oldRoot);
  }

  /**
   * Bind a TypeVar to a concrete TypeId. No-op if that root is already
   * bound (first binding wins).
   *
   * @param varId  - TypeVar id.
   * @param typeId - Concrete (or still-variable) TypeId to bind.
   */
  public bind(varId: number, typeId: TypeId): void {
    const root: number = this.find(varId);
    if (!this.binding.has(root)) {
      this.binding.set(root, typeId);
    }
  }

  /**
   * The TypeId bound to `varId`'s root, if any.
   *
   * @param varId - TypeVar id.
   * @returns The bound TypeId, or `undefined` if unbound.
   */
  public resolved(varId: number): TypeId | undefined {
    return this.binding.get(this.find(varId));
  }

  /**
   * Copy root bindings for the given generic parameters into `out`
   * without overwriting existing entries.
   *
   * @param genericParams - Generic parameter DefIds (TypeVar ids).
   * @param out           - Accumulator Map (TypeVar id → TypeId).
   */
  public collectBindings(genericParams: readonly DefId[], out: Map<number, TypeId>): void {
    for (const gp of genericParams) {
      const bound: TypeId | undefined = this.resolved(gp);
      if (bound !== undefined && !out.has(gp)) {
        out.set(gp, bound);
      }
    }
  }
}
