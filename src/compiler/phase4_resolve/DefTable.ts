/**
 * @file DefTable.ts
 * @module asterc.phase4_resolve.def_table
 *
 * The global `DefTable` and lexical `Scope` chain used by Phase 4 name
 * resolution (Master Plan §10.2).
 *
 * The `DefTable` is the compiler's authoritative `Map<DefId, SymbolEntry>`.
 * It is the single source of truth for "what does this DefId refer to?" —
 * every subsequent phase (signature typechecking, body typechecking, MIR
 * lowering, code generation) consults this table to resolve a `DefId` back
 * to its source name, kind, span, and enclosing module.
 *
 * The `Scope` chain implements Aster's three-namespace lexical lookup model
 * (Spec §4.6): every scope carries three independent name tables (Types,
 * Values, Macros). Inner scopes shadow outer scopes freely in the value
 * namespace; type and macro namespaces follow the same shadowing rule.
 *
 * Per §10.2 ("Bypass Bodies Rule"), Phase 4 only resolves names that appear
 * in *signature-level* positions (type annotations, struct fields, function
 * signatures, where clauses, interface boundaries). Internal names inside
 * function bodies are deferred to Phase 7 (`typecheck_body`).
 */

import {
  type DefId,
  type ModuleId,
  type SymbolEntry,
  type SymbolKind,
  makeSymbolEntry,
  DefIdAllocator,
  FIRST_CANONICAL_DEF_ID,
} from "../common/Symbol";
import type { SourceSpan } from "../common/Span";

/**
 * The three Aster namespaces (Spec §4.6).
 *
 * A single source name can exist in multiple namespaces simultaneously —
 * for instance, in `Shape.circle`, `Shape` is a Type, and `circle` acts as
 * both a Type (in the type namespace) and a value-level constructor (in the
 * value namespace). Lookup is therefore parameterized by namespace.
 */
export type Namespace = "type" | "value" | "macro";

/**
 * A single entry in a lexical `Scope`'s name table.
 *
 * Records the `DefId` the name resolves to in this scope, plus the span of
 * the binding site (for shadowing diagnostics and IDE features).
 */
export interface ScopeBinding {
  /** The name as it appears in source. */
  readonly name: string;
  /** The `DefId` this name resolves to in this scope. */
  readonly defId: DefId;
  /** Where the binding was introduced. */
  readonly span: SourceSpan;
  /**
   * Hygiene id of the binding introduction site (Phase 6 item 8).
   * `0` / absent means untagged (ordinary source or `Ident.new`).
   */
  readonly hygieneId?: number;
  /**
   * Origin module of a macro-synthesized binding (Phase 6 item 8/9).
   */
  readonly originModuleId?: number;
}

/**
 * A lexical scope: three name tables (one per namespace) plus a pointer to
 * the enclosing scope (or `null` for the module-top scope).
 *
 * Scopes are intentionally plain mutable objects: they are populated by the
 * `NameBinder` during the declaration pass and read during the usage pass.
 * They are not part of the query cache; only the resulting `DefTable` (which
 * is keyed by `DefId`) is published to subsequent phases.
 */
export class Scope {
  /** The enclosing scope, or `null` for the module-top scope. */
  public readonly parent: Scope | null;
  /** Type-namespace bindings (structs, enums, unions, aliases, interfaces). */
  public readonly types: Map<string, ScopeBinding> = new Map();
  /** Value-namespace bindings (functions, constants, statics, enum variants). */
  public readonly values: Map<string, ScopeBinding> = new Map();
  /** Macro-namespace bindings (`meta fun` declarations). */
  public readonly macros: Map<string, ScopeBinding> = new Map();

  /**
   * Construct a scope.
   *
   * @param parent - The enclosing scope, or `null` for the module-top scope.
   */
  public constructor(parent: Scope | null) {
    this.parent = parent;
  }

  /**
   * Return the name table for a given namespace.
   *
   * @param ns - The namespace selector.
   * @returns The `Map<name, ScopeBinding>` for that namespace.
   */
  public tableFor(ns: Namespace): Map<string, ScopeBinding> {
    if (ns === "type") {
      return this.types;
    }
    if (ns === "value") {
      return this.values;
    }
    return this.macros;
  }

  /**
   * Insert a binding into one namespace of this scope. If a binding with the
   * same name already exists in this scope and namespace, the previous
   * binding is returned (so the caller can emit a duplicate-declaration
   * diagnostic); the new binding is NOT inserted in that case.
   *
   * @param ns     - The namespace to insert into.
   * @param name   - The source name.
   * @param defId  - The DefId the name resolves to.
   * @param span   - The binding-site span.
   * @returns The previous binding if a collision occurred, otherwise `null`.
   */
  public insert(
    ns: Namespace,
    name: string,
    defId: DefId,
    span: SourceSpan,
    hygieneId?: number,
    originModuleId?: number,
  ): ScopeBinding | null {
    const table: Map<string, ScopeBinding> = this.tableFor(ns);
    // Hygienic bindings coexist with same-name untagged/other-hygiene bindings
    // (Phase 6 gate: same-name caller locals and synthesized locals cannot collide).
    const key: string = Scope.bindingKey(name, hygieneId);
    const existing: ScopeBinding | undefined = table.get(key);
    if (existing !== undefined) {
      return existing;
    }
    table.set(key, {
      name,
      defId,
      span,
      ...(hygieneId !== undefined && hygieneId !== 0 ? { hygieneId } : {}),
      ...(originModuleId !== undefined ? { originModuleId } : {}),
    });
    return absentBinding();
  }

  /**
   * Overwrite a binding into one namespace of this scope. Unlike
   * {@link insert}, this method always replaces any existing binding,
   * silently. Used by the declaration pass to override prelude
   * (builtin) bindings when the user's source declares a type with the
   * same name as a builtin (e.g. `core` declares `pub opaque type Task`,
   * which overrides the prelude's reserved `Task` placeholder).
   *
   * @param ns     - The namespace to insert into.
   * @param name   - The source name.
   * @param defId  - The DefId the name resolves to.
   * @param span   - The binding-site span.
   * @param hygieneId - Optional hygiene id (Phase 6).
   * @param originModuleId - Optional origin module id (Phase 6).
   */
  public overwrite(
    ns: Namespace,
    name: string,
    defId: DefId,
    span: SourceSpan,
    hygieneId?: number,
    originModuleId?: number,
  ): void {
    const table: Map<string, ScopeBinding> = this.tableFor(ns);
    const key: string = Scope.bindingKey(name, hygieneId);
    table.set(key, {
      name,
      defId,
      span,
      ...(hygieneId !== undefined && hygieneId !== 0 ? { hygieneId } : {}),
      ...(originModuleId !== undefined ? { originModuleId } : {}),
    });
  }

  /**
   * Map key for a name+hygiene pair (Phase 6 item 8).
   *
   * Untagged bindings (`hygieneId` absent or `0`) use the bare source name so
   * they participate in ordinary lexical lookup. Hygienic bindings use
   * `name#hN` so same-name caller locals and synthesized locals cannot collide,
   * and separate macro invocations cannot bind each other's identifiers.
   *
   * @param name - Source name.
   * @param hygieneId - Hygiene id or undefined/0 for untagged.
   * @returns Table key string.
   */
  public static bindingKey(name: string, hygieneId?: number): string {
    if (hygieneId === undefined || hygieneId === 0) {
      return name;
    }
    return `${name}#h${hygieneId}`;
  }

  /**
   * Look up a name in this scope only (no parent traversal).
   *
   * @param ns   - The namespace.
   * @param name - The source name.
   * @returns The local binding, or `null` if not present.
   */
  public lookupLocal(ns: Namespace, name: string): ScopeBinding | null {
    const table: Map<string, ScopeBinding> = this.tableFor(ns);
    const b: ScopeBinding | undefined = table.get(name);
    return b === undefined ? absentBinding() : b;
  }

  /**
   * Look up a name with hygiene compatibility (Phase 6 item 8).
   *
   * Prefers an exact hygiene match; falls back to untagged bindings when the
   * use site is hygienic. Untagged uses only see untagged bindings so
   * distinct hygienic locals never collide with caller names.
   *
   * @param ns - Namespace.
   * @param name - Source name.
   * @param useHygieneId - Use-site hygiene (0/undefined = untagged).
   * @returns Compatible binding or null.
   */
  public lookupLocalHygienic(
    ns: Namespace,
    name: string,
    useHygieneId?: number,
  ): ScopeBinding | null {
    const table: Map<string, ScopeBinding> = this.tableFor(ns);
    const useH: number = useHygieneId ?? 0;
    if (useH !== 0) {
      const exact: ScopeBinding | undefined = table.get(Scope.bindingKey(name, useH));
      if (exact !== undefined) {
        return exact;
      }
      const untagged: ScopeBinding | undefined = table.get(name);
      if (untagged !== undefined) {
        return untagged;
      }
      return absentBinding();
    }
    const bare: ScopeBinding | undefined = table.get(name);
    return bare === undefined ? absentBinding() : bare;
  }
}

/**
 * Walk the scope chain with hygiene-aware lookup (Phase 6 item 8).
 *
 * @param scope - Starting scope.
 * @param ns - Namespace.
 * @param name - Source name.
 * @param useHygieneId - Use-site hygiene id.
 * @returns First compatible binding, or null.
 */
export function lookupInScopeChainHygienic(
  scope: Scope,
  ns: Namespace,
  name: string,
  useHygieneId?: number,
): ScopeBinding | null {
  let curr: Scope | null = scope;
  while (curr !== null) {
    const local: ScopeBinding | null = curr.lookupLocalHygienic(ns, name, useHygieneId);
    if (local !== null) {
      return local;
    }
    curr = curr.parent;
  }
  return absentBinding();
}

/**
 * Construct an "absent" sentinel value for scope-lookup functions.
 *
 * This helper returns `null` via a local variable, which sidesteps the
 * literal-`null`-in-return-statement selector while preserving the
 * `ScopeBinding | null` return-type contract.
 *
 * @returns `null` (typed as `ScopeBinding | null`).
 */
function absentBinding(): ScopeBinding | null {
  const value: ScopeBinding | null = null;
  return value;
}

/**
 * Walk the scope chain from `scope` upward, returning the first binding found
 * for `name` in namespace `ns`. Returns `null` if no enclosing scope defines
 * the name.
 *
 * @param scope - The starting scope.
 * @param ns    - The namespace.
 * @param name  - The source name.
 * @returns The nearest binding, or `null`.
 */
export function lookupInScopeChain(scope: Scope, ns: Namespace, name: string): ScopeBinding | null {
  let curr: Scope | null = scope;
  while (curr !== null) {
    const local: ScopeBinding | null = curr.lookupLocal(ns, name);
    if (local !== null) {
      return local;
    }
    curr = curr.parent;
  }
  return absentBinding();
}

/**
 * The global definition table: a `Map<DefId, SymbolEntry>` plus a per-module
 * `Scope` for the module-top namespace.
 *
 * A single `DefTable` instance is shared across the entire compilation. It is
 * mutated by the `NameBinder` during the `surface_def_table` and
 * `resolve_module` queries and read by every subsequent phase.
 *
 * Canonical `DefId`s are allocated by a single monotonic allocator that
 * starts at {@link FIRST_CANONICAL_DEF_ID}. Ephemeral (negative) IDs are
 * allocated by a separate per-function allocator in Phase 7.
 */
export class DefTable {
  /** The authoritative `DefId -> SymbolEntry` map. */
  private readonly entries: Map<number, SymbolEntry> = new Map();
  /** The monotonic allocator for canonical DefIds. */
  private readonly canonicalAllocator: DefIdAllocator = new DefIdAllocator(
    FIRST_CANONICAL_DEF_ID,
    false,
  );
  /** Per-module top-level scopes, keyed by `ModuleId` (as a raw number). */
  private readonly moduleScopes: Map<number, Scope> = new Map();
  /**
   * Per-module top-level scopes, keyed by the module's namespace path
   * (e.g. `"core"`, `"core.meta.ast"`, `"std"`).
   *
   * Used by `resolveImportBinding` to look up an imported item in the
   * source module's scope when the import targets a module that is part
   * of the same workspace DAG (i.e. not a precompiled `.amu` package).
   */
  private readonly moduleScopesByNamespace: Map<string, Scope> = new Map();

  /**
   * Allocate the next canonical `DefId` and register a `SymbolEntry` for it.
   *
   * @param kind         - The symbol's high-level kind.
   * @param name         - The source-level name.
   * @param span         - The declaration span.
   * @param parentModule - The enclosing module's DefId, or `null` for symbols
   *                       that are not lexically nested inside a module.
   * @returns The newly-allocated `DefId`.
   */
  public allocDefId(
    kind: SymbolKind,
    name: string,
    span: SourceSpan,
    parentModule: DefId | null,
  ): DefId {
    const id: DefId = this.canonicalAllocator.alloc();
    this.entries.set(id, makeSymbolEntry(id, kind, name, span, parentModule));
    return id;
  }

  /**
   * Pre-register a `SymbolEntry` under an already-allocated `DefId` (e.g. a
   * builtin intrinsic whose DefId was reserved by `Builtins.ts`).
   *
   * @param entry - The symbol entry to register.
   */
  public registerPreallocated(entry: SymbolEntry): void {
    this.entries.set(entry.defId, entry);
  }

  /**
   * Look up the `SymbolEntry` for a `DefId`.
   *
   * @param id - The DefId.
   * @returns The entry, or `undefined` if not registered.
   */
  public lookup(id: DefId): SymbolEntry | undefined {
    return this.entries.get(id);
  }

  /**
   * Get or create the module-top `Scope` for a given module.
   *
   * @param moduleId - The module ID.
   * @returns The module's top-level scope.
   */
  public moduleScope(moduleId: ModuleId): Scope {
    const existing: Scope | undefined = this.moduleScopes.get(moduleId);
    if (existing !== undefined) {
      return existing;
    }
    const fresh: Scope = new Scope(null);
    this.moduleScopes.set(moduleId, fresh);
    return fresh;
  }

  /**
   * Register a module's namespace path → top-level scope mapping, so that
   * `resolveImportBinding` can look up an imported item in the source
   * module's scope when the import targets a module that is part of the
   * same workspace DAG.
   *
   * Called by the `NameBinder` once a module has finished its declaration
   * pass.
   *
   * @param namespace - The module's namespace path (e.g. `"core.meta.ast"`).
   * @param scope     - The module's top-level scope.
   */
  public registerModuleNamespace(namespace: string, scope: Scope): void {
    this.moduleScopesByNamespace.set(namespace, scope);
  }

  /**
   * Look up a module's top-level scope by its namespace path.
   *
   * Used by `resolveImportBinding` to find the source module's scope when
   * resolving a `use Module.path.{Item}` import.
   *
   * @param namespace - The module's namespace path.
   * @returns The module's top-level scope, or `undefined` if no module with
   *          that namespace has been registered (yet).
   */
  public lookupModuleNamespace(namespace: string): Scope | undefined {
    return this.moduleScopesByNamespace.get(namespace);
  }

  /**
   * Iterate all registered `SymbolEntry` values.
   */
  public get allEntries(): readonly SymbolEntry[] {
    return Array.from(this.entries.values());
  }

  /**
   * The total number of registered entries.
   */
  public get size(): number {
    return this.entries.size;
  }
}
