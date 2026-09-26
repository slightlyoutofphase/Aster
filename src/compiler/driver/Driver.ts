/**
 * @file Driver.ts
 * @module asterc.driver.orchestrator
 *
 * The demand-driven Query Engine orchestrator.
 *
 * Per §5 of the AsterToCTranspilerImplementationMasterPlan, Aster uses a
 * demand-driven (query-based) architecture (similar to Rust's Salsa or C#'s
 * Roslyn). Instead of executing in rigid chronological passes, the compiler
 * acts as a memoized database of pure functions (queries).
 *
 * This module owns:
 *  - The {@link QueryDatabase}: a `Map<QueryKey, Promise<Result>>` memoizing
 *    every query result.
 *  - {@link QueryContext}: the contextual handle passed to every query
 *    provider. It intercepts `demand()` calls to (a) build the dependency DAG
 *    for fine-grained invalidation and (b) carry the per-execution-path
 *    `callStack` for async-safe cycle detection (§5.1).
 *  - {@link Driver.register} / {@link Driver.demand}: the registration and
 *    entry-point API.
 *
 * Cycle Detection (§5.1):
 *  - Cycle detection CANNOT use a global `Set` (concurrent independent demands
 *    for the same key would be falsely flagged). Instead, the active call stack
 *    is tracked strictly per execution path via the `QueryContext.callStack`.
 *  - On `ctx.demand(queryName, key)`: if `(queryName, key)` is already in the
 *    local `callStack`, it is a true circular dependency → return
 *    `E0000: Cyclic query dependency detected`.
 *  - If it is NOT in the local stack but IS currently executing in a different
 *    concurrent path (tracked globally), it is NOT a cycle: `await` the pending
 *    memoized Promise.
 */

import type { CacheManager } from "./CacheManager";
import type { DiagnosticEngine, Diagnostic } from "./DiagnosticEngine";
import { internMonomorphizePayload, isMonomorphizeKey } from "./MonomorphizeKey";
import { err, ok, type Result } from "../common/Result";
import { SYNTHETIC_SPAN } from "../common/Span";
import {
  type DefId,
  type ModuleId,
  DefIdAllocator,
  FIRST_EPHEMERAL_DEF_ID,
} from "../common/Symbol";

/**
 * A function that extracts a canonical-ID integer from a query's raw
 * (pre-internment) key value. Used by the demand-edge recorder (§18.5.1)
 * and the invalidation propagator to map compound keys (e.g.
 * `ctfe_eval`'s `CtfeEvalKey` object) to their primary DefId for AMU
 * Section 6 edge serialization.
 *
 * For primitive-keyed queries (e.g. `signature_of(DefId)`), the raw key
 * IS the canonical ID and no extractor needs to be registered.
 */
export type CanonicalIdExtractor = (key: unknown) => number;

/**
 * The interned string key for a query invocation.
 *
 * Per §3.2.1, compound query parameters must be deterministically stringified
 * or bit-packed into a primitive key so the global `Map<QueryKey, Promise>`
 * achieves O(1) cache hits across distinct AST branches demanding the same
 * instantiation.
 */
export type QueryKey = string;

/**
 * A query provider: an async, memoizable pure function.
 *
 * @typeParam K - The key type (stringified into a {@link QueryKey}).
 * @typeParam V - The value type.
 */
export type QueryProvider<K, V> = (
  key: K,
  ctx: QueryContext,
) => Promise<Result<V, readonly Diagnostic[]>>;

/**
 * The contextual handle passed to every query provider.
 *
 * Carries the per-execution-path `callStack` (for async-safe cycle detection,
 * §5.1) and the `callerKey` (for dependency-DAG edge recording, §18.5.1).
 */
export interface QueryContext {
  /** The interned key of the query that created this context. */
  readonly callerKey: QueryKey | null;
  /** The immutable per-path call stack (for cycle detection). */
  readonly callStack: readonly QueryKey[];
  /** The module the calling query belongs to (for taint tracking). */
  readonly module: ModuleId | null;

  /**
   * Demand another query, registering a demand edge and checking for cycles.
   *
   * @typeParam K - The demanded query's key type.
   * @typeParam V - The demanded query's value type.
   * @param queryName - The registered name of the demanded query.
   * @param key       - The demanded query's key.
   * @returns The demanded query's `Result`.
   */
  demand<K, V>(queryName: string, key: K): Promise<Result<V, readonly Diagnostic[]>>;

  /**
   * Allocate a fresh ephemeral {@link DefId} for expression-level macro
   * expansion bindings and query-local synthetic bodies (Master Plan
   * §3.4 / §12.2.2). Ephemeral IDs are never serialized to AMU.
   *
   * @returns A unique negative DefId from the driver's shared ephemeral allocator.
   */
  allocEphemeralDefId(): DefId;
}

/**
 * The diagnostic emitted when a cyclic query dependency is detected (§5.1).
 */
export const CYCLE_DIAGNOSTIC_CODE: string = "E0000";

/**
 * Stringify a query name + key into an interned {@link QueryKey}.
 *
 * Per §3.2.1, primitive keys use the numeric ID directly; compound keys are
 * deterministically stringified. `monomorphize` keys intern as
 * `"monomorphize:${defId}:${typeId},..."` (plus const / witness stamps).
 *
 * @param queryName - The query name.
 * @param key       - The key value (any stringifyable).
 * @returns The interned `QueryKey`.
 */
export function internKey(queryName: string, key: unknown): QueryKey {
  if (typeof key === "number" || typeof key === "string" || typeof key === "bigint") {
    return `${queryName}:${String(key)}`;
  }
  if (Array.isArray(key)) {
    // JSON.stringify, not a `join(",")`: a comma-joined form collides
    // across shapes (`[1,2]` vs the string `"1,2"` vs `["1,2"]` all
    // interned identically) and flattens nested arrays/objects into
    // `[object Object]` garbage. JSON round-trips the shape exactly.
    return `${queryName}:${JSON.stringify(key)}`;
  }
  // Master Plan §3.2.1: `monomorphize(DefId, Substs)` interned as
  // `"monomorphize:${defId}:${typeId},..."` (plus const / witness stamps).
  if (isMonomorphizeKey(key)) {
    return `${queryName}:${internMonomorphizePayload(key)}`;
  }
  return `${queryName}:${JSON.stringify(key)}`;
}

/**
 * The query engine: registers providers and evaluates demands with memoization
 * and async-safe cycle detection.
 */
export class Driver {
  /** Registered query providers, keyed by query name. */
  private readonly providers: Map<string, QueryProvider<unknown, unknown>> = new Map();
  /** The memoized in-flight / completed query results. */
  private readonly database: Map<QueryKey, Promise<Result<unknown, readonly Diagnostic[]>>> =
    new Map();
  /**
   * Per-query canonical-ID extractors (§3.2.1 / §18.5.1). Compound-keyed
   * queries (e.g. `ctfe_eval`) register an extractor that maps the raw
   * key object to its primary DefId for AMU Section 6 demand-edge
   * recording. Primitive-keyed queries (e.g. `signature_of(DefId)`) do
   * not need to register — the raw key IS the canonical ID.
   */
  private readonly canonicalIdExtractors: Map<string, CanonicalIdExtractor> = new Map();
  /**
   * Side-map from interned query key → canonical ID, populated during
   * `evaluate` so `invalidateKeysForCanonicalIds` can look up the
   * canonical ID without re-parsing the interned string (which is
   * unreliable for compound keys like `ctfe_eval:{...}`).
   */
  private readonly keyToCanonicalId: Map<QueryKey, number> = new Map();
  /** The cache manager (for demand-edge recording). */
  private readonly cache: CacheManager;
  /** The diagnostic engine (for cycle diagnostics and taint). */
  private readonly diagnostics: DiagnosticEngine;
  /**
   * Shared ephemeral DefId allocator for expression-level macro expansion
   * and query-local synthetic bodies (Master Plan §3.4 / §12.2.2).
   * Counts downwards from {@link FIRST_EPHEMERAL_DEF_ID}; never serialized.
   */
  private readonly ephemeralAllocator: DefIdAllocator = new DefIdAllocator(
    FIRST_EPHEMERAL_DEF_ID,
    true,
  );

  /**
   * Construct a `Driver`.
   *
   * @param cache       - The cache manager.
   * @param diagnostics - The diagnostic engine.
   */
  public constructor(cache: CacheManager, diagnostics: DiagnosticEngine) {
    this.cache = cache;
    this.diagnostics = diagnostics;
  }

  /**
   * Register a query provider under a name.
   *
   * @typeParam K - The query's key type.
   * @typeParam V - The query's value type.
   * @param name     - The query name (e.g. `"parse_file"`, `"mir_of"`).
   * @param provider - The query provider function.
   */
  public register<K, V>(name: string, provider: QueryProvider<K, V>): void {
    this.providers.set(name, provider as unknown as QueryProvider<unknown, unknown>);
  }

  /**
   * Register a canonical-ID extractor for a compound-keyed query
   * (§3.2.1 / §18.5.1).
   *
   * Compound-keyed queries (e.g. `ctfe_eval`, whose key is a
   * `CtfeEvalKey` object with a `targetDefId` field) must register an
   * extractor so the demand-edge recorder can map the raw key to its
   * primary DefId for AMU Section 6 serialization. Without this, the
   * legacy `extractCanonicalId` string parser returns `0` for JSON-
   * stringified compound keys, breaking incremental invalidation.
   *
   * @param name      - The query name (must match a registered provider).
   * @param extractor - The canonical-ID extraction function.
   */
  public registerCanonicalIdExtractor(name: string, extractor: CanonicalIdExtractor): void {
    this.canonicalIdExtractors.set(name, extractor);
  }

  /**
   * Demand a query by name and key, creating a root {@link QueryContext}.
   *
   * This is the entry point used by the CLI / test runner. Internal query
   * providers should use `ctx.demand(...)` instead so demand edges are
   * recorded and cycle detection is active.
   *
   * @typeParam K - The query's key type.
   * @typeParam V - The query's value type.
   * @param queryName - The registered query name.
   * @param key       - The query key.
   * @param module    - The module the demand originates from (for taint).
   * @returns The query's `Result`.
   */
  public async demand<K, V>(
    queryName: string,
    key: K,
    module: ModuleId | null = null,
  ): Promise<Result<V, readonly Diagnostic[]>> {
    const ctx: QueryContext = this.makeContext(null, [], module);
    return ctx.demand<K, V>(queryName, key);
  }

  /**
   * Construct a {@link QueryContext} for a calling query.
   *
   * The `demand` method is an arrow function so it captures `this` (the
   * `Driver`) lexically — this is the idiomatic alternative to aliasing
   * `this` to a local variable (which the `no-this-alias` rule forbids).
   *
   * @param callerKey - The interned key of the calling query, or `null` for a
   *                    root demand.
   * @param callStack - The parent call stack (without `callerKey`).
   * @param module    - The module the calling query belongs to.
   * @returns A new `QueryContext`.
   */
  private makeContext(
    callerKey: QueryKey | null,
    callStack: readonly QueryKey[],
    module: ModuleId | null,
  ): QueryContext {
    return {
      callerKey,
      callStack,
      module,
      demand: <K2, V2>(queryName: string, key: K2): Promise<Result<V2, readonly Diagnostic[]>> => {
        const queryKey: QueryKey = internKey(queryName, key);
        return this.evaluate<V2>(queryName, queryKey, key, callerKey, callStack, module);
      },
      allocEphemeralDefId: (): DefId => this.ephemeralAllocator.alloc(),
    };
  }

  /**
   * Evaluate a query demand with memoization and cycle detection.
   *
   * @typeParam V - The query's value type.
   * @param queryName - The registered query name.
   * @param queryKey  - The interned query key.
   * @param key       - The raw key (passed to the provider).
   * @param callerKey - The calling query's interned key (for edge recording).
   * @param callStack - The calling query's per-path call stack (for cycle
   *                    detection, §5.1).
   * @param module    - The module the calling query belongs to (for taint).
   * @returns The query's `Result`.
   */
  private async evaluate<V>(
    queryName: string,
    queryKey: QueryKey,
    key: unknown,
    callerKey: QueryKey | null,
    callStack: readonly QueryKey[],
    module: ModuleId | null,
  ): Promise<Result<V, readonly Diagnostic[]>> {
    // §5.1: cycle detection via the per-path call stack.
    if (callStack.includes(queryKey)) {
      const cycleDiag: Diagnostic = {
        severity: "error",
        code: CYCLE_DIAGNOSTIC_CODE,
        message: `Cyclic query dependency detected: ${queryKey}`,
        span: SYNTHETIC_SPAN,
        related: callStack.map((k) => ({
          message: `demanded by ${k}`,
          span: SYNTHETIC_SPAN,
        })),
        quickfixes: [],
        module,
      };
      this.diagnostics.emit(cycleDiag);
      return err<readonly Diagnostic[], V>([cycleDiag]);
    }

    // §18.5.1: record the demand edge for AMU Section 6 serialization.
    // Include the query name so invalidateByIrChange can
    // distinguish signature-only edges from IR-body edges.
    //
    // The canonical IDs are extracted from the RAW key values (before
    // internment) via per-query extractors. For primitive-keyed queries
    // (e.g. `signature_of(DefId)`), the raw key IS the canonical ID.
    // For compound-keyed queries (e.g. `ctfe_eval`), a registered
    // extractor maps the structured key to its primary DefId. This is
    // correct because the raw key is available here; the legacy
    // `extractCanonicalId` string parser is unreliable for JSON-stringified
    // compound keys (it returns 0 for `ctfe_eval:{...}`).
    if (callerKey !== null) {
      const callerCanonical: number = this.lookupCanonicalId(callerKey);
      const demandedCanonical: number = this.extractCanonicalIdFromRaw(queryName, key);
      // Cache the demanded canonical ID for invalidateKeysForCanonicalIds.
      if (demandedCanonical > 0) {
        this.keyToCanonicalId.set(queryKey, demandedCanonical);
      }
      this.cache.recordDemandEdge(callerCanonical, demandedCanonical, queryName);
    }

    // Memoization: return the in-flight / completed Promise if present.
    const existing: Promise<Result<unknown, readonly Diagnostic[]>> | undefined =
      this.database.get(queryKey);
    if (existing !== undefined) {
      return existing as Promise<Result<V, readonly Diagnostic[]>>;
    }

    const provider: QueryProvider<unknown, unknown> | undefined = this.providers.get(queryName);
    if (provider === undefined) {
      const diag: Diagnostic = {
        severity: "fatal",
        code: "F0001",
        message: `No query provider registered for "${queryName}"`,
        span: SYNTHETIC_SPAN,
        related: [],
        quickfixes: [],
        module,
      };
      this.diagnostics.emit(diag);
      return err<readonly Diagnostic[], V>([diag]);
    }

    // Build the child context: extend the call stack with this query key.
    const childStack: QueryKey[] = [...callStack, queryKey];
    const childCtx: QueryContext = this.makeContext(queryKey, childStack, module);

    // Execute and memoize. Errors are caught into the Result; the memoized
    // Promise always resolves (never rejects).
    const pending: Promise<Result<unknown, readonly Diagnostic[]>> = provider(key, childCtx).then(
      (r: Result<unknown, readonly Diagnostic[]>): Result<unknown, readonly Diagnostic[]> => r,
      (e: unknown): Result<unknown, readonly Diagnostic[]> => {
        const msg = e instanceof Error ? `${e.message}\n${e.stack}` : String(e);
        const diag: Diagnostic = {
          severity: "fatal",
          code: "F0002",
          message: `Query "${queryName}" rejected unexpectedly: ${msg}`,
          span: SYNTHETIC_SPAN,
          related: [],
          quickfixes: [],
          module,
        };
        this.diagnostics.emit(diag);
        return err<readonly Diagnostic[], unknown>([diag]);
      },
    );
    this.database.set(queryKey, pending);
    return pending as Promise<Result<V, readonly Diagnostic[]>>;
  }

  /**
   * The diagnostic engine.
   */
  public get diagnosticEngine(): DiagnosticEngine {
    return this.diagnostics;
  }

  /**
   * The cache manager.
   */
  public get cacheManager(): CacheManager {
    return this.cache;
  }

  /**
   * Invalidate memoized query entries whose Canonical ID payload matches any
   * of the given IDs (§18.5.1 Invalidation Propagation).
   *
   * Deletes keys of the form `queryName:id` for every registered query name
   * prefix when `id` is in `canonicalIds`.
   *
   * @param canonicalIds - Canonical IDs to invalidate.
   * @returns The number of memo entries deleted.
   */
  public invalidateKeysForCanonicalIds(canonicalIds: readonly number[]): number {
    if (canonicalIds.length === 0) {
      return 0;
    }
    const idSet: Set<number> = new Set(canonicalIds);
    let deleted: number = 0;
    for (const key of [...this.database.keys()]) {
      // Look up the cached canonical ID (populated during evaluate).
      // Fall back to the legacy string parser for queries that did not
      // register an extractor (primitive-keyed queries where the raw key
      // IS the canonical ID).
      const id: number = this.keyToCanonicalId.get(key) ?? extractCanonicalId(key);
      if (id > 0 && idSet.has(id)) {
        this.database.delete(key);
        this.keyToCanonicalId.delete(key);
        deleted += 1;
      }
    }
    return deleted;
  }

  /**
   * Clear the entire query memo database.
   *
   * Used by the test harness between independent package builds in one
   * Node process. Production CLI runs construct a fresh Driver per
   * invocation; cross-build reuse is the on-disk `.amu` cache, not this map.
   */
  public clearDatabase(): void {
    this.database.clear();
    this.keyToCanonicalId.clear();
  }

  /**
   * Extract the canonical ID from a raw (pre-internment) key value using
   * the per-query extractor registry (§3.2.1 / §18.5.1).
   *
   * For primitive-keyed queries (number/string/bigint keys), the raw key
   * IS the canonical ID. For compound-keyed queries (e.g. `ctfe_eval`
   * whose key is a `CtfeEvalKey` object), the registered extractor maps
   * the structured key to its primary DefId.
   *
   * @param queryName - The query name.
   * @param key       - The raw key value.
   * @returns The canonical ID, or `0` if no extractor is registered and the
   *          key is not a primitive.
   */
  private extractCanonicalIdFromRaw(queryName: string, key: unknown): number {
    const extractor: CanonicalIdExtractor | undefined = this.canonicalIdExtractors.get(queryName);
    if (extractor !== undefined) {
      return extractor(key);
    }
    // Primitive keys: number / string / bigint are their own canonical ID.
    if (typeof key === "number") {
      return key;
    }
    if (typeof key === "bigint") {
      return Number(key);
    }
    if (typeof key === "string") {
      const n: number = Number(key);
      return Number.isFinite(n) ? n : 0;
    }
    return 0;
  }

  /**
   * Look up the cached canonical ID for an interned caller key. Caller
   * keys are always looked up from the side-map (populated when the caller
   * was itself evaluated as a demanded query).
   *
   * @param key - The interned caller query key.
   * @returns The cached canonical ID, or `0`.
   */
  private lookupCanonicalId(key: QueryKey): number {
    return this.keyToCanonicalId.get(key) ?? extractCanonicalId(key);
  }
}

/**
 * Extract a canonical-ID integer from an interned query key of the form
 * `"queryName:id"`. Used as a FALLBACK by `invalidateKeysForCanonicalIds`
 * when no per-query extractor was registered and no side-map entry exists.
 *
 * This string-based parser is reliable ONLY for primitive-keyed queries
 * (e.g. `signature_of:42`). For compound-keyed queries (e.g.
 * `ctfe_eval:{...}`), it returns `0` because the JSON suffix is
 * non-numeric. The proper extraction path for compound keys is the
 * per-query extractor registered via `registerCanonicalIdExtractor`.
 *
 * @param key - The interned query key.
 * @returns The canonical ID, or `0`.
 */
function extractCanonicalId(key: QueryKey): number {
  const colon: number = key.lastIndexOf(":");
  if (colon < 0) {
    return 0;
  }
  const idStr: string = key.slice(colon + 1);
  const n: number = Number(idStr);
  return Number.isFinite(n) ? n : 0;
}

export { ok, err };
