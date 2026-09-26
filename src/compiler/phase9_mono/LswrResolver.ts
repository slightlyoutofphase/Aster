/**
 * @file LswrResolver.ts
 * @module asterc.phase9_mono.lswr_resolver
 *
 * Lexically-Scoped Witness Resolution (LSWR) — Master Plan §15.1, Spec §11.4.
 *
 * The `LswrResolver` answers the question: "Given a target type `T`, an
 * interface `I`, and a lexical Conformance Environment Σ, which single
 * witness (conformance) should be used to satisfy `T: I`?"
 *
 * ## Strict Unambiguous Priority (SUP, §11.4.2)
 *
 * The resolution calculus is governed by the **Strict Unambiguous Priority**
 * rule. The resolver does NOT perform recursive global searches or apply
 * silent "best fit" heuristics. Resolution is a strict mapping of lexical
 * environments to uniquely identified Witness Tables:
 *
 *  1. **Query:** Filter Σ for all witnesses `w` satisfying `(T, I)`. Let
 *     this subset be `W_match`.
 *  2. **Single Match:** If `|W_match| == 1`, permanently bind this witness.
 *  3. **Ambiguity (Hard Error):** If `|W_match| > 1`, emit `E0801` and bind
 *     to `ErrorWitnessId` (the resolver continues, but the diagnostic is
 *     fatal).
 *  4. **Disambiguation Override:** `using conform T to I` masks all other
 *     overlapping witnesses in `W_match` for the lexical duration of the
 *     `using` block, reducing `|W_match|` to exactly 1.
 *  5. **No Fallback Chains:** If `|W_match| == 0`, emit `E0802`. The
 *     compiler does NOT recursively check parent modules or external
 *     packages. If it is not in the file's explicit lexical tree, it
 *     does not exist.
 *
 * ## Witness Polymorphism (§11.4.6)
 *
 * The resolver also tracks **carried witnesses** for stamped generic
 * instances. When a method is invoked *through* an instance of a stamped
 * type (e.g. `m.insert(key)` on a `HashMap[String] <HashA>`), the resolver
 * must use the **Carried Witness** embedded in the instance, completely
 * bypassing the local Σ. The `extractCarriedWitness` query supports the
 * `using conform from m` directive.
 *
 * ## No Global Coherence (§11.4.4)
 *
 * Unlike Rust's orphan rule, Aster permits overlapping conformances in
 * different modules. The "Hash Map Problem" is solved by **Witness
 * Stamping** (Phase 9 `WitnessStamper`): each stamped generic instance
 * permanently carries the UUID of the witness used to construct it, so
 * `HashMap[String]<HashA>` is a different type from `HashMap[String]<HashB>`.
 */

import {
  canonicalizeType,
  type ConformanceEnv,
  type WitnessEntry,
  type WitnessId,
} from "../phase4_resolve/ConformanceEnv";
import type { TypeNode } from "../phase3_parser/AstNodes";
import type { DefId } from "../common/Symbol";
import type { SourceSpan } from "../common/Span";
import { SYNTHETIC_SPAN } from "../common/Span";

/**
 * The diagnostic code emitted when `|W_match| > 1` for a `(T, I)` query
 * (Spec §11.4.2 #3). The developer must disambiguate via `using conform`.
 */
export const E0801_AMBIGUOUS_CONFORMANCE: string = "E0801";

/**
 * The diagnostic code emitted when `|W_match| == 0` for a `(T, I)` query
 * (Spec §11.4.2 #5). The compiler does NOT search parent modules or
 * external packages.
 */
export const E0802_NO_CONFORMANCE: string = "E0802";

/**
 * A single LSWR query: "Which witness satisfies `(target, iface)`?"
 */
export interface LswrQuery {
  /** The target type's DefId (the `T` in `T: I`). */
  readonly target: DefId;
  /** The interface's DefId (the `I` in `T: I`). */
  readonly iface: DefId;
  /** The source span where the query originated (for diagnostics). */
  readonly span: SourceSpan;
  /** Optional specific interface type node (e.g. `Subscript[Range]`). */
  readonly ifaceTypeNode?: TypeNode;
  /**
   * When `false`, Unique/Ambiguous/None are still counted but E0801/E0802
   * are not emitted. Proactive Σ walks use this so overlapping witnesses
   * are not reported at {@link SYNTHETIC_SPAN} (Spec §11.4.2: E0801 is a
   * use-site error).
   */
  readonly emitDiagnostics?: boolean;
}

/**
 * Compound key for the registered `lswr_resolve` query (Master Plan §5).
 *
 * Interned via `JSON.stringify` by the Driver intern key. The
 * `query.target` DefId is the canonical ID for AMU Section 6 edges.
 */
export interface LswrResolveKey {
  /** Workspace module whose Σ backs this resolution. */
  readonly moduleId: number;
  /** The LSWR query payload. */
  readonly query: LswrQuery;
}

/**
 * The result of an LSWR query.
 *
 * Per the SUP rule (§11.4.2), the result is one of:
 *  - `Unique`: exactly one witness matched (after applying any active
 *    `using conform` masks).
 *  - `Ambiguous`: more than one witness matched; the diagnostic `E0801`
 *    was emitted; the resolver bound to `ErrorWitnessId` to permit
 *    continued compilation.
 *  - `None`: no witness matched; the diagnostic `E0802` was emitted.
 *  - `Error`: the query target or interface is an `Error`-typed DefId
 *    (no diagnostic emitted; cascading-error suppression per Spec §6.3).
 */
export type LswrResolution =
  | { readonly kind: "Unique"; readonly witness: WitnessEntry }
  | {
      readonly kind: "Ambiguous";
      readonly candidates: readonly WitnessEntry[];
      /** The fail-closed sentinel bound on ambiguity (§11.4.2 #5) — a
       * consumer that reads a witness out of an ambiguous resolution
       * without inspecting `kind` can never stamp a coincidental real
       * witness; the sentinel is distinct from every real witness UUID. */
      readonly witnessId: typeof ERROR_WITNESS_ID;
    }
  | { readonly kind: "None" }
  | { readonly kind: "Error" };

/**
 * A single LSWR diagnostic record.
 */
export interface LswrDiagnostic {
  /** The diagnostic code (`E0801` or `E0802`). */
  readonly code: string;
  /** Human-readable message. */
  readonly message: string;
  /** The source span of the offending query. */
  readonly span: SourceSpan;
  /** The DefId of the target type involved in the failed query. */
  readonly target: DefId;
  /** The DefId of the interface involved in the failed query. */
  readonly iface: DefId;
  /** Related witness traces (for `E0801`, the conflicting candidates). */
  readonly related: readonly WitnessEntry[];
}

/**
 * A `using conform T to I` lexical mask.
 *
 * When a `using conform` directive is in scope, all witnesses for `(T, I)`
 * are masked EXCEPT the one explicitly named in the directive. This
 * reduces `|W_match|` to exactly 1 for the lexical duration of the
 * `using` block.
 *
 * Per Spec §11.4.6 #4, `using conform from m` extracts the carried
 * witness from a stamped instance `m` and pushes a mask binding that
 * witness to the local scope. The `extractedFromInstance` field records
 * this provenance for diagnostic traceability.
 *
 * Instance-extraction masks additionally carry the directive's TEXTUAL
 * lexical range (`range*` fields): monomorphization is demand-driven,
 * so a mask pushed while stamping one function must not silently govern
 * witness queries originating from unrelated source positions. A mask
 * with a range applies only to queries whose span lies within the range
 * in the same file; a mask without a range applies file-wide (the
 * declaration-site module-directive masks, whose lexical scope is the
 * remainder of the file from the declaration onward — position-checked
 * by the binder).
 */
interface UsingMask {
  /** The target type's DefId. */
  readonly target: DefId;
  /** The interface's DefId. */
  readonly iface: DefId;
  /** The witness to bind (the only one not masked). */
  readonly witnessId: WitnessId;
  /** Whether this mask was extracted from a stamped instance (`using conform from m`). */
  readonly extractedFromInstance: boolean;
  /** The lexical range's file (absent = applies file-wide). */
  readonly rangeFile?: import("../common/Span").FileId;
  /** The lexical range's inclusive start (the directive's own position). */
  readonly rangeStartLine?: number;
  readonly rangeStartColumn?: number;
  /** The lexical range's inclusive end (the enclosing statement list's end). */
  readonly rangeEndLine?: number;
  readonly rangeEndColumn?: number;
}

/**
 * The LSWR resolver. Constructed once per compilation per module (each
 * module has its own Σ). The resolver is stateful: it maintains a stack
 * of `using conform` masks that are pushed/popped as `using` blocks are
 * entered/exited during demand-driven monomorphization.
 *
 * ## Demand-Driven Mask Application (§14.1, §11.4.2 #4)
 *
 * Masks are applied lazily at query time, NOT eagerly at parse time.
 * This is because the `using conform` directive's lexical scope is
 * determined by the source structure, but the resolver's queries are
 * demand-driven (a query is only issued when a generic call site is
 * monomorphized). The mask stack is managed by two production paths:
 * the Monomorphizer pushes the module-level directives lexically
 * active at the generic function's declaration (from
 * `ResolvedModule.usingConformMasksByDef`) around `stampInstantiation`,
 * and the Phase 7 body checker replays body-level directives in source
 * order while it walks each function body.
 */
export class LswrResolver {
  /** The module's conformance environment Σ. */
  private readonly sigma: ConformanceEnv;
  /** The stack of active `using conform` masks (top of stack is innermost). */
  private readonly maskStack: UsingMask[] = [];
  /** The accumulated diagnostics. */
  private readonly diagnostics: LswrDiagnostic[] = [];
  /** The number of `Unique` resolutions performed. */
  private uniqueCount: number;
  /** The number of `Ambiguous` resolutions encountered. */
  private ambiguousCount: number;
  /** The number of `None` resolutions encountered. */
  private noneCount: number;

  /**
   * Construct an `LswrResolver` for a module.
   *
   * @param sigma - The module's conformance environment.
   */
  public constructor(sigma: ConformanceEnv) {
    this.sigma = sigma;
    this.uniqueCount = 0;
    this.ambiguousCount = 0;
    this.noneCount = 0;
  }

  /**
   * Resolve a `(T, I)` query against the active Σ (with masks applied).
   *
   * Implements the SUP rule (§11.4.2):
   *  1. Query Σ for `(target, iface)`.
   *  2. Apply any active `using conform` mask for the same `(target, iface)`.
   *  3. If `|W_match| == 1`: bind this witness.
   *  4. If `|W_match| > 1`: emit `E0801`, return `Ambiguous`.
   *  5. If `|W_match| == 0`: emit `E0802`, return `None`.
   *
   * @param query - The query: `{ target, iface, span }`.
   * @returns The resolution.
   */
  public resolve(query: LswrQuery): LswrResolution {
    const matches: readonly WitnessEntry[] = this.sigma.query(query.target, query.iface);
    // Apply the innermost COVERING `using conform` mask for this
    // (target, iface) pair. §11.4.6 #4 lexical duration: an
    // instance-extraction mask only governs queries whose span is
    // textually inside the directive's block; queries from other files
    // / outside positions resolve under the next enclosing mask (or
    // unmasked) — never silently governed by a directive they precede
    // or escape.
    const mask: UsingMask | undefined = this.findActiveMask(query.target, query.iface, query.span);
    let filtered: readonly WitnessEntry[] =
      mask !== undefined ? matches.filter((w) => w.id === mask.witnessId) : matches;

    if (query.ifaceTypeNode !== undefined) {
      const queryIfaceCanon = canonicalizeType(query.ifaceTypeNode);
      filtered = filtered.filter((w) => {
        if (!w.decl || !w.decl.ifaceType) {
          return true;
        }
        return canonicalizeType(w.decl.ifaceType) === queryIfaceCanon;
      });
    }
    // NOTE (Spec §11.4.2 #3 — Strict Unambiguous Priority): there is NO
    // “distinct instantiations are individually unambiguous” carve-out.
    // A query without an `ifaceTypeNode` that matches several witnesses
    // of the same interface (e.g. `Subscript[Range]` and
    // `Subscript[RangeInclusive]`) is AMBIGUOUS — the resolver binds
    // `ErrorWitnessId` and emits `E0801`; it never guesses by
    // registration/import order. Callers that know which instantiation
    // they need must pass `ifaceTypeNode`; call sites that cannot,
    // disambiguate lexically with `using conform`.

    if (filtered.length === 1) {
      const witness: WitnessEntry = filtered[0]!;
      this.uniqueCount += 1;
      return { kind: "Unique", witness };
    }
    if (filtered.length > 1) {
      this.ambiguousCount += 1;
      const candidates: readonly WitnessEntry[] = filtered;
      const formatTypeNode = (node: TypeNode | undefined, fallback: string): string => {
        if (!node) return fallback;
        try {
          return canonicalizeType(node);
        } catch {
          return fallback;
        }
      };
      const candidatePaths: string = candidates
        .map((w) => {
          const targetStr = formatTypeNode(w.decl?.targetType, "Type");
          const ifaceStr = formatTypeNode(w.decl?.ifaceType, "Interface");
          return `module#${w.module}::${targetStr} as ${ifaceStr}`;
        })
        .join(", ");
      if (query.emitDiagnostics !== false) {
        this.diagnostics.push({
          code: E0801_AMBIGUOUS_CONFORMANCE,
          message: `Ambiguous conformance for interface on type — ${candidates.length} candidate(s): ${candidatePaths}; use 'using conform' to disambiguate`,
          span: query.span,
          target: query.target,
          iface: query.iface,
          related: candidates,
        });
      }
      return { kind: "Ambiguous", candidates, witnessId: ERROR_WITNESS_ID };
    }
    // filtered.length === 0
    this.noneCount += 1;
    if (query.emitDiagnostics !== false) {
      this.diagnostics.push({
        code: E0802_NO_CONFORMANCE,
        message: `No conformance for interface on type in scope; the compiler does not search parent modules or external packages`,
        span: query.span,
        target: query.target,
        iface: query.iface,
        related: [],
      });
    }
    return { kind: "None" };
  }

  /**
   * Find the innermost active `using conform` mask for a given
   * `(target, iface)` pair THAT COVERS the query's position.
   *
   * Range-restricted masks (instance extractions, §11.4.6 #4) apply
   * only to queries textually inside their directive's block; when the
   * innermost directive for the pair does not cover the query position
   * the search continues outward — an outer module-level directive (or
   * an enclosing extraction) still governs. A no-range mask (module
   * declaration-site directive) covers every position.
   *
   * @param target - The target type's DefId.
   * @param iface  - The interface's DefId.
   * @param span   - The query's span (position filtering).
   * @returns The innermost covering mask, or `undefined`.
   */
  private findActiveMask(target: DefId, iface: DefId, span: SourceSpan): UsingMask | undefined {
    for (let i: number = this.maskStack.length - 1; i >= 0; i -= 1) {
      const mask: UsingMask = this.maskStack[i]!;
      if (mask.target !== target || mask.iface !== iface) {
        continue;
      }
      if (mask.rangeFile === undefined) {
        return mask;
      }
      if (
        span.file === mask.rangeFile &&
        spanPositionAtOrAfter(span, mask.rangeStartLine ?? 0, mask.rangeStartColumn ?? 0) &&
        spanPositionAtOrBefore(
          span,
          mask.rangeEndLine ?? Number.MAX_SAFE_INTEGER,
          mask.rangeEndColumn ?? Number.MAX_SAFE_INTEGER,
        )
      ) {
        return mask;
      }
      // A range-restricted mask that does not cover the query position
      // is skipped — but the search does NOT fall through to an OUTER
      // directive for the SAME pair pushed by an inner enclosing scope:
      // innermost-covering-wins. (The loop continues outward, which is
      // exactly the required semantics.)
    }
    const absent: UsingMask | undefined = undefined;
    return absent;
  }

  /**
   * Push a `using conform T to I` mask. While this mask is active, only
   * the named witness will satisfy `(T, I)` queries (§11.4.2 #4).
   *
   * @param target       - The target type's DefId.
   * @param iface        - The interface's DefId.
   * @param witnessId    - The witness to bind.
   * @param fromInstance - `true` if extracted via `using conform from m` (§11.4.6 #4).
   * @param range        - Optional textual lexical range (`[start, end]` in
   *        one file) restricting the mask to queries originating inside
   *        the directive's block (§11.4.6 #4 block duration).
   */
  public pushMask(
    target: DefId,
    iface: DefId,
    witnessId: WitnessId,
    fromInstance: boolean,
    range?: {
      readonly file: import("../common/Span").FileId;
      readonly startLine: number;
      readonly startColumn: number;
      readonly endLine: number;
      readonly endColumn: number;
    },
  ): void {
    this.maskStack.push({
      target,
      iface,
      witnessId,
      extractedFromInstance: fromInstance,
      ...(range !== undefined
        ? {
            rangeFile: range.file,
            rangeStartLine: range.startLine,
            rangeStartColumn: range.startColumn,
            rangeEndLine: range.endLine,
            rangeEndColumn: range.endColumn,
          }
        : {}),
    });
  }

  /**
   * Pop the innermost `using conform` mask. Called when the monomorphizer
   * exits the lexical scope of a `using` block.
   */
  public popMask(): void {
    if (this.maskStack.length > 0) {
      this.maskStack.pop();
    }
  }

  /**
   * The current depth of the `using conform` mask stack.
   */
  public get maskDepth(): number {
    return this.maskStack.length;
  }

  /**
   * All LSWR diagnostics detected so far.
   */
  public get diagnosticsRef(): readonly LswrDiagnostic[] {
    return this.diagnostics;
  }

  /**
   * The number of `Unique` resolutions performed.
   */
  public get uniqueResolutionCount(): number {
    return this.uniqueCount;
  }

  /**
   * The number of `Ambiguous` resolutions encountered.
   */
  public get ambiguousResolutionCount(): number {
    return this.ambiguousCount;
  }

  /**
   * The number of `None` resolutions encountered.
   */
  public get noneResolutionCount(): number {
    return this.noneCount;
  }

  /**
   * The total number of LSWR queries issued.
   */
  public get totalQueryCount(): number {
    return this.uniqueCount + this.ambiguousCount + this.noneCount;
  }

  /**
   * The underlying ConformanceEnv Σ. Exposed so the Monomorphizer can
   * enumerate all witnesses when computing carried-witness polymorphism
   * (§11.4.6).
   */
  public get sigmaRef(): ConformanceEnv {
    return this.sigma;
  }
}

/**
 * A sentinel `WitnessId` used when LSWR resolution fails (E0801 or E0802).
 *
 * The sentinel is a stable, branded `0x` + 32 `f` hex string. It is
 * distinct from any real witness UUID (which is a SHA-256 truncation and
 * will not collide with this sentinel).
 */
export const ERROR_WITNESS_ID: WitnessId = "0xffffffffffffffffffffffffffffffff" as WitnessId;

/**
 * Construct a proactive {@link LswrQuery} at a synthetic span. Used when
 * issuing proactive LSWR queries for top-level `conform` declarations where
 * no call site span exists.
 *
 * @param target - The target type's DefId.
 * @param iface  - The interface's DefId.
 * @param ifaceTypeNode - Optional AST type node for span reporting.
 * @returns A proactive query.
 */
export function makeProactiveLswrQuery(
  target: DefId,
  iface: DefId,
  ifaceTypeNode?: TypeNode,
): LswrQuery {
  return ifaceTypeNode !== undefined
    ? { target, iface, span: SYNTHETIC_SPAN, ifaceTypeNode, emitDiagnostics: false }
    : { target, iface, span: SYNTHETIC_SPAN, emitDiagnostics: false };
}

/**
 * @deprecated Alias for {@link makeProactiveLswrQuery}. Use {@link makeProactiveLswrQuery} instead.
 */
export const makeSyntheticLswrQuery = makeProactiveLswrQuery;

/**
 * Whether a span's start position is at or after a `(line, column)`
 * position in textual order (§11.4.6 #4 lexical-range filtering).
 *
 * Spans on the same line compare by column; higher line numbers are
 * strictly after. The span's own file identity is checked by the caller.
 *
 * @param span   - The query's span.
 * @param line   - The range boundary line.
 * @param column - The range boundary column.
 */
function spanPositionAtOrAfter(span: SourceSpan, line: number, column: number): boolean {
  if (span.line !== line) {
    return span.line > line;
  }
  return span.column >= column;
}

/**
 * Whether a span's start position is at or before a `(line, column)`
 * position in textual order — the mirror of {@link spanPositionAtOrAfter}.
 *
 * @param span   - The query's span.
 * @param line   - The range boundary line.
 * @param column - The range boundary column.
 */
function spanPositionAtOrBefore(span: SourceSpan, line: number, column: number): boolean {
  if (span.line !== line) {
    return span.line < line;
  }
  return span.column <= column;
}
