/**
 * @file CtfeInterpreter.ts
 * @module asterc.phase6_meta_ctfe.ctfe
 *
 * Compile-Time Function Evaluation (CTFE) interpreter.
 *
 * Per Master Plan §12.4 / remediation Phase 2, CTFE evaluates MIR produced
 * exclusively by Phase 8 `mir_of`. There is no private AST→MIR builder.
 *
 * The interpreter inherits from {@link MetaVm} and shares the AST arena,
 * capabilities sandbox, and step counter. Nested meta/const calls demand
 * `mir_of` asynchronously through the active query context.
 */

import { type MirFunction } from "../mir/MirNodes";
import { type DefId } from "../common/Symbol";
import { type Result, err, notFound, type NotFound, type LookupResult, ok } from "../common/Result";
import { type MetaCapabilities } from "../driver/Workspace";
import { E0403_META_CALLS_NON_CONST, E0502_CONST_VALUE_LEAKS_CTFE_PTR } from "./HygieneContext";
import { MetaVm, metaValueLeaksCtfePointer, type MetaValue, type MetaVmError } from "./MetaVm";
import { QuoteExpander } from "./QuoteExpander";

/**
 * The signature of a callback that classifies a function DefId as `meta`,
 * `const`, `runtime`, or `extern`. Used to enforce the meta→const call
 * discipline (§11.8).
 */
export type FunKindProvider = (defId: DefId) => "meta" | "const" | "runtime" | "extern";

/**
 * Async MIR demand callback: resolves a DefId to Phase-8 `mir_of` result
 * through the active query context (remediation Phase 2 item 9).
 */
export type AsyncMirDemander = (defId: DefId) => Promise<LookupResult<MirFunction>>;

/**
 * The CTFE interpreter: a MIR bytecode interpreter that inherits from
 * {@link MetaVm}. All AST→MIR lowering goes through Phase 8 `mir_of`.
 */
export class CtfeInterpreter extends MetaVm {
  /**
   * Async MIR demander wired by the query orchestrator. Demands
   * `mir_of` through the active query context.
   */
  private asyncMirDemander: AsyncMirDemander | null = null;

  /** Owns quote arena tagging / Phase 5 construct conversion. */
  private readonly quoteExpander: QuoteExpander;

  /**
   * Construct a `CtfeInterpreter`.
   *
   * @param capabilities    - The granted meta capabilities.
   * @param funKindProvider - Classifies DefIds as meta/const/runtime/extern.
   * @param stepLimit       - The CTFE step limit (default 10,000,000).
   */
  public constructor(
    capabilities: MetaCapabilities,
    funKindProvider: FunKindProvider,
    stepLimit: number = 10_000_000,
  ) {
    super(
      capabilities,
      // `provideMirAsync` returns `Promise<LookupResult<MirFunction>>` which
      // matches `mirProvider`'s contract (also `Promise<LookupResult<MirFunction>>`).
      // The arrow function defers `this` access until the callback is invoked
      // (after super() has completed).
      (defId: DefId): Promise<LookupResult<MirFunction>> => this.provideMirAsync(defId),
      funKindProvider,
      stepLimit,
    );
    this.quoteExpander = new QuoteExpander(this.allocAst.bind(this), this.derefAst.bind(this));
    // Phase 5 item 3: MetaVm executes AST_ARENA_CONSTRUCT by delegating to
    // QuoteExpander's typed constructor with MIR-evaluated operands only.
    this.setArenaConstructOwner(this.quoteExpander);
  }

  /**
   * Access the QuoteExpander that owns quote compilation and arena
   * construction (remediation Phase 5).
   *
   * @returns The bound {@link QuoteExpander}.
   */
  public getQuoteExpander(): QuoteExpander {
    return this.quoteExpander;
  }

  /**
   * Wire the async MIR demander (Phase 2 item 9). Nested meta/const
   * calls demand `mir_of` through the active query context.
   *
   * @param demander - Async callback that awaits `ctx.demand("mir_of", defId)`.
   */
  public setAsyncMirDemander(demander: AsyncMirDemander): void {
    this.asyncMirDemander = demander;
  }

  /**
   * Field-index resolvers are unused after private AST→MIR removal (no-op).
   *
   * @param _resolver - Unused.
   */
  public setFieldIndexResolver(_resolver: ((fieldName: string) => number | null) | null): void {
    void _resolver;
  }

  /**
   * Enum-variant resolvers are unused after private AST→MIR removal (no-op).
   *
   * @param _resolver - Unused.
   */
  public setEnumVariantIndexResolver(_resolver: ((key: string) => number | null) | null): void {
    void _resolver;
  }

  /**
   * Demand Phase-8 MIR for `defId` via the wired async demander.
   *
   * @param defId - The DefId of the function to provide MIR for.
   * @returns `LookupResult<MirFunction>` — succeeds with the lowered `MirFunction`
   *   when the wired async demander can supply MIR for `defId`, or fails with
   *   `NotFound` when no demander is wired.
   */
  private async provideMirAsync(defId: DefId): Promise<LookupResult<MirFunction>> {
    if (this.asyncMirDemander === null) {
      return notFound<MirFunction>();
    }
    return this.asyncMirDemander(defId);
  }

  /**
   * Execute a Phase-8 {@link MirFunction} already produced by `mir_of`.
   *
   * @param defId - The DefId whose MIR is being evaluated.
   * @param mir   - The lowered MIR from `mir_of`.
   * @param args  - Call arguments.
   * @returns `ok(MetaValue)` on success; `err(MetaVmError[])` on failure.
   */
  public async evalMirFunction(
    defId: DefId,
    mir: MirFunction,
    args: readonly MetaValue[] = [],
  ): Promise<Result<MetaValue, readonly MetaVmError[]>> {
    if (mir.body === null) {
      this.emitError(
        E0403_META_CALLS_NON_CONST,
        `mir_of(DefId ${defId}) produced no MIR body for CTFE`,
        defId,
      );
      return err(this.errorsRef.slice());
    }
    // Reuse the public async evalCall path so hygiene frames, expansion tags,
    // step/yield machinery, and --profile-meta counters stay uniform
    // (Phase 5 items 8 / 10). Supply MIR through a one-shot demander.
    const previousDemander = this.asyncMirDemander;
    this.asyncMirDemander = async (requested: DefId): Promise<LookupResult<MirFunction>> => {
      if (requested === defId) {
        return ok<MirFunction, NotFound>(mir);
      }
      if (previousDemander === null) {
        return notFound<MirFunction>();
      }
      return previousDemander(requested);
    };
    try {
      // Phase 9 item 8: E0502 is enforced inside MetaVm.evalCall for every
      // successful return; evalMirFunction reuses that path.
      const result = await this.evalCall(defId, args);
      if (!result.ok) {
        return result;
      }
      // Defense-in-depth: re-check the boundary at the CTFE entry used by
      // const initializers (same E0502).
      if (metaValueLeaksCtfePointer(result.value)) {
        this.emitError(
          E0502_CONST_VALUE_LEAKS_CTFE_PTR,
          "const value cannot contain runtime pointer to CTFE allocation",
          defId,
        );
        return err(this.errorsRef.slice());
      }
      return result;
    } finally {
      this.asyncMirDemander = previousDemander;
    }
  }
}
