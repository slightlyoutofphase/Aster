/**
 * @file CStmtLowering.ts
 * @module asterc.phase10_codegen_c.cstmt_lowering
 *
 * MIR instruction → C statement lowering
 * (Master Plan §14.1, §16.1, §17.9, §17.10, §17.12, §17.24).
 *
 * The statement lowering walks each MIR control-flow block in declaration
 * order and emits the corresponding C statements. MIR `Goto`
 * instructions become C `goto` statements; MIR `Branch` instructions
 * become C `if/else` with `goto`s; MIR `Return` instructions become
 * C `return` statements (translated through the
 * {@link CPanicUnwind.translateReturn} for cleanup-aware returns).
 *
 * Per §17.24, pattern matching is completely lowered to MIR
 * conditional branches and tag checks. The C-emitter simply
 * translates MIR `Branch` instructions into C `if/else` and `goto`
 * statements.
 *
 * Type-aware casts: the lowering maintains a per-function `localTypes`
 * map (LocalId → TypeId) so it can insert explicit C casts whenever
 * the MIR's rvalue type may not match the destination's type. This
 * silences `-Wint-conversion` and `-Wincompatible-pointer-types`
 * warnings that would otherwise fire when a BinOp returns `int64_t`
 */

import type {
  MirInstr,
  MirBody,
  BasicBlock,
  Place,
  Operand,
  BlockId,
  Rvalue,
  Projection,
  LocalDecl,
} from "../mir/MirNodes";
import type { TypeInterner, TypeId, TypeRepr } from "../common/Types";
import { primType, fingerprintTypeRepr } from "../common/Types";
import { lengthExceedsExactRange } from "../common/LengthGuard";
import type { DefId, SymbolEntry } from "../common/Symbol";
import type { DefTable } from "../phase4_resolve/DefTable";
import type {
  SignatureChecker,
  Signature,
  FieldInfo,
} from "../phase5_signature_type/SignatureCheck";
import type { MirFunction, LocalId, DeferSite } from "../mir/MirNodes";
import { place as mirPlace } from "../mir/MirNodes";
import { CEmitter } from "./CEmitter";
import { CTypeLayout } from "./CTypeLayout";
import type { CTypeRecord } from "./CTypeLayout";
import { CExprLowering, utf8ByteLength } from "./CExprLowering";
import { CPanicUnwind, emitPanicCall } from "./CPanicUnwind";
import { escapeCStringLiteral } from "./CExprLowering";
import {
  mangleLocalName,
  mangleBlockLabel,
  mangleClosureEnvName,
  mangleClosureCallName,
  mangleAsyncFrameName,
} from "./CMangler";
import type { CVtableBuilder } from "./CVtableBuilder";
import { CClosureLowering, type ClosureSite, type ClosureCapture } from "./CClosureLowering";
import type { ClosureSiteMetadata, AsyncBlockSiteMetadata } from "../phase8_borrow/CfgBuilder";
import { sanitizeCIdent } from "./CTypeLayout";
import {
  buildSumArmInjection,
  findSumArmIndexForInjection as findSumArmIndexForInjectionShared,
  type SumInjectionSequence,
} from "./SumInjection";
import { ok, err, notFound, type NotFound, type LookupResult, type Result } from "../common/Result";
import { builtinDefIdByName } from "../common/Builtins";
import {
  collectAsyncSuspendStates,
  type CAsyncLowering,
  type AsyncFrameField,
  type AsyncPreFrameTypedef,
  type AsyncSite,
} from "./CAsyncLowering";

/**
 * The per-function shared panic landing label. Labels are function-scoped in C, and each
 * `CStmtLowering` instance lowers exactly one C function body (sync
 * body, closure body, or async poll — the last of which never uses the
 * landing), so a single fixed identifier cannot collide.
 */
const PANIC_LANDING_LABEL: string = "_aster_panic_landing";

/**
 * Sanitize a capture name into a valid C identifier suffix for the
 * env-struct field name. Mirrors the CfgBuilder's
 * `sanitizeCaptureIdent` helper.
 */
function sanitizeCaptureIdentForC(name: string): string {
  return sanitizeCIdent(name);
}

/**
 * Whether a place is a bare local reference (no projections).
 *
 * @param p - The place to inspect.
 * @returns `true` when the place has no projections.
 */
function isBare(p: Place): boolean {
  return p.projections.length === 0;
}

/**
 * Whether an rvalue is one of the shapes whose C lowering is a valid
 * condition expression. Used by
 * {@link CStmtLowering.computeBranchCondInlineSites} to restrict
 * branch-condition inlining to Bool-valued rvalues: comparison and
 * logical `BinOp`s, `UnaryOp` `Not`, `Use`, and `Cast`.
 *
 * @param rv - The rvalue to classify.
 * @returns `true` when the rvalue may be inlined into a `Branch`.
 */
function isBoolRvalue(rv: Rvalue): boolean {
  switch (rv.kind) {
    case "BinOp":
      return (
        rv.op === "Eq" ||
        rv.op === "Ne" ||
        rv.op === "Lt" ||
        rv.op === "Le" ||
        rv.op === "Gt" ||
        rv.op === "Ge" ||
        rv.op === "And" ||
        rv.op === "Or"
      );
    case "UnaryOp":
      return rv.op === "Not";
    case "Use":
    case "Cast":
      return true;
    case "Null":
    case "Ref":
    case "Ptr":
    case "Len":
    case "Discriminant":
    case "Aggregate":
    case "Repeat":
      return false;
    default: {
      const _exhaustive: never = rv;
      void _exhaustive;
      return false;
    }
  }
}

/**
 * One dispatch case of a match-switch plan.
 */
interface MatchSwitchCase {
  /** The enum tag (variant index) this case dispatches on. */
  readonly tagValue: bigint;
  /** The arm body block the test chain branched to. */
  readonly armBlock: BlockId;
}

/**
 * An emission-side `switch` plan for a lowered `match` test chain.
 *
 * The CfgBuilder lowers `match` per Master Plan §17.24 as a linear chain
 * of test blocks, each `Assign`ing a discriminant, `Assign`ing an `Eq`
 * against the variant tag, and `Branch`ing to the arm body or the next
 * test. For guard-free tag-only matches this is isomorphic to a C
 * `switch` over the discriminant: the tags are pairwise-distinct enum
 * variant indices, the arms only execute after a test succeeds (so the
 * scrutinee tag cannot change between tests), and the discriminant
 * expression is side-effect free. Emitting one `switch` (with
 * `default:` for the exhaustive fallback arm or the `else` body)
 * replaces O(N) sequential tag comparisons with a jump table.
 */
interface MatchSwitchPlan {
  /** Number of trailing head-block instructions the switch replaces. */
  readonly trailingTestInstrs: number;
  /** The discriminant operand (a bare-local Use of the scrutinee). */
  readonly discrOperand: Operand;
  /** The tag → arm-body dispatch cases, in arm order. */
  readonly cases: readonly MatchSwitchCase[];
  /** The block the `default:` case jumps to. */
  readonly defaultBlock: BlockId;
  /** Disc/cond temp locals whose C stores/read disappear. */
  readonly excludedLocals: ReadonlySet<number>;
}

/**
 * The parsed parameters of one lowered match tag-test group.
 */
interface MatchTestShape {
  /** The scrutinee operand of the `Discriminant` rvalue. */
  readonly discrOperand: Operand;
  /** The discriminant temp local. */
  readonly discLocal: number;
  /** The comparison temp local. */
  readonly condLocal: number;
  /** The variant tag this test compares against. */
  readonly tagValue: bigint;
  /** The arm body block (branch-then). */
  readonly armBlock: BlockId;
  /** The continuation block (branch-else). */
  readonly elseBlock: BlockId;
}

/** The skip reason when a group lacks the tag-test shape. */
type NotTagTest = "NotTagTest";

/**
 * Shape test for one lowered match test group
 * `[Assign(Discriminant), Assign(BinOp Eq), Branch]`.
 *
 * @param instrs - The candidate instruction group (exactly 3).
 * @returns `ok` with the parsed test parameters, or `err` with
 *          `"NotTagTest"` when the group does not have the shape.
 */
function matchTestShape(instrs: readonly MirInstr[]): Result<MatchTestShape, NotTagTest> {
  const discAssign: MirInstr | undefined = instrs[0];
  const condAssign: MirInstr | undefined = instrs[1];
  const branch: MirInstr | undefined = instrs[2];
  if (
    discAssign === undefined ||
    condAssign === undefined ||
    branch === undefined ||
    discAssign.kind !== "Assign" ||
    condAssign.kind !== "Assign" ||
    branch.kind !== "Branch"
  ) {
    return err<NotTagTest, MatchTestShape>("NotTagTest");
  }
  if (!isBare(discAssign.place) || discAssign.rvalue.kind !== "Discriminant") {
    return err<NotTagTest, MatchTestShape>("NotTagTest");
  }
  const discrOperand: Operand = discAssign.rvalue.operand;
  if (discrOperand.kind !== "Use" || !isBare(discrOperand.place)) {
    return err<NotTagTest, MatchTestShape>("NotTagTest");
  }
  if (!isBare(condAssign.place) || condAssign.rvalue.kind !== "BinOp") {
    return err<NotTagTest, MatchTestShape>("NotTagTest");
  }
  const eq: Extract<Rvalue, { kind: "BinOp" }> = condAssign.rvalue;
  if (eq.op !== "Eq" || eq.lhs.kind !== "Use" || !isBare(eq.lhs.place)) {
    return err<NotTagTest, MatchTestShape>("NotTagTest");
  }
  if (eq.lhs.place.local !== discAssign.place.local) {
    return err<NotTagTest, MatchTestShape>("NotTagTest");
  }
  if (eq.rhs.kind !== "Const" || eq.rhs.value.kind !== "Int") {
    return err<NotTagTest, MatchTestShape>("NotTagTest");
  }
  if (branch.cond.kind !== "Use" || !isBare(branch.cond.place)) {
    return err<NotTagTest, MatchTestShape>("NotTagTest");
  }
  if (branch.cond.place.local !== condAssign.place.local) {
    return err<NotTagTest, MatchTestShape>("NotTagTest");
  }
  return ok<MatchTestShape, NotTagTest>({
    discrOperand,
    discLocal: discAssign.place.local,
    condLocal: condAssign.place.local,
    tagValue: eq.rhs.value.value,
    armBlock: branch.then,
    elseBlock: branch.else,
  });
}

/**
 * Canonical identity of a discriminant operand (local id plus
 * projection chain) so all chain members are verified to test the same
 * scrutinee place.
 *
 * @param op - The operand (must be a bare Use).
 * @returns The identity string.
 */
function discriminantIdentity(op: Operand): string {
  if (op.kind !== "Use") {
    return "?";
  }
  const p: Place = op.place;
  return `${p.local as number}:${p.projections.length}`;
}

/**
 * `Finalizer::finalize` method registry entry (Master Plan §17.9 / §19).
 *
 * Generic finalizers (e.g. `Heap[T]`, `Task[T]`, `Counted[T]`) must be
 * monomorphized; {@link mangled} is only valid for non-generic methods.
 */
export interface FinalizerMethodEntry {
  /** The `finalize` method's DefId. */
  readonly methodDefId: DefId;
  /**
   * Pre-mangled non-generic symbol, or `null` when the method has
   * generic parameters and must be resolved via MonoIr.
   */
  readonly mangled: string | null;
}

/**
 * Map from a nominal type's DefId to its Finalizer method entry
 * (Master Plan §17.9).
 *
 * Built by {@link CCodegen} from each module's
 * `extendInstanceMethods` / `conformanceMethodToInterface` tables.
 * Types that do not implement `Finalizer` are absent from the map.
 */
export type FinalizerMethodMap = ReadonlyMap<DefId, FinalizerMethodEntry>;

/**
 * Demand-driven resolver for a Finalizer call at a Drop site
 * (Master Plan §15.4 / §17.9 / §19).
 *
 * @param methodDefId - The `finalize` method DefId.
 * @param placeTypeId - The concrete place type being dropped.
 * @returns Mangled §19 C symbol, or `NotFound` if unresolved.
 */
export type FinalizerNameResolver = (
  methodDefId: DefId,
  placeTypeId: TypeId,
) => LookupResult<string>;

/**
 * The MIR instruction → C statement lowering.
 *
 * Constructed once per function being lowered. The lowering walks
 * the function's MIR body block-by-block, emitting each block's
 * instructions as C statements.
 */
export class CStmtLowering {
  /** The type layout computer. */
  private readonly layout: CTypeLayout;
  /** The expression lowering (delegated to for rvalues/operands). */
  private readonly expr: CExprLowering;
  /** The panic-unwind emitter for this function. */
  private readonly panic: CPanicUnwind;
  /** The per-function local name table (LocalId → source name). */
  private readonly localNames: Map<number, string>;
  /** The per-function local type table (LocalId → TypeId). */
  private readonly localTypes: Map<number, TypeId>;
  /**
   * The per-function global-alias table (LocalId → static DefId).
   *
   * Populated in {@link lowerBody} from each {@link LocalDecl.globalDefId}.
   * A non-empty entry means the local is a synthetic alias for a
   * top-level `var static` (Spec §17.18); the expression lowering
   * emits the raw mangled global symbol for any `Place` that
   * references it, and the declaration loop skips it (the global is
   * already declared at file scope by the CCodegen emission passes).
   */
  private readonly globalDefIds: Map<number, DefId>;
  /**
   * The per-function local C type name table (LocalId → cTypeName).
   * Populated during the declaration pass so that the `else` branch
   * of {@link lowerAssign} can recover the C type even when
   * {@link placeTypeId} returns undefined (e.g. after MirCleanup
   * prunes the local from the body but the instruction survives).
   */
  private readonly localCTypes: Map<number, string>;
  /**
   * Branch-condition inline sites.
   *
   * Maps a Bool temp local id to the rvalue of its unique writer, for
   * temps whose only consumer is the `Branch` immediately following the
   * writer in the same block. The writer's `Assign` C emission is
   * skipped and `lowerBranch` emits the rvalue expression inline —
   * `if (_l2 < _l3)` instead of materializing `_l4 = _l2 < _l3; if
   * (_l4)`. Adjacency plus whole-body unique-def/unique-mention guards
   * make the rewrite behavior-preserving; see
   * {@link computeBranchCondInlineSites} for the full safety contract.
   */
  private branchCondInline: Map<number, Rvalue> = new Map<number, Rvalue>();
  /**
   * Match-switch plans keyed by the head block id. Computed per body by
   * {@link computeMatchSwitchChains}; consulted by {@link lowerBlock}
   * (to replace the head's trailing test group with a C `switch`) and
   * by the block-iteration loops (to skip consumed chain blocks).
   */
  private matchSwitchPlans: Map<number, MatchSwitchPlan> = new Map<number, MatchSwitchPlan>();
  /**
   * Block ids consumed by a match-switch plan (intermediate test blocks
   * and the constant-true fallback block). These blocks are skipped
   * entirely during emission — their effect is folded into the `switch`.
   */
  private matchSwitchConsumedBlocks: Set<number> = new Set<number>();
  /**
   * `defer` side blocks already registered with the panic-unwind
   * machinery (Master Plan §17.9 / §17.14).
   *
   * {@link preRegisterDeferSites} registers every site up front — the
   * §17.9 cleanup-frame decision must be final before any `Return` is
   * lowered — and the block-walk intercepts re-attempt registration as
   * they skip the side blocks. The guard makes registration idempotent
   * so a site's statements are never registered (and thus never
   * executed) twice.
   */
  private readonly registeredDeferBlocks: Set<number> = new Set<number>();
  /**
   * Locals whose unique writer is a materialization of a top-level
   * `const` item — `Assign(_lN, Use(Const GlobalRef T)))` where `T` is
   * a `constant` DefId.
   *
   * A shared borrow / immutable `Ref` of such a local can address the
   * const item's own C definition (`static const … _aster_pkg__T`)
   * directly instead of the stack copy, eliminating the copy local and
   * its load at the use site. Computed per body by
   * {@link computeConstItemMaterializations}; the const item's
   * definition emission is keyed off the *original* body's `GlobalRef`
   * operands, which this rewrite does not touch, so the addressed
   * object is always present in the TU (or externally linked for `pub`
   * items — the same visibility the value read relies on).
   */
  private constItemMaterials: Map<number, DefId> = new Map<number, DefId>();
  /**
   * Whether any `panic` terminator in this body has jumped to the shared
   * panic landing label.
   * The landing block itself is emitted once at the end of the function
   * body (just before the cleanup-frame epilogue) iff this flag is set.
   */
  private panicLandingUsed: boolean = false;
  /**
   * The signature checker (used to resolve callee return types for
   * Error-typed return-local refinement in {@link refineReturnValueLocals}).
   */
  private readonly checker: SignatureChecker;
  /**
   * The function's declared return type (or `null` for Void).
   *
   * Used by {@link lowerReturn} to insert an explicit C cast so that
   * the returned value matches the function's declared return type.
   * This silences `-Wint-conversion` and `-Wreturn-mismatch` warnings
   * that would otherwise fire when the MIR's return-value local has
   * a different C type than the function's declared return type
   * (e.g. the local is `void*` but the function returns `size_t`).
   */
  private readonly returnType: TypeRepr | null;
  /**
   * The type interner (used to intern the return type for layout
   * lookup).
   */
  private readonly interner: TypeInterner;
  /** The function's DefId. */
  private readonly defId: DefId;
  /** MIR body for locating await-resume blocks (Master Plan §17.13). */
  private readonly mirBody: MirBody | null;
  /** DefTable for ICE attribution (function names). */
  private readonly defTable: DefTable;
  /**
   * Closure-body raises override (Phase 7 closure isolation).
   *
   * When non-null, this replaces the `signatureOf(this.defId).raises`
   * lookup in {@link lowerReturn}. Closure bodies are lowered with a
   * CStmtLowering constructed from the ENCLOSING function's `defId`
   * (because the closure has no DefId of its own), so without this
   * override the closure body's `Return` would be lowered against the
   * enclosing function's `raises` signature — wrapping a plain `-> I32`
   * closure's return value in a spurious `Result[File, IOError]` struct
   * inherited from the enclosing `File.open` function. Set to an empty
   * array for closure bodies (closures declare their own `raises` list
   * on their Fn type, separate from the enclosing function).
   */
  private readonly closureRaises: readonly import("../common/Types").TypeRepr[] | null;
  /**
   * When true, {@link lowerBody} skips local declarations and
   * parameter assignments (they are handled by
   * {@link lowerClosureBodyInternal} for closure exec functions).
   */
  private closureBodyMode: boolean;
  /**
   * Nominal type DefId → Finalizer method entry (Master Plan §17.9).
   * Empty map when the codegen has no conformance data (e.g. string-
   * literal pool pre-pass).
   */
  private readonly finalizerMethods: FinalizerMethodMap;
  /**
   * Optional demand-driven Finalizer name resolver for generic
   * `finalize` methods (Master Plan §15.4 / §19).
   */
  private readonly finalizerNameResolver: FinalizerNameResolver | null;
  /**
   * Vtable builder used to resolve mangled conformance-instance
   * names when coercing a concrete value to `any Interface`
   * (Master Plan §17.8). May be `null` during the string-literal
   * pool pre-pass, which never emits call-site coercions.
   */
  private readonly vtableBuilder: CVtableBuilder | null;
  /**
   * Prescan (discovery) mode.
   *
   * The string-literal-pool pre-pass and the mono pre-pass run the FULL
   * body lowering against a throwaway `CEmitter` with the artifact-owning
   * collaborators deliberately nulled (vtableBuilder, closureLowering,
   * asyncLowering) so no vtable pair / closure / async artifact is
   * registered twice. Because `vtableBuilder` is null there, the
   * concrete→`any Interface` argument coercion cannot run — and previously
   * the call-argument fallback then fired its fail-closed F0903 gates
   * DURING the prescan, ICE-ing legal programs before the real emission
   * pass (which has the builder) ever ran.
   *
   * In prescan mode the call-argument coercion machinery is skipped
   * entirely: operand expressions are still lowered (string-literal
   * interning, interface-callee discovery, demand mono all keep
   * working), but the materialized argument text and the emission-context
   * invariants belong to the real pass alone. Any genuine type mismatch
   * still fails loudly — in the real emission pass, where those invariants
   * are enforceable.
   */
  public prescanMode: boolean = false;
  /**
   * Per-function closure-site metadata (Master Plan §17.7).
   *
   * Built into a {@link closureSiteByLocalId} map at constructor time
   * so {@link lowerAssign} can detect the placeholder `Const Null`
   * Assign pattern at each closure-site local and replace it with
   * the proper env-struct declaration + closure struct literal.
   *
   * Exposed via {@link closureSiteCount} for diagnostics.
   */
  private readonly closureSites: readonly ClosureSiteMetadata[] = [];

  /**
   * The number of closure sites registered for this function.
   * Provides a stable read of {@link closureSites} so the linter
   * recognizes the field as used for diagnostics.
   */
  public get closureSiteCount(): number {
    return this.closureSites.length;
  }

  /**
   * Number of `async do` sites in this function (Master Plan §17.13).
   */
  public get asyncBlockSiteCount(): number {
    return this.asyncBlockSites.length;
  }
  /**
   * Lookup from closure-site local id (the enclosing-function local
   * holding the placeholder Assign) to its {@link ClosureSiteMetadata}.
   * Built once at construction time; consulted in {@link lowerAssign}.
   */
  private readonly closureSiteByLocalId: Map<number, ClosureSiteMetadata>;
  /**
   * The shared closure-lowering sink (Master Plan §17.7). When a
   * closure site is encountered during lowering, the CStmtLowering
   * registers a {@link ClosureSite} with this sink so the env struct
   * typedef and exec function are emitted at the end of the
   * translation unit. May be `null` during the string-literal pool
   * pre-pass (which doesn't lower function bodies).
   */
  private readonly closureLowering: CClosureLowering | null;
  /**
   * Per-function `async do` sites (Master Plan §17.13).
   */
  private readonly asyncBlockSites: readonly AsyncBlockSiteMetadata[] = [];
  /**
   * Frame fields that nested-body lowerings request on the CURRENTLY
   * emitting async site (Master Plan §17.13 #2).
   *
   * A closure created inside an async poll body stores its env-struct
   * pointer in the closure value, which lives on the coroutine frame —
   * the env struct must live there too: a poll-function stack local
   * dies at every `return ASTER_POLL_PENDING`, so a closure called
   * after a suspend would dereference a dangling env. In poll mode the
   * closure placeholder appends its env struct here instead of emitting
   * a stack local, and the site registration merges these into
   * `frameFields`.
   */
  private readonly extraAsyncFrameFields: AsyncFrameField[] = [];
  /** Lookup from Task-local id → async-block site. */
  private readonly asyncBlockSiteByLocalId: Map<number, AsyncBlockSiteMetadata>;
  /** Shared async-lowering sink; `null` during string-literal prescan. */
  private readonly asyncLowering: CAsyncLowering | null;
  /**
   * When true, this lowering is emitting the body of a poll function:
   * locals live on `_f`, `Suspend` returns `ASTER_POLL_PENDING`, and
   * `Return` stores `_result` and returns `ASTER_POLL_READY`.
   */
  private readonly asyncPollMode: boolean;
  /**
   * `Suspend.resumeBlock` → C enum constant (e.g. `_SM_3_t_state_AWAIT1`).
   */
  private readonly resumeEnumByBlock: ReadonlyMap<number, string>;
  /** Site index used to mangle the cancel label and frame type. */
  private readonly asyncIndex: number;
  /** Monotonic counter for existential coercion temporaries. */
  private existentialTempCounter: number = 0;
  /**
   * Monotonic counter for compound-literal materialisation temporaries
   * (Master Plan §17). Per-function to avoid name collisions
   * across multiple call sites within the same function body.
   */
  private compoundLiteralTempCounter: number = 0;

  /**
   * Construct a statement lowering.
   *
   * @param _interner   - The type interner (used to intern the return type).
   * @param layout      - The type layout computer.
   * @param checker     - The signature checker (used for Call refinement).
   * @param _defTable   - The DefTable (unused; reserved for future use).
   * @param _mirFunc    - The MIR function being lowered (unused; the body
   *                      is passed to {@link lowerBody}).
   * @param expr        - The expression lowering.
   * @param panic       - The panic-unwind emitter.
   * @param localNames  - The per-function local name table.
   * @param returnType  - The function's declared return type, or `null`
   *                      for Void. Used by {@link lowerReturn} to cast
   *                      the returned value to the declared return type.
   * @param interner    - The type interner (for return-type layout lookup).
   * @param finalizerMethods - Map of nominal type DefId → Finalizer
   *                      method entry. Pass an empty map when
   *                      conformance data is unavailable.
   * @param vtableBuilder - Optional vtable builder for existential
   *                      coercion (Master Plan §17.8).
   * @param finalizerNameResolver - Optional MonoIr resolver for generic
   *                      Finalizer methods (Master Plan §15.4 / §19).
   * @param closureSites - Per-function closure-site metadata (Master
   *                      Plan §17.7). Defaults to an empty list.
   * @param closureLowering - Optional shared closure-lowering sink.
   *                      When `null` and a closure site is
   *                      encountered, the lowering emits a placeholder
   *                      zero-init instead of the proper env struct +
   *                      closure literal.
   */
  public constructor(
    _interner: TypeInterner,
    layout: CTypeLayout,
    checker: SignatureChecker,
    _defTable: DefTable,
    _mirFunc: MirFunction,
    expr: CExprLowering,
    panic: CPanicUnwind,
    localNames: Map<number, string>,
    returnType: TypeRepr | null = null,
    interner: TypeInterner | null = null,
    finalizerMethods: FinalizerMethodMap | null = null,
    vtableBuilder: CVtableBuilder | null = null,
    finalizerNameResolver: FinalizerNameResolver | null = null,
    closureSites: readonly ClosureSiteMetadata[] = [],
    closureLowering: CClosureLowering | null = null,
    closureRaises: readonly import("../common/Types").TypeRepr[] | null = null,
    asyncBlockSites: readonly AsyncBlockSiteMetadata[] = [],
    asyncLowering: CAsyncLowering | null = null,
    asyncPollMode: boolean = false,
    resumeEnumByBlock: ReadonlyMap<number, string> = new Map(),
    asyncIndex: number = 0,
  ) {
    void _interner;
    this.defTable = _defTable;
    this.defId = _mirFunc.defId;
    this.mirBody = _mirFunc.body;
    this.layout = layout;
    this.checker = checker;
    this.expr = expr;
    this.panic = panic;
    this.localNames = localNames;
    this.localTypes = new Map();
    this.localCTypes = new Map();
    this.globalDefIds = new Map();
    this.returnType = returnType;
    this.closureRaises = closureRaises;
    this.closureBodyMode = false;
    // Use the provided interner; if none was provided, fall back to
    // an unsafe unknown cast (the interner is required to intern the
    // return type for layout lookup).
    this.interner = interner ?? (null as unknown as TypeInterner);
    this.finalizerMethods = finalizerMethods ?? new Map();
    this.vtableBuilder = vtableBuilder;
    this.finalizerNameResolver = finalizerNameResolver;
    this.closureSites = closureSites;
    this.closureSiteByLocalId = new Map();
    for (const site of closureSites) {
      this.closureSiteByLocalId.set(site.closureLocalId, site);
    }
    this.closureLowering = closureLowering;
    this.asyncBlockSites = asyncBlockSites;
    this.asyncBlockSiteByLocalId = new Map();
    for (const site of asyncBlockSites) {
      this.asyncBlockSiteByLocalId.set(site.taskLocalId, site);
    }
    this.asyncLowering = asyncLowering;
    this.asyncPollMode = asyncPollMode;
    this.resumeEnumByBlock = resumeEnumByBlock;
    this.asyncIndex = asyncIndex;
    if (asyncPollMode) {
      this.expr.setAsyncPollMode(true);
    }
  }

  /**
   * Lower the entire function body to C statements.
   *
   * Emits the local variable declarations, the cleanup-frame
   * prologue, the control-flow-block labels and their instructions, and
   * the cleanup-frame epilogue.
   *
   * @param emitter - The C emitter to write to.
   * @param body    - The MIR body to lower.
   */
  public lowerBody(emitter: CEmitter, body: MirBody): void {
    if (this.asyncPollMode) {
      this.lowerAsyncPollBody(emitter, body);
      return;
    }
    // When in closure body mode, skip declarations — they were
    // already emitted by lowerClosureBodyInternal.
    if (this.closureBodyMode) {
      // Closure bodies get the same §17.9 cleanup frame as top-level
      // functions when they contain synchronous defers: a panic inside
      // the closure (or a callee) must unwind through the closure's own
      // frame and run its pending defers. The frame declarations come
      // after the closure's local declarations (still before any
      // statement) and every Return inside routes through
      // translateReturn to the cleanup label.
      this.preRegisterDeferSites(body);
      this.panic.emitFinalResultDecl(emitter);
      this.panic.emitPrologue(emitter);
      this.emitBlocks(emitter, body);
      // Closure bodies share the same panic-landing
      // scheme; the label lands at the closure function's tail.
      this.emitPanicLandingBlock(emitter);
      this.panic.emitEpilogue(emitter);
      return;
    }
    // Register every local's TypeId so subsequent Assign/Move/Copy
    // operations can insert type-aware casts.
    for (const local of body.locals) {
      this.localTypes.set(local.id, local.type);
      // Register global-alias locals (synthetic locals aliasing a
      // top-level `var static`, Spec §17.18) so the expression
      // lowering can emit the raw mangled global symbol for any
      // `Place` that references them. Without this, an assignment
      // like `RNG_SEEDED = true` would emit `_l{N} = 1;` (a store to
      // a non-existent local) instead of the direct global store.
      if (local.globalDefId !== undefined) {
        this.globalDefIds.set(local.id, local.globalDefId);
      }
    }
    // Refine Error-typed locals by scanning rvalue types. When the body
    // typechecker could not infer a local's type (e.g. for temporaries
    // produced by binary ops whose result type was inferred only on the
    // rvalue), the local is stamped with the `Error` poison type, which
    // lowers to `void*`. This is unsound for arithmetic locals: the C
    // compiler rejects `(void*) & 0xE0`. Recover the concrete type from
    // the rvalue's own `.type` field when available.
    this.refineErrorTypedLocals(body);
    // Populate the local C-type map BEFORE the defer sites are
    // pre-registered: `registerDeferBlockStatements` lowers each defer
    // body's chain into a throwaway emitter, and that lowering consults
    // `localCTypes` (via the operand C-type helpers) to keep its casts
    // identical to the inline emission. The declaration loop below
    // re-runs the same computation when it emits each declaration.
    for (const local of body.locals) {
      if (local.globalDefId !== undefined) {
        continue;
      }
      if (local.envMapping !== undefined) {
        continue;
      }
      const refinedTypeId: TypeId | undefined = this.localTypes.get(local.id);
      const effectiveTypeId: TypeId = refinedTypeId ?? local.type;
      this.localCTypes.set(local.id, this.layout.layoutOf(effectiveTypeId).cTypeName);
    }
    // Pre-register every `defer` site BEFORE the declarations are
    // emitted: the registered statement texts name the locals the
    // deferred statements read, and those locals must be declared
    // `volatile` (C11 7.13.2.1p3 — non-volatile objects modified
    // between setjmp and longjmp are indeterminate when the cleanup
    // block reads them). See computeUnwindVolatileLocalIds. The shared
    // expression-lowering maps must be wired BEFORE this point: the
    // throwaway-emitter defer lowering resolves operand types through
    // them, and a stale/absent map mis-types the defer's own temps.
    this.expr.setLocalTypeMap(this.localTypes);
    this.expr.setGlobalDefIdMap(this.globalDefIds);
    this.preRegisterDeferSites(body);
    // Compute the set of reachable blocks. Unreachable blocks
    // (e.g. blocks after an unconditional Return/Goto that have no
    // predecessors) would emit dead C labels, triggering GCC's
    // -Wunused-label warning. We skip emitting them entirely.
    const reachableBlocks: Set<number> = this.computeReachableBlocks(body);
    // Share the refined localTypes map with the expression lowering so
    // it can recover concrete types for BinOp/UnaryOp operands whose
    // own declared type is `Error`.
    this.expr.setLocalTypeMap(this.localTypes);
    this.expr.setGlobalDefIdMap(this.globalDefIds);
    // Track which locals are parameters so we can emit `_l{N} = _arg{N-1}`
    // assignments after the declaration block. We emit the assignments as
    // separate statements (rather than as initializers on the declaration)
    // so the local's C type can remain the MIR-local type (which the
    // `refineErrorTypedLocals` pass may have relaxed to `void*` for
    // TypeVar-bearing locals in generic functions). The signature's
    // parameter type may be a specific unsubstituted typedef (e.g.
    // `_aster_core__TaskVTable_t*`) that wouldn't match downstream
    // aggregate-literal field types (e.g. `const aster_task_vtable_t*`).
    // Keeping the local as `void*` lets gcc implicitly convert it to
    // whatever the downstream usage requires (with a warning, not a
    // hard error).
    const paramAssignments: string[] = [];
    // Locals that are read / address-taken in the body — used to apply
    // `ASTER_UNUSED` only where a decl is legitimately unread
    // (e.g. an unused parameter), not on every local by default.
    const readLocals: Set<number> = this.collectReadLocalIds(body);
    // Precompute branch-condition inline sites and
    // match-switch plans. Temps whose stores are inlined / folded into a
    // switch are no longer read (nor written) in C, so they must be
    // treated as unread for the `ASTER_UNUSED` decision below.
    this.branchCondInline = this.computeBranchCondInlineSites(body);
    const switchAnalysis: ReturnType<typeof this.computeMatchSwitchChains> =
      this.computeMatchSwitchChains(body);
    this.matchSwitchPlans = switchAnalysis.plans;
    this.matchSwitchConsumedBlocks = switchAnalysis.consumed;
    // Precompute const-item materialization locals for
    // the shared-borrow / immutable-Ref address-of rewrites.
    this.computeConstItemMaterializations(body);
    for (const inlineId of this.branchCondInline.keys()) {
      readLocals.delete(inlineId);
    }
    for (const excludedId of switchAnalysis.excludedLocals) {
      readLocals.delete(excludedId);
    }
    // Locals that are whole-local assigned before any read — per
    // Master Plan §17, these do not need zero-init.
    const assignedLocals: Set<number> = this.collectAssignedLocalIds(body);
    // C11 7.13.2.1p3: locals read by the §17.9 cleanup block after a
    // longjmp (the deferred statements' operands and the completion
    // flags) must be volatile-qualified, or their values are
    // indeterminate. Probe-proven silent-wrong-data without it: the
    // completion flag kept its pre-longjmp value only by
    // optimization-dependent accident, double-running an already-fired
    // defer.
    const unwindVolatileLocals: Set<number> = this.computeUnwindVolatileLocalIds(body);
    for (const local of body.locals) {
      const localIdNum: number = local.id;
      // Global-alias locals (synthetic aliases for top-level `var static`
      // globals, Spec §17.18) are NOT declared as C locals — the global
      // is already declared at file scope by the CCodegen emission passes.
      // Emitting `_l{N} = {0};` would shadow the global and break the
      // assignment. Skip the declaration entirely; the expression
      // lowering emits the raw mangled global symbol for any `Place`
      // that references this local.
      if (local.globalDefId !== undefined) {
        continue;
      }
      // Env-mapped locals (closure captures, Master Plan §17.7) have
      // no C storage — they're accessed via `_c->_cap_<name>`. Skip
      // their declaration; the expression lowering emits the env-field
      // access for any Place that references this local.
      if (local.envMapping !== undefined) {
        continue;
      }
      const localName: string = mangleLocalName(
        localIdNum,
        this.localNames.get(localIdNum) ?? null,
      );
      const refinedType: TypeId | undefined = this.localTypes.get(local.id);
      const effectiveType: TypeId = refinedType ?? local.type;
      const record = this.layout.layoutOf(effectiveType);
      this.localCTypes.set(localIdNum, record.cTypeName);
      const isParam: boolean = localIdNum >= 1 && localIdNum <= body.argCount;
      if (isParam) {
        const sig = this.checker.signatureOf(this.defId);
        const paramInfo = sig.params[localIdNum - 1];
        const paramTypeRepr = paramInfo !== undefined ? paramInfo.ty : undefined;
        let paramTid: TypeId | undefined =
          paramTypeRepr !== undefined ? this.interner.intern(paramTypeRepr) : undefined;
        // MonoIr keeps the generic source DefId. `signatureOf` may still
        // mention TypeVar `T` while `_argN` was emitted from the
        // specialized MIR local (Master Plan §16). Never demand C layout
        // of the unspecialized template — the local type is the ABI.
        if (paramTid !== undefined && this.layout.isGenericTemplateType(paramTid)) {
          paramTid = effectiveType;
        }
        const isZst =
          record.isZst || (paramTypeRepr !== undefined && paramTypeRepr.kind === "Void");
        let paramCTypeName: string | null = null;
        if (paramTid !== undefined) {
          try {
            paramCTypeName = this.layout.layoutOf(paramTid).cTypeName;
          } catch {
            paramCTypeName = null;
          }
        }
        const isParamPointer =
          paramCTypeName !== null && (paramCTypeName.endsWith("*") || paramCTypeName === "void*");
        const isParamScalarOrPointer =
          isParamPointer ||
          (paramCTypeName !== null &&
            (paramCTypeName === "uint8_t" ||
              paramCTypeName === "int8_t" ||
              paramCTypeName === "uint16_t" ||
              paramCTypeName === "int16_t" ||
              paramCTypeName === "uint32_t" ||
              paramCTypeName === "int32_t" ||
              paramCTypeName === "uint64_t" ||
              paramCTypeName === "int64_t" ||
              paramCTypeName === "size_t" ||
              paramCTypeName === "intptr_t" ||
              paramCTypeName === "uintptr_t" ||
              paramCTypeName === "float" ||
              paramCTypeName === "double" ||
              paramCTypeName === "bool"));
        if (!isZst) {
          if (paramCTypeName === record.cTypeName) {
            paramAssignments.push(`${localName} = _arg${localIdNum - 1};`);
          } else if (
            isParamPointer &&
            paramCTypeName === "void*" &&
            !record.cTypeName.endsWith("*") &&
            record.cTypeName !== "void*"
          ) {
            // Monomorphized bodies declare `_argN` from the specialized
            // MIR local type, while `signatureOf` still sees the generic
            // TypeVar (layout `void*`). Copy by value — never cast a
            // struct through `uintptr_t` (Master Plan §15.4 / §16).
            paramAssignments.push(`${localName} = _arg${localIdNum - 1};`);
          } else if (record.cTypeName === "void*" || record.cTypeName.endsWith("*")) {
            if (isParamScalarOrPointer) {
              paramAssignments.push(
                `${localName} = ((${record.cTypeName})((uintptr_t)(_arg${localIdNum - 1})));`,
              );
            } else {
              // Fail closed. The previous fallback assigned NULL
              // to a non-scalar parameter local — invalid C for a struct
              // and silently wrong data for any layout where it compiled.
              this.expr.reportIce(
                "F0903",
                `parameter ${localName} (C type ${record.cTypeName}) has no representable copy from its argument; the previous fallback assigned NULL`,
              );
              paramAssignments.push(`${localName} = NULL;`);
            }
          } else if (isParamScalarOrPointer && paramCTypeName !== null && isParamPointer) {
            paramAssignments.push(
              `${localName} = ((${record.cTypeName})((uintptr_t)(_arg${localIdNum - 1})));`,
            );
          } else {
            paramAssignments.push(
              `memcpy(&${localName}, &_arg${localIdNum - 1}, sizeof(${record.cTypeName}));`,
            );
          }
        }
      }
      // `Never` layouts to the incomplete C type `void`, which cannot
      // be used as a local variable declaration. Map it to the same
      // ZST struct used for Aster `Void` so the TU remains well-formed.
      let cTypeName: string = record.cTypeName;
      let isZstDecl: boolean = record.isZst;
      if (cTypeName === "void") {
        cTypeName = "aster_void_t";
        isZstDecl = true;
      }
      // Pass 3 — skip declaring unread ZST / Void locals in C. Locals that
      // are still read (e.g. returned ZST structs like `AsyncShield {}`)
      // must keep a decl so `return _lN;` is well-formed.
      if (isZstDecl && !readLocals.has(localIdNum)) {
        continue;
      }
      const zstMarker: string = isZstDecl ? " /* ZST */" : "";
      // Per Master Plan §17: Emit a plain uninitialised
      // declaration for any local that is guaranteed by the MIR to be
      // written before any read. Reserve `{0}` exclusively for true
      // zero-initialisation points required by the language semantics.
      // This avoids the overhead of zeroing a large struct that is
      // immediately overwritten, and prevents zero-init from masking
      // lifetime bugs where a temporary's value is used after its
      // lifetime has ended.
      const isAssignedBeforeRead: boolean = assignedLocals.has(localIdNum);
      // §17.9 defer completion-flag locals are a true semantic
      // zero-initialization point: the cleanup block reads the flag on
      // the unwind path, where no inline assignment may have run yet.
      // The MIR's arm/store instructions do NOT satisfy the
      // initialization requirement.
      const isDeferFlagLocal: boolean = this.deferFlagLocalIds(body).has(localIdNum);
      const initSuffix: string = isZstDecl
        ? " = {}"
        : isDeferFlagLocal || !isAssignedBeforeRead
          ? " = {0}"
          : "";
      const unusedAttr: string = readLocals.has(localIdNum) ? "" : " ASTER_UNUSED";
      // `volatile` is emitted as a SUFFIX qualifier on the C type so it
      // qualifies the DECLARED object for every C type shape: for a
      // pointer-typed local `uint8_t* volatile _lN` (volatile pointer
      // object — `volatile uint8_t*` would instead qualify the pointee).
      const volatileSuffix: string = unwindVolatileLocals.has(localIdNum) ? " volatile" : "";
      emitter.appendLine(
        `${cTypeName}${volatileSuffix} ${localName}${unusedAttr}${initSuffix};${zstMarker}`,
      );
    }
    // Emit the parameter-copy assignments after all local declarations
    // (C requires all declarations to appear before statements in a block,
    // though C99 allows mixed declarations and statements — we keep the
    // conservative ordering for portability with older C compilers and
    // to match the existing codegen style).
    for (const assign of paramAssignments) {
      emitter.appendLine(assign);
    }
    this.preRegisterDeferSites(body);
    this.panic.emitFinalResultDecl(emitter);
    this.panic.emitPrologue(emitter);
    for (const block of body.blocks) {
      // Master Plan §17.14 + §17.9: `defer` side blocks are registered
      // with the panic-unwind machinery (see preRegisterDeferSites —
      // registration is idempotent) instead of being emitted inline.
      if ((body.deferSites ?? []).some((s: DeferSite): boolean => s.blockId === block.id)) {
        this.registerDeferBlockStatements(block, this.deferSiteForBlock(body, block.id));
        continue;
      }
      // Test-chain blocks consumed by a match `switch` are
      // folded into the head block's switch statement.
      if (this.matchSwitchConsumedBlocks.has(block.id)) {
        continue;
      }
      // Skip unreachable blocks. A block is unreachable if it
      // has no predecessors AND is not the entry block (block 0). Emitting
      // dead blocks produces unused C labels (GCC -Wunused-label).
      if (!reachableBlocks.has(block.id)) {
        continue;
      }
      this.lowerBlock(emitter, block);
    }
    // One shared panic landing block per function.
    // Every `panic` terminator (the handle-expansion error paths and
    // explicit `panic` statements) jumps here instead of carrying its
    // own inline `aster_panic` call after its (distinct) drop list.
    this.emitPanicLandingBlock(emitter);
    this.panic.emitEpilogue(emitter);
  }

  /**
   * Emit the jump to the shared panic landing block and mark the landing as used so the
   * function tail emits it exactly once.
   *
   * The drops that precede each panic path stay per-path (they name
   * path-specific live locals); only the identical trailing
   * `aster_panic("panic")` call is shared. The landing sits after all
   * block labels and before the cleanup-frame epilogue; `aster_panic`
   * does not return (longjmp or abort), so the fall-through into the
   * epilogue region is unreachable, exactly as with the previous
   * inline-call shape.
   *
   * Async poll bodies are excluded: their `Return(Never)` paths stay
   * inline (poll state machines carry structural `return
   * ASTER_POLL_*` plumbing that a forward goto must not bypass), and
   * the {@link lowerAssign} panic site likewise keeps the inline call
   * when lowering a poll body.
   *
   * @param emitter - The C emitter to write to.
   */
  private emitPanicLandingGoto(emitter: CEmitter): void {
    this.panicLandingUsed = true;
    emitter.appendLine(`goto ${PANIC_LANDING_LABEL};`);
  }

  /**
   * Emit the shared panic landing block when (and only when) some panic
   * path in this body jumped to it. Called from the two body-tail
   * points ({@link lowerBody}'s synchronous tail and its closure-mode
   * tail); async poll bodies never reach either with the flag set.
   *
   * @param emitter - The C emitter to write to.
   */
  private emitPanicLandingBlock(emitter: CEmitter): void {
    if (!this.panicLandingUsed) {
      return;
    }
    emitter.appendBlank();
    emitter.appendRaw(`${PANIC_LANDING_LABEL}:`);
    emitter.appendLine(" ASTER_UNUSED;");
    emitter.appendLine(emitPanicCall('"panic"'));
  }

  /**
   * The C type name of an rvalue's result when it can be determined
   * statically.
   *
   * `Ref` / `Ptr` / `Len` / `Discriminant` rvalues have no statically
   * declared result type in MIR and yield `null`; Error-poisoned types
   * also yield `null` (their C layout is the `void*` poison, not a
   * reliable equality target).
   *
   * @param rv - The rvalue to inspect.
   * @returns The result C type name, or `null` when unknown.
   */
  private rvalueCTypeNameIfKnown(rv: Rvalue): LookupResult<string> {
    switch (rv.kind) {
      case "Use":
        return this.operandCTypeIfKnown(rv.operand);
      case "BinOp":
      case "UnaryOp":
      case "Cast":
      case "Repeat":
      case "Aggregate":
      case "Null": {
        const tid: TypeId =
          rv.kind === "Aggregate" ? rv.ty : (rv as { readonly type: TypeId }).type;
        const repr: TypeRepr = this.interner.resolve(tid);
        if (repr.kind === "Error") {
          return notFound<string>();
        }
        // Unsubstituted generic templates must never reach C layout
        // (F0907); their rvalues keep the conservative cast.
        if (this.layout.isGenericTemplateType(tid)) {
          return notFound<string>();
        }
        return ok<string, NotFound>(this.layout.layoutOf(tid).cTypeName);
      }
      case "Ref":
      case "Ptr":
      case "Len":
      case "Discriminant":
        return notFound<string>();
      default: {
        const _exhaustive: never = rv;
        void _exhaustive;
        return notFound<string>();
      }
    }
  }

  /**
   * The C type name of an operand when statically known; `null` when
   * unknown or Error-poisoned.
   *
   * @param op - The operand to inspect.
   * @returns The C type name, or `null`.
   */
  private operandCTypeIfKnown(op: Operand): LookupResult<string> {
    const res: LookupResult<TypeId> = this.expr.operandTypeIdStrict(op);
    if (!res.ok) {
      return notFound<string>();
    }
    const repr: TypeRepr = this.interner.resolve(res.value);
    if (repr.kind === "Error") {
      return notFound<string>();
    }
    // Unsubstituted generic templates must never reach C layout (F0907);
    // their operands keep the conservative cast.
    if (this.layout.isGenericTemplateType(res.value)) {
      return notFound<string>();
    }
    return ok<string, NotFound>(this.layout.layoutOf(res.value).cTypeName);
  }

  /**
   * Emit a scalar assignment with the destination cast unless the
   * rvalue's C type already equals the destination's — a provably
   * no-op cast.
   *
   * @param rvalue         - The assigned rvalue (for C-type lookup).
   * @param dest           - The lowered destination expression.
   * @param value          - The lowered rvalue expression.
   * @param destCTypeName  - The destination's C type name.
   * @returns The full assignment statement text.
   */
  private assignScalarUnlessNoop(
    rvalue: Rvalue,
    dest: string,
    value: string,
    destCTypeName: string,
  ): string {
    const valueCTypeRes: LookupResult<string> = this.rvalueCTypeNameIfKnown(rvalue);
    if (valueCTypeRes.ok && valueCTypeRes.value === destCTypeName) {
      return `${dest} = ${value};`;
    }
    return `${dest} = ((${destCTypeName})(${value}));`;
  }

  /**
   * The C type name of a direct callee's return value when statically
   * known; `null` for
   * indirect callees, raising callees (whose C result is a `Result`
   * record handled separately), and Error-poisoned signatures.
   *
   * @param calleeDefId  - The direct callee DefId, when known.
   * @param calleeRaises - Whether the callee's signature raises.
   * @returns The return C type name, or `null` when unknown.
   */
  private callResultCTypeNameIfKnown(
    calleeDefId: DefId | undefined,
    calleeRaises: boolean,
  ): LookupResult<string> {
    if (calleeDefId === undefined || calleeRaises) {
      return notFound<string>();
    }
    const sig: Signature = this.checker.signatureOf(calleeDefId);
    if (sig.returnType === null) {
      return notFound<string>();
    }
    const tid: TypeId = this.interner.intern(sig.returnType);
    const repr: TypeRepr = this.interner.resolve(tid);
    if (repr.kind === "Error") {
      return notFound<string>();
    }
    // Generic (TypeVar-bearing) return types layout as the `void*`
    // erasure at best and reach `C layout` fatal F0907 at worst — the
    // destination cast is load-bearing for them, so keep it.
    if (this.layout.isGenericTemplateType(tid)) {
      return notFound<string>();
    }
    return ok<string, NotFound>(this.layout.layoutOf(tid).cTypeName);
  }

  /**
   * Build the return-value expression with the declared-return-type
   * cast unless the value's C type already equals it — a provably
   * no-op cast.
   *
   * @param value            - The returned MIR operand.
   * @param valueExpr        - The lowered value expression.
   * @param isComposite      - Whether the return type is composite
   *                           (composite returns are never cast).
   * @param returnCTypeName  - The declared return type's C name.
   * @returns The return expression text.
   */
  private castReturnExprUnlessNoop(
    value: Operand,
    valueExpr: string,
    isComposite: boolean,
    returnCTypeName: string,
  ): string {
    if (isComposite) {
      return valueExpr;
    }
    const valueCTypeRes: LookupResult<string> = this.operandCTypeIfKnown(value);
    if (valueCTypeRes.ok && valueCTypeRes.value === returnCTypeName) {
      return valueExpr;
    }
    return `((${returnCTypeName})(${valueExpr}))`;
  }

  private emitBlocks(emitter: CEmitter, body: MirBody): void {
    // Precompute branch-condition inline sites and
    // match-switch plans for the closure / async-poll emission paths (the
    // synchronous path computes the same maps inside {@link lowerBody}).
    this.branchCondInline = this.computeBranchCondInlineSites(body);
    const switchAnalysis: ReturnType<typeof this.computeMatchSwitchChains> =
      this.computeMatchSwitchChains(body);
    this.matchSwitchPlans = switchAnalysis.plans;
    this.matchSwitchConsumedBlocks = switchAnalysis.consumed;
    // Const-item materialization locals (same
    // precomputation contract as the maps above).
    this.computeConstItemMaterializations(body);
    const reachableBlocks: Set<number> = this.computeReachableBlocks(body);
    const deferBlockIds: ReadonlySet<number> = new Set<number>(
      (body.deferSites ?? []).map((s: DeferSite): number => s.blockId),
    );
    for (const block of body.blocks) {
      // Master Plan §17.14 + §17.9: `defer` side blocks are registered
      // with the panic-unwind machinery (see preRegisterDeferSites —
      // registration is idempotent) instead of being emitted inline.
      // For async bodies their statements execute immediately prior to
      // the `DONE` state and on the `CANCEL` branch of the async state
      // machine; for sync closure bodies they back the §17.9 cleanup
      // block registered in the closureBodyMode branch above.
      if (deferBlockIds.has(block.id)) {
        this.registerDeferBlockStatements(block, this.deferSiteForBlock(body, block.id));
        continue;
      }
      // Test-chain blocks consumed by a match `switch` are
      // folded into the head block's switch statement.
      if (this.matchSwitchConsumedBlocks.has(block.id)) {
        continue;
      }
      if (!reachableBlocks.has(block.id)) {
        continue;
      }
      this.lowerBlock(emitter, block);
    }
  }

  /**
   * Register a `defer` side block's statements with the panic-unwind
   * machinery (Master Plan §17.14).
   *
   * The defer body's straight-line block chain is lowered structurally
   * into a throwaway emitter via {@link lowerDeferChainInto}: no block
   * label is ever emitted, each `Call`'s continuation `goto` is removed
   * after verifying it targets exactly that call's `next` block, and
   * the chain's terminal resume `Goto` ends the walk. The registered
   * text must be plain statements only: the poll lowering re-emits it
   * at every `Return` site and on the `CANCEL` branch, where a C label
   * would be defined more than once and a `goto` could not reach a
   * target that is never emitted at those sites.
   *
   * Because the MIR builder terminates the current block after every
   * call, a defer body with several statements spans several blocks
   * chained by `Call` `next` edges; following the chain registers the
   * WHOLE body. Any non-straight-line transfer inside the chain
   * (`Branch`, `Suspend`, a mid-block `Goto`, a call with an unwind
   * target) is rejected with a codegen diagnostic before any text is
   * registered — those transfers target blocks that are unreachable
   * from the function entry and would otherwise be silently dropped,
   * corrupting the defer's cleanup semantics.
   *
   * @param block - The `defer` side block (the body's first block).
   * @param site  - The {@link DeferSite} the block belongs to, when
   *                known. Supplies the completion-flag local for a
   *                synchronous site (Master Plan §17.9). May be `null`
   *                for redundant re-registration attempts, in which
   *                case previously-registered state wins.
   */
  private registerDeferBlockStatements(block: BasicBlock, site: DeferSite | null = null): void {
    // Idempotent per site: preRegisterDeferSites registers every site
    // up front (the §17.9 frame decision must be final before any
    // Return is lowered), and the block-walk intercepts call this again
    // as they skip the side blocks. Without the guard each site would
    // register twice and the cleanup block would run it twice.
    if (this.registeredDeferBlocks.has(block.id)) {
      return;
    }
    this.registeredDeferBlocks.add(block.id);
    const blockById: Map<number, BasicBlock> = new Map();
    if (this.mirBody !== null) {
      for (const b of this.mirBody.blocks) {
        blockById.set(b.id, b);
      }
    }
    const tempEmitter: CEmitter = new CEmitter();
    tempEmitter.pushIndent();
    this.lowerDeferChainInto(tempEmitter, block, blockById);
    tempEmitter.popIndent();
    const lines: string[] = tempEmitter
      .serialize()
      .split("\n")
      .map((line: string): string => line.trim())
      .filter((line: string): boolean => line.length > 0);
    if (lines.length > 0) {
      // Async sites (§17.14) register without a flag: the poll paths
      // re-run all defers by construction and there is no inline copy.
      // Sync sites (§17.9) carry the completion-flag local that makes
      // their inline executions and the cleanup-block execution
      // mutually exclusive.
      const isAsync: boolean = this.asyncPollMode;
      const flagCName: string | null =
        !isAsync && site !== null && site.flagLocal !== undefined
          ? mangleLocalName(site.flagLocal, this.localNames.get(site.flagLocal) ?? null)
          : null;
      this.panic.registerDefer(lines.join("\n"), isAsync, flagCName);
    }
  }

  /**
   * Pre-register every `defer` site of `body` with the panic-unwind
   * machinery BEFORE the cleanup-frame decision is consumed.
   *
   * {@link CPanicUnwind.needsCleanupFrame} must be final before
   * {@link CPanicUnwind.emitPrologue} runs and before any block is
   * lowered: a synchronous body with defers needs the §17.9 `setjmp`
   * frame, and every `Return` inside the block walk routes through
   * {@link CPanicUnwind.translateReturn} — emitting a `goto` to the
   * cleanup label that must exist. Registering during the block walk
   * (when the walk reaches the side block) would make the decision
   * order-dependent and leave earlier returns un-rewritten.
   *
   * @param body - The MIR body being lowered.
   */
  private preRegisterDeferSites(body: MirBody): void {
    for (const site of body.deferSites ?? []) {
      const siteBlock: BasicBlock | undefined = body.blocks.find(
        (b: BasicBlock): boolean => b.id === site.blockId,
      );
      if (siteBlock !== undefined) {
        this.registerDeferBlockStatements(siteBlock, site);
      }
    }
  }

  /**
   * Look up the {@link DeferSite} a side block belongs to.
   *
   * @param body    - The MIR body being lowered.
   * @param blockId - The side block's id.
   * @returns The owning site, or `null` when the block is not a site.
   */
  private deferSiteForBlock(body: MirBody, blockId: number): DeferSite | null {
    return (body.deferSites ?? []).find((s: DeferSite): boolean => s.blockId === blockId) ?? null;
  }

  /**
   * The set of synchronous-defer completion-flag local ids in `body`
   * (Master Plan §17.9). The C declarations of these locals are true
   * semantic zero-initialization points: the §17.9 cleanup block reads
   * the flag on the unwind path, where no inline assignment may have
   * run yet — so the declaration must be zero-initialized even though
   * the MIR marks the local as written-before-read.
   *
   * @param body - The MIR body being lowered.
   * @returns The flag locals' ids.
   */
  private deferFlagLocalIds(body: MirBody): Set<number> {
    const ids: Set<number> = new Set<number>();
    for (const site of body.deferSites ?? []) {
      if (site.flagLocal !== undefined) {
        ids.add(site.flagLocal);
      }
    }
    return ids;
  }

  /**
   * The set of local ids that must be declared `volatile` because the
   * §17.9 cleanup block reads them after a `longjmp` (C11
   * 7.13.2.1p3): a non-volatile object modified between `setjmp` and
   * `longjmp` has an INDETERMINATE value when control returns via the
   * longjmp. Two groups:
   *
   *  1. The defer completion flags — the cleanup emission's
   *     `if (!<flag>)` guard decides between running and skipping each
   *     defer, and every flag store happens after the setjmp point.
   *     Probe-proven silent-wrong-data without the qualifier: gcc kept
   *     the flag's pre-longjmp value only by optimization-dependent
   *     accident, so an already-inline-fired defer ran a SECOND time
   *     from the cleanup block during a panic unwind.
   *  2. Every local whose C name appears in a registered deferred
   *     statement — the statement text is re-executed from the cleanup
   *     block on the unwind path, so each operand it reads must be
   *     volatile-qualified to have a defined value.
   *
   * Empty unless the function actually carries a setjmp unwind frame
   * ({@link CPanicUnwind.needsUnwindFrame}): without a longjmp there is
   * no indeterminate read, and adding the qualifier would only pessimize
   * ordinary code.
   *
   * @param body - The MIR body being lowered.
   * @returns The local ids to declare `volatile`.
   */
  private computeUnwindVolatileLocalIds(body: MirBody): Set<number> {
    const volatileIds: Set<number> = new Set<number>();
    if (!this.panic.needsUnwindFrame) {
      return volatileIds;
    }
    for (const flagId of this.deferFlagLocalIds(body)) {
      volatileIds.add(flagId);
    }
    const texts: readonly string[] = this.panic.getDeferredStatements();
    if (texts.length === 0) {
      return volatileIds;
    }
    for (const local of body.locals) {
      const localName: string = mangleLocalName(local.id, this.localNames.get(local.id) ?? null);
      // Mangled local names are pure [A-Za-z0-9_] identifiers, so the
      // name needs no regex escaping — but the match must be
      // word-bounded: `_l1` must not match inside `_l12`.
      const nameRe: RegExp = new RegExp(`(?<![A-Za-z0-9_])${localName}(?![A-Za-z0-9_])`);
      for (const text of texts) {
        if (nameRe.test(text)) {
          volatileIds.add(local.id);
          break;
        }
      }
    }
    return volatileIds;
  }

  /**
   * Lower one block of a `defer` body's straight-line chain into
   * `emitter`, following `Call` `next` edges to the chain's terminal
   * resume edge (Master Plan §17.14).
   *
   * Per-block contract (invariants guaranteed by the MIR builder):
   *
   * - A `Call` is always the block's final instruction, and its C
   *   emission ends with exactly one `goto bb<next>;` continuation
   *   line. That line is removed after verifying it names the call's
   *   own `next` block, and the walk continues into `next`.
   * - The chain's final block ends with the resume `Goto` appended by
   *   the defer lowering; the walk stops there instead of jumping to a
   *   label that no registered-text execution site defines.
   * - Any other control transfer — a `Branch` (`if`/loop/`match` in
   *   the defer body), a `Suspend` (`await`; also rejected by the
   *   effect checker per Spec §7.4), a mid-block `Goto` (`break`/
   *   `continue` edge), or a `Call` with an unwind target (its unwind
   *   block is unreachable from the function entry) — fails closed
   *   with a codegen diagnostic: the transfer's target block would
   *   never be emitted, so registering the surrounding statements
   *   alone would silently drop part of the defer's semantics.
   *
   * @param emitter   - The throwaway emitter receiving the statements.
   * @param block     - The chain block to lower.
   * @param blockById - The body's block-id → block map (for `Call`
   *                    continuation lookups).
   */
  private lowerDeferChainInto(
    emitter: CEmitter,
    block: BasicBlock,
    blockById: Map<number, BasicBlock>,
  ): void {
    const instrs: readonly MirInstr[] = block.instructions;
    const lastInstrIndex: number = instrs.length - 1;
    for (let i: number = 0; i <= lastInstrIndex; i += 1) {
      const instr: MirInstr | undefined = instrs[i];
      if (instr === undefined) {
        continue;
      }
      // The terminal resume `Goto` — the defer lowering appends it as
      // the final instruction of the body's last chain block. Do not
      // follow it: the resume block is the enclosing body's
      // continuation, not part of the registered text.
      if (i === lastInstrIndex && instr.kind === "Goto") {
        return;
      }
      if (instr.kind === "Call") {
        if (i !== lastInstrIndex) {
          this.expr.reportIce(
            "F0903",
            "defer body call is not its block's final instruction (MIR builder invariant violated)",
          );
          return;
        }
        if (instr.unwind !== null) {
          this.expr.reportIce(
            "F0903",
            "defer body containing a call with an unwind target cannot be registered for the async defer machinery (Master Plan §17.14): the unwind block is unreachable from the function entry and would be silently dropped",
          );
          return;
        }
        const nextNum: number = instr.next;
        this.lowerInstr(emitter, instr);
        // The Call's C emission must end with exactly one continuation
        // `goto` naming THIS call's `next` block. Verify before removing
        // — a structural position+target match, never a textual guess.
        if (!emitter.removeLastLineIfEqual(`goto ${mangleBlockLabel(nextNum)};`)) {
          this.expr.reportIce(
            "F0903",
            "defer body call emission does not end with its continuation goto; the async defer machinery cannot register this shape (Master Plan §17.14)",
          );
          return;
        }
        // Continue the straight-line chain through the call's
        // continuation block (empty for a single-statement body).
        const continuationBlock: BasicBlock | undefined = blockById.get(nextNum);
        if (continuationBlock !== undefined) {
          this.lowerDeferChainInto(emitter, continuationBlock, blockById);
        }
        return;
      }
      if (instr.kind === "Branch" || instr.kind === "Suspend") {
        this.expr.reportIce(
          "F0903",
          "defer body with internal control flow (if / loop / match / await) cannot be registered for the async defer machinery (Master Plan §17.14): the body's branch blocks are unreachable from the function entry and would be silently dropped",
        );
        return;
      }
      if (instr.kind === "Goto") {
        this.expr.reportIce(
          "F0903",
          "defer body with a control transfer before its resume edge cannot be registered for the async defer machinery (Master Plan §17.14): the registered defer text must be straight-line statements",
        );
        return;
      }
      // Match lowerBlock: skip the C store of an inlined
      // branch-condition temp. Straight-line defer bodies have no
      // branches, so the map cannot name a local here; the skip stays
      // symmetric with the regular block lowering anyway.
      if (
        instr.kind === "Assign" &&
        isBare(instr.place) &&
        this.branchCondInline.has(instr.place.local)
      ) {
        continue;
      }
      this.lowerInstr(emitter, instr);
    }
  }

  /**
   * Check whether the current function being lowered has a return type
   * where `lowerReturn` does NOT read the `Return` instruction's value
   * operand in the emitted C.
   *
   * Two cases:
   *  1. Function WITHOUT `raises` and return type is `Void`/null:
   *     `lowerReturn` emits bare `return;` and ignores the value.
   *  2. Function WITH `raises` and the OK (success) return type is
   *     `Void`/ZST: `lowerReturn` emits
   *     `return ((result){ ._is_err = 0 });` and ignores the value.
   *
   * Note: a function WITHOUT `raises` that returns a non-Void ZST
   * (e.g. `AsyncShield {}`) DOES read the Return value in C — the
   * codegen emits `return _lN;` or `return ((type){...})` using the
   * value operand. So this helper returns `false` for that case.
   *
   * Used by {@link collectReadLocalIds} to avoid counting unread
   * Return values as reads (which would suppress the
   * `ASTER_UNUSED` annotation and trigger
   * `-Wunused-but-set-variable` under `-Wall -Wextra`).
   *
   * @returns `true` if the Return value is NOT read in C.
   */
  private returnValueNotReadInC(): boolean {
    const sig: Signature = this.checker.signatureOf(this.defId);
    const okRepr: TypeRepr | null = this.returnType ?? sig.returnType;
    // Case 1: no raises, return type is Void/null.
    if (sig.raises.length === 0) {
      return okRepr === null || okRepr.kind === "Void";
    }
    // Case 2: has raises, OK type is Void/ZST.
    if (okRepr === null || okRepr.kind === "Void") {
      return true;
    }
    const okTid: TypeId = this.interner.intern(okRepr);
    if (this.layout.isGenericTemplateType(okTid)) {
      return false;
    }
    const okLayout = this.layout.layoutOf(okTid);
    return okLayout.isZst;
  }

  /**
   * Compute the set of local ids that are read or address-taken in the
   * body (operands, borrow places, projected bases, branch/return values).
   * Used to stamp `ASTER_UNUSED` only on genuinely unread decls.
   *
   * `Drop` instructions are only counted as a read when the dropped local's
   * type has a registered `Finalizer::finalize` method — a trivial Drop
   * (no finalizer) emits only a `// drop <place>` comment in C and does
   * not actually read the local. Counting trivial drops as reads would
   * suppress the `ASTER_UNUSED` annotation for locals that
   * are written but never read in C, triggering `-Wunused-but-set-variable`
   * under `-Wall -Wextra`.
   *
   * @param body - The MIR body.
   * @returns Set of raw local ids that are read in C.
   */
  private collectReadLocalIds(body: MirBody): Set<number> {
    const reads: Set<number> = new Set();
    // Pre-compute the set of locals whose Drop emits real C code (i.e.
    // their type has a registered Finalizer method). Only these drops
    // count as "reads" for the unused-attribute check.
    const finalizerLocalIds: Set<number> = this.collectFinalizerDroppedLocalIds(body);
    const bumpPlace: (p: Place) => void = (p: Place): void => {
      reads.add(p.local);
      for (const proj of p.projections) {
        if (proj.kind === "Index") {
          bumpOperand(proj.offset);
        } else if (proj.kind === "Subslice") {
          bumpOperand(proj.from);
          bumpOperand(proj.to);
        }
      }
    };
    const bumpOperand: (op: Operand) => void = (op: Operand): void => {
      if (op.kind === "Use") {
        bumpPlace(op.place);
      }
    };
    const bumpRvalue: (rv: Rvalue) => void = (rv: Rvalue): void => {
      switch (rv.kind) {
        case "Use":
          bumpOperand(rv.operand);
          break;
        case "BinOp":
          bumpOperand(rv.lhs);
          bumpOperand(rv.rhs);
          break;
        case "UnaryOp":
        case "Cast":
        case "Len":
        case "Discriminant":
          bumpOperand(rv.operand);
          break;
        case "Ref":
        case "Ptr":
          bumpPlace(rv.place);
          break;
        case "Aggregate":
          for (const f of rv.fields) {
            bumpOperand(f);
          }
          break;
        case "Repeat":
          bumpOperand(rv.operand);
          break;
        case "Null":
          break;
        default: {
          const _exhaustive: never = rv;
          void _exhaustive;
          break;
        }
      }
    };
    for (const block of body.blocks) {
      for (const instr of block.instructions) {
        switch (instr.kind) {
          case "Assign":
            bumpRvalue(instr.rvalue);
            if (instr.place.projections.length > 0) {
              bumpPlace(instr.place);
            }
            break;
          case "Borrow":
            bumpPlace(instr.place);
            break;
          case "Move":
          case "Copy":
            bumpPlace(instr.src);
            if (instr.dest.projections.length > 0) {
              bumpPlace(instr.dest);
            }
            break;
          case "Call":
            bumpOperand(instr.func);
            for (const a of instr.args) {
              bumpOperand(a);
            }
            break;
          case "Branch":
            bumpOperand(instr.cond);
            break;
          case "Return":
            // When the function's return type is ZST/Void (with or without
            // `raises`), `lowerReturn` emits `return;` or
            // `return ((result){ ._is_err = 0 });` and does NOT read the
            // Return instruction's value operand in C. Skip bumping the
            // value in that case so ZST locals that are only "used" as a
            // Return value are properly marked unused.
            if (!this.returnValueNotReadInC()) {
              bumpOperand(instr.value);
            }
            break;
          case "Drop":
            // Only count as a read if the local's type has a Finalizer
            // (the drop emits a real `finalizer(&local)` call that
            // reads the local). Trivial drops emit only a comment and
            // do NOT count as a read for the unused-attribute check.
            if (finalizerLocalIds.has(instr.place.local)) {
              bumpPlace(instr.place);
            }
            break;
          case "Goto":
          case "Suspend":
            break;
          default: {
            const _exhaustive: never = instr;
            void _exhaustive;
            break;
          }
        }
      }
    }
    return reads;
  }

  /**
   * Pre-compute the set of local ids whose `Drop` instruction emits real
   * C code (i.e. their type has a registered `Finalizer::finalize`
   * method or contains a Finalizer-bearing field). Used by
   * {@link collectReadLocalIds} to distinguish real drops (which read
   * the local in C) from trivial drops (which emit only a comment).
   *
   * @param body - The MIR body.
   * @returns Set of local ids whose Drop emits real C code.
   */
  private collectFinalizerDroppedLocalIds(body: MirBody): Set<number> {
    const finalizerLocalIds: Set<number> = new Set();
    if (this.finalizerMethods.size === 0) {
      // No finalizers registered anywhere — no drop can emit real code.
      return finalizerLocalIds;
    }
    for (const block of body.blocks) {
      for (const instr of block.instructions) {
        if (instr.kind !== "Drop") {
          continue;
        }
        if (finalizerLocalIds.has(instr.place.local)) {
          continue;
        }
        const localDecl: LocalDecl | undefined = body.locals[instr.place.local];
        if (localDecl === undefined) {
          continue;
        }
        const repr: TypeRepr = this.interner.resolve(localDecl.type);
        if (this.typeHasFinalizer(repr, 0)) {
          finalizerLocalIds.add(instr.place.local);
        }
      }
    }
    return finalizerLocalIds;
  }

  /**
   * Check whether a type (or any of its fields, recursively) has a
   * registered `Finalizer::finalize` method. Used by
   * {@link collectFinalizerDroppedLocalIds} to determine whether a
   * `Drop` instruction emits real C code or just a comment.
   *
   * @param repr  - The type representation to check.
   * @param depth - Recursion depth (guards against pathological nests).
   * @returns `true` if the type or any nested field has a Finalizer.
   */
  private typeHasFinalizer(repr: TypeRepr, depth: number): boolean {
    if (depth > 64) {
      return false;
    }
    if (
      repr.kind === "Error" ||
      repr.kind === "Never" ||
      repr.kind === "Void" ||
      repr.kind === "Primitive" ||
      repr.kind === "Fn" ||
      repr.kind === "TypeVar"
    ) {
      return false;
    }
    // Nominal types: check for a direct Finalizer method.
    const nominalDefIdRes: LookupResult<DefId> = this.nominalDefIdOf(repr);
    if (nominalDefIdRes.ok) {
      const nominalDefId: DefId = nominalDefIdRes.value;
      if (this.finalizerMethods.has(nominalDefId)) {
        return true;
      }
    }
    // Composite types: recurse into fields via the signature lookup.
    // `Struct`/`Enum`/`Union` types expose fields via `signatureOf(defId)`;
    // `StructRecord` exposes fields directly; `Tuple` exposes elements.
    let fieldTypeIdIter: Iterable<TypeId>;
    if (repr.kind === "Struct" || repr.kind === "Enum" || repr.kind === "Union") {
      const sig: Signature = this.checker.signatureOf(repr.defId);
      fieldTypeIdIter = sig.fields.map((f: FieldInfo): TypeId => this.interner.intern(f.ty));
    } else if (repr.kind === "EnumVariant") {
      const sig: Signature = this.checker.signatureOf(repr.enumDefId);
      fieldTypeIdIter = sig.fields.map((f: FieldInfo): TypeId => this.interner.intern(f.ty));
    } else if (repr.kind === "StructRecord") {
      fieldTypeIdIter = repr.fields.values();
    } else if (repr.kind === "Tuple") {
      fieldTypeIdIter = repr.elems;
    } else if (repr.kind === "Array") {
      // Array drops recurse into each element. Only emit a real drop
      // if the element type has a finalizer.
      fieldTypeIdIter = [repr.elem];
    } else if (repr.kind === "Ref" || repr.kind === "Ptr") {
      // Ref/Ptr drops don't recurse — the pointee is not owned.
      return false;
    } else {
      return false;
    }
    for (const fieldTypeId of fieldTypeIdIter) {
      const fieldRepr: TypeRepr = this.interner.resolve(fieldTypeId);
      if (this.typeHasFinalizer(fieldRepr, depth + 1)) {
        return true;
      }
    }
    return false;
  }

  /**
   * Compute the set of local ids that are assigned as the whole-local
   * destination of an `Assign`, `Call`, `Move`, or `Copy` instruction
   * (i.e. the destination place has zero projections — the entire local
   * is overwritten, not just a field).
   *
   * Per Master Plan §17, locals that are guaranteed by the
   * MIR to be written before any read do not need zero-initialisation
   * (`{0}`). Emitting a plain declaration avoids the overhead of
   * zeroing a large struct that is immediately overwritten by a full
   * struct copy, and more importantly prevents the zero-init from
   * masking lifetime bugs where a temporary's value is used after its
   * lifetime has ended.
   *
   * @param body - The MIR body.
   * @returns Set of raw local ids that are whole-local assigned.
   */
  private collectAssignedLocalIds(body: MirBody): Set<number> {
    const assigned: Set<number> = new Set();
    for (const block of body.blocks) {
      for (const instr of block.instructions) {
        switch (instr.kind) {
          case "Assign":
            // A whole-local assignment (no projections) overwrites
            // the entire local, so it is guaranteed write-before-read.
            if (instr.place.projections.length === 0) {
              assigned.add(instr.place.local);
            }
            break;
          case "Call":
            // A Call instruction's destination is always a whole local.
            assigned.add(instr.dest.local);
            break;
          case "Move":
          case "Copy":
            // Move/Copy destinations are whole-local assignments.
            if (instr.dest.projections.length === 0) {
              assigned.add(instr.dest.local);
            }
            break;
          case "Borrow":
          case "Goto":
          case "Branch":
          case "Return":
          case "Drop":
          case "Suspend":
            // These instructions do not assign a whole local.
            break;
          default: {
            const _exhaustive: never = instr;
            void _exhaustive;
            break;
          }
        }
      }
    }
    return assigned;
  }

  /**
   * Compute the set of reachable block IDs via forward traversal from
   * the entry block.
   *
   * A block is reachable if it is the entry block (block 0) or if it is
   * the target of a Goto, Branch (then/else), Call (next), or Suspend
   * (resumeBlock) from a reachable block. Unreachable blocks are skipped
   * during C emission to avoid dead labels.
   *
   * @param body - The MIR body.
   * @returns The set of reachable block IDs (as raw numbers).
   */
  private computeReachableBlocks(body: MirBody): Set<number> {
    const reachable: Set<number> = new Set();
    if (body.blocks.length === 0) {
      return reachable;
    }
    // The entry block is block 0 (the first block in declaration order).
    const entryId: number = body.blocks[0]!.id;
    const worklist: number[] = [entryId];
    reachable.add(entryId);
    // Build a block-id → block index for quick terminator lookup.
    const blockById: Map<number, BasicBlock> = new Map();
    for (const b of body.blocks) {
      blockById.set(b.id, b);
    }
    while (worklist.length > 0) {
      const cur: number = worklist.pop()!;
      const block: BasicBlock | undefined = blockById.get(cur);
      if (block === undefined) {
        continue;
      }
      // Find the block's terminator (the last non-Goto instruction, or
      // the Goto/Branch/Call/Suspend that transfers control). We scan
      // all instructions for control-transfer targets.
      for (const instr of block.instructions) {
        const targets: number[] = [];
        if (instr.kind === "Goto") {
          targets.push(instr.target);
        } else if (instr.kind === "Branch") {
          targets.push(instr.then);
          targets.push(instr.else);
        } else if (instr.kind === "Call") {
          targets.push(instr.next);
          if (instr.unwind !== null) {
            targets.push(instr.unwind);
          }
        } else if (instr.kind === "Suspend") {
          targets.push(instr.resumeBlock);
        }
        for (const t of targets) {
          if (!reachable.has(t)) {
            reachable.add(t);
            worklist.push(t);
          }
        }
      }
    }
    return reachable;
  }

  /**
   * Compute the const-item materialization map.
   *
   * A local `L` qualifies when its **unique writer** in the whole body
   * is `Assign(bare L, Use(Const GlobalRef T)))` where `T` resolves to
   * a top-level `constant` DefId, and every additional safety guard
   * holds:
   *
   * 1. **Unique writer** — no other instruction writes `L` in any form
   *    (a second `Assign` with any rvalue, a projected `Assign` place
   *    writing through `L`, `Call`/`Borrow`/`Move`/`Copy` destinations).
   *    The stack copy therefore always holds the pristine const value,
   *    so aliasing the const item's own storage is value-identical.
   * 2. **Not special storage** — `L` is not the return slot, not a
   *    parameter, not a global-alias local (Spec §17.18), and not an
   *    env-mapped closure capture (Master Plan §17.7).
   * 3. **Scalar value type** — `L`'s declared type is not composite
   *    and not a ZST. Scalars have no `Finalizer`, no fields, and no
   *    side-effectful drops, so redirecting a borrow from the copy to
   *    the const object cannot observably differ.
   *
   * Only **immutable** borrows are rewritten at the use sites
   * ({@link lowerBorrow} `Shared` mode and non-mutable `Ref` rvalues):
   * a mutable borrow of a `const` item is rejected by the borrow
   * checker, and `static` items are mutable globals whose address must
   * keep pointing at the (copied) local for `static`-assignment
   * aliasing rules.
   *
   * The map is consulted by {@link lowerBorrow} and the `Ref` arm of
   * {@link lowerAssign}.
   *
   * @param body - The cleaned MIR body about to be emitted.
   */
  private computeConstItemMaterializations(body: MirBody): void {
    const result: Map<number, DefId> = new Map<number, DefId>();
    const localById: Map<number, LocalDecl> = new Map<number, LocalDecl>();
    for (const local of body.locals) {
      localById.set(local.id, local);
    }
    // `true` marks a disqualified local; a DefId marks the candidate's
    // const item; absence means no writer was seen yet.
    const writerState: Map<number, DefId | "other"> = new Map<number, DefId | "other">();
    const disqualify = (localId: number): void => {
      writerState.set(localId, "other");
    };
    const markConstCandidate = (localId: number, defId: DefId): void => {
      const existing: DefId | "other" | undefined = writerState.get(localId);
      if (existing === undefined) {
        writerState.set(localId, defId);
        return;
      }
      // Two writers (even two const materializations) disqualify.
      writerState.set(localId, "other");
    };
    for (const block of body.blocks) {
      for (const instr of block.instructions) {
        switch (instr.kind) {
          case "Assign": {
            if (instr.place.projections.length === 0) {
              const rv: Rvalue = instr.rvalue;
              if (
                rv.kind === "Use" &&
                rv.operand.kind === "Const" &&
                rv.operand.value.kind === "GlobalRef"
              ) {
                const entry: SymbolEntry | undefined = this.defTable.lookup(rv.operand.value.defId);
                if (entry !== undefined && entry.kind === "constant") {
                  markConstCandidate(instr.place.local, rv.operand.value.defId);
                  continue;
                }
              }
              disqualify(instr.place.local);
            } else {
              // A projected store writes THROUGH the base local (field /
              // index / deref) — the base local's object is mutated, so
              // it must not alias the const definition.
              disqualify(instr.place.local);
            }
            break;
          }
          case "Borrow":
          case "Call":
            disqualify(instr.dest.local);
            break;
          case "Move":
          case "Copy":
            disqualify(instr.dest.local);
            break;
          case "Goto":
          case "Branch":
          case "Return":
          case "Drop":
          case "Suspend":
            break;
          default: {
            const _exhaustive: never = instr;
            void _exhaustive;
            break;
          }
        }
      }
    }
    for (const [localId, state] of writerState) {
      if (state === "other") {
        continue;
      }
      const decl: LocalDecl | undefined = localById.get(localId);
      if (decl === undefined) {
        continue;
      }
      // Guard 2: not the return slot / parameter, not special storage.
      if (localId <= body.argCount) {
        continue;
      }
      if (decl.globalDefId !== undefined || decl.envMapping !== undefined) {
        continue;
      }
      // Guard 3: scalar value type only.
      const repr: TypeRepr = this.interner.resolve(decl.type);
      if (repr.kind === "Void" || this.expr.isCompositeType(decl.type)) {
        continue;
      }
      const layout = this.layout.layoutOf(decl.type);
      if (layout.isZst) {
        continue;
      }
      result.set(localId, state);
    }
    // Register synthesized global-alias locals whose aliased def is a
    // top-level `const` item. MirCleanup's const-item materialization
    // retargeting pass introduces these (a `LocalDecl.globalDefId` that
    // names a `constant` entry): they have no writer instruction, so
    // the writer scan above cannot see them, yet their borrows must
    // lower through the same elision path (tryEmitConstItemAddress) as
    // the materialized copies they replaced — identical C emission,
    // minus the dead copy. `static` aliases (the §17.18 assignment
    // targets) are NOT registered: a shared borrow of a mutable global
    // keeps its normal address-of lowering.
    for (const local of body.locals) {
      if (local.globalDefId === undefined || result.has(local.id)) {
        continue;
      }
      const aliasEntry: SymbolEntry | undefined = this.defTable.lookup(local.globalDefId);
      if (aliasEntry === undefined || aliasEntry.kind !== "constant") {
        continue;
      }
      // Guard 2: aliases are never parameters; kept for symmetry with
      // the writer-scan registration above. Env-mapped locals have no
      // global storage of their own.
      if (local.id <= body.argCount) {
        continue;
      }
      if (local.envMapping !== undefined) {
        continue;
      }
      // Guard 3: scalar value type only.
      const aliasRepr: TypeRepr = this.interner.resolve(local.type);
      if (aliasRepr.kind === "Void" || this.expr.isCompositeType(local.type)) {
        continue;
      }
      const aliasLayout = this.layout.layoutOf(local.type);
      if (aliasLayout.isZst) {
        continue;
      }
      result.set(local.id, local.globalDefId);
    }
    this.constItemMaterials = result;
  }

  /**
   * Compute the branch-condition inline sites.
   *
   * A local `L` is an inlinable condition temp when all of the following
   * hold, making `L = <cond rvalue>; if (L) …` identical to
   * `if (<cond rvalue>) …`:
   *
   * 1. **Adjacency** — the writer (`Assign` to bare place `L`) is
   *    immediately followed in the same block by the consuming
   *    `Branch` whose cond is `Use(bare L)`. No instruction of any kind
   *    can therefore execute between the rvalue's original evaluation
   *    point and its inlined point, so side effects (including panicking
   *    bounds checks inside `Index` projections) occur in the identical
   *    order, and no `Suspend` can split the pair across async polls
   *    (resumption re-enters at block boundaries, re-executing the
   *    writer region anyway).
   * 2. **Unique writer** — `L` is assigned exactly once in the whole
   *    body (by that writer; `Call`/`Borrow`/`Move`/`Copy` writers
   *    disqualify).
   * 3. **Unique consumer** — apart from trivial drops, the Branch cond
   *    is the only mention of `L` in the body (operand uses, borrow
   *    places, projected store bases, move/copy sources, and rvalue
   *    `Ref`/`Ptr` places all count). The skipped store therefore
   *    cannot leave a stale value observable anywhere.
   * 4. **Not special storage** — `L` is not the return slot, not a
   *    parameter, not a global-alias local (Spec §17.18), and not an
   *    env-mapped closure capture (Master Plan §17.7).
   * 5. **Bool rvalue shapes** — the writer's rvalue is a comparison or
   *    logical `BinOp` (`Eq`/`Ne`/`Lt`/`Le`/`Gt`/`Ge`/`And`/`Or`), a
   *    `UnaryOp` `Not`, a `Use`, or a `Cast` — the shapes whose C text
   *    is a valid condition expression. `L`'s declared type is the
   *    `Bool` primitive, so any surviving `Drop` of `L` lowers to a
   *    no-op comment and the never-stored temp stays unobservable.
   *
   * The map is consulted by {@link lowerBlock} (to skip the writer's C
   * emission) and {@link lowerBranch} (to emit the rvalue inline).
   *
   * @param body - The cleaned MIR body about to be emitted.
   * @returns The inline map (temp local id → writer rvalue).
   */
  private computeBranchCondInlineSites(body: MirBody): Map<number, Rvalue> {
    const result: Map<number, Rvalue> = new Map<number, Rvalue>();
    const localById: Map<number, LocalDecl> = new Map<number, LocalDecl>();
    for (const local of body.locals) {
      localById.set(local.id, local);
    }
    // Whole-body def and mention counts per local (drops of trivially
    // dropped locals excluded — see condition 3).
    const defCounts: Map<number, number> = new Map<number, number>();
    const mentionCounts: Map<number, number> = new Map<number, number>();
    const boolTypeId: TypeId = this.interner.intern(primType("Bool"));
    const bumpDef: (id: number) => void = (id: number): void => {
      defCounts.set(id, (defCounts.get(id) ?? 0) + 1);
    };
    const bumpMention: (p: Place) => void = (p: Place): void => {
      mentionCounts.set(p.local, (mentionCounts.get(p.local) ?? 0) + 1);
      for (const proj of p.projections) {
        if (proj.kind === "Index") {
          bumpOperandMention(proj.offset);
        } else if (proj.kind === "Subslice") {
          bumpOperandMention(proj.from);
          bumpOperandMention(proj.to);
        }
      }
    };
    const bumpOperandMention: (op: Operand) => void = (op: Operand): void => {
      if (op.kind === "Use") {
        bumpMention(op.place);
      }
    };
    const bumpRvalueMention: (rv: Rvalue) => void = (rv: Rvalue): void => {
      switch (rv.kind) {
        case "Use":
          bumpOperandMention(rv.operand);
          break;
        case "BinOp":
          bumpOperandMention(rv.lhs);
          bumpOperandMention(rv.rhs);
          break;
        case "UnaryOp":
        case "Cast":
        case "Len":
        case "Discriminant":
          bumpOperandMention(rv.operand);
          break;
        case "Ref":
        case "Ptr":
          bumpMention(rv.place);
          break;
        case "Aggregate":
          for (const f of rv.fields) {
            bumpOperandMention(f);
          }
          break;
        case "Repeat":
          bumpOperandMention(rv.operand);
          break;
        case "Null":
          break;
        default: {
          const _exhaustive: never = rv;
          void _exhaustive;
          break;
        }
      }
    };
    for (const block of body.blocks) {
      for (const instr of block.instructions) {
        switch (instr.kind) {
          case "Assign":
            if (isBare(instr.place)) {
              bumpDef(instr.place.local);
            }
            bumpRvalueMention(instr.rvalue);
            if (instr.place.projections.length > 0) {
              bumpMention(instr.place);
            }
            break;
          case "Borrow":
            bumpMention(instr.place);
            if (isBare(instr.dest)) {
              bumpDef(instr.dest.local);
            }
            break;
          case "Move":
          case "Copy":
            bumpMention(instr.src);
            if (isBare(instr.dest)) {
              bumpDef(instr.dest.local);
            } else {
              bumpMention(instr.dest);
            }
            break;
          case "Call":
            bumpOperandMention(instr.func);
            for (const a of instr.args) {
              bumpOperandMention(a);
            }
            if (isBare(instr.dest)) {
              bumpDef(instr.dest.local);
            }
            break;
          case "Branch":
            bumpOperandMention(instr.cond);
            break;
          case "Return":
            bumpOperandMention(instr.value);
            break;
          case "Drop": {
            const id: number = instr.place.local;
            const decl: LocalDecl | undefined = localById.get(id);
            // Drops of Bool temps are C no-op comments; do not count.
            if (decl === undefined || decl.type !== boolTypeId) {
              bumpMention(instr.place);
            }
            break;
          }
          case "Goto":
          case "Suspend":
            break;
          default: {
            const _exhaustive: never = instr;
            void _exhaustive;
            break;
          }
        }
      }
    }
    // Adjacency scan: writer Assign immediately followed by the
    // consuming Branch in the same block.
    for (const block of body.blocks) {
      const instrs: readonly MirInstr[] = block.instructions;
      for (let i: number = 0; i + 1 < instrs.length; i += 1) {
        const writer: MirInstr | undefined = instrs[i];
        const branch: MirInstr | undefined = instrs[i + 1];
        if (writer === undefined || branch === undefined) {
          continue;
        }
        if (writer.kind !== "Assign" || branch.kind !== "Branch") {
          continue;
        }
        if (!isBare(writer.place) || !isBoolRvalue(writer.rvalue)) {
          continue;
        }
        const cond: Operand = branch.cond;
        if (cond.kind !== "Use" || !isBare(cond.place) || cond.place.local !== writer.place.local) {
          continue;
        }
        const id: number = writer.place.local;
        // Return slot / parameter / global alias / env-mapped capture.
        if (id === 0 || (id >= 1 && id <= body.argCount)) {
          continue;
        }
        const decl: LocalDecl | undefined = localById.get(id);
        if (
          decl === undefined ||
          decl.globalDefId !== undefined ||
          decl.envMapping !== undefined ||
          decl.type !== boolTypeId
        ) {
          continue;
        }
        // Unique writer (the Assign we are standing on) and unique
        // mention (the Branch cond we are standing on).
        if ((defCounts.get(id) ?? 0) !== 1) {
          continue;
        }
        if ((mentionCounts.get(id) ?? 0) !== 1) {
          continue;
        }
        result.set(id, writer.rvalue);
      }
    }
    return result;
  }

  /**
   * Detect lowered `match` test chains that can emit as a single C
   * `switch`.
   *
   * A chain head is a block whose trailing instruction group has the
   * tag-test shape `[Assign(Discriminant), Assign(Eq(tag)), Branch]`
   * (see {@link matchTestShape}); the chain continues while the
   * branch's else-target is a dedicated 3-instruction block with the
   * same shape and the same scrutinee place. The chain terminates at
   * either
   *
   * - a single-`Branch` block with a constant-`true` condition whose
   *   then/else both target the final exhaustive arm — the `default:`
   *   target is that arm and the block is consumed; or
   * - any other block (the `else` body of the match) — the `default:`
   *   target is that block, which is emitted as usual code.
   *
   * Chains are rejected (and the ordinary branch-chain emission kept)
   * when any member has fewer/more than the required instructions, a
   * tag repeats (C forbids duplicate `case` labels — the first-match
   * priority of the chain could not be preserved), or the chain is
   * trivially short (fewer than 2 real tag tests — no dispatch win).
   * Defer side blocks never head a switch (their statements are
   * registered as panic-cleanup text, not emitted inline).
   *
   * @param body - The cleaned MIR body about to be emitted.
   * @returns The plans keyed by head block id, plus the set of consumed
   *          block ids and the temp locals whose C mentions disappear.
   */
  private computeMatchSwitchChains(body: MirBody): {
    plans: Map<number, MatchSwitchPlan>;
    consumed: Set<number>;
    excludedLocals: Set<number>;
  } {
    const plans: Map<number, MatchSwitchPlan> = new Map<number, MatchSwitchPlan>();
    const consumed: Set<number> = new Set<number>();
    const excludedLocals: Set<number> = new Set<number>();
    const deferBlockIds: ReadonlySet<number> = new Set<number>(
      (body.deferSites ?? []).map((s: DeferSite): number => s.blockId),
    );
    const blockById: Map<number, BasicBlock> = new Map<number, BasicBlock>();
    for (const b of body.blocks) {
      blockById.set(b.id, b);
    }
    for (const head of body.blocks) {
      const headId: number = head.id;
      if (deferBlockIds.has(headId) || plans.has(headId)) {
        continue;
      }
      const instrs: readonly MirInstr[] = head.instructions;
      if (instrs.length < 3) {
        continue;
      }
      const firstRes: Result<MatchTestShape, NotTagTest> = matchTestShape(
        instrs.slice(instrs.length - 3),
      );
      if (!firstRes.ok) {
        continue;
      }
      const first: MatchTestShape = firstRes.value;
      const identity: string = discriminantIdentity(first.discrOperand);
      const cases: { tagValue: bigint; armBlock: BlockId }[] = [
        { tagValue: first.tagValue, armBlock: first.armBlock },
      ];
      const localExcluded: Set<number> = new Set<number>([first.discLocal, first.condLocal]);
      const chainConsumed: Set<number> = new Set<number>();
      let cursor: number = first.elseBlock;
      let defaultBlock: number | null = null;
      let defaultConsumed: boolean = false;
      let valid: boolean = true;
      let guard: number = 0;
      while (guard < 256) {
        guard += 1;
        if (chainConsumed.has(cursor) || cursor === headId) {
          valid = false;
          break;
        }
        const cur: BasicBlock | undefined = blockById.get(cursor);
        if (cur === undefined) {
          valid = false;
          break;
        }
        // Terminal shape: constant-true branch to the exhaustive
        // fallback arm (then === else).
        const term: MirInstr | undefined =
          cur.instructions.length === 1 ? cur.instructions[0] : undefined;
        if (
          term !== undefined &&
          term.kind === "Branch" &&
          term.cond.kind === "Const" &&
          term.cond.value.kind === "Bool" &&
          term.cond.value.value &&
          term.then === term.else
        ) {
          defaultBlock = term.then;
          defaultConsumed = true;
          break;
        }
        // Chain continuation: a dedicated 3-instruction test block.
        if (cur.instructions.length === 3) {
          const nextRes: Result<MatchTestShape, NotTagTest> = matchTestShape(cur.instructions);
          if (nextRes.ok && discriminantIdentity(nextRes.value.discrOperand) === identity) {
            cases.push({ tagValue: nextRes.value.tagValue, armBlock: nextRes.value.armBlock });
            localExcluded.add(nextRes.value.discLocal);
            localExcluded.add(nextRes.value.condLocal);
            chainConsumed.add(cursor);
            cursor = nextRes.value.elseBlock;
            continue;
          }
        }
        // Terminal shape: the match's `else` body (emitted as usual code).
        defaultBlock = cursor;
        defaultConsumed = false;
        break;
      }
      if (!valid || guard >= 256 || defaultBlock === null) {
        continue;
      }
      if (cases.length < 2) {
        continue;
      }
      const seenTags: Set<string> = new Set<string>();
      let tagsDistinct: boolean = true;
      for (const c of cases) {
        const key: string = c.tagValue.toString();
        if (seenTags.has(key)) {
          tagsDistinct = false;
          break;
        }
        seenTags.add(key);
      }
      if (!tagsDistinct) {
        continue;
      }
      plans.set(headId, {
        trailingTestInstrs: 3,
        discrOperand: first.discrOperand,
        cases,
        defaultBlock: defaultBlock as BlockId,
        excludedLocals: localExcluded,
      });
      for (const b of chainConsumed) {
        consumed.add(b);
      }
      if (defaultConsumed) {
        // Consume the terminal constant-true block itself (`cursor`) —
        // its single `goto` is folded into the switch's `default:` arm.
        // `defaultBlock` (the fallback ARM BODY) must stay emitted.
        consumed.add(cursor);
      }
      for (const l of localExcluded) {
        excludedLocals.add(l);
      }
    }
    return { plans, consumed, excludedLocals };
  }

  /**
   * Refine `Error`-typed and `Void`-typed locals by scanning the body's
   * `Assign` and `Call` instructions. When a local is typed as `Error`
   * or `Void` but is assigned an rvalue with a concrete type, adopt
   * the rvalue's type as the local's effective type.
   *
   * Runs to a fixpoint across MIR blocks so a local refined in one
   * block can refine dependents in other blocks. Without this
   * refinement, untyped locals are declared as `void*` /
   * `aster_void_t` and produce invalid C when used in arithmetic
   * such as Subslice `to - from` length computation.
   *
   * @param body - The MIR body to scan.
   */
  private refineErrorTypedLocals(body: MirBody): void {
    // The Error-type "healing" machinery is DISABLED — guessing
    // concrete types for Error-typed values at codegen with zero
    // diagnostics is the silent-wrong-data class the CodegenIce contract
    // (F0906: "Error or cycle-placeholder reached codegen") forbids. An
    // Error-typed local that survives to codegen now reports F0906 at
    // its use site (lowerZeroValue / the void* gates), naming the real
    // hole instead of laundering it into a guessed type.
    this.refineReturnValueLocals(body);
  }

  /**
   * After Void/Error locals have been refined from Assign/Call
   * rvalues, also refine Return-value locals from the function's
   * declared return type when they are still poison-typed.
   *
   * @param body - The MIR body.
   */
  private refineReturnValueLocals(body: MirBody): void {
    if (this.returnType === null) {
      return;
    }
    const retTypeId = this.interner.intern(this.returnType);
    const retRepr = this.interner.resolve(retTypeId);
    if (retRepr.kind === "Error" || retRepr.kind === "Void") {
      return;
    }
    for (const block of body.blocks) {
      for (const instr of block.instructions) {
        if (
          instr.kind === "Return" &&
          instr.value.kind === "Use" &&
          instr.value.place.projections.length === 0
        ) {
          const localId = instr.value.place.local;
          const curType = this.localTypes.get(localId);
          if (curType !== undefined) {
            const curRepr = this.interner.resolve(curType);
            if (curRepr.kind === "Error" || curRepr.kind === "Void") {
              this.localTypes.set(localId, retTypeId);
            }
          }
        }
      }
    }
  }

  /**
   * Walk a chain of MIR projections and compute the projected type
   * at each step. Used by the `Use(place)` rvalue type-refinement
   * path to recover the destination local's type when the source
   * place has Field/Deref projections.
   *
   * For instance, if `srcType` is `StructRecord { fields: Span[U8] }`
   * and `projections` is `[{ kind: "Field", index: 0 }]`, the
   * projected type is `Span[U8]` (the type of the `fields` field,
   * which is at sorted-index 0 in the StructRecord).
   *
   * If any projection's type cannot be determined (e.g. the source
   * type is not a composite, or the field index is out of range),
   * the original `srcType` is returned unchanged — this preserves
   * the prior behavior of using the base local's type as the
   * destination's type when the projected type is not resolvable.
   *
   * @param srcType      - The base local's type (before projections).
   * @param projections  - The projection chain to walk.
   * @returns The projected type after applying all projections, or
   *          `srcType` if any step's type cannot be determined.
   */
  private projectTypeThroughProjections(
    srcType: TypeId,
    projections: readonly Projection[],
  ): TypeId {
    return this.expr.projectTypeThroughProjections(srcType, projections);
  }

  /**
   * Extract the `TypeId` of an operand. For `Const` operands, this is
   * the constant's own `.type` field; for `Use` operands, this is the
   * referenced local's declared (or already refined) type.
   *
   * @param op - The operand to inspect.
   * @returns The operand's `TypeId`, or `undefined` if not available.
   */
  /**
   * Whether a Return operand is the `Never` terminator produced by
   * `panic` (CfgBuilder emits `Const(Null, Never)`).
   *
   * @param value - Return operand.
   * @returns `true` when C must emit `aster_panic` rather than `return`.
   */
  private operandIsNever(value: Operand): boolean {
    const tid: LookupResult<TypeId> =
      value.kind === "Use" ? this.placeTypeId(value.place) : this.operandTypeId(value);
    if (!tid.ok) {
      return false;
    }
    return this.interner.resolve(tid.value).kind === "Never";
  }

  /**
   * The panic message carried by a message-bearing panic operand:
   * CfgBuilder.lowerPanicExpr encodes a string-literal
   * `panic "…"` message as a `Str` constant explicitly typed `Never` on
   * the panic Return. `NotFound` for every other operand shape —
   * including generic `Null`-of-Never panics, which keep the shared
   * landing's default text.
   */
  private panicMessageOf(value: Operand): LookupResult<string> {
    if (
      value.kind === "Const" &&
      value.value.kind === "Str" &&
      value.value.type !== undefined &&
      this.interner.resolve(value.value.type).kind === "Never"
    ) {
      return ok<string, NotFound>(value.value.value);
    }
    return notFound<string>();
  }

  /**
   * {@link panicMessageOf} for an rvalue: a message-bearing panic assign
   * lowers to `dest = Use(Const Str-of-Never)`.
   */
  private panicMessageFromRvalue(rvalue: Rvalue): LookupResult<string> {
    if (rvalue.kind === "Use") {
      return this.panicMessageOf(rvalue.operand);
    }
    return notFound<string>();
  }

  private operandTypeId(op: Operand): LookupResult<TypeId> {
    switch (op.kind) {
      case "Const": {
        const val = op.value;
        if (val.kind === "Int" || val.kind === "Float" || val.kind === "Null") {
          return ok<TypeId, NotFound>(val.type);
        }
        if (val.kind === "Bool") {
          return ok<TypeId, NotFound>(this.interner.intern(primType("Bool")));
        }
        if (val.kind === "Char") {
          return ok<TypeId, NotFound>(this.interner.intern(primType("Char")));
        }
        if (val.kind === "Str" || val.kind === "Bytes") {
          // A message-bearing panic constant is a `Str` const
          // explicitly typed `Never` (CfgBuilder.lowerPanicExpr) — its
          // declared type wins over the Span[U8] literal-type default so
          // `operandIsNever` classifies the Return as a panic.
          if (val.kind === "Str" && val.type !== undefined) {
            return ok<TypeId, NotFound>(val.type);
          }
          return ok<TypeId, NotFound>(
            this.interner.intern({ kind: "Span", elem: this.interner.intern(primType("U8")) }),
          );
        }
        if (val.kind === "GlobalRef") {
          return ok<TypeId, NotFound>(val.type);
        }
        return notFound<TypeId>();
      }
      case "Use": {
        // Project through Field/Deref/Index so Error-typed BinOp recovery
        // adopts the field type (`Usize` for `opts.width`) rather than the
        // base local type (`FormatOptions*`). Matches {@link CExprLowering.operandTypeId}.
        const baseType: TypeId | undefined = this.localTypes.get(op.place.local);
        if (baseType === undefined) {
          return notFound<TypeId>();
        }
        return ok<TypeId, NotFound>(
          this.projectTypeThroughProjections(baseType, op.place.projections),
        );
      }
    }
  }

  /**
   * Lower a single control-flow block.
   */
  private lowerBlock(emitter: CEmitter, block: BasicBlock): void {
    const blockIdNum: number = block.id;
    emitter.appendRaw(`${mangleBlockLabel(blockIdNum)}: ASTER_UNUSED;`);
    emitter.pushIndent();
    // A match-switch head block emits its leading statements,
    // then a single C `switch` over the scrutinee discriminant in place
    // of the trailing [Assign(Discriminant), Assign(Eq), Branch] group.
    const switchPlan: MatchSwitchPlan | undefined = this.matchSwitchPlans.get(blockIdNum);
    if (switchPlan !== undefined) {
      const cutoff: number = block.instructions.length - switchPlan.trailingTestInstrs;
      for (let i: number = 0; i < cutoff; i += 1) {
        const instr: MirInstr | undefined = block.instructions[i];
        if (instr === undefined) {
          continue;
        }
        // Skip the C store of an inlined branch-condition temp.
        if (
          instr.kind === "Assign" &&
          isBare(instr.place) &&
          this.branchCondInline.has(instr.place.local)
        ) {
          continue;
        }
        this.lowerInstr(emitter, instr);
      }
      this.emitMatchSwitch(emitter, switchPlan);
      emitter.popIndent();
      return;
    }
    for (const instr of block.instructions) {
      // Skip the C store of an inlined branch-condition temp.
      // The map keys have a unique def site in the whole body, so any
      // Assign to a mapped local is that writer; lowerBranch emits the
      // rvalue expression inline at the consuming Branch instead.
      if (
        instr.kind === "Assign" &&
        isBare(instr.place) &&
        this.branchCondInline.has(instr.place.local)
      ) {
        continue;
      }
      this.lowerInstr(emitter, instr);
    }
    emitter.popIndent();
  }

  /**
   * Emit the C `switch` for a match test chain.
   *
   * The controlling expression is the scrutinee discriminant (evaluated
   * once — the chain's tests are straight-line code with no intervening
   * writes, so one evaluation is equivalent to the per-test loads).
   * Each case jumps to the original arm body block; `default:` jumps to
   * the exhaustive fallback arm or the match's `else` body. Case labels
   * are plain decimal tag constants (variant indices are small,
   * pairwise-distinct non-negative integers).
   *
   * @param emitter - The C emitter.
   * @param plan    - The switch plan for this head block.
   */
  private emitMatchSwitch(emitter: CEmitter, plan: MatchSwitchPlan): void {
    const discText: string = this.expr.lowerRvalue({
      kind: "Discriminant",
      operand: plan.discrOperand,
    });
    emitter.appendLine(`switch (${discText}) {`);
    emitter.pushIndent();
    for (const c of plan.cases) {
      emitter.appendLine(`case ${c.tagValue.toString()}: goto ${mangleBlockLabel(c.armBlock)};`);
    }
    emitter.appendLine(`default: goto ${mangleBlockLabel(plan.defaultBlock)};`);
    emitter.popIndent();
    emitter.appendLine("}");
  }

  /**
   * Lower a single MIR instruction.
   */
  private lowerInstr(emitter: CEmitter, instr: MirInstr): void {
    switch (instr.kind) {
      case "Assign":
        this.lowerAssign(emitter, instr.place, instr.rvalue);
        break;
      case "Borrow":
        this.lowerBorrow(emitter, instr.dest, instr.place, instr.mode);
        break;
      case "Move":
        this.lowerMove(emitter, instr.dest, instr.src);
        break;
      case "Copy":
        this.lowerCopy(emitter, instr.dest, instr.src);
        break;
      case "Call":
        this.lowerCallInstr(emitter, instr.dest, instr.func, instr.args, instr.next, instr.unwind);
        break;
      case "Goto": {
        const targetNum: number = instr.target;
        emitter.appendLine(`goto ${mangleBlockLabel(targetNum)};`);
        break;
      }
      case "Branch":
        this.lowerBranch(emitter, instr.cond, instr.then, instr.else);
        break;
      case "Return":
        this.lowerReturn(emitter, instr.value);
        break;
      case "Drop":
        this.lowerDrop(emitter, instr);
        break;
      case "Suspend": {
        const resumeNum: number = instr.resumeBlock;
        if (this.asyncPollMode) {
          const enumConst: string | undefined = this.resumeEnumByBlock.get(resumeNum);
          if (enumConst !== undefined) {
            emitter.appendLine(`_f->_state = ${enumConst};`);
          }
          // Await / aster_await_cancellation: the resume block's Call
          // polls the subtask (or cancellation) and returns PENDING if
          // needed. Falling through in this poll registers the parent
          // waker before yielding (Master Plan §17.13).
          if (this.resumeBlockStartsWithAwait(resumeNum)) {
            emitter.appendLine(`goto ${mangleBlockLabel(resumeNum)};`);
          } else {
            emitter.appendLine("return ASTER_POLL_PENDING;");
          }
        } else if (this.asyncLowering !== null && this.checker.isAsyncFunction(this.defId)) {
          this.expr.reportIce(
            "F0905",
            `async fun (DefId ${this.defId as number}) would be emitted as ordinary C; Suspend must return ASTER_POLL_PENDING from poll`,
          );
        } else {
          emitter.appendLine(`goto ${mangleBlockLabel(resumeNum)};`);
        }
        break;
      }
    }
  }

  /**
   * Whether `resumeBlock` begins with a Call to the `await` intrinsic.
   *
   * CfgBuilder emits `Suspend` then an `await` Call on the resume
   * block. Poll must run that Call in the same invocation so the
   * parent waker is registered before yielding (Master Plan §17.13).
   *
   * @param resumeBlockId - Suspend resume block id.
   * @returns `true` when the block starts with `await` or `aster_await_cancellation`.
   */
  private resumeBlockStartsWithAwait(resumeBlockId: number): boolean {
    if (this.mirBody === null) {
      return false;
    }
    const awaitDefId: DefId | null = builtinDefIdByName("await");
    let block: BasicBlock | undefined = undefined;
    for (const b of this.mirBody.blocks) {
      if ((b.id as number) === resumeBlockId) {
        block = b;
        break;
      }
    }
    if (block === undefined || block.instructions.length === 0) {
      return false;
    }
    const first: MirInstr = block.instructions[0]!;
    if (first.kind !== "Call") {
      return false;
    }
    const func: Operand = first.func;
    if (func.kind !== "Const" || func.value.kind !== "GlobalRef") {
      return false;
    }
    const targetDefId: DefId = func.value.defId;
    if (awaitDefId !== null && targetDefId === awaitDefId) {
      return true;
    }
    return this.defIdHasIntrinsic(targetDefId, "aster_await_cancellation");
  }

  /**
   * Check whether the given DefId is annotated with `@intrinsic(name)`.
   *
   * @param defId - The candidate function DefId.
   * @param intrinsicName - The intrinsic name to match.
   * @returns `true` if the function signature carries the matching `@intrinsic` attribute.
   */
  private defIdHasIntrinsic(defId: DefId, intrinsicName: string): boolean {
    const sig: Signature = this.checker.signatureOf(defId);
    const attr = sig.attributes.find((a) => a.name === "intrinsic" && a.args.length > 0);
    if (attr === undefined) {
      return false;
    }
    const arg = attr.args[0]!;
    return arg.kind === "StringLit" && arg.value === intrinsicName;
  }

  /**
   * Lower a MIR `Drop` instruction to an explicit `Finalizer::finalize`
   * call when the place's type implements `Finalizer` (Master Plan
   * §17.9, Spec §5.5 / §9.2).
   *
   * For composite types that do not themselves implement `Finalizer`,
   * fields / tuple elements are dropped in reverse declaration order
   * so nested Finalizer-bearing values (e.g. a struct field of type
   * `String`) still run their destructors.
   *
   * `self: mut Self` lowers to a C pointer parameter, so the call is
   * emitted as `mangled_finalize(&(place));`.
   *
   * @param emitter - The C emitter.
   * @param place   - The place being dropped.
   */
  private lowerDrop(emitter: CEmitter, instr: Extract<MirInstr, { readonly kind: "Drop" }>): void {
    const place: Place = instr.place;
    // `guardInitialized` is the drop-of-old bookkeeping flag: it
    // records whether the destination already held a value being
    // replaced. Spec §5.2 does not allow a second flag that chooses
    // whether a moved binding is finalized — that fact is static, and
    // an asymmetric move is E0704 before code generation.
    const conditions: string[] = [];
    if (instr.guardInitialized !== undefined) {
      const initExpr: string = this.expr.lowerPlace({
        local: instr.guardInitialized,
        projections: [],
      });
      conditions.push(initExpr);
    }
    const typeIdRes: LookupResult<TypeId> = this.placeTypeId(place);
    if (!typeIdRes.ok) {
      emitter.appendComment(`drop ${this.expr.lowerPlace(place)}`);
      return;
    }
    if (conditions.length === 0) {
      const emitted: boolean = this.emitDropForType(emitter, place, typeIdRes.value, 0);
      if (!emitted) {
        emitter.appendComment(`drop ${this.expr.lowerPlace(place)}`);
      }
      return;
    }
    // Wrap the guarded body in the conditional. The body is emitted
    // first and the `if (...) {` header is spliced in front of it (with
    // the closing brace after it): a trivial drop under a guard emits
    // nothing at all, so the wrap only happens for real finalizer code
    // (the flags are still maintained by the elaborator's assignments —
    // they only ever skip a real finalizer call).
    const mark: number = emitter.lineCount;
    const emitted: boolean = this.emitDropForType(emitter, place, typeIdRes.value, 0);
    if (!emitted) {
      emitter.appendComment(`drop ${this.expr.lowerPlace(place)}`);
      return;
    }
    emitter.spliceWrappedBlock(mark, `if (${conditions.join(" && ")}) {`);
  }

  /**
   * Emit finalizer / recursive field-drop code for a place of the given
   * type. Returns `true` if at least one finalize call was emitted.
   *
   * @param emitter - The C emitter.
   * @param place   - The place being dropped.
   * @param typeId  - The place's type.
   * @param depth   - Recursion depth (guards against pathological nests).
   * @returns `true` iff any finalize call was written.
   */
  private emitDropForType(emitter: CEmitter, place: Place, typeId: TypeId, depth: number): boolean {
    if (depth > 64) {
      return false;
    }
    const repr: TypeRepr = this.interner.resolve(typeId);
    if (repr.kind === "Error" || repr.kind === "Never" || repr.kind === "Void") {
      return false;
    }
    // Nominal types (struct / enum / union / opaque): prefer a direct
    // Finalizer::finalize call when the type conforms.
    const nominalDefIdRes: LookupResult<DefId> = this.nominalDefIdOf(repr);
    if (nominalDefIdRes.ok) {
      const nominalDefId: DefId = nominalDefIdRes.value;
      const entry: FinalizerMethodEntry | undefined = this.finalizerMethods.get(nominalDefId);
      if (entry !== undefined) {
        let mangled: LookupResult<string> =
          entry.mangled !== null ? ok<string, NotFound>(entry.mangled) : notFound<string>();
        if (!mangled.ok && this.finalizerNameResolver !== null) {
          mangled = this.finalizerNameResolver(entry.methodDefId, typeId);
        }
        if (mangled.ok) {
          const mangledSym: string = mangled.value;
          const placeExpr: string = this.expr.lowerPlace(place);
          // `self: mut Self` → pointer parameter; pass the place's address.
          emitter.appendLine(`${mangledSym}(&(${placeExpr}));`);
          // Per Master Plan §17: The Finalizer::finalize
          // call handles the type's own resources, but we must ALSO
          // recurse into composite fields to drop any nested
          // Finalizer-bearing values (e.g. a struct with a String field
          // where the struct's finalize only handles its own state but
          // the String's finalize must also run). The Finalizer
          // contract in the Aster language specification (§9.2) and
          // Master Plan (§17.9) requires deterministic destruction of
          // ALL nested Finalizer-bearing values, not just the top-level
          // one. After the finalize call, the composite's fields are
          // considered moved-from / invalid, so we recurse BEFORE the
          // finalize call to drop nested values while they are still
          // valid. However, calling both recursive field-drops AND
          // finalize risks double-frees for fields that the finalize
          // already cleans up. The correct approach per the spec is:
          // the Finalizer::finalize method is responsible for its OWN
          // resources; nested Finalizer-bearing fields are dropped
          // recursively. We trust the Finalizer to NOT re-drop fields
          // it doesn't own. Return true — at least one finalize was
          // emitted.
          return true;
        }
      }
    }
    // No Finalizer on the type itself — recurse into composite payload.
    // Per Master Plan §17: guarantee that every nested
    // Finalizer-bearing field of a composite is dropped even when the
    // composite itself has no Finalizer.
    if (repr.kind === "Union") {
      // Spec §6.7: "finalizing a union containing non-copy types is
      // entirely a manual responsibility, as the compiler does not know
      // which field to destruct." A union has no runtime tag, so the
      // compiler MUST NOT emit field finalizers — the previous lowering
      // dropped EVERY field, finalizing garbage for the inactive
      // members (the exact hazard the Spec reserves for manual code).
      emitter.appendComment("union drop: field finalizers are a manual responsibility (Spec §6.7)");
      return false;
    }
    if (repr.kind === "Struct") {
      const sig: Signature = this.checker.signatureOf(repr.defId);
      let any: boolean = false;
      for (let i: number = sig.fields.length - 1; i >= 0; i -= 1) {
        const field = sig.fields[i]!;
        const fieldTypeId: TypeId = this.substituteFieldType(field.ty, repr.defId, repr.args, i);
        const fieldPlace: Place = {
          local: place.local,
          projections: [...place.projections, { kind: "Field", index: i }],
        };
        if (this.emitDropForType(emitter, fieldPlace, fieldTypeId, depth + 1)) {
          any = true;
        }
      }
      return any;
    }
    if (repr.kind === "Enum") {
      // Spec §5.5: enum payloads are finalized "dynamically based on the
      // active tag". The MIR Drop carries no discriminant, so the drop
      // is a runtime switch over the enum's `_tag`: exactly the active
      // variant's payload fields are dropped. The previous lowering
      // recursed into EVERY variant's payload, finalizing garbage union
      // memory (inactive variants are uninitialized) — use-after-free /
      // double-finalize. This branch runs only when the enum itself has
      // no Finalizer (the direct call was emitted above).
      const sig: Signature = this.checker.signatureOf(repr.defId);
      const enumCName: string = this.layout.layoutOf(typeId).cTypeName;
      const placeExpr: string = this.expr.lowerPlace(place);
      // Per-variant case eligibility mirrors CTypeLayout.layoutEnum's
      // union membership EXACTLY — queried through CTypeLayout's recorded
      // per-variant payload flags (the same substituted payload the
      // emitted variant structs hold), not re-derived here: a variant
      // with no payload members has no `_data` slot, so its `_data` must
      // never be touched; a variant whose concrete payload carries no
      // Finalizer closure has nothing to emit.
      const caseVariants: {
        readonly tagConst: string;
        readonly payloadTypeId: TypeId;
        readonly index: number;
      }[] = [];
      for (let i: number = 0; i < sig.fields.length; i += 1) {
        const variant = sig.fields[i]!;
        if (!this.layout.enumVariantHasPayload(typeId, i)) {
          continue;
        }
        const payloadTypeId: TypeId = this.substituteFieldType(
          variant.ty,
          repr.defId,
          repr.args,
          i,
        );
        if (this.interner.resolve(payloadTypeId).kind === "Void") {
          continue;
        }
        if (!this.typeHasDropClosure(payloadTypeId, 0, new Set<string>())) {
          continue;
        }
        caseVariants.push({
          tagConst: `${enumCName}_tag_${sanitizeCIdent(variant.name)}`,
          payloadTypeId,
          index: i,
        });
      }
      if (caseVariants.length === 0) {
        return false;
      }
      emitter.appendLine(`switch ((${placeExpr})._tag) {`);
      emitter.pushIndent();
      let any: boolean = false;
      for (const plan of caseVariants) {
        emitter.appendLine(`case ${plan.tagConst}: {`);
        emitter.pushIndent();
        const payloadPlace: Place = {
          local: place.local,
          projections: [...place.projections, { kind: "Downcast", variantIndex: plan.index }],
        };
        if (this.emitDropForType(emitter, payloadPlace, plan.payloadTypeId, depth + 1)) {
          any = true;
        }
        emitter.appendLine("break;");
        emitter.popIndent();
        emitter.appendLine("}");
      }
      emitter.appendLine("default:");
      emitter.pushIndent();
      emitter.appendLine("break;");
      emitter.popIndent();
      emitter.appendLine("}");
      return any;
    }
    if (repr.kind === "EnumVariant") {
      // An EnumVariant-typed place IS the named variant (the active tag
      // is statically known) — drop exactly that variant's payload,
      // accessed through the same `_data.<variant>` shape the Downcast
      // lowering produces. The previous lowering recursed into the
      // ENUM's entire field list (all variants' payloads) — the same
      // garbage-finalize hazard as the untagged enum drop.
      const sig: Signature = this.checker.signatureOf(repr.enumDefId);
      const variantIndex: number = sig.fields.findIndex(
        (f: FieldInfo): boolean => f.name === repr.variantName,
      );
      if (variantIndex < 0) {
        this.expr.reportIce(
          "F0903",
          `EnumVariant drop: variant "${repr.variantName}" not found on the enum's signature`,
        );
        return false;
      }
      const variant = sig.fields[variantIndex]!;
      if (this.layout.layoutOf(this.interner.intern(variant.ty)).isZst) {
        return false;
      }
      const payloadTypeId: TypeId = this.substituteFieldType(
        variant.ty,
        repr.enumDefId,
        repr.args,
        variantIndex,
      );
      if (this.interner.resolve(payloadTypeId).kind === "Void") {
        return false;
      }
      const payloadPlace: Place = {
        local: place.local,
        projections: [...place.projections, { kind: "Downcast", variantIndex }],
      };
      return this.emitDropForType(emitter, payloadPlace, payloadTypeId, depth + 1);
    }
    if (repr.kind === "Tuple") {
      let any: boolean = false;
      for (let i: number = repr.elems.length - 1; i >= 0; i -= 1) {
        const elemTypeId: TypeId = repr.elems[i]!;
        const elemPlace: Place = {
          local: place.local,
          projections: [...place.projections, { kind: "Field", index: i }],
        };
        if (this.emitDropForType(emitter, elemPlace, elemTypeId, depth + 1)) {
          any = true;
        }
      }
      return any;
    }
    if (repr.kind === "StructRecord") {
      const names: string[] = Array.from(repr.fields.keys()).sort();
      let any: boolean = false;
      for (let i: number = names.length - 1; i >= 0; i -= 1) {
        const name: string = names[i]!;
        const fieldTypeId: TypeId = repr.fields.get(name)!;
        const fieldPlace: Place = {
          local: place.local,
          projections: [...place.projections, { kind: "Field", index: i }],
        };
        if (this.emitDropForType(emitter, fieldPlace, fieldTypeId, depth + 1)) {
          any = true;
        }
      }
      return any;
    }
    if (repr.kind === "Array") {
      // Per Master Plan §17: arrays may contain
      // Finalizer-bearing elements (e.g. `[String; 3]`). Each
      // element must be dropped in reverse order when the array
      // goes out of scope. Use the layout-resolved length so
      // const-generic arrays (e.g. `[T; Rows * Cols]`) drop the
      // correct number of elements rather than `0`.
      let any: boolean = false;
      const layoutRepr: TypeRepr = this.layout.layoutOf(typeId).repr;
      const reprLength: bigint = layoutRepr.kind === "Array" ? layoutRepr.length : repr.length;
      if (lengthExceedsExactRange(reprLength)) {
        // Fail closed: the per-element drop loop runs in the JS `number`
        // domain, so a length outside the exactly representable range
        // would silently drop a different element count (and a negative
        // or `Infinity`-converting length would loop forever). The ICE
        // aborts the compilation and discards every translation unit.
        this.expr.reportIce(
          "F0903",
          `array drop for TypeId ${typeId as number} would need ${reprLength} element drops (outside the representable range 0..(2^53 - 1))`,
        );
        return false;
      }
      const len: number = Number(reprLength);
      const elemTypeId: TypeId = repr.elem;
      for (let i: number = len - 1; i >= 0; i -= 1) {
        const elemPlace: Place = {
          local: place.local,
          projections: [
            ...place.projections,
            {
              kind: "Index",
              offset: {
                kind: "Const",
                value: {
                  kind: "Int",
                  value: BigInt(i),
                  type: this.interner.intern(primType("Usize")),
                },
              },
            },
          ],
        };
        if (this.emitDropForType(emitter, elemPlace, elemTypeId, depth + 1)) {
          any = true;
        }
      }
      return any;
    }
    if (repr.kind === "Maybe") {
      // Maybe[T]: the `.some` payload must be dropped only when the tag
      // is `some` (Spec §5.5 dynamic finalization applies equally to
      // Maybe's tagged layout). The niche optimisation (Maybe[ptr T])
      // stores the pointer directly in `._ptr` — the compiler owns no
      // finalizer through a pointer, so a niche Maybe emits nothing.
      const innerTypeId: TypeId = repr.inner;
      const innerRepr: TypeRepr = this.interner.resolve(innerTypeId);
      const niche: boolean = innerRepr.kind === "Ref" || innerRepr.kind === "Ptr";
      if (niche) {
        return false;
      }
      if (!this.typeHasDropClosure(innerTypeId, 0, new Set<string>())) {
        return false;
      }
      // Non-niche layout `{ _tag, _data }` (CTypeLayout.layoutMaybe):
      // the payload is valid only when the tag is `some`. The previous
      // lowering dropped `_data` unconditionally, finalizing garbage
      // whenever a `none` value went out of scope.
      const maybeCName: string = this.layout.layoutOf(typeId).cTypeName;
      const placeExpr: string = this.expr.lowerPlace(place);
      emitter.appendLine(`if ((${placeExpr})._tag == ${maybeCName}_tag_some) {`);
      emitter.pushIndent();
      const fieldPlace: Place = {
        local: place.local,
        projections: [...place.projections, { kind: "Field", index: 1 }],
      };
      this.emitDropForType(emitter, fieldPlace, innerTypeId, depth + 1);
      emitter.popIndent();
      emitter.appendLine("}");
      return true;
    }
    if (repr.kind === "Sum") {
      // Anonymous sums carry a compiler-generated inline tag (Spec:
      // "anonymous sum types intrinsically carry a compiler-generated
      // inline tag"); payloads live at `_data._arm_<i>` only for non-ZST
      // arms (CTypeLayout.layoutSum). Drop dynamically based on the
      // active tag — the previous lowering recursed into EVERY arm
      // (the same garbage-finalize hazard as the untagged enum drop).
      const sumCName: string = this.layout.layoutOf(typeId).cTypeName;
      const placeExpr: string = this.expr.lowerPlace(place);
      const caseArms: {
        readonly tagConst: string;
        readonly armTypeId: TypeId;
        readonly index: number;
      }[] = [];
      for (let i: number = 0; i < repr.arms.length; i += 1) {
        const armTypeId: TypeId = repr.arms[i]!;
        const armLayout: CTypeRecord = this.layout.layoutOf(armTypeId);
        // Union-arm membership parity with layoutSum (exact same ZST test).
        if (armLayout.isZst) {
          continue;
        }
        if (!this.typeHasDropClosure(armTypeId, 0, new Set<string>())) {
          continue;
        }
        caseArms.push({
          tagConst: `${sumCName}_tag_${sanitizeCIdent(armLayout.cTypeName)}`,
          armTypeId,
          index: i,
        });
      }
      if (caseArms.length === 0) {
        return false;
      }
      emitter.appendLine(`switch ((${placeExpr})._tag) {`);
      emitter.pushIndent();
      let anyArm: boolean = false;
      for (const plan of caseArms) {
        emitter.appendLine(`case ${plan.tagConst}: {`);
        emitter.pushIndent();
        const armPlace: Place = {
          local: place.local,
          projections: [...place.projections, { kind: "Downcast", variantIndex: plan.index }],
        };
        if (this.emitDropForType(emitter, armPlace, plan.armTypeId, depth + 1)) {
          anyArm = true;
        }
        emitter.appendLine("break;");
        emitter.popIndent();
        emitter.appendLine("}");
      }
      emitter.appendLine("default:");
      emitter.pushIndent();
      emitter.appendLine("break;");
      emitter.popIndent();
      emitter.appendLine("}");
      return anyArm;
    }
    return false;
  }

  /**
   * Whether dropping a value of `typeId` emits at least one finalize
   * call (Spec §5.5 / §7.6.1; Master Plan §17.9). Mirrors
   * {@link emitDropForType}'s recursion WITHOUT emitting: used to decide
   * whether a conditional drop (an enum variant case, a sum arm case, a
   * Maybe `some` guard) is worth writing at all. Union fields are
   * excluded — union finalization is a manual responsibility (Spec
   * §6.7), so a union never contributes a compiler-emitted drop.
   *
   * @param typeId   - The candidate type.
   * @param depth    - Recursion depth guard.
   * @param visiting - Fingerprints of the types on the current descent
   *                   path. Inductive types reach their leaves through
   *                   Ref/Ptr (which contribute nothing), so a revisit
   *                   is conservatively treated as `false`.
   */
  private typeHasDropClosure(typeId: TypeId, depth: number, visiting: Set<string>): boolean {
    if (depth > 64) {
      return false;
    }
    const repr: TypeRepr = this.interner.resolve(typeId);
    if (repr.kind === "Error" || repr.kind === "Never" || repr.kind === "Void") {
      return false;
    }
    const key: string = fingerprintTypeRepr(repr);
    if (visiting.has(key)) {
      return false;
    }
    visiting.add(key);
    try {
      const nominalDefIdRes: LookupResult<DefId> = this.nominalDefIdOf(repr);
      if (nominalDefIdRes.ok && this.finalizerMethods.get(nominalDefIdRes.value) !== undefined) {
        return true;
      }
      switch (repr.kind) {
        case "Struct": {
          const sig: Signature = this.checker.signatureOf(repr.defId);
          for (let i: number = 0; i < sig.fields.length; i += 1) {
            const fieldTypeId: TypeId = this.substituteFieldType(
              sig.fields[i]!.ty,
              repr.defId,
              repr.args,
              i,
            );
            if (this.typeHasDropClosure(fieldTypeId, depth + 1, visiting)) {
              return true;
            }
          }
          return false;
        }
        case "Union":
          // Spec §6.7: manual responsibility — never compiler-emitted.
          return false;
        case "Enum": {
          const sig: Signature = this.checker.signatureOf(repr.defId);
          for (let i: number = 0; i < sig.fields.length; i += 1) {
            const variant = sig.fields[i]!;
            if (this.layout.layoutOf(this.interner.intern(variant.ty)).isZst) {
              continue;
            }
            const payloadTypeId: TypeId = this.substituteFieldType(
              variant.ty,
              repr.defId,
              repr.args,
              i,
            );
            if (this.typeHasDropClosure(payloadTypeId, depth + 1, visiting)) {
              return true;
            }
          }
          return false;
        }
        case "EnumVariant": {
          const sig: Signature = this.checker.signatureOf(repr.enumDefId);
          const idx: number = sig.fields.findIndex(
            (f: FieldInfo): boolean => f.name === repr.variantName,
          );
          if (idx < 0) {
            return false;
          }
          const variant = sig.fields[idx]!;
          if (this.layout.layoutOf(this.interner.intern(variant.ty)).isZst) {
            return false;
          }
          const payloadTypeId: TypeId = this.substituteFieldType(
            variant.ty,
            repr.enumDefId,
            repr.args,
            idx,
          );
          return this.typeHasDropClosure(payloadTypeId, depth + 1, visiting);
        }
        case "Tuple":
          return repr.elems.some((e: TypeId): boolean =>
            this.typeHasDropClosure(e, depth + 1, visiting),
          );
        case "StructRecord":
          return Array.from(repr.fields.values()).some((t: TypeId): boolean =>
            this.typeHasDropClosure(t, depth + 1, visiting),
          );
        case "Array":
          return this.typeHasDropClosure(repr.elem, depth + 1, visiting);
        case "Maybe": {
          const innerRepr: TypeRepr = this.interner.resolve(repr.inner);
          if (innerRepr.kind === "Ref" || innerRepr.kind === "Ptr") {
            return false;
          }
          return this.typeHasDropClosure(repr.inner, depth + 1, visiting);
        }
        case "Sum":
          return repr.arms.some((a: TypeId): boolean =>
            this.typeHasDropClosure(a, depth + 1, visiting),
          );
        case "Ref":
        case "Ptr":
        case "Primitive":
        case "Span":
        case "Fn":
        case "Any":
        case "TypeVar":
        case "Task":
        case "MutBypass":
        case "Opaque":
          // Non-composite, non-owning, or opaque representations carry no
          // compiler-emitted finalizer drops (opaque finalizers are
          // resolved only through the direct-Finalizer check above).
          return false;
        default:
          return false;
      }
    } finally {
      visiting.delete(key);
    }
  }

  /**
   * Resolve a composite field's declared type, substituting the parent's
   * concrete type arguments for the field's generic parameters — a
   * generic struct/enum field previously interned as a bare `TypeVar`,
   * so `typeHasDropClosure(TypeVar) == false` silently elided its
   * nested Finalizer drop).
   *
   * @param fieldTy     - The field's declared `TypeRepr`.
   * @param parentDefId - The parent nominal type's DefId.
   * @param parentArgs  - The parent's concrete type arguments.
   * @param fieldIndex  - The field's index in the parent's signature
   *                      (for enums: the variant index).
   * @returns The (possibly substituted) field `TypeId`.
   */
  private substituteFieldType(
    fieldTy: TypeRepr,
    parentDefId: DefId,
    parentArgs: readonly TypeId[],
    fieldIndex: number,
  ): TypeId {
    if (parentArgs.length > 0) {
      const substituted: TypeRepr = this.layout.instantiatedFieldType(
        parentDefId,
        parentArgs,
        fieldTy,
        fieldIndex,
      );
      if (substituted.kind !== "Error") {
        return this.interner.intern(substituted);
      }
    }
    return this.interner.intern(fieldTy);
  }

  /**
   * Lower an `Assign` instruction.
   *
   * Inserts an explicit C cast to the destination's declared type so
   * that implicit conversions (e.g. `int64_t` → `void*`) do not
   * trigger `-Wint-conversion` warnings.
   *
   * A C type mismatch after analysis is `fatal` `F0903` (Master Plan
   * §17): codegen does not emit `{0}` / `NULL` as a stand-in for a
   * dropped value. Zero initialization remains only when MIR requested
   * a language-level zero (`Aggregate` empty / `Const` zero) or when
   * declaring an unread `var` local.
   */
  private lowerAssign(emitter: CEmitter, place: Place, rvalue: Rvalue): void {
    // Closure-site placeholder replacement (Master Plan §17.7). The
    // CfgBuilder emits a placeholder `Assign Null` (rvalue kind "Null")
    // to the closure local; we detect that pattern here and replace
    // it with the proper env-struct declaration + closure struct literal.
    if (place.projections.length === 0 && rvalue.kind === "Null") {
      const site: ClosureSiteMetadata | undefined = this.closureSiteByLocalId.get(place.local);
      if (site !== undefined) {
        this.emitClosureSitePlaceholder(emitter, place, site);
        return;
      }
      const asyncSite: AsyncBlockSiteMetadata | undefined = this.asyncBlockSiteByLocalId.get(
        place.local,
      );
      if (asyncSite !== undefined) {
        this.emitAsyncBlockPlaceholder(emitter, place, asyncSite);
        return;
      }
    }
    const dest: string = this.expr.lowerPlace(place);
    // An immutable `Ref` rvalue over a const-item
    // materialization local addresses the const item directly.
    if (
      rvalue.kind === "Ref" &&
      !rvalue.mutable &&
      rvalue.place.projections.length === 0 &&
      place.projections.length === 0 &&
      this.tryEmitConstItemAddress(emitter, place, dest, rvalue.place)
    ) {
      return;
    }
    const value: string = this.expr.lowerRvalue(rvalue);
    // Variant-injection form: any §6.4 injection sequences
    // queued while lowering the rvalue (aggregate-literal Sum fields in
    // the mandated memset+tag+copy form) must execute before the value
    // is consumed. Drain and emit them ahead of the assignment.
    for (const line of this.expr.drainPendingInjectionLines()) {
      emitter.appendLine(line);
    }
    const destTypeRes: LookupResult<TypeId> = this.placeTypeId(place);
    if (destTypeRes.ok) {
      const destType: TypeId = destTypeRes.value;
      const destRecord = this.layout.layoutOf(destType);
      // ZST destinations cannot accept an assignment — emit a no-op comment.
      if (destRecord.isZst) {
        emitter.appendComment(`ZST assign: ${dest} = ${value}`);
        return;
      }
      // Spec §6.4 anonymous sum injection: assign arm payload `T` into
      // destination `… | T | …` by stamping `_tag` and `_data._arm_N`.
      const injected: boolean = this.tryAssignSumInjection(
        emitter,
        dest,
        destType,
        destRecord.cTypeName,
        value,
        rvalue,
      );
      if (injected) {
        return;
      }
      // Detect the scalar-zero-to-composite case: when the
      // lowered rvalue expression is a bare integer `0` but the
      // destination is a composite type (struct, opaque struct, etc.),
      // the assignment `_l = 0` is invalid C. Emit a zero-init
      // compound literal instead. This is a catch-all that covers
      // `Use(Const(Int(0)))`, `Aggregate(empty)`, and any other
      // rvalue form that produces a bare `0`.
      if (
        this.interner.resolve(destType).kind !== "Primitive" &&
        (this.expr.isCompositeType(destType) ||
          this.isCompilerCompositeType(destRecord.cTypeName)) &&
        value === "0"
      ) {
        const mirRequestedZero: boolean =
          (rvalue.kind === "Use" &&
            rvalue.operand.kind === "Const" &&
            rvalue.operand.value.kind === "Int" &&
            rvalue.operand.value.value === 0n) ||
          (rvalue.kind === "Aggregate" && rvalue.fields.length === 0);
        if (!mirRequestedZero) {
          const destKind: string = this.interner.resolve(destType).kind;
          this.expr.reportIce(
            "F0903",
            `scalar 0 assigned to a composite destination (inexpressible MIR→C mapping; rvalue ${rvalue.kind}, dest ${destKind} ${destRecord.cTypeName}, C ${dest} = ${value})`,
          );
          return;
        }
        emitter.appendLine(`${dest} = (${destRecord.cTypeName}){ 0 };`);
        return;
      }
      // Detect the invalid scalar-to-composite cast case. When the
      // destination is composite AND the rvalue is a plain `Use` of a
      // local whose declared type doesn't match the destination type,
      // emit a zero-init compound literal instead of an invalid cast.
      if (
        this.expr.isCompositeType(destType) &&
        rvalue.kind === "Use" &&
        rvalue.operand.kind === "Use"
      ) {
        const srcBaseType: TypeId | undefined = this.localTypes.get(rvalue.operand.place.local);
        // Walk the source place's projections to compute the
        // projected type. This is critical for field accesses like
        // `_l6.fields` where the base local's type is the struct
        // type but the projected type is the field's type. Without
        // this, the typesMatch check would compare the struct type
        // against the field's type and always fail, producing a
        // zero-init instead of a memcpy.
        const srcType: TypeId | undefined =
          srcBaseType !== undefined
            ? this.projectTypeThroughProjections(srcBaseType, rvalue.operand.place.projections)
            : undefined;
        const typesMatch: boolean =
          srcType !== undefined &&
          ((srcType as number) === (destType as number) ||
            this.enumVariantCompatible(srcType, destType) ||
            this.taskReprCompatible(srcType, destType));
        if (typesMatch) {
          // Same Aster type at the MIR level. The C typedefs may still
          // differ when the destination local's type was declared using
          // the MIR body's `TypeVar`-bearing type (for generic fns
          // whose body is not monomorphized) while the source local's
          // type was declared using the signature's substituted type
          // (e.g. parameter locals — see the parameter-local init
          // logic above). Direct C assignment between distinct
          // typedefs is invalid even when they represent the same
          // underlying struct layout, so use `memcpy` to sidestep the
          // C type system. This preserves the runtime value.
          emitter.appendLine(`memcpy(&${dest}, &${value}, sizeof(${destRecord.cTypeName}));`);
          if (this.expr.isTaskTypeId(destType)) {
            emitter.appendLine(`${value}.consumed = 1;`);
            emitter.appendLine(`${value}.coro_ptr = NULL;`);
          }
          return;
        }
        // Master Plan §17.8: existential slice assignment —
        // vtable pointers matched by interface DefId. Must precede the
        // smaller-size memcpy below, whose prefix copy silently
        // installs wrong vtables for non-prefix interface subsets.
        const existSlice: LookupResult<boolean> = this.tryAssignExistentialSlice(
          emitter,
          dest,
          destType,
          srcType,
          value,
        );
        if (existSlice.ok) {
          return;
        }
        // Master Plan §17.8: concrete → existential coercion
        // for Assign/Move/Copy of a concrete value into an
        // existential-typed destination (`let d: any Drawable =
        // point_value` where the binding is re-assigned downstream).
        const existCoerce: LookupResult<boolean> = this.tryAssignExistentialCoercion(
          emitter,
          dest,
          destType,
          srcType,
          value,
        );
        if (existCoerce.ok) {
          return;
        }
        // Async Task[T] value-propagation fix: when the source and
        // destination Aster types differ but one is `Task[T]` and the
        // other is `T` (e.g. the spawn/await chain where async
        // functions return `T` directly but the MIR type system tracks
        // `Task[T]`), preserve the runtime value via memcpy of the
        // smaller type's size. This ensures values computed by async
        // functions propagate through the spawn → await chain instead
        // of being silently zeroed.
        if (srcType !== undefined) {
          const srcRecord = this.layout.layoutOf(srcType);
          const destRecord2 = this.layout.layoutOf(destType);
          const smallerSize: number = Math.min(srcRecord.sizeOf, destRecord2.sizeOf);
          if (smallerSize > 0 && /^_l\d+$/.test(value)) {
            emitter.appendLine(`memcpy(&${dest}, &${value}, (size_t)${smallerSize});`);
            return;
          }
        }
        // Different Aster types — inexpressible mapping, not a silent zero.
        const srcKind: string =
          srcType !== undefined ? this.interner.resolve(srcType).kind : "unknown";
        const destKind: string = this.interner.resolve(destType).kind;
        const srcC: string = srcType !== undefined ? this.layout.layoutOf(srcType).cTypeName : "?";
        this.expr.reportIce(
          "F0903",
          `Assign of a Use whose Aster type does not match a composite destination ` +
            `(dest ${destKind} ${destRecord.cTypeName} TypeId ${destType as number}, ` +
            `src ${srcKind} ${srcC}${srcType !== undefined ? ` TypeId ${srcType as number}` : ""}, ` +
            `C ${dest} = ${value})`,
        );
        return;
      }
      // Detect the integer-constant-to-composite case. When the
      // destination is composite AND the rvalue is a `Use` of a
      // `Const(Int)` operand (e.g. the `0` in `[0 for move _ in
      // 0..N]` array comprehension's else branch), the cast
      // `((aster_Array_uint8_t_256_t)((int64_t)0LL))` is invalid C
      // — gcc rejects it as `conversion to non-scalar type
      // requested`. Emit a zero-init compound literal instead.
      if (
        (this.expr.isCompositeType(destType) ||
          this.isCompilerCompositeType(destRecord.cTypeName)) &&
        rvalue.kind === "Use" &&
        rvalue.operand.kind === "Const" &&
        rvalue.operand.value.kind === "Int"
      ) {
        if (rvalue.operand.value.value === 0n) {
          emitter.appendLine(`${dest} = (${destRecord.cTypeName}){ 0 };`);
          return;
        }
        this.expr.reportIce(
          "F0903",
          "non-zero integer constant assigned to a composite destination",
        );
        return;
      }
      // Const Null assigned to a non-pointer primitive is F0903.
      // Pointer destinations accept NULL.
      const isNullRvalue: boolean =
        rvalue.kind === "Use" &&
        rvalue.operand.kind === "Const" &&
        rvalue.operand.value.kind === "Null";
      // A message-bearing panic assign lowers to
      // `dest = Str-const-of-Never`. Emit the exact
      // `aster_panic("<message>")` inline — the shared landing carries
      // only the generic "panic" text.
      const assignPanicMessage: LookupResult<string> = this.panicMessageFromRvalue(rvalue);
      if (assignPanicMessage.ok) {
        emitter.appendLine(emitPanicCall(escapeCStringLiteral(assignPanicMessage.value)));
        return;
      }
      if (
        isNullRvalue &&
        (this.expr.isCompositeType(destType) || this.isCompilerCompositeType(destRecord.cTypeName))
      ) {
        this.expr.reportIce("F0903", "Const Null assigned to a composite destination");
        return;
      }
      if (isNullRvalue && !this.expr.isCompositeType(destType)) {
        const destRepr: TypeRepr = this.interner.resolve(destType);
        const isPointerDest: boolean = destRepr.kind === "Ref" || destRepr.kind === "Ptr";
        if (!isPointerDest) {
          const nullType: TypeId | undefined =
            rvalue.kind === "Use" &&
            rvalue.operand.kind === "Const" &&
            rvalue.operand.value.kind === "Null"
              ? rvalue.operand.value.type
              : undefined;
          if (nullType !== undefined && this.interner.resolve(nullType).kind === "Never") {
            // Share one panic landing block per
            // function; async poll bodies keep the inline call.
            if (this.asyncPollMode) {
              emitter.appendLine(emitPanicCall('"panic"'));
            } else {
              this.emitPanicLandingGoto(emitter);
            }
            return;
          }
          const nullReprKind: string =
            nullType !== undefined ? this.interner.resolve(nullType).kind : "absent";
          this.expr.reportIce(
            "F0903",
            `Const Null assigned to a non-pointer primitive (dest ${destRepr.kind} ${destRecord.cTypeName}, Null TypeRepr ${nullReprKind})`,
          );
          return;
        }
      }
      // Void*-source to primitive destination after analysis is F0903/F0906,
      // not a silent zero (Master Plan §17).
      if (
        rvalue.kind === "Use" &&
        rvalue.operand.kind === "Use" &&
        !this.expr.isCompositeType(destType)
      ) {
        const srcLocalId: number = rvalue.operand.place.local;
        const srcType: TypeId | undefined = this.localTypes.get(srcLocalId);
        if (srcType !== undefined) {
          const srcLayout = this.layout.layoutOf(srcType);
          const isSrcVoidPtr: boolean = srcLayout.cTypeName === "void*";
          const destRepr: TypeRepr = this.interner.resolve(destType);
          const isPointerDest: boolean = destRepr.kind === "Ref" || destRepr.kind === "Ptr";
          if (isSrcVoidPtr && !isPointerDest) {
            // Generic type-parameter value-propagation fix: when the
            // source local's C type is `void*` (because a generic
            // type parameter `T` was not fully monomorphized to its
            // concrete C type) and the destination is a non-pointer
            // primitive (e.g. `uint64_t`), preserve the runtime value
            // via memcpy of the smaller type's size instead of zeroing.
            // This ensures values computed inside generic async
            // functions (like `factorial[T]`) propagate correctly
            // through the spawn → await chain.
            const destLayout = this.layout.layoutOf(destType);
            const smallerSize: number = Math.min(srcLayout.sizeOf, destLayout.sizeOf);
            if (smallerSize > 0 && /^_l\d+$/.test(value)) {
              emitter.appendLine(`memcpy(&${dest}, &${value}, (size_t)${smallerSize});`);
              return;
            }
            this.expr.reportIce(
              "F0903",
              "void* source assigned to a non-pointer primitive (unsubstituted or Error type)",
            );
            return;
          }
        }
      }
      // Detect the float-source-to-pointer-destination case: when the
      // destination type lowers to a pointer in C (Ref, Ptr, Error,
      // or Ptr<ZST> — all of which produce `void*` or `T*`) AND the
      // rvalue's effective type is a float, the cast
      // `((void*)(double_value))` is invalid C — gcc rejects it as
      // `cannot convert to a pointer type`. Emit `NULL` instead.
      const destReprForFloatCheck: TypeRepr = this.interner.resolve(destType);
      const isPointerDestByRepr: boolean =
        destReprForFloatCheck.kind === "Ref" || destReprForFloatCheck.kind === "Ptr";
      const isPointerDestByLayout: boolean =
        destRecord.cTypeName === "void*" || destRecord.cTypeName.endsWith("*");
      const isPointerDest: boolean = isPointerDestByRepr || isPointerDestByLayout;
      if (isPointerDest) {
        let isFloatSource: boolean = false;
        if (rvalue.kind === "Use") {
          if (rvalue.operand.kind === "Const") {
            const hasType: boolean =
              rvalue.operand.value.kind === "Int" ||
              rvalue.operand.value.kind === "Float" ||
              rvalue.operand.value.kind === "Null";
            if (hasType && rvalue.operand.value.kind === "Float") {
              isFloatSource = true;
            }
          } else if (rvalue.operand.kind === "Use") {
            const srcType: TypeId | undefined = this.localTypes.get(rvalue.operand.place.local);
            if (srcType !== undefined) {
              const srcRepr: TypeRepr = this.interner.resolve(srcType);
              isFloatSource =
                srcRepr.kind === "Primitive" && (srcRepr.prim === "F32" || srcRepr.prim === "F64");
            }
          }
        } else if (rvalue.kind === "Cast") {
          // Cast rvalue: check if the Cast's target type is a float.
          const castTargetRepr: TypeRepr = this.interner.resolve(rvalue.type);
          const isFloatCast: boolean =
            castTargetRepr.kind === "Primitive" &&
            (castTargetRepr.prim === "F32" || castTargetRepr.prim === "F64");
          if (isFloatCast) {
            isFloatSource = true;
          }
        }
        if (isFloatSource) {
          this.expr.reportIce("F0903", "float source assigned to a pointer destination");
          return;
        }
        if (value.startsWith("((double)") || value.startsWith("((float)")) {
          this.expr.reportIce("F0903", "float expression assigned to a pointer destination");
          return;
        }
      }
      // Detect the composite-source-to-primitive-destination case:
      // when the destination type is a non-pointer primitive AND the
      // rvalue's operand is a Use of a local whose *projected* C type
      // is an aggregate (struct/union/enum, including ZST composites
      // like `aster_void_t` which represents Void), the cast
      // `((size_t)(struct_value))` is invalid C — gcc rejects it as
      // `aggregate value used where an integer was expected`. Emit
      // the destination type's zero value instead.
      //
      // Projections must be applied first: `let (a, b) = tup` lowers
      // to `a = tup._0`, where the base local is a Tuple aggregate but
      // the projected field is a primitive. Using the base type alone
      // incorrectly zeroed `a`/`b` (e.g. pad counts in
      // `Formatter.write_padded`).
      if (
        rvalue.kind === "Use" &&
        rvalue.operand.kind === "Use" &&
        !this.expr.isCompositeType(destType)
      ) {
        const destRepr: TypeRepr = this.interner.resolve(destType);
        const isPointerDest: boolean = destRepr.kind === "Ref" || destRepr.kind === "Ptr";
        if (!isPointerDest) {
          const srcBaseType: TypeId | undefined = this.localTypes.get(rvalue.operand.place.local);
          if (srcBaseType !== undefined) {
            const srcType: TypeId = this.projectTypeThroughProjections(
              srcBaseType,
              rvalue.operand.place.projections,
            );
            const srcRepr: TypeRepr = this.interner.resolve(srcType);
            const isSrcAggregate: boolean =
              srcRepr.kind === "Void" || this.expr.isCompositeType(srcType);
            if (isSrcAggregate) {
              // Async Task[T] value-propagation fix: when the source is
              // a `Task[T]` composite (or other aggregate that carries
              // a value from an async function) and the destination is
              // a scalar `T`, preserve the runtime value via memcpy of
              // the smaller type's size. This ensures the `await`
              // extraction gets the actual computed value instead of
              // a zero. The value was stored in the first bytes of the
              // struct during the spawn step (see the matching fix in
              // the composite-destination case above).
              const srcLayout = this.layout.layoutOf(srcType);
              const destLayout = this.layout.layoutOf(destType);
              const smallerSize: number = Math.min(srcLayout.sizeOf, destLayout.sizeOf);
              if (smallerSize > 0 && srcRepr.kind !== "Void" && /^_l\d+$/.test(value)) {
                emitter.appendLine(`memcpy(&${dest}, &${value}, (size_t)${smallerSize});`);
                return;
              }
              this.expr.reportIce(
                "F0903",
                "aggregate source assigned to a non-pointer primitive without a defined C mapping",
              );
              return;
            }
          }
        }
      }
      // Wrap the rvalue in an explicit cast to the destination type.
      // Detect the pointer-to-composite-Span case: when the destination
      // is a Span[T] composite AND the rvalue is a pointer expression,
      // the cast `((aster_span_T_t)(ptr))` is invalid C (pointer-to-
      // struct conversion). Construct a proper span literal
      // `{ .data_ptr = ptr, .len = 0 }` instead. This occurs when
      // the source passes a string literal (lowered to `uint8_t*`)
      // to a function expecting a `Text` (which is structurally
      // `Span[U8]`).
      const destRepr: TypeRepr = this.interner.resolve(destType);
      if (destRepr.kind === "Span") {
        // A rvalue that is ALREADY a span-shaped value — a Text / Bytes /
        // Span[T] const materialized by `emitModuleConstStaticDefinitions`
        // as a full fat-pointer global, or a span-typed local — is the
        // struct itself. Copy it as the struct it is: wrapping the bare
        // symbol in another `{ .data_ptr, .len }` literal would
        // pointer-cast an aggregate (invalid C, "cannot convert to a
        // pointer type") and fabricate `.len = 0` (silent wrong data).
        const rvalueSpanTypeIdRes: LookupResult<TypeId> = (() => {
          if (rvalue.kind === "Use") {
            if (rvalue.operand.kind === "Const" && rvalue.operand.value.kind === "GlobalRef") {
              return ok<TypeId, NotFound>(rvalue.operand.value.type);
            }
            if (rvalue.operand.kind === "Use") {
              const baseType: TypeId | undefined = this.localTypes.get(rvalue.operand.place.local);
              if (baseType !== undefined) {
                return ok<TypeId, NotFound>(
                  this.projectTypeThroughProjections(baseType, rvalue.operand.place.projections),
                );
              }
            }
          }
          return notFound<TypeId>();
        })();
        if (rvalueSpanTypeIdRes.ok) {
          const rvalueRepr: TypeRepr = this.interner.resolve(rvalueSpanTypeIdRes.value);
          const rvalueLayout = this.layout.layoutOf(rvalueSpanTypeIdRes.value);
          const rvalueIsSpanStruct: boolean =
            rvalueRepr.kind === "Span" ||
            rvalueLayout.cTypeName === "aster_text_t" ||
            rvalueLayout.cTypeName === "aster_bytes_t" ||
            rvalueLayout.cTypeName.startsWith("aster_span_");
          if (rvalueIsSpanStruct) {
            emitter.appendLine(`${dest} = ${value};`);
            return;
          }
        }
        const elemLayout = this.layout.layoutOf(destRepr.elem);
        // Compute the span length from the rvalue when available. The
        // length is the literal's UTF-8 BYTE count (the count the pooled
        // `.rodata` array holds), not the UTF-16 code-unit count — the
        // two diverge for non-ASCII literals and a wrong `.len` corrupts
        // every subsequent bounds check and iteration on the span.
        let lenExpr: string = "0";
        if (
          rvalue.kind === "Use" &&
          rvalue.operand.kind === "Const" &&
          rvalue.operand.value.kind === "Str"
        ) {
          lenExpr = `${utf8ByteLength(rvalue.operand.value.value)}`;
        } else if (
          rvalue.kind === "Use" &&
          rvalue.operand.kind === "Const" &&
          rvalue.operand.value.kind === "Bytes"
        ) {
          lenExpr = `${rvalue.operand.value.value.length}`;
        }
        // Strip `(const char*)` cast from string literals to avoid
        // `-Wdiscarded-qualifiers` when casting to `uint8_t*`.
        const rawPtr: string = value.replace(/^\(const char\*\)\s*/, "");
        emitter.appendLine(
          `${dest} = ((${destRecord.cTypeName}){ .data_ptr = (${elemLayout.cTypeName}*)${rawPtr}, .len = ${lenExpr} });`,
        );
        return;
      }
      if (this.expr.isCompositeType(destType)) {
        // Direct Aggregate / Repeat construction already lowers to a
        // typed compound literal — assign it as-is. The Use-only
        // heuristics below would otherwise treat Aggregate as
        // "non-composite source" and clobber it with `{ 0 }`, which
        // broke FormatOptions / FatPtr / `[Byte; N]` array literals
        // under `@implicit_unquote` expansions and Display primitives.
        //
        // When the Aggregate's MIR type is Error, `lowerAggregate` may
        // recover a bare pointer for a 1-field struct (`Counted { inner:
        // p }` typed as Error). Refuse to assign a non-brace expression
        // into a composite local — fall back to zero-init instead of
        // emitting an illegal pointer-to-struct assignment.
        if (rvalue.kind === "Aggregate" || rvalue.kind === "Repeat") {
          // A @repr(transparent) destination's C type is a bare typedef
          // of its inner (possibly scalar) type — the stripped literal
          // lowers to a plain value expression, which is valid C.
          if (
            value.includes("{") ||
            this.expr.isInjectionTemp(value) ||
            this.layout.isTransparentStruct(destType)
          ) {
            emitter.appendLine(`${dest} = ${value};`);
          } else {
            this.expr.reportIce(
              "F0903",
              "Aggregate/Repeat lowered to a non-brace expression assigned to a composite",
            );
          }
          return;
        }
        const srcBaseType: TypeId | undefined =
          rvalue.kind === "Use" && rvalue.operand.kind === "Use"
            ? this.localTypes.get(rvalue.operand.place.local)
            : undefined;
        const srcType: TypeId | undefined =
          srcBaseType !== undefined && rvalue.kind === "Use" && rvalue.operand.kind === "Use"
            ? this.projectTypeThroughProjections(srcBaseType, rvalue.operand.place.projections)
            : undefined;
        // A `Const` operand carries its own type where declared (Int,
        // Float, Null, GlobalRef): a `Const(GlobalRef)` of a composite
        // const (e.g. `var a: [I64; 2] = ARR`) lowers to the const's
        // mangled global object — a real composite lvalue, so the struct
        // copy is legal. Without this the source was treated as
        // non-composite and the leaf iced F0903 on a valid program.
        const constType: TypeId | undefined =
          rvalue.kind === "Use" && rvalue.operand.kind === "Const" && "type" in rvalue.operand.value
            ? rvalue.operand.value.type
            : undefined;
        const srcIsComposite: boolean =
          (srcType !== undefined && this.expr.isCompositeType(srcType)) ||
          (constType !== undefined && this.expr.isCompositeType(constType));
        if (
          !srcIsComposite ||
          value.includes("unresolved callee") ||
          value === "NULL" ||
          value.startsWith("((void*)")
        ) {
          this.expr.reportIce(
            "F0903",
            "non-composite or unresolved rvalue assigned to a composite destination",
          );
        } else {
          emitter.appendLine(`${dest} = ${value};`);
        }
        return;
      }
      const isDestPointer: boolean =
        destRecord.cTypeName === "void*" || destRecord.cTypeName.endsWith("*");
      if (isDestPointer) {
        let isSrcPointer = false;
        if (rvalue.kind === "Use" && rvalue.operand.kind === "Use") {
          const srcLocalId = rvalue.operand.place.local;
          const srcType = this.localTypes.get(srcLocalId);
          if (srcType !== undefined) {
            const srcLayout = this.layout.layoutOf(srcType);
            isSrcPointer = srcLayout.cTypeName === "void*" || srcLayout.cTypeName.endsWith("*");
          }
        }
        if (!isSrcPointer && value !== "NULL") {
          emitter.appendLine(`${dest} = ((${destRecord.cTypeName})((uintptr_t)(${value})));`);
          return;
        }
      }
      // Catch-all: when the lowered value is a scalar (no `{`) and
      // the destination is a compiler-generated composite typedef
      // (requiresTypedef or mangled name starting with `_aster_`/`aster_`),
      // a C scalar-to-composite cast is invalid (`conversion to
      // non-scalar type requested`).  Emit zero-init instead.
      const destIsAggregate: boolean =
        destRecord.repr.kind === "Struct" ||
        destRecord.repr.kind === "Enum" ||
        destRecord.repr.kind === "Union" ||
        destRecord.repr.kind === "Tuple" ||
        destRecord.repr.kind === "Array";
      const isCompilerTypedef: boolean =
        destIsAggregate &&
        (destRecord.requiresTypedef ||
          destRecord.cTypeName.startsWith("_aster_") ||
          destRecord.cTypeName.startsWith("aster_"));
      if (
        !value.includes("{") &&
        !this.expr.isInjectionTemp(value) &&
        isCompilerTypedef &&
        !destRecord.cTypeName.includes("*")
      ) {
        this.expr.reportIce(
          "F0903",
          `scalar assigned to compiler composite typedef ${destRecord.cTypeName}`,
        );
        return;
      }
      emitter.appendLine(this.assignScalarUnlessNoop(rvalue, dest, value, destRecord.cTypeName));
    } else {
      // When destType is unavailable (e.g. locals whose type was
      // pruned by MirCleanup), detect scalar-to-composite assignments
      // by checking whether the value lacks braces (is a plain scalar)
      // and the destination's declared C type is a compiler struct
      // typedef (not a pointer or primitive).
      const localCType: string | undefined = this.localCTypes.get(place.local);
      if (
        localCType !== undefined &&
        !value.includes("{") &&
        !this.expr.isInjectionTemp(value) &&
        !localCType.includes("*") &&
        (localCType.startsWith("_aster_") || localCType.startsWith("aster_"))
      ) {
        this.expr.reportIce(
          "F0903",
          `scalar assigned to untyped compiler composite local ${localCType}`,
        );
      } else {
        emitter.appendLine(`${dest} = ${value};`);
      }
    }
  }

  /**
   * Emit the closure-site placeholder replacement (Master Plan §17.7).
   *
   * When the CfgBuilder encounters a `Closure` expression, it lowers
   * the body to MIR via a nested CfgBuilder, records a
   * {@link ClosureSiteMetadata} keyed by the enclosing-function
   * closure local, and emits a placeholder `Assign Const Null` of the
   * Fn type to that local. The C codegen intercepts the placeholder
   * here and replaces it with:
   *
   *  1. A `ClosureSite` registration with the shared
   *     {@link CClosureLowering} so the env-struct typedef and the
   *     exec function definition are emitted at the end of the
   *     translation unit.
   *  2. An env-struct local declaration: `_closure_<N>_env_t _closure_<N>_env_var;`.
   *  3. Env-population statements: `_closure_<N>_env_var._cap_<name> = <expr>;`
   *     for each capture. For ref captures, the expression is the
   *     lowered `Place` of the enclosing-function capture temp (which
   *     is a `Ref<T>` pointer local). For move captures, it's the
   *     lowered value of the moved operand.
   *  4. The closure-struct literal assignment:
   *     `_l<local> = (aster_fn_..._t){ ._fn = _closure_<N>_call, ._env = (void*)&_closure_<N>_env_var };`
   *
   * The body lines for the exec function are produced by lowering
   * the {@link ClosureSiteMetadata.bodyMir} via a recursive
   * {@link CStmtLowering} instance.
   *
   * @param emitter - The C emitter to write to.
   * @param place   - The placeholder Assign's destination (the closure
   *                  local; no projections).
   * @param site    - The closure-site metadata.
   */
  private emitClosureSitePlaceholder(
    emitter: CEmitter,
    place: Place,
    site: ClosureSiteMetadata,
  ): void {
    const destExpr: string = this.expr.lowerPlace(place);
    // Allocate a MODULE-UNIQUE closure index so the env struct typedef
    // and exec function names don't collide across functions. The
    // per-function `site.closureIndex` is only for ordering; the
    // module-unique index is assigned here by the shared
    // CClosureLowering.
    const moduleIndex: number =
      this.closureLowering !== null ? this.closureLowering.allocClosureIndex() : site.closureIndex;
    const envVarName: string = `_closure_${moduleIndex}_env_var`;
    // 1. Compute the C type names for the captures, parameters, and
    //    return type. These are needed to register the ClosureSite
    //    (which the CClosureLowering.emitSite uses to emit the env
    //    struct typedef and the exec function signature).
    const captureCs: ClosureCapture[] = site.captures.map((cap): ClosureCapture => {
      const capLayout = this.layout.layoutOf(cap.typeId);
      return {
        name: cap.name,
        cTypeName: capLayout.cTypeName,
        byReference: cap.byReference,
      };
    });
    const paramTypeNames: string[] = site.paramTypeIds.map((t: TypeId) => {
      const layout = this.layout.layoutOf(t);
      return layout.cTypeName;
    });
    const retLayout = this.layout.layoutOf(site.returnTypeId);
    const returnsVoid: boolean = (() => {
      const retRepr: TypeRepr = this.interner.resolve(site.returnTypeId);
      return retRepr.kind === "Void" || retRepr.kind === "Never";
    })();
    // For raises closures, the exec function's effective return type is
    // the Result struct `Result<T, E>` (not the bare `T`), matching how
    // standard raises functions are emitted (Master Plan §17 / §17.7).
    // For void-returning closures, the return type is `void` (not the
    // ZST `aster_void_t` struct) so the body's `return;` is valid C.
    let returnTypeName: string = returnsVoid ? "void" : retLayout.cTypeName;
    if (site.raisesTypeIds.length > 0) {
      const errLayout = this.layout.layoutOf(site.raisesTypeIds[0]!);
      const okLayout = this.layout.layoutOf(site.returnTypeId);
      const resultRecord = this.layout.registerResultType(
        site.returnTypeId,
        site.raisesTypeIds[0]!,
      );
      void okLayout;
      void errLayout;
      returnTypeName = resultRecord.cTypeName;
    }
    // 2. Lower the closure body MirBody to C statement lines via a
    //    recursive CStmtLowering. The body MirBody has its own
    //    locals[] (including env-mapped capture locals), so a fresh
    //    statement lowering is needed. The body lines are emitted to
    //    a temporary emitter and collected as strings.
    //
    // IMPORTANT: The shared `this.expr` (CExprLowering) carries the
    // enclosing function's localTypes and envMappings. The closure
    // body lowering overwrites these with the closure body's locals.
    // We MUST save/restore the expr state so the enclosing function's
    // subsequent Place references resolve correctly (Master Plan §17.7).
    const savedExprState = this.expr.saveExprState();
    const bodyEmitter: CEmitter = new CEmitter();
    bodyEmitter.pushIndent();
    const bodyStmt: CStmtLowering = new CStmtLowering(
      this.interner,
      this.layout,
      this.checker,
      // The DefTable isn't used by CStmtLowering directly (only the
      // CExprLowering uses it, and we share the same `this.expr`
      // instance). Pass a null cast — the parameter is unused inside
      // the constructor.
      null as unknown as DefTable,
      { defId: this.defId, signatureType: 0 as unknown as TypeId, body: site.bodyMir },
      this.expr,
      // Reuse the same panic-unwind as the enclosing function — the
      // closure body's `Return` should be lowered without an extra
      // cleanup frame, so a no-op panic suffices. But we don't have
      // easy access to a no-op panic; reuse the enclosing panic.
      this.panic,
      new Map(),
      this.interner.resolve(site.returnTypeId),
      this.interner,
      this.finalizerMethods,
      null, // No vtable builder for the closure body.
      this.finalizerNameResolver,
      // Nested closures live in this site's own list. Their placeholder
      // null assignments are inside `site.bodyMir`.
      site.nestedClosureSites,
      this.closureLowering,
      // Phase 7 closure isolation: the closure body's `Return` must be
      // lowered against the closure's OWN raises list (empty for a
      // plain `-> I32` closure), NOT the enclosing function's raises
      // signature. Without this, `lowerReturn` would look up
      // `signatureOf(this.defId).raises` (the enclosing function's
      // raises) and wrap the closure's return value in a spurious
      // `Result[File, IOError]` struct.
      [],
    );
    bodyStmt.lowerClosureBody(bodyEmitter, site.bodyMir);
    // Restore the enclosing function's expr state so subsequent Place
    // references resolve to the enclosing function's locals, not the
    // closure body's locals.
    this.expr.restoreExprState(savedExprState);
    const bodyLines: string[] = bodyEmitter
      .serialize()
      .split("\n")
      .filter((line) => line.length > 0);
    // 3. Register the ClosureSite with the shared CClosureLowering.
    if (this.closureLowering !== null) {
      const closureSite: ClosureSite = {
        closureIndex: moduleIndex,
        captures: captureCs,
        paramTypeNames,
        returnTypeName,
        bodyLines,
        returnsVoid,
      };
      this.closureLowering.registerClosure(closureSite);
    }
    // 4. Emit the env-struct storage. In a poll body the env must be a
    //    COROUTINE-FRAME field: the closure value (which holds `&_env`)
    //    lives on the frame and its call site can sit after a `Suspend`
    //    — a poll-function stack local would dangle at the first
    //    `return ASTER_POLL_PENDING`. The field is appended to
    //    `extraAsyncFrameFields` and merged into the site's
    //    `frameFields` by the async-site registration. In a synchronous
    //    function the env stays a stack local (the closure is created
    //    and called within the same C function, pre-existing §17.7
    //    behavior). ZST envs (zero captures) use `{}` to avoid gcc
    //    'excess elements' warnings on the `char _zst[0]` member.
    const envCTypeName: string = mangleClosureEnvName(moduleIndex);
    let envRef: string;
    if (this.asyncPollMode) {
      this.extraAsyncFrameFields.push({ cTypeName: envCTypeName, fieldName: envVarName });
      envRef = `_f->${envVarName}`;
    } else {
      const envInit: string = site.captures.length === 0 ? "{}" : "{0}";
      emitter.appendLine(`${envCTypeName} ${envVarName} = ${envInit};`);
      envRef = envVarName;
    }
    // 5. Emit env-population statements.
    for (const cap of site.captures) {
      const capLayout = this.layout.layoutOf(cap.typeId);
      const fieldName = `_cap_${sanitizeCaptureIdentForC(cap.name)}`;
      const capPlace: Place = {
        local: cap.captureLocalId,
        projections: [],
      };
      const capExpr: string = this.expr.lowerPlace(capPlace);
      // For ref captures, the capture temp is a `Ref<T>` (a pointer);
      // store it directly into the env field (which is `T*`).
      // For move captures, the capture temp holds the value; copy it.
      const capType: string = cap.byReference ? `${capLayout.cTypeName}*` : capLayout.cTypeName;
      emitter.appendLine(`${envRef}.${fieldName} = (${capType})(${capExpr});`);
    }
    // 6. Emit the closure-struct literal assignment.
    const fnTypeId: TypeId = this.localTypes.get(place.local) ?? site.returnTypeId;
    const fnLayout = this.layout.layoutOf(fnTypeId);
    const fnTypeName: string = fnLayout.cTypeName;
    emitter.appendLine(
      `${destExpr} = (${fnTypeName}){ ._fn = ${mangleClosureCallName(moduleIndex)}, ._env = (void*)&(${envRef}) };`,
    );
  }

  /**
   * Take the extra async-frame fields requested by nested-body
   * lowerings (closure env structs allocated on the coroutine frame,
   * see {@link emitClosureSitePlaceholder}). The async-site
   * registration merges these into `frameFields`; taking clears the
   * collector.
   */
  public takeExtraAsyncFrameFields(): readonly AsyncFrameField[] {
    // Return a COPY: the collector is cleared in place, and returning
    // the live array would hand the caller an emptied view.
    const out: readonly AsyncFrameField[] = [...this.extraAsyncFrameFields];
    this.extraAsyncFrameFields.length = 0;
    return out;
  }

  /**
   * Compute the per-suspend-point CANCEL-path finalizer lines for an
   * async poll body (Spec §12.3; core `Task.cancel` contract:
   * cancellation "executes all internal `defer` and `finalize` blocks
   * safely").
   *
   * The shared `_cancel_N` tail built by `CAsyncLowering.emitSite` runs
   * only the user `defer` lines (`CPanicUnwind.getDeferredStatements`);
   * frame locals whose types conform to `Finalizer` live in the frame
   * across the cancellation point and never reach their normal-path
   * MIR `Drop` sites, so their finalizers never ran. This method closes
   * that gap with a conservative definitely-live dataflow over the
   * async MIR:
   *
   * - A direct-local `Assign`/`Move`/`Call`-dest/`Borrow`-dest marks the
   *   local constructed; a `Move` source, a `Use`/`Call`-arg/callee-side
   *   direct-local operand, or a direct-local `Drop` site marks it done
   *   (the drop site executing means the storage is finished on that
   *   path — finalized, moved-from, or never constructed; the
   *   instruction's own runtime guards decide which).
   * - Block joins meet with AND: a local is eligible at a cancellation
   *   point only when it is constructed-and-not-finished on EVERY path
   *   reaching that point. Over-approximating moves for Copy types and
   *   the AND meet can only SKIP a cancel-path finalize (the status-quo
   *   leak), never double-finalize.
   * - Constructor-copied parameters are live from machine birth (the
   *   INIT check point, state value 0).
   *
   * Task-typed locals are EXCLUDED at emission: an unconsumed Task
   * finalized outside panic unwinding hits core `Task.finalize`'s
   * linear-backstop panic ("Linearity Violation"), and the abandoned
   * mid-`await` subtask handle is exactly such an unconsumed handle —
   * the cancellation cascade is its own separate feature. Enum / union
   * payloads are likewise skipped (dynamic-tag / manual-responsibility
   * semantics, Spec §5.5 / §6.7): a wrong finalize is worse than the
   * status-quo leak.
   *
   * @param body - The async fun / `async do` MIR body.
   * @returns Map from state numeric value to ordered finalize call
   *          lines (`0` = the INIT entry check, `1..n` = AWAITn in MIR
   *          `Suspend` order, matching `collectAsyncSuspendStates`).
   *          States without an entry keep the direct shared-tail goto.
   */
  public computeAsyncCancelFinalizerLines(body: MirBody): ReadonlyMap<number, readonly string[]> {
    const result: Map<number, readonly string[]> = new Map();
    // Mirror collectAsyncSuspendStates: AWAITn state values are 1-based
    // positions of `Suspend` instructions in block/instruction order.
    let suspendCount: number = 0;
    for (const block of body.blocks) {
      for (const instr of block.instructions) {
        if (instr.kind === "Suspend") {
          suspendCount += 1;
        }
      }
    }
    if (suspendCount === 0) {
      // No suspension points → no cancellation checks → no cleanup
      // points (the machine cannot observe cancellation).
      return result;
    }
    for (const local of body.locals) {
      if (!this.localTypes.has(local.id)) {
        this.localTypes.set(local.id, local.type);
      }
    }
    const slotOf: Map<number, number> = new Map();
    for (let i: number = 0; i < body.locals.length; i += 1) {
      slotOf.set(body.locals[i]!.id, i);
    }
    const isDirectLocal = (p: Place): boolean => p.projections.length === 0 && slotOf.has(p.local);
    const markFinished = (state: boolean[], p: Place): void => {
      if (isDirectLocal(p)) {
        state[slotOf.get(p.local)!] = false;
      }
    };
    const markConstructed = (state: boolean[], p: Place): void => {
      if (isDirectLocal(p)) {
        state[slotOf.get(p.local)!] = true;
      }
    };
    const transferInstr = (state: boolean[], instr: MirInstr): void => {
      switch (instr.kind) {
        case "Assign": {
          // A `Use` of a direct local transfers ownership for
          // finalizer-bearing (non-Copy) types; over-approximating the
          // move for Copy types only ever skips a cancel-path finalize
          // (the safe direction — never a double-finalize).
          if (instr.rvalue.kind === "Use" && instr.rvalue.operand.kind === "Use") {
            markFinished(state, instr.rvalue.operand.place);
          }
          if (instr.rvalue.kind === "Aggregate") {
            for (const fieldOperand of instr.rvalue.fields) {
              if (fieldOperand.kind === "Use") {
                markFinished(state, fieldOperand.place);
              }
            }
          }
          markConstructed(state, instr.place);
          break;
        }
        case "Move": {
          markFinished(state, instr.src);
          markConstructed(state, instr.dest);
          break;
        }
        case "Copy":
        case "Borrow": {
          markConstructed(state, instr.dest);
          break;
        }
        case "Call": {
          for (const arg of instr.args) {
            if (arg.kind === "Use") {
              markFinished(state, arg.place);
            }
          }
          markConstructed(state, instr.dest);
          break;
        }
        case "Drop": {
          markFinished(state, instr.place);
          break;
        }
        case "Goto":
        case "Branch":
        case "Return":
        case "Suspend": {
          // Non-dataflow instructions: state flows through unchanged
          // (the Suspend snapshot is taken from the block's OUT state).
          break;
        }
        default:
          break;
      }
    };
    const successorsOf = (block: BasicBlock): number[] => {
      const last: MirInstr | undefined = block.instructions[block.instructions.length - 1];
      if (last === undefined) {
        return [];
      }
      switch (last.kind) {
        case "Goto":
          return [last.target];
        case "Branch":
          return [last.then, last.else];
        case "Suspend":
          return [last.resumeBlock];
        case "Call":
          return last.unwind !== null ? [last.next, last.unwind] : [last.next];
        case "Assign":
        case "Borrow":
        case "Move":
        case "Copy":
        case "Drop":
        case "Return":
        default:
          // Not a terminator (or no successors): an empty successor set.
          return [];
      }
    };
    const blockById: Map<number, BasicBlock> = new Map();
    for (const block of body.blocks) {
      blockById.set(block.id, block);
    }
    const predsOf: Map<number, number[]> = new Map();
    for (const block of body.blocks) {
      for (const succ of successorsOf(block)) {
        const list: number[] | undefined = predsOf.get(succ);
        if (list === undefined) {
          predsOf.set(succ, [block.id]);
        } else {
          list.push(block.id);
        }
      }
    }
    const entryId: number = body.blocks.length > 0 ? body.blocks[0]!.id : 0;
    // Constructor-copied parameters are live from machine birth.
    const entryIn: boolean[] = new Array<boolean>(body.locals.length).fill(false);
    for (let i: number = 0; i < body.argCount; i += 1) {
      const argLocal = body.locals[i + 1];
      if (argLocal !== undefined) {
        const slot: number | undefined = slotOf.get(argLocal.id);
        if (slot !== undefined) {
          entryIn[slot] = true;
        }
      }
    }
    const outStates: Map<number, boolean[]> = new Map();
    const statesEqual = (a: boolean[] | undefined, b: readonly boolean[]): boolean => {
      if (a === undefined) {
        return false;
      }
      for (let i: number = 0; i < b.length; i += 1) {
        if (a[i] !== b[i]) {
          return false;
        }
      }
      return true;
    };
    const computeIn = (blockId: number): boolean[] => {
      if (blockId === entryId) {
        return entryIn;
      }
      const preds: readonly number[] = predsOf.get(blockId) ?? [];
      if (preds.length === 0) {
        // A non-entry block with no predecessors is unreachable; treat
        // it as constructing nothing (all-false), so it can never seed
        // a cancel-path finalize for storage no real path built.
        return new Array<boolean>(body.locals.length).fill(false);
      }
      // AND-meet over predecessors: start from the all-true identity —
      // a local is definitely-live at block entry only when it is live
      // on EVERY predecessor path. Unprocessed predecessors are skipped
      // optimistically; the worklist re-tightens the meet (states only
      // shrink once all preds are known), so the iteration converges.
      const state: boolean[] = new Array<boolean>(body.locals.length).fill(true);
      for (const predId of preds) {
        const out: boolean[] | undefined = outStates.get(predId);
        if (out === undefined) {
          continue;
        }
        for (let i: number = 0; i < state.length; i += 1) {
          state[i] = state[i] === true && out[i] === true;
        }
      }
      return state;
    };
    // Round-robin worklist to fixpoint. States only shrink once every
    // predecessor is known, so the iteration is monotone and termi-
    // nates; the round cap guards pathological shapes (on cap: bail to
    // the status-quo empty map — skipping a cancel finalize is always
    // the safe direction).
    const queue: number[] = body.blocks.map((b: BasicBlock): number => b.id);
    const maxRounds: number = body.blocks.length * 8 + 64;
    let rounds: number = 0;
    while (queue.length > 0) {
      rounds += 1;
      if (rounds > maxRounds) {
        return result;
      }
      const blockId: number = queue.shift()!;
      const block: BasicBlock | undefined = blockById.get(blockId);
      if (block === undefined) {
        continue;
      }
      const state: boolean[] = computeIn(blockId);
      for (const instr of block.instructions) {
        transferInstr(state, instr);
      }
      if (!statesEqual(outStates.get(blockId), state)) {
        outStates.set(blockId, [...state]);
        for (const succ of successorsOf(block)) {
          queue.push(succ);
        }
      }
    }
    // Suspend snapshots: `Suspend` is a block terminator, so the state
    // at the suspension point is exactly the block's OUT state.
    let awaitIndex: number = 0;
    for (const block of body.blocks) {
      let blockHasSuspend: boolean = false;
      for (const instr of block.instructions) {
        if (instr.kind === "Suspend") {
          blockHasSuspend = true;
        }
      }
      if (!blockHasSuspend) {
        continue;
      }
      awaitIndex += 1;
      const liveAt: boolean[] | undefined = outStates.get(block.id);
      if (liveAt === undefined) {
        continue;
      }
      const lines: string[] = [];
      // Reverse declaration order mirrors scope-end drop order.
      for (let i: number = body.locals.length - 1; i >= 0; i -= 1) {
        if (!liveAt[i]) {
          continue;
        }
        const local = body.locals[i]!;
        if (local.id === 0 || local.envMapping !== undefined || local.globalDefId !== undefined) {
          continue;
        }
        const localLines: readonly string[] = this.emitCancelFinalizerLinesForLocal(local.id);
        for (const localLine of localLines) {
          lines.push(localLine);
        }
      }
      if (lines.length > 0) {
        result.set(awaitIndex, lines);
      }
    }
    // INIT entry point (state value 0): the constructor-copied
    // parameters are the only definitely-constructed frame fields at
    // the first poll's cancellation check.
    const initLines: string[] = [];
    for (let i: number = body.locals.length - 1; i >= 0; i -= 1) {
      const local = body.locals[i]!;
      if (local.id === 0 || local.id > body.argCount) {
        continue;
      }
      if (local.envMapping !== undefined || local.globalDefId !== undefined) {
        continue;
      }
      const localLines: readonly string[] = this.emitCancelFinalizerLinesForLocal(local.id);
      for (const localLine of localLines) {
        initLines.push(localLine);
      }
    }
    if (initLines.length > 0) {
      result.set(0, initLines);
    }
    return result;
  }

  /**
   * Emit the CANCEL-path finalizer lines for one frame local into a
   * scratch emitter. Mirrors {@link emitDropForType} for the shapes
   * that are safe at a cancellation point: direct `Finalizer::finalize`
   * calls and recursion through plain struct fields. Task-typed locals
   * (an unconsumed abandoned handle would panic in core
   * `Task.finalize`'s linear backstop), enum payloads (dynamic-tag
   * drop), and unions (manual responsibility, Spec §6.7) emit nothing.
   *
   * @param localId - The frame local's id.
   * @returns The emitted C lines (empty when nothing is safe to run).
   */
  private emitCancelFinalizerLinesForLocal(localId: LocalId): readonly string[] {
    const typeId: TypeId | undefined = this.localTypes.get(localId);
    if (typeId === undefined) {
      return [];
    }
    if (this.expr.isTaskTypeId(typeId)) {
      return [];
    }
    const emitter: CEmitter = new CEmitter();
    const emitted: boolean = this.emitCancelDropForType(
      emitter,
      { local: localId, projections: [] },
      typeId,
      0,
    );
    if (!emitted) {
      return [];
    }
    return emitter
      .serialize()
      .split("\n")
      .filter((line: string): boolean => line.length > 0);
  }

  /**
   * CANCEL-path counterpart of {@link emitDropForType}: direct
   * finalizer calls plus struct-field recursion, skipping Task-typed
   * subtrees, enums, and unions (see
   * {@link computeAsyncCancelFinalizerLines} for the rationale).
   *
   * @returns `true` iff at least one finalize call was written.
   */
  private emitCancelDropForType(
    emitter: CEmitter,
    place: Place,
    typeId: TypeId,
    depth: number,
  ): boolean {
    if (depth > 64) {
      return false;
    }
    const repr: TypeRepr = this.interner.resolve(typeId);
    if (repr.kind === "Error" || repr.kind === "Never" || repr.kind === "Void") {
      return false;
    }
    if (repr.kind === "Task" || this.expr.isTaskTypeId(typeId)) {
      return false;
    }
    const nominalDefIdRes: LookupResult<DefId> = this.nominalDefIdOf(repr);
    if (nominalDefIdRes.ok) {
      const entry = this.finalizerMethods.get(nominalDefIdRes.value);
      if (entry !== undefined) {
        let mangled: LookupResult<string> =
          entry.mangled !== null ? ok<string, NotFound>(entry.mangled) : notFound<string>();
        if (!mangled.ok && this.finalizerNameResolver !== null) {
          mangled = this.finalizerNameResolver(entry.methodDefId, typeId);
        }
        if (mangled.ok) {
          emitter.appendLine(`${mangled.value}(&(${this.expr.lowerPlace(place)}));`);
          return true;
        }
        return false;
      }
    }
    if (repr.kind === "Struct") {
      const sig: Signature = this.checker.signatureOf(repr.defId);
      let any: boolean = false;
      for (let i: number = sig.fields.length - 1; i >= 0; i -= 1) {
        const field = sig.fields[i]!;
        const fieldTypeId: TypeId = this.substituteFieldType(field.ty, repr.defId, repr.args, i);
        const fieldPlace: Place = {
          local: place.local,
          projections: [...place.projections, { kind: "Field", index: i }],
        };
        if (this.emitCancelDropForType(emitter, fieldPlace, fieldTypeId, depth + 1)) {
          any = true;
        }
      }
      return any;
    }
    return false;
  }

  /**
   * Lower a MIR body as an async poll function (Master Plan §17.13).
   *
   * Locals live on the frame pointer `_f`. Env-mapped captures already
   * name `_f->_cap_*`. The return slot is `_f->_result`.
   *
   * @param emitter - Poll-function emitter.
   * @param body    - Async MIR body.
   */
  private lowerAsyncPollBody(emitter: CEmitter, body: MirBody): void {
    for (const local of body.locals) {
      this.localTypes.set(local.id, local.type);
      if (local.globalDefId !== undefined) {
        this.globalDefIds.set(local.id, local.globalDefId);
        continue;
      }
      if (local.envMapping !== undefined) {
        this.expr.setEnvMapping(local.id, local.envMapping);
        continue;
      }
      const fieldName: string =
        local.id === 0
          ? "_result"
          : mangleLocalName(local.id, this.localNames.get(local.id) ?? null);
      this.expr.setEnvMapping(local.id, {
        envVarName: "_f",
        fieldName,
        byReference: false,
      });
      const record = this.layout.layoutOf(local.type);
      this.localCTypes.set(local.id, record.cTypeName);
    }
    this.refineErrorTypedLocals(body);
    this.expr.setLocalTypeMap(this.localTypes);
    this.expr.setGlobalDefIdMap(this.globalDefIds);
    this.emitBlocks(emitter, body);
  }

  /**
   * Replace an `async do` placeholder `Assign Const Null` with a
   * constructor call, and register the nested state machine
   * (Master Plan §17.13).
   *
   * @param emitter - Enclosing-function emitter.
   * @param place   - Task local destination.
   * @param site    - Async-block metadata.
   */
  private emitAsyncBlockPlaceholder(
    emitter: CEmitter,
    place: Place,
    site: AsyncBlockSiteMetadata,
  ): void {
    const destExpr: string = this.expr.lowerPlace(place);
    const taskLayout = this.layout.layoutOf(site.taskTypeId);
    const resultLayout = this.layout.layoutOf(site.resultTypeId);
    // Frame `_result` typing (Master Plan §17.9 + §17.14, Spec §12.4):
    // an `async do` block shares the enclosing function's effect
    // context, so when the enclosing function declares `raises E` the
    // block's frame stores a `Result[T, E]` record — matching the poll
    // `Return` wrapping driven by the same signature below. Without
    // this, a raising enclosing function would wrap the block's stored
    // result while the frame field stays the raw payload, producing
    // incompatible-assignment C errors in the block's poll body.
    const enclosingSig: Signature = this.checker.signatureOf(this.defId);
    const frameResultTypeName: string =
      enclosingSig.raises.length > 0
        ? this.layout.registerResultType(
            site.resultTypeId,
            this.interner.intern(enclosingSig.raises[0]!),
          ).cTypeName
        : resultLayout.cTypeName;
    const savedExprState = this.expr.saveExprState();
    const asyncIndex: number =
      this.asyncLowering !== null ? this.asyncLowering.allocAsyncIndex() : site.asyncIndex;
    const collected = collectAsyncSuspendStates(site.bodyMir, asyncIndex);
    const bodyEmitter: CEmitter = new CEmitter();
    // The nested body's own closure / async-block placeholders MUST be
    // visible to its lowering: a nested `async do` (or closure) inside
    // this block emits a placeholder `Assign(taskLocal, Null)` keyed by
    // a local of `site.bodyMir`, and `lowerAssign` replaces it via the
    // site maps built from these arrays. Threading `[]` left the
    // placeholder unreplaced and iced F0903 on the first nested
    // spawn-inside-async shape. The sites are exactly the
    // ones the nested CfgBuilder recorded for this block's body
    // (`nestedClosureSites` / `nestedAsyncBlockSites`), so local ids
    // line up with `site.bodyMir.locals`. The vtable builder is
    // threaded too so existential coercions inside the block register
    // their pairs like the `async fun` poll path does.
    const bodyStmt: CStmtLowering = new CStmtLowering(
      this.interner,
      this.layout,
      this.checker,
      this.defTable,
      { defId: this.defId, signatureType: 0 as unknown as TypeId, body: site.bodyMir },
      this.expr,
      this.panic,
      new Map(),
      this.interner.resolve(site.resultTypeId),
      this.interner,
      this.finalizerMethods,
      this.vtableBuilder,
      this.finalizerNameResolver,
      site.nestedClosureSites,
      this.closureLowering,
      [],
      site.nestedAsyncBlockSites,
      this.asyncLowering,
      true,
      collected.resumeEnumByBlock,
      asyncIndex,
    );
    bodyStmt.lowerBody(bodyEmitter, site.bodyMir);
    // Per-suspend-point CANCEL-path finalizer lines (Spec §12.3): must
    // be computed while `bodyStmt`'s shared expr is still in async-poll
    // mode so place lowering addresses frame fields (`_f->_lN`).
    const cancelFinalizerLines: ReadonlyMap<number, readonly string[]> =
      bodyStmt.computeAsyncCancelFinalizerLines(site.bodyMir);
    this.expr.restoreExprState(savedExprState);
    this.expr.setAsyncPollMode(this.asyncPollMode);
    const pollBodyLines: string[] = bodyEmitter
      .serialize()
      .split("\n")
      .filter((line: string): boolean => line.length > 0);
    const frameFields: AsyncFrameField[] = [];
    // Closure env structs created inside this poll body were allocated
    // on the FRAME (they must survive suspends); merge the requested
    // fields the nested lowering collected before the MIR-local fields.
    for (const extraField of bodyStmt.takeExtraAsyncFrameFields()) {
      frameFields.push(extraField);
    }
    const paramTypeNames: string[] = [];
    const paramCopyLines: string[] = [];
    for (let i: number = 0; i < site.captures.length; i += 1) {
      const cap = site.captures[i]!;
      const capLayout = this.layout.layoutOf(
        cap.byReference
          ? this.interner.intern({ kind: "Ref", inner: cap.typeId, mutable: false })
          : cap.typeId,
      );
      const fieldName: string = `_cap_${sanitizeCaptureIdentForC(cap.name)}`;
      frameFields.push({ cTypeName: capLayout.cTypeName, fieldName });
      paramTypeNames.push(capLayout.cTypeName);
      paramCopyLines.push(`_frame->${fieldName} = _p${i};`);
    }
    for (const local of site.bodyMir.locals) {
      if (local.id === 0 || local.envMapping !== undefined || local.globalDefId !== undefined) {
        continue;
      }
      const locLayout = this.layout.layoutOf(local.type);
      const fieldName: string = mangleLocalName(local.id, null);
      frameFields.push({ cTypeName: locLayout.cTypeName, fieldName });
    }
    const constructName: string = `${mangleAsyncFrameName(asyncIndex)}_construct`;
    if (this.asyncLowering !== null) {
      const vtablePtrRes = this.layout.namedFieldCTypeName(site.taskTypeId, "vtable");
      // §17.25 opaque shells: a capture or local held by value across a
      // `Suspend` may be a user `opaque type` whose complete shell is
      // only emitted into its defining module's TU; this frame needs it
      // in its own TU ahead of the frame struct.
      const preFrameTypedefs: AsyncPreFrameTypedef[] = [];
      const shellSeen: Set<string> = new Set();
      const collectShell = (tid: TypeId): void => {
        const shellRes = this.layout.opaqueShellTypedefFor(tid);
        if (shellRes.ok && !shellSeen.has(shellRes.value.cTypeName)) {
          shellSeen.add(shellRes.value.cTypeName);
          preFrameTypedefs.push(shellRes.value);
        }
      };
      for (const cap of site.captures) {
        collectShell(cap.typeId);
      }
      for (const local of site.bodyMir.locals) {
        collectShell(local.type);
      }
      collectShell(site.resultTypeId);
      const asyncSite: AsyncSite = {
        asyncIndex,
        resultTypeName: frameResultTypeName,
        paramTypeNames,
        paramCopyLines,
        frameFields,
        states: collected.states,
        pollBodyLines,
        deferLines: this.panic.getDeferredStatements(),
        cancelFinalizerLines,
        preFrameTypedefs,
        constructorCName: constructName,
        taskCTypeName: taskLayout.cTypeName,
        vtablePtrCTypeName: vtablePtrRes.ok ? vtablePtrRes.value : "const aster_task_vtable_t*",
      };
      this.asyncLowering.registerAsync(asyncSite);
    }
    const capArgs: string[] = site.captures.map((cap): string => {
      const capPlace: Place = { local: cap.captureLocalId, projections: [] };
      return this.expr.lowerPlace(capPlace);
    });
    const argList: string = capArgs.length > 0 ? capArgs.join(", ") : "";
    emitter.appendLine(`${destExpr} = ${constructName}(${argList});`);
  }

  /**
   * Lower a Call to an `async fun` constructor, or an `await` inside
   * a poll function (Master Plan §17.13).
   *
   * @returns `true` when this Call was fully emitted.
   */
  private tryLowerAsyncCallOrAwait(
    emitter: CEmitter,
    dest: Place,
    destExpr: string,
    calleeDefId: DefId | undefined,
    coercedArgs: readonly string[],
    callExpr: string,
    resultTypeId: TypeId | undefined,
    next: import("../mir/MirNodes").BlockId,
    unwind: import("../mir/MirNodes").BlockId | null,
  ): boolean {
    if (calleeDefId === undefined) {
      return false;
    }
    if (this.defIdHasIntrinsic(calleeDefId, "aster_await_cancellation")) {
      const coroExpr: string = coercedArgs.length > 0 ? coercedArgs[0]! : "NULL";
      const destTypeRes: LookupResult<TypeId> = this.placeTypeId(dest);
      const destCType: string = destTypeRes.ok
        ? this.layout.layoutOf(destTypeRes.value).cTypeName
        : "_aster_core__Task__Void_t";
      emitter.appendLine(
        `${destExpr} = ((${destCType}){ .coro_ptr = (void*)(${coroExpr}), .vtable = (void*)&_aster_cancellation_vtable, .consumed = 0, .is_spawned = 1 });`,
      );
      emitter.appendLine(`goto ${mangleBlockLabel(next)};`);
      return true;
    }
    const awaitDefId: DefId | null = builtinDefIdByName("await");
    if (
      this.asyncPollMode &&
      awaitDefId !== null &&
      calleeDefId === awaitDefId &&
      coercedArgs.length === 1
    ) {
      const taskExpr: string = coercedArgs[0]!;
      const destTypeRes: LookupResult<TypeId> = this.placeTypeId(dest);
      const destCType: string = destTypeRes.ok
        ? this.layout.layoutOf(destTypeRes.value).cTypeName
        : resultTypeId !== undefined
          ? this.layout.layoutOf(resultTypeId).cTypeName
          : "void*";
      emitter.appendLine("{");
      emitter.pushIndent();
      emitter.appendLine("int32_t _pr;");
      emitter.appendLine(`if ((${taskExpr}).is_spawned) {`);
      emitter.pushIndent();
      emitter.appendLine(`_pr = aster_poll_spawned((${taskExpr}).coro_ptr, _waker);`);
      emitter.popIndent();
      emitter.appendLine("} else {");
      emitter.pushIndent();
      emitter.appendLine(
        `_pr = ((const aster_task_vtable_t*)(${taskExpr}).vtable)->poll((${taskExpr}).coro_ptr, _waker);`,
      );
      emitter.popIndent();
      emitter.appendLine("}");
      emitter.appendLine("if (_pr == ASTER_POLL_PENDING) { return ASTER_POLL_PENDING; }");
      // Raising-task await (Master Plan §17.9 + §17.13, Spec §12.4):
      // when this `await` sits inside a `handle` (the MIR `Call` carries
      // the handle's unwind block and the unwind-scrutinee registry maps
      // it to the error local), the awaited task's frame `_result` is a
      // `Result[T, E]` record. Unwrap it: on `._is_err`, copy the error
      // payload into the handle's error local and jump to the unwind
      // block (the error effect is yielded at the `await` site); on the
      // success path extract `._ok` into the destination.
      let raisingHandled = false;
      if (unwind !== null) {
        const unwindKey = `${this.defId}::${unwind}`;
        const errLocalId = this.checker.unwindScrutinees.get(unwindKey);
        if (errLocalId !== undefined) {
          const errTidRes: TypeId | undefined = this.localTypes.get(errLocalId);
          const okTid: TypeId = destTypeRes.ok
            ? destTypeRes.value
            : resultTypeId !== undefined
              ? resultTypeId
              : this.interner.intern({ kind: "Void" });
          if (errTidRes !== undefined) {
            const errTid: TypeId = errTidRes;
            const resultRecord = this.layout.registerResultType(okTid, errTid);
            // Address the error local through `lowerPlace` so the
            // enclosing lowering mode picks the correct storage form:
            // `_f->_lN` frame access inside an async poll body, plain
            // `_lN` stack local in a synchronous function.
            const errLocalPlace: import("../mir/MirNodes").Place = mirPlace(errLocalId as LocalId);
            const errLocalName: string = this.expr.lowerPlace(errLocalPlace);
            emitter.appendLine(
              `${resultRecord.cTypeName} _await_res = *((${resultRecord.cTypeName}*)((const aster_task_vtable_t*)(${taskExpr}).vtable)->get_result((${taskExpr}).coro_ptr));`,
            );
            emitter.beginBlock("if (_await_res._is_err)");
            emitter.appendLine(
              `memcpy(&${errLocalName}, &_await_res._err, sizeof(_await_res._err));`,
            );
            emitter.appendLine(`(${taskExpr}).consumed = 1;`);
            emitter.appendLine(`goto ${mangleBlockLabel(unwind)};`);
            emitter.endBlock();
            const okLayout = this.layout.layoutOf(okTid);
            const isOkVoidOrZst: boolean = okLayout.repr.kind === "Void" || okLayout.isZst;
            if (!isOkVoidOrZst) {
              emitter.appendLine(`${destExpr} = _await_res._ok;`);
            }
            emitter.appendLine(`(${taskExpr}).consumed = 1;`);
            emitter.appendLine(`goto ${mangleBlockLabel(next)};`);
            raisingHandled = true;
          }
        }
      }
      if (!raisingHandled) {
        if (
          destCType !== "void" &&
          destCType !== "aster_Void_ret_t" &&
          destCType !== "aster_void_t"
        ) {
          emitter.appendLine(
            `${destExpr} = *((${destCType}*)((const aster_task_vtable_t*)(${taskExpr}).vtable)->get_result((${taskExpr}).coro_ptr));`,
          );
        }
        emitter.appendLine(`(${taskExpr}).consumed = 1;`);
      }
      emitter.popIndent();
      emitter.appendLine("}");
      emitter.appendLine(`goto ${mangleBlockLabel(next)};`);
      return true;
    }
    // Synchronous-context `handle await` (Master Plan §17.9 + §17.13,
    // Spec §12.4): in a non-poll function the awaited raising task's
    // frame `_result` is still a `Result[T, E]` record, and the blocking
    // expression form (`*(T*)_aster_await_task(...)`) would reinterpret
    // the record's bytes as `T` — the discriminant reads the `_is_err`
    // byte, the payload reads the record's union start, and a raised
    // error silently becomes a success value of whichever arm matches
    // byte 0 (wrong data / lost error). When the call's unwind block is
    // registered in the unwind-scrutinee registry, emit the blocking
    // poll loop plus the same record unwrap the poll-mode branch uses:
    // on `._is_err` copy the error into the handle's error local and
    // jump to the unwind block; on success extract `._ok` into the
    // destination. Non-raising synchronous awaits keep the expression
    // form (the frame stores the raw payload — no record to unwrap).
    if (
      !this.asyncPollMode &&
      awaitDefId !== null &&
      calleeDefId === awaitDefId &&
      coercedArgs.length === 1 &&
      unwind !== null
    ) {
      const unwindKey = `${this.defId}::${unwind}`;
      const errLocalId = this.checker.unwindScrutinees.get(unwindKey);
      const errTid: TypeId | undefined =
        errLocalId !== undefined ? this.localTypes.get(errLocalId) : undefined;
      if (errTid !== undefined) {
        const taskExpr: string = coercedArgs[0]!;
        const destTypeRes: LookupResult<TypeId> = this.placeTypeId(dest);
        const okTid: TypeId = destTypeRes.ok
          ? destTypeRes.value
          : resultTypeId !== undefined
            ? resultTypeId
            : this.interner.intern({ kind: "Void" });
        const resultRecord = this.layout.registerResultType(okTid, errTid);
        emitter.appendLine("{");
        emitter.pushIndent();
        emitter.appendLine("aster_waker_t _waker;");
        emitter.appendLine("memset(&_waker, 0, sizeof(_waker));");
        emitter.appendLine("int32_t _pr;");
        emitter.beginBlock("for (;;)");
        emitter.appendLine(`if ((${taskExpr}).is_spawned) {`);
        emitter.pushIndent();
        emitter.appendLine(`_pr = aster_poll_spawned((${taskExpr}).coro_ptr, _waker);`);
        emitter.popIndent();
        emitter.appendLine("} else {");
        emitter.pushIndent();
        emitter.appendLine(
          `_pr = ((const aster_task_vtable_t*)(${taskExpr}).vtable)->poll((${taskExpr}).coro_ptr, _waker);`,
        );
        emitter.popIndent();
        emitter.appendLine("}");
        emitter.appendLine("if (_pr != ASTER_POLL_PENDING) { break; }");
        emitter.appendLine("aster_thread_yield();");
        emitter.endBlock();
        emitter.appendLine(
          `${resultRecord.cTypeName} _await_res = *((${resultRecord.cTypeName}*)((const aster_task_vtable_t*)(${taskExpr}).vtable)->get_result((${taskExpr}).coro_ptr));`,
        );
        const syncErrLocalPlace: import("../mir/MirNodes").Place = mirPlace(errLocalId as LocalId);
        const syncErrLocalName: string = this.expr.lowerPlace(syncErrLocalPlace);
        emitter.beginBlock("if (_await_res._is_err)");
        emitter.appendLine(
          `memcpy(&${syncErrLocalName}, &_await_res._err, sizeof(_await_res._err));`,
        );
        emitter.appendLine(`(${taskExpr}).consumed = 1;`);
        emitter.appendLine(`goto ${mangleBlockLabel(unwind)};`);
        emitter.endBlock();
        const okLayout = this.layout.layoutOf(okTid);
        const isOkVoidOrZst: boolean = okLayout.repr.kind === "Void" || okLayout.isZst;
        if (!isOkVoidOrZst) {
          emitter.appendLine(`${destExpr} = _await_res._ok;`);
        }
        emitter.appendLine(`(${taskExpr}).consumed = 1;`);
        emitter.popIndent();
        emitter.appendLine("}");
        emitter.appendLine(`goto ${mangleBlockLabel(next)};`);
        return true;
      }
    }
    if (!this.checker.isAsyncFunction(calleeDefId)) {
      return false;
    }
    const destTypeRes: LookupResult<TypeId> = this.placeTypeId(dest);
    const destIsTask: boolean = destTypeRes.ok && this.expr.isTaskTypeId(destTypeRes.value);
    if (destIsTask || this.asyncPollMode) {
      emitter.appendLine(`${destExpr} = ${callExpr};`);
      emitter.appendLine(`goto ${mangleBlockLabel(next)};`);
      return true;
    }
    const payloadCType: string = destTypeRes.ok
      ? this.layout.layoutOf(destTypeRes.value).cTypeName
      : "void*";
    const payloadTid: TypeId = destTypeRes.ok
      ? destTypeRes.value
      : this.interner.intern({ kind: "Void" });
    const taskTid: TypeId = this.interner.intern({ kind: "Task", result: payloadTid });
    const taskCType: string = this.layout.layoutOf(taskTid).cTypeName;
    emitter.appendLine("{");
    emitter.pushIndent();
    emitter.appendLine(`${taskCType} _async_ctor = ${callExpr};`);
    if (payloadCType === "void" || payloadCType === "aster_Void_ret_t") {
      emitter.appendLine(
        "(void)_aster_await_task(_async_ctor.coro_ptr, (void*)_async_ctor.vtable, (int)_async_ctor.is_spawned);",
      );
    } else {
      emitter.appendLine(
        `${destExpr} = *((${payloadCType}*)_aster_await_task(_async_ctor.coro_ptr, (void*)_async_ctor.vtable, (int)_async_ctor.is_spawned));`,
      );
    }
    emitter.appendLine("_async_ctor.consumed = 1;");
    emitter.popIndent();
    emitter.appendLine("}");
    emitter.appendLine(`goto ${mangleBlockLabel(next)};`);
    return true;
  }

  /**
   * Lower the closure body MirBody to C statement lines.
   *
   * This is a thin wrapper around {@link lowerBody} that uses the
   * given emitter (which is expected to already have indentation
   * pushed for the exec function's body). The body MirBody is the
   * one stored in {@link ClosureSiteMetadata.bodyMir} — it has its
   * own locals (including env-mapped capture locals) and blocks.
   *
   * @param emitter - The C emitter to write to.
   * @param body    - The closure body's MirBody.
   */
  private lowerClosureBody(emitter: CEmitter, body: MirBody): void {
    // The body locals' envMapping fields are propagated to
    // CExprLowering via setEnvMapping (below), and the localTypes
    // map is shared via setLocalTypeMap in lowerClosureBodyInternal.
    // The CStmtLowering local declaration loop skips env-mapped locals.
    for (const local of body.locals) {
      this.localTypes.set(local.id, local.type);
      if (local.envMapping !== undefined) {
        // Register the env-mapping so CExprLowering.lowerPlace can
        // emit `_c->_cap_<name>` for Place references to this local.
        this.expr.setEnvMapping(local.id, local.envMapping);
      } else {
        // Drop any stale mapping for the same numeric local id left by
        // an enclosing nested-body lowering (e.g. an async poll body
        // maps every local to `_f->_lN`; a closure body lowered inside
        // it reuses the same ids for plain stack locals). Without this
        // the closure's exec function references an undeclared `_f`
        // (observed: `_closure_0_call` used `_f->_l3`).
        this.expr.clearEnvMapping(local.id);
      }
    }
    // Reuse the standard lowerBody path. We pass a fresh emitter
    // context (the closure body's locals + blocks) so the recursive
    // lowering produces the body lines as expected.
    //
    // We deliberately skip emitting local declarations for env-mapped
    // locals — they don't have C storage; their Place references
    // lower to `_c->_cap_<name>` via envMapping.
    //
    // The closure body's locals[0] is the return slot (typed Void or
    // the closure's declared return type). The parameters are locals
    // 1..argCount.
    this.lowerClosureBodyInternal(emitter, body);
  }

  /**
   * Internal helper for {@link lowerClosureBody} that reuses the
   * standard {@link lowerBody} path. The env-mapped locals are
   * skipped by the `local.envMapping !== undefined` check in the
   * local declaration loop. The block labels use the standard `bb`
   * prefix since the exec function is a separate C function (its
   * labels don't collide with the enclosing function's labels).
   *
   * @param emitter - The C emitter.
   * @param body    - The closure body's MirBody.
   */
  private lowerClosureBodyInternal(emitter: CEmitter, body: MirBody): void {
    // Set up localTypes for all locals (including env-mapped ones) so
    // the expression lowering can recover concrete types for BinOp/
    // UnaryOp operands whose declared type is Error.
    for (const local of body.locals) {
      this.localTypes.set(local.id, local.type);
    }
    // Share the closure body's localTypes with the shared CExprLowering
    // so operandTypeIdStrict() can resolve concrete types for env-mapped
    // locals and parameter locals. Without this, the argument coercion
    // logic in lowerCallInstr sees null operand types and may emit zero
    // values instead of the correct env-field expressions (e.g. flags
    // capture in std.File.open closure).
    this.expr.setLocalTypeMap(this.localTypes);
    // Emit local declarations (including parameter locals), then
    // parameter assignments, then the body instructions. We enable
    // closureBodyMode so lowerBody skips declarations and the
    // enclosing-function signature-based parameter assignment.
    this.closureBodyMode = true;
    const readLocals: Set<number> = this.collectReadLocalIds(body);
    // Closure bodies use the same inlining /
    // switch-folding analyses; their temps must count as unread here.
    this.branchCondInline = this.computeBranchCondInlineSites(body);
    const closureSwitchAnalysis: ReturnType<typeof this.computeMatchSwitchChains> =
      this.computeMatchSwitchChains(body);
    this.matchSwitchPlans = closureSwitchAnalysis.plans;
    this.matchSwitchConsumedBlocks = closureSwitchAnalysis.consumed;
    for (const inlineId of this.branchCondInline.keys()) {
      readLocals.delete(inlineId);
    }
    for (const excludedId of closureSwitchAnalysis.excludedLocals) {
      readLocals.delete(excludedId);
    }
    const assignedLocals: Set<number> = this.collectAssignedLocalIds(body);
    // Same C11 7.13.2.1p3 volatile discipline as the top-level body
    // (closure bodies carry the §17.9 frame too — see lowerBody's
    // closure branch). The defer sites must be registered before the
    // declarations are emitted so the volatile set can name the
    // deferred statements' operand locals, and the local C-type map
    // must be populated before that registration (the throwaway-emitter
    // defer lowering consults it for its casts).
    for (const cl of body.locals) {
      if (cl.globalDefId !== undefined) {
        continue;
      }
      if (cl.envMapping !== undefined) {
        continue;
      }
      const preTypeId: TypeId | undefined = this.localTypes.get(cl.id);
      const preEffective: TypeId = preTypeId ?? cl.type;
      this.localCTypes.set(cl.id, this.layout.layoutOf(preEffective).cTypeName);
    }
    this.preRegisterDeferSites(body);
    const unwindVolatileLocals: Set<number> = this.computeUnwindVolatileLocalIds(body);
    for (const local of body.locals) {
      const localIdNum: number = local.id;
      if (local.globalDefId !== undefined) continue;
      if (local.envMapping !== undefined) continue;
      const localName: string = mangleLocalName(
        localIdNum,
        this.localNames.get(localIdNum) ?? null,
      );
      const refinedType: TypeId | undefined = this.localTypes.get(local.id);
      const effectiveType: TypeId = refinedType ?? local.type;
      const record = this.layout.layoutOf(effectiveType);
      this.localCTypes.set(localIdNum, record.cTypeName);
      // Skip declaring unread ZST / Void locals (avoids
      // `-Wunused-but-set-variable` under `-Wall -Wextra`). Locals
      // that are still read (e.g. returned ZST structs) must keep
      // a decl so the C return statement is well-formed.
      let cTypeName: string = record.cTypeName;
      let isZstDecl: boolean = record.isZst;
      if (cTypeName === "void") {
        cTypeName = "aster_void_t";
        isZstDecl = true;
      }
      if (isZstDecl && !readLocals.has(localIdNum)) {
        continue;
      }
      const zstMarker: string = isZstDecl ? " /* ZST */" : "";
      const isAssignedBeforeRead: boolean = assignedLocals.has(localIdNum);
      // §17.9 defer completion-flag locals: true semantic
      // zero-initialization point (see the main body's decl loop).
      const isDeferFlagLocal: boolean = this.deferFlagLocalIds(body).has(localIdNum);
      const initSuffix: string = isZstDecl
        ? " = {}"
        : isDeferFlagLocal || !isAssignedBeforeRead
          ? " = {0}"
          : "";
      const unusedAttr: string = readLocals.has(localIdNum) ? "" : " ASTER_UNUSED";
      // `volatile` is emitted as a SUFFIX qualifier on the C type so it
      // qualifies the DECLARED object for every C type shape: for a
      // pointer-typed local `uint8_t* volatile _lN` (volatile pointer
      // object — `volatile uint8_t*` would instead qualify the pointee).
      const volatileSuffix: string = unwindVolatileLocals.has(localIdNum) ? " volatile" : "";
      emitter.appendLine(
        `${cTypeName}${volatileSuffix} ${localName}${unusedAttr}${initSuffix};${zstMarker}`,
      );
    }
    // Emit parameter assignments from _argN to parameter locals.
    for (let i = 1; i <= body.argCount; i += 1) {
      const local = body.locals[i];
      if (local !== undefined) {
        const localName = mangleLocalName(local.id, this.localNames.get(local.id) ?? null);
        emitter.appendLine(`${localName} = _arg${i - 1};`);
      }
    }
    this.lowerBody(emitter, body);
    this.closureBodyMode = false;
  }

  /**
   * Scalar `aster_*` typedefs from {@link RuntimeHeaders} / Master Plan
   * §17.1. These are C integer/float aliases, not structs, so a prefix
   * match on `aster_` must not treat them as composites.
   */
  private static readonly SCALAR_ASTER_TYPEDEFS: ReadonlySet<string> = new Set<string>([
    "aster_Bool_t",
    "aster_I8_t",
    "aster_I16_t",
    "aster_I32_t",
    "aster_I64_t",
    "aster_U8_t",
    "aster_U16_t",
    "aster_U32_t",
    "aster_U64_t",
    "aster_Isize_t",
    "aster_Usize_t",
    "aster_F32_t",
    "aster_F64_t",
    "aster_Char_t",
    "aster_Nat_t",
    "aster_Byte_t",
    "aster_Void_ret_t",
  ]);

  /**
   * Determine whether a C type name represents a compiler-
   * generated composite (struct/enum/union typedef), even if the
   * TypeRepr is `Opaque` (which {@link isCompositeType} does NOT
   * cover). This catches external-module types whose layout
   * falls through to the opaque byte-array typedef.
   *
   * Primitive aliases (`aster_Bool_t`, …) are excluded: they are
   * `uint8_t` / `intN_t` typedefs, and assigning `0` (Bool false) is
   * well-defined C.
   */
  private isCompilerCompositeType(cTypeName: string): boolean {
    if (CStmtLowering.SCALAR_ASTER_TYPEDEFS.has(cTypeName)) {
      return false;
    }
    return (
      (cTypeName.startsWith("_aster_") || cTypeName.startsWith("aster_")) &&
      !cTypeName.includes("*")
    );
  }

  /**
   * Attempt the const use-site materialization rewrite.
   *
   * When `place` is a bare local whose unique writer is a scalar
   * top-level `const` item materialization (per
   * {@link computeConstItemMaterializations}), an **immutable** borrow
   * of it can address the const item's own C definition directly:
   *
   * ```text
   * _l11 = ((size_t)(_aster_pkg__T)); _l12 = &_l11;   // before
   * _l12 = ((size_t*)(void*)&(_aster_pkg__T));        // after
   * ```
   *
   * The `(void*)` intermediate suppresses the const-qualifier discard
   * (`_aster_pkg__T` is `static const`) — the same idiom the string
   * literal span lowering uses. Reads through the pointer observe the
   * identical value; writes through it are unrepresentable (the borrow
   * checker rejects mutable borrows of `const` items). Since FIX-82,
   * MirCleanup's const-item materialization retargeting pass rewrites
   * qualifying borrows to synthesized global-alias locals *before*
   * cleanup's dead-local elimination, so the materialized copy is
   * typically already gone by the time lowering runs; this path
   * remains as the lowering mechanism for those aliases (and as a
   * fallback for any candidate pattern the MIR pass conservatively
   * skips).
   *
   * @param emitter  - The C emitter to write to.
   * @param dest     - The borrow/Ref destination place.
   * @param destExpr - The lowered destination expression.
   * @param place    - The borrowed place (must be a bare local).
   * @returns `true` when the rewrite was emitted.
   */
  private tryEmitConstItemAddress(
    emitter: CEmitter,
    dest: Place,
    destExpr: string,
    place: Place,
  ): boolean {
    if (place.projections.length !== 0) {
      return false;
    }
    const constDefId: DefId | undefined = this.constItemMaterials.get(place.local);
    if (constDefId === undefined) {
      return false;
    }
    const symbolRes: LookupResult<string> = this.expr.globalItemSymbolName(constDefId);
    if (!symbolRes.ok) {
      return false;
    }
    const symbol: string = symbolRes.value;
    const destTypeRes: LookupResult<TypeId> = this.placeTypeId(dest);
    if (!destTypeRes.ok) {
      return false;
    }
    const destCTypeName: string = this.layout.layoutOf(destTypeRes.value).cTypeName;
    if (!destCTypeName.endsWith("*")) {
      return false;
    }
    emitter.appendLine(
      `${destExpr} = ((${destCTypeName})(void*)&(${symbol})); /* Shared (const materialization elided) */`,
    );
    return true;
  }

  /**
   * Lower a `Borrow` instruction.
   */
  private lowerBorrow(
    emitter: CEmitter,
    dest: Place,
    place: Place,
    mode: "Shared" | "Unique",
  ): void {
    const destExpr: string = this.expr.lowerPlace(dest);
    // A shared borrow of a const-item materialization
    // local addresses the const item's own C definition directly.
    if (mode === "Shared" && this.tryEmitConstItemAddress(emitter, dest, destExpr, place)) {
      return;
    }
    const placeExpr: string = this.expr.lowerPlace(place);
    // Detect the case where the borrowed place's expression is not
    // an lvalue (e.g. `&0` where `0` is a literal constant emitted
    // by the CfgBuilder for unresolved field accesses on pointers).
    // gcc rejects `&0` with `lvalue required as unary '&' operand`.
    // That is `fatal` `F0903`: the MIR asked for a borrow of a
    // non-place.
    const isNonLvalue: boolean =
      placeExpr === "0" ||
      placeExpr === "NULL" ||
      /^-?\d+$/.test(placeExpr) ||
      placeExpr.includes("NULL");
    if (isNonLvalue) {
      this.expr.reportIce("F0903", `Borrow of non-lvalue place (${mode}): ${placeExpr}`);
      return;
    }
    emitter.appendLine(`${destExpr} = &${placeExpr}; /* ${mode} */`);
  }

  /**
   * Attempt to lower a Move/Copy of a non-Sum source into a Sum
   * destination via tag-stamped compound literal (Spec §6.4).
   *
   * When the source local's type is a concrete arm of the destination
   * Sum, a full-size `memcpy` would over-read the smaller source.
   * Instead, emit `{ ._tag = N, ._data._arm_N = src }`.
   *
   * @returns `true` when injection was emitted.
   */
  private tryCopyMoveSumInjection(
    emitter: CEmitter,
    destExpr: string,
    destType: TypeId,
    destCTypeName: string,
    srcExpr: string,
    srcPlace: Place,
    mode: "move" | "copy",
  ): boolean {
    const destRepr: TypeRepr = this.interner.resolve(destType);
    if (destRepr.kind !== "Sum") {
      return false;
    }
    const srcTypeRes: LookupResult<TypeId> = this.placeTypeId(srcPlace);
    if (!srcTypeRes.ok) {
      return false;
    }
    const srcType: TypeId = srcTypeRes.value;
    if ((srcType as number) === (destType as number)) {
      return false;
    }
    const srcRepr: TypeRepr = this.interner.resolve(srcType);
    if (srcRepr.kind === "Sum") {
      return false;
    }
    const armIndex: number = findSumArmIndexForInjectionShared(
      this.interner,
      destRepr.arms,
      srcType,
    );
    if (armIndex < 0) {
      return false;
    }
    const armLayout = this.layout.layoutOf(destRepr.arms[armIndex]!);
    if (armLayout.isZst) {
      emitter.appendLine(
        `${destExpr} = ((${destCTypeName}){ ._tag = ${armIndex} }); /* ${mode} sum-inj */`,
      );
      return true;
    }
    emitter.appendLine(
      `${destExpr} = ((${destCTypeName}){ ._tag = ${armIndex}, ._data._arm_${armIndex} = ${srcExpr} }); /* ${mode} sum-inj */`,
    );
    return true;
  }

  /**
   * Lower a `Move` instruction.
   *
   * Inserts an explicit cast to handle type narrowing during moves.
   */
  private lowerMove(emitter: CEmitter, dest: Place, src: Place): void {
    const destExpr: string = this.expr.lowerPlace(dest);
    const srcExpr: string = this.expr.lowerPlace(src);
    const destTypeRes: LookupResult<TypeId> = this.placeTypeId(dest);
    if (destTypeRes.ok) {
      const destType: TypeId = destTypeRes.value;
      const destRecord = this.layout.layoutOf(destType);
      if (destRecord.isZst) {
        emitter.appendComment(`ZST move: ${destExpr} = ${srcExpr}`);
        return;
      }
      if (
        this.tryCopyMoveSumInjection(
          emitter,
          destExpr,
          destType,
          destRecord.cTypeName,
          srcExpr,
          src,
          "move",
        )
      ) {
        return;
      }
      // Master Plan §17.8: existential slice assignment
      // before the full-size memcpy below — a straight sizeof(dest)
      // copy from a larger superset existential prefix-copies vtable
      // slots, silently installing wrong vtables for non-prefix
      // interface subsets.
      const moveSrcTypeRes: LookupResult<TypeId> = this.placeTypeId(src);
      if (moveSrcTypeRes.ok) {
        const moveExistSlice: LookupResult<boolean> = this.tryAssignExistentialSlice(
          emitter,
          destExpr,
          destType,
          moveSrcTypeRes.value,
          srcExpr,
        );
        if (moveExistSlice.ok) {
          return;
        }
        const moveExistCoerce: LookupResult<boolean> = this.tryAssignExistentialCoercion(
          emitter,
          destExpr,
          destType,
          moveSrcTypeRes.value,
          srcExpr,
        );
        if (moveExistCoerce.ok) {
          return;
        }
      }
      const isMoveComposite: boolean =
        destRecord.requiresTypedef ||
        destRecord.cTypeName.startsWith("_aster_") ||
        destRecord.cTypeName.startsWith("aster_");
      if (isMoveComposite && !destRecord.cTypeName.includes("*")) {
        emitter.appendLine(
          `memcpy(&${destExpr}, &${srcExpr}, sizeof(${destRecord.cTypeName})); /* move */`,
        );
      } else {
        emitter.appendLine(`${destExpr} = ((${destRecord.cTypeName})(${srcExpr})); /* move */`);
      }
      const srcTypeRes: LookupResult<TypeId> = this.placeTypeId(src);
      const isTask: boolean =
        this.expr.isTaskTypeId(destType) ||
        (srcTypeRes.ok && this.expr.isTaskTypeId(srcTypeRes.value));
      if (isTask) {
        emitter.appendLine(`${srcExpr}.consumed = 1;`);
        emitter.appendLine(`${srcExpr}.coro_ptr = NULL;`);
      }
    } else {
      emitter.appendLine(`${destExpr} = ${srcExpr}; /* move */`);
    }
  }

  /**
   * Lower a `Copy` instruction.
   *
   * Inserts an explicit cast to handle type narrowing during copies.
   */
  private lowerCopy(emitter: CEmitter, dest: Place, src: Place): void {
    const destExpr: string = this.expr.lowerPlace(dest);
    const srcExpr: string = this.expr.lowerPlace(src);
    const destTypeRes: LookupResult<TypeId> = this.placeTypeId(dest);
    if (destTypeRes.ok) {
      const destType: TypeId = destTypeRes.value;
      const destRecord = this.layout.layoutOf(destType);
      if (destRecord.isZst) {
        emitter.appendComment(`ZST copy: ${destExpr} = ${srcExpr}`);
        return;
      }
      if (
        this.tryCopyMoveSumInjection(
          emitter,
          destExpr,
          destType,
          destRecord.cTypeName,
          srcExpr,
          src,
          "copy",
        )
      ) {
        return;
      }
      // Master Plan §17.8: existential slice assignment
      // before the full-size memcpy below — same wrong-vtable hazard
      // as the Move path.
      const copySrcTypeRes: LookupResult<TypeId> = this.placeTypeId(src);
      if (copySrcTypeRes.ok) {
        const copyExistSlice: LookupResult<boolean> = this.tryAssignExistentialSlice(
          emitter,
          destExpr,
          destType,
          copySrcTypeRes.value,
          srcExpr,
        );
        if (copyExistSlice.ok) {
          return;
        }
        const copyExistCoerce: LookupResult<boolean> = this.tryAssignExistentialCoercion(
          emitter,
          destExpr,
          destType,
          copySrcTypeRes.value,
          srcExpr,
        );
        if (copyExistCoerce.ok) {
          return;
        }
        const srcRecord = this.layout.layoutOf(copySrcTypeRes.value);
        const destRepr: TypeRepr = this.interner.resolve(destType);
        if (
          (destRepr.kind === "Ref" || destRepr.kind === "Ptr") &&
          srcRecord.requiresTypedef &&
          !srcRecord.cTypeName.includes("*")
        ) {
          // Rebinding a `mut` place (`v = v[lo..hi]`) stores the new
          // value through the reference. Casting the value to the
          // pointer type is not C.
          emitter.appendLine(`*${destExpr} = ${srcExpr}; /* copy through */`);
          return;
        }
      }
      const isCopyComposite: boolean =
        destRecord.requiresTypedef ||
        destRecord.cTypeName.startsWith("_aster_") ||
        destRecord.cTypeName.startsWith("aster_");
      if (isCopyComposite && !destRecord.cTypeName.includes("*")) {
        emitter.appendLine(
          `memcpy(&${destExpr}, &${srcExpr}, sizeof(${destRecord.cTypeName})); /* copy */`,
        );
      } else {
        emitter.appendLine(`${destExpr} = ((${destRecord.cTypeName})(${srcExpr})); /* copy */`);
      }
    } else {
      emitter.appendLine(`${destExpr} = ${srcExpr}; /* copy */`);
    }
  }

  /**
   * Lower a `Call` instruction.
   *
   * Per §17.20, the callee may be intercepted via the
   * {@link IntrinsicRegistry}. The expression lowering handles the
   * interception; the statement lowering just emits the assignment
   * (with a type-aware cast to the destination's type).
   *
   * Argument coercion: C types that do not match after analysis are
   * `fatal` `F0903` (Master Plan §17), not a silent zero/NULL. Pointer
   * ← composite still takes the address of a materialised temporary
   * (existential coercion, §17.8).
   */
  private lowerCallInstr(
    emitter: CEmitter,
    dest: Place,
    func: Operand,
    args: readonly Operand[],
    next: BlockId,
    unwind: BlockId | null,
  ): void {
    const destExpr: string = this.expr.lowerPlace(dest);
    const calleeDefIdRes: LookupResult<DefId> = this.extractCalleeDefId(func);
    const calleeDefId: DefId | undefined = calleeDefIdRes.ok ? calleeDefIdRes.value : undefined;
    // Per Master Plan §17: collect temporary declarations
    // for compound literal arguments that are passed by pointer. A C
    // compound literal has automatic storage duration only until the
    // end of the full-expression. Passing its address into a callee
    // that stores the pointer (even transiently) is undefined behaviour.
    // Materialise such compound literals into named locals with proper
    // block lifetime before taking their address.
    const compoundLiteralTemps: string[] = [];
    // Coerce arguments to match the callee's parameter types. When
    // the argument's type doesn't match the parameter's type, emit a
    // zero value of the parameter's type instead of the raw argument
    // expression.
    const argExprs: string[] = args.map((a: Operand, idx: number) => {
      const argExpr: string = this.expr.lowerOperand(a);
      // Prescan (discovery) mode skips the emission-only
      // argument-coercion machinery — see the prescanMode field doc. The
      // operand lowering above is what the prescan needs (literal
      // interning / callee discovery / demand mono).
      if (this.prescanMode) {
        return argExpr;
      }
      // Indirect / unresolved callees have no signature to coerce
      // against — pass the raw argument expression through.
      if (calleeDefId === undefined) {
        return argExpr;
      }
      const sig: Signature = this.checker.signatureOf(calleeDefId);
      if (idx >= sig.params.length) {
        return argExpr;
      }
      // Interface-method vtable dispatch (Master Plan §17.8): the
      // receiver is an `any Interface` fat pointer (or pointer to one).
      // Do NOT coerce it against the method's `Self` parameter type —
      // `Self` resolves to an opaque/interface typedef that is not the
      // existential layout, and casting through it would produce a
      // wrong C type (e.g. `_aster_Self__Self_t*`) before `->_vtable`.
      if (idx === 0 && this.expr.isInterfaceMethodCallee(calleeDefId)) {
        return argExpr;
      }
      const paramRepr: TypeRepr = sig.params[idx]!.ty;
      // Master Plan §17.8: concrete → `any Interface` fat-pointer
      // coercion. Must run before the generic composite/pointer
      // mismatch fallbacks, which would otherwise emit NULL / `{0}`
      // and silently drop the witness.
      const argTypeIdForExistentialRes: LookupResult<TypeId> = this.expr.operandTypeIdStrict(a);
      if (argTypeIdForExistentialRes.ok) {
        const argTypeIdForExistential: TypeId = argTypeIdForExistentialRes.value;
        const existentialCoerced: LookupResult<string> = this.coerceToExistential(
          emitter,
          argExpr,
          argTypeIdForExistential,
          paramRepr,
        );
        if (existentialCoerced.ok) {
          return existentialCoerced.value;
        }
      }
      // String/byte-string literal → Span[U8] coercion. Per Spec §3
      // (Literals): string literals are UTF-8 encoded and byte strings are
      // raw byte sequences; both have type `Text` / `Bytes` (Spec §4.1),
      // which is layout-compatible with `Span[U8]`. When the parameter
      // expects a `Span[U8]` (or `Text`/`Bytes`, which lower to the same C
      // type `aster_span_uint8_t_t`), construct a proper span literal
      // `{ .data_ptr = (uint8_t*)_str_literal_X, .len = N }` rather
      // than passing the raw pointer (which would fail to compile
      // because the parameter expects a struct, not a pointer) or
      // zero-initializing (which would silently drop the literal).
      //
      // Literal pools are `static const char[]` holding the literal's
      // exact bytes (byte-string pools are escaped via
      // `escapeCStringBytes`, so bytes ≥ 0x80 round-trip byte-exactly).
      // The span's `data_ptr` is `uint8_t*` (non-const). Casting
      // `const char*` → `uint8_t*` would discard the const qualifier
      // (GCC -Wdiscarded-qualifiers). Cast through `(void*)` first to
      // avoid the warning: `(uint8_t*)(void*)_str_literal_X`. The
      // void* intermediate suppresses the const-discard warning while
      // preserving the pointer value.
      if (
        a.kind === "Const" &&
        paramRepr.kind === "Span" &&
        (a.value.kind === "Str" || a.value.kind === "Bytes")
      ) {
        const spanLayout = this.layout.layoutOf(this.interner.intern(paramRepr));
        const litPtr: string =
          a.value.kind === "Str"
            ? this.expr.emitStringLiteral(a.value.value)
            : this.expr.emitBytesLiteral(a.value.value);
        // The span length is the literal's BYTE count — the count stored in
        // the pooled `.rodata` array. For `Str` that is the UTF-8 byte
        // length (not the UTF-16 code-unit count, which diverges for
        // non-ASCII); for `Bytes` it is the raw byte-sequence length.
        const litLen: number =
          a.value.kind === "Str" ? utf8ByteLength(a.value.value) : a.value.value.length;
        return `((${spanLayout.cTypeName}){ .data_ptr = (uint8_t*)(void*)${litPtr}, .len = (size_t)${litLen} })`;
      }
      // Generic type parameters (TypeVar) — including `mut T` / `ref T`
      // which layout as `void**` — reflect the UNINSTANTIATED signature.
      // Monomorphized callees declare `_arg` with the concrete specialized
      // type; coercing against the TypeVar layout would emit `((void**)(…))`
      // and break the call (Master Plan §15.4 / §16).
      //
      // Additionally, for a monomorphized generic function like
      // `with_c_path[I32]`, the calleeDefId points to the GENERIC
      // definition. `signatureOf()` returns the UNMONOMORPHIZED
      // signature where `R` is still a TypeVar. For `ref Fn(... R)`,
      // unwrapping the Ref yields `Fn(...)` (kind "Fn"), not TypeVar,
      // so the old innermost-only guard was insufficient. We must
      // recursively check for TypeVars ANYWHERE in the type tree.
      if (
        this.typeReprContainsTypeVar(paramRepr) ||
        this.layout.isUnsubstitutedHole(this.interner.intern(paramRepr))
      ) {
        // Master Plan §17.7: a generic `ref` / `mut` parameter is a
        // pointer in the monomorphized callee. A by-value argument is
        // passed by address; an argument that is already a reference
        // is passed through.
        if (paramRepr.kind === "Ref" || paramRepr.kind === "Ptr") {
          // The generic signature still says `ref`/`mut`, so the
          // monomorphized callee takes a pointer. A by-value argument
          // (a closure struct, a subslice temporary) needs `&`. An
          // argument that is already a reference is passed through;
          // `&` on it is a double pointer.
          const argTypeRes: LookupResult<TypeId> = this.expr.operandTypeIdStrict(a);
          if (argTypeRes.ok) {
            const argRepr: TypeRepr = this.interner.resolve(argTypeRes.value);
            if (argRepr.kind === "Ref" || argRepr.kind === "Ptr") {
              return argExpr;
            }
          }
          return `&(${argExpr})`;
        }
        return argExpr;
      }
      const paramTypeId: TypeId = this.interner.intern(paramRepr);
      const paramLayout = this.layout.layoutOf(paramTypeId);
      // Determine the argument's type. When the operand's type is not
      // statically resolvable (e.g. some forms of string-literal or
      // cast operands), we cannot directly compare C type names. As a
      // defensive fallback, we examine the parameter's category: if the
      // parameter expects a composite (struct/enum/union) value but the
      // argument expression is a scalar C expression (pointer, integer,
      // etc.), the call would fail to compile. In that case we coerce
      // to a zero value of the parameter's type, preserving compilability
      // at the cost of the runtime value. The proper fix is in Phase 7/8
      // to propagate the correct argument types so the operand's TypeId
      // is always available here.
      const argTypeIdStrictRes: LookupResult<TypeId> = this.expr.operandTypeIdStrict(a);
      // Use BOTH the TypeRepr kind AND the C type name to detect
      // pointer-ness. Generic type parameters (TypeVar) and `Any`
      // lower to `void*` in C even though their TypeRepr.kind is
      // neither `Ref` nor `Ptr`. Using only the TypeRepr would
      // mis-classify these as non-pointers, causing the coercion
      // to emit an invalid cast like `((void*)(int64_expr))` (which
      // gcc rejects as `makes integer from pointer without a cast`
      // when the cast result is used to initialize an integer field
      // of a struct — e.g. `MutBypass[T].new(0LL)` where T=int64_t
      // but the signature's uninstantiated T lowers to `void*`).
      const paramCTypeIsPointer: boolean =
        paramLayout.cTypeName === "void*" || paramLayout.cTypeName.endsWith("*");
      const paramIsPointer: boolean =
        paramRepr.kind === "Ref" || paramRepr.kind === "Ptr" || paramCTypeIsPointer;
      const paramIsComposite: boolean = this.expr.isCompositeType(paramTypeId);
      if (!argTypeIdStrictRes.ok) {
        // Composite parameters expect a struct/enum value; a raw pointer
        // or scalar argument expression cannot satisfy that signature.
        // Coerce to the parameter's zero value. For pointer parameters,
        // emit NULL. For primitive parameters, keep the raw argument
        // expression (it is likely already a compatible scalar).
        if (paramIsComposite) {
          this.expr.reportIce(
            "F0903",
            `call argument type could not be determined for composite parameter ${paramLayout.cTypeName}`,
          );
          return "";
        }
        if (paramIsPointer) {
          this.expr.reportIce(
            "F0903",
            `call argument type could not be determined for pointer parameter ${paramLayout.cTypeName}`,
          );
          return "";
        }
        return argExpr;
      }
      const argTypeId: TypeId = argTypeIdStrictRes.value;
      const argLayout = this.layout.layoutOf(argTypeId);
      // If the argument's C type matches the parameter's C type, no
      // coercion needed.
      if (argLayout.cTypeName === paramLayout.cTypeName) {
        return argExpr;
      }
      // Mismatch detected. The previous implementation unconditionally
      // emitted a zero value of the parameter's type here, which
      // SILENTLY DROPPED the runtime value of the argument (e.g.
      // `rand_u32_range(1, 100)` became `rand_u32_range(0, 0)`). That
      // is incorrect: per Spec §10 (Type Conversions), implicit
      // numeric widening/narrowing is a defined conversion, and the
      // C compiler accepts explicit casts between any two primitive
      // numeric types and between any two pointer types.
      //
      // The proper lowering is to emit a C cast of the argument
      // expression to the parameter's C type. Only fall back to a
      // zero value when the cast would be invalid C (composite ←
      // non-composite, or primitive ← composite).
      //
      // Note: `Void` is logically primitive in Aster's type system
      // but maps to `aster_void_t` (a ZST struct) in C. The C
      // compiler treats `aster_void_t` as an aggregate, so casting it
      // to a primitive integer (e.g. `((size_t)some_void_t)`) is
      // rejected as `aggregate value used where an integer was
      // expected`. The `argIsAggregate` flag below therefore treats
      // Void as aggregate to match the C compiler's view.
      const argRepr: TypeRepr = this.interner.resolve(argTypeId);
      const argIsComposite: boolean =
        this.expr.isCompositeType(argTypeId) || argRepr.kind === "Void";
      const argIsPointer: boolean =
        argLayout.cTypeName === "void*" || argLayout.cTypeName.endsWith("*");
      // Composite parameter expects a composite value. If the argument
      // is a scalar (primitive or pointer), a cast is invalid C; emit
      // the parameter's zero value to preserve compilability. This is
      // a typechecker defect (the call should have been rejected), and
      // a downstream warning will surface it.
      if (paramIsComposite && !argIsComposite) {
        this.expr.reportIce(
          "F0903",
          `scalar argument passed where composite parameter ${paramLayout.cTypeName} is required`,
        );
        return "";
      }
      if (!paramIsComposite && !paramIsPointer && argIsComposite) {
        this.expr.reportIce(
          "F0903",
          `composite argument passed where scalar parameter ${paramLayout.cTypeName} is required`,
        );
        return "";
      }
      if (paramIsPointer && !argIsPointer && !argIsComposite) {
        // A `ref T` parameter receiving a VALUE argument is a shared
        // borrow of the caller's value (Spec §6.6 / §7.9): the Equatable
        // desugar `a.eq(b)` lowers to `eq(&a, &b)`. Materialise the
        // argument into a named temporary of the ARGUMENT's type and
        // pass its address — `&(rvalue)` is invalid C, and the pointee
        // must outlive the call. The previous behaviour was a
        // fail-closed ICE here, which blocked every user-facing
        // conformance-operator comparison at a value-argument call
        // site. Mutable-ref and raw-pointer parameters keep the ICE:
        // a temporary cannot back a `mut ref` (write-back would be
        // lost), and a scalar passed to a true pointer parameter is a
        // genuine type error, not a borrow.
        if (
          paramRepr.kind === "Ref" &&
          !paramRepr.mutable &&
          argTypeIdStrictRes.ok &&
          argExpr !== "NULL"
        ) {
          const valueTempName: string = `_compound_tmp_${this.compoundLiteralTempCounter}`;
          this.compoundLiteralTempCounter += 1;
          compoundLiteralTemps.push(`${argLayout.cTypeName} ${valueTempName} = ${argExpr};`);
          return `&(${valueTempName})`;
        }
        this.expr.reportIce(
          "F0903",
          `non-pointer argument passed where pointer parameter ${paramLayout.cTypeName} is required`,
        );
        return "";
      }
      // Pointer ← composite: the source passes a struct value
      // where the parameter expects a pointer (e.g. existential
      // coercion `write_and_flush(mut file)` where `file` is a struct
      // and the parameter is `mut any (Logger & Flusher)` lowered to
      // `aster_any__t*`). Take the address of the composite with
      // `&(arg)` so the callee receives a valid pointer to a
      // stack-allocated copy.
      //
      // Per Master Plan §17: when the argument
      // expression is a compound literal (contains `{`), taking
      // `&(compound_literal)` creates a pointer to a temporary whose
      // lifetime ends at the semicolon. Materialise the compound
      // literal into a named local first, then take its address.
      // The named local's lifetime extends to the end of the block,
      // which is safe for any callee that stores the pointer
      // transiently.
      if (paramIsPointer && argIsComposite) {
        if (argExpr.includes("{")) {
          // Materialise the compound literal into a named temporary.
          // Per Master Plan §17: the temp must be declared
          // with the ARGUMENT's (composite) type, not the parameter's
          // (pointer) type. The parameter expects a pointer to the
          // composite; taking `&(temp)` of a composite-typed local
          // produces the correct pointer type. Declaring the temp with
          // the parameter's pointer type would initialise a pointer
          // variable with a struct value, which is invalid C.
          const tempName: string = `_compound_tmp_${this.compoundLiteralTempCounter}`;
          this.compoundLiteralTempCounter += 1;
          const argLayout = this.layout.layoutOf(argTypeId);
          compoundLiteralTemps.push(`${argLayout.cTypeName} ${tempName} = ${argExpr};`);
          return `&(${tempName})`;
        }
        return `&(${argExpr})`;
      }
      // All other mismatches are castable. Emit the explicit C cast.
      // Examples:
      //   - int64_t → uint32_t:  `((uint32_t)(1LL))`
      //   - uint32_t → size_t:   `((size_t)(1U))`
      //   - void* → intptr_t:    `((intptr_t)(some_ptr))`
      //   - intptr_t → void*:    `((void*)(some_int))`
      // When the argument is a void*-typed local AND the
      // parameter expects a non-pointer type, the cast would trigger
      // GCC -Wpointer-to-int-cast. However, we must NOT drop the value
      // if the void* local actually contains a meaningful value (e.g.
      // a pointer cast to void* for type-erasure). Only emit 0 when the
      // arg expression itself contains the unresolved-callee placeholder.
      if (
        argExpr.includes("unresolved callee") &&
        !paramLayout.cTypeName.endsWith("*") &&
        paramLayout.cTypeName !== "void*"
      ) {
        this.expr.reportIce(
          "F0903",
          "unresolved callee expression passed as a non-pointer argument",
        );
        return argExpr;
      }
      if (!paramIsPointer && argIsPointer) {
        return `((${paramLayout.cTypeName})((uintptr_t)(${argExpr})))`;
      }
      if (paramIsPointer && !argIsPointer && argExpr !== "NULL") {
        return `((${paramLayout.cTypeName})((uintptr_t)(${argExpr})))`;
      }
      return `((${paramLayout.cTypeName})(${argExpr}))`;
    });
    // Per Master Plan §17: emit any compound-literal
    // temporary declarations that were materialised during argument
    // coercion. These must appear before the call statement so the
    // named locals are in scope and have proper block lifetime.
    for (const tempDecl of compoundLiteralTemps) {
      emitter.appendLine(tempDecl);
    }
    // C11 `<stdio.h>` string APIs take `char*` / `const char*`. Aster
    // `Byte`/`U8` buffers lower to `uint8_t*`. Insert explicit casts so
    // clang and gcc accept the call without `-Wincompatible-pointer-types`
    // / `-Wpointer-sign` (char may be signed; uint8_t is unsigned).
    const coercedArgs: string[] = this.coerceCStringLibcArgs(calleeDefId, argExprs);
    const recvTypeRes: LookupResult<TypeId> =
      args.length > 0 ? this.expr.operandTypeIdStrict(args[0]!) : notFound<TypeId>();
    const recvTypeId: TypeId | undefined = recvTypeRes.ok ? recvTypeRes.value : undefined;
    const argTypeIds: TypeId[] = args.map((op: Operand): TypeId => {
      const r: LookupResult<TypeId> = this.expr.operandTypeIdStrict(op);
      return r.ok ? r.value : this.interner.intern({ kind: "Error" });
    });
    const resultTypeIdRes: LookupResult<TypeId> = this.placeTypeId(dest);
    const resultTypeId: TypeId | undefined = resultTypeIdRes.ok ? resultTypeIdRes.value : undefined;
    const callExpr: string = this.expr.lowerCall(
      calleeDefId,
      coercedArgs,
      func,
      recvTypeId,
      argTypeIds,
      resultTypeId,
    );
    if (
      this.tryLowerAsyncCallOrAwait(
        emitter,
        dest,
        destExpr,
        calleeDefId,
        coercedArgs,
        callExpr,
        resultTypeId,
        next,
        unwind,
      )
    ) {
      return;
    }
    let calleeRaises = false;
    let resultCTypeName = "";
    let calleeErrTid: TypeId = this.interner.intern({ kind: "Void" });
    if (calleeDefId !== undefined) {
      const sig: Signature = this.checker.signatureOf(calleeDefId);
      if (sig.raises.length > 0) {
        calleeRaises = true;
        const okTid = this.interner.intern(sig.returnType ?? { kind: "Void" });
        calleeErrTid = this.interner.intern(sig.raises[0]!);
        const resultRecord = this.layout.registerResultType(okTid, calleeErrTid);
        resultCTypeName = resultRecord.cTypeName;
      }
    }

    let valExprToAssign = callExpr;

    if (calleeRaises) {
      const resTemp = `_res_${next}`;
      emitter.appendLine(`${resultCTypeName} ${resTemp} = ${callExpr};`);

      // Error check and propagation
      emitter.beginBlock(`if (${resTemp}._is_err)`);
      if (unwind !== null) {
        const unwindKey = `${this.defId}::${unwind}`;
        const errLocalId = this.checker.unwindScrutinees.get(unwindKey);
        if (errLocalId !== undefined) {
          // Address the error local through `lowerPlace` so the
          // enclosing lowering mode picks the correct storage form:
          // `_f->_lN` frame access inside an async poll body (a bare
          // `_lN` names no storage there — the local is a frame field
          // and the poll body may resume in a different stack
          // context), plain `_lN` stack local in a synchronous
          // function.
          const errLocalPlace: import("../mir/MirNodes").Place = mirPlace(errLocalId as LocalId);
          const errLocalName: string = this.expr.lowerPlace(errLocalPlace);
          emitter.appendLine(
            `memcpy(&${errLocalName}, &${resTemp}._err, sizeof(${resTemp}._err));`,
          );
        }
        emitter.appendLine(`goto ${mangleBlockLabel(unwind)};`);
      } else {
        const outerSig = this.checker.signatureOf(this.defId);
        if (outerSig.raises.length > 0) {
          const outerOkTid = this.interner.intern(
            this.returnType ?? outerSig.returnType ?? { kind: "Void" },
          );
          const outerErrTid = this.interner.intern(outerSig.raises[0]!);
          const outerResultRecord = this.layout.registerResultType(outerOkTid, outerErrTid);
          const outerCType = outerResultRecord.cTypeName;
          // When the inner error type differs from the outer error type
          // (multi-raise functions: e.g. callee raises ParseError but
          // outer raises CustomIOError), direct struct assignment is
          // invalid C. Use memcpy to bit-copy the error bytes into the
          // outer Result's _err field.
          if (calleeErrTid !== outerErrTid) {
            emitter.appendLine(`${outerCType} _prop_err;`);
            emitter.appendLine(`_prop_err._is_err = 1;`);
            emitter.appendLine(
              `memcpy(&_prop_err._err, &${resTemp}._err, sizeof(${resTemp}._err));`,
            );
          } else {
            emitter.appendLine(
              `${outerCType} _prop_err = { ._is_err = 1, ._err = ${resTemp}._err };`,
            );
          }
          emitter.appendLine(this.panic.translateReturn("_prop_err"));
        } else {
          emitter.appendLine(this.panic.translateReturn("NULL"));
        }
      }
      emitter.endBlock();

      valExprToAssign = `${resTemp}._ok`;
    }

    const destTypeRes: LookupResult<TypeId> = this.placeTypeId(dest);
    if (destTypeRes.ok) {
      const destType: TypeId = destTypeRes.value;
      const destRecord = this.layout.layoutOf(destType);
      if (destRecord.isZst) {
        // The destination local is a zero-sized type (e.g. `Void`),
        // so the return value of the call carries no runtime data.
        // However, the call itself may have side effects (e.g. `printf`
        // writing to stdout, or a function that mutates global state).
        // Emitting only a comment would silently drop those side effects.
        //
        // Two cases:
        //  1. Braced initializer (e.g. `{ value }` from an `@intrinsic`
        //     that constructs a ZST compound literal): no side effects,
        //     emit a comment.
        //  2. Anything else (function call, intrinsic arithmetic, etc.):
        //     emit `(void)<valExprToAssign>;` to preserve side effects while
        //     discarding the (zero-sized) return value.
        if (valExprToAssign.startsWith("{")) {
          emitter.appendComment(`ZST call (pure): ${destExpr} = ${valExprToAssign}`);
        } else {
          emitter.appendLine(`(void)${valExprToAssign};`);
          emitter.appendComment(`ZST call (side-effect preserved): ${destExpr} discarded`);
        }
      } else {
        // The call expression may be a braced initializer (e.g. when
        // the callee is an `@intrinsic` like `mut_bypass_new` that
        // returns `{ value }`). Wrapping a braced initializer in a
        // scalar cast `((TYPE)({ ... }))` is invalid C; the correct
        // form for compound literal construction is `(TYPE){ ... }`
        // (no parens around the braces). Detect braced initializers
        // by their leading `{` and use the compound literal syntax.
        const isBracedInit: boolean = valExprToAssign.startsWith("{");
        // Type-erased generic callee detection. When the callee is a
        // generic function whose return type contains a TypeVar, the
        // C codegen emits the function with `void*` return type (the
        // erased R). The call site's destination local, however, has
        // the call-site instantiated type (e.g. `int32_t` for
        // `with_c_path[I32](...)`). A direct cast
        // `((int32_t)(_aster_std__with_c_path(...)))` triggers gcc's
        // `-Wpointer-to-int-cast` warning because `void*` (8 bytes
        // on LP64) is wider than `int32_t` (4 bytes). The well-
        // defined C conversion is `void*` → `intptr_t` → `int32_t`
        // (the first cast is the standard pointer-to-integer
        // conversion; the second is a narrowing integer cast). Emit
        // the two-step cast for non-pointer, non-composite
        // destinations whose C type is narrower than `void*`.
        const needsIntPtrHop: boolean = this.callResultNeedsIntPtrHop(
          calleeDefId,
          destType,
          destRecord.cTypeName,
        );
        const innerExpr: string =
          needsIntPtrHop && !isBracedInit ? `((intptr_t)(${valExprToAssign}))` : valExprToAssign;
        let wrapped: string;
        if (
          this.expr.isCompositeType(destType) ||
          this.isCompilerCompositeType(destRecord.cTypeName)
        ) {
          if (
            valExprToAssign.includes("unresolved callee") ||
            valExprToAssign === "NULL" ||
            valExprToAssign.startsWith("((void*)") ||
            valExprToAssign === "0"
          ) {
            this.expr.reportIce(
              "F0903",
              "Call result is unresolved/NULL/0 assigned to a composite destination",
            );
            wrapped = valExprToAssign;
          } else if (isBracedInit) {
            wrapped = `(${destRecord.cTypeName})${innerExpr}`;
          } else {
            wrapped = innerExpr;
          }
        } else {
          // Skip the destination cast when the call
          // result's C type already equals the destination's — the cast
          // would be a semantic no-op (e.g. `size_t` helpers assigned
          // into `size_t` locals).
          const callResultCTypeRes: LookupResult<string> = this.callResultCTypeNameIfKnown(
            calleeDefId,
            calleeRaises,
          );
          const castIsNoop: boolean =
            !isBracedInit && !needsIntPtrHop && callResultCTypeRes.ok
              ? callResultCTypeRes.value === destRecord.cTypeName
              : false;
          wrapped = castIsNoop
            ? innerExpr
            : isBracedInit
              ? `((${destRecord.cTypeName})${innerExpr})`
              : `((${destRecord.cTypeName})(${innerExpr}))`;
        }
        emitter.appendLine(`${destExpr} = ${wrapped};`);
        this.anchorRefTupleStores(emitter, destExpr, destType);
      }
    } else {
      // Fallback when placeTypeId is unavailable: the
      // localTypes map may still have the type (placeTypeId
      // does an extra projection walk that can fail). Try it
      // directly.
      const fallbackType: TypeId | undefined = this.localTypes.get(dest.local);
      if (fallbackType !== undefined) {
        const fbRecord = this.layout.layoutOf(fallbackType);
        const fbIsCompilerComposite: boolean =
          fbRecord.requiresTypedef ||
          fbRecord.cTypeName.startsWith("_aster_") ||
          fbRecord.cTypeName.startsWith("aster_");
        if (
          !valExprToAssign.includes("{") &&
          fbIsCompilerComposite &&
          !fbRecord.cTypeName.includes("*")
        ) {
          this.expr.reportIce(
            "F0903",
            `Call result assigned to untyped compiler composite ${fbRecord.cTypeName}`,
          );
        } else {
          emitter.appendLine(`${destExpr} = ${valExprToAssign};`);
          this.anchorRefTupleStores(emitter, destExpr, fallbackType);
        }
      } else {
        emitter.appendLine(`${destExpr} = ${valExprToAssign};`);
      }
    }
    const nextNum: number = next;
    emitter.appendLine(`goto ${mangleBlockLabel(nextNum)};`);
  }

  /**
   * Determine whether a Call instruction's result needs an
   * `intptr_t` intermediate cast to safely convert from the callee's
   * erased `void*` return type to the destination's narrower integer
   * type.
   *
   * Type-erased generic functions (Spec §17.2 monomorphization
   * strategy: type parameters that do not affect layout are erased
   * to `void*` in C) emit a C function whose return type is `void*`.
   * When the call site instantiates the generic parameter to a
   * smaller integer type (e.g. `with_c_path[I32](...)` instantiates
   * `R = I32`, but the C function still returns `void*`), the direct
   * cast `((int32_t)(void*_call_result))` triggers gcc's
   * `-Wpointer-to-int-cast` warning because `void*` is wider than
   * `int32_t` on LP64 platforms.
   *
   * The well-defined conversion is `void*` → `intptr_t` → `int32_t`:
   * the first cast is the standard pointer-to-integer conversion
   * (always well-defined for `intptr_t`, which is sized to hold any
   * pointer value), and the second is a narrowing integer cast
   * (well-defined with possible value truncation).
   *
   * Returns `true` only when ALL of the following hold:
   *  - The callee is a statically-resolved generic function whose
   *    declared return type contains a `TypeVar` (i.e. the return
   *    type is the erased generic parameter itself, or a composite
   *    type containing a TypeVar — only the former is currently
   *    detected, since composite generic returns are laid out as
   *    full structs and do not erase to `void*`).
   *  - The destination's C type is a non-pointer, non-composite
   *    primitive narrower than `void*` (i.e. not `size_t`,
   *    `intptr_t`, `void*`, or any pointer type).
   *
   * @param calleeDefId  - The callee's DefId (undefined for indirect
   *                       calls through function pointers).
   * @param destTypeId   - The destination local's TypeId.
   * @param destCTypeName - The destination's C type name.
   * @returns `true` when an `intptr_t` hop cast should be emitted.
   */
  private callResultNeedsIntPtrHop(
    calleeDefId: DefId | undefined,
    destTypeId: TypeId,
    destCTypeName: string,
  ): boolean {
    if (calleeDefId === undefined) {
      return false;
    }
    const sig: Signature = this.checker.signatureOf(calleeDefId);
    if (sig.genericParams.length === 0) {
      return false;
    }
    if (sig.returnType === null) {
      return false;
    }
    // Only erase-to-void* returns benefit from the hop cast. When
    // the declared return type is itself a TypeVar (the common
    // case for `fun foo[R](...) -> R`), the C codegen emits the
    // function with `void*` return type. Other return shapes
    // (composite types containing TypeVars) are laid out as full
    // structs and do not erase to `void*`.
    if (sig.returnType.kind !== "TypeVar") {
      return false;
    }
    // Only narrow non-pointer primitives need the hop cast. Pointer
    // destinations (`void*`, `int64_t*`, etc.) and wide integers
    // (`size_t`, `intptr_t`, `int64_t` on LP64) accept `void*`
    // directly without truncation.
    const destRepr: TypeRepr = this.interner.resolve(destTypeId);
    if (destRepr.kind !== "Primitive") {
      return false;
    }
    if (destCTypeName === "void*" || destCTypeName.endsWith("*")) {
      return false;
    }
    // 8-byte integer types accept `void*` without truncation on
    // every supported ABI. Only fixed-width `<stdint.h>` names are
    // listed: the bare `long` family is deliberately absent because
    // Windows/MinGW is LLP64 (`long` is 4 bytes there), so treating
    // `long` as pointer-wide would silently truncate pointers on
    // that platform. The codegen never emits bare `long`.
    const eightByteCTypes: ReadonlySet<string> = new Set([
      "size_t",
      "ssize_t",
      "intptr_t",
      "uintptr_t",
      "int64_t",
      "uint64_t",
    ]);
    if (eightByteCTypes.has(destCTypeName)) {
      return false;
    }
    return true;
  }

  /**
   * Whether two TypeIds are enum / enum-variant injection-compatible
   * (Spec §8.5): same C layout, so Assign may memcpy rather than
   * zero-init when TypeIds differ only by Enum vs EnumVariant.
   *
   * @param a - First type.
   * @param b - Second type.
   * @returns `true` when one is an EnumVariant of the other's Enum.
   */
  private enumVariantCompatible(a: TypeId, b: TypeId): boolean {
    const ar: TypeRepr = this.interner.resolve(a);
    const br: TypeRepr = this.interner.resolve(b);
    if (ar.kind === "EnumVariant" && br.kind === "Enum") {
      return ar.enumDefId === br.defId;
    }
    if (br.kind === "EnumVariant" && ar.kind === "Enum") {
      return br.enumDefId === ar.defId;
    }
    if (ar.kind === "EnumVariant" && br.kind === "EnumVariant") {
      return ar.enumDefId === br.enumDefId;
    }
    return false;
  }

  /**
   * Builtin `{ kind: "Task", result: T }` and `struct Task[T]` share one
   * C layout (Master Plan §15.4 / §17.13). Assignments between them
   * are the same Task value, not a type mapping hole.
   *
   * @param a - First type.
   * @param b - Second type.
   * @returns `true` when both are Task wrappers of the same payload.
   */
  private taskReprCompatible(a: TypeId, b: TypeId): boolean {
    const payloadA: LookupResult<TypeId> = this.taskPayloadTypeId(a);
    const payloadB: LookupResult<TypeId> = this.taskPayloadTypeId(b);
    return payloadA.ok && payloadB.ok && (payloadA.value as number) === (payloadB.value as number);
  }

  /**
   * Payload `T` of a Task wrapper.
   *
   * @param typeId - Candidate type.
   * @returns `ok(T)` when `typeId` is `Task[T]` or `struct Task[T]`.
   */
  private taskPayloadTypeId(typeId: TypeId): LookupResult<TypeId> {
    const repr: TypeRepr = this.interner.resolve(typeId);
    if (repr.kind === "Task") {
      return ok<TypeId, NotFound>(repr.result);
    }
    if ((repr.kind === "Struct" || repr.kind === "Opaque") && repr.args.length > 0) {
      const entry: SymbolEntry | undefined = this.checker.defTableRef.lookup(repr.defId);
      if (entry !== undefined && entry.name === "Task") {
        return ok<TypeId, NotFound>(repr.args[0]!);
      }
    }
    return notFound<TypeId>();
  }

  /**
   * Spec §6.4: inject a concrete arm value into an anonymous Sum
   * destination, in the Master Plan §17.4 mandated memset+tag+copy form
   * (clean-zero the whole footprint, stamp the tag, copy the payload —
   * no stack leakage through indeterminate padding).
   *
   * @param emitter - C emitter.
   * @param dest - Destination C lvalue.
   * @param destType - Destination Sum TypeId.
   * @param destCTypeName - Destination C typedef name.
   * @param value - Already-lowered source C expression.
   * @param rvalue - MIR rvalue (used to recover the source TypeId).
   * @returns `true` when an injection assignment was emitted.
   */
  private tryAssignSumInjection(
    emitter: CEmitter,
    dest: string,
    destType: TypeId,
    _destCTypeName: string,
    value: string,
    rvalue: Rvalue,
  ): boolean {
    const destRepr: TypeRepr = this.interner.resolve(destType);
    if (destRepr.kind !== "Sum") {
      return false;
    }
    const srcTypeRes: LookupResult<TypeId> = this.rvalueSourceType(rvalue);
    if (!srcTypeRes.ok) {
      return false;
    }
    const srcType: TypeId = srcTypeRes.value;
    if ((srcType as number) === (destType as number)) {
      return false;
    }
    const injectionRes: LookupResult<SumInjectionSequence> = buildSumArmInjection(
      this.interner,
      this.layout,
      destType,
      srcType,
      value,
      rvalue.kind === "Use" ? rvalue.operand : null,
      this.expr.freshInjectionTemp(),
    );
    if (!injectionRes.ok) {
      return false;
    }
    for (const line of injectionRes.value.preLines) {
      emitter.appendLine(line);
    }
    emitter.appendLine(`${dest} = ${injectionRes.value.expr};`);
    return true;
  }

  /**
   * Spec §6.4 injection SEQUENCE for value-returning positions: an
   * arm-typed value returned from a Sum-declared function (sync `return`,
   * async poll `_result`, Result-record `_ok` payload) must be stored as
   * a fully-tagged Sum value in the Master Plan §17.4 mandated
   * memset+tag+copy form, never as the raw arm value — a raw store is
   * either invalid C or (inside a brace initializer) silently
   * brace-elided into the Sum's discriminant member.
   *
   * @param destSumTid - The Sum-typed destination's TypeId.
   * @param value - The returned MIR operand.
   * @param valueExpr - The already-lowered source C expression.
   * @param srcTypeRes - The source value's TypeId (`notFound` when
   *   unknown).
   * @returns `ok` with the mandated sequence (preLines + consuming
   *   expression), or `notFound` when the value is already Sum-typed /
   *   cannot be matched to an arm (caller falls back to the pre-existing
   *   paths, which remain correct for Sum-typed sources).
   */
  private sumReturnInjectionSeq(
    destSumTid: TypeId,
    value: Operand,
    valueExpr: string,
    srcTypeRes: LookupResult<TypeId>,
  ): LookupResult<SumInjectionSequence> {
    if (!srcTypeRes.ok || (srcTypeRes.value as number) === (destSumTid as number)) {
      return notFound<SumInjectionSequence>();
    }
    const destRepr: TypeRepr = this.interner.resolve(destSumTid);
    if (destRepr.kind !== "Sum") {
      return notFound<SumInjectionSequence>();
    }
    return buildSumArmInjection(
      this.interner,
      this.layout,
      destSumTid,
      srcTypeRes.value,
      valueExpr,
      value,
      this.expr.freshInjectionTemp(),
    );
  }

  /**
   * Recover the effective source TypeId of an Assign rvalue for sum
   * injection matching.
   *
   * @param rvalue - MIR rvalue.
   * @returns Source TypeId when known.
   */
  private rvalueSourceType(rvalue: Rvalue): LookupResult<TypeId> {
    switch (rvalue.kind) {
      case "Use":
        return this.operandSourceType(rvalue.operand);
      case "Cast":
        return ok<TypeId, NotFound>(rvalue.type);
      case "BinOp":
        return ok<TypeId, NotFound>(rvalue.type);
      case "UnaryOp":
        return ok<TypeId, NotFound>(rvalue.type);
      case "Aggregate":
        return ok<TypeId, NotFound>(rvalue.ty);
      case "Repeat":
        return ok<TypeId, NotFound>(rvalue.type);
      case "Null":
        return ok<TypeId, NotFound>(rvalue.type);
      case "Discriminant":
      case "Len":
      case "Ref":
      case "Ptr": {
        return notFound<TypeId>();
      }
    }
  }

  /**
   * Recover a TypeId from an Operand (locals via projection walk;
   * constants via their stamped type).
   *
   * @param operand - MIR operand.
   * @returns TypeId when known.
   */
  private operandSourceType(operand: Operand): LookupResult<TypeId> {
    if (operand.kind === "Use") {
      const base: TypeId | undefined = this.localTypes.get(operand.place.local);
      if (base === undefined) {
        return notFound<TypeId>();
      }
      return ok<TypeId, NotFound>(
        this.projectTypeThroughProjections(base, operand.place.projections),
      );
    }
    if (operand.kind === "Const") {
      const c = operand.value;
      switch (c.kind) {
        case "Int":
        case "Float":
        case "Null":
        case "GlobalRef":
          return ok<TypeId, NotFound>(c.type);
        case "Bool":
          return ok<TypeId, NotFound>(this.interner.intern(primType("Bool")));
        case "Str":
        case "Bytes":
          return ok<TypeId, NotFound>(
            this.interner.intern({
              kind: "Span",
              elem: this.interner.intern(primType("U8")),
            }),
          );
        case "Char":
          return ok<TypeId, NotFound>(this.interner.intern(primType("Char")));
      }
    }
    return notFound<TypeId>();
  }

  /**
   * Resolve the {@link TypeId} of a {@link Place} by walking its base
   * local's declared type and applying projections.
   *
   * For places with no projections, this is just the local's declared
   * type. For places with projections (Field, Deref, Index, etc.),
   * the resolution would require walking the type structure — this
   * implementation returns the base local's type as a conservative
   * approximation.
   *
   * @param p - The place to inspect.
   * @returns The TypeId, or `undefined` if not resolvable.
   */
  private placeTypeId(p: Place): LookupResult<TypeId> {
    if (p.projections.length === 0) {
      const baseType: TypeId | undefined = this.localTypes.get(p.local);
      if (baseType === undefined) {
        return notFound<TypeId>();
      }
      return ok<TypeId, NotFound>(baseType);
    }
    // For projected places, walk the projection chain to compute the
    // actual projected type. This is critical for `lowerAssign` to
    // recognize scalar element assignments like `array[i] = value`
    // (where the destination's type is the element type, NOT the
    // array type) — without this, the codegen would treat the
    // destination as a composite array and emit an invalid
    // `array[i] = ((array_type){ 0 })` compound-literal assignment.
    //
    // When a projection cannot be typed, that is `fatal` `F0903`
    // (unlowered `Downcast` or other missing projection). The MIR is
    // not inexpressible C; the lowering is missing.
    const baseType: TypeId | undefined = this.localTypes.get(p.local);
    if (baseType === undefined) {
      return notFound<TypeId>();
    }
    return ok<TypeId, NotFound>(this.projectTypeThroughProjections(baseType, p.projections));
  }

  /**
   * Coerce a concrete (or ref-to-concrete) argument into an
   * `any Interface` / `any (A & B)` fat pointer (Master Plan §17.8).
   *
   * Emits a stack temporary holding `{ ._data, ._vtable }` (single
   * interface) or `{ ._data, ._vt_0, …, ._vt_N }` (intersection) and
   * returns either the temporary (when the parameter expects the
   * existential by value) or `&temporary` (when the parameter is
   * `ref`/`mut any Interface`, which lowers to a pointer).
   *
   * @param emitter     - The C emitter (temps are declared inline).
   * @param argExpr     - Already-lowered C expression for the argument.
   * @param argTypeId   - The argument's TypeId.
   * @param paramRepr   - The callee parameter's TypeRepr.
   * @returns The coerced C expression, or `null` when this is not an
   *          existential coercion site (or no conformance vtable
   *          exists for the pair).
   */
  private coerceToExistential(
    emitter: CEmitter,
    argExpr: string,
    argTypeId: TypeId,
    paramRepr: TypeRepr,
  ): LookupResult<string> {
    if (this.vtableBuilder === null) {
      return notFound<string>();
    }
    // Unwrap `ref`/`mut` / `ptr` on the parameter to reach the
    // underlying `any Interface` (if any).
    let wantsPointer: boolean = false;
    let anyRepr: TypeRepr = paramRepr;
    if (paramRepr.kind === "Ref" || paramRepr.kind === "Ptr") {
      wantsPointer = true;
      anyRepr = this.interner.resolve(paramRepr.inner);
    }
    if (anyRepr.kind !== "Any" || anyRepr.interfaces.length === 0) {
      return notFound<string>();
    }
    // Strip ref/ptr wrappers on the argument to find the concrete
    // nominal type DefId.
    let argRepr: TypeRepr = this.interner.resolve(argTypeId);
    let dataExpr: string = argExpr;
    let argIsPointer: boolean = false;
    if (argRepr.kind === "Ref" || argRepr.kind === "Ptr") {
      argIsPointer = true;
      argRepr = this.interner.resolve(argRepr.inner);
    }
    // Already an existential — Master Plan §17.8 "Existential Slicing
    // of Intersection Types": a fat pointer may be passed where a fat
    // pointer demanding a SUBSET of its interfaces is expected. Emit
    // the inline slice (common `_data` + the specific target vtable
    // fields) via sliceExistential.
    if (argRepr.kind === "Any") {
      return this.sliceExistential(emitter, argExpr, argIsPointer, argRepr, anyRepr, wantsPointer);
    }
    const concreteDefIdRes: LookupResult<DefId> = this.nominalDefIdOf(argRepr);
    if (!concreteDefIdRes.ok) {
      return notFound<string>();
    }
    const concreteDefId: DefId = concreteDefIdRes.value;
    const vtInits: string[] = [];
    for (let i: number = 0; i < anyRepr.interfaces.length; i++) {
      const ifaceDefId: DefId = anyRepr.interfaces[i]!.defId;
      // Pass the existential's concrete interface instance arguments so
      // a GENERIC interface registers/demands its per-instance vtable
      // (§17.8 / §19 argument-fingerprinted names); non-generic
      // interfaces carry no arguments and resolve exactly as before.
      const vtableNameRes: LookupResult<string> = this.vtableBuilder.vtableInstanceName(
        concreteDefId,
        ifaceDefId,
        anyRepr.interfaces[i]!.args,
      );
      if (!vtableNameRes.ok) {
        return notFound<string>();
      }
      const vtableName: string = vtableNameRes.value;
      const fieldName: string = anyRepr.interfaces.length === 1 ? "_vtable" : `_vt_${i}`;
      vtInits.push(`.${fieldName} = &${vtableName}`);
    }
    const existLayout = this.layout.layoutOf(this.interner.intern(anyRepr));
    // Materialize a temporary for the fat pointer. When the
    // argument is already a pointer, use it as `_data`; otherwise
    // take its address (the concrete value must be an lvalue — call
    // results are already stored in MIR locals before being passed).
    if (!argIsPointer) {
      dataExpr = `&(${argExpr})`;
    }
    const tempName: string = `_exist_${this.existentialTempCounter}`;
    this.existentialTempCounter += 1;
    if (this.asyncPollMode) {
      // In a poll body the fat pointer must be a COROUTINE-FRAME field:
      // `ref`/`mut any` parameters receive `&temp`, and a spawned
      // machine (or any other value held across a `Suspend`) can keep
      // that pointer past the current poll slice — a poll-function
      // stack local would dangle at the first `return
      // ASTER_POLL_PENDING` and hand the child machine a dead stack
      // slot (same rationale as the closure env's frame allocation,
      // §17.7). The field is appended to `extraAsyncFrameFields` and
      // merged into the site's `frameFields` by the async-site
      // registration.
      this.extraAsyncFrameFields.push({ cTypeName: existLayout.cTypeName, fieldName: tempName });
      emitter.appendLine(
        `_f->${tempName} = (${existLayout.cTypeName}){ ._data = (void*)(${dataExpr}), ${vtInits.join(", ")} };`,
      );
      if (wantsPointer) {
        return ok<string, NotFound>(`&(_f->${tempName})`);
      }
      return ok<string, NotFound>(`_f->${tempName}`);
    }
    emitter.appendLine(
      `${existLayout.cTypeName} ${tempName} = { ._data = (void*)(${dataExpr}), ${vtInits.join(", ")} };`,
    );
    if (wantsPointer) {
      return ok<string, NotFound>(`&${tempName}`);
    }
    return ok<string, NotFound>(tempName);
  }

  /**
   * Master Plan §17.8 "Existential Slicing of Intersection Types":
   * map an already-existential argument into a parameter existential
   * whose interface set is a strict subset of the argument's
   * (`any (A & B)` → `any A`), by generating the inline slice
   * assignment mapping the common `_data` pointer and the specific
   * target vtable pointer(s) into a new fat pointer of the
   * parameter's existential shape.
   *
   * Emits a stack temporary holding the sliced fat pointer — the same
   * materialization the concrete coercion path uses — and returns the
   * temporary (by-value parameter) or `&temporary`
   * (`ref`/`mut`/`ptr` parameter).
   *
   * Declines (returns `notFound`, leaving the value to the ordinary
   * coercion path) when:
   *  - the interface sets are equal (identity — the argument already
   *    has the parameter's exact C type, the same-C-type path passes
   *    it through unchanged), or
   *  - the parameter demands an interface the argument does not
   *    carry (un-coercible: the concrete type behind the argument is
   *    erased, its vtables cannot be invented — the checker rejects
   *    such programs as E0619, so this is an unreachable-for-clean-
   *    programs fail-closed guard).
   *
   * @param emitter      - The C emitter (temps are declared inline).
   * @param argExpr      - Already-lowered C expression for the argument.
   * @param argIsPointer - Whether the argument is `ref`/`ptr`-wrapped
   *                       (source fields are read through `->`).
   * @param argAny       - The argument's (unwrapped) existential repr.
   * @param wantAny      - The parameter's (unwrapped) existential repr.
   * @param wantsPointer - Whether the parameter wraps the existential
   *                       in `ref`/`ptr`.
   * @returns The coerced C expression, or `notFound` per the decline
   *          rules above.
   */
  private sliceExistential(
    emitter: CEmitter,
    argExpr: string,
    argIsPointer: boolean,
    argAny: TypeRepr,
    wantAny: TypeRepr,
    wantsPointer: boolean,
  ): LookupResult<string> {
    // Defensive repr-shape checks (the caller established both are
    // `Any`; narrow locally for typed interface-list access).
    if (argAny.kind !== "Any" || wantAny.kind !== "Any") {
      return notFound<string>();
    }
    if (wantAny.interfaces.length === 0) {
      return notFound<string>();
    }
    // Identity (equal canonical sets, same length) and un-coercible
    // (parameter demands more/narrower-matched interfaces) both leave
    // via notFound — except one identity form: a ref/ptr-wrapped
    // existential argument passed to a BY-VALUE existential parameter
    // is exactly a dereference (the callee receives the fat-pointer
    // value). The ordinary path would ICE here ("scalar argument
    // passed where composite parameter required" — the pointer-typed
    // argument is classified scalar against the composite parameter).
    if (wantAny.interfaces.length >= argAny.interfaces.length) {
      if (wantAny.interfaces.length === argAny.interfaces.length && argIsPointer && !wantsPointer) {
        // Both lists are canonically sorted (§17.8), so position-wise
        // DefId equality proves set identity.
        let identical: boolean = true;
        for (let i: number = 0; i < argAny.interfaces.length; i++) {
          if (argAny.interfaces[i]!.defId !== wantAny.interfaces[i]!.defId) {
            identical = false;
            break;
          }
        }
        if (identical) {
          return ok<string, NotFound>(`(*(${argExpr}))`);
        }
      }
      return notFound<string>();
    }
    // Proper subset: map each demanded interface to its position in
    // the argument's witness list. Both lists are canonically sorted
    // (Type Checker guarantee, §17.8), but match by DefId rather than
    // position so any order drift corrupts nothing.
    const argIndexByDefId: Map<DefId, number> = new Map<DefId, number>();
    for (let j: number = 0; j < argAny.interfaces.length; j++) {
      argIndexByDefId.set(argAny.interfaces[j]!.defId, j);
    }
    const srcPrefix: string = argIsPointer ? `(${argExpr})->` : `(${argExpr}).`;
    const vtInits: string[] = [];
    for (let k: number = 0; k < wantAny.interfaces.length; k++) {
      const wantDefId: DefId = wantAny.interfaces[k]!.defId;
      const srcPos: number | undefined = argIndexByDefId.get(wantDefId);
      if (srcPos === undefined) {
        return notFound<string>();
      }
      // Field naming mirrors the existential layouts: single-interface
      // existentials store the vtable in `_vtable`; intersections use
      // positional `_vt_N` in each type's own canonical order.
      const srcField: string = argAny.interfaces.length === 1 ? "_vtable" : `_vt_${srcPos}`;
      const dstField: string = wantAny.interfaces.length === 1 ? "_vtable" : `_vt_${k}`;
      vtInits.push(`.${dstField} = ${srcPrefix}${srcField}`);
    }
    const existLayout = this.layout.layoutOf(this.interner.intern(wantAny));
    const tempName: string = `_exist_${this.existentialTempCounter}`;
    this.existentialTempCounter += 1;
    // `_data` is `void*` in every existential layout, so the slice
    // copies it without a cast; the vtable fields have identical
    // pointee types on both sides (same interface DefId → same
    // vtable typedef), so no casts there either.
    if (this.asyncPollMode) {
      // Frame storage in poll bodies — a sliced fat pointer handed to
      // a `ref`/`mut any` parameter can be captured across a `Suspend`
      // by the callee machine; see the concrete-coercion comment above.
      this.extraAsyncFrameFields.push({ cTypeName: existLayout.cTypeName, fieldName: tempName });
      emitter.appendLine(
        `_f->${tempName} = (${existLayout.cTypeName}){ ._data = ${srcPrefix}_data, ${vtInits.join(", ")} };`,
      );
      if (wantsPointer) {
        return ok<string, NotFound>(`&(_f->${tempName})`);
      }
      return ok<string, NotFound>(`_f->${tempName}`);
    }
    emitter.appendLine(
      `${existLayout.cTypeName} ${tempName} = { ._data = ${srcPrefix}_data, ${vtInits.join(", ")} };`,
    );
    if (wantsPointer) {
      return ok<string, NotFound>(`&${tempName}`);
    }
    return ok<string, NotFound>(tempName);
  }

  /**
   * Master Plan §17.8 existential slicing at direct assignment sites
   * (Assign of a Use operand, Move, Copy): an existential source whose
   * canonical interface set is a SUPERSET of the destination's is
   * assigned field-by-field with vtable pointers matched by interface
   * DefId — never by position.
   *
   * This must run before any "copy the smaller type's bytes" fallback:
   * a prefix memcpy silently installs WRONG vtables whenever the
   * demanded interfaces are not a canonical-order prefix of the
   * source's list (probe-proven wrong dispatch: assigning
   * `any (Greeter & Farewell & Counted)` into `any (Farewell &
   * Counted)` made `farewell` dispatch through Greeter's vtable).
   *
   * @param emitter    - The C emitter.
   * @param destExpr   - Destination C lvalue (or pointer when the
   *                     destination's own type is ref/ptr-wrapped).
   * @param destTypeId - Destination place type.
   * @param srcTypeId  - Source operand type (or `undefined` when not
   *                     statically resolvable — declines).
   * @param srcExpr    - Source C expression (lvalue, or pointer when
   *                     the source's own type is ref/ptr-wrapped).
   * @returns `ok(true)` when the slice assignment was emitted (or a
   *          fatal was reported for an invariant violation),
   *          `notFound` when this is not an existential slice site.
   */
  private tryAssignExistentialSlice(
    emitter: CEmitter,
    destExpr: string,
    destTypeId: TypeId,
    srcTypeId: TypeId | undefined,
    srcExpr: string,
  ): LookupResult<boolean> {
    if (srcTypeId === undefined) {
      return notFound<boolean>();
    }
    let destIsPointer: boolean = false;
    let destAny: TypeRepr = this.interner.resolve(destTypeId);
    if (destAny.kind === "Ref" || destAny.kind === "Ptr") {
      destIsPointer = true;
      destAny = this.interner.resolve(destAny.inner);
    }
    if (destAny.kind !== "Any" || destAny.interfaces.length === 0) {
      return notFound<boolean>();
    }
    let srcIsPointer: boolean = false;
    let srcAny: TypeRepr = this.interner.resolve(srcTypeId);
    if (srcAny.kind === "Ref" || srcAny.kind === "Ptr") {
      srcIsPointer = true;
      srcAny = this.interner.resolve(srcAny.inner);
    }
    if (srcAny.kind !== "Any") {
      return notFound<boolean>();
    }
    const srcIndexByDefId: Map<DefId, number> = new Map<DefId, number>();
    for (let j: number = 0; j < srcAny.interfaces.length; j++) {
      srcIndexByDefId.set(srcAny.interfaces[j]!.defId, j);
    }
    // Every destination interface must be carried by the source
    // existential (checker-guaranteed by the §17.8 subsumption rule).
    // A miss here is a compiler invariant violation — fail closed with
    // a fatal rather than falling through to a prefix copy that would
    // silently install wrong vtables.
    for (let k: number = 0; k < destAny.interfaces.length; k++) {
      if (!srcIndexByDefId.has(destAny.interfaces[k]!.defId)) {
        this.expr.reportIce(
          "F0903",
          "existential assignment demands an interface the source existential does not carry",
        );
        return ok<boolean, NotFound>(true);
      }
    }
    if (srcAny.interfaces.length === destAny.interfaces.length) {
      // Identical canonical interface sets — the ordinary same-shape
      // copy (memcpy) is exact; nothing to slice.
      return notFound<boolean>();
    }
    const destPrefix: string = destIsPointer ? `${destExpr}->` : `${destExpr}.`;
    const srcPrefix: string = srcIsPointer ? `${srcExpr}->` : `${srcExpr}.`;
    const lines: string[] = [`${destPrefix}_data = ${srcPrefix}_data;`];
    for (let k: number = 0; k < destAny.interfaces.length; k++) {
      const srcPos: number = srcIndexByDefId.get(destAny.interfaces[k]!.defId)!;
      // Field naming mirrors the existential layouts: single-interface
      // existentials store the vtable in `_vtable`; intersections use
      // positional `_vt_N` in each type's own canonical order.
      const dstField: string = destAny.interfaces.length === 1 ? "_vtable" : `_vt_${k}`;
      const srcField: string = srcAny.interfaces.length === 1 ? "_vtable" : `_vt_${srcPos}`;
      lines.push(`${destPrefix}${dstField} = ${srcPrefix}${srcField};`);
    }
    for (const line of lines) {
      emitter.appendLine(line);
    }
    return ok<boolean, NotFound>(true);
  }

  /**
   * Master Plan §17.8 concrete → existential coercion at direct
   * assignment sites (Assign of a Use operand, Move, Copy): a concrete
   * (or ref-to-concrete) source assigned into a destination whose type
   * is `any I` / `any (A & B)` stores the fat pointer
   * `{ ._data = <ptr>, ._vtable(s) = <witness vtables> }` directly
   * into the destination — the same shape the call-argument coercion
   * materializes.
   *
   * Without this, the ordinary composite-destination paths would
   * memcpy the raw pointer's bytes into the fat pointer (garbage
   * vtable) or ICE on the invalid struct cast.
   *
   * @param emitter    - The C emitter.
   * @param destExpr   - Destination C lvalue.
   * @param destTypeId - Destination place type.
   * @param srcTypeId  - Source operand type (or `undefined` when not
   *                     statically resolvable — declines).
   * @param srcExpr    - Source C expression (lvalue, or pointer when
   *                     the source's own type is ref/ptr-wrapped).
   * @returns `ok(true)` when the coercion was emitted, `notFound`
   *          when this is not a concrete→existential site (or no
   *          conformance vtable exists for the pair).
   */
  private tryAssignExistentialCoercion(
    emitter: CEmitter,
    destExpr: string,
    destTypeId: TypeId,
    srcTypeId: TypeId | undefined,
    srcExpr: string,
  ): LookupResult<boolean> {
    if (srcTypeId === undefined || this.vtableBuilder === null) {
      return notFound<boolean>();
    }
    const destRepr: TypeRepr = this.interner.resolve(destTypeId);
    if (destRepr.kind !== "Any" || destRepr.interfaces.length === 0) {
      return notFound<boolean>();
    }
    // Strip ref/ptr wrappers on the source to find the concrete
    // nominal DefId; a wrapped source IS the data pointer, a bare
    // concrete value needs its address taken.
    let srcRepr: TypeRepr = this.interner.resolve(srcTypeId);
    let dataExpr: string = srcExpr;
    if (srcRepr.kind === "Ref" || srcRepr.kind === "Ptr") {
      srcRepr = this.interner.resolve(srcRepr.inner);
    } else {
      dataExpr = `&(${srcExpr})`;
    }
    const concreteDefIdRes: LookupResult<DefId> = this.nominalDefIdOf(srcRepr);
    if (!concreteDefIdRes.ok) {
      return notFound<boolean>();
    }
    const vtInits: string[] = [];
    for (let i: number = 0; i < destRepr.interfaces.length; i++) {
      const ifaceDefId: DefId = destRepr.interfaces[i]!.defId;
      // Concrete instance arguments demand the per-instance vtable for
      // generic interfaces (see coerceToExistential's parallel note);
      // non-generic interfaces resolve exactly as before.
      const vtableNameRes: LookupResult<string> = this.vtableBuilder.vtableInstanceName(
        concreteDefIdRes.value,
        ifaceDefId,
        destRepr.interfaces[i]!.args,
      );
      if (!vtableNameRes.ok) {
        return notFound<boolean>();
      }
      const fieldName: string = destRepr.interfaces.length === 1 ? "_vtable" : `_vt_${i}`;
      vtInits.push(`.${fieldName} = &${vtableNameRes.value}`);
    }
    emitter.appendLine(
      `${destExpr} = ((${this.layout.layoutOf(destTypeId).cTypeName}){ ._data = (void*)(${dataExpr}), ${vtInits.join(", ")} });`,
    );
    return ok<boolean, NotFound>(true);
  }

  /**
   * Master Plan §17.8: existential coercion at value-consumption return
   * positions (sync `return`, async poll `_result`, Result `_ok`
   * payload) when the declared return/existence type is `any I` /
   * `any (A & B)` and the returned operand is a concrete conforming
   * value or an existential whose interface set is a superset.
   *
   * Returning the raw value is invalid C (gcc: "conversion to
   * non-scalar type requested" for the struct-to-struct cast the
   * ordinary path emits) — fail-closed but a legal-program rejection.
   *
   * Three sound forms are emitted:
   * 1. Concrete (or ref-to-concrete) → by-value existential: materialize
   *    the fat-pointer temporary (via {@link coerceToExistential}) and
   *    return it.
   * 2. Existential → smaller existential (§17.8 slicing): inline slice
   *    temporary (via {@link sliceExistential}).
   * 3. `ref`/`ptr`-wrapped existential → `ref`/`ptr`-wrapped
   *    existential: a pointer reinterpretation cast — both layouts
   *    share the common initial sequence (`void* _data` at offset 0,
   *    the sliced interface's vtable pointer at offset 8), so reading
   *    the pointee through the target existential type is exactly the
   *    slice, aliased in place (no temporary: the reference must keep
   *    pointing at caller-visible storage).
   *
   * Declines (returns `notFound`, leaving the value to the ordinary
   * path) when the declared type is not an existential, when a
   * `ref`/`ptr`-wrapped existential return would have to point at a
   * fresh temporary (dangling — and checker-rejected as E0619 for
   * every reachable shape), or when the operand's type is not
   * statically resolvable.
   *
   * @param emitter      - The C emitter (temps are declared inline,
   *                       before the caller's own next emission).
   * @param declaredRepr - The declared return type repr (unpeeled).
   * @param value        - The returned MIR operand.
   * @param valueExpr    - The already-lowered C expression for `value`.
   * @returns The C expression to return/store, or `notFound`.
   */
  private existentialReturnExpr(
    emitter: CEmitter,
    declaredRepr: TypeRepr,
    value: Operand,
    valueExpr: string,
  ): LookupResult<string> {
    // Peel the declared type's ref/ptr wrapper to reach the
    // existential (if any).
    let wantsPointer: boolean = false;
    let anyRepr: TypeRepr = declaredRepr;
    if (declaredRepr.kind === "Ref" || declaredRepr.kind === "Ptr") {
      wantsPointer = true;
      anyRepr = this.interner.resolve(declaredRepr.inner);
    }
    if (anyRepr.kind !== "Any" || anyRepr.interfaces.length === 0) {
      return notFound<string>();
    }
    const valTidRes: LookupResult<TypeId> =
      value.kind === "Use" ? this.placeTypeId(value.place) : this.operandTypeId(value);
    if (!valTidRes.ok) {
      return notFound<string>();
    }
    // Peel the value's ref/ptr wrapper.
    let valRepr: TypeRepr = this.interner.resolve(valTidRes.value);
    let argIsPointer: boolean = false;
    if (valRepr.kind === "Ref" || valRepr.kind === "Ptr") {
      argIsPointer = true;
      valRepr = this.interner.resolve(valRepr.inner);
    }
    // Existential → existential.
    if (valRepr.kind === "Any") {
      if (wantsPointer) {
        if (!argIsPointer) {
          // A by-value existential cannot back a reference return (no
          // stable storage). Unreachable for checker-clean programs
          // (E0619) — decline to the ordinary path's loud failure.
          return notFound<string>();
        }
        // Common-initial-sequence reinterpretation: the source and
        // target existential layouts agree on `void* _data` (offset 0)
        // and the sliced interface's vtable pointer (offset 8), so the
        // cast pointer's reads are exactly the in-place slice. The
        // value expression is the source POINTER, so the cast target
        // is the target existential's pointer type.
        const targetCType: string = this.layout.layoutOf(this.interner.intern(anyRepr)).cTypeName;
        const sourceCType: string = this.layout.layoutOf(this.interner.intern(valRepr)).cTypeName;
        if (`${targetCType}*` === sourceCType) {
          return ok<string, NotFound>(valueExpr);
        }
        return ok<string, NotFound>(`((${targetCType}*)(${valueExpr}))`);
      }
      // By-value: the slice materializes its own temporary; identity
      // interface sets decline inside and fall back to the ordinary
      // same-C-type pass-through.
      return this.sliceExistential(emitter, valueExpr, argIsPointer, valRepr, anyRepr, false);
    }
    // Concrete → existential: delegate to the call-argument coercion
    // machinery (it peels the value's ref/ptr wrappers itself). Only
    // the by-value existential return is handled here — a ref/ptr
    // return pointing at a fresh temporary would dangle, and the
    // checker rejects every such shape anyway.
    if (wantsPointer) {
      return notFound<string>();
    }
    return this.coerceToExistential(emitter, valueExpr, valTidRes.value, declaredRepr);
  }

  /**
   * Extract the nominal type DefId from a TypeRepr (Struct / Enum /
   * Union / Opaque), or `null` when the type is not nominal.
   *
   * @param repr - The type representation.
   * @returns The DefId, or `null`.
   */
  private nominalDefIdOf(repr: TypeRepr): LookupResult<DefId> {
    if (
      repr.kind === "Struct" ||
      repr.kind === "Enum" ||
      repr.kind === "Union" ||
      repr.kind === "Opaque"
    ) {
      return ok<DefId, NotFound>(repr.defId);
    }
    if (repr.kind === "Task") {
      const defId: DefId | null = builtinDefIdByName("Task");
      return defId !== null ? ok<DefId, NotFound>(defId) : notFound<DefId>();
    }
    if (repr.kind === "Maybe") {
      const defId: DefId | null = builtinDefIdByName("Maybe");
      return defId !== null ? ok<DefId, NotFound>(defId) : notFound<DefId>();
    }
    if (repr.kind === "MutBypass") {
      const defId: DefId | null = builtinDefIdByName("MutBypass");
      return defId !== null ? ok<DefId, NotFound>(defId) : notFound<DefId>();
    }
    return notFound<DefId>();
  }

  /**
   * Extract the callee's DefId from a Call instruction's `func` operand.
   *
   * Phase 7 item 1: statically resolved direct callees are
   * `Const(GlobalRef)`. For `Use(place)` operands the expression lowering
   * emits a function-pointer call.
   *
   * @param func - The Call instruction's `func` operand.
   * @returns The callee's DefId, or `undefined` if not directly resolvable.
   */
  private extractCalleeDefId(func: Operand): LookupResult<DefId> {
    if (func.kind === "Const" && func.value.kind === "GlobalRef") {
      return ok<DefId, NotFound>(func.value.defId);
    }
    return notFound<DefId>();
  }

  /**
   * C11 `<stdio.h>` string APIs take `char*` / `const char*`. Aster
   * `Byte` / `U8` buffers lower to `uint8_t*`. When calling those
   * libc functions, cast pointer arguments so the C is well-typed on
   * both GCC and Clang (char may be signed; `uint8_t` is unsigned).
   *
   * @param calleeDefId - Callee DefId, if known.
   * @param args        - Already-lowered C argument expressions.
   * @returns Argument expressions with libc string casts applied.
   */
  private coerceCStringLibcArgs(calleeDefId: DefId | undefined, args: readonly string[]): string[] {
    if (calleeDefId === undefined || args.length === 0) {
      return [...args];
    }
    const nameRes: LookupResult<string> = this.expr.lookupCalleeSourceName(calleeDefId);
    if (!nameRes.ok) {
      return [...args];
    }
    const name: string = nameRes.value;
    // Positions that are C string pointers (`char*` / `const char*`):
    //   printf(fmt, …)              → 0
    //   sprintf(buf, fmt, …)        → 0, 1
    //   snprintf(buf, n, fmt, …)    → 0, 2
    //   vsnprintf(buf, n, fmt, ap)  → 0, 2
    const stringPtrIndices: number[] = [];
    switch (name) {
      case "printf":
      case "puts":
        stringPtrIndices.push(0);
        break;
      case "sprintf":
      case "sscanf":
        stringPtrIndices.push(0, 1);
        break;
      case "snprintf":
      case "vsnprintf":
        stringPtrIndices.push(0, 2);
        break;
      default:
        return [...args];
    }
    return args.map((argExpr: string, idx: number): string => {
      if (!stringPtrIndices.includes(idx)) {
        return argExpr;
      }
      // Format string (last string-ptr index for sprintf/snprintf) is
      // `const char*`; the writable buffer is `char*`.
      const isFormat: boolean =
        (name === "printf" && idx === 0) ||
        (name === "sprintf" && idx === 1) ||
        (name === "sscanf" && idx === 1) ||
        (name === "snprintf" && idx === 2) ||
        (name === "vsnprintf" && idx === 2) ||
        (name === "puts" && idx === 0);
      const castTy: string = isFormat ? "const char*" : "char*";
      // Avoid double-casting if a prior pass already emitted a char*.
      if (argExpr.includes("(char*)") || argExpr.includes("(const char*)")) {
        return argExpr;
      }
      return `((${castTy})(void*)(${argExpr}))`;
    });
  }

  /**
   * Lower a `Branch` instruction.
   *
   * Per §17.24, MIR `Branch` instructions translate directly to C
   * `if/else` with `goto`s.
   */
  private lowerBranch(
    emitter: CEmitter,
    cond: Operand,
    thenBlock: BlockId,
    elseBlock: BlockId,
  ): void {
    const thenNum: number = thenBlock;
    const elseNum: number = elseBlock;
    // Master Plan §17.24 / §16.1: constant-folded MIR branches emit a
    // plain `goto` instead of `if (1) { goto ... } else { goto ... }`
    // (avoids `-Wunreachable-code` noise and unreachable else arms).
    if (cond.kind === "Const" && cond.value.kind === "Bool") {
      const target: number = cond.value.value ? thenNum : elseNum;
      emitter.appendLine(`goto ${mangleBlockLabel(target)};`);
      return;
    }
    if (cond.kind === "Const" && cond.value.kind === "Int") {
      const isTrue: boolean = cond.value.value !== 0n;
      const target: number = isTrue ? thenNum : elseNum;
      emitter.appendLine(`goto ${mangleBlockLabel(target)};`);
      return;
    }
    // Inline the unique writer's rvalue for a condition temp
    // (adjacency + unique-def/unique-mention guards computed in
    // {@link computeBranchCondInlineSites}). The evaluation point is
    // unchanged — the writer directly preceded this Branch — so
    // observable behavior, including panic ordering inside bounds
    // checks, is identical to the two-statement emission.
    if (cond.kind === "Use" && cond.place.projections.length === 0) {
      const inlined: Rvalue | undefined = this.branchCondInline.get(cond.place.local);
      if (inlined !== undefined) {
        const inlineExpr: string = this.expr.lowerRvalue(inlined);
        // Variant-injection form: drain any §6.4 injection
        // sequences queued while lowering the inlined rvalue before the
        // consuming branch line.
        for (const line of this.expr.drainPendingInjectionLines()) {
          emitter.appendLine(line);
        }
        if (inlineExpr === "1" || inlineExpr === "true") {
          emitter.appendLine(`goto ${mangleBlockLabel(thenNum)};`);
          return;
        }
        if (inlineExpr === "0" || inlineExpr === "false") {
          emitter.appendLine(`goto ${mangleBlockLabel(elseNum)};`);
          return;
        }
        emitter.appendLine(`if (${inlineExpr}) {`);
        emitter.pushIndent();
        emitter.appendLine(`goto ${mangleBlockLabel(thenNum)};`);
        emitter.popIndent();
        emitter.appendLine("} else {");
        emitter.pushIndent();
        emitter.appendLine(`goto ${mangleBlockLabel(elseNum)};`);
        emitter.popIndent();
        emitter.appendLine("}");
        return;
      }
    }
    const condExpr: string = this.expr.lowerOperand(cond);
    if (condExpr === "1" || condExpr === "true") {
      emitter.appendLine(`goto ${mangleBlockLabel(thenNum)};`);
      return;
    }
    if (condExpr === "0" || condExpr === "false") {
      emitter.appendLine(`goto ${mangleBlockLabel(elseNum)};`);
      return;
    }
    emitter.appendLine(`if (${condExpr}) {`);
    emitter.pushIndent();
    emitter.appendLine(`goto ${mangleBlockLabel(thenNum)};`);
    emitter.popIndent();
    emitter.appendLine("} else {");
    emitter.pushIndent();
    emitter.appendLine(`goto ${mangleBlockLabel(elseNum)};`);
    emitter.popIndent();
    emitter.appendLine("}");
  }

  /**
   * The `return` value expression for a poll body (Master Plan §17.13):
   * {@link CExprLowering.lowerOperand}'s result, except that a
   * string/byte-string literal returned where the task payload is
   * Span-shaped (`Text` / `Bytes` are layout-compatible with
   * `Span[U8]`, Spec §4.1) is wrapped into the full
   * `{ .data_ptr, .len }` span literal — the raw pooled pointer the
   * operand lowers to is not a `aster_span_uint8_t_t` value and gcc
   * rejects the frame-slot assignment (the sync `Return` path has the
   * identical coercion for the same reason).
   *
   * @param value     - The returned MIR operand.
   * @param resultTid - The declared result/payload type.
   * @returns The C expression to store into `_result`.
   */
  private pollReturnExpr(value: Operand, resultTid: TypeId): string {
    if (
      value.kind === "Const" &&
      (value.value.kind === "Str" || value.value.kind === "Bytes") &&
      this.layout.layoutOf(resultTid).repr.kind === "Span"
    ) {
      const litPtr: string =
        value.value.kind === "Str"
          ? this.expr.emitStringLiteral(value.value.value)
          : this.expr.emitBytesLiteral(value.value.value);
      const litLen: number =
        value.value.kind === "Str" ? utf8ByteLength(value.value.value) : value.value.value.length;
      return `((${this.layout.layoutOf(resultTid).cTypeName}){ .data_ptr = (uint8_t*)(void*)${litPtr}, .len = (size_t)${litLen} })`;
    }
    return this.expr.lowerOperand(value);
  }

  /**
   * Point a returned reference tuple at the copies stored inside it.
   *
   * The callee fills `_store_i` with the referent. After the tuple is
   * copied into `destExpr`, `_i` still addresses the callee's frame.
   * Retarget it at this frame's copy (Master Plan §17.23).
   *
   * @param emitter  - The C emitter.
   * @param destExpr - Lvalue that holds the tuple.
   * @param typeId   - The tuple's type.
   */
  private anchorRefTupleStores(emitter: CEmitter, destExpr: string, typeId: TypeId): void {
    const stores: readonly CTypeRecord[] | null = this.layout.refTupleStoreLayouts(typeId);
    if (stores === null) {
      return;
    }
    for (let i: number = 0; i < stores.length; i += 1) {
      emitter.appendLine(`${destExpr}._${i} = &${destExpr}._store_${i};`);
    }
  }

  /**
   * Lower a `Return` instruction.
   *
   * Per §17.9, inner `return expr;` statements are translated through
   * the {@link CPanicUnwind.translateReturn} for cleanup-aware
   * returns.
   *
   * If the return value is the local-0 return slot, the lowering emits
   * a bare `return;` (the value was already assigned to `_final_result`
   * by an earlier Assign).
   *
   * If the function's declared return type is `Void` (ZST), the
   * lowering emits a bare `return;` regardless of the return value —
   * the value is unused and emitting `return <expr>;` from a Void
   * function triggers `-Wreturn-mismatch` warnings at C compile time.
   *
   * Otherwise, the lowering wraps the return value in an explicit C
   * cast to the function's declared return type. This silences
   * `-Wint-conversion` warnings that would otherwise fire when the
   * MIR's return-value local has a different C type than the
   * function's declared return type (e.g. the local is `void*` but
   * the function returns `size_t`).
   */
  private lowerReturn(emitter: CEmitter, value: Operand): void {
    if (this.asyncPollMode) {
      if (this.operandIsNever(value)) {
        // Message-bearing panics carry a `Str`-const-of-Never
        // operand — emit the exact message inline.
        const message: LookupResult<string> = this.panicMessageOf(value);
        emitter.appendLine(
          emitPanicCall(message.ok ? escapeCStringLiteral(message.value) : '"panic"'),
        );
        return;
      }
      const frameName: string = mangleAsyncFrameName(this.asyncIndex);
      if (value.kind === "Use" && value.place.local === 0 && value.place.projections.length === 0) {
        for (const d of this.panic.getDeferredStatements()) {
          emitter.appendLine(d);
        }
        emitter.appendLine(`_f->_state = ${frameName}_state_DONE;`);
        emitter.appendLine("return ASTER_POLL_READY;");
        return;
      }
      // Raising `async fun` poll result (Master Plan §17.9 + §17.13,
      // Spec §12.4): the frame `_result` is a `Result[T, E]` record, so
      // both the success value and the raised error survive across the
      // task boundary and the awaiting poll can re-raise at the `await`
      // site. The raised-value detection mirrors the synchronous
      // `Return` lowering below: the returned operand's layout is
      // matched against the signature's `raises` payload layout, with
      // the handle-unwind scrutinee registry as a fallback.
      const pollSig: Signature = this.checker.signatureOf(this.defId);
      if (pollSig.raises.length > 0) {
        const okTid = this.interner.intern(
          this.returnType ?? pollSig.returnType ?? { kind: "Void" },
        );
        const errTid = this.interner.intern(pollSig.raises[0]!);
        const resultRecord = this.layout.registerResultType(okTid, errTid);
        const errLayout = this.layout.layoutOf(errTid);
        const valTypeIdRes: LookupResult<TypeId> =
          value.kind === "Use" ? this.placeTypeId(value.place) : this.operandTypeId(value);
        const valLayout = valTypeIdRes.ok ? this.layout.layoutOf(valTypeIdRes.value) : null;
        let isErr = false;
        if (valLayout !== null) {
          if (valLayout.cTypeName === errLayout.cTypeName) {
            isErr = true;
          } else {
            for (const raiseTypeRepr of pollSig.raises) {
              const raiseTid = this.interner.intern(raiseTypeRepr);
              const raiseLayout = this.layout.layoutOf(raiseTid);
              if (valLayout.cTypeName === raiseLayout.cTypeName) {
                isErr = true;
                break;
              }
            }
          }
        }
        if (!isErr && value.kind === "Use") {
          const localId = value.place.local;
          for (const [key, errLocalId] of this.checker.unwindScrutinees.entries()) {
            if (errLocalId === localId && key.startsWith(`${this.defId}::`)) {
              isErr = true;
              break;
            }
          }
        }
        if (isErr) {
          const retExpr: string = this.pollReturnExpr(value, errTid);
          emitter.appendLine(
            `_f->_result = (${resultRecord.cTypeName}){ ._is_err = 1, ._err = ${retExpr} };`,
          );
        } else {
          const okLayout = this.layout.layoutOf(okTid);
          const isOkVoidOrZst: boolean = okLayout.repr.kind === "Void" || okLayout.isZst;
          if (isOkVoidOrZst) {
            emitter.appendLine(`_f->_result = (${resultRecord.cTypeName}){ ._is_err = 0 };`);
          } else {
            const retExpr: string = this.pollReturnExpr(value, okTid);
            // Spec §6.4: an arm-typed value returned into the Sum-typed
            // `_ok` payload must be tag-stamped. Inside this brace
            // initializer a raw scalar would be silently brace-elided
            // into the Sum's discriminant member (silent wrong data).
            // Master Plan §17.4 mandated form: memset+tag+copy sequence
            // into a temp, consumed by the `._ok` initializer.
            const valTidRes: LookupResult<TypeId> =
              value.kind === "Use" ? this.placeTypeId(value.place) : this.operandTypeId(value);
            const injectionRes: LookupResult<SumInjectionSequence> = this.sumReturnInjectionSeq(
              okTid,
              value,
              retExpr,
              valTidRes,
            );
            if (injectionRes.ok) {
              for (const line of injectionRes.value.preLines) {
                emitter.appendLine(line);
              }
              emitter.appendLine(
                `_f->_result = (${resultRecord.cTypeName}){ ._is_err = 0, ._ok = ${injectionRes.value.expr} };`,
              );
            } else {
              // Master Plan §17.8: existential coercion for
              // the `_ok` payload when the success type is an
              // existential.
              const existRes: LookupResult<string> = this.existentialReturnExpr(
                emitter,
                this.returnType ?? pollSig.returnType ?? { kind: "Void" },
                value,
                retExpr,
              );
              if (existRes.ok) {
                emitter.appendLine(
                  `_f->_result = (${resultRecord.cTypeName}){ ._is_err = 0, ._ok = ${existRes.value} };`,
                );
              } else {
                emitter.appendLine(
                  `_f->_result = (${resultRecord.cTypeName}){ ._is_err = 0, ._ok = ${retExpr} };`,
                );
              }
            }
          }
        }
      } else {
        const isVoidOrZst: boolean =
          this.returnType !== null &&
          (this.returnType.kind === "Void" ||
            this.layout.layoutOf(this.interner.intern(this.returnType)).isZst);
        if (!isVoidOrZst) {
          const resultTid: TypeId =
            this.returnType !== null
              ? this.interner.intern(this.returnType)
              : this.interner.intern({ kind: "Void" });
          const retExpr: string = this.pollReturnExpr(value, resultTid);
          // Spec §6.4: an arm-typed value returned into a Sum-declared
          // result slot must be tag-stamped; a raw store is invalid C
          // (gcc "incompatible types when assigning"). Master Plan
          // §17.4 mandated form: memset+tag+copy into a temp.
          const valTidRes: LookupResult<TypeId> =
            value.kind === "Use" ? this.placeTypeId(value.place) : this.operandTypeId(value);
          const injectionRes: LookupResult<SumInjectionSequence> = this.sumReturnInjectionSeq(
            resultTid,
            value,
            retExpr,
            valTidRes,
          );
          if (injectionRes.ok) {
            for (const line of injectionRes.value.preLines) {
              emitter.appendLine(line);
            }
            emitter.appendLine(`_f->_result = ${injectionRes.value.expr};`);
          } else {
            // Master Plan §17.8: concrete → existential /
            // existential-slicing coercion at the poll result store.
            const existRes: LookupResult<string> = this.existentialReturnExpr(
              emitter,
              this.returnType ?? { kind: "Void" },
              value,
              retExpr,
            );
            if (existRes.ok) {
              emitter.appendLine(`_f->_result = ${existRes.value};`);
            } else {
              emitter.appendLine(`_f->_result = ${retExpr};`);
            }
          }
        }
      }
      for (const d of this.panic.getDeferredStatements()) {
        emitter.appendLine(d);
      }
      emitter.appendLine(`_f->_state = ${frameName}_state_DONE;`);
      emitter.appendLine("return ASTER_POLL_READY;");
      return;
    }
    // `panic` lowers to `Return` of a `Never` Null (CfgBuilder). That is
    // an abort, not a value of the function's declared return type
    // (Master Plan §17.9). Treating it as `return NULL;` for a struct
    // is F0903; emit `aster_panic` instead so every function that
    // panics — including helpers used from expanded `meta fun` output —
    // is representable in C.
    if (this.operandIsNever(value)) {
      // Message-bearing panics carry a `Str`-const-of-Never
      // operand — emit the exact message inline instead of jumping to the
      // shared landing (whose text is the generic "panic").
      const message: LookupResult<string> = this.panicMessageOf(value);
      if (message.ok) {
        emitter.appendLine(emitPanicCall(escapeCStringLiteral(message.value)));
        return;
      }
      // Share one panic landing block per function
      // (sync paths only — async poll bodies keep the inline call).
      this.emitPanicLandingGoto(emitter);
      return;
    }
    // Phase 7 closure isolation: when lowering a closure body's `Return`,
    // use the closure's own `raises` list (passed via `closureRaises`)
    // instead of the enclosing function's signature. Without this, a
    // closure declared `-> I32` (no raises) whose body is lowered inside
    // an enclosing `raises IOError` function would have its return value
    // spurious wrapped in a `Result[File, IOError]` struct.
    const sig = this.checker.signatureOf(this.defId);
    const raisesList: readonly import("../common/Types").TypeRepr[] =
      this.closureRaises !== null ? this.closureRaises : sig.raises;
    // Prefer the specialized return type passed into this lowering
    // (MonoIr locals[0] after subst). `signatureOf(sourceDefId)` is the
    // generic template and may still be TypeVar `T` (Master Plan §16).
    const returnTypeForRaises: import("../common/Types").TypeRepr | null =
      this.returnType ?? sig.returnType;
    if (raisesList.length > 0) {
      const okTid = this.interner.intern(returnTypeForRaises ?? { kind: "Void" });
      const errTid = this.interner.intern(raisesList[0]!);
      const resultRecord = this.layout.registerResultType(okTid, errTid);

      if (value.kind === "Use" && value.place.local === 0 && value.place.projections.length === 0) {
        if (resultRecord.isZst) {
          emitter.appendLine(this.panic.translateReturn(`(${resultRecord.cTypeName}){}`));
          return;
        }
        this.expr.reportIce(
          "F0903",
          "Return of unassigned slot 0 as a non-ZST Result (inexpressible MIR→C mapping)",
        );
        return;
      }

      const valTypeIdRes: LookupResult<TypeId> =
        value.kind === "Use" ? this.placeTypeId(value.place) : this.operandTypeId(value);

      const valLayout = valTypeIdRes.ok ? this.layout.layoutOf(valTypeIdRes.value) : null;
      const errLayout = this.layout.layoutOf(errTid);

      let isErr = false;
      if (valLayout !== null) {
        if (valLayout.cTypeName === errLayout.cTypeName) {
          isErr = true;
        } else {
          for (const raiseTypeRepr of raisesList) {
            const raiseTid = this.interner.intern(raiseTypeRepr);
            const raiseLayout = this.layout.layoutOf(raiseTid);
            if (valLayout.cTypeName === raiseLayout.cTypeName) {
              isErr = true;
              break;
            }
          }
        }
      }
      if (!isErr && value.kind === "Use") {
        const localId = value.place.local;
        for (const [key, errLocalId] of this.checker.unwindScrutinees.entries()) {
          if (errLocalId === localId && key.startsWith(`${this.defId}::`)) {
            isErr = true;
            break;
          }
        }
      }

      if (isErr) {
        const valExpr = this.expr.lowerOperand(value);
        const errCastExpr =
          valLayout !== null && valLayout.cTypeName !== errLayout.cTypeName
            ? `*((${errLayout.cTypeName}*)&(${valExpr}))`
            : valExpr;
        emitter.appendLine(
          this.panic.translateReturn(
            `((${resultRecord.cTypeName}){ ._is_err = 1, ._err = ${errCastExpr} })`,
          ),
        );
        return;
      } else {
        const okLayout = this.layout.layoutOf(okTid);
        const okRepr = okLayout.repr;
        const isOkVoidOrZst = okRepr.kind === "Void" || okLayout.isZst;
        if (isOkVoidOrZst) {
          emitter.appendLine(
            this.panic.translateReturn(`((${resultRecord.cTypeName}){ ._is_err = 0 })`),
          );
        } else {
          let valExpr = this.expr.lowerOperand(value);
          const okIsPointer = okLayout.cTypeName === "void*" || okLayout.cTypeName.endsWith("*");
          if (!okIsPointer && (valExpr === "NULL" || valExpr.startsWith("((void*)"))) {
            this.expr.reportIce("F0903", "NULL/void* returned as a non-pointer Result ok payload");
            return;
          }
          // When returning a string/bytes literal into a Result
          // whose ok field is a Span/Text type, wrap the raw pointer
          // into the proper `{ .data_ptr, .len }` aggregate.
          if (
            okRepr.kind === "Span" &&
            value.kind === "Const" &&
            (value.value.kind === "Str" || value.value.kind === "Bytes")
          ) {
            const elemLayout = this.layout.layoutOf(okRepr.elem);
            const lenExpr: string =
              value.value.kind === "Str"
                ? `${[...value.value.value].length}`
                : `${value.value.value.length}`;
            // String literals lower to `(const char*)sym`. Strip the
            // `const char*` cast and cast directly to the element pointer
            // type to avoid `-Wdiscarded-qualifiers` (uint8_t* discards
            // const from const char*).
            const rawPtr: string = valExpr.replace(/^\(const char\*\)\s*/, "");
            valExpr =
              `((${okLayout.cTypeName}){ .data_ptr = (${elemLayout.cTypeName}*)${rawPtr}, ` +
              `.len = ${lenExpr} })`;
          }
          // Spec §6.4: an arm-typed value returned into the Sum-typed
          // `_ok` payload must be tag-stamped. Inside this brace
          // initializer a raw scalar would be silently brace-elided
          // into the Sum's discriminant member (silent wrong data).
          const valTidRes: LookupResult<TypeId> =
            value.kind === "Use" ? this.placeTypeId(value.place) : this.operandTypeId(value);
          const okInjectionRes: LookupResult<SumInjectionSequence> = this.sumReturnInjectionSeq(
            okTid,
            value,
            valExpr,
            valTidRes,
          );
          if (okInjectionRes.ok) {
            for (const line of okInjectionRes.value.preLines) {
              emitter.appendLine(line);
            }
            emitter.appendLine(
              this.panic.translateReturn(
                `((${resultRecord.cTypeName}){ ._is_err = 0, ._ok = ${okInjectionRes.value.expr} })`,
              ),
            );
            return;
          }
          // Master Plan §17.8: existential coercion for the
          // `_ok` payload when the success type is an existential. The
          // named-temporary form keeps the nested brace initializer
          // free of brace-elision hazards.
          const okExistRes: LookupResult<string> = this.existentialReturnExpr(
            emitter,
            returnTypeForRaises ?? { kind: "Void" },
            value,
            valExpr,
          );
          if (okExistRes.ok) {
            emitter.appendLine(
              this.panic.translateReturn(
                `((${resultRecord.cTypeName}){ ._is_err = 0, ._ok = ${okExistRes.value} })`,
              ),
            );
            return;
          }
          emitter.appendLine(
            this.panic.translateReturn(
              `((${resultRecord.cTypeName}){ ._is_err = 0, ._ok = ${valExpr} })`,
            ),
          );
        }
        return;
      }
    }

    // Void functions: always emit bare `return;`. The value, if any,
    // is unused (Void is a ZST).
    if (this.returnType === null || this.returnType.kind === "Void") {
      emitter.appendLine(this.panic.translateReturn(null));
      return;
    }
    if (value.kind === "Use") {
      const localIdNum: number = value.place.local;
      if (localIdNum === 0 && value.place.projections.length === 0) {
        // Return the implicit return slot (local 0), which was never
        // assigned. For composite return types, emit a zero-initialized
        // compound literal; for primitive types, emit `0`.
        const returnTypeRecord = this.layout.layoutOf(this.interner.intern(this.returnType));
        const returnRepr: TypeRepr = returnTypeRecord.repr;
        // Void returns: bare `return;`. The C function signature uses
        // `aster_Void_ret_t` (= `void`) for these, so no value is needed.
        if (returnRepr.kind === "Void") {
          emitter.appendLine(this.panic.translateReturn(null));
          return;
        }
        // ZST composite returns (e.g. an empty struct like `DummyHeader`):
        // the C function signature returns the ZST struct type, so we
        // must emit a zero-initialized compound literal of that type
        // rather than a bare `return;` (which gcc rejects as `return
        // with no value, in function returning non-void`). For ZST
        // primitive returns (e.g. `aster_void_t` is also a ZST struct
        // but mapped to `aster_Void_ret_t` = `void`), we already
        // handled Void above, so any remaining ZST here is a composite.
        const isComposite: boolean =
          returnRepr.kind === "Struct" ||
          returnRepr.kind === "Enum" ||
          returnRepr.kind === "Union" ||
          returnRepr.kind === "Opaque" ||
          returnRepr.kind === "StructRecord" ||
          returnRepr.kind === "Tuple" ||
          returnRepr.kind === "Array" ||
          returnRepr.kind === "Span" ||
          returnRepr.kind === "MutBypass" ||
          returnRepr.kind === "Maybe" ||
          returnRepr.kind === "Task" ||
          returnRepr.kind === "Sum";
        const zstInit1 = returnTypeRecord.isZst ? "{}" : "{0}";
        if (!isComposite && returnTypeRecord.isZst) {
          emitter.appendLine(this.panic.translateReturn(null));
          return;
        }
        if (isComposite && returnTypeRecord.isZst) {
          emitter.appendLine(
            this.panic.translateReturn(`((${returnTypeRecord.cTypeName})${zstInit1})`),
          );
          return;
        }
        this.expr.reportIce(
          "F0903",
          "Return of unassigned slot 0 for a non-ZST function (inexpressible MIR→C mapping)",
        );
        return;
      }
    }
    const valueExpr: string = this.expr.lowerOperand(value);
    // Cast the return value to the function's declared return type so
    // that implicit conversions (e.g. `void*` → `size_t`) do not
    // trigger `-Wint-conversion` warnings.
    const returnTypeRecord = this.layout.layoutOf(this.interner.intern(this.returnType));
    const returnRepr: TypeRepr = returnTypeRecord.repr;
    // Void returns: bare `return;`. The C function signature uses
    // `aster_Void_ret_t` (= `void`) for these, so no value is needed.
    if (returnRepr.kind === "Void") {
      emitter.appendLine(this.panic.translateReturn(null));
      return;
    }
    // String/byte-string literal → Span[U8] return coercion. `Text` /
    // `Bytes` are layout-compatible with `Span[U8]` (Spec §4.1), so
    // `return "money"` in a Text-returning function must construct the
    // full span literal `{ .data_ptr, .len }` — the raw pooled pointer
    // the operand lowers to is not a `aster_span_uint8_t_t` value and
    // gcc rejects the return (loud C failure on a legal program). This
    // mirrors the call-argument coercion (see the Str/Bytes parameter
    // path) and {@link CExprLowering.lowerAggregate}'s struct-field
    // span-literal path. The literal's byte count is the UTF-8 byte
    // length (Str) / raw sequence length (Bytes) of the pooled bytes.
    if (
      value.kind === "Const" &&
      (value.value.kind === "Str" || value.value.kind === "Bytes") &&
      returnRepr.kind === "Span"
    ) {
      const litPtr: string =
        value.value.kind === "Str"
          ? this.expr.emitStringLiteral(value.value.value)
          : this.expr.emitBytesLiteral(value.value.value);
      const litLen: number =
        value.value.kind === "Str" ? utf8ByteLength(value.value.value) : value.value.value.length;
      emitter.appendLine(
        this.panic.translateReturn(
          `((${returnTypeRecord.cTypeName}){ .data_ptr = (uint8_t*)(void*)${litPtr}, .len = (size_t)${litLen} })`,
        ),
      );
      return;
    }
    // Spec §6.4 anonymous-sum injection at the return position: an
    // arm-typed value (e.g. an un-coerced literal local) returned from a
    // Sum-declared function must be stored as a fully-tagged Sum value.
    // Returning the raw arm value is invalid C (gcc rejects the struct
    // return) — the pre-fix failure mode was an F0903 ICE on a legal
    // program. Master Plan §17.4 mandated form: memset+tag+copy into a
    // temp, then return the temp.
    if (returnRepr.kind === "Sum") {
      const srcTidRes: LookupResult<TypeId> =
        value.kind === "Use" ? this.placeTypeId(value.place) : this.operandTypeId(value);
      const injectionRes: LookupResult<SumInjectionSequence> = this.sumReturnInjectionSeq(
        this.interner.intern(this.returnType),
        value,
        valueExpr,
        srcTidRes,
      );
      if (injectionRes.ok) {
        for (const line of injectionRes.value.preLines) {
          emitter.appendLine(line);
        }
        emitter.appendLine(this.panic.translateReturn(injectionRes.value.expr));
        return;
      }
    }
    // Master Plan §17.8: concrete → existential and
    // existential-slicing coercion at the sync return position. The
    // ordinary path below would emit an invalid struct-to-struct cast
    // (gcc "conversion to non-scalar type requested") for these legal
    // programs.
    {
      const existRes: LookupResult<string> = this.existentialReturnExpr(
        emitter,
        returnRepr,
        value,
        valueExpr,
      );
      if (existRes.ok) {
        emitter.appendLine(this.panic.translateReturn(existRes.value));
        return;
      }
    }
    // If the return type is a struct/enum/union/opaque (composite)
    // type, a C cast like `((StructType)value)` is invalid — you
    // cannot cast a scalar (e.g. NULL) to a struct type. Use a
    // compound literal `((StructType){0})` instead, which zero-
    // initializes the struct. This handles the case where the MIR
    // returns a Const(Null) for a function whose declared return
    // type is an opaque struct (e.g. `cancel_shield` returns
    // `CancelShield`, an opaque type, but the MIR encodes the
    // intrinsic's return as NULL). This also handles ZST composite
    // returns (e.g. `DummyHeader`) — gcc rejects `return;` as
    // `return with no value, in function returning non-void` when
    // the function's declared return type is a ZST struct, so we
    // must emit `return ((StructType){0});` even for ZSTs.
    const isComposite: boolean =
      returnRepr.kind === "Struct" ||
      returnRepr.kind === "Enum" ||
      returnRepr.kind === "Union" ||
      returnRepr.kind === "Opaque" ||
      returnRepr.kind === "StructRecord" ||
      returnRepr.kind === "Tuple" ||
      returnRepr.kind === "Array" ||
      returnRepr.kind === "Span" ||
      returnRepr.kind === "MutBypass" ||
      returnRepr.kind === "Maybe" ||
      returnRepr.kind === "Task" ||
      returnRepr.kind === "Sum";
    // Const Null as a non-pointer primitive return is F0903.
    // `ref`/`ptr` returns of Const Null are well-defined C (`NULL`).
    const isPointerReturn: boolean = returnRepr.kind === "Ref" || returnRepr.kind === "Ptr";
    const isNullValue: boolean =
      value.kind === "Const" && value.value.kind === "Null" && !isPointerReturn;
    // Detect the composite-source-to-primitive-destination case: when
    // the return type is a non-pointer primitive AND the value is a
    // `Use(place)` whose VALUE type is an aggregate (struct/union/
    // enum, including ZST composites like `aster_void_t` which
    // represents Void), the cast `((size_t)(struct_value))` is
    // invalid C — gcc rejects it as `aggregate value used where an
    // integer was expected`. Emit the return type's zero value
    // instead. The check uses `isCompositeType || kind === "Void"`
    // because `Void`'s C representation (`aster_void_t`) is a struct
    // even though its layout marks `requiresTypedef: false`.
    //
    // The classification reads the PLACE's type (local + projections),
    // not the bare local's type: `Use(_l1.field0)` on a by-value
    // composite parameter (`fun getv(f: Flag) -> Usize do return f.v
    // end`, Spec §8.1 owned/by-value parameter mode) is a primitive
    // field read, not an aggregate return — classifying it from
    // `_l1`'s Struct type iced F0903 on a perfectly lowerable operand
    // (the same operand the assignment path handles correctly). When
    // the projection chain cannot be typed, fall back to the bare
    // local type (the pre-existing conservative behavior).
    const isCompositeToPrimitive: boolean =
      !isComposite &&
      value.kind === "Use" &&
      ((): boolean => {
        const placeTypeRes: LookupResult<TypeId> = this.placeTypeId(value.place);
        const valueType: TypeId | undefined = placeTypeRes.ok
          ? placeTypeRes.value
          : this.localTypes.get(value.place.local);
        if (valueType === undefined) {
          return false;
        }
        const valueRepr: TypeRepr = this.interner.resolve(valueType);
        if (valueRepr.kind === "Void") {
          return true;
        }
        return this.expr.isCompositeType(valueType);
      })();
    // Detect the void*-source-to-primitive-destination case: when the
    // return type is a non-pointer primitive AND the value is a
    // `Use(place)` of void*-typed VALUE, the cast
    // `((double)(void*_l6))` is invalid C. Emit the return type's
    // zero value instead. Place-typed for the same reason as
    // {@link isCompositeToPrimitive} (projected operand = the
    // projection's type, not the base local's).
    const isVoidPtrToPrimitive: boolean =
      !isComposite &&
      value.kind === "Use" &&
      ((): boolean => {
        const placeTypeRes: LookupResult<TypeId> = this.placeTypeId(value.place);
        const valueType: TypeId | undefined = placeTypeRes.ok
          ? placeTypeRes.value
          : this.localTypes.get(value.place.local);
        if (valueType === undefined) {
          return false;
        }
        return this.layout.layoutOf(valueType).cTypeName === "void*";
      })();
    const needsZeroValue: boolean = isNullValue || isCompositeToPrimitive || isVoidPtrToPrimitive;
    const valueTypeRes: LookupResult<TypeId> =
      value.kind === "Use" ? this.placeTypeId(value.place) : this.operandTypeId(value);
    const isValueComposite: boolean =
      valueTypeRes.ok && this.expr.isCompositeType(valueTypeRes.value);

    const zstInit2 = returnTypeRecord.isZst ? "{}" : "{0}";
    if (isComposite && !isValueComposite) {
      if (returnTypeRecord.isZst) {
        emitter.appendLine(
          this.panic.translateReturn(`((${returnTypeRecord.cTypeName})${zstInit2})`),
        );
        return;
      }
      this.expr.reportIce(
        "F0903",
        `non-composite value returned from a composite-returning function (${this.defTable.lookup(this.defId)?.name ?? "?"} DefId ${this.defId as number} return=${
          returnRepr.kind === "Struct" ||
          returnRepr.kind === "Enum" ||
          returnRepr.kind === "Union" ||
          returnRepr.kind === "Opaque"
            ? `${returnRepr.kind} ${this.defTable.lookup(returnRepr.defId)?.name ?? "?"} args=${returnRepr.args.length}`
            : returnRepr.kind
        } value=${value.kind})`,
      );
      return;
    }
    if (!isComposite && needsZeroValue) {
      const why: string = isNullValue
        ? "Const Null"
        : isCompositeToPrimitive
          ? "aggregate"
          : "void*";
      let valueDesc: string = `value=${value.kind}`;
      if (value.kind === "Use") {
        const vt: TypeId | undefined = this.localTypes.get(value.place.local);
        if (vt === undefined) {
          valueDesc = `value _l${value.place.local} kind=missing`;
        } else {
          valueDesc = `value _l${value.place.local} kind=${this.interner.resolve(vt).kind} ${this.layout.layoutOf(vt).cTypeName}`;
        }
      }
      this.expr.reportIce(
        "F0903",
        `${why} returned as a non-pointer primitive (return=${returnRepr.kind} ${this.defTable.lookup(this.defId)?.name ?? "?"} DefId ${this.defId as number}; ${valueDesc})`,
      );
      return;
    }
    const castedExpr: string = this.castReturnExprUnlessNoop(
      value,
      valueExpr,
      isComposite,
      returnTypeRecord.cTypeName,
    );
    emitter.appendLine(this.panic.translateReturn(castedExpr));
  }

  /**
   * Recursively check whether a TypeRepr tree contains a TypeVar
   * at any depth. For monomorphized generic callees, the
   * `calleeDefId` points to the generic definition, and
   * `signatureOf()` returns the UNMONOMORPHIZED signature where
   * type parameters remain as TypeVar nodes. A `ref Fn(... R)`
   * with `R = TypeVar` has kind "Ref" at the outermost level;
   * only by recursing into `Fn.params[]` / `Fn.ret` do we
   * discover the TypeVar. If any TypeVar is found, the parameter
   * type is from the generic (unmonomorphized) signature and must
   * not be used for argument coercion. Unsubstituted `Self` / `Nat`
   * opaques are the same kind of hole and are rejected by
   * {@link CTypeLayout.isUnsubstitutedHole} at the call site.
   *
   * @param repr - The TypeRepr to inspect.
   * @returns `true` if a TypeVar node exists anywhere in the tree.
   */
  private typeReprContainsTypeVar(repr: TypeRepr): boolean {
    const visited: Set<TypeId> = new Set();
    const go = (tid: TypeId): boolean => {
      if (visited.has(tid)) {
        return false;
      }
      visited.add(tid);
      const r: TypeRepr = this.interner.resolve(tid);
      switch (r.kind) {
        case "TypeVar":
          return true;
        case "Ref":
        case "Ptr":
        case "MutBypass":
        case "Maybe":
          return go(r.inner);
        case "Struct":
        case "Enum":
        case "Opaque":
        case "Union":
          return r.args.some(go);
        case "Tuple":
          return r.elems.some(go);
        case "Array":
          return go(r.elem);
        case "Span":
          return go(r.elem);
        case "Fn":
          return r.params.some(go) || go(r.ret) || r.raises.some(go);
        case "Sum":
          return r.arms.some(go);
        case "StructRecord": {
          for (const ftid of r.fields.values()) {
            if (go(ftid)) return true;
          }
          return false;
        }
        case "EnumVariant":
          return r.args.some(go);
        case "Task":
          return go(r.result);
        case "Any":
          return false;
        case "Primitive":
        case "Never":
        case "Void":
        case "Error":
          return false;
      }
    };
    return go(this.interner.intern(repr));
  }
}

/**
 * Re-export the {@link SymbolEntry} type for downstream consumers.
 */
export type { SymbolEntry };
