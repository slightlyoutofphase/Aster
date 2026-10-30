/**
 * @file MirNodes.ts
 * @module asterc.mir.nodes
 *
 * Elemental MIR instructions and Aggregate MIR module representation.
 *
 * Per §14.1 of the AsterToCTranspilerImplementationMasterPlan, after Phase 8
 * ("The Great Lowering") the AST is completely converted into flat MIR control-flow
 * blocks. The hierarchical AST is discarded; all subsequent queries
 * (Monomorphization, AMU emission, C Codegen) strictly consume this MIR.
 *
 * This module defines:
 *  - The {@link MirInstr} discriminated union (the literal set from §14.1).
 *  - Supporting types: {@link BlockId}, {@link LocalId}, {@link Place},
 *    {@link Projection}, {@link Operand}, {@link Constant}, {@link Rvalue}.
 *  - The aggregate MIR structures: {@link BasicBlock}, {@link MirBody},
 *    {@link MirFunction}, and {@link MirModule} (the unit serialized into AMU
 *    Section 5 and the surrounding sections).
 *
 * All data is plain `readonly` discriminated-union objects per §3.1 — no class
 * hierarchies, no mutable state.
 */

import { DefId } from "../common/Symbol";
import { TypeId } from "../common/Types";
import type { SourceSpan } from "../common/Span";
import {
  type AmuConformanceEntry,
  type AmuDependencyEntry,
  type AmuExportEntry,
  type AmuForeignSymbolEntry,
  type AmuQueryEdge,
  type AmuSignatureBlob,
  type AmuTypeNode,
} from "../amu/AmuFormat";

/**
 * An opaque control-flow-block identifier within a single {@link MirBody}.
 */
export type BlockId = number & { readonly __brand: "BlockId" };

/**
 * Construct a branded {@link BlockId}.
 *
 * @param raw - The raw block index.
 * @returns A branded `BlockId`.
 */
export function makeBlockId(raw: number): BlockId {
  return raw as BlockId;
}

/**
 * An opaque local-variable identifier within a single {@link MirBody}.
 *
 * Local `0` is conventionally the return-value slot; locals `1..argCount` are
 * the function parameters; remaining locals are temporaries introduced during
 * lowering.
 */
export type LocalId = number & { readonly __brand: "LocalId" };

/**
 * Construct a branded {@link LocalId}.
 *
 * @param raw - The raw local index.
 * @returns A branded `LocalId`.
 */
export function makeLocalId(raw: number): LocalId {
  return raw as LocalId;
}

/**
 * A single projection applied to a base {@link LocalId} to form a {@link Place}.
 *
 * Projections compose left-to-right: `Place.local` followed by each element of
 * `Place.projections` in order.
 */
export type Projection =
  | {
      readonly kind: "Field";
      readonly index: number;
      /**
       * Present ONLY when the field access was lowered through an
       * open-structural-record generic bound (Spec §4.5 anonymous
       * generic desugaring): `index` is then the BOUND RECORD's
       * canonical (alphabetical) index — a placeholder that is only
       * valid for a `StructRecord` layout — and `deferredName` carries
       * the source field name so monomorphization can recompute the
       * CONCRETE receiver type's field index (declaration order for
       * nominal structs) after the TypeVar is substituted. Bodies
       * carrying deferred projections are generic templates; the AMU
       * Sec5 codec round-trips the name for the defensible case where
       * one is nonetheless serialized.
       */
      readonly deferredName?: string;
    }
  | { readonly kind: "Deref" }
  | { readonly kind: "Index"; readonly offset: Operand }
  | { readonly kind: "Subslice"; readonly from: Operand; readonly to: Operand }
  | { readonly kind: "Downcast"; readonly variantIndex: number };

/**
 * A place: a base local optionally suffixed with projections.
 *
 * Per §14.1, a `Place` is a base local variable optionally suffixed with
 * projections (field access, deref, index).
 */
export interface Place {
  /** The base local variable. */
  readonly local: LocalId;
  /** Projections applied to the base local, in left-to-right order. */
  readonly projections: readonly Projection[];
}

/**
 * Construct a {@link Place} from a base local and projections.
 *
 * @param local       - The base local.
 * @param projections - Projections (defaults to none).
 * @returns A `Place`.
 */
export function place(local: LocalId, projections: readonly Projection[] = []): Place {
  return { local, projections };
}

/**
 * A compile-time constant carried inline in an {@link Operand}.
 *
 * The `type` field is the interned {@link TypeId} of the constant, which the
 * C code generator needs to emit correctly-typed C literals.
 *
 * Phase 7 item 1: every statically resolved direct callee is
 * {@link Constant} `GlobalRef`. `Int` constants are numeric values only —
 * never overloaded as DefId / Canonical ID carriers.
 *
 * In session MIR (CfgBuilder → MetaVm / C codegen), `GlobalRef.defId` is a
 * session {@link DefId}. In portable AMU Section 5 MIR, `GlobalRef.defId`
 * is a partitioned Spec §14.3.1 Canonical ID (Intrinsic / Local / Foreign).
 *
 * `Str` constants in portable AMU MIR may carry a Section 1 `StringIndex`
 * encoded as a decimal string prefixed with `#s` (writer/reader contract);
 * session MIR always carries the literal UTF-8 text.
 */
export type Constant =
  | { readonly kind: "Int"; readonly value: bigint; readonly type: TypeId }
  | { readonly kind: "Float"; readonly value: number; readonly type: TypeId }
  | { readonly kind: "Bool"; readonly value: boolean }
  | { readonly kind: "Char"; readonly value: number }
  | { readonly kind: "Null"; readonly type: TypeId }
  | { readonly kind: "Str"; readonly value: string; readonly type?: TypeId }
  | { readonly kind: "Bytes"; readonly value: Uint8Array }
  | { readonly kind: "GlobalRef"; readonly defId: DefId; readonly type: TypeId };

/**
 * An operand: either a use of a {@link Place} or an inline {@link Constant}.
 *
 * Per §14.1, `Call` instructions and `Branch` conditions consume `Operand`
 * values rather than raw `Place`s, so that constants can flow directly into
 * operations without a separate `Assign` of the constant to a temporary.
 */
export type Operand =
  | { readonly kind: "Use"; readonly place: Place }
  | { readonly kind: "Const"; readonly value: Constant };

/**
 * The set of binary arithmetic / comparison / logical operators in MIR.
 *
 * These map 1:1 onto the C code generator's expression lowering (§17). The
 * checked-arithmetic variants (`AddChecked`, `SubChecked`, `MulChecked`) carry
 * an explicit runtime overflow check that branches to a panic handler (§1.1).
 */
export type BinaryOp =
  | "Add"
  | "Sub"
  | "Mul"
  | "Div"
  | "Rem"
  | "AddChecked"
  | "SubChecked"
  | "MulChecked"
  | "WrapAdd"
  | "WrapSub"
  | "WrapMul"
  | "BitAnd"
  | "BitOr"
  | "BitXor"
  | "Shl"
  | "Shr"
  | "Eq"
  | "Ne"
  | "Lt"
  | "Le"
  | "Gt"
  | "Ge"
  | "And"
  | "Or";

/**
 * The set of unary operators in MIR.
 */
export type UnaryOp = "Neg" | "Not" | "BitNot";

/**
 * A right-hand-side value computed into a {@link Place} by an `Assign`
 * instruction.
 *
 * `Rvalue` is the algebra of pure computations in MIR. Side effects (calls,
 * borrows, drops) are separate {@link MirInstr} variants so that the borrow
 * checker and C code generator can reason about them precisely.
 */
export type Rvalue =
  | { readonly kind: "Use"; readonly operand: Operand }
  | {
      readonly kind: "BinOp";
      readonly op: BinaryOp;
      readonly lhs: Operand;
      readonly rhs: Operand;
      readonly type: TypeId;
    }
  | {
      readonly kind: "UnaryOp";
      readonly op: UnaryOp;
      readonly operand: Operand;
      readonly type: TypeId;
    }
  | { readonly kind: "Cast"; readonly operand: Operand; readonly type: TypeId }
  | { readonly kind: "Ref"; readonly place: Place; readonly mutable: boolean }
  | { readonly kind: "Ptr"; readonly place: Place }
  | { readonly kind: "Len"; readonly operand: Operand }
  | { readonly kind: "Discriminant"; readonly operand: Operand }
  | { readonly kind: "Aggregate"; readonly ty: TypeId; readonly fields: readonly Operand[] }
  | {
      readonly kind: "Repeat";
      readonly operand: Operand;
      readonly count: bigint;
      readonly type: TypeId;
    }
  | { readonly kind: "Null"; readonly type: TypeId };

/**
 * A single MIR instruction. This is the LITERAL set mandated by §14.1.
 *
 * Instructions are stored as flat arrays of fixed-width nodes inside AMU
 * Section 5 (§18.2). Variadic instructions (those carrying `Operand[]` or
 * `Projection[]`) encode an overflow count so the reader can consume the
 * subsequent $N$ contiguous nodes.
 */
export type MirInstr =
  | {
      readonly kind: "Assign";
      readonly place: Place;
      readonly rvalue: Rvalue;
      readonly span?: SourceSpan;
    }
  | {
      readonly kind: "Borrow";
      readonly dest: Place;
      readonly place: Place;
      readonly mode: "Shared" | "Unique";
      readonly span?: SourceSpan;
    }
  | { readonly kind: "Move"; readonly dest: Place; readonly src: Place; readonly span?: SourceSpan }
  | { readonly kind: "Copy"; readonly dest: Place; readonly src: Place; readonly span?: SourceSpan }
  | {
      readonly kind: "Call";
      readonly dest: Place;
      readonly func: Operand;
      readonly args: readonly Operand[];
      readonly next: BlockId;
      readonly unwind: BlockId | null;
      readonly span?: SourceSpan;
    }
  | { readonly kind: "Goto"; readonly target: BlockId; readonly span?: SourceSpan }
  | {
      readonly kind: "Branch";
      readonly cond: Operand;
      readonly then: BlockId;
      readonly else: BlockId;
      readonly span?: SourceSpan;
    }
  | { readonly kind: "Return"; readonly value: Operand; readonly span?: SourceSpan }
  | {
      readonly kind: "Drop";
      readonly place: Place;
      /**
       * Drop-elaboration guard (Spec §5.2 static drop
       * analysis): the raw `LocalId` of a Bool flag local that is `true`
       * when the dropped place has been MOVED FROM on the executing path
       * (the flag is reset at every re-initialization of the place). When
       * present, the C lowering skips the finalizer when the flag holds —
       * an unwinding or scope-exit drop of a conditionally-moved binding
       * must not finalize moved-from (possibly re-owned) storage.
       * `undefined` = unconditional drop (the place is never moved-from
       * in this body).
       */
      readonly guard?: LocalId;
      /**
       * Companion initialization guard for the drop-of-old-value
       * elaboration at reassignment coordinates (Plan line 2081): the
       * raw `LocalId` of a Bool flag local that is `true` when the place
       * HOLDS a live value on the executing path. Sticky (set at each
       * re-initialization, never reset). When present, the C lowering
       * runs the finalizer only when this flag holds — a reassignment's
       * old-value drop must not finalize never-initialized storage on
       * first-assignment paths.
       */
      readonly guardInitialized?: LocalId;
      readonly span?: SourceSpan;
    }
  | {
      readonly kind: "Suspend";
      readonly resumeBlock: BlockId;
      readonly shielded?: boolean;
      readonly span?: SourceSpan;
    };

/**
 * The discriminant string of a {@link MirInstr}.
 */
export type MirInstrKind = MirInstr["kind"];

/**
 * A declaration of a single local variable in a {@link MirBody}.
 *
 * `argCount` of the body's locals are function parameters (locals `1..argCount`,
 * with local `0` being the return slot).
 */
export interface LocalDecl {
  /** The local's identifier. */
  readonly id: LocalId;
  /** The interned type of the local. */
  readonly type: TypeId;
  /** Whether the local is mutable. */
  readonly mutable: boolean;
  /** The source span of the local's declaration, or undefined if synthetic. */
  readonly span?: SourceSpan;
  /**
   * The DefId of a top-level `static` global that this synthetic
   * local aliases (Master Plan §17.18).
   *
   * When non-`undefined`, this local is a compile-time alias for a
   * workspace `static` declaration. The MIR `Place` referring to this
   * local lowers in C to the raw global symbol (e.g.
   * `_aster_pkg__NAME`) rather than the usual `_l{index}` local name,
   * so `StaticGlobal = value` assignments emit a direct store to the
   * global. Reads of `static`/`const` globals continue to use
   * `Constant(GlobalRef)` operands; this field is only needed for
   * the assignment-target case (which requires a `Place`, not an
   * `Operand`).
   */
  readonly globalDefId?: DefId;
  /**
   * Optional closure-environment field mapping (Master Plan §17.7).
   *
   * When non-`undefined`, this local does NOT allocate its own C
   * storage. Instead, every `Place` referring to this local lowers
   * to `<envVarName>-><fieldName>` (a field of the closure's
   * environment struct). The local's declared `type` is the captured
   * variable's type (NOT `Ref<T>`); when `byReference` is `true`,
   * the env field's C type is `T*` and the C access needs a leading
   * `*` dereference — the CfgBuilder emits a `Deref` projection when
   * lowering access paths so the C codegen produces
   * `(*_c->_cap_<name>)` automatically.
   *
   * This field is set on locals created inside the closure body's
   * nested {@link CfgBuilder} for each captured variable name. The
   * enclosing function's MIR body never sees this field — its
   * capture temps live in their own distinct `LocalDecl`s (typed
   * `Ref<T>`) and feed the env-struct population statements emitted
   * by {@link CStmtLowering} at the placeholder Assign site.
   */
  readonly envMapping?: {
    /** The env-pointer variable name in scope at the use site (e.g. `_c`). */
    readonly envVarName: string;
    /** The env struct field name (e.g. `_cap_counter`). */
    readonly fieldName: string;
    /**
     * Whether the env field is a pointer to the captured value
     * (`true` for `ref`/`mut` captures per Master Plan §17.7) or
     * the captured value itself (`false` for `move fun` captures).
     */
    readonly byReference: boolean;
  };
}

/**
 * A control-flow block: a maximal straight-line sequence of {@link MirInstr}s ending
 * in a single terminator (`Goto`, `Branch`, `Return`, `Suspend`, or `Call`).
 */
export interface BasicBlock {
  /** The block's identifier. */
  readonly id: BlockId;
  /** The instructions in program order. */
  readonly instructions: readonly MirInstr[];
}

/**
 * A registered `defer` site in an async function body (Spec §7.4,
 * Master Plan §17.14).
 *
 * In async bodies, `defer expr` lowers its expression into a side block
 * that is deliberately unreachable from the entry block: the C-emitter
 * intercepts the block, registers its statements with the panic-unwind
 * machinery, and executes them immediately prior to the `DONE` state
 * and on the `CANCEL` branch (Master Plan §17.14). Synchronous bodies
 * also record sites (with `flagLocal`) so the C-emitter can register the
 * deferred statements with the §17.9 panic-unwind cleanup block; their
 * normal-path executions remain inline at each scope-exit path.
 */
export interface DeferSite {
  /** The side block holding the deferred expression's instructions. */
  readonly blockId: BlockId;
  /** The source span of the `defer` expression. */
  readonly span?: SourceSpan;
  /**
   * The completion-flag local for a SYNCHRONOUS defer site (Spec §7.4
   * "defer runs on ... panic unwinding" / Master Plan §17.9).
   *
   * Sync defers execute inline on every normal scope-exit path AND from
   * the function's panic-unwind cleanup block. The flag local makes the
   * two paths mutually exclusive (each defer runs exactly once): the
   * builder emits `flag = false` where the `defer` statement executes
   * (re-arming it on loop re-entry), `flag = true` after each inline
   * execution, and the cleanup block guards the registered text with
   * `if (!flag) { ...; flag = true; }`. Absent for async sites (§17.14
   * poll-path defers have no inline copies and need no flag).
   */
  readonly flagLocal?: LocalId;
}

/**
 * The fully-lowered body of a single function: its locals and control-flow blocks.
 *
 * Convention: local `0` is the return slot; locals `1..argCount` are the
 * function's parameters; remaining locals are temporaries. Block `0` is the
 * entry block.
 */
export interface MirBody {
  /** All local declarations, indexed by {@link LocalId}. */
  readonly locals: readonly LocalDecl[];
  /** The number of parameter locals (excluding the return slot at local 0). */
  readonly argCount: number;
  /** All control-flow blocks, indexed by {@link BlockId}. */
  readonly blocks: readonly BasicBlock[];
  /**
   * `defer` side blocks recorded for async bodies (Master Plan §17.14).
   * Present only for bodies that lower at least one async `defer`.
   * These blocks are unreachable from the entry by construction; the
   * C-emitter consumes their instructions as deferred-cleanup
   * statements instead of emitting them inline.
   */
  readonly deferSites?: readonly DeferSite[];
}

/**
 * A fully type-checked, un-monomorphized generic function in MIR.
 *
 * This is the unit stored in AMU Section 5 (§18.2). The `body` is `null` for
 * extern / foreign declarations that have no local MIR.
 */
/**
 * One captured variable of a closure, in the Section 5 trailer.
 *
 * TypeIds are session ids before the AMU write and type-table indices
 * inside the serialized block.
 */
export interface AmuClosureCapture {
  readonly name: string;
  readonly captureLocalId: number;
  readonly typeId: number;
  readonly byReference: boolean;
  /** `0` shared, `1` unique. */
  readonly mode: number;
}

/**
 * Closure metadata stored with a function's Section 5 MIR.
 *
 * The body itself only contains the placeholder null assignment. Codegen
 * replaces that assignment from this record (Master Plan §17.7).
 */
export interface AmuClosureRecord {
  readonly closureIndex: number;
  readonly closureLocalId: number;
  readonly moveCapture: boolean;
  readonly paramTypeIds: readonly number[];
  readonly returnTypeId: number;
  readonly raisesTypeIds: readonly number[];
  readonly captures: readonly AmuClosureCapture[];
  readonly body: MirBody;
  readonly nested: readonly AmuClosureRecord[];
}

export interface MirFunction {
  /** The function's canonical {@link DefId}. */
  readonly defId: DefId;
  /** The function's interned signature type. */
  readonly signatureType: TypeId;
  /** The lowered MIR body, or `null` for extern declarations. */
  readonly body: MirBody | null;
  /**
   * Closure sites for this function. Present on AMU-round-tripped MIR.
   * Absent on MIR that was lowered from source in this session.
   */
  readonly closures?: readonly AmuClosureRecord[];
}

/**
 * The aggregate MIR module: the complete in-memory representation of a single
 * compiled package's generic MIR, ready to be serialized by {@link AmuWriter}
 * or read back by {@link AmuReader}.
 *
 * This is the unit that flows through the `mir_of_module(ModuleId)` query
 * (§14.10) and is the source of truth for the 6-section `.amu` file.
 *
 * The AMU record types ({@link AmuExportEntry}, {@link AmuConformanceEntry},
 * etc.) and the binary-layout constants ({@link AMU_MAGIC},
 * {@link AMU_IR_BLOCK_SENTINEL}, {@link AMU_CURRENT_VERSION}) are imported from
 * `amu/AmuFormat.ts` and re-exported here for compiler-internal convenience.
 */
export interface MirModule {
  /** The 64-bit Package Identity Hash (Merkle root lock, §14.6.5). */
  readonly moduleHash: bigint;
  /** The compiler compatibility version. */
  readonly version: number;
  /** The deduplicated, alphabetically-sorted string pool (Section 1 contents). */
  readonly strings: readonly string[];
  /** The dependency manifest (Section 2). */
  readonly dependencies: readonly AmuDependencyEntry[];
  /** The foreign symbol table (adjacent to Section 2). */
  readonly foreignSymbols: readonly AmuForeignSymbolEntry[];
  /** The export interface (Section 3). */
  readonly exports: readonly AmuExportEntry[];
  /** The conformance manifest (Section 4). */
  readonly conformances: readonly AmuConformanceEntry[];
  /**
   * Signature/bounds contract blobs for Section 5 (kind = signature).
   *
   * Before {@link writeAmu}, each export's `signatureOffset` is an index into
   * this array (or `0` when unused). After write/read, offsets are absolute
   * file byte offsets per Spec §14.3.1.
   */
  readonly signatureBlobs: readonly AmuSignatureBlob[];
  /**
   * Typed IR blocks for Section 5 (kind = MIR): const/meta/generic/@inline
   * functions and the initializer of every const/static item. Ordinary
   * functions use the IR sentinel in Section 3.
   *
   * Before write, each export's `irBlockOffset` is an index into this array
   * or {@link AMU_IR_BLOCK_SENTINEL}. After write/read, absolute offsets.
   *
   * TypeIds inside `irBlocks[i]` are dense indices into `irTypeTables[i]`
   * (portable across cold boots), not session {@link TypeId}s.
   */
  readonly irBlocks: readonly MirFunction[];
  /**
   * Parallel portable type tables for {@link irBlocks}: same length, where
   * `irBlocks[i]` TypeIds are indices into `irTypeTables[i]`.
   */
  readonly irTypeTables: readonly (readonly AmuTypeNode[])[];
  /** The query dependency graph (Section 6). */
  readonly queryEdges: readonly AmuQueryEdge[];
}
