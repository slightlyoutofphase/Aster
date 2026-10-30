/**
 * @file AmuReader.ts
 * @module asterc.amu.reader
 *
 * Zero-allocation mmap-style binary reader for `.amu` files.
 *
 * Per §18.3, the reader simulates native `mmap` performance:
 *  - Reads the `.amu` binary directly into a single Node.js `Buffer`.
 *  - Wraps the `Buffer` in a native `DataView`.
 *  - All identifier resolutions, export queries, and Conformance Environment
 *    searches are executed directly over the `DataView` via zero-allocation
 *    byte math (e.g. `dataView.getUint32(offset)`), searching the sorted
 *    arrays via binary search.
 *
 * The reader MUST NOT parse the entire `.amu` file into a JSON-like object
 * tree. It only deserializes a specific MIR Block (Section 5) on-demand when
 * the Query Engine actively executes `monomorphize`, `ctfe_eval`, or
 * `expand_macro` queries over it.
 *
 * The MIR bytecode decoder in this module mirrors the encoder in
 * `AmuWriter.ts` byte-for-byte.
 */

import {
  AMU_CONFORMANCE_ENTRY_SIZE,
  AMU_DEPENDENCY_ENTRY_SIZE,
  AMU_EXPORT_ENTRY_SIZE,
  AMU_FOREIGN_SYMBOL_ENTRY_SIZE,
  AMU_HEADER_SIZE,
  AMU_IR_BLOCK_SENTINEL,
  AMU_ITEM_KIND_FROM_BYTE,
  AMU_MAGIC,
  AMU_QUERY_EDGE_SIZE,
  AMU_MIR_NODE_SIZE,
  AMU_SEC5_KIND_MIR,
  AMU_SEC5_KIND_SIGNATURE,
  type AmuAttributeEntry,
  type AmuConformanceEntry,
  type AmuDependencyEntry,
  type AmuExportEntry,
  type AmuForeignSymbolEntry,
  type AmuFnGenericParamEntry,
  type AmuFunKind,
  type AmuHeader,
  type AmuItemKind,
  type AmuPackageCapabilities,
  type AmuQueryEdge,
  type AmuSigField,
  type AmuSigLayout,
  type AmuSigParam,
  type AmuSignatureBlob,
  type AmuSignatureContract,
  type AmuTypeNode,
  type AmuVisibility,
  type AmuWhereClause,
  decodeAmuVisibilityByte,
} from "./AmuFormat";
import {
  type AmuClosureRecord,
  type BasicBlock,
  type BinaryOp,
  type BlockId,
  type DeferSite,
  makeBlockId,
  makeLocalId,
  type LocalDecl,
  type MirBody,
  type MirFunction,
  type MirInstr,
  type MirModule,
  type Operand,
  type Place,
  type Projection,
  type Rvalue,
  type UnaryOp,
} from "../mir/MirNodes";
import { makeDefId } from "../common/Symbol";
import { makeTypeId } from "../common/Types";
import { notFound, type NotFound, type LookupResult, ok } from "../common/Result";
import { createHash } from "node:crypto";

/** MirInstr kind opcodes (mirror of AmuWriter). */
const INSTR_OP_FROM_BYTE: ReadonlyMap<number, MirInstr["kind"]> = new Map([
  [0x01, "Assign"],
  [0x02, "Borrow"],
  [0x03, "Move"],
  [0x04, "Copy"],
  [0x05, "Call"],
  [0x06, "Goto"],
  [0x07, "Branch"],
  [0x08, "Return"],
  [0x09, "Drop"],
  [0x0a, "Suspend"],
]);

/** BinaryOp opcode lookup (mirror of AmuWriter). */
const BINARY_OP_FROM_BYTE: ReadonlyMap<number, BinaryOp> = new Map([
  [0x01, "Add"],
  [0x02, "Sub"],
  [0x03, "Mul"],
  [0x04, "Div"],
  [0x05, "Rem"],
  [0x06, "AddChecked"],
  [0x07, "SubChecked"],
  [0x08, "MulChecked"],
  [0x09, "BitAnd"],
  [0x0a, "BitOr"],
  [0x0b, "BitXor"],
  [0x0c, "Shl"],
  [0x0d, "Shr"],
  [0x0e, "Eq"],
  [0x0f, "Ne"],
  [0x10, "Lt"],
  [0x11, "Le"],
  [0x12, "Gt"],
  [0x13, "Ge"],
  [0x14, "And"],
  [0x15, "Or"],
  [0x16, "WrapAdd"],
  [0x17, "WrapSub"],
  [0x18, "WrapMul"],
]);

/** UnaryOp opcode lookup (mirror of AmuWriter). */
const UNARY_OP_FROM_BYTE: ReadonlyMap<number, UnaryOp> = new Map([
  [0x01, "Neg"],
  [0x02, "Not"],
  [0x03, "BitNot"],
]);

/**
 * A sequential byte-source used while decoding AMU sections. Wraps a
 * `DataView` and tracks a read cursor.
 */
class ByteSource {
  /** The underlying data view. */
  private readonly view: DataView;
  /** The current read position. */
  private pos: number;

  /**
   * Construct a `ByteSource` over a buffer.
   *
   * @param buf  - The buffer.
   * @param start - The starting offset.
   */
  public constructor(buf: Uint8Array, start: number = 0) {
    this.view = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
    this.pos = start;
  }

  /**
   * The current read position.
   */
  public get position(): number {
    return this.pos;
  }

  /**
   * Bytes remaining from the cursor to the end of the buffer.
   */
  public get remaining(): number {
    return this.view.byteLength - this.pos;
  }

  /**
   * Advance the cursor by `n` bytes.
   *
   * @param n - The number of bytes to skip.
   */
  public skip(n: number): void {
    this.pos += n;
  }

  /**
   * Read a single unsigned byte.
   *
   * @returns The byte value.
   */
  public readU8(): number {
    const v: number = this.view.getUint8(this.pos);
    this.pos += 1;
    return v;
  }

  /**
   * Read a little-endian unsigned 32-bit integer.
   *
   * @returns The value.
   */
  public readU32(): number {
    const v: number = this.view.getUint32(this.pos, true);
    this.pos += 4;
    return v;
  }

  /**
   * Read a little-endian signed 32-bit integer.
   *
   * @returns The value.
   */
  public readI32(): number {
    const v: number = this.view.getInt32(this.pos, true);
    this.pos += 4;
    return v;
  }

  /**
   * Read a little-endian unsigned 64-bit integer as a `bigint`.
   *
   * @returns The value.
   */
  public readU64(): bigint {
    const v: bigint = this.view.getBigUint64(this.pos, true);
    this.pos += 8;
    return v;
  }

  /**
   * Read a little-endian signed 64-bit integer as a `bigint`.
   *
   * @returns The value.
   */
  public readI64(): bigint {
    const v: bigint = this.view.getBigInt64(this.pos, true);
    this.pos += 8;
    return v;
  }

  /**
   * Read a little-endian IEEE-754 double.
   *
   * @returns The value.
   */
  public readF64(): number {
    const v: number = this.view.getFloat64(this.pos, true);
    this.pos += 8;
    return v;
  }

  /**
   * Read `n` raw bytes.
   *
   * @param n - The number of bytes.
   * @returns A view into the underlying buffer.
   */
  public readBytes(n: number): Uint8Array {
    const slice: Uint8Array = new Uint8Array(this.view.buffer, this.view.byteOffset + this.pos, n);
    this.pos += n;
    return slice;
  }

  /**
   * Read a null-terminated UTF-8 string.
   *
   * @returns The decoded string.
   */
  public readCString(): string {
    let end: number = this.pos;
    while (end < this.view.byteLength && this.view.getUint8(end) !== 0) {
      end += 1;
    }
    const slice: Uint8Array = new Uint8Array(
      this.view.buffer,
      this.view.byteOffset + this.pos,
      end - this.pos,
    );
    this.pos = end + 1;
    return new TextDecoder().decode(slice);
  }

  /**
   * The total length of the underlying buffer.
   */
  public get length(): number {
    return this.view.byteLength;
  }

  /**
   * Access the underlying DataView (for binary-search helpers).
   */
  public get dataView(): DataView {
    return this.view;
  }
}

/** Fixed-node kinds (must match AmuWriter). */
const NODE_KIND_INSTR: number = 0x01;
const NODE_KIND_LOCAL: number = 0x03;
const NODE_KIND_BLOCK_HDR: number = 0x04;

/**
 * One decoded fixed-width MIR node (Phase 8 item 7).
 */
interface MirNodeView {
  readonly kind: number;
  readonly opcode: number;
  readonly overflow: number;
  readonly a: number;
  readonly b: number;
  readonly c: number;
}

/**
 * Read one 16-byte MIR node.
 *
 * @param src - Byte source.
 * @returns `LookupResult<MirNodeView>` — succeeds with the node view, or
 *   fails with `NotFound` if the source is truncated.
 */
function readMirNode(src: ByteSource): LookupResult<MirNodeView> {
  if (src.remaining < AMU_MIR_NODE_SIZE) {
    return notFound<MirNodeView>();
  }
  const kind: number = src.readU8();
  const opcode: number = src.readU8();
  const overflowLo: number = src.readU8();
  const overflowHi: number = src.readU8();
  const overflow: number = overflowLo | (overflowHi << 8);
  const a: number = src.readU32();
  const b: number = src.readU32();
  const c: number = src.readU32();
  return ok<MirNodeView, NotFound>({ kind, opcode, overflow, a, b, c });
}

/**
 * Cursor over a flat MIR node array for structured decode (Phase 8 item 8).
 */
class MirNodeCursor {
  private readonly nodes: readonly MirNodeView[];
  private idx: number = 0;

  public constructor(nodes: readonly MirNodeView[]) {
    this.nodes = nodes;
  }

  public get remaining(): number {
    return this.nodes.length - this.idx;
  }

  public take(): LookupResult<MirNodeView> {
    if (this.idx >= this.nodes.length) {
      return notFound<MirNodeView>();
    }
    const n = this.nodes[this.idx]!;
    this.idx += 1;
    return ok<MirNodeView, NotFound>(n);
  }

  public takeN(n: number): MirNodeView[] {
    const out: MirNodeView[] = [];
    for (let i: number = 0; i < n; i++) {
      const v = this.take();
      if (!v.ok) {
        break;
      }
      out.push(v.value);
    }
    return out;
  }
}

/**
 * Decode an operand starting at the current cursor position.
 *
 * @param cur - Node cursor.
 * @returns `LookupResult<Operand>` — succeeds with the decoded operand, or
 *   fails with `NotFound` on a truncated or structurally invalid node
 *   sequence. Corrupt payloads MUST fail here rather than decode to a
 *   fabricated value: a silently-wrong operand would flow into MIR and
 *   produce silently-wrong generated code.
 */
function decodeOperandFromNodes(cur: MirNodeCursor): LookupResult<Operand> {
  const headResult = cur.take();
  if (!headResult.ok) {
    return notFound<Operand>();
  }
  const head: MirNodeView = headResult.value;
  if (head.opcode === 0x20) {
    // Place use: a=local, b=projCount, overflow=proj nodes.
    const projNodes = cur.takeN(head.overflow);
    const projectionsRes = decodeProjectionsFromNodes(projNodes);
    if (!projectionsRes.ok) {
      return notFound<Operand>();
    }
    return ok<Operand, NotFound>({
      kind: "Use",
      place: { local: makeLocalId(head.a), projections: projectionsRes.value },
    });
  }
  // Const kinds 0x30–0x37.
  switch (head.opcode) {
    case 0x30: {
      const lo = BigInt(head.b >>> 0);
      const hiRaw = head.c >>> 0;
      const sign = (hiRaw & 0x8000_0000) !== 0 ? -1n : 1n;
      const hi = BigInt(hiRaw & 0x7fff_ffff);
      const magnitude = lo | (hi << 32n);
      return ok<Operand, NotFound>({
        kind: "Const",
        value: { kind: "Int", value: sign * magnitude, type: makeTypeId(head.a) },
      });
    }
    case 0x31: {
      const buf = new ArrayBuffer(8);
      const view = new DataView(buf);
      view.setUint32(0, head.b, true);
      view.setUint32(4, head.c, true);
      return ok<Operand, NotFound>({
        kind: "Const",
        value: { kind: "Float", value: view.getFloat64(0, true), type: makeTypeId(head.a) },
      });
    }
    case 0x32:
      return ok<Operand, NotFound>({
        kind: "Const",
        value: { kind: "Bool", value: head.a !== 0 },
      });
    case 0x33:
      return ok<Operand, NotFound>({ kind: "Const", value: { kind: "Char", value: head.a } });
    case 0x34:
      return ok<Operand, NotFound>({
        kind: "Const",
        value: { kind: "Null", type: makeTypeId(head.a) },
      });
    case 0x35: {
      if (head.b === 1) {
        // StringIndex form `#sN`.
        return ok<Operand, NotFound>({
          kind: "Const",
          value: { kind: "Str", value: `#s${head.a}` },
        });
      }
      const payload = cur.takeN(head.overflow);
      const bytes: number[] = [];
      const total = head.a;
      for (const n of payload) {
        const slots = [n.a, n.b, n.c];
        for (const s of slots) {
          bytes.push(s & 0xff, (s >>> 8) & 0xff, (s >>> 16) & 0xff, (s >>> 24) & 0xff);
        }
      }
      const sliced = new Uint8Array(bytes.slice(0, total));
      return ok<Operand, NotFound>({
        kind: "Const",
        value: { kind: "Str", value: new TextDecoder().decode(sliced) },
      });
    }
    case 0x36: {
      const payload = cur.takeN(head.overflow);
      const bytes: number[] = [];
      const total = head.a;
      for (const n of payload) {
        const slots = [n.a, n.b, n.c];
        for (const s of slots) {
          bytes.push(s & 0xff, (s >>> 8) & 0xff, (s >>> 16) & 0xff, (s >>> 24) & 0xff);
        }
      }
      return ok<Operand, NotFound>({
        kind: "Const",
        value: { kind: "Bytes", value: new Uint8Array(bytes.slice(0, total)) },
      });
    }
    case 0x37:
      return ok<Operand, NotFound>({
        kind: "Const",
        value: {
          kind: "GlobalRef",
          defId: makeDefId(head.b),
          type: makeTypeId(head.a),
        },
      });
    default:
      // Unknown constant opcode: the payload is corrupt or written by an
      // incompatible producer. Fail loudly (the caller rejects the cache
      // chunk and recompiles from source) instead of fabricating a value.
      return notFound<Operand>();
  }
}

/**
 * Decode projections from a flat overflow-node sequence.
 *
 * @param nodes - Projection nodes.
 * @returns `LookupResult<Projection[]>` — succeeds with the projection list,
 *   or fails with `NotFound` on an unknown projection opcode or a corrupt
 *   nested operand. Silently dropping an unknown projection would change
 *   the projected place (e.g. lose a `Deref`) and yield wrong code.
 */
function decodeProjectionsFromNodes(nodes: readonly MirNodeView[]): LookupResult<Projection[]> {
  const cur = new MirNodeCursor(nodes);
  const out: Projection[] = [];
  while (cur.remaining > 0) {
    const headResult = cur.take();
    if (!headResult.ok) {
      return notFound<Projection[]>();
    }
    const head: MirNodeView = headResult.value;
    switch (head.opcode) {
      case 0x40:
        out.push({ kind: "Field", index: head.a });
        break;
      case 0x41:
        out.push({ kind: "Deref" });
        break;
      case 0x42: {
        const nested = new MirNodeCursor(cur.takeN(head.overflow));
        const offsetRes = decodeOperandFromNodes(nested);
        if (!offsetRes.ok) {
          return notFound<Projection[]>();
        }
        out.push({ kind: "Index", offset: offsetRes.value });
        break;
      }
      case 0x43: {
        const nestedNodes = cur.takeN(head.overflow);
        const nested = new MirNodeCursor(nestedNodes);
        const fromRes = decodeOperandFromNodes(nested);
        if (!fromRes.ok) {
          return notFound<Projection[]>();
        }
        const toRes = decodeOperandFromNodes(nested);
        if (!toRes.ok) {
          return notFound<Projection[]>();
        }
        out.push({ kind: "Subslice", from: fromRes.value, to: toRes.value });
        break;
      }
      case 0x44:
        out.push({ kind: "Downcast", variantIndex: head.a });
        break;
      default:
        return notFound<Projection[]>();
    }
  }
  return ok<Projection[], NotFound>(out);
}

/**
 * Decode a place from nodes.
 *
 * @param cur - Cursor.
 * @returns `LookupResult<Place>` — succeeds with the decoded place, or fails
 *   with `NotFound` when the head node is missing or not a place node.
 *   Fabricating a local-0 place here would silently redirect every access
 *   through the corrupt place to the wrong local.
 */
function decodePlaceFromNodes(cur: MirNodeCursor): LookupResult<Place> {
  const headResult = cur.take();
  if (!headResult.ok || headResult.value.opcode !== 0x50) {
    return notFound<Place>();
  }
  const head: MirNodeView = headResult.value;
  const projNodes = cur.takeN(head.overflow);
  const projectionsRes = decodeProjectionsFromNodes(projNodes);
  if (!projectionsRes.ok) {
    return notFound<Place>();
  }
  return ok<Place, NotFound>({
    local: makeLocalId(head.a),
    projections: projectionsRes.value,
  });
}

/**
 * Decode an rvalue from nodes.
 *
 * @param cur - Cursor.
 * @returns `LookupResult<Rvalue>` — succeeds with the decoded rvalue, or
 *   fails with `NotFound` on a truncated or structurally invalid node
 *   sequence (including unknown rvalue / BinOp / UnaryOp opcodes).
 *   Fabricating a default rvalue (e.g. `Null` or substituting `Add` for
 *   an unknown operator) would silently change program semantics.
 */
function decodeRvalueFromNodes(cur: MirNodeCursor): LookupResult<Rvalue> {
  const headResult = cur.take();
  if (!headResult.ok) {
    return notFound<Rvalue>();
  }
  const head: MirNodeView = headResult.value;
  switch (head.opcode) {
    case 0x10: {
      const nested = new MirNodeCursor(cur.takeN(head.overflow));
      const operandRes = decodeOperandFromNodes(nested);
      if (!operandRes.ok) {
        return notFound<Rvalue>();
      }
      return ok<Rvalue, NotFound>({ kind: "Use", operand: operandRes.value });
    }
    case 0x11: {
      const nested = new MirNodeCursor(cur.takeN(head.overflow));
      const lhsRes = decodeOperandFromNodes(nested);
      if (!lhsRes.ok) {
        return notFound<Rvalue>();
      }
      const rhsRes = decodeOperandFromNodes(nested);
      if (!rhsRes.ok) {
        return notFound<Rvalue>();
      }
      const opResolved: BinaryOp | undefined = BINARY_OP_FROM_BYTE.get(head.a);
      if (opResolved === undefined) {
        return notFound<Rvalue>();
      }
      return ok<Rvalue, NotFound>({
        kind: "BinOp",
        op: opResolved,
        lhs: lhsRes.value,
        rhs: rhsRes.value,
        type: makeTypeId(head.b),
      });
    }
    case 0x12: {
      const nested = new MirNodeCursor(cur.takeN(head.overflow));
      const operandRes = decodeOperandFromNodes(nested);
      if (!operandRes.ok) {
        return notFound<Rvalue>();
      }
      const opResolved: UnaryOp | undefined = UNARY_OP_FROM_BYTE.get(head.a);
      if (opResolved === undefined) {
        return notFound<Rvalue>();
      }
      return ok<Rvalue, NotFound>({
        kind: "UnaryOp",
        op: opResolved,
        operand: operandRes.value,
        type: makeTypeId(head.b),
      });
    }
    case 0x13: {
      const nested = new MirNodeCursor(cur.takeN(head.overflow));
      const operandRes = decodeOperandFromNodes(nested);
      if (!operandRes.ok) {
        return notFound<Rvalue>();
      }
      return ok<Rvalue, NotFound>({
        kind: "Cast",
        operand: operandRes.value,
        type: makeTypeId(head.a),
      });
    }
    case 0x14: {
      const nested = new MirNodeCursor(cur.takeN(head.overflow));
      const placeRes = decodePlaceFromNodes(nested);
      if (!placeRes.ok) {
        return notFound<Rvalue>();
      }
      return ok<Rvalue, NotFound>({
        kind: "Ref",
        place: placeRes.value,
        mutable: head.a !== 0,
      });
    }
    case 0x15: {
      const nested = new MirNodeCursor(cur.takeN(head.overflow));
      const placeRes = decodePlaceFromNodes(nested);
      if (!placeRes.ok) {
        return notFound<Rvalue>();
      }
      return ok<Rvalue, NotFound>({ kind: "Ptr", place: placeRes.value });
    }
    case 0x16: {
      const nested = new MirNodeCursor(cur.takeN(head.overflow));
      const operandRes = decodeOperandFromNodes(nested);
      if (!operandRes.ok) {
        return notFound<Rvalue>();
      }
      return ok<Rvalue, NotFound>({ kind: "Len", operand: operandRes.value });
    }
    case 0x17: {
      const nested = new MirNodeCursor(cur.takeN(head.overflow));
      const operandRes = decodeOperandFromNodes(nested);
      if (!operandRes.ok) {
        return notFound<Rvalue>();
      }
      return ok<Rvalue, NotFound>({ kind: "Discriminant", operand: operandRes.value });
    }
    case 0x18: {
      const nested = new MirNodeCursor(cur.takeN(head.overflow));
      const fields: Operand[] = [];
      for (let i = 0; i < head.b && nested.remaining > 0; i++) {
        const fieldRes = decodeOperandFromNodes(nested);
        if (!fieldRes.ok) {
          return notFound<Rvalue>();
        }
        fields.push(fieldRes.value);
      }
      return ok<Rvalue, NotFound>({ kind: "Aggregate", ty: makeTypeId(head.a), fields });
    }
    case 0x19: {
      const nested = new MirNodeCursor(cur.takeN(head.overflow));
      const count = BigInt(head.b >>> 0) | (BigInt(head.c >>> 0) << 32n);
      const operandRes = decodeOperandFromNodes(nested);
      if (!operandRes.ok) {
        return notFound<Rvalue>();
      }
      return ok<Rvalue, NotFound>({
        kind: "Repeat",
        operand: operandRes.value,
        count,
        type: makeTypeId(head.a),
      });
    }
    case 0x1a:
      return ok<Rvalue, NotFound>({ kind: "Null", type: makeTypeId(head.a) });
    default:
      // Unknown rvalue opcode: corrupt or incompatible payload. Fail
      // loudly rather than decoding to a fabricated `Null` rvalue.
      return notFound<Rvalue>();
  }
}

/**
 * Decode one instruction (primary + overflow) from a cursor.
 *
 * @param cur - Cursor positioned on INSTR node.
 * @returns `LookupResult<MirInstr>` — succeeds with the decoded
 *   instruction, or fails with `NotFound` if the cursor is exhausted or
 *   the head node is not an INSTR node.
 */
function decodeInstrFromNodes(cur: MirNodeCursor): LookupResult<MirInstr> {
  const headResult = cur.take();
  if (!headResult.ok || headResult.value.kind !== NODE_KIND_INSTR) {
    return notFound<MirInstr>();
  }
  const head: MirNodeView = headResult.value;
  const kind: MirInstr["kind"] | undefined = INSTR_OP_FROM_BYTE.get(head.opcode);
  if (kind === undefined) {
    // Unknown instruction opcode: corrupt or incompatible payload. Fail
    // loudly rather than fabricating a `Goto(0)` — a fabricated block-0
    // back-edge would silently turn straight-line code into an infinite
    // loop in the generated C.
    return notFound<MirInstr>();
  }
  const overflowNodes = cur.takeN(head.overflow);
  const nested = new MirNodeCursor(overflowNodes);
  switch (kind) {
    case "Assign": {
      const placeRes = decodePlaceFromNodes(nested);
      if (!placeRes.ok) {
        return notFound<MirInstr>();
      }
      const rvalueRes = decodeRvalueFromNodes(nested);
      if (!rvalueRes.ok) {
        return notFound<MirInstr>();
      }
      return ok<MirInstr, NotFound>({
        kind: "Assign",
        place: placeRes.value,
        rvalue: rvalueRes.value,
      });
    }
    case "Borrow": {
      const destRes = decodePlaceFromNodes(nested);
      if (!destRes.ok) {
        return notFound<MirInstr>();
      }
      const placeRes = decodePlaceFromNodes(nested);
      if (!placeRes.ok) {
        return notFound<MirInstr>();
      }
      return ok<MirInstr, NotFound>({
        kind: "Borrow",
        dest: destRes.value,
        place: placeRes.value,
        mode: head.a !== 0 ? "Unique" : "Shared",
      });
    }
    case "Move": {
      const destRes = decodePlaceFromNodes(nested);
      if (!destRes.ok) {
        return notFound<MirInstr>();
      }
      const srcRes = decodePlaceFromNodes(nested);
      if (!srcRes.ok) {
        return notFound<MirInstr>();
      }
      return ok<MirInstr, NotFound>({ kind: "Move", dest: destRes.value, src: srcRes.value });
    }
    case "Copy": {
      const destRes = decodePlaceFromNodes(nested);
      if (!destRes.ok) {
        return notFound<MirInstr>();
      }
      const srcRes = decodePlaceFromNodes(nested);
      if (!srcRes.ok) {
        return notFound<MirInstr>();
      }
      return ok<MirInstr, NotFound>({ kind: "Copy", dest: destRes.value, src: srcRes.value });
    }
    case "Call": {
      // First overflow node is layout header.
      const layoutResult = nested.take();
      const destLen = layoutResult.ok ? layoutResult.value.a : 0;
      const funcLen = layoutResult.ok ? layoutResult.value.b : 0;
      const destNodes = nested.takeN(destLen);
      const funcNodes = nested.takeN(funcLen);
      const argNodes = nested.takeN(nested.remaining);
      const destRes = decodePlaceFromNodes(new MirNodeCursor(destNodes));
      if (!destRes.ok) {
        return notFound<MirInstr>();
      }
      const funcRes = decodeOperandFromNodes(new MirNodeCursor(funcNodes));
      if (!funcRes.ok) {
        return notFound<MirInstr>();
      }
      const argCur = new MirNodeCursor(argNodes);
      const argc = (head.b >>> 8) & 0xff;
      const args: Operand[] = [];
      for (let i = 0; i < argc && argCur.remaining > 0; i++) {
        const argRes = decodeOperandFromNodes(argCur);
        if (!argRes.ok) {
          return notFound<MirInstr>();
        }
        args.push(argRes.value);
      }
      const unwindFlag = head.b & 0xff;
      const unwind: BlockId | null = unwindFlag === 0 ? null : makeBlockId(head.c);
      return ok<MirInstr, NotFound>({
        kind: "Call",
        dest: destRes.value,
        func: funcRes.value,
        args,
        next: makeBlockId(head.a),
        unwind,
      });
    }
    case "Goto":
      return ok<MirInstr, NotFound>({ kind: "Goto", target: makeBlockId(head.a) });
    case "Branch": {
      const condRes = decodeOperandFromNodes(nested);
      if (!condRes.ok) {
        return notFound<MirInstr>();
      }
      return ok<MirInstr, NotFound>({
        kind: "Branch",
        cond: condRes.value,
        then: makeBlockId(head.a),
        else: makeBlockId(head.b),
      });
    }
    case "Return": {
      const valueRes = decodeOperandFromNodes(nested);
      if (!valueRes.ok) {
        return notFound<MirInstr>();
      }
      return ok<MirInstr, NotFound>({ kind: "Return", value: valueRes.value });
    }
    case "Drop": {
      const placeRes = decodePlaceFromNodes(nested);
      if (!placeRes.ok) {
        return notFound<MirInstr>();
      }
      // Slots `a` / `b` restore the drop-elaboration guards written by
      // AmuWriter's Drop encoder (raw id + 1; 0 = absent) — see the
      // mirror comment there.
      const movedGuardRaw: number = head.a >>> 0;
      const initGuardRaw: number = head.b >>> 0;
      const instrRes: MirInstr = {
        kind: "Drop",
        place: placeRes.value,
        ...(movedGuardRaw > 0 ? { guard: makeLocalId(movedGuardRaw - 1) } : {}),
        ...(initGuardRaw > 0 ? { guardInitialized: makeLocalId(initGuardRaw - 1) } : {}),
      };
      return ok<MirInstr, NotFound>(instrRes);
    }
    case "Suspend":
      // Slot `b` restores the cancellation-shielding flag (Spec §12.3)
      // written by AmuWriter's Suspend encoder; see the mirror comment there.
      if (head.b !== 0) {
        return ok<MirInstr, NotFound>({
          kind: "Suspend",
          resumeBlock: makeBlockId(head.a),
          shielded: true,
        });
      }
      return ok<MirInstr, NotFound>({ kind: "Suspend", resumeBlock: makeBlockId(head.a) });
    default: {
      const _e: never = kind;
      void _e;
      return notFound<MirInstr>();
    }
  }
}

/**
 * Decode a {@link MirBody} from fixed-width 16-byte nodes (Phase 8 items 7–8).
 *
 * Validates block payload lengths, node counts, and overflow counts. Any
 * validation failure fails the whole body decode: a partially-decoded body
 * (truncated block, missing terminator, silently-emptied locals) would
 * produce silently-wrong generated code downstream.
 *
 * Async `defer` sites (Spec §7.4 / Master Plan §17.14) are reconstructed
 * from the BLOCK_HDR `c`-slot flag written by {@link encodeBody} in
 * AmuWriter; `MirBody.deferSites` is only set when at least one flag is
 * present, matching the writer's omission of the field for defer-free
 * bodies.
 *
 * @param src - The byte source.
 * @returns `LookupResult<MirBody>` — succeeds with the decoded body, or
 *   fails with `NotFound` on hard validation failure.
 */
function decodeBody(src: ByteSource): LookupResult<MirBody> {
  const localCount: number = src.readU32();
  const locals: LocalDecl[] = [];
  for (let i: number = 0; i < localCount; i++) {
    const nResult = readMirNode(src);
    if (!nResult.ok || nResult.value.kind !== NODE_KIND_LOCAL) {
      return notFound<MirBody>();
    }
    const n: MirNodeView = nResult.value;
    locals.push({
      id: makeLocalId(n.a),
      type: makeTypeId(n.b),
      mutable: n.c !== 0,
    });
  }
  const argCount: number = src.readU32();
  const blockCount: number = src.readU32();
  const blocks: BasicBlock[] = [];
  const deferSiteRecords: DeferSite[] = [];
  for (let bi: number = 0; bi < blockCount; bi++) {
    if (src.remaining < 4) {
      return notFound<MirBody>();
    }
    const payloadByteLen: number = src.readU32();
    // Phase 8 item 8: payload length must be a multiple of the node size.
    if (payloadByteLen % AMU_MIR_NODE_SIZE !== 0 || payloadByteLen > src.remaining) {
      return notFound<MirBody>();
    }
    const nodeCount: number = payloadByteLen / AMU_MIR_NODE_SIZE;
    const nodes: MirNodeView[] = [];
    for (let ni: number = 0; ni < nodeCount; ni++) {
      const nResult = readMirNode(src);
      if (!nResult.ok) {
        return notFound<MirBody>();
      }
      nodes.push(nResult.value);
    }
    const cur = new MirNodeCursor(nodes);
    const hdrResult = cur.take();
    if (!hdrResult.ok || hdrResult.value.kind !== NODE_KIND_BLOCK_HDR) {
      return notFound<MirBody>();
    }
    const hdr: MirNodeView = hdrResult.value;
    const instrCount: number = hdr.b;
    const instructions: MirInstr[] = [];
    for (let ii: number = 0; ii < instrCount; ii++) {
      const instr = decodeInstrFromNodes(cur);
      if (!instr.ok) {
        return notFound<MirBody>();
      }
      instructions.push(instr.value);
    }
    // Reconstruct the `defer`-site registry from the BLOCK_HDR flag
    // (Spec §7.4 / Master Plan §17.9 + §17.14). Bit 0 = async site
    // (§17.14 poll-path defers); bit 1 = sync site whose cleanup
    // execution is guarded by the completion-flag local carried in the
    // slot's high 16 bits. Without it, CStmtLowering would treat the
    // deferred side block as an ordinary unreachable block and the
    // deferred cleanup would never execute on the panic-unwind path.
    if ((hdr.c & 0x1) !== 0) {
      deferSiteRecords.push({ blockId: makeBlockId(hdr.a) });
    } else if ((hdr.c & 0x2) !== 0) {
      deferSiteRecords.push({
        blockId: makeBlockId(hdr.a),
        flagLocal: makeLocalId(hdr.c >>> 16),
      });
    }
    blocks.push({ id: makeBlockId(hdr.a), instructions });
  }
  if (deferSiteRecords.length > 0) {
    return ok<MirBody, NotFound>({
      locals,
      argCount,
      blocks,
      deferSites: deferSiteRecords,
    });
  }
  return ok<MirBody, NotFound>({ locals, argCount, blocks });
}

/**
 * Decode a {@link MirFunction} and its leading portable type table from a
 * Section 5 MIR payload (after length+kind framing).
 *
 * Phase 7 item 5: no DefId-name table. `defId` / GlobalRefs are partitioned
 * Canonical IDs resolved by the orchestrator through the AMU reader.
 *
 * @param src - The byte source positioned at the type-table count.
 * @returns `LookupResult` of the decoded function and portable type table.
 *   Call linkage uses partitioned Canonical IDs on `GlobalRef` only
 *   (Phase 7 item 5). Fails with `NotFound` when the body or the type
 *   table is structurally invalid — the caller then rejects the cache
 *   entry and recompiles from source.
 */
function decodeMirFunction(src: ByteSource): LookupResult<{
  mir: MirFunction;
  types: AmuTypeNode[];
}> {
  const typeCount: number = src.readU32();
  const types: AmuTypeNode[] = [];
  for (let i: number = 0; i < typeCount; i++) {
    types.push(decodeAmuTypeNode(src));
  }
  const defId: number = src.readU32();
  const signatureType: number = src.readU32();
  const hasBody: number = src.readU8();
  if (hasBody === 0) {
    return ok<{ mir: MirFunction; types: AmuTypeNode[] }, NotFound>({
      mir: {
        defId: makeDefId(defId),
        signatureType: makeTypeId(signatureType),
        body: null,
      },
      types,
    });
  }
  const bodyRes = decodeBody(src);
  if (!bodyRes.ok) {
    return notFound<{ mir: MirFunction; types: AmuTypeNode[] }>();
  }
  return ok<{ mir: MirFunction; types: AmuTypeNode[] }, NotFound>({
    mir: {
      defId: makeDefId(defId),
      signatureType: makeTypeId(signatureType),
      body: bodyRes.value,
    },
    types,
  });
}

/**
 * Decode the closure trailer that follows a function body.
 *
 * @param src - Byte source positioned at the closure count.
 * @returns The closure records, or `NotFound` when the trailer is truncated.
 */
function decodeClosureTrailer(src: ByteSource): LookupResult<readonly AmuClosureRecord[]> {
  const count: number = src.readU32();
  const closures: AmuClosureRecord[] = [];
  for (let i: number = 0; i < count; i += 1) {
    const one: LookupResult<AmuClosureRecord> = decodeClosureRecord(src);
    if (!one.ok) {
      return notFound<readonly AmuClosureRecord[]>();
    }
    closures.push(one.value);
  }
  return ok<readonly AmuClosureRecord[], NotFound>(closures);
}

/**
 * Decode one closure record.
 *
 * @param src - Byte source.
 * @returns The record, or `NotFound` when the body fails to decode.
 */
function decodeClosureRecord(src: ByteSource): LookupResult<AmuClosureRecord> {
  const closureIndex: number = src.readU32();
  const closureLocalId: number = src.readU32();
  const moveCapture: boolean = src.readU8() !== 0;
  const paramCount: number = src.readU32();
  const paramTypeIds: number[] = [];
  for (let i: number = 0; i < paramCount; i += 1) {
    paramTypeIds.push(src.readU32());
  }
  const returnTypeId: number = src.readU32();
  const raisesCount: number = src.readU32();
  const raisesTypeIds: number[] = [];
  for (let i: number = 0; i < raisesCount; i += 1) {
    raisesTypeIds.push(src.readU32());
  }
  const captureCount: number = src.readU32();
  const captures: AmuClosureRecord["captures"][number][] = [];
  for (let i: number = 0; i < captureCount; i += 1) {
    const name: string = src.readCString();
    const captureLocalId: number = src.readU32();
    const typeId: number = src.readU32();
    const byReference: boolean = src.readU8() !== 0;
    const mode: number = src.readU8();
    captures.push({ name, captureLocalId, typeId, byReference, mode });
  }
  const bodyRes: LookupResult<MirBody> = decodeBody(src);
  if (!bodyRes.ok) {
    return notFound<AmuClosureRecord>();
  }
  const nestedCount: number = src.readU32();
  const nested: AmuClosureRecord[] = [];
  for (let i: number = 0; i < nestedCount; i += 1) {
    const nestedRes: LookupResult<AmuClosureRecord> = decodeClosureRecord(src);
    if (!nestedRes.ok) {
      return notFound<AmuClosureRecord>();
    }
    nested.push(nestedRes.value);
  }
  return ok<AmuClosureRecord, NotFound>({
    closureIndex,
    closureLocalId,
    moveCapture,
    paramTypeIds,
    returnTypeId,
    raisesTypeIds,
    captures,
    body: bodyRes.value,
    nested,
  });
}

/**
 * The AMU reader: a thin wrapper over a `Buffer` + `DataView` providing
 * zero-allocation access to the sections of a `.amu` file, plus on-demand MIR
 * block deserialization.
 */
export class AmuReader {
  /** The raw bytes of the `.amu` file. */
  private readonly bytes: Uint8Array;
  /** A little-endian DataView over the whole file. */
  private readonly view: DataView;
  /** The parsed header (Section 0). */
  private readonly headerInfo: AmuHeader;
  /** A cache of the fully-decoded module (populated by {@link readAll}). */
  private cachedModule: MirModule | null;
  /**
   * Process-global counter of bulk-materializer invocations
   * (Master Plan §18.4).
   *
   * Every call to {@link readStringPool} / {@link readDependencies} /
   * {@link readForeignSymbols} / {@link readExports} / {@link readConformances}
   * / {@link readIrBlocks} / {@link readSignatureBlobs} / {@link readQueryEdges}
   * / {@link readAll} increments this counter. Production paths
   * (`CacheManager` / `QueryOrchestrator`) must never invoke these methods;
   * the `amu_zero_allocation_prod_path` test resets this counter, runs a
   * cold-boot dependency load, and asserts it remains zero.
   */
  private static bulkMaterializerCallCount: number = 0;

  /**
   * Construct an `AmuReader` from a buffer of `.amu` bytes.
   *
   * @param bytes - The raw `.amu` bytes.
   */
  public constructor(bytes: Uint8Array) {
    this.bytes = bytes;
    this.view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
    this.headerInfo = readHeaderFromView(this.view);
    this.cachedModule = null;
  }

  /**
   * The parsed file header (Section 0).
   */
  public get header(): AmuHeader {
    return this.headerInfo;
  }

  /**
   * Return the parsed Section 0 header (Phase 7 / Phase 10 dump path).
   *
   * Prefer this over reaching into internal fields. {@link AmuHeader.moduleHash}
   * is the package identity hash (Merkle root lock) used for dependency SRI
   * and Sec2b / cold-boot Canonical-ID package identity.
   *
   * @returns The parsed header.
   */
  public readHeader(): AmuHeader {
    return this.headerInfo;
  }

  /**
   * Reset the process-global bulk-materializer call counter
   * (Master Plan §18.4).
   *
   * Test harnesses call this before exercising a production code path
   * (cold-boot dependency load via `--deny-dependency-source`) and then
   * read {@link bulkMaterializerCalls} to assert no bulk materializer was
   * invoked by `CacheManager` / `QueryOrchestrator`.
   */
  public static resetBulkMaterializerCallCount(): void {
    AmuReader.bulkMaterializerCallCount = 0;
  }

  /**
   * The number of bulk-materializer calls recorded since the last
   * {@link resetBulkMaterializerCallCount} (Master Plan §18.4).
   * Production paths must keep this at zero.
   */
  public static get bulkMaterializerCalls(): number {
    return AmuReader.bulkMaterializerCallCount;
  }

  /**
   * Record a bulk-materializer invocation (called by every bulk reader).
   *
   * @param name - The bulk method name (for diagnostics).
   */
  private static noteBulkCall(name: string): void {
    void name;
    AmuReader.bulkMaterializerCallCount += 1;
  }

  // ── Zero-allocation production accessors (Master Plan §18.4).
  //    These count / cursor APIs walk each section directly via
  //    the underlying DataView and never construct an intermediate JS array
  //    or object graph for an entire section. Production callers
  //    (`CacheManager` / `QueryOrchestrator`) must use these instead of the
  //    bulk materializers below, which remain only for `AmuDumper` /
  //    `AmuSelfTest` non-production paths.

  /**
   * The number of Section 3 (Export) entries (Spec §14.3.1).
   *
   * Computed from the Sec3/Sec4 byte span; never materializes the array.
   */
  public get exportCount(): number {
    return Math.floor(
      (this.headerInfo.sec4Offset - this.headerInfo.sec3Offset) / AMU_EXPORT_ENTRY_SIZE,
    );
  }

  /**
   * The number of Section 4 (Conformance) entries.
   */
  public get conformanceCount(): number {
    return Math.floor(
      (this.headerInfo.sec5Offset - this.headerInfo.sec4Offset) / AMU_CONFORMANCE_ENTRY_SIZE,
    );
  }

  /**
   * The number of Section 2 (Dependency) entries.
   */
  public get dependencyCount(): number {
    return Math.floor(
      (this.headerInfo.sec2bOffset - this.headerInfo.sec2Offset) / AMU_DEPENDENCY_ENTRY_SIZE,
    );
  }

  /**
   * The number of Foreign Symbol Table entries (adjacent to Section 2).
   */
  public get foreignSymbolCount(): number {
    return Math.floor(
      (this.headerInfo.sec3Offset - this.headerInfo.sec2bOffset) / AMU_FOREIGN_SYMBOL_ENTRY_SIZE,
    );
  }

  /**
   * The number of Section 6 (Query Edge) entries.
   */
  public get queryEdgeCount(): number {
    return Math.floor((this.view.byteLength - this.headerInfo.sec6Offset) / AMU_QUERY_EDGE_SIZE);
  }

  /**
   * Read a single Section 3 (Export) entry by index without materializing
   * the full array (zero-allocation production path, Spec §14.3.1 Sec3).
   *
   * @param index - Zero-based Section 3 index.
   * @returns `LookupResult<AmuExportEntry>` — succeeds with the entry, or
   *   fails with `NotFound` if `index` is out of range.
   */
  public readExportAt(index: number): LookupResult<AmuExportEntry> {
    if (index < 0 || index >= this.exportCount) {
      return notFound<AmuExportEntry>();
    }
    const offset: number = this.headerInfo.sec3Offset + index * AMU_EXPORT_ENTRY_SIZE;
    return ok<AmuExportEntry, NotFound>(this.decodeExportAt(offset));
  }

  /**
   * Read a single Section 4 (Conformance) entry by index.
   *
   * @param index - Zero-based Section 4 index.
   * @returns `LookupResult<AmuConformanceEntry>` — succeeds with the entry,
   *   or fails with `NotFound` if out of range.
   */
  public readConformanceAt(index: number): LookupResult<AmuConformanceEntry> {
    if (index < 0 || index >= this.conformanceCount) {
      return notFound<AmuConformanceEntry>();
    }
    const offset: number = this.headerInfo.sec4Offset + index * AMU_CONFORMANCE_ENTRY_SIZE;
    return ok<AmuConformanceEntry, NotFound>(this.decodeConformanceAt(offset));
  }

  /**
   * Read a single Section 2 (Dependency) entry by index.
   *
   * @param index - Zero-based Section 2 index.
   * @returns `LookupResult<AmuDependencyEntry>` — succeeds with the entry,
   *   or fails with `NotFound` if out of range.
   */
  public readDependencyAt(index: number): LookupResult<AmuDependencyEntry> {
    if (index < 0 || index >= this.dependencyCount) {
      return notFound<AmuDependencyEntry>();
    }
    const offset: number = this.headerInfo.sec2Offset + index * AMU_DEPENDENCY_ENTRY_SIZE;
    return ok<AmuDependencyEntry, NotFound>({
      hash: this.view.getBigUint64(offset, true),
      pathStringIndex: this.view.getUint32(offset + 8, true),
    });
  }

  /**
   * Read a single Foreign Symbol Table entry by index.
   *
   * @param index - Zero-based foreign-symbol index.
   * @returns `LookupResult<AmuForeignSymbolEntry>` — succeeds with the
   *   entry, or fails with `NotFound` if out of range.
   */
  public readForeignSymbolAt(index: number): LookupResult<AmuForeignSymbolEntry> {
    if (index < 0 || index >= this.foreignSymbolCount) {
      return notFound<AmuForeignSymbolEntry>();
    }
    const offset: number = this.headerInfo.sec2bOffset + index * AMU_FOREIGN_SYMBOL_ENTRY_SIZE;
    return ok<AmuForeignSymbolEntry, NotFound>({
      dependencyIndex: this.view.getUint32(offset, true),
      remoteCanonicalId: this.view.getUint32(offset + 4, true),
    });
  }

  /**
   * Read a single Section 6 (Query Edge) entry by index.
   *
   * @param index - Zero-based Section 6 index.
   * @returns `LookupResult<AmuQueryEdge>` — succeeds with the edge, or
   *   fails with `NotFound` if out of range.
   */
  public readQueryEdgeAt(index: number): LookupResult<AmuQueryEdge> {
    if (index < 0 || index >= this.queryEdgeCount) {
      return notFound<AmuQueryEdge>();
    }
    const offset: number = this.headerInfo.sec6Offset + index * AMU_QUERY_EDGE_SIZE;
    return ok<AmuQueryEdge, NotFound>({
      callerCanonicalId: this.view.getUint32(offset, true),
      demandedCanonicalId: this.view.getUint32(offset + 4, true),
    });
  }

  /**
   * Iterate every Section 3 (Export) entry via DataView byte math, invoking
   * `cb` for each entry without materializing an intermediate array
   * (Master Plan §18.4).
   *
   * The callback receives the zero-based index and the decoded entry. The
   * entry object is freshly allocated per call (single entry, not a section
   * graph), satisfying the zero-allocation-for-an-entire-section rule.
   *
   * @param cb - Visitor callback.
   */
  public forEachExport(cb: (index: number, entry: AmuExportEntry) => void): void {
    const count: number = this.exportCount;
    for (let i: number = 0; i < count; i++) {
      const offset: number = this.headerInfo.sec3Offset + i * AMU_EXPORT_ENTRY_SIZE;
      const entry: AmuExportEntry = this.decodeExportAt(offset);
      cb(i, entry);
    }
  }

  /**
   * Iterate every Section 4 (Conformance) entry via DataView byte math.
   *
   * @param cb - Visitor callback.
   */
  public forEachConformance(cb: (index: number, entry: AmuConformanceEntry) => void): void {
    const count: number = this.conformanceCount;
    for (let i: number = 0; i < count; i++) {
      const offset: number = this.headerInfo.sec4Offset + i * AMU_CONFORMANCE_ENTRY_SIZE;
      const entry: AmuConformanceEntry = this.decodeConformanceAt(offset);
      cb(i, entry);
    }
  }

  /**
   * Iterate every Section 2 (Dependency) entry via DataView byte math.
   *
   * @param cb - Visitor callback.
   */
  public forEachDependency(cb: (index: number, entry: AmuDependencyEntry) => void): void {
    const count: number = this.dependencyCount;
    for (let i: number = 0; i < count; i++) {
      const offset: number = this.headerInfo.sec2Offset + i * AMU_DEPENDENCY_ENTRY_SIZE;
      cb(i, {
        hash: this.view.getBigUint64(offset, true),
        pathStringIndex: this.view.getUint32(offset + 8, true),
      });
    }
  }

  /**
   * Iterate every Foreign Symbol Table entry via DataView byte math.
   *
   * @param cb - Visitor callback.
   */
  public forEachForeignSymbol(cb: (index: number, entry: AmuForeignSymbolEntry) => void): void {
    const count: number = this.foreignSymbolCount;
    for (let i: number = 0; i < count; i++) {
      const offset: number = this.headerInfo.sec2bOffset + i * AMU_FOREIGN_SYMBOL_ENTRY_SIZE;
      cb(i, {
        dependencyIndex: this.view.getUint32(offset, true),
        remoteCanonicalId: this.view.getUint32(offset + 4, true),
      });
    }
  }

  /**
   * Iterate every Section 6 (Query Edge) entry via DataView byte math.
   *
   * @param cb - Visitor callback.
   */
  public forEachQueryEdge(cb: (index: number, edge: AmuQueryEdge) => void): void {
    const count: number = this.queryEdgeCount;
    for (let i: number = 0; i < count; i++) {
      const offset: number = this.headerInfo.sec6Offset + i * AMU_QUERY_EDGE_SIZE;
      cb(i, {
        callerCanonicalId: this.view.getUint32(offset, true),
        demandedCanonicalId: this.view.getUint32(offset + 4, true),
      });
    }
  }

  /**
   * Find the first Section 3 export whose Section 1 name slice equals the
   * given UTF-8 `needle` (Spec §14.3.1 Sec1 Usage / §14.3 Zero-Allocation
   * Query). Returns the entry and its index, or `NotFound`.
   *
   * This replaces the production pattern of `readExports()` + linear
   * `findIndex` by name with a zero-allocation scan that decodes one entry
   * at a time and compares names via {@link stringSliceEquals}.
   *
   * @param needle - UTF-8 bytes of the name to match.
   * @returns `LookupResult<{ index: number; entry: AmuExportEntry }>` —
   *   succeeds with the matching entry + index, or fails with `NotFound`.
   */
  public findExportByName(
    needle: Uint8Array,
  ): LookupResult<{ index: number; entry: AmuExportEntry }> {
    const count: number = this.exportCount;
    for (let i: number = 0; i < count; i++) {
      const offset: number = this.headerInfo.sec3Offset + i * AMU_EXPORT_ENTRY_SIZE;
      const entry: AmuExportEntry = this.decodeExportAt(offset);
      const nameOffset: number = entry.nameStringIndex >= 0 ? entry.nameStringIndex : 0;
      if (this.stringSliceEquals(nameOffset, needle)) {
        return ok<{ index: number; entry: AmuExportEntry }, NotFound>({ index: i, entry });
      }
    }
    return notFound<{ index: number; entry: AmuExportEntry }>();
  }

  /**
   * Decode a Section 3 export entry at an absolute file offset.
   *
   * @param offset - Absolute file offset of the entry start.
   * @returns The decoded entry.
   */
  private decodeExportAt(offset: number): AmuExportEntry {
    const canonicalId: number = this.view.getUint32(offset, true);
    const itemKindByte: number = this.view.getUint8(offset + 4);
    const itemKind: AmuItemKind | undefined = AMU_ITEM_KIND_FROM_BYTE.get(itemKindByte);
    return {
      canonicalId,
      itemKind: itemKind === undefined ? "function" : itemKind,
      nameStringIndex: this.view.getUint32(offset + 5, true),
      // v7: declaring module's namespace StringIndex. Version
      // gating rejects pre-v7 files before any row is decoded, so the
      // v7 stride (29 bytes) is always in effect here.
      moduleNamespaceStringIndex: this.view.getUint32(offset + 9, true),
      signatureHash: this.view.getBigUint64(offset + 13, true),
      signatureOffset: this.view.getUint32(offset + 21, true),
      irBlockOffset: this.view.getUint32(offset + 25, true),
    };
  }

  /**
   * Decode a Section 4 conformance entry at an absolute file offset.
   *
   * The witness UUID is returned as a `subarray` view into the mmap buffer
   * (zero-copy), mirroring {@link findConformance}.
   *
   * @param offset - Absolute file offset of the entry start.
   * @returns The decoded entry.
   */
  private decodeConformanceAt(offset: number): AmuConformanceEntry {
    const targetTypeId: number = this.view.getUint32(offset, true);
    const interfaceId: number = this.view.getUint32(offset + 4, true);
    return {
      targetTypeId,
      interfaceId,
      witnessUuid: this.bytes.subarray(offset + 8, offset + 24),
      irHash: this.view.getBigUint64(offset + 24, true),
      signatureOffset: this.view.getUint32(offset + 32, true),
      irBlockOffset: this.view.getUint32(offset + 36, true),
    };
  }

  /**
   * Package identity hash from Section 0 (`moduleHash` / Merkle root lock).
   *
   * Phase 7 items 4 / 7 and Phase 8 item 3: dependency and defining-package
   * identity for Sec2b Foreign resolution and capability metadata.
   *
   * @returns The 64-bit package identity hash.
   */
  public get moduleHash(): bigint {
    return this.headerInfo.moduleHash;
  }

  /**
   * Read the entire string pool (Section 1) into an array of strings.
   *
   * This is used for full round-trip verification; production code should use
   * {@link readStringAt} for on-demand access.
   *
   * @returns The string pool.
   */
  public readStringPool(): string[] {
    AmuReader.noteBulkCall("readStringPool");
    const start: number = this.headerInfo.sec1Offset;
    const end: number = this.headerInfo.sec2Offset;
    const src: ByteSource = new ByteSource(this.bytes, start);
    const strings: string[] = [];
    while (src.position < end) {
      strings.push(src.readCString());
    }
    return strings;
  }

  /**
   * Read the string at a given byte offset within Section 1.
   *
   * @param stringOffset - The byte offset relative to the start of Section 1.
   * @returns The decoded string.
   */
  public readStringAt(stringOffset: number): string {
    const src: ByteSource = new ByteSource(this.bytes, this.headerInfo.sec1Offset + stringOffset);
    return src.readCString();
  }

  /**
   * Read the Nth null-terminated UTF-8 string from Section 1 by sorted-pool
   * index, without materializing the entire string pool
   * (Master Plan §18.4).
   *
   * The Section 1 string pool is a concatenation of null-terminated UTF-8
   * strings in canonical (alphabetical) sort order. Str MIR operands encode
   * `#sN` where `N` is the index into this sorted pool. This accessor walks
   * Section 1 from its start, counting null terminators, until it reaches
   * the `index`-th string, then decodes only that one — never constructing
   * the full string array. Production callers use this in place of
   * `readStringPool()[index]`.
   *
   * @param index - Zero-based index into the sorted Section 1 pool.
   * @returns `LookupResult<string>` — succeeds with the decoded string, or
   *   fails with `NotFound` if `index` is out of range.
   */
  public readStringByIndex(index: number): LookupResult<string> {
    if (index < 0) {
      return notFound<string>();
    }
    const start: number = this.headerInfo.sec1Offset;
    const end: number = this.headerInfo.sec2Offset;
    let pos: number = start;
    let curIdx: number = 0;
    while (pos < end) {
      if (curIdx === index) {
        const src: ByteSource = new ByteSource(this.bytes, pos);
        return ok<string, NotFound>(src.readCString());
      }
      while (pos < end && this.bytes[pos] !== 0) {
        pos += 1;
      }
      pos += 1;
      curIdx += 1;
    }
    return notFound<string>();
  }

  /**
   * Read the dependency manifest (Section 2).
   *
   * @returns The dependency entries.
   */
  public readDependencies(): AmuDependencyEntry[] {
    AmuReader.noteBulkCall("readDependencies");
    const start: number = this.headerInfo.sec2Offset;
    const end: number = this.headerInfo.sec2bOffset;
    const count: number = Math.floor((end - start) / AMU_DEPENDENCY_ENTRY_SIZE);
    const entries: AmuDependencyEntry[] = [];
    for (let i: number = 0; i < count; i++) {
      const offset: number = start + i * AMU_DEPENDENCY_ENTRY_SIZE;
      const hash: bigint = this.view.getBigUint64(offset, true);
      const pathStringIndex: number = this.view.getUint32(offset + 8, true);
      entries.push({ hash, pathStringIndex });
    }
    return entries;
  }

  /**
   * Read the foreign symbol table (adjacent to Section 2).
   *
   * @returns The foreign symbol entries.
   */
  public readForeignSymbols(): AmuForeignSymbolEntry[] {
    AmuReader.noteBulkCall("readForeignSymbols");
    const start: number = this.headerInfo.sec2bOffset;
    const end: number = this.headerInfo.sec3Offset;
    const count: number = Math.floor((end - start) / AMU_FOREIGN_SYMBOL_ENTRY_SIZE);
    const entries: AmuForeignSymbolEntry[] = [];
    for (let i: number = 0; i < count; i++) {
      const offset: number = start + i * AMU_FOREIGN_SYMBOL_ENTRY_SIZE;
      const dependencyIndex: number = this.view.getUint32(offset, true);
      const remoteCanonicalId: number = this.view.getUint32(offset + 4, true);
      entries.push({ dependencyIndex, remoteCanonicalId });
    }
    return entries;
  }

  /**
   * Read the export interface (Section 3).
   *
   * @returns The export entries, sorted by Canonical ID.
   */
  public readExports(): AmuExportEntry[] {
    AmuReader.noteBulkCall("readExports");
    const start: number = this.headerInfo.sec3Offset;
    const end: number = this.headerInfo.sec4Offset;
    const count: number = Math.floor((end - start) / AMU_EXPORT_ENTRY_SIZE);
    const entries: AmuExportEntry[] = [];
    for (let i: number = 0; i < count; i++) {
      const offset: number = start + i * AMU_EXPORT_ENTRY_SIZE;
      entries.push(this.decodeExportAt(offset));
    }
    return entries;
  }

  /**
   * Read the conformance manifest (Section 4).
   *
   * @returns The conformance entries, sorted by Target Type ID.
   */
  public readConformances(): AmuConformanceEntry[] {
    AmuReader.noteBulkCall("readConformances");
    const start: number = this.headerInfo.sec4Offset;
    const end: number = this.headerInfo.sec5Offset;
    const count: number = Math.floor((end - start) / AMU_CONFORMANCE_ENTRY_SIZE);
    const entries: AmuConformanceEntry[] = [];
    for (let i: number = 0; i < count; i++) {
      const offset: number = start + i * AMU_CONFORMANCE_ENTRY_SIZE;
      const targetTypeId: number = this.view.getUint32(offset, true);
      const interfaceId: number = this.view.getUint32(offset + 4, true);
      const uuid: Uint8Array = new Uint8Array(
        this.bytes.buffer,
        this.bytes.byteOffset + offset + 8,
        16,
      );
      const uuidCopy: Uint8Array = new Uint8Array(16);
      uuidCopy.set(uuid);
      const irHash: bigint = this.view.getBigUint64(offset + 24, true);
      const signatureOffset: number = this.view.getUint32(offset + 32, true);
      const irBlockOffset: number = this.view.getUint32(offset + 36, true);
      entries.push({
        targetTypeId,
        interfaceId,
        witnessUuid: uuidCopy,
        irHash,
        signatureOffset,
        irBlockOffset,
      });
    }
    return entries;
  }

  /**
   * Compare a UTF-8 identifier against a Sec1 string slice without allocating
   * a JavaScript string (Spec §14.3.1 Sec1 Usage).
   *
   * @param stringOffset - Byte offset relative to the start of Section 1.
   * @param needle - The UTF-8 bytes to compare.
   * @returns `true` iff the Sec1 slice equals `needle` (excluding the `\0`).
   */
  public stringSliceEquals(stringOffset: number, needle: Uint8Array): boolean {
    const start: number = this.headerInfo.sec1Offset + stringOffset;
    for (let i: number = 0; i < needle.length; i++) {
      if (this.bytes[start + i] !== needle[i]) {
        return false;
      }
    }
    return this.bytes[start + needle.length] === 0;
  }

  /**
   * Binary-search Section 3 for an export with the given Canonical ID.
   *
   * Zero-allocation query path (Master Plan §18.3): walks Sec3 only via
   * `DataView.getUint32` / `getUint8` / `getBigUint64` at computed offsets.
   * Does **not** call {@link readExports}.
   *
   * @param canonicalId - The Canonical ID to find.
   * @returns `LookupResult<AmuExportEntry>` — succeeds with the entry, or
   *   fails with `NotFound` if absent.
   */
  public findExportByCanonicalId(canonicalId: number): LookupResult<AmuExportEntry> {
    const start: number = this.headerInfo.sec3Offset;
    const count: number = Math.floor((this.headerInfo.sec4Offset - start) / AMU_EXPORT_ENTRY_SIZE);
    let lo: number = 0;
    let hi: number = count - 1;
    while (lo <= hi) {
      const mid: number = (lo + hi) >> 1;
      const offset: number = start + mid * AMU_EXPORT_ENTRY_SIZE;
      const entryCanonicalId: number = this.view.getUint32(offset, true);
      if (entryCanonicalId === canonicalId) {
        return ok<AmuExportEntry, NotFound>(this.decodeExportAt(offset));
      }
      if (entryCanonicalId < canonicalId) {
        lo = mid + 1;
      } else {
        hi = mid - 1;
      }
    }
    return notFound<AmuExportEntry>();
  }

  /**
   * Binary-search Section 4 for a conformance matching (targetTypeId, interfaceId)
   * (Spec §14.3.1 Sec4 Zero-Allocation Query / Master Plan §18.3).
   *
   * Zero-allocation query path: does **not** call {@link readConformances}.
   * The returned `witnessUuid` is a view into the mmap buffer (`subarray`),
   * not a copied heap allocation of the 16 UUID bytes.
   *
   * @param targetTypeId - The target type Canonical ID.
   * @param interfaceId - The interface Canonical ID.
   * @returns `LookupResult<AmuConformanceEntry>` — succeeds with the entry,
   *   or fails with `NotFound` if absent.
   */
  public findConformance(
    targetTypeId: number,
    interfaceId: number,
  ): LookupResult<AmuConformanceEntry> {
    const start: number = this.headerInfo.sec4Offset;
    const count: number = Math.floor(
      (this.headerInfo.sec5Offset - start) / AMU_CONFORMANCE_ENTRY_SIZE,
    );
    let lo: number = 0;
    let hi: number = count - 1;
    while (lo <= hi) {
      const mid: number = (lo + hi) >> 1;
      const offset: number = start + mid * AMU_CONFORMANCE_ENTRY_SIZE;
      const entryTargetTypeId: number = this.view.getUint32(offset, true);
      if (entryTargetTypeId < targetTypeId) {
        lo = mid + 1;
        continue;
      }
      if (entryTargetTypeId > targetTypeId) {
        hi = mid - 1;
        continue;
      }
      const entryInterfaceId: number = this.view.getUint32(offset + 4, true);
      if (entryInterfaceId < interfaceId) {
        lo = mid + 1;
        continue;
      }
      if (entryInterfaceId > interfaceId) {
        hi = mid - 1;
        continue;
      }
      return ok<AmuConformanceEntry, NotFound>({
        targetTypeId: entryTargetTypeId,
        interfaceId: entryInterfaceId,
        witnessUuid: this.bytes.subarray(offset + 8, offset + 24),
        irHash: this.view.getBigUint64(offset + 24, true),
        signatureOffset: this.view.getUint32(offset + 32, true),
        irBlockOffset: this.view.getUint32(offset + 36, true),
      });
    }
    return notFound<AmuConformanceEntry>();
  }

  /**
   * Deserialize a single signature contract at an absolute file byte offset
   * (the offset of the Sec5 `[u32 len][u8 kind][payload]` chunk).
   *
   * @param absoluteOffset - Absolute file offset of the length prefix.
   * @returns `LookupResult<AmuSignatureContract>` — succeeds with the decoded
   *   contract, or fails with `NotFound` if the chunk is missing/wrong kind.
   */
  public readSignaturePayloadAt(absoluteOffset: number): LookupResult<AmuSignatureContract> {
    if (absoluteOffset === 0 || absoluteOffset >= this.bytes.length) {
      return notFound<AmuSignatureContract>();
    }
    const src: ByteSource = new ByteSource(this.bytes, absoluteOffset);
    const len: number = src.readU32();
    const kind: number = src.readU8();
    if (kind !== AMU_SEC5_KIND_SIGNATURE) {
      return notFound<AmuSignatureContract>();
    }
    const contract: AmuSignatureContract = decodeAmuSignatureContract(src);
    void len;
    return ok<AmuSignatureContract, NotFound>(contract);
  }

  /**
   * Deserialize a single MIR function (and its portable type table) at an
   * absolute file byte offset.
   *
   * @param absoluteOffset - Absolute file offset of the length prefix, or
   *   {@link AMU_IR_BLOCK_SENTINEL}.
   * @returns `LookupResult<{ mir: MirFunction; types: AmuTypeNode[] }>` —
   *   succeeds with the decoded MIR + type table, or fails with `NotFound`
   *   if sentinel/missing/wrong kind. TypeIds inside `mir` are dense
   *   indices into `types`. Call targets use partitioned Canonical IDs
   *   (Intrinsic / Local / Foreign).
   */
  public readIrBlockAt(
    absoluteOffset: number,
  ): LookupResult<{ mir: MirFunction; types: AmuTypeNode[] }> {
    if (absoluteOffset === AMU_IR_BLOCK_SENTINEL || absoluteOffset === 0) {
      return notFound<{ mir: MirFunction; types: AmuTypeNode[] }>();
    }
    if (absoluteOffset >= this.bytes.length) {
      return notFound<{ mir: MirFunction; types: AmuTypeNode[] }>();
    }
    const src: ByteSource = new ByteSource(this.bytes, absoluteOffset);
    const len: number = src.readU32();
    const kind: number = src.readU8();
    if (kind !== AMU_SEC5_KIND_MIR) {
      return notFound<{ mir: MirFunction; types: AmuTypeNode[] }>();
    }
    const blockStart: number = src.position;
    const decodedRes: LookupResult<{ mir: MirFunction; types: AmuTypeNode[] }> =
      decodeMirFunction(src);
    if (!decodedRes.ok) {
      // Structurally invalid MIR payload: the cache chunk is corrupt or
      // was written by an incompatible producer. Report NotFound so the
      // query engine recompiles the item from source instead of linking
      // silently-wrong code.
      return notFound<{ mir: MirFunction; types: AmuTypeNode[] }>();
    }
    let decoded = decodedRes.value;
    const consumed: number = src.position - blockStart;
    // len includes the kind byte already consumed.
    const expectedPayload: number = len - 1;
    const leftover: number = expectedPayload - consumed;
    if (leftover > 0) {
      const closuresRes: LookupResult<readonly AmuClosureRecord[]> = decodeClosureTrailer(src);
      if (!closuresRes.ok) {
        return notFound<{ mir: MirFunction; types: AmuTypeNode[] }>();
      }
      decoded = {
        ...decoded,
        mir: { ...decoded.mir, closures: closuresRes.value },
      };
    }
    return ok<{ mir: MirFunction; types: AmuTypeNode[] }, NotFound>(decoded);
  }

  /**
   * Hash the raw Section 5 MIR payload bytes at an absolute offset
   * (Phase 8 item 13). Does not decode MIR — hashes canonical bytes only.
   *
   * @param absoluteOffset - Absolute file offset of the Sec5 length prefix.
   * @returns `LookupResult<bigint>` — succeeds with the low-64 SHA-256 of
   *   the MIR payload (excluding framing), or fails with `NotFound`.
   */
  public hashIrPayloadAt(absoluteOffset: number): LookupResult<bigint> {
    if (
      absoluteOffset === AMU_IR_BLOCK_SENTINEL ||
      absoluteOffset === 0 ||
      absoluteOffset >= this.bytes.length
    ) {
      return notFound<bigint>();
    }
    const src: ByteSource = new ByteSource(this.bytes, absoluteOffset);
    if (src.remaining < 5) {
      return notFound<bigint>();
    }
    const len: number = src.readU32();
    const kind: number = src.readU8();
    if (kind !== AMU_SEC5_KIND_MIR) {
      return notFound<bigint>();
    }
    const payloadLen: number = len - 1;
    if (payloadLen < 0 || src.remaining < payloadLen) {
      return notFound<bigint>();
    }
    const payload: Uint8Array = this.bytes.subarray(src.position, src.position + payloadLen);
    const digest = createHash("sha256").update(payload).digest();
    return ok<bigint, NotFound>(digest.readBigUInt64LE(digest.length - 8));
  }

  /**
   * Read all MIR blocks (Section 5 kind=MIR), skipping signature chunks.
   *
   * @returns Decoded MIR functions paired with their portable type tables.
   */
  public readIrBlocks(): { mir: MirFunction; types: AmuTypeNode[] }[] {
    AmuReader.noteBulkCall("readIrBlocks");
    const blocks: { mir: MirFunction; types: AmuTypeNode[] }[] = [];
    const src: ByteSource = new ByteSource(this.bytes, this.headerInfo.sec5Offset);
    while (src.position < this.headerInfo.sec6Offset) {
      const chunkStart: number = src.position;
      const len: number = src.readU32();
      const kind: number = src.readU8();
      if (kind === AMU_SEC5_KIND_MIR) {
        const blockStart: number = src.position;
        const decodedRes: LookupResult<{ mir: MirFunction; types: AmuTypeNode[] }> =
          decodeMirFunction(src);
        const consumed: number = src.position - blockStart;
        const expectedPayload: number = len - 1;
        if (consumed !== expectedPayload) {
          src.skip(expectedPayload - consumed);
        }
        // Corrupt chunks are skipped (not fabricated) in this bulk path;
        // the production per-item path (readIrBlockAt) fails loudly so
        // the query engine recompiles the affected item from source.
        if (decodedRes.ok) {
          blocks.push(decodedRes.value);
        }
      } else {
        // Skip signature (or unknown) payload: len includes kind byte already read.
        src.skip(len - 1);
      }
      // Defensive re-align to chunk boundary.
      const expectedEnd: number = chunkStart + 4 + len;
      if (src.position !== expectedEnd && expectedEnd <= this.headerInfo.sec6Offset) {
        src.skip(expectedEnd - src.position);
      }
    }
    return blocks;
  }

  /**
   * Collect signature blobs from Section 5 (for round-trip / MirModule rebuild).
   *
   * @returns Signature blobs with absolute-offset Canonical IDs from Sec3.
   */
  public readSignatureBlobs(): AmuSignatureBlob[] {
    AmuReader.noteBulkCall("readSignatureBlobs");
    const blobs: AmuSignatureBlob[] = [];
    const exports: AmuExportEntry[] = this.readExports();
    for (const ex of exports) {
      if (ex.signatureOffset === 0) {
        continue;
      }
      const contract: LookupResult<AmuSignatureContract> = this.readSignaturePayloadAt(
        ex.signatureOffset,
      );
      if (!contract.ok) {
        continue;
      }
      // Re-encode is not needed for MirModule; store raw payload bytes from file.
      const src: ByteSource = new ByteSource(this.bytes, ex.signatureOffset);
      const len: number = src.readU32();
      src.readU8(); // kind
      const payload: Uint8Array = this.bytes.subarray(src.position, src.position + len - 1);
      blobs.push({ canonicalId: ex.canonicalId, bytes: new Uint8Array(payload) });
    }
    return blobs;
  }

  /**
   * Read the query dependency graph (Section 6).
   *
   * @returns The query edges.
   */
  public readQueryEdges(): AmuQueryEdge[] {
    AmuReader.noteBulkCall("readQueryEdges");
    const start: number = this.headerInfo.sec6Offset;
    const end: number = this.view.byteLength;
    const count: number = Math.floor((end - start) / AMU_QUERY_EDGE_SIZE);
    const edges: AmuQueryEdge[] = [];
    for (let i: number = 0; i < count; i++) {
      const offset: number = start + i * AMU_QUERY_EDGE_SIZE;
      const callerCanonicalId: number = this.view.getUint32(offset, true);
      const demandedCanonicalId: number = this.view.getUint32(offset + 4, true);
      edges.push({ callerCanonicalId, demandedCanonicalId });
    }
    return edges;
  }

  /**
   * Read the entire `.amu` file into a fully-decoded {@link MirModule}.
   *
   * This is primarily used for round-trip verification (Milestone 0 acceptance
   * criteria). Production query paths should use the section-specific readers
   * above for zero-allocation access.
   *
   * @returns The decoded module.
   */
  public readAll(): MirModule {
    AmuReader.noteBulkCall("readAll");
    if (this.cachedModule !== null) {
      return this.cachedModule;
    }
    const irDecoded: { mir: MirFunction; types: AmuTypeNode[] }[] = this.readIrBlocks();
    const module: MirModule = {
      moduleHash: this.headerInfo.moduleHash,
      version: this.headerInfo.version,
      strings: this.readStringPool(),
      dependencies: this.readDependencies(),
      foreignSymbols: this.readForeignSymbols(),
      exports: this.readExports(),
      conformances: this.readConformances(),
      signatureBlobs: this.readSignatureBlobs(),
      irBlocks: irDecoded.map((b) => b.mir),
      irTypeTables: irDecoded.map((b) => b.types),
      queryEdges: this.readQueryEdges(),
    };
    this.cachedModule = module;
    return module;
  }
}

/**
 * Decode an {@link AmuTypeNode} from a byte source.
 *
 * @param src - The byte source.
 * @returns The type node.
 */
function decodeAmuTypeNode(src: ByteSource): AmuTypeNode {
  const tag: number = src.readU8();
  switch (tag) {
    case 0x01:
      return { kind: "Primitive", prim: src.readCString() };
    case 0x02: {
      const defId: number = src.readU32();
      const name: string = src.readCString();
      const n: number = src.readU32();
      const args: AmuTypeNode[] = [];
      for (let i: number = 0; i < n; i++) {
        args.push(decodeAmuTypeNode(src));
      }
      return { kind: "Struct", defId, name, args };
    }
    case 0x03: {
      const defId: number = src.readU32();
      const name: string = src.readCString();
      const n: number = src.readU32();
      const args: AmuTypeNode[] = [];
      for (let i: number = 0; i < n; i++) {
        args.push(decodeAmuTypeNode(src));
      }
      return { kind: "Enum", defId, name, args };
    }
    case 0x04: {
      const defId: number = src.readU32();
      const name: string = src.readCString();
      const n: number = src.readU32();
      const args: AmuTypeNode[] = [];
      for (let i: number = 0; i < n; i++) {
        args.push(decodeAmuTypeNode(src));
      }
      return { kind: "Union", defId, name, args };
    }
    case 0x05: {
      const defId: number = src.readU32();
      const name: string = src.readCString();
      const n: number = src.readU32();
      const args: AmuTypeNode[] = [];
      for (let i: number = 0; i < n; i++) {
        args.push(decodeAmuTypeNode(src));
      }
      return { kind: "Opaque", defId, name, args };
    }
    case 0x06: {
      const mutable: boolean = src.readU8() !== 0;
      return { kind: "Ref", mutable, inner: decodeAmuTypeNode(src) };
    }
    case 0x07:
      return { kind: "Ptr", inner: decodeAmuTypeNode(src) };
    case 0x08: {
      const n: number = src.readU32();
      const elems: AmuTypeNode[] = [];
      for (let i: number = 0; i < n; i++) {
        elems.push(decodeAmuTypeNode(src));
      }
      return { kind: "Tuple", elems };
    }
    case 0x09: {
      const length: bigint = src.readU64();
      return { kind: "Array", length, elem: decodeAmuTypeNode(src) };
    }
    case 0x0a:
      return { kind: "Span", elem: decodeAmuTypeNode(src) };
    case 0x0b: {
      const pn: number = src.readU32();
      const params: AmuTypeNode[] = [];
      for (let i: number = 0; i < pn; i++) {
        params.push(decodeAmuTypeNode(src));
      }
      const ret: AmuTypeNode = decodeAmuTypeNode(src);
      const rn: number = src.readU32();
      const raises: AmuTypeNode[] = [];
      for (let i: number = 0; i < rn; i++) {
        raises.push(decodeAmuTypeNode(src));
      }
      // Method-level generic parameters (AMU format v3).
      const gn: number = src.readU32();
      const genericParams: AmuFnGenericParamEntry[] = [];
      for (let i: number = 0; i < gn; i++) {
        const gpId: number = src.readU32();
        const gpName: string = src.readCString();
        genericParams.push({ id: gpId, name: gpName });
      }
      return { kind: "Fn", params, ret, raises, genericParams };
    }
    case 0x0c: {
      const n: number = src.readU32();
      const arms: AmuTypeNode[] = [];
      for (let i: number = 0; i < n; i++) {
        arms.push(decodeAmuTypeNode(src));
      }
      return { kind: "Sum", arms };
    }
    case 0x0d:
      return { kind: "Never" };
    case 0x0e:
      return { kind: "Void" };
    case 0x0f: {
      const id: number = src.readU32();
      const name: string = src.readCString();
      return { kind: "TypeVar", id, name };
    }
    case 0x10:
      return { kind: "Task", result: decodeAmuTypeNode(src) };
    case 0x11:
      return { kind: "MutBypass", inner: decodeAmuTypeNode(src) };
    case 0x12:
      return { kind: "Maybe", inner: decodeAmuTypeNode(src) };
    case 0x13: {
      const enumDefId: number = src.readU32();
      const variantName: string = src.readCString();
      const n: number = src.readU32();
      const args: AmuTypeNode[] = [];
      for (let i: number = 0; i < n; i++) {
        args.push(decodeAmuTypeNode(src));
      }
      return { kind: "EnumVariant", enumDefId, variantName, args };
    }
    case 0x14:
      return { kind: "Error" };
    case 0x15: {
      const n: number = src.readU32();
      const interfaces: { defId: number; name: string; args: AmuTypeNode[] }[] = [];
      for (let i: number = 0; i < n; i++) {
        const defId: number = src.readU32();
        const name: string = src.readCString();
        const an: number = src.readU32();
        const args: AmuTypeNode[] = [];
        for (let j: number = 0; j < an; j++) {
          args.push(decodeAmuTypeNode(src));
        }
        interfaces.push({ defId, name, args });
      }
      return { kind: "Any", interfaces };
    }
    case 0x16: {
      const open: boolean = src.readU8() !== 0;
      const n: number = src.readU32();
      const fields: { name: string; ty: AmuTypeNode }[] = [];
      for (let i: number = 0; i < n; i++) {
        const fname: string = src.readCString();
        fields.push({ name: fname, ty: decodeAmuTypeNode(src) });
      }
      return { kind: "StructRecord", fields, open };
    }
    default:
      return { kind: "Error" };
  }
}

/**
 * Decode an {@link AmuWhereClause} from a byte source.
 *
 * @param src - The byte source.
 * @returns The where-clause.
 */
function decodeAmuWhereClause(src: ByteSource): AmuWhereClause {
  const tag: number = src.readU8();
  switch (tag) {
    case 0x01:
      return { kind: "Bound", lhs: decodeAmuTypeNode(src), rhs: decodeAmuTypeNode(src) };
    case 0x02:
      return { kind: "Equality", lhs: decodeAmuTypeNode(src), rhs: decodeAmuTypeNode(src) };
    case 0x03: {
      const n: number = src.readU32();
      const names: string[] = [];
      for (let i: number = 0; i < n; i++) {
        names.push(src.readCString());
      }
      return { kind: "ReturnDepends", names };
    }
    default:
      return { kind: "Bound", lhs: { kind: "Error" }, rhs: { kind: "Error" } };
  }
}

/**
 * Decode an {@link AmuAttributeEntry} from a byte source.
 *
 * @param src - The byte source.
 * @returns The attribute entry.
 */
function decodeAmuAttributeEntry(src: ByteSource): AmuAttributeEntry {
  const name: string = src.readCString();
  const n: number = src.readU32();
  const args: string[] = [];
  for (let i: number = 0; i < n; i++) {
    args.push(src.readCString());
  }
  return { name, args };
}

/**
 * Decode an {@link AmuSignatureContract} from a byte source positioned at the
 * start of the contract payload (after Sec5 length+kind framing).
 *
 * @param src - The byte source.
 * @returns The decoded contract.
 */
function decodeAmuSignatureContract(src: ByteSource): AmuSignatureContract {
  const defId: number = src.readU32();
  const kindByte: number = src.readU8();
  const itemKind: AmuItemKind | undefined = AMU_ITEM_KIND_FROM_BYTE.get(kindByte);
  const signatureKind: string = src.readCString();
  const name: string = src.readCString();
  const selfType: AmuTypeNode = decodeAmuTypeNode(src);
  const fieldCount: number = src.readU32();
  const fields: AmuSigField[] = [];
  for (let i: number = 0; i < fieldCount; i++) {
    const fname: string = src.readCString();
    const ty: AmuTypeNode = decodeAmuTypeNode(src);
    const offset: number = src.readU32();
    const hasDefault: boolean = src.readU8() !== 0;
    const isPublic: boolean = src.readU8() !== 0;
    fields.push({ name: fname, ty, offset, hasDefault, isPublic });
  }
  const paramCount: number = src.readU32();
  const params: AmuSigParam[] = [];
  for (let i: number = 0; i < paramCount; i++) {
    const pname: string = src.readCString();
    const ty: AmuTypeNode = decodeAmuTypeNode(src);
    const hasDefault: boolean = src.readU8() !== 0;
    params.push({ name: pname, ty, hasDefault });
  }
  const hasRet: number = src.readU8();
  const returnType: AmuTypeNode | null = hasRet === 0 ? null : decodeAmuTypeNode(src);
  const raiseCount: number = src.readU32();
  const raises: AmuTypeNode[] = [];
  for (let i: number = 0; i < raiseCount; i++) {
    raises.push(decodeAmuTypeNode(src));
  }
  const genCount: number = src.readU32();
  const genericParams: { id: number; name: string }[] = [];
  for (let i: number = 0; i < genCount; i++) {
    const id: number = src.readU32();
    const gname: string = src.readCString();
    genericParams.push({ id, name: gname });
  }
  const hasLayout: number = src.readU8();
  let layout: AmuSigLayout | null = null;
  if (hasLayout !== 0) {
    layout = {
      size: src.readU32(),
      align: src.readU32(),
      reprKind: src.readCString(),
      alignN: src.readU32(),
    };
  }
  const whereCount: number = src.remaining > 0 ? src.readU32() : 0;
  const whereClauses: AmuWhereClause[] = [];
  for (let i: number = 0; i < whereCount; i++) {
    whereClauses.push(decodeAmuWhereClause(src));
  }
  const attrCount: number = src.remaining > 0 ? src.readU32() : 0;
  const attributes: AmuAttributeEntry[] = [];
  for (let i: number = 0; i < attrCount; i++) {
    attributes.push(decodeAmuAttributeEntry(src));
  }
  const isVariadic: boolean = src.remaining > 0 ? src.readU8() !== 0 : false;
  // Phase 8 item 3: execution metadata (defaults for truncated payloads).
  const funKind: AmuFunKind = src.remaining > 0 ? decodeFunKindByte(src.readU8()) : "ordinary";
  const visibility: AmuVisibility =
    src.remaining > 0 ? decodeAmuVisibilityByte(src.readU8()) : "non_importable";
  let intrinsicName: string | null = null;
  if (src.remaining > 0) {
    const hasIntrinsic: number = src.readU8();
    if (hasIntrinsic !== 0 && src.remaining > 0) {
      intrinsicName = src.readCString();
    }
  }
  const definingPackageHash: bigint = src.remaining >= 8 ? src.readU64() : 0n;
  const definingModulePathStringIndex: number = src.remaining >= 4 ? src.readU32() : 0;
  const definingCapabilities: AmuPackageCapabilities = {
    readEnv: src.remaining > 0 ? src.readU8() !== 0 : false,
    filesystem: src.remaining > 0 ? src.readU8() !== 0 : false,
    network: src.remaining > 0 ? src.readU8() !== 0 : false,
  };
  return {
    defId,
    itemKind: itemKind === undefined ? "function" : itemKind,
    signatureKind,
    name,
    selfType,
    fields,
    params,
    returnType,
    raises,
    genericParams,
    layout,
    whereClauses,
    attributes,
    isVariadic,
    funKind,
    visibility,
    intrinsicName,
    definingPackageHash,
    definingModulePathStringIndex,
    definingCapabilities,
  };
}

/**
 * Decode {@link AmuFunKind} from a stable byte (mirrors AmuWriter).
 *
 * @param b - Discriminant byte.
 * @returns Function classification.
 */
function decodeFunKindByte(b: number): AmuFunKind {
  switch (b) {
    case 0x01:
      return "const";
    case 0x02:
      return "meta";
    case 0x03:
      return "extern";
    default:
      return "ordinary";
  }
}

/**
 * Parse the AMU file header (Section 0) directly from a DataView.
 *
 * @param view - The DataView over the `.amu` bytes.
 * @returns The parsed header.
 */
function readHeaderFromView(view: DataView): AmuHeader {
  // A truncated or corrupt file must not throw out of the
  // constructor (`RangeError` from a short DataView read) — the cache
  // path's contract is a CLEAN MISS so the file is rebuilt, not a
  // compiler crash. A buffer shorter than the fixed 44-byte header is
  // structurally invalid: return the same zeroed-header shape the
  // magic-mismatch path uses, which `CacheManager.validateHeader`
  // (and every other caller) already classifies as invalid.
  if (view.byteLength < AMU_HEADER_SIZE) {
    return {
      magic: [],
      version: 0,
      moduleHash: 0n,
      sec1Offset: 0,
      sec2Offset: 0,
      sec2bOffset: 0,
      sec3Offset: 0,
      sec4Offset: 0,
      sec5Offset: 0,
      sec6Offset: 0,
    };
  }
  const magic: number[] = [view.getUint8(0), view.getUint8(1), view.getUint8(2), view.getUint8(3)];
  for (let i: number = 0; i < AMU_MAGIC.length; i++) {
    if (magic[i] !== (AMU_MAGIC[i] as number)) {
      // Invalid magic: return a zeroed header so callers can detect the error.
      return {
        magic,
        version: 0,
        moduleHash: 0n,
        sec1Offset: 0,
        sec2Offset: 0,
        sec2bOffset: 0,
        sec3Offset: 0,
        sec4Offset: 0,
        sec5Offset: 0,
        sec6Offset: 0,
      };
    }
  }
  return {
    magic,
    version: view.getUint32(4, true),
    moduleHash: view.getBigUint64(8, true),
    sec1Offset: view.getUint32(16, true),
    sec2Offset: view.getUint32(20, true),
    sec2bOffset: view.getUint32(24, true),
    sec3Offset: view.getUint32(28, true),
    sec4Offset: view.getUint32(32, true),
    sec5Offset: view.getUint32(36, true),
    sec6Offset: view.getUint32(40, true),
  };
}

export { AMU_HEADER_SIZE, AMU_IR_BLOCK_SENTINEL };
