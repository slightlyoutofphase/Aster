/**
 * @file AmuWriter.ts
 * @module asterc.amu.writer
 *
 * Serializes {@link MirModule} structures to deterministic binary `.amu` files.
 *
 * Per §18.1 the AMU layer is a completely standalone serialization layer. Per
 * §18.4 ("Determinism Enforcement") the writer guarantees:
 *  - The string pool (Section 1) is deduplicated and canonically sorted
 *    alphabetically.
 *  - The exported declarations (Section 3) are sorted by Canonical ID.
 *  - The conformances (Section 4) are sorted by Target Type ID.
 *
 * Binary layout is little-endian throughout (§18.2). Section 5 (Typed IR
 * Blocks) contains a length-prefixed MIR bytecode encoding of each
 * {@link MirFunction}; the encoding is defined by the private `MirEncoder`
 * helper in this module and mirrored by the `MirDecoder` in `AmuReader.ts`.
 */

import {
  AMU_CURRENT_VERSION,
  AMU_HEADER_SIZE,
  AMU_ITEM_KIND_BYTES,
  AMU_IR_BLOCK_SENTINEL,
  AMU_MAGIC,
  AMU_MIR_NODE_SIZE,
  AMU_SEC5_KIND_MIR,
  AMU_SEC5_KIND_SIGNATURE,
  type AmuAttributeEntry,
  type AmuConformanceEntry,
  type AmuExportEntry,
  type AmuFunKind,
  type AmuPackageCapabilities,
  type AmuSignatureContract,
  type AmuTypeNode,
  type AmuVisibility,
  type AmuWhereClause,
} from "./AmuFormat";
import {
  type DeferSite,
  type MirBody,
  type MirFunction,
  type MirInstr,
  type MirModule,
  type Operand,
  type Place,
  type Projection,
  type Rvalue,
} from "../mir/MirNodes";
import { createHash } from "node:crypto";

/**
 * A growable little-endian byte buffer used while serializing an AMU file.
 */
class ByteSink {
  /** The underlying byte storage, grown as needed. */
  private buf: Uint8Array;
  /** The current write position. */
  private pos: number = 0;

  /**
   * Construct a `ByteSink` with a given initial capacity.
   *
   * @param capacity - Initial capacity in bytes.
   */
  public constructor(capacity: number = 256) {
    this.buf = new Uint8Array(capacity);
  }

  /**
   * Ensure at least `n` more bytes are writable, growing the buffer if needed.
   *
   * @param n - The number of additional bytes required.
   */
  private ensure(n: number): void {
    if (this.pos + n <= this.buf.length) {
      return;
    }
    let cap: number = this.buf.length;
    while (cap < this.pos + n) {
      cap *= 2;
    }
    const grown: Uint8Array = new Uint8Array(cap);
    grown.set(this.buf);
    this.buf = grown;
  }

  /**
   * The current write position (the file offset of the next byte written).
   */
  public get position(): number {
    return this.pos;
  }

  /**
   * Write a single unsigned byte.
   *
   * @param b - The byte value (0..255).
   */
  public writeU8(b: number): void {
    this.ensure(1);
    this.buf[this.pos] = b & 0xff;
    this.pos += 1;
  }

  /**
   * Write a little-endian unsigned 32-bit integer.
   *
   * @param v - The value.
   */
  public writeU32(v: number): void {
    this.ensure(4);
    const view: DataView = new DataView(this.buf.buffer, this.buf.byteOffset, this.buf.byteLength);
    view.setUint32(this.pos, v >>> 0, true);
    this.pos += 4;
  }

  /**
   * Write a little-endian signed 32-bit integer.
   *
   * @param v - The value.
   */
  public writeI32(v: number): void {
    this.ensure(4);
    const view: DataView = new DataView(this.buf.buffer, this.buf.byteOffset, this.buf.byteLength);
    view.setInt32(this.pos, v | 0, true);
    this.pos += 4;
  }

  /**
   * Write a little-endian unsigned 64-bit integer as a `bigint`.
   *
   * @param v - The value (must be in unsigned 64-bit range).
   */
  public writeU64(v: bigint): void {
    this.ensure(8);
    const view: DataView = new DataView(this.buf.buffer, this.buf.byteOffset, this.buf.byteLength);
    view.setBigUint64(this.pos, v & 0xffff_ffff_ffff_ffffn, true);
    this.pos += 8;
  }

  /**
   * Write a little-endian signed 64-bit integer as a `bigint`.
   *
   * @param v - The value.
   */
  public writeI64(v: bigint): void {
    this.ensure(8);
    const view: DataView = new DataView(this.buf.buffer, this.buf.byteOffset, this.buf.byteLength);
    view.setBigInt64(this.pos, v, true);
    this.pos += 8;
  }

  /**
   * Write a little-endian IEEE-754 double.
   *
   * @param v - The value.
   */
  public writeF64(v: number): void {
    this.ensure(8);
    const view: DataView = new DataView(this.buf.buffer, this.buf.byteOffset, this.buf.byteLength);
    view.setFloat64(this.pos, v, true);
    this.pos += 8;
  }

  /**
   * Write a raw byte sequence.
   *
   * @param bytes - The bytes to write.
   */
  public writeBytes(bytes: Uint8Array): void {
    this.ensure(bytes.length);
    this.buf.set(bytes, this.pos);
    this.pos += bytes.length;
  }

  /**
   * Write a null-terminated UTF-8 string.
   *
   * @param s - The string to write.
   */
  public writeCString(s: string): void {
    const encoded: Uint8Array = new TextEncoder().encode(s);
    this.writeBytes(encoded);
    this.writeU8(0);
  }

  /**
   * Seal the sink into a frozen `Uint8Array` of exactly the written length.
   *
   * @returns The serialized bytes.
   */
  public toBytes(): Uint8Array {
    return this.buf.subarray(0, this.pos);
  }
}

/** MirInstr kind opcodes for the Section 5 bytecode. */
const INSTR_OP: ReadonlyMap<MirInstr["kind"], number> = new Map([
  ["Assign", 0x01],
  ["Borrow", 0x02],
  ["Move", 0x03],
  ["Copy", 0x04],
  ["Call", 0x05],
  ["Goto", 0x06],
  ["Branch", 0x07],
  ["Return", 0x08],
  ["Drop", 0x09],
  ["Suspend", 0x0a],
]);

/**
 * One fixed-width MIR node builder slot (Phase 8 item 7).
 * Layout: `u8 kind | u8 opcode | u16 overflow | u32 a | u32 b | u32 c` = 16 bytes.
 */
interface MirNodeSlots {
  readonly kind: number;
  readonly opcode: number;
  readonly overflow: number;
  readonly a: number;
  readonly b: number;
  readonly c: number;
}

/** Node kind: primary instruction. */
const NODE_KIND_INSTR: number = 0x01;
/** Node kind: overflow payload for a preceding primary. */
const NODE_KIND_OVERFLOW: number = 0x02;
/** Node kind: local declaration. */
const NODE_KIND_LOCAL: number = 0x03;
/** Node kind: block header (id + instr count). */
const NODE_KIND_BLOCK_HDR: number = 0x04;

/**
 * Append one 16-byte MIR node to a sink.
 *
 * @param sink - Destination.
 * @param n - Node slots.
 */
function writeMirNode(sink: ByteSink, n: MirNodeSlots): void {
  sink.writeU8(n.kind & 0xff);
  sink.writeU8(n.opcode & 0xff);
  sink.writeU8(n.overflow & 0xff);
  sink.writeU8((n.overflow >>> 8) & 0xff);
  sink.writeU32(n.a >>> 0);
  sink.writeU32(n.b >>> 0);
  sink.writeU32(n.c >>> 0);
}

/**
 * Build a node-slot record.
 *
 * @param kind - Node kind.
 * @param opcode - Opcode / discriminant.
 * @param overflow - Following overflow-node count.
 * @param a - Payload slot A.
 * @param b - Payload slot B.
 * @param c - Payload slot C.
 * @returns Slot record.
 */
function mirNode(
  kind: number,
  opcode: number,
  overflow: number,
  a: number = 0,
  b: number = 0,
  c: number = 0,
): MirNodeSlots {
  return { kind, opcode, overflow, a, b, c };
}

/**
 * Encode an operand as a sequence of MIR nodes (primary + optional overflow).
 *
 * Primary overflow count is the number of *additional* overflow nodes.
 *
 * @param op - Operand.
 * @returns Node sequence (length ≥ 1).
 */
function encodeOperandNodes(op: Operand): MirNodeSlots[] {
  if (op.kind === "Use") {
    const place = op.place;
    const projNodes: MirNodeSlots[] = [];
    for (const p of place.projections) {
      projNodes.push(...encodeProjectionNodes(p));
    }
    return [
      mirNode(NODE_KIND_OVERFLOW, 0x20, projNodes.length, place.local, place.projections.length, 0),
      ...projNodes,
    ];
  }
  // Const
  const c = op.value;
  switch (c.kind) {
    case "Int": {
      const rawVal: bigint | number = c.value;
      const bigVal: bigint = typeof rawVal === "bigint" ? rawVal : BigInt(rawVal);
      const lo: number = Number(bigVal & 0xffff_ffffn) >>> 0;
      const hi: number = Number((bigVal >> 32n) & 0xffff_ffffn) >>> 0;
      const sign: number = bigVal < 0n ? 1 : 0;
      return [mirNode(NODE_KIND_OVERFLOW, 0x30, 0, c.type, lo, (hi & 0x7fff_ffff) | (sign << 31))];
    }
    case "Float": {
      const buf = new ArrayBuffer(8);
      new DataView(buf).setFloat64(0, c.value, true);
      const view = new DataView(buf);
      return [
        mirNode(
          NODE_KIND_OVERFLOW,
          0x31,
          0,
          c.type,
          view.getUint32(0, true),
          view.getUint32(4, true),
        ),
      ];
    }
    case "Bool":
      return [mirNode(NODE_KIND_OVERFLOW, 0x32, 0, c.value ? 1 : 0, 0, 0)];
    case "Char":
      return [mirNode(NODE_KIND_OVERFLOW, 0x33, 0, c.value, 0, 0)];
    case "Null":
      return [mirNode(NODE_KIND_OVERFLOW, 0x34, 0, c.type, 0, 0)];
    case "Str": {
      // Phase 7/8: Str is `#sN` StringIndex or raw text hashed into slots.
      if (c.value.startsWith("#s")) {
        const idx: number = Number(c.value.slice(2));
        return [mirNode(NODE_KIND_OVERFLOW, 0x35, 0, idx >>> 0, 1, 0)];
      }
      // Fallback: store char codes in overflow nodes (deterministic).
      const bytes = new TextEncoder().encode(c.value);
      const overflowNodes: MirNodeSlots[] = [];
      for (let i: number = 0; i < bytes.length; i += 12) {
        const a =
          (bytes[i] ?? 0) |
          ((bytes[i + 1] ?? 0) << 8) |
          ((bytes[i + 2] ?? 0) << 16) |
          ((bytes[i + 3] ?? 0) << 24);
        const b =
          (bytes[i + 4] ?? 0) |
          ((bytes[i + 5] ?? 0) << 8) |
          ((bytes[i + 6] ?? 0) << 16) |
          ((bytes[i + 7] ?? 0) << 24);
        const cSlot =
          (bytes[i + 8] ?? 0) |
          ((bytes[i + 9] ?? 0) << 8) |
          ((bytes[i + 10] ?? 0) << 16) |
          ((bytes[i + 11] ?? 0) << 24);
        overflowNodes.push(mirNode(NODE_KIND_OVERFLOW, 0x35, 0, a >>> 0, b >>> 0, cSlot >>> 0));
      }
      return [
        mirNode(NODE_KIND_OVERFLOW, 0x35, overflowNodes.length, bytes.length, 0, 0),
        ...overflowNodes,
      ];
    }
    case "Bytes": {
      const overflowNodes: MirNodeSlots[] = [];
      for (let i: number = 0; i < c.value.length; i += 12) {
        const a =
          (c.value[i] ?? 0) |
          ((c.value[i + 1] ?? 0) << 8) |
          ((c.value[i + 2] ?? 0) << 16) |
          ((c.value[i + 3] ?? 0) << 24);
        const b =
          (c.value[i + 4] ?? 0) |
          ((c.value[i + 5] ?? 0) << 8) |
          ((c.value[i + 6] ?? 0) << 16) |
          ((c.value[i + 7] ?? 0) << 24);
        const cSlot =
          (c.value[i + 8] ?? 0) |
          ((c.value[i + 9] ?? 0) << 8) |
          ((c.value[i + 10] ?? 0) << 16) |
          ((c.value[i + 11] ?? 0) << 24);
        overflowNodes.push(mirNode(NODE_KIND_OVERFLOW, 0x36, 0, a >>> 0, b >>> 0, cSlot >>> 0));
      }
      return [
        mirNode(NODE_KIND_OVERFLOW, 0x36, overflowNodes.length, c.value.length, 0, 0),
        ...overflowNodes,
      ];
    }
    case "GlobalRef":
      return [mirNode(NODE_KIND_OVERFLOW, 0x37, 0, c.type, c.defId, 0)];
    default: {
      const _e: never = c;
      void _e;
      return [mirNode(NODE_KIND_OVERFLOW, 0xff, 0, 0, 0, 0)];
    }
  }
}

/**
 * Encode a place projection as nodes.
 *
 * @param p - Projection.
 * @returns Node sequence.
 */
function encodeProjectionNodes(p: Projection): MirNodeSlots[] {
  switch (p.kind) {
    case "Field":
      return [mirNode(NODE_KIND_OVERFLOW, 0x40, 0, p.index, 0, 0)];
    case "Deref":
      return [mirNode(NODE_KIND_OVERFLOW, 0x41, 0, 0, 0, 0)];
    case "Index": {
      const off = encodeOperandNodes(p.offset);
      return [mirNode(NODE_KIND_OVERFLOW, 0x42, off.length, 0, 0, 0), ...off];
    }
    case "Subslice": {
      const from = encodeOperandNodes(p.from);
      const to = encodeOperandNodes(p.to);
      return [
        mirNode(NODE_KIND_OVERFLOW, 0x43, from.length + to.length, from.length, 0, 0),
        ...from,
        ...to,
      ];
    }
    case "Downcast":
      return [mirNode(NODE_KIND_OVERFLOW, 0x44, 0, p.variantIndex, 0, 0)];
    default: {
      const _e: never = p;
      void _e;
      return [mirNode(NODE_KIND_OVERFLOW, 0xff, 0, 0, 0, 0)];
    }
  }
}

/**
 * Encode a place as nodes.
 *
 * @param place - Place.
 * @returns Node sequence.
 */
function encodePlaceNodes(place: Place): MirNodeSlots[] {
  const projNodes: MirNodeSlots[] = [];
  for (const p of place.projections) {
    projNodes.push(...encodeProjectionNodes(p));
  }
  return [
    mirNode(NODE_KIND_OVERFLOW, 0x50, projNodes.length, place.local, place.projections.length, 0),
    ...projNodes,
  ];
}

/**
 * Encode an rvalue as nodes.
 *
 * @param r - Rvalue.
 * @returns Node sequence.
 */
function encodeRvalueNodes(r: Rvalue): MirNodeSlots[] {
  switch (r.kind) {
    case "Use": {
      const ops = encodeOperandNodes(r.operand);
      return [mirNode(NODE_KIND_OVERFLOW, 0x10, ops.length, 0, 0, 0), ...ops];
    }
    case "BinOp": {
      const lhs = encodeOperandNodes(r.lhs);
      const rhs = encodeOperandNodes(r.rhs);
      return [
        mirNode(
          NODE_KIND_OVERFLOW,
          0x11,
          lhs.length + rhs.length,
          binaryOpCode(r.op),
          r.type,
          lhs.length,
        ),
        ...lhs,
        ...rhs,
      ];
    }
    case "UnaryOp": {
      const ops = encodeOperandNodes(r.operand);
      return [mirNode(NODE_KIND_OVERFLOW, 0x12, ops.length, unaryOpCode(r.op), r.type, 0), ...ops];
    }
    case "Cast": {
      const ops = encodeOperandNodes(r.operand);
      return [mirNode(NODE_KIND_OVERFLOW, 0x13, ops.length, r.type, 0, 0), ...ops];
    }
    case "Ref": {
      const pl = encodePlaceNodes(r.place);
      return [mirNode(NODE_KIND_OVERFLOW, 0x14, pl.length, r.mutable ? 1 : 0, 0, 0), ...pl];
    }
    case "Ptr": {
      const pl = encodePlaceNodes(r.place);
      return [mirNode(NODE_KIND_OVERFLOW, 0x15, pl.length, 0, 0, 0), ...pl];
    }
    case "Len": {
      const ops = encodeOperandNodes(r.operand);
      return [mirNode(NODE_KIND_OVERFLOW, 0x16, ops.length, 0, 0, 0), ...ops];
    }
    case "Discriminant": {
      const ops = encodeOperandNodes(r.operand);
      return [mirNode(NODE_KIND_OVERFLOW, 0x17, ops.length, 0, 0, 0), ...ops];
    }
    case "Aggregate": {
      const fieldNodes: MirNodeSlots[] = [];
      for (const f of r.fields) {
        fieldNodes.push(...encodeOperandNodes(f));
      }
      return [
        mirNode(NODE_KIND_OVERFLOW, 0x18, fieldNodes.length, r.ty, r.fields.length, 0),
        ...fieldNodes,
      ];
    }
    case "Repeat": {
      const ops = encodeOperandNodes(r.operand);
      const lo: number = Number(r.count & 0xffff_ffffn) >>> 0;
      const hi: number = Number((r.count >> 32n) & 0xffff_ffffn) >>> 0;
      return [mirNode(NODE_KIND_OVERFLOW, 0x19, ops.length, r.type, lo, hi), ...ops];
    }
    case "Null":
      return [mirNode(NODE_KIND_OVERFLOW, 0x1a, 0, r.type, 0, 0)];
    default: {
      const _e: never = r;
      void _e;
      return [mirNode(NODE_KIND_OVERFLOW, 0xff, 0, 0, 0, 0)];
    }
  }
}

/**
 * Encode one MIR instruction as a primary node + overflow nodes
 * (Phase 8 item 7).
 *
 * @param instr - Instruction.
 * @returns Node sequence starting with a primary INSTR node.
 */
function encodeInstrNodes(instr: MirInstr): MirNodeSlots[] {
  const op: number | undefined = INSTR_OP.get(instr.kind);
  const opcode: number = op === undefined ? 0xff : op;
  switch (instr.kind) {
    case "Assign": {
      const pl = encodePlaceNodes(instr.place);
      const rv = encodeRvalueNodes(instr.rvalue);
      const overflow = pl.length + rv.length;
      return [mirNode(NODE_KIND_INSTR, opcode, overflow, pl.length, 0, 0), ...pl, ...rv];
    }
    case "Borrow": {
      const dest = encodePlaceNodes(instr.dest);
      const pl = encodePlaceNodes(instr.place);
      return [
        mirNode(
          NODE_KIND_INSTR,
          opcode,
          dest.length + pl.length,
          instr.mode === "Unique" ? 1 : 0,
          dest.length,
          0,
        ),
        ...dest,
        ...pl,
      ];
    }
    case "Move":
    case "Copy": {
      const dest = encodePlaceNodes(instr.dest);
      const src = encodePlaceNodes(instr.src);
      return [
        mirNode(NODE_KIND_INSTR, opcode, dest.length + src.length, dest.length, 0, 0),
        ...dest,
        ...src,
      ];
    }
    case "Call": {
      const dest = encodePlaceNodes(instr.dest);
      const func = encodeOperandNodes(instr.func);
      const argNodes: MirNodeSlots[] = [];
      for (const a of instr.args) {
        argNodes.push(...encodeOperandNodes(a));
      }
      const unwindFlag: number = instr.unwind === null ? 0 : 1;
      const unwindId: number = instr.unwind === null ? 0 : instr.unwind;
      // Layout header overflow node: a=destLen, b=funcLen, c=argNodesLen.
      const layoutHdr = mirNode(
        NODE_KIND_OVERFLOW,
        0x05,
        0,
        dest.length,
        func.length,
        argNodes.length,
      );
      const overflow = 1 + dest.length + func.length + argNodes.length;
      return [
        mirNode(
          NODE_KIND_INSTR,
          opcode,
          overflow,
          instr.next,
          unwindFlag | ((instr.args.length & 0xff) << 8),
          unwindId,
        ),
        layoutHdr,
        ...dest,
        ...func,
        ...argNodes,
      ];
    }
    case "Goto":
      return [mirNode(NODE_KIND_INSTR, opcode, 0, instr.target, 0, 0)];
    case "Branch": {
      const cond = encodeOperandNodes(instr.cond);
      return [mirNode(NODE_KIND_INSTR, opcode, cond.length, instr.then, instr.else, 0), ...cond];
    }
    case "Return": {
      const val = encodeOperandNodes(instr.value);
      return [mirNode(NODE_KIND_INSTR, opcode, val.length, 0, 0, 0), ...val];
    }
    case "Drop": {
      const pl = encodePlaceNodes(instr.place);
      return [mirNode(NODE_KIND_INSTR, opcode, pl.length, 0, 0, 0), ...pl];
    }
    case "Suspend":
      // Slot `b` carries the cancellation-shielding flag (Spec §12.3).
      // `Suspend.shielded` gates CAsyncLowering's cancellation-check
      // emission; dropping it through Section 5 would silently unshield
      // the awaited region in every AMU-loaded async body.
      return [
        mirNode(NODE_KIND_INSTR, opcode, 0, instr.resumeBlock, instr.shielded === true ? 1 : 0, 0),
      ];
    default: {
      const _e: never = instr;
      void _e;
      return [mirNode(NODE_KIND_INSTR, 0xff, 0, 0, 0, 0)];
    }
  }
}

/**
 * Encode a {@link MirBody} as fixed-width 16-byte nodes (Phase 8 item 7).
 *
 * Layout:
 * - `u32 localCount`
 * - `localCount` LOCAL nodes
 * - `u32 argCount`
 * - `u32 blockCount`
 * - per block:
 *   - `u32 payloadByteLen` (exact byte length of following nodes)
 *   - BLOCK_HDR node + instruction primary/overflow nodes
 *
 * @param sink - The byte sink.
 * @param body - The body.
 */
function encodeBody(sink: ByteSink, body: MirBody): void {
  sink.writeU32(body.locals.length);
  for (const local of body.locals) {
    writeMirNode(sink, mirNode(NODE_KIND_LOCAL, 0, 0, local.id, local.type, local.mutable ? 1 : 0));
  }
  sink.writeU32(body.argCount);
  sink.writeU32(body.blocks.length);
  // Async `defer` sites (Spec §7.4 / Master Plan §17.14) are flagged
  // per-block in the BLOCK_HDR node's otherwise-zero `c` slot. The
  // flag is additive: a reader without slot-`c` support decodes the
  // body unchanged (the defer side block is then an ordinary
  // unreachable block), while conformant readers reconstruct
  // `MirBody.deferSites` exactly. Without this flag, async `defer`
  // semantics are silently lost for every function reloaded from an
  // AMU dependency cache.
  const deferBlockIds: ReadonlySet<number> = new Set(
    (body.deferSites ?? []).map((s: DeferSite): number => s.blockId),
  );
  for (const block of body.blocks) {
    const isDeferSite: boolean = deferBlockIds.has(block.id);
    const nodes: MirNodeSlots[] = [
      mirNode(NODE_KIND_BLOCK_HDR, 0, 0, block.id, block.instructions.length, isDeferSite ? 1 : 0),
    ];
    for (const instr of block.instructions) {
      nodes.push(...encodeInstrNodes(instr));
    }
    const payloadByteLen: number = nodes.length * AMU_MIR_NODE_SIZE;
    sink.writeU32(payloadByteLen);
    for (const n of nodes) {
      writeMirNode(sink, n);
    }
  }
}

/**
 * Encode a {@link MirFunction} with its portable type table.
 *
 * Layout (Phase 7 item 5 — no DefId-name table):
 * `u32 typeCount` + `AmuTypeNode × typeCount` +
 * `defId(u32 Canonical ID)` + `signatureType(u32)` + `hasBody(u8)` + body?
 *
 * TypeIds inside `fn` are dense indices into `types`. DefIds / GlobalRefs
 * are partitioned Spec §14.3.1 Canonical IDs.
 *
 * @param fn    - The function (TypeIds are table indices; DefIds are Canonical).
 * @param types - Portable type table for `fn`.
 * @returns The serialized bytes.
 */
function encodeMirFunction(fn: MirFunction, types: readonly AmuTypeNode[]): Uint8Array {
  const sink: ByteSink = new ByteSink(64);
  sink.writeU32(types.length);
  for (const t of types) {
    encodeAmuTypeNode(sink, t);
  }
  sink.writeU32(fn.defId);
  sink.writeU32(fn.signatureType);
  if (fn.body === null) {
    sink.writeU8(0);
  } else {
    sink.writeU8(1);
    encodeBody(sink, fn.body);
  }
  return sink.toBytes();
}

/** Maps each BinaryOp to its 1-byte opcode. */
const BINARY_OP_CODES: ReadonlyMap<string, number> = new Map([
  ["Add", 0x01],
  ["Sub", 0x02],
  ["Mul", 0x03],
  ["Div", 0x04],
  ["Rem", 0x05],
  ["AddChecked", 0x06],
  ["SubChecked", 0x07],
  ["MulChecked", 0x08],
  ["BitAnd", 0x09],
  ["BitOr", 0x0a],
  ["BitXor", 0x0b],
  ["Shl", 0x0c],
  ["Shr", 0x0d],
  ["Eq", 0x0e],
  ["Ne", 0x0f],
  ["Lt", 0x10],
  ["Le", 0x11],
  ["Gt", 0x12],
  ["Ge", 0x13],
  ["And", 0x14],
  ["Or", 0x15],
]);

/** Maps each UnaryOp to its 1-byte opcode. */
const UNARY_OP_CODES: ReadonlyMap<string, number> = new Map([
  ["Neg", 0x01],
  ["Not", 0x02],
  ["BitNot", 0x03],
]);

/**
 * Look up the 1-byte opcode for a BinaryOp string.
 *
 * @param op - The operator.
 * @returns The opcode byte.
 */
function binaryOpCode(op: string): number {
  const v: number | undefined = BINARY_OP_CODES.get(op);
  return v === undefined ? 0xff : v;
}

/**
 * Look up the 1-byte opcode for a UnaryOp string.
 *
 * @param op - The operator.
 * @returns The opcode byte.
 */
function unaryOpCode(op: string): number {
  const v: number | undefined = UNARY_OP_CODES.get(op);
  return v === undefined ? 0xff : v;
}

/**
 * Build the deduplicated, alphabetically-sorted string pool (Section 1) and
 * return the sorted string array.
 *
 * @param module - The module whose strings are being pooled.
 * @returns The sorted strings.
 */
function buildStringPool(module: MirModule): readonly string[] {
  const set: Set<string> = new Set();
  for (const s of module.strings) {
    set.add(s);
  }
  return Array.from(set).sort();
}

/**
 * Encode an {@link AmuTypeNode} into a growable sink (standalone AMU schema).
 *
 * @param sink - The destination sink.
 * @param ty - The type node.
 */
function encodeAmuTypeNode(sink: ByteSink, ty: AmuTypeNode): void {
  switch (ty.kind) {
    case "Primitive":
      sink.writeU8(0x01);
      sink.writeCString(ty.prim);
      break;
    case "Struct":
      sink.writeU8(0x02);
      sink.writeU32(ty.defId);
      sink.writeCString(ty.name);
      sink.writeU32(ty.args.length);
      for (const a of ty.args) {
        encodeAmuTypeNode(sink, a);
      }
      break;
    case "Enum":
      sink.writeU8(0x03);
      sink.writeU32(ty.defId);
      sink.writeCString(ty.name);
      sink.writeU32(ty.args.length);
      for (const a of ty.args) {
        encodeAmuTypeNode(sink, a);
      }
      break;
    case "Union":
      sink.writeU8(0x04);
      sink.writeU32(ty.defId);
      sink.writeCString(ty.name);
      sink.writeU32(ty.args.length);
      for (const a of ty.args) {
        encodeAmuTypeNode(sink, a);
      }
      break;
    case "Opaque":
      sink.writeU8(0x05);
      sink.writeU32(ty.defId);
      sink.writeCString(ty.name);
      sink.writeU32(ty.args.length);
      for (const a of ty.args) {
        encodeAmuTypeNode(sink, a);
      }
      break;
    case "Ref":
      sink.writeU8(0x06);
      sink.writeU8(ty.mutable ? 1 : 0);
      encodeAmuTypeNode(sink, ty.inner);
      break;
    case "Ptr":
      sink.writeU8(0x07);
      encodeAmuTypeNode(sink, ty.inner);
      break;
    case "Tuple":
      sink.writeU8(0x08);
      sink.writeU32(ty.elems.length);
      for (const e of ty.elems) {
        encodeAmuTypeNode(sink, e);
      }
      break;
    case "Array":
      sink.writeU8(0x09);
      sink.writeU64(ty.length);
      encodeAmuTypeNode(sink, ty.elem);
      break;
    case "Span":
      sink.writeU8(0x0a);
      encodeAmuTypeNode(sink, ty.elem);
      break;
    case "Fn":
      sink.writeU8(0x0b);
      sink.writeU32(ty.params.length);
      for (const p of ty.params) {
        encodeAmuTypeNode(sink, p);
      }
      encodeAmuTypeNode(sink, ty.ret);
      sink.writeU32(ty.raises.length);
      for (const r of ty.raises) {
        encodeAmuTypeNode(sink, r);
      }
      break;
    case "Sum":
      sink.writeU8(0x0c);
      sink.writeU32(ty.arms.length);
      for (const a of ty.arms) {
        encodeAmuTypeNode(sink, a);
      }
      break;
    case "Never":
      sink.writeU8(0x0d);
      break;
    case "Void":
      sink.writeU8(0x0e);
      break;
    case "TypeVar":
      sink.writeU8(0x0f);
      sink.writeU32(ty.id);
      sink.writeCString(ty.name);
      break;
    case "Task":
      sink.writeU8(0x10);
      encodeAmuTypeNode(sink, ty.result);
      break;
    case "MutBypass":
      sink.writeU8(0x11);
      encodeAmuTypeNode(sink, ty.inner);
      break;
    case "Maybe":
      sink.writeU8(0x12);
      encodeAmuTypeNode(sink, ty.inner);
      break;
    case "EnumVariant":
      sink.writeU8(0x13);
      sink.writeU32(ty.enumDefId);
      sink.writeCString(ty.variantName);
      sink.writeU32(ty.args.length);
      for (const a of ty.args) {
        encodeAmuTypeNode(sink, a);
      }
      break;
    case "Error":
      sink.writeU8(0x14);
      break;
    case "Any":
      sink.writeU8(0x15);
      sink.writeU32(ty.interfaces.length);
      for (const iface of ty.interfaces) {
        sink.writeU32(iface.defId);
        sink.writeCString(iface.name);
        sink.writeU32(iface.args.length);
        for (const a of iface.args) {
          encodeAmuTypeNode(sink, a);
        }
      }
      break;
    case "StructRecord":
      sink.writeU8(0x16);
      sink.writeU8(ty.open ? 1 : 0);
      sink.writeU32(ty.fields.length);
      for (const f of ty.fields) {
        sink.writeCString(f.name);
        encodeAmuTypeNode(sink, f.ty);
      }
      break;
    default: {
      const _exhaustive: never = ty;
      void _exhaustive;
      sink.writeU8(0x14);
      break;
    }
  }
}

/**
 * Encode a complete {@link AmuSignatureContract} to raw Sec5 payload bytes
 * (without the outer length/kind framing).
 *
 * @param contract - The signature contract.
 * @returns The encoded bytes.
 */
/**
 * Encode an {@link AmuWhereClause} into the sink.
 *
 * @param sink   - The destination sink.
 * @param clause - The where-clause.
 */
function encodeAmuWhereClause(sink: ByteSink, clause: AmuWhereClause): void {
  switch (clause.kind) {
    case "Bound":
      sink.writeU8(0x01);
      encodeAmuTypeNode(sink, clause.lhs);
      encodeAmuTypeNode(sink, clause.rhs);
      break;
    case "Equality":
      sink.writeU8(0x02);
      encodeAmuTypeNode(sink, clause.lhs);
      encodeAmuTypeNode(sink, clause.rhs);
      break;
    case "ReturnDepends":
      sink.writeU8(0x03);
      sink.writeU32(clause.names.length);
      for (const n of clause.names) {
        sink.writeCString(n);
      }
      break;
    default: {
      const _exhaustive: never = clause;
      void _exhaustive;
      break;
    }
  }
}

/**
 * Encode an {@link AmuAttributeEntry} into the sink.
 *
 * @param sink - The destination sink.
 * @param attr - The attribute entry.
 */
function encodeAmuAttributeEntry(sink: ByteSink, attr: AmuAttributeEntry): void {
  sink.writeCString(attr.name);
  sink.writeU32(attr.args.length);
  for (const a of attr.args) {
    sink.writeCString(a);
  }
}

/**
 * Encode a complete {@link AmuSignatureContract} to raw Sec5 payload bytes
 * (without the outer length/kind framing).
 *
 * @param contract - The signature contract.
 * @returns The encoded bytes.
 */
export function encodeAmuSignatureContract(contract: AmuSignatureContract): Uint8Array {
  const sink: ByteSink = new ByteSink(128);
  sink.writeU32(contract.defId);
  const kindByte: number | undefined = AMU_ITEM_KIND_BYTES.get(contract.itemKind);
  sink.writeU8(kindByte === undefined ? 0 : kindByte);
  sink.writeCString(contract.signatureKind);
  sink.writeCString(contract.name);
  encodeAmuTypeNode(sink, contract.selfType);
  sink.writeU32(contract.fields.length);
  for (const f of contract.fields) {
    sink.writeCString(f.name);
    encodeAmuTypeNode(sink, f.ty);
    sink.writeU32(f.offset);
    sink.writeU8(f.hasDefault ? 1 : 0);
  }
  sink.writeU32(contract.params.length);
  for (const p of contract.params) {
    sink.writeCString(p.name);
    encodeAmuTypeNode(sink, p.ty);
    sink.writeU8(p.hasDefault ? 1 : 0);
  }
  if (contract.returnType === null) {
    sink.writeU8(0);
  } else {
    sink.writeU8(1);
    encodeAmuTypeNode(sink, contract.returnType);
  }
  sink.writeU32(contract.raises.length);
  for (const r of contract.raises) {
    encodeAmuTypeNode(sink, r);
  }
  sink.writeU32(contract.genericParams.length);
  for (const g of contract.genericParams) {
    sink.writeU32(g.id);
    sink.writeCString(g.name);
  }
  if (contract.layout === null) {
    sink.writeU8(0);
  } else {
    sink.writeU8(1);
    sink.writeU32(contract.layout.size);
    sink.writeU32(contract.layout.align);
    sink.writeCString(contract.layout.reprKind);
    sink.writeU32(contract.layout.alignN);
  }
  sink.writeU32(contract.whereClauses.length);
  for (const wc of contract.whereClauses) {
    encodeAmuWhereClause(sink, wc);
  }
  sink.writeU32(contract.attributes.length);
  for (const attr of contract.attributes) {
    encodeAmuAttributeEntry(sink, attr);
  }
  sink.writeU8(contract.isVariadic ? 1 : 0);
  // Phase 8 item 3: execution metadata (no AST).
  sink.writeU8(encodeFunKindByte(contract.funKind));
  sink.writeU8(contract.visibility === "public" ? 0x01 : 0x00);
  if (contract.intrinsicName === null) {
    sink.writeU8(0);
  } else {
    sink.writeU8(1);
    sink.writeCString(contract.intrinsicName);
  }
  sink.writeU64(contract.definingPackageHash);
  sink.writeU32(contract.definingModulePathStringIndex);
  sink.writeU8(contract.definingCapabilities.readEnv ? 1 : 0);
  sink.writeU8(contract.definingCapabilities.filesystem ? 1 : 0);
  sink.writeU8(contract.definingCapabilities.network ? 1 : 0);
  return sink.toBytes();
}

/**
 * Compute a stable 64-bit IR hash over canonical Section 5 MIR payload
 * bytes (Phase 8 item 13). Independent of Section 3 signature hashes.
 *
 * @param mirPayloadBytes - Encoded MIR function bytes (no Sec5 framing).
 * @returns Low 64 bits of SHA-256 of the payload.
 */
export function computeIrHash(mirPayloadBytes: Uint8Array): bigint {
  const digest: Buffer = createHash("sha256").update(mirPayloadBytes).digest();
  return digest.readBigUInt64LE(digest.length - 8);
}

/**
 * Encode {@link AmuFunKind} as a single stable byte.
 *
 * @param kind - Function classification.
 * @returns Discriminant byte.
 */
function encodeFunKindByte(kind: AmuFunKind): number {
  switch (kind) {
    case "ordinary":
      return 0x00;
    case "const":
      return 0x01;
    case "meta":
      return 0x02;
    case "extern":
      return 0x03;
    default: {
      const _exhaustive: never = kind;
      void _exhaustive;
      return 0x00;
    }
  }
}

/**
 * Decode {@link AmuFunKind} from a byte.
 *
 * @param b - Discriminant byte.
 * @returns Function classification.
 */
export function decodeFunKindByte(b: number): AmuFunKind {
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
 * Default package capabilities (all denied) for contracts that omit bits.
 *
 * @returns Zeroed capability set.
 */
export function defaultAmuCapabilities(): AmuPackageCapabilities {
  return { readEnv: false, filesystem: false, network: false };
}

/**
 * Default visibility for legacy-shaped synthetic contracts.
 *
 * @returns `"public"`.
 */
export function defaultAmuVisibility(): AmuVisibility {
  return "public";
}

/**
 * Serialize a complete {@link MirModule} to a deterministic `.amu` byte array.
 *
 * Section 5 layout (§14.3.1 / §18.2): contiguous length-prefixed chunks.
 * Each chunk is `[u32 payloadLen][u8 kind][payload…]` where kind is
 * {@link AMU_SEC5_KIND_SIGNATURE} or {@link AMU_SEC5_KIND_MIR}.
 *
 * Export/conformance `signatureOffset` / `irBlockOffset` fields on the input
 * `MirModule` are treated as **indices** into `signatureBlobs` / `irBlocks`
 * (or {@link AMU_IR_BLOCK_SENTINEL}). Absolute file offsets are patched into
 * Sections 3 and 4 after Section 5 is laid out.
 *
 * Ephemeral (negative) Canonical IDs are stripped from Sec3/6 (§3 Ephemeral
 * DefId Space).
 *
 * @param module - The module to serialize.
 * @returns The serialized bytes.
 */
export function writeAmu(module: MirModule): Uint8Array {
  const strings: readonly string[] = buildStringPool(module);

  const sortedExports: AmuExportEntry[] = [...module.exports]
    .filter((e) => e.canonicalId >= 0)
    .sort((a, b) => a.canonicalId - b.canonicalId);
  const sortedConformances: AmuConformanceEntry[] = [...module.conformances].sort((a, b) => {
    if (a.targetTypeId !== b.targetTypeId) {
      return a.targetTypeId - b.targetTypeId;
    }
    return a.interfaceId - b.interfaceId;
  });
  const filteredEdges = module.queryEdges.filter(
    (e) => e.callerCanonicalId > 0 && e.demandedCanonicalId > 0,
  );

  const irBlockBytes: Uint8Array[] = module.irBlocks.map((fn: MirFunction, i: number): Uint8Array =>
    encodeMirFunction(fn, module.irTypeTables[i] ?? []),
  );
  const sigBlobs = module.signatureBlobs;

  const sink: ByteSink = new ByteSink(1024);

  // Reserve the header; we'll come back and fill in the offsets once known.
  for (let i: number = 0; i < AMU_HEADER_SIZE; i++) {
    sink.writeU8(0);
  }

  // Section 1: String Pool — record byte offsets relative to Sec1 start
  // (Spec §14.3.1 StringIndex addressing).
  const sec1Offset: number = sink.position;
  const stringByteOffsets: number[] = [];
  for (const s of strings) {
    stringByteOffsets.push(sink.position - sec1Offset);
    sink.writeCString(s);
  }

  // Section 2: Dependency Manifest.
  const sec2Offset: number = sink.position;
  for (const dep of module.dependencies) {
    sink.writeU64(dep.hash);
    const pathByteOff: number =
      dep.pathStringIndex >= 0 && dep.pathStringIndex < stringByteOffsets.length
        ? (stringByteOffsets[dep.pathStringIndex] as number)
        : dep.pathStringIndex;
    sink.writeU32(pathByteOff);
  }

  // Foreign Symbol Table (adjacent to Section 2).
  const sec2bOffset: number = sink.position;
  for (const fs of module.foreignSymbols) {
    sink.writeU32(fs.dependencyIndex);
    sink.writeU32(fs.remoteCanonicalId);
  }

  // Section 3: Exports — write with placeholder offsets; patch after Sec5.
  const sec3Offset: number = sink.position;
  const exportPatchSites: { sigPos: number; irPos: number; sigIdx: number; irIdx: number }[] = [];
  for (const ex of sortedExports) {
    const kindByte: number | undefined = AMU_ITEM_KIND_BYTES.get(ex.itemKind);
    sink.writeU32(ex.canonicalId);
    sink.writeU8(kindByte === undefined ? 0 : kindByte);
    const nameByteOff: number =
      ex.nameStringIndex >= 0 && ex.nameStringIndex < stringByteOffsets.length
        ? (stringByteOffsets[ex.nameStringIndex] as number)
        : ex.nameStringIndex;
    sink.writeU32(nameByteOff);
    sink.writeU64(ex.signatureHash);
    const sigPos: number = sink.position;
    sink.writeU32(0);
    const irPos: number = sink.position;
    sink.writeU32(0);
    exportPatchSites.push({
      sigPos,
      irPos,
      sigIdx: ex.signatureOffset,
      irIdx: ex.irBlockOffset,
    });
  }

  // Section 4: Conformances — placeholder offsets.
  const sec4Offset: number = sink.position;
  const confPatchSites: { sigPos: number; irPos: number; sigIdx: number; irIdx: number }[] = [];
  for (const c of sortedConformances) {
    sink.writeU32(c.targetTypeId);
    sink.writeU32(c.interfaceId);
    const uuid: Uint8Array = c.witnessUuid;
    const padded: Uint8Array = uuid.length === 16 ? uuid : padUuid(uuid);
    sink.writeBytes(padded);
    sink.writeU64(c.irHash);
    const sigPos: number = sink.position;
    sink.writeU32(0);
    const irPos: number = sink.position;
    sink.writeU32(0);
    confPatchSites.push({
      sigPos,
      irPos,
      sigIdx: c.signatureOffset,
      irIdx: c.irBlockOffset,
    });
  }

  // Section 5: signature blobs then MIR blocks, recording absolute offsets.
  const sec5Offset: number = sink.position;
  const sigAbsOffsets: number[] = [];
  for (const blob of sigBlobs) {
    sigAbsOffsets.push(sink.position);
    // payloadLen includes the kind byte + contract bytes.
    sink.writeU32(1 + blob.bytes.length);
    sink.writeU8(AMU_SEC5_KIND_SIGNATURE);
    sink.writeBytes(blob.bytes);
  }
  const mirAbsOffsets: number[] = [];
  for (const blockBytes of irBlockBytes) {
    mirAbsOffsets.push(sink.position);
    sink.writeU32(1 + blockBytes.length);
    sink.writeU8(AMU_SEC5_KIND_MIR);
    sink.writeBytes(blockBytes);
  }

  // Section 6: Query Dependency Graph.
  const sec6Offset: number = sink.position;
  for (const e of filteredEdges) {
    sink.writeU32(e.callerCanonicalId);
    sink.writeU32(e.demandedCanonicalId);
  }

  const finalBytes: Uint8Array = sink.toBytes();
  const view: DataView = new DataView(
    finalBytes.buffer,
    finalBytes.byteOffset,
    finalBytes.byteLength,
  );

  // Patch Sec3 absolute offsets.
  // Master Plan §15.1 Issue 3: every export/conformance entry
  // must carry either a correct absolute byte offset into Section 5 (for
  // items that retain an IR block / signature blob) or the exact sentinel
  // `0xFFFFFFFF` (for ordinary functions / conformances that are
  // deliberately excluded from Section 5). No entry may contain a zero or
  // out-of-range absolute offset. The `sigIdx` / `irIdx` fields on the input
  // MirModule are indices into the selectively retained `signatureBlobs` /
  // `irBlocks` arrays, or `AMU_IR_BLOCK_SENTINEL` for items deliberately
  // excluded from Section 5. Under selective Section 5 retention
  // (const/meta/generic/@inline only), ordinary functions carry
  // `irIdx === AMU_IR_BLOCK_SENTINEL`; their Sec3 `irBlockOffset` must
  // serialize as the sentinel, never as `0` or a stale in-range index that
  // points at a different function's block.
  for (const site of exportPatchSites) {
    const sigAbs: number =
      site.sigIdx === AMU_IR_BLOCK_SENTINEL
        ? AMU_IR_BLOCK_SENTINEL
        : site.sigIdx >= 0 && site.sigIdx < sigAbsOffsets.length
          ? (sigAbsOffsets[site.sigIdx] as number)
          : AMU_IR_BLOCK_SENTINEL;
    const irAbs: number =
      site.irIdx === AMU_IR_BLOCK_SENTINEL
        ? AMU_IR_BLOCK_SENTINEL
        : site.irIdx >= 0 && site.irIdx < mirAbsOffsets.length
          ? (mirAbsOffsets[site.irIdx] as number)
          : AMU_IR_BLOCK_SENTINEL;
    view.setUint32(site.sigPos, sigAbs, true);
    view.setUint32(site.irPos, irAbs, true);
  }
  // Patch Sec4 absolute offsets (same sentinel discipline as Sec3).
  for (const site of confPatchSites) {
    const sigAbs: number =
      site.sigIdx === AMU_IR_BLOCK_SENTINEL
        ? AMU_IR_BLOCK_SENTINEL
        : site.sigIdx >= 0 && site.sigIdx < sigAbsOffsets.length
          ? (sigAbsOffsets[site.sigIdx] as number)
          : AMU_IR_BLOCK_SENTINEL;
    const irAbs: number =
      site.irIdx === AMU_IR_BLOCK_SENTINEL
        ? AMU_IR_BLOCK_SENTINEL
        : site.irIdx >= 0 && site.irIdx < mirAbsOffsets.length
          ? (mirAbsOffsets[site.irIdx] as number)
          : AMU_IR_BLOCK_SENTINEL;
    view.setUint32(site.sigPos, sigAbs, true);
    view.setUint32(site.irPos, irAbs, true);
  }

  // Write header.
  view.setUint8(0, AMU_MAGIC[0] as number);
  view.setUint8(1, AMU_MAGIC[1] as number);
  view.setUint8(2, AMU_MAGIC[2] as number);
  view.setUint8(3, AMU_MAGIC[3] as number);
  view.setUint32(4, AMU_CURRENT_VERSION, true);
  view.setBigUint64(8, module.moduleHash & 0xffff_ffff_ffff_ffffn, true);
  view.setUint32(16, sec1Offset, true);
  view.setUint32(20, sec2Offset, true);
  view.setUint32(24, sec2bOffset, true);
  view.setUint32(28, sec3Offset, true);
  view.setUint32(32, sec4Offset, true);
  view.setUint32(36, sec5Offset, true);
  view.setUint32(40, sec6Offset, true);

  return finalBytes;
}

/**
 * Pad or truncate a UUID to exactly 16 bytes.
 *
 * @param uuid - The input bytes.
 * @returns A 16-byte array.
 */
function padUuid(uuid: Uint8Array): Uint8Array {
  const out: Uint8Array = new Uint8Array(16);
  const n: number = Math.min(uuid.length, 16);
  for (let i: number = 0; i < n; i++) {
    out[i] = uuid[i] as number;
  }
  return out;
}

/**
 * Convenience: serialize a {@link MirModule} and return its bytes as a Node.js
 * `Buffer`. Used by the CacheManager when writing `.amu` files to disk.
 *
 * @param module - The module to serialize.
 * @returns A Node.js Buffer containing the serialized bytes.
 */
export function writeAmuBuffer(module: MirModule): Buffer {
  return Buffer.from(writeAmu(module));
}
