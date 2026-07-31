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
  AMU_SEC5_KIND_MIR,
  AMU_SEC5_KIND_SIGNATURE,
  type AmuAttributeEntry,
  type AmuConformanceEntry,
  type AmuExportEntry,
  type AmuSignatureContract,
  type AmuTypeNode,
  type AmuWhereClause,
} from "./AmuFormat";
import {
  type BasicBlock,
  type Constant,
  type LocalDecl,
  type MirBody,
  type MirFunction,
  type MirInstr,
  type MirModule,
  type Operand,
  type Place,
  type Projection,
  type Rvalue,
} from "../mir/MirNodes";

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

/** Rvalue kind opcodes. */
const RVALUE_OP: ReadonlyMap<Rvalue["kind"], number> = new Map([
  ["Use", 0x10],
  ["BinOp", 0x11],
  ["UnaryOp", 0x12],
  ["Cast", 0x13],
  ["Ref", 0x14],
  ["Ptr", 0x15],
  ["Len", 0x16],
  ["Discriminant", 0x17],
  ["Aggregate", 0x18],
  ["Repeat", 0x19],
  ["Null", 0x1a],
]);

/** Operand kind opcodes. */
const OPERAND_OP: ReadonlyMap<Operand["kind"], number> = new Map([
  ["Use", 0x20],
  ["Const", 0x21],
]);

/** Constant kind opcodes. */
const CONST_OP: ReadonlyMap<Constant["kind"], number> = new Map([
  ["Int", 0x30],
  ["Float", 0x31],
  ["Bool", 0x32],
  ["Char", 0x33],
  ["Null", 0x34],
  ["Str", 0x35],
  ["Bytes", 0x36],
  ["GlobalRef", 0x37],
]);

/** Projection kind opcodes. */
const PROJECTION_OP: ReadonlyMap<Projection["kind"], number> = new Map([
  ["Field", 0x40],
  ["Deref", 0x41],
  ["Index", 0x42],
  ["Subslice", 0x43],
  ["Downcast", 0x44],
]);

/**
 * Encode a {@link Projection} into the sink.
 *
 * @param sink - The byte sink.
 * @param p    - The projection.
 */
function encodeProjection(sink: ByteSink, p: Projection): void {
  const op: number | undefined = PROJECTION_OP.get(p.kind);
  if (op === undefined) {
    sink.writeU8(0xff);
    return;
  }
  sink.writeU8(op);
  switch (p.kind) {
    case "Field":
      sink.writeU32(p.index);
      break;
    case "Deref":
      break;
    case "Index":
      encodeOperand(sink, p.offset);
      break;
    case "Subslice":
      encodeOperand(sink, p.from);
      encodeOperand(sink, p.to);
      break;
    case "Downcast":
      sink.writeU32(p.variantIndex);
      break;
  }
}

/**
 * Encode a {@link Place} into the sink.
 *
 * @param sink  - The byte sink.
 * @param place - The place.
 */
function encodePlace(sink: ByteSink, place: Place): void {
  sink.writeU32(place.local);
  sink.writeU32(place.projections.length);
  for (const p of place.projections) {
    encodeProjection(sink, p);
  }
}

/**
 * Encode a {@link Constant} into the sink.
 *
 * @param sink - The byte sink.
 * @param c    - The constant.
 */
function encodeConstant(sink: ByteSink, c: Constant): void {
  const op: number | undefined = CONST_OP.get(c.kind);
  if (op === undefined) {
    sink.writeU8(0xff);
    return;
  }
  sink.writeU8(op);
  switch (c.kind) {
    case "Int": {
      sink.writeU32(c.type);
      // c.value is typed as bigint, but some MIR constants (e.g. DefId
      // casts in Call func operands via `as unknown as bigint`) arrive
      // as regular numbers at runtime. Convert defensively.
      const rawVal: bigint | number = c.value;
      const bigVal: bigint = typeof rawVal === "bigint" ? rawVal : BigInt(rawVal);
      const magnitude: bigint = bigVal < 0n ? -bigVal : bigVal;
      const sign: number = bigVal < 0n ? 1 : 0;
      const bytes: Uint8Array = magnitude === 0n ? new Uint8Array(0) : bigUintToBytes(magnitude);
      sink.writeU8(sign);
      sink.writeU32(bytes.length);
      sink.writeBytes(bytes);
      break;
    }
    case "Float": {
      sink.writeU32(c.type);
      sink.writeF64(c.value);
      break;
    }
    case "Bool": {
      sink.writeU8(c.value ? 1 : 0);
      break;
    }
    case "Char": {
      sink.writeU32(c.value);
      break;
    }
    case "Null": {
      sink.writeU32(c.type);
      break;
    }
    case "Str": {
      const encoded: Uint8Array = new TextEncoder().encode(c.value);
      sink.writeU32(encoded.length);
      sink.writeBytes(encoded);
      break;
    }
    case "Bytes": {
      sink.writeU32(c.value.length);
      sink.writeBytes(c.value);
      break;
    }
    case "GlobalRef": {
      sink.writeU32(c.type);
      sink.writeU32(c.defId);
      break;
    }
  }
}

/**
 * Encode an {@link Operand} into the sink.
 *
 * @param sink - The byte sink.
 * @param o    - The operand.
 */
function encodeOperand(sink: ByteSink, o: Operand): void {
  const op: number | undefined = OPERAND_OP.get(o.kind);
  if (op === undefined) {
    sink.writeU8(0xff);
    return;
  }
  sink.writeU8(op);
  switch (o.kind) {
    case "Use":
      encodePlace(sink, o.place);
      break;
    case "Const":
      encodeConstant(sink, o.value);
      break;
  }
}

/**
 * Encode a {@link Rvalue} into the sink.
 *
 * @param sink - The byte sink.
 * @param r    - The rvalue.
 */
function encodeRvalue(sink: ByteSink, r: Rvalue): void {
  const op: number | undefined = RVALUE_OP.get(r.kind);
  if (op === undefined) {
    sink.writeU8(0xff);
    return;
  }
  sink.writeU8(op);
  switch (r.kind) {
    case "Use":
      encodeOperand(sink, r.operand);
      break;
    case "BinOp": {
      sink.writeU8(binaryOpCode(r.op));
      encodeOperand(sink, r.lhs);
      encodeOperand(sink, r.rhs);
      sink.writeU32(r.type);
      break;
    }
    case "UnaryOp": {
      sink.writeU8(unaryOpCode(r.op));
      encodeOperand(sink, r.operand);
      sink.writeU32(r.type);
      break;
    }
    case "Cast":
      encodeOperand(sink, r.operand);
      sink.writeU32(r.type);
      break;
    case "Ref":
      encodePlace(sink, r.place);
      sink.writeU8(r.mutable ? 1 : 0);
      break;
    case "Ptr":
      encodePlace(sink, r.place);
      break;
    case "Len":
      encodeOperand(sink, r.operand);
      break;
    case "Discriminant":
      encodeOperand(sink, r.operand);
      break;
    case "Aggregate": {
      sink.writeU32(r.ty);
      sink.writeU32(r.fields.length);
      for (const f of r.fields) {
        encodeOperand(sink, f);
      }
      break;
    }
    case "Repeat": {
      encodeOperand(sink, r.operand);
      sink.writeI64(r.count);
      sink.writeU32(r.type);
      break;
    }
    case "Null":
      sink.writeU32(r.type);
      break;
  }
}

/**
 * Encode a single {@link MirInstr} into the sink.
 *
 * @param sink - The byte sink.
 * @param instr - The instruction.
 */
function encodeInstr(sink: ByteSink, instr: MirInstr): void {
  const op: number | undefined = INSTR_OP.get(instr.kind);
  if (op === undefined) {
    sink.writeU8(0xff);
    return;
  }
  sink.writeU8(op);
  switch (instr.kind) {
    case "Assign":
      encodePlace(sink, instr.place);
      encodeRvalue(sink, instr.rvalue);
      break;
    case "Borrow":
      encodePlace(sink, instr.dest);
      encodePlace(sink, instr.place);
      sink.writeU8(instr.mode === "Unique" ? 1 : 0);
      break;
    case "Move":
      encodePlace(sink, instr.dest);
      encodePlace(sink, instr.src);
      break;
    case "Copy":
      encodePlace(sink, instr.dest);
      encodePlace(sink, instr.src);
      break;
    case "Call": {
      encodePlace(sink, instr.dest);
      encodeOperand(sink, instr.func);
      sink.writeU32(instr.args.length);
      for (const a of instr.args) {
        encodeOperand(sink, a);
      }
      sink.writeU32(instr.next);
      if (instr.unwind === null) {
        sink.writeU8(0);
      } else {
        sink.writeU8(1);
        sink.writeU32(instr.unwind);
      }
      break;
    }
    case "Goto":
      sink.writeU32(instr.target);
      break;
    case "Branch":
      encodeOperand(sink, instr.cond);
      sink.writeU32(instr.then);
      sink.writeU32(instr.else);
      break;
    case "Return":
      encodeOperand(sink, instr.value);
      break;
    case "Drop":
      encodePlace(sink, instr.place);
      break;
    case "Suspend":
      sink.writeU32(instr.resumeBlock);
      break;
  }
}

/**
 * Encode a {@link BasicBlock} into the sink.
 *
 * @param sink  - The byte sink.
 * @param block - The block.
 */
function encodeBlock(sink: ByteSink, block: BasicBlock): void {
  sink.writeU32(block.id);
  sink.writeU32(block.instructions.length);
  for (const instr of block.instructions) {
    encodeInstr(sink, instr);
  }
}

/**
 * Encode a {@link MirBody} into the sink.
 *
 * @param sink - The byte sink.
 * @param body - The body.
 */
function encodeBody(sink: ByteSink, body: MirBody): void {
  sink.writeU32(body.locals.length);
  for (const local of body.locals) {
    encodeLocalDecl(sink, local);
  }
  sink.writeU32(body.argCount);
  sink.writeU32(body.blocks.length);
  for (const block of body.blocks) {
    encodeBlock(sink, block);
  }
}

/**
 * Encode a {@link LocalDecl} into the sink.
 *
 * @param sink  - The byte sink.
 * @param local - The local declaration.
 */
function encodeLocalDecl(sink: ByteSink, local: LocalDecl): void {
  sink.writeU32(local.id);
  sink.writeU32(local.type);
  sink.writeU8(local.mutable ? 1 : 0);
}

/**
 * Encode a {@link MirFunction} with its portable type and DefId-name tables.
 *
 * Layout: `u32 typeCount` + `AmuTypeNode × typeCount` +
 * `u32 defCount` + `cstring × defCount` + `defId(u32)` +
 * `signatureType(u32)` + `hasBody(u8)` + body?
 *
 * TypeIds / DefIds inside `fn` are dense indices into `types` / `defs`.
 *
 * @param fn    - The function (TypeIds/DefIds are table indices).
 * @param types - Portable type table for `fn`.
 * @param defs  - Qualified DefId names for `fn`.
 * @returns The serialized bytes.
 */
function encodeMirFunction(
  fn: MirFunction,
  types: readonly AmuTypeNode[],
  defs: readonly string[],
): Uint8Array {
  const sink: ByteSink = new ByteSink(64);
  sink.writeU32(types.length);
  for (const t of types) {
    encodeAmuTypeNode(sink, t);
  }
  sink.writeU32(defs.length);
  for (const d of defs) {
    sink.writeCString(d);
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
 * Convert a non-negative bigint to a minimal big-endian byte array.
 *
 * @param v - The value (must be non-negative).
 * @returns The big-endian bytes.
 */
function bigUintToBytes(v: bigint): Uint8Array {
  // Ensure v is a proper bigint. Some MIR constants (e.g. DefId casts
  // in Call func operands) may arrive as regular numbers due to
  // `as unknown as bigint` casts in CfgBuilder. Convert defensively.
  const bigV: bigint = typeof v === "bigint" ? v : BigInt(v);
  if (bigV === 0n) {
    return new Uint8Array(0);
  }
  const bytes: number[] = [];
  let x: bigint = bigV;
  while (x > 0n) {
    bytes.unshift(Number(x & 0xffn));
    x >>= 8n;
  }
  return new Uint8Array(bytes);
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
  return sink.toBytes();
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
    encodeMirFunction(fn, module.irTypeTables[i] ?? [], module.irDefTables[i] ?? []),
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
  for (const site of exportPatchSites) {
    const sigAbs: number =
      site.sigIdx >= 0 && site.sigIdx < sigAbsOffsets.length
        ? (sigAbsOffsets[site.sigIdx] as number)
        : 0;
    const irAbs: number =
      site.irIdx === AMU_IR_BLOCK_SENTINEL
        ? AMU_IR_BLOCK_SENTINEL
        : site.irIdx >= 0 && site.irIdx < mirAbsOffsets.length
          ? (mirAbsOffsets[site.irIdx] as number)
          : AMU_IR_BLOCK_SENTINEL;
    view.setUint32(site.sigPos, sigAbs, true);
    view.setUint32(site.irPos, irAbs, true);
  }
  // Patch Sec4 absolute offsets.
  for (const site of confPatchSites) {
    const sigAbs: number =
      site.sigIdx >= 0 && site.sigIdx < sigAbsOffsets.length
        ? (sigAbsOffsets[site.sigIdx] as number)
        : 0;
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
