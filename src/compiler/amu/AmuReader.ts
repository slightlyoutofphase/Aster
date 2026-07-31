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
  AMU_SEC5_KIND_MIR,
  AMU_SEC5_KIND_SIGNATURE,
  type AmuAttributeEntry,
  type AmuConformanceEntry,
  type AmuDependencyEntry,
  type AmuExportEntry,
  type AmuForeignSymbolEntry,
  type AmuHeader,
  type AmuItemKind,
  type AmuQueryEdge,
  type AmuSigField,
  type AmuSigLayout,
  type AmuSigParam,
  type AmuSignatureBlob,
  type AmuSignatureContract,
  type AmuTypeNode,
  type AmuWhereClause,
} from "./AmuFormat";
import {
  type BasicBlock,
  type BinaryOp,
  type BlockId,
  makeBlockId,
  makeLocalId,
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
  type UnaryOp,
} from "../mir/MirNodes";
import { makeDefId } from "../common/Symbol";
import { makeTypeId } from "../common/Types";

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

/** Rvalue kind opcodes (mirror of AmuWriter). */
const RVALUE_OP_FROM_BYTE: ReadonlyMap<number, Rvalue["kind"]> = new Map([
  [0x10, "Use"],
  [0x11, "BinOp"],
  [0x12, "UnaryOp"],
  [0x13, "Cast"],
  [0x14, "Ref"],
  [0x15, "Ptr"],
  [0x16, "Len"],
  [0x17, "Discriminant"],
  [0x18, "Aggregate"],
  [0x19, "Repeat"],
  [0x1a, "Null"],
]);

/** Operand kind opcodes (mirror of AmuWriter). */
const OPERAND_OP_FROM_BYTE: ReadonlyMap<number, Operand["kind"]> = new Map([
  [0x20, "Use"],
  [0x21, "Const"],
]);

/** Constant kind opcodes (mirror of AmuWriter). */
const CONST_OP_FROM_BYTE: ReadonlyMap<number, Constant["kind"]> = new Map([
  [0x30, "Int"],
  [0x31, "Float"],
  [0x32, "Bool"],
  [0x33, "Char"],
  [0x34, "Null"],
  [0x35, "Str"],
  [0x36, "Bytes"],
  [0x37, "GlobalRef"],
]);

/** Projection kind opcodes (mirror of AmuWriter). */
const PROJECTION_OP_FROM_BYTE: ReadonlyMap<number, Projection["kind"]> = new Map([
  [0x40, "Field"],
  [0x41, "Deref"],
  [0x42, "Index"],
  [0x43, "Subslice"],
  [0x44, "Downcast"],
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

/**
 * Decode a {@link Projection} from a {@link ByteSource}.
 *
 * @param src - The byte source.
 * @returns The decoded projection.
 */
function decodeProjection(src: ByteSource): Projection {
  const op: number = src.readU8();
  const kind: Projection["kind"] | undefined = PROJECTION_OP_FROM_BYTE.get(op);
  if (kind === undefined) {
    return { kind: "Deref" };
  }
  switch (kind) {
    case "Field":
      return { kind: "Field", index: src.readU32() };
    case "Deref":
      return { kind: "Deref" };
    case "Index":
      return { kind: "Index", offset: decodeOperand(src) };
    case "Subslice":
      return {
        kind: "Subslice",
        from: decodeOperand(src),
        to: decodeOperand(src),
      };
    case "Downcast":
      return { kind: "Downcast", variantIndex: src.readU32() };
  }
}

/**
 * Decode a {@link Place} from a {@link ByteSource}.
 *
 * @param src - The byte source.
 * @returns The decoded place.
 */
function decodePlace(src: ByteSource): Place {
  const local: number = src.readU32();
  const count: number = src.readU32();
  const projections: Projection[] = [];
  for (let i: number = 0; i < count; i++) {
    projections.push(decodeProjection(src));
  }
  return { local: makeLocalId(local), projections };
}

/**
 * Decode a {@link Constant} from a {@link ByteSource}.
 *
 * @param src - The byte source.
 * @returns The decoded constant.
 */
function decodeConstant(src: ByteSource): Constant {
  const op: number = src.readU8();
  const kind: Constant["kind"] | undefined = CONST_OP_FROM_BYTE.get(op);
  if (kind === undefined) {
    return { kind: "Null", type: makeTypeId(0) };
  }
  switch (kind) {
    case "Int": {
      const type: number = src.readU32();
      const sign: number = src.readU8();
      const len: number = src.readU32();
      const bytes: Uint8Array = src.readBytes(len);
      let magnitude: bigint = 0n;
      for (let i: number = 0; i < bytes.length; i++) {
        magnitude = (magnitude << 8n) | BigInt(bytes[i] as number);
      }
      const value: bigint = sign === 1 ? -magnitude : magnitude;
      return { kind: "Int", value, type: makeTypeId(type) };
    }
    case "Float": {
      const type: number = src.readU32();
      const value: number = src.readF64();
      return { kind: "Float", value, type: makeTypeId(type) };
    }
    case "Bool": {
      const value: boolean = src.readU8() !== 0;
      return { kind: "Bool", value };
    }
    case "Char": {
      const value: number = src.readU32();
      return { kind: "Char", value };
    }
    case "Null": {
      const type: number = src.readU32();
      return { kind: "Null", type: makeTypeId(type) };
    }
    case "Str": {
      const len: number = src.readU32();
      const bytes: Uint8Array = src.readBytes(len);
      const value: string = new TextDecoder().decode(bytes);
      return { kind: "Str", value };
    }
    case "Bytes": {
      const len: number = src.readU32();
      const value: Uint8Array = src.readBytes(len);
      return { kind: "Bytes", value };
    }
    case "GlobalRef": {
      const type: number = src.readU32();
      const defId: number = src.readU32();
      return { kind: "GlobalRef", defId: makeDefId(defId), type: makeTypeId(type) };
    }
  }
}

/**
 * Decode an {@link Operand} from a {@link ByteSource}.
 *
 * @param src - The byte source.
 * @returns The decoded operand.
 */
function decodeOperand(src: ByteSource): Operand {
  const op: number = src.readU8();
  const kind: Operand["kind"] | undefined = OPERAND_OP_FROM_BYTE.get(op);
  if (kind === undefined) {
    return { kind: "Use", place: { local: makeLocalId(0), projections: [] } };
  }
  switch (kind) {
    case "Use":
      return { kind: "Use", place: decodePlace(src) };
    case "Const":
      return { kind: "Const", value: decodeConstant(src) };
  }
}

/**
 * Decode a {@link Rvalue} from a {@link ByteSource}.
 *
 * @param src - The byte source.
 * @returns The decoded rvalue.
 */
function decodeRvalue(src: ByteSource): Rvalue {
  const op: number = src.readU8();
  const kind: Rvalue["kind"] | undefined = RVALUE_OP_FROM_BYTE.get(op);
  if (kind === undefined) {
    return { kind: "Null", type: makeTypeId(0) };
  }
  switch (kind) {
    case "Use":
      return { kind: "Use", operand: decodeOperand(src) };
    case "BinOp": {
      const opByte: number = src.readU8();
      const opResolved: BinaryOp | undefined = BINARY_OP_FROM_BYTE.get(opByte);
      const op: BinaryOp = opResolved === undefined ? "Add" : opResolved;
      const lhs: Operand = decodeOperand(src);
      const rhs: Operand = decodeOperand(src);
      const type: number = src.readU32();
      return {
        kind: "BinOp",
        op,
        lhs,
        rhs,
        type: makeTypeId(type),
      };
    }
    case "UnaryOp": {
      const opByte: number = src.readU8();
      const opResolved: UnaryOp | undefined = UNARY_OP_FROM_BYTE.get(opByte);
      const op: UnaryOp = opResolved === undefined ? "Neg" : opResolved;
      const operand: Operand = decodeOperand(src);
      const type: number = src.readU32();
      return {
        kind: "UnaryOp",
        op,
        operand,
        type: makeTypeId(type),
      };
    }
    case "Cast": {
      const operand: Operand = decodeOperand(src);
      const type: number = src.readU32();
      return { kind: "Cast", operand, type: makeTypeId(type) };
    }
    case "Ref": {
      const place: Place = decodePlace(src);
      const mutable: boolean = src.readU8() !== 0;
      return { kind: "Ref", place, mutable };
    }
    case "Ptr":
      return { kind: "Ptr", place: decodePlace(src) };
    case "Len":
      return { kind: "Len", operand: decodeOperand(src) };
    case "Discriminant":
      return { kind: "Discriminant", operand: decodeOperand(src) };
    case "Aggregate": {
      const ty: number = src.readU32();
      const count: number = src.readU32();
      const fields: Operand[] = [];
      for (let i: number = 0; i < count; i++) {
        fields.push(decodeOperand(src));
      }
      return { kind: "Aggregate", ty: makeTypeId(ty), fields };
    }
    case "Repeat": {
      const operand: Operand = decodeOperand(src);
      const count: bigint = src.readI64();
      const type: number = src.readU32();
      return { kind: "Repeat", operand, count, type: makeTypeId(type) };
    }
    case "Null": {
      const type: number = src.readU32();
      return { kind: "Null", type: makeTypeId(type) };
    }
  }
}

/**
 * Decode a single {@link MirInstr} from a {@link ByteSource}.
 *
 * @param src - The byte source.
 * @returns The decoded instruction.
 */
function decodeInstr(src: ByteSource): MirInstr {
  const op: number = src.readU8();
  const kind: MirInstr["kind"] | undefined = INSTR_OP_FROM_BYTE.get(op);
  if (kind === undefined) {
    return { kind: "Goto", target: makeBlockId(0) };
  }
  switch (kind) {
    case "Assign":
      return { kind: "Assign", place: decodePlace(src), rvalue: decodeRvalue(src) };
    case "Borrow": {
      const dest: Place = decodePlace(src);
      const place: Place = decodePlace(src);
      const mode: "Shared" | "Unique" = src.readU8() !== 0 ? "Unique" : "Shared";
      return { kind: "Borrow", dest, place, mode };
    }
    case "Move":
      return { kind: "Move", dest: decodePlace(src), src: decodePlace(src) };
    case "Copy":
      return { kind: "Copy", dest: decodePlace(src), src: decodePlace(src) };
    case "Call": {
      const dest: Place = decodePlace(src);
      const func: Operand = decodeOperand(src);
      const argc: number = src.readU32();
      const args: Operand[] = [];
      for (let i: number = 0; i < argc; i++) {
        args.push(decodeOperand(src));
      }
      const next: number = src.readU32();
      const hasUnwind: number = src.readU8();
      const unwind: BlockId | null = hasUnwind === 0 ? null : makeBlockId(src.readU32());
      return { kind: "Call", dest, func, args, next: makeBlockId(next), unwind };
    }
    case "Goto":
      return { kind: "Goto", target: makeBlockId(src.readU32()) };
    case "Branch": {
      const cond: Operand = decodeOperand(src);
      const thenId: number = src.readU32();
      const elseId: number = src.readU32();
      return {
        kind: "Branch",
        cond,
        then: makeBlockId(thenId),
        else: makeBlockId(elseId),
      };
    }
    case "Return":
      return { kind: "Return", value: decodeOperand(src) };
    case "Drop":
      return { kind: "Drop", place: decodePlace(src) };
    case "Suspend":
      return { kind: "Suspend", resumeBlock: makeBlockId(src.readU32()) };
  }
}

/**
 * Decode a {@link BasicBlock} from a {@link ByteSource}.
 *
 * @param src - The byte source.
 * @returns The decoded block.
 */
function decodeBlock(src: ByteSource): BasicBlock {
  const id: number = src.readU32();
  const count: number = src.readU32();
  const instructions: MirInstr[] = [];
  for (let i: number = 0; i < count; i++) {
    instructions.push(decodeInstr(src));
  }
  return { id: makeBlockId(id), instructions };
}

/**
 * Decode a {@link LocalDecl} from a {@link ByteSource}.
 *
 * @param src - The byte source.
 * @returns The decoded local declaration.
 */
function decodeLocalDecl(src: ByteSource): LocalDecl {
  const id: number = src.readU32();
  const type: number = src.readU32();
  const mutable: boolean = src.readU8() !== 0;
  return { id: makeLocalId(id), type: makeTypeId(type), mutable };
}

/**
 * Decode a {@link MirBody} from a {@link ByteSource}.
 *
 * @param src - The byte source.
 * @returns The decoded body.
 */
function decodeBody(src: ByteSource): MirBody {
  const localCount: number = src.readU32();
  const locals: LocalDecl[] = [];
  for (let i: number = 0; i < localCount; i++) {
    locals.push(decodeLocalDecl(src));
  }
  const argCount: number = src.readU32();
  const blockCount: number = src.readU32();
  const blocks: BasicBlock[] = [];
  for (let i: number = 0; i < blockCount; i++) {
    blocks.push(decodeBlock(src));
  }
  return { locals, argCount, blocks };
}

/**
 * Decode a {@link MirFunction} and its leading portable type / DefId-name
 * tables from a Section 5 MIR payload (after length+kind framing).
 *
 * @param src - The byte source positioned at the type-table count.
 * @returns The decoded function, type table, and DefId-name table.
 */
function decodeMirFunction(src: ByteSource): {
  mir: MirFunction;
  types: AmuTypeNode[];
  defs: string[];
} {
  const typeCount: number = src.readU32();
  const types: AmuTypeNode[] = [];
  for (let i: number = 0; i < typeCount; i++) {
    types.push(decodeAmuTypeNode(src));
  }
  const defCount: number = src.readU32();
  const defs: string[] = [];
  for (let i: number = 0; i < defCount; i++) {
    defs.push(src.readCString());
  }
  const defId: number = src.readU32();
  const signatureType: number = src.readU32();
  const hasBody: number = src.readU8();
  const body: MirBody | null = hasBody === 0 ? null : decodeBody(src);
  return {
    mir: {
      defId: makeDefId(defId),
      signatureType: makeTypeId(signatureType),
      body,
    },
    types,
    defs,
  };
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
   * Read the entire string pool (Section 1) into an array of strings.
   *
   * This is used for full round-trip verification; production code should use
   * {@link readStringAt} for on-demand access.
   *
   * @returns The string pool.
   */
  public readStringPool(): string[] {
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
   * Read the dependency manifest (Section 2).
   *
   * @returns The dependency entries.
   */
  public readDependencies(): AmuDependencyEntry[] {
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
    const start: number = this.headerInfo.sec3Offset;
    const end: number = this.headerInfo.sec4Offset;
    const count: number = Math.floor((end - start) / AMU_EXPORT_ENTRY_SIZE);
    const entries: AmuExportEntry[] = [];
    for (let i: number = 0; i < count; i++) {
      const offset: number = start + i * AMU_EXPORT_ENTRY_SIZE;
      const canonicalId: number = this.view.getUint32(offset, true);
      const itemKindByte: number = this.view.getUint8(offset + 4);
      const itemKind: AmuItemKind | undefined = AMU_ITEM_KIND_FROM_BYTE.get(itemKindByte);
      const nameStringIndex: number = this.view.getUint32(offset + 5, true);
      const signatureHash: bigint = this.view.getBigUint64(offset + 9, true);
      const signatureOffset: number = this.view.getUint32(offset + 17, true);
      const irBlockOffset: number = this.view.getUint32(offset + 21, true);
      entries.push({
        canonicalId,
        itemKind: itemKind === undefined ? "function" : itemKind,
        nameStringIndex,
        signatureHash,
        signatureOffset,
        irBlockOffset,
      });
    }
    return entries;
  }

  /**
   * Read the conformance manifest (Section 4).
   *
   * @returns The conformance entries, sorted by Target Type ID.
   */
  public readConformances(): AmuConformanceEntry[] {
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
   * @returns The export entry, or `null` if absent.
   */
  public findExportByCanonicalId(canonicalId: number): AmuExportEntry | null {
    const start: number = this.headerInfo.sec3Offset;
    const count: number = Math.floor((this.headerInfo.sec4Offset - start) / AMU_EXPORT_ENTRY_SIZE);
    let lo: number = 0;
    let hi: number = count - 1;
    while (lo <= hi) {
      const mid: number = (lo + hi) >> 1;
      const offset: number = start + mid * AMU_EXPORT_ENTRY_SIZE;
      const entryCanonicalId: number = this.view.getUint32(offset, true);
      if (entryCanonicalId === canonicalId) {
        const itemKindByte: number = this.view.getUint8(offset + 4);
        const itemKind: AmuItemKind | undefined = AMU_ITEM_KIND_FROM_BYTE.get(itemKindByte);
        return {
          canonicalId: entryCanonicalId,
          itemKind: itemKind === undefined ? "function" : itemKind,
          nameStringIndex: this.view.getUint32(offset + 5, true),
          signatureHash: this.view.getBigUint64(offset + 9, true),
          signatureOffset: this.view.getUint32(offset + 17, true),
          irBlockOffset: this.view.getUint32(offset + 21, true),
        };
      }
      if (entryCanonicalId < canonicalId) {
        lo = mid + 1;
      } else {
        hi = mid - 1;
      }
    }
    const absent: AmuExportEntry | null = null;
    return absent;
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
   * @returns The conformance entry, or `null` if absent.
   */
  public findConformance(targetTypeId: number, interfaceId: number): AmuConformanceEntry | null {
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
      return {
        targetTypeId: entryTargetTypeId,
        interfaceId: entryInterfaceId,
        witnessUuid: this.bytes.subarray(offset + 8, offset + 24),
        irHash: this.view.getBigUint64(offset + 24, true),
        signatureOffset: this.view.getUint32(offset + 32, true),
        irBlockOffset: this.view.getUint32(offset + 36, true),
      };
    }
    const absent: AmuConformanceEntry | null = null;
    return absent;
  }

  /**
   * Deserialize a single signature contract at an absolute file byte offset
   * (the offset of the Sec5 `[u32 len][u8 kind][payload]` chunk).
   *
   * @param absoluteOffset - Absolute file offset of the length prefix.
   * @returns The decoded contract, or `null` if the chunk is missing/wrong kind.
   */
  public readSignaturePayloadAt(absoluteOffset: number): AmuSignatureContract | null {
    if (absoluteOffset === 0 || absoluteOffset >= this.bytes.length) {
      const absent: AmuSignatureContract | null = null;
      return absent;
    }
    const src: ByteSource = new ByteSource(this.bytes, absoluteOffset);
    const len: number = src.readU32();
    const kind: number = src.readU8();
    if (kind !== AMU_SEC5_KIND_SIGNATURE) {
      const absentKind: AmuSignatureContract | null = null;
      return absentKind;
    }
    const contract: AmuSignatureContract = decodeAmuSignatureContract(src);
    void len;
    return contract;
  }

  /**
   * Deserialize a single MIR function (and its portable type / DefId-name
   * tables) at an absolute file byte offset.
   *
   * @param absoluteOffset - Absolute file offset of the length prefix, or
   *   {@link AMU_IR_BLOCK_SENTINEL}.
   * @returns The decoded MIR + tables, or `null` if sentinel/missing/wrong kind.
   *   TypeIds / DefIds inside `mir` are dense indices into `types` / `defs`.
   */
  public readIrBlockAt(
    absoluteOffset: number,
  ): { mir: MirFunction; types: AmuTypeNode[]; defs: string[] } | null {
    if (absoluteOffset === AMU_IR_BLOCK_SENTINEL || absoluteOffset === 0) {
      const absentSentinel: { mir: MirFunction; types: AmuTypeNode[]; defs: string[] } | null =
        null;
      return absentSentinel;
    }
    if (absoluteOffset >= this.bytes.length) {
      const absentBounds: { mir: MirFunction; types: AmuTypeNode[]; defs: string[] } | null = null;
      return absentBounds;
    }
    const src: ByteSource = new ByteSource(this.bytes, absoluteOffset);
    const len: number = src.readU32();
    const kind: number = src.readU8();
    if (kind !== AMU_SEC5_KIND_MIR) {
      const absentKind: { mir: MirFunction; types: AmuTypeNode[]; defs: string[] } | null = null;
      return absentKind;
    }
    const blockStart: number = src.position;
    const decoded: { mir: MirFunction; types: AmuTypeNode[]; defs: string[] } =
      decodeMirFunction(src);
    const consumed: number = src.position - blockStart;
    // len includes the kind byte already consumed.
    const expectedPayload: number = len - 1;
    if (consumed !== expectedPayload) {
      src.skip(expectedPayload - consumed);
    }
    return decoded;
  }

  /**
   * Read all MIR blocks (Section 5 kind=MIR), skipping signature chunks.
   *
   * @returns Decoded MIR functions paired with their portable tables.
   */
  public readIrBlocks(): { mir: MirFunction; types: AmuTypeNode[]; defs: string[] }[] {
    const blocks: { mir: MirFunction; types: AmuTypeNode[]; defs: string[] }[] = [];
    const src: ByteSource = new ByteSource(this.bytes, this.headerInfo.sec5Offset);
    while (src.position < this.headerInfo.sec6Offset) {
      const chunkStart: number = src.position;
      const len: number = src.readU32();
      const kind: number = src.readU8();
      if (kind === AMU_SEC5_KIND_MIR) {
        const blockStart: number = src.position;
        const decoded: { mir: MirFunction; types: AmuTypeNode[]; defs: string[] } =
          decodeMirFunction(src);
        const consumed: number = src.position - blockStart;
        const expectedPayload: number = len - 1;
        if (consumed !== expectedPayload) {
          src.skip(expectedPayload - consumed);
        }
        blocks.push(decoded);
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
    const blobs: AmuSignatureBlob[] = [];
    const exports: AmuExportEntry[] = this.readExports();
    for (const ex of exports) {
      if (ex.signatureOffset === 0) {
        continue;
      }
      const contract: AmuSignatureContract | null = this.readSignaturePayloadAt(ex.signatureOffset);
      if (contract === null) {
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
    if (this.cachedModule !== null) {
      return this.cachedModule;
    }
    const irDecoded: { mir: MirFunction; types: AmuTypeNode[]; defs: string[] }[] =
      this.readIrBlocks();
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
      irDefTables: irDecoded.map((b) => b.defs),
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
      return { kind: "Fn", params, ret, raises };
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
    fields.push({ name: fname, ty, offset, hasDefault });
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
  };
}

/**
 * Parse the AMU file header (Section 0) directly from a DataView.
 *
 * @param view - The DataView over the `.amu` bytes.
 * @returns The parsed header.
 */
function readHeaderFromView(view: DataView): AmuHeader {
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
