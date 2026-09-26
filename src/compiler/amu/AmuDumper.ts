/**
 * @file AmuDumper.ts
 * @module asterc.amu.dumper
 *
 * Human-readable dump of a `.amu` binary via {@link AmuReader} only
 *.
 *
 * The dump path never parses an Aster AST, never reconstructs a source
 * module, and never imports the parser. All data is read through the
 * zero-allocation Section 0–4 readers and on-demand Section 5 decode.
 *
 * Emitted sections:
 *  - Header (magic, version, module hash, section offsets)
 *  - Dependencies (Section 2)
 *  - Foreign symbols (Section 2b)
 *  - Exported signatures + function execution kinds (Section 3 + Sec5 contracts)
 *  - Conformance witnesses (Section 4)
 *  - Query edges (Section 6)
 *  - Human-readable unresolved Section 5 MIR (Canonical IDs left as numeric
 *    partitions so dependency meta constructor MIR is inspectable)
 */

import {
  AMU_IR_BLOCK_SENTINEL,
  AMU_MAGIC,
  type AmuConformanceEntry,
  type AmuDependencyEntry,
  type AmuExportEntry,
  type AmuForeignSymbolEntry,
  type AmuFunKind,
  type AmuQueryEdge,
  type AmuSignatureContract,
  type AmuTypeNode,
} from "./AmuFormat";
import { AmuReader } from "./AmuReader";
import { type LookupResult } from "../common/Result";
import type {
  BasicBlock,
  Constant,
  MirBody,
  MirFunction,
  MirInstr,
  Operand,
  Place,
  Projection,
  Rvalue,
} from "../mir/MirNodes";

/**
 * Result of dumping an AMU file to text.
 */
export interface AmuDumpResult {
  /** Whether the dump completed without a hard header failure. */
  readonly ok: boolean;
  /** Full multi-line dump text (stdout payload). */
  readonly text: string;
  /** Optional fatal reason when `ok` is false. */
  readonly error: string | null;
}

/**
 * Dump a `.amu` buffer to a human-readable report (Phase 10 items 3–5).
 *
 * @param bytes - Raw `.amu` file bytes.
 * @param sourceLabel - Path or label shown in the dump header.
 * @returns Dump result.
 */
export function dumpAmuBytes(bytes: Uint8Array, sourceLabel: string): AmuDumpResult {
  if (bytes.length < 44) {
    return {
      ok: false,
      text: "",
      error: `AMU file too short (${bytes.length} bytes); expected at least 44-byte header`,
    };
  }
  const reader: AmuReader = new AmuReader(bytes);
  const header = reader.header;
  const magicOk: boolean =
    header.magic.length === AMU_MAGIC.length &&
    header.magic.every((b, i) => b === (AMU_MAGIC[i] as number));
  if (!magicOk) {
    return {
      ok: false,
      text: "",
      error: `invalid AMU magic (expected AMU\\0)`,
    };
  }

  const lines: string[] = [];
  lines.push(`=== asterc dump: ${sourceLabel} ===`);
  lines.push("");
  lines.push("--- Section 0: Header ---");
  lines.push(
    `magic: ${header.magic.map((b) => String.fromCharCode(b)).join("")} (${header.magic
      .map((b) => `0x${b.toString(16).padStart(2, "0")}`)
      .join(" ")})`,
  );
  lines.push(`version: ${header.version}`);
  lines.push(`moduleHash: 0x${header.moduleHash.toString(16).padStart(16, "0")}`);
  lines.push(`sec1Offset (strings): ${header.sec1Offset}`);
  lines.push(`sec2Offset (deps): ${header.sec2Offset}`);
  lines.push(`sec2bOffset (foreign): ${header.sec2bOffset}`);
  lines.push(`sec3Offset (exports): ${header.sec3Offset}`);
  lines.push(`sec4Offset (conformances): ${header.sec4Offset}`);
  lines.push(`sec5Offset (IR/signatures): ${header.sec5Offset}`);
  lines.push(`sec6Offset (query edges): ${header.sec6Offset}`);
  lines.push(`fileSize: ${bytes.length}`);
  lines.push("");

  // Section 1 strings (for resolving path/name indices in the dump).
  const strings: readonly string[] = reader.readStringPool();
  lines.push(`--- Section 1: String Pool (${strings.length} entries) ---`);
  for (let i: number = 0; i < strings.length; i++) {
    lines.push(`  [${i}] ${JSON.stringify(strings[i] ?? "")}`);
  }
  lines.push("");

  // Section 2 dependencies.
  const deps: readonly AmuDependencyEntry[] = reader.readDependencies();
  lines.push(`--- Section 2: Dependencies (${deps.length} entries) ---`);
  for (let i: number = 0; i < deps.length; i++) {
    const d: AmuDependencyEntry = deps[i]!;
    const path: string = reader.readStringAt(d.pathStringIndex);
    lines.push(
      `  [${i}] hash=0x${d.hash.toString(16).padStart(16, "0")} path=${JSON.stringify(path)} (stringIndex=${d.pathStringIndex})`,
    );
  }
  lines.push("");

  // Foreign symbols.
  const foreign: readonly AmuForeignSymbolEntry[] = reader.readForeignSymbols();
  lines.push(`--- Foreign Symbol Table (${foreign.length} entries) ---`);
  for (let i: number = 0; i < foreign.length; i++) {
    const f: AmuForeignSymbolEntry = foreign[i]!;
    lines.push(
      `  [${i}] dependencyIndex=${f.dependencyIndex} remoteCanonicalId=0x${(f.remoteCanonicalId >>> 0).toString(16).padStart(8, "0")} (${formatCanonicalId(f.remoteCanonicalId)})`,
    );
  }
  lines.push("");

  // Section 3 exports + signature contracts (execution kinds).
  const exports: readonly AmuExportEntry[] = reader.readExports();
  lines.push(`--- Section 3: Exports (${exports.length} entries) ---`);
  for (const ex of exports) {
    const name: string = reader.readStringAt(ex.nameStringIndex);
    // readStringAt returns a raw string; a bad offset yields an empty or
    // garbled read, so flag the row when the namespace cannot be decoded.
    const modNs: string = reader.readStringAt(ex.moduleNamespaceStringIndex);
    const modNsShown: string = modNs.length > 0 ? modNs : `<bad:${ex.moduleNamespaceStringIndex}>`;
    lines.push(
      `  canonicalId=0x${(ex.canonicalId >>> 0).toString(16).padStart(8, "0")} (${formatCanonicalId(ex.canonicalId)}) kind=${ex.itemKind} name=${JSON.stringify(name)} module=${JSON.stringify(modNsShown)}`,
    );
    lines.push(
      `    signatureHash=0x${ex.signatureHash.toString(16).padStart(16, "0")} signatureOffset=${ex.signatureOffset} irBlockOffset=${ex.irBlockOffset === AMU_IR_BLOCK_SENTINEL ? "SENTINEL" : String(ex.irBlockOffset)}`,
    );
    const contractRes: LookupResult<AmuSignatureContract> = reader.readSignaturePayloadAt(
      ex.signatureOffset,
    );
    if (contractRes.ok) {
      lines.push(...formatSignatureContract(contractRes.value, strings));
    } else {
      lines.push(`    signature: <unavailable>`);
    }
  }
  lines.push("");

  // Section 4 conformances.
  const confs: readonly AmuConformanceEntry[] = reader.readConformances();
  lines.push(`--- Section 4: Conformances (${confs.length} entries) ---`);
  for (const c of confs) {
    const uuidHex: string = Array.from(c.witnessUuid)
      .map((b) => b.toString(16).padStart(2, "0"))
      .join("");
    lines.push(
      `  targetTypeId=${c.targetTypeId} interfaceId=${c.interfaceId} witnessUuid=${uuidHex}`,
    );
    lines.push(
      `    irHash=0x${c.irHash.toString(16).padStart(16, "0")} signatureOffset=${c.signatureOffset} irBlockOffset=${c.irBlockOffset === AMU_IR_BLOCK_SENTINEL ? "SENTINEL" : String(c.irBlockOffset)}`,
    );
  }
  lines.push("");

  // Section 6 query edges.
  const edges: readonly AmuQueryEdge[] = reader.readQueryEdges();
  lines.push(`--- Section 6: Query Dependency Edges (${edges.length} entries) ---`);
  for (const e of edges) {
    lines.push(
      `  caller=0x${(e.callerCanonicalId >>> 0).toString(16).padStart(8, "0")} (${formatCanonicalId(e.callerCanonicalId)}) -> demanded=0x${(e.demandedCanonicalId >>> 0).toString(16).padStart(8, "0")} (${formatCanonicalId(e.demandedCanonicalId)})`,
    );
  }
  lines.push("");

  // Section 5 MIR: dump each export with a non-sentinel IR block, plus any
  // remaining MIR chunks from readIrBlocks for completeness.
  lines.push(`--- Section 5: Typed IR Blocks (unresolved MIR dump) ---`);
  let mirCount: number = 0;
  for (const ex of exports) {
    if (ex.irBlockOffset === AMU_IR_BLOCK_SENTINEL || ex.irBlockOffset === 0) {
      continue;
    }
    const decodedRes = reader.readIrBlockAt(ex.irBlockOffset);
    if (!decodedRes.ok) {
      lines.push(
        `  [export 0x${(ex.canonicalId >>> 0).toString(16)}] irOffset=${ex.irBlockOffset}: <decode failed>`,
      );
      continue;
    }
    const decoded = decodedRes.value;
    mirCount += 1;
    const name: string = reader.readStringAt(ex.nameStringIndex);
    lines.push(
      `  --- MIR for export ${JSON.stringify(name)} canonicalId=0x${(ex.canonicalId >>> 0).toString(16).padStart(8, "0")} offset=${ex.irBlockOffset} ---`,
    );
    lines.push(...formatMirFunction(decoded.mir, decoded.types));
    lines.push("");
  }
  // Any MIR blocks not linked from Sec3 (should be rare).
  const allBlocks = reader.readIrBlocks();
  if (allBlocks.length > mirCount) {
    lines.push(
      `  (note: Sec5 contains ${allBlocks.length} MIR block(s); ${mirCount} linked from Sec3 exports)`,
    );
  }
  if (mirCount === 0) {
    lines.push(`  (no MIR IR blocks with non-sentinel Sec3 offsets)`);
  }
  lines.push("");
  lines.push(
    `=== end dump (${mirCount} MIR block(s), ${exports.length} export(s), ${edges.length} edge(s)) ===`,
  );

  return { ok: true, text: lines.join("\n"), error: null };
}

/**
 * Dump a `.amu` file from disk (Phase 10 item 3).
 *
 * @param filePath - Absolute or relative path to `module.amu` / `*.amu`.
 * @param readFile - File reader (injected for testability).
 * @returns Dump result.
 */
export function dumpAmuFile(
  filePath: string,
  readFile: (path: string) => Uint8Array,
): AmuDumpResult {
  let bytes: Uint8Array;
  try {
    bytes = readFile(filePath);
  } catch (e: unknown) {
    const msg: string = e instanceof Error ? e.message : String(e);
    return { ok: false, text: "", error: `failed to read ${filePath}: ${msg}` };
  }
  return dumpAmuBytes(bytes, filePath);
}

/**
 * Format a Spec §14.3.1 Canonical ID with its partition tag.
 *
 * @param id - Raw 32-bit Canonical ID.
 * @returns Human label.
 */
function formatCanonicalId(id: number): string {
  const u: number = id >>> 0;
  const space: number = (u & 0xc000_0000) >>> 30;
  const payload: number = u & 0x3fff_ffff;
  switch (space) {
    case 0:
      return `Intrinsic payload=0x${payload.toString(16)}`;
    case 1:
      return `Local Sec3Index=${payload}`;
    case 2:
      return `Foreign Sec2bIndex=${payload}`;
    default:
      return `UnknownSpace payload=0x${payload.toString(16)}`;
  }
}

/**
 * Format a signature contract including Phase 8 execution metadata.
 *
 * @param c - Contract.
 * @param strings - String pool (for module path index).
 * @returns Indented lines.
 */
function formatSignatureContract(c: AmuSignatureContract, strings: readonly string[]): string[] {
  const lines: string[] = [];
  const funKind: AmuFunKind = c.funKind;
  const modPath: string =
    c.definingModulePathStringIndex >= 0 && c.definingModulePathStringIndex < strings.length
      ? (strings[c.definingModulePathStringIndex] ?? "")
      : `<idx ${c.definingModulePathStringIndex}>`;
  lines.push(
    `    signature: name=${JSON.stringify(c.name)} signatureKind=${c.signatureKind} funKind=${funKind} visibility=${c.visibility}`,
  );
  lines.push(
    `      intrinsic=${c.intrinsicName === null ? "<none>" : JSON.stringify(c.intrinsicName)} isVariadic=${c.isVariadic}`,
  );
  lines.push(
    `      definingPackageHash=0x${c.definingPackageHash.toString(16).padStart(16, "0")} definingModulePath=${JSON.stringify(modPath)}`,
  );
  lines.push(
    `      capabilities: readEnv=${c.definingCapabilities.readEnv} filesystem=${c.definingCapabilities.filesystem} network=${c.definingCapabilities.network}`,
  );
  lines.push(`      selfType=${formatAmuTypeNode(c.selfType)}`);
  if (c.params.length > 0) {
    lines.push(
      `      params: ${c.params.map((p) => `${p.name}: ${formatAmuTypeNode(p.ty)}`).join(", ")}`,
    );
  }
  if (c.returnType !== null) {
    lines.push(`      return: ${formatAmuTypeNode(c.returnType)}`);
  }
  if (c.fields.length > 0) {
    lines.push(
      `      fields: ${c.fields.map((f) => `${f.name}@${f.offset}:${formatAmuTypeNode(f.ty)}`).join(", ")}`,
    );
  }
  return lines;
}

/**
 * Compact AmuTypeNode rendering (no AST).
 *
 * @param t - Type node.
 * @returns Short string.
 */
function formatAmuTypeNode(t: AmuTypeNode): string {
  switch (t.kind) {
    case "Primitive":
      return t.prim;
    case "Struct":
    case "Enum":
    case "Union":
    case "Opaque":
      return `${t.kind}(${t.name}#${t.defId})`;
    case "Ref":
      return `${t.mutable ? "mut " : ""}&${formatAmuTypeNode(t.inner)}`;
    case "Ptr":
      return `*${formatAmuTypeNode(t.inner)}`;
    case "Tuple":
      return `(${t.elems.map(formatAmuTypeNode).join(", ")})`;
    case "Array":
      return `[${formatAmuTypeNode(t.elem)}; ${t.length.toString()}]`;
    case "Span":
      return `Span[${formatAmuTypeNode(t.elem)}]`;
    case "Fn":
      return `fn${t.genericParams.length > 0 ? `[${t.genericParams.map((g) => g.name).join(", ")}]` : ""}(${t.params.map(formatAmuTypeNode).join(", ")}) -> ${formatAmuTypeNode(t.ret)}`;
    case "Sum":
      return t.arms.map(formatAmuTypeNode).join(" | ");
    case "Never":
      return "Never";
    case "Void":
      return "Void";
    case "TypeVar":
      return `TVar(${t.name}#${t.id})`;
    case "Task":
      return `Task[${formatAmuTypeNode(t.result)}]`;
    case "MutBypass":
      return `MutBypass[${formatAmuTypeNode(t.inner)}]`;
    case "Maybe":
      return `Maybe[${formatAmuTypeNode(t.inner)}]`;
    case "EnumVariant":
      return `${t.variantName}@enum#${t.enumDefId}`;
    case "Error":
      return "Error";
    case "Any":
      return `any(${t.interfaces.map((i) => i.name).join("+")})`;
    case "StructRecord":
      return `{${t.fields.map((f) => `${f.name}: ${formatAmuTypeNode(f.ty)}`).join(", ")}${t.open ? ", ..." : ""}}`;
    default: {
      const _e: never = t;
      void _e;
      return "?";
    }
  }
}

/**
 * Format a decoded MIR function with unresolved Canonical IDs left numeric
 * (Phase 10 item 4 — proves self-contained constructor MIR).
 *
 * @param mir - Function.
 * @param types - Portable type table.
 * @returns Indented lines.
 */
function formatMirFunction(mir: MirFunction, types: readonly AmuTypeNode[]): string[] {
  const lines: string[] = [];
  lines.push(
    `    defId=0x${(mir.defId >>> 0).toString(16).padStart(8, "0")} (${formatCanonicalId(mir.defId)}) signatureType=#${mir.signatureType as number}`,
  );
  if (types.length > 0) {
    lines.push(`    typeTable[${types.length}]:`);
    for (let i: number = 0; i < types.length; i++) {
      lines.push(`      #${i} = ${formatAmuTypeNode(types[i]!)}`);
    }
  }
  if (mir.body === null) {
    lines.push(`    body: <null>`);
    return lines;
  }
  lines.push(...formatMirBody(mir.body));
  return lines;
}

/**
 * Format a MIR body.
 *
 * @param body - Body.
 * @returns Lines.
 */
function formatMirBody(body: MirBody): string[] {
  const lines: string[] = [];
  lines.push(`    locals[${body.locals.length}] argCount=${body.argCount}:`);
  for (const loc of body.locals) {
    lines.push(
      `      _${loc.id as number}: type=#${loc.type as number}${loc.mutable ? " mut" : ""}`,
    );
  }
  lines.push(`    blocks[${body.blocks.length}]:`);
  for (const block of body.blocks) {
    lines.push(...formatBasicBlock(block));
  }
  return lines;
}

/**
 * Format one MIR CFG block.
 *
 * @param block - Block.
 * @returns Lines.
 */
function formatBasicBlock(block: BasicBlock): string[] {
  const lines: string[] = [];
  lines.push(`      bb${block.id as number}:`);
  for (const instr of block.instructions) {
    lines.push(`        ${formatInstr(instr)}`);
  }
  return lines;
}

/**
 * Format one MIR instruction (unresolved Canonical IDs stay numeric).
 *
 * @param instr - Instruction.
 * @returns Single-line text.
 */
function formatInstr(instr: MirInstr): string {
  switch (instr.kind) {
    case "Assign":
      return `${formatPlace(instr.place)} = ${formatRvalue(instr.rvalue)}`;
    case "Borrow":
      return `${formatPlace(instr.dest)} = Borrow(${instr.mode}, ${formatPlace(instr.place)})`;
    case "Move":
      return `${formatPlace(instr.dest)} = Move(${formatPlace(instr.src)})`;
    case "Copy":
      return `${formatPlace(instr.dest)} = Copy(${formatPlace(instr.src)})`;
    case "Call": {
      const args: string = instr.args.map(formatOperand).join(", ");
      const unwind: string = instr.unwind === null ? "none" : `bb${instr.unwind as number}`;
      return `${formatPlace(instr.dest)} = Call(${formatOperand(instr.func)}, [${args}]) -> bb${instr.next as number} unwind=${unwind}`;
    }
    case "Goto":
      return `Goto(bb${instr.target as number})`;
    case "Branch":
      return `Branch(${formatOperand(instr.cond)}, then=bb${instr.then as number}, else=bb${instr.else as number})`;
    case "Return":
      return `Return(${formatOperand(instr.value)})`;
    case "Drop":
      return `Drop(${formatPlace(instr.place)})`;
    case "Suspend":
      return `Suspend(resume=bb${instr.resumeBlock as number})`;
    default: {
      const _e: never = instr;
      void _e;
      return "<?>";
    }
  }
}

/**
 * Format a place.
 *
 * @param p - Place.
 * @returns Text.
 */
function formatPlace(p: Place): string {
  let s: string = `_${p.local as number}`;
  for (const proj of p.projections) {
    s += formatProjection(proj);
  }
  return s;
}

/**
 * Format a projection suffix.
 *
 * @param p - Projection.
 * @returns Text.
 */
function formatProjection(p: Projection): string {
  switch (p.kind) {
    case "Field":
      return `.f${p.index}`;
    case "Deref":
      return ".*";
    case "Index":
      return `[${formatOperand(p.offset)}]`;
    case "Subslice":
      return `[${formatOperand(p.from)}..${formatOperand(p.to)}]`;
    case "Downcast":
      return ` as v${p.variantIndex}`;
    default: {
      const _e: never = p;
      void _e;
      return "";
    }
  }
}

/**
 * Format an operand.
 *
 * @param o - Operand.
 * @returns Text.
 */
function formatOperand(o: Operand): string {
  if (o.kind === "Use") {
    return formatPlace(o.place);
  }
  return formatConstant(o.value);
}

/**
 * Format a constant. GlobalRef keeps Canonical ID numeric (unresolved).
 *
 * @param c - Constant.
 * @returns Text.
 */
function formatConstant(c: Constant): string {
  switch (c.kind) {
    case "Int":
      return `const ${c.value.toString()} : #${c.type as number}`;
    case "Float":
      return `const ${String(c.value)} : #${c.type as number}`;
    case "Bool":
      return `const ${c.value ? "true" : "false"}`;
    case "Char":
      return `const char(${c.value})`;
    case "Null":
      return `const null : #${c.type as number}`;
    case "Str":
      return `const str(${JSON.stringify(c.value)})`;
    case "Bytes":
      return `const bytes[${c.value.length}]`;
    case "GlobalRef":
      return `GlobalRef(defId=0x${(c.defId >>> 0).toString(16).padStart(8, "0")} ${formatCanonicalId(c.defId)}, type=#${c.type as number})`;
    default: {
      const _e: never = c;
      void _e;
      return "const ?";
    }
  }
}

/**
 * Format an rvalue.
 *
 * @param r - Rvalue.
 * @returns Text.
 */
function formatRvalue(r: Rvalue): string {
  switch (r.kind) {
    case "Use":
      return formatOperand(r.operand);
    case "BinOp":
      return `BinOp(${r.op}, ${formatOperand(r.lhs)}, ${formatOperand(r.rhs)}) : #${r.type as number}`;
    case "UnaryOp":
      return `UnaryOp(${r.op}, ${formatOperand(r.operand)}) : #${r.type as number}`;
    case "Cast":
      return `Cast(${formatOperand(r.operand)}) : #${r.type as number}`;
    case "Ref":
      return `Ref(${r.mutable ? "mut " : ""}${formatPlace(r.place)})`;
    case "Ptr":
      return `Ptr(${formatPlace(r.place)})`;
    case "Len":
      return `Len(${formatOperand(r.operand)})`;
    case "Discriminant":
      return `Discriminant(${formatOperand(r.operand)})`;
    case "Aggregate":
      return `Aggregate(ty=#${r.ty as number}, [${r.fields.map(formatOperand).join(", ")}])`;
    case "Repeat":
      return `Repeat(${formatOperand(r.operand)}; ${r.count.toString()}) : #${r.type as number}`;
    case "Null":
      return `Null : #${r.type as number}`;
    default: {
      const _e: never = r;
      void _e;
      return "?";
    }
  }
}
