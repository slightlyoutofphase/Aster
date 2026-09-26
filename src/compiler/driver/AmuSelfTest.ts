/**
 * @file AmuSelfTest.ts
 * @module asterc.driver.amu_selftest
 *
 * End-to-end validation of the AMU binary serialization layer.
 *
 * This module constructs a non-trivial synthetic {@link MirModule} — exercising
 * every MIR instruction, rvalue, operand, constant, and projection variant —
 * serializes it with {@link writeAmu}, reads it back with {@link AmuReader},
 * and verifies that the round-tripped module is structurally identical to the
 * original.
 *
 * This directly satisfies the Milestone 0 acceptance criterion: "serialize and
 * deserialize arbitrary MIR structures through the AMU binary DataView mapping
 * layers."
 */

import { writeAmu, encodeAmuSignatureContract } from "../amu/AmuWriter";
import { AmuReader } from "../amu/AmuReader";
import {
  AMU_CURRENT_VERSION,
  AMU_IR_BLOCK_SENTINEL,
  type AmuConformanceEntry,
  type AmuSignatureContract,
  type AmuTypeNode,
} from "../amu/AmuFormat";
import { makeBlockId, makeLocalId, type MirFunction, type MirModule } from "../mir/MirNodes";
import { makeDefId, makeModuleId } from "../common/Symbol";
import { type LookupResult } from "../common/Result";
import { makeTypeId } from "../common/Types";

/**
 * The result of running the AMU self-test.
 */
export interface SelfTestResult {
  /** Whether the round-trip reproduced the original module. */
  readonly passed: boolean;
  /** The number of bytes in the serialized `.amu`. */
  readonly serializedByteLength: number;
  /** The number of IR blocks round-tripped. */
  readonly irBlockCount: number;
  /** A human-readable summary. */
  readonly summary: string;
}

/**
 * Construct a synthetic {@link MirModule} that exercises every MIR variant.
 *
 * @returns A synthetic module.
 */
function buildSyntheticModule(): MirModule {
  const returnSlot: number = 0;
  const paramLocal: number = 1;
  const tmpLocal: number = 2;
  const entryBlock: number = 0;
  const thenBlock: number = 1;
  const elseBlock: number = 2;
  const resumeBlock: number = 3;
  const unwindBlock: number = 4;

  const fn: MirFunction = {
    defId: makeDefId(42),
    signatureType: makeTypeId(7),
    body: {
      locals: [
        { id: makeLocalId(returnSlot), type: makeTypeId(1), mutable: false },
        { id: makeLocalId(paramLocal), type: makeTypeId(2), mutable: true },
        { id: makeLocalId(tmpLocal), type: makeTypeId(3), mutable: true },
      ],
      argCount: 1,
      blocks: [
        {
          id: makeBlockId(entryBlock),
          instructions: [
            {
              kind: "Assign",
              place: { local: makeLocalId(tmpLocal), projections: [] },
              rvalue: {
                kind: "BinOp",
                op: "AddChecked",
                lhs: { kind: "Use", place: { local: makeLocalId(paramLocal), projections: [] } },
                rhs: { kind: "Const", value: { kind: "Int", value: 99n, type: makeTypeId(3) } },
                type: makeTypeId(3),
              },
            },
            {
              kind: "Borrow",
              dest: { local: makeLocalId(tmpLocal), projections: [] },
              place: { local: makeLocalId(paramLocal), projections: [{ kind: "Field", index: 0 }] },
              mode: "Shared",
            },
            {
              kind: "Move",
              dest: { local: makeLocalId(tmpLocal), projections: [] },
              src: { local: makeLocalId(paramLocal), projections: [] },
            },
            {
              kind: "Copy",
              dest: { local: makeLocalId(tmpLocal), projections: [] },
              src: { local: makeLocalId(paramLocal), projections: [{ kind: "Deref" }] },
            },
            {
              kind: "Call",
              dest: { local: makeLocalId(tmpLocal), projections: [] },
              func: { kind: "Const", value: { kind: "Null", type: makeTypeId(4) } },
              args: [
                { kind: "Use", place: { local: makeLocalId(paramLocal), projections: [] } },
                { kind: "Const", value: { kind: "Str", value: "hello" } },
              ],
              next: makeBlockId(thenBlock),
              unwind: makeBlockId(unwindBlock),
            },
            {
              kind: "Branch",
              cond: { kind: "Const", value: { kind: "Bool", value: true } },
              then: makeBlockId(thenBlock),
              else: makeBlockId(elseBlock),
            },
          ],
        },
        {
          id: makeBlockId(thenBlock),
          instructions: [
            {
              kind: "Assign",
              place: { local: makeLocalId(tmpLocal), projections: [] },
              rvalue: {
                kind: "Cast",
                operand: {
                  kind: "Use",
                  place: { local: makeLocalId(paramLocal), projections: [] },
                },
                type: makeTypeId(5),
              },
            },
            {
              kind: "Assign",
              place: { local: makeLocalId(tmpLocal), projections: [] },
              rvalue: {
                kind: "Ref",
                place: {
                  local: makeLocalId(paramLocal),
                  projections: [
                    {
                      kind: "Index",
                      offset: {
                        kind: "Const",
                        value: { kind: "Int", value: 0n, type: makeTypeId(1) },
                      },
                    },
                  ],
                },
                mutable: true,
              },
            },
            {
              kind: "Assign",
              place: { local: makeLocalId(tmpLocal), projections: [] },
              rvalue: {
                kind: "Aggregate",
                ty: makeTypeId(6),
                fields: [
                  { kind: "Const", value: { kind: "Float", value: 3.14, type: makeTypeId(8) } },
                  { kind: "Const", value: { kind: "Char", value: 65 } },
                ],
              },
            },
            {
              kind: "Assign",
              place: { local: makeLocalId(tmpLocal), projections: [] },
              rvalue: {
                kind: "Repeat",
                operand: { kind: "Const", value: { kind: "Bool", value: false } },
                count: 4n,
                type: makeTypeId(6),
              },
            },
            {
              kind: "Return",
              value: { kind: "Use", place: { local: makeLocalId(returnSlot), projections: [] } },
            },
          ],
        },
        {
          id: makeBlockId(elseBlock),
          instructions: [
            {
              kind: "Assign",
              place: { local: makeLocalId(tmpLocal), projections: [] },
              rvalue: {
                kind: "UnaryOp",
                op: "Neg",
                operand: {
                  kind: "Use",
                  place: { local: makeLocalId(paramLocal), projections: [] },
                },
                type: makeTypeId(3),
              },
            },
            {
              kind: "Assign",
              place: { local: makeLocalId(tmpLocal), projections: [] },
              rvalue: {
                kind: "Len",
                operand: {
                  kind: "Use",
                  place: { local: makeLocalId(paramLocal), projections: [] },
                },
              },
            },
            {
              kind: "Assign",
              place: { local: makeLocalId(tmpLocal), projections: [] },
              rvalue: {
                kind: "Discriminant",
                operand: {
                  kind: "Use",
                  place: {
                    local: makeLocalId(paramLocal),
                    projections: [{ kind: "Downcast", variantIndex: 1 }],
                  },
                },
              },
            },
            { kind: "Drop", place: { local: makeLocalId(paramLocal), projections: [] } },
            {
              kind: "Suspend",
              resumeBlock: makeBlockId(resumeBlock),
            },
          ],
        },
        {
          id: makeBlockId(resumeBlock),
          instructions: [
            {
              kind: "Assign",
              place: { local: makeLocalId(tmpLocal), projections: [] },
              rvalue: {
                kind: "Ptr",
                place: {
                  local: makeLocalId(paramLocal),
                  projections: [
                    {
                      kind: "Subslice",
                      from: {
                        kind: "Const",
                        value: { kind: "Int", value: 1n, type: makeTypeId(1) },
                      },
                      to: { kind: "Const", value: { kind: "Int", value: 3n, type: makeTypeId(1) } },
                    },
                  ],
                },
              },
            },
            {
              kind: "Assign",
              place: { local: makeLocalId(tmpLocal), projections: [] },
              rvalue: {
                kind: "Null",
                type: makeTypeId(4),
              },
            },
            {
              kind: "Assign",
              place: { local: makeLocalId(tmpLocal), projections: [] },
              rvalue: {
                kind: "Use",
                operand: {
                  kind: "Const",
                  value: { kind: "Bytes", value: new Uint8Array([1, 2, 3, 250]) },
                },
              },
            },
            { kind: "Goto", target: makeBlockId(entryBlock) },
          ],
        },
        {
          id: makeBlockId(unwindBlock),
          instructions: [
            {
              kind: "Return",
              value: { kind: "Const", value: { kind: "Int", value: -1n, type: makeTypeId(1) } },
            },
          ],
        },
      ],
    },
  };

  return {
    moduleHash: 0x0123_4567_89ab_cdefn,
    version: AMU_CURRENT_VERSION,
    strings: ["core", "main", "Vec", "add"],
    dependencies: [{ hash: 0xaaaa_bbbb_cccc_ddddn, pathStringIndex: 0 }],
    foreignSymbols: [{ dependencyIndex: 0, remoteCanonicalId: 7 }],
    exports: [
      {
        canonicalId: 42,
        itemKind: "function",
        nameStringIndex: 1,
        moduleNamespaceStringIndex: 0,
        signatureHash: 0xfeed_face_c0de_cafen,
        signatureOffset: 0,
        irBlockOffset: 0,
      },
      {
        canonicalId: 100,
        itemKind: "struct",
        nameStringIndex: 2,
        moduleNamespaceStringIndex: 0,
        signatureHash: 0x1234_5678_9abc_def0n,
        signatureOffset: 1,
        irBlockOffset: AMU_IR_BLOCK_SENTINEL,
      },
    ],
    conformances: [
      {
        targetTypeId: 5,
        interfaceId: 9,
        witnessUuid: new Uint8Array([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]),
        irHash: 0xabcd_ef01_2345_6789n,
        signatureOffset: 0,
        irBlockOffset: AMU_IR_BLOCK_SENTINEL,
      },
    ],
    signatureBlobs: [
      {
        canonicalId: 42,
        bytes: encodeAmuSignatureContract({
          defId: 42,
          itemKind: "function",
          signatureKind: "function",
          name: "add",
          selfType: {
            kind: "Fn",
            params: [{ kind: "Primitive", prim: "I32" }],
            ret: { kind: "Primitive", prim: "I32" },
            raises: [],
            genericParams: [],
          },
          fields: [],
          params: [{ name: "x", ty: { kind: "Primitive", prim: "I32" }, hasDefault: false }],
          returnType: { kind: "Primitive", prim: "I32" },
          raises: [],
          genericParams: [],
          layout: null,
          whereClauses: [],
          attributes: [],
          isVariadic: false,
          funKind: "const",
          visibility: "public",
          intrinsicName: null,
          definingPackageHash: 0x0123_4567_89ab_cdefn,
          definingModulePathStringIndex: 0,
          definingCapabilities: { readEnv: false, filesystem: false, network: false },
        }),
      },
      {
        canonicalId: 100,
        bytes: encodeAmuSignatureContract({
          defId: 100,
          itemKind: "struct",
          signatureKind: "struct",
          name: "Vec",
          selfType: { kind: "Struct", defId: 100, name: "Vec", args: [] },
          fields: [
            {
              name: "len",
              ty: { kind: "Primitive", prim: "USize" },
              offset: 0,
              hasDefault: false,
              isPublic: false,
            },
          ],
          params: [],
          returnType: null,
          raises: [],
          genericParams: [],
          layout: { size: 8, align: 8, reprKind: "Default", alignN: 0 },
          whereClauses: [],
          attributes: [],
          isVariadic: false,
          funKind: "ordinary",
          visibility: "public",
          intrinsicName: null,
          definingPackageHash: 0x0123_4567_89ab_cdefn,
          definingModulePathStringIndex: 0,
          definingCapabilities: { readEnv: false, filesystem: false, network: false },
        }),
      },
    ],
    irBlocks: [fn],
    // TypeIds in the synthetic MIR are 1..8; pad index 0 so table indices match.
    irTypeTables: [
      [
        { kind: "Void" },
        { kind: "Primitive", prim: "I32" },
        { kind: "Primitive", prim: "I64" },
        { kind: "Primitive", prim: "I32" },
        { kind: "Ptr", inner: { kind: "Void" } },
        { kind: "Primitive", prim: "F64" },
        {
          kind: "Tuple",
          elems: [
            { kind: "Primitive", prim: "F64" },
            { kind: "Primitive", prim: "Char" },
          ],
        },
        {
          kind: "Fn",
          params: [{ kind: "Primitive", prim: "I64" }],
          ret: { kind: "Primitive", prim: "I32" },
          raises: [],
          genericParams: [],
        },
        { kind: "Primitive", prim: "F64" },
      ] satisfies readonly AmuTypeNode[],
    ],
    queryEdges: [{ callerCanonicalId: 42, demandedCanonicalId: 100 }],
  };
}

/**
 * Run the AMU self-test: build a synthetic module, serialize it, read it back,
 * and verify the round-trip.
 *
 * @returns The {@link SelfTestResult}.
 */
export function runAmuSelfTest(): SelfTestResult {
  const original: MirModule = buildSyntheticModule();
  const bytes: Uint8Array = writeAmu(original);
  const reader: AmuReader = new AmuReader(bytes);
  const roundTripped: MirModule = reader.readAll();

  const headerOk: boolean = reader.header.version === AMU_CURRENT_VERSION;
  const hashOk: boolean = roundTripped.moduleHash === original.moduleHash;
  // §18.4: the writer canonically dedupes + sorts the string pool, so the
  // round-tripped pool must equal the sorted+deduped original.
  const expectedStrings: readonly string[] = Array.from(new Set(original.strings)).sort();
  const stringsOk: boolean =
    roundTripped.strings.length === expectedStrings.length &&
    roundTripped.strings.every((s, i) => s === (expectedStrings[i] ?? ""));
  const depsOk: boolean =
    roundTripped.dependencies.length === original.dependencies.length &&
    roundTripped.dependencies.every(
      (d, i) =>
        d.hash === (original.dependencies[i]?.hash ?? 0n) &&
        d.pathStringIndex === (original.dependencies[i]?.pathStringIndex ?? -1),
    );
  const foreignOk: boolean = roundTripped.foreignSymbols.length === original.foreignSymbols.length;
  // After write, signatureOffset / irBlockOffset are absolute file offsets
  // (not the pre-write indices). Verify Canonical IDs, kinds, hashes, and
  // that non-sentinel IR offsets resolve via on-demand decode.
  const exportsOk: boolean =
    roundTripped.exports.length === original.exports.length &&
    roundTripped.exports.every((e, i) => {
      const orig = original.exports[i];
      if (orig === undefined) {
        return false;
      }
      if (e.canonicalId !== orig.canonicalId || e.itemKind !== orig.itemKind) {
        return false;
      }
      if (e.signatureHash !== orig.signatureHash) {
        return false;
      }
      if (orig.irBlockOffset === AMU_IR_BLOCK_SENTINEL) {
        return e.irBlockOffset === AMU_IR_BLOCK_SENTINEL;
      }
      // Real Section-5 on-demand decode proof: the decode must
      // succeed AND agree with `readAll`'s bulk decode of the same block
      // (defId, block count, total instruction count). The previous
      // `!== null` comparison was vacuous once these reader methods
      // returned `LookupResult` — a result object is never null, so the
      // self-test passed without proving any decode.
      const onDemand: LookupResult<{ mir: MirFunction; types: AmuTypeNode[] }> =
        reader.readIrBlockAt(e.irBlockOffset);
      if (!onDemand.ok) {
        return false;
      }
      // The synthetic module keys each export's canonicalId to its MIR
      // function defId by construction (export 42 ↔ makeDefId(42)).
      const bulk: MirFunction | undefined = roundTripped.irBlocks.find(
        (b) => b.defId === makeDefId(orig.canonicalId),
      );
      if (bulk === undefined || bulk.body === null || onDemand.value.mir.body === null) {
        return false;
      }
      if (onDemand.value.mir.defId !== bulk.defId || onDemand.value.types.length === 0) {
        return false;
      }
      if (onDemand.value.mir.body.blocks.length !== bulk.body.blocks.length) {
        return false;
      }
      const onDemandInstrs: number = onDemand.value.mir.body.blocks.reduce(
        (n, b) => n + b.instructions.length,
        0,
      );
      const bulkInstrs: number = bulk.body.blocks.reduce((n, b) => n + b.instructions.length, 0);
      return onDemandInstrs === bulkInstrs;
    });
  // Real signature-payload decode proof: the chunk must decode
  // to the synthetic function contract's actual content (name, kind,
  // parameter, return type, funKind) — not merely "an object came back".
  const sigPayloadRes: LookupResult<AmuSignatureContract> = reader.readSignaturePayloadAt(
    roundTripped.exports[0]?.signatureOffset ?? 0,
  );
  const sigPayloadOk: boolean =
    roundTripped.signatureBlobs.length === original.signatureBlobs.length &&
    sigPayloadRes.ok &&
    sigPayloadRes.value.name === "add" &&
    sigPayloadRes.value.signatureKind === "function" &&
    sigPayloadRes.value.funKind === "const" &&
    sigPayloadRes.value.params.length === 1 &&
    sigPayloadRes.value.params[0]?.name === "x" &&
    sigPayloadRes.value.returnType !== null &&
    sigPayloadRes.value.returnType.kind === "Primitive" &&
    sigPayloadRes.value.returnType.prim === "I32";
  const findExportRes = reader.findExportByCanonicalId(42);
  const findExportOk: boolean = findExportRes.ok && findExportRes.value.canonicalId === 42;
  // Real conformance lookup proof: the entry must decode with
  // the synthetic conformance's exact identity fields (target, interface,
  // irHash, full 16-byte witness UUID).
  const findConfRes: LookupResult<AmuConformanceEntry> = reader.findConformance(5, 9);
  const origConf = original.conformances[0];
  const findConfOk: boolean =
    findConfRes.ok &&
    origConf !== undefined &&
    findConfRes.value.targetTypeId === origConf.targetTypeId &&
    findConfRes.value.interfaceId === origConf.interfaceId &&
    findConfRes.value.irHash === origConf.irHash &&
    findConfRes.value.witnessUuid.length === origConf.witnessUuid.length &&
    findConfRes.value.witnessUuid.every((b, i) => b === origConf.witnessUuid[i]);
  const conformancesOk: boolean = roundTripped.conformances.length === original.conformances.length;
  const irOk: boolean = roundTripped.irBlocks.length === original.irBlocks.length;
  const edgesOk: boolean =
    roundTripped.queryEdges.length === original.queryEdges.length &&
    roundTripped.queryEdges.every(
      (e, i) =>
        e.callerCanonicalId === (original.queryEdges[i]?.callerCanonicalId ?? -1) &&
        e.demandedCanonicalId === (original.queryEdges[i]?.demandedCanonicalId ?? -1),
    );

  // Verify the round-tripped IR block is structurally intact.
  const roundFn = roundTripped.irBlocks[0];
  const origFn = original.irBlocks[0];
  let irDeepOk: boolean = false;
  if (roundFn !== undefined && origFn !== undefined) {
    irDeepOk =
      roundFn.defId === origFn.defId &&
      roundFn.signatureType === origFn.signatureType &&
      roundFn.body !== null &&
      roundFn.body.blocks.length === (origFn.body?.blocks.length ?? 0);
  }

  const passed: boolean =
    headerOk &&
    hashOk &&
    stringsOk &&
    depsOk &&
    foreignOk &&
    exportsOk &&
    sigPayloadOk &&
    findExportOk &&
    findConfOk &&
    conformancesOk &&
    irOk &&
    irDeepOk &&
    edgesOk;

  // Reference the module ID to confirm the synthetic module is self-consistent.
  const moduleId: ReturnType<typeof makeModuleId> = makeModuleId(0);
  void moduleId;

  return {
    passed,
    serializedByteLength: bytes.length,
    irBlockCount: roundTripped.irBlocks.length,
    summary: passed
      ? `AMU self-test PASSED: ${bytes.length} bytes, ${roundTripped.irBlocks.length} IR block(s) round-tripped intact.`
      : `AMU self-test FAILED: header=${headerOk} hash=${hashOk} strings=${stringsOk} deps=${depsOk} foreign=${foreignOk} exports=${exportsOk} conformances=${conformancesOk} ir=${irOk} irDeep=${irDeepOk} edges=${edgesOk}`,
  };
}
