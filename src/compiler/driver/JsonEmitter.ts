/**
 * @file JsonEmitter.ts
 * @module asterc.driver.json_emitter
 *
 * Structured JSON emitters for the `--emit ast-json` and `--emit ir-json`
 * CLI output modes (Master Plan §6.2.1, §21.4).
 *
 * The Studio UI (§21) consumes these JSON payloads to interactively
 * visualize AST and MIR structures in the browser. The compiler remains
 * strictly airgapped from the UI (§21.1): this module imports only
 * compiler-internal types and emits plain JSON strings via
 * `JSON.stringify` with a `bigint`-aware replacer.
 *
 * The JSON shape is intentionally minimal and stable:
 *
 * - `ast-json` payload: `{ kind: "ast", target, modules: [{ moduleId, namespace, filePaths, rawModules }] }`
 * - `ir-json` payload: `{ kind: "ir", target, modules: [{ moduleId, namespace, filePaths, functions: [{ defId, signatureType, body }] }] }`
 *
 * Each `RawModule` and `MirFunction` is serialized verbatim using a
 * `bigint`-aware JSON replacer that converts `bigint` values to
 * `"<digits>n` strings (the TypeScript literal notation) so the payload
 * round-trips losslessly through `JSON.parse` in the Studio UI.
 */

import type { Workspace } from "./Workspace";
import type { ResolvedModule } from "../phase4_resolve/NameBinder";
import type { BorrowChecker } from "../phase8_borrow/BorrowChecker";
import type { DefId } from "../common/Symbol";
import type { RawModule, FunDecl } from "../phase3_parser/AstNodes";
import { extractDeclNameHelper } from "./JsonEmitterHelpers";

/**
 * The shape of an `ast-json` module entry in the JSON payload.
 */
export interface AstJsonModuleEntry {
  /** The workspace module ID. */
  readonly moduleId: number;
  /** The module's dotted namespace path (e.g. `"core.meta.ast"`). */
  readonly namespace: string;
  /** The absolute file paths contributing to this module. */
  readonly filePaths: readonly string[];
  /** The merged top-level declaration names in source order. */
  readonly declNames: readonly string[];
  /** The verbatim serialized `RawModule`s (one per source file). */
  readonly rawModules: readonly RawModule[];
}

/**
 * The top-level `ast-json` payload.
 */
export interface AstJsonPayload {
  /** The discriminator: always `"ast"` for AST payloads. */
  readonly kind: "ast";
  /** The CLI target string. */
  readonly target: string;
  /** The per-module AST entries in DAG order. */
  readonly modules: readonly AstJsonModuleEntry[];
}

/**
 * The shape of an `ir-json` function entry in the JSON payload.
 */
export interface IrJsonFunctionEntry {
  /** The function's canonical `DefId`. */
  readonly defId: number;
  /** The function's source name (or `null` for anonymous). */
  readonly name: string | null;
  /** The interned signature `TypeId`. */
  readonly signatureType: number;
  /** The lowered MIR body, or `null` for extern / abstract declarations. */
  readonly body: unknown;
  /** The number of MIR control-flow blocks in the body (0 if extern). */
  readonly blockCount: number;
  /** The number of MIR instructions in the body (0 if extern). */
  readonly instrCount: number;
}

/**
 * The shape of an `ir-json` module entry in the JSON payload.
 */
export interface IrJsonModuleEntry {
  /** The workspace module ID. */
  readonly moduleId: number;
  /** The module's dotted namespace path. */
  readonly namespace: string;
  /** The absolute file paths contributing to this module. */
  readonly filePaths: readonly string[];
  /** The per-function MIR entries in declaration order. */
  readonly functions: readonly IrJsonFunctionEntry[];
}

/**
 * The top-level `ir-json` payload.
 */
export interface IrJsonPayload {
  /** The discriminator: always `"ir"` for MIR payloads. */
  readonly kind: "ir";
  /** The CLI target string. */
  readonly target: string;
  /** The per-module generic MIR entries in DAG order. */
  readonly modules: readonly IrJsonModuleEntry[];
  /**
   * Specialized MonoIr instantiations (Master Plan §6.2.1). Empty when
   * the workspace has no generic call sites.
   */
  readonly specialized: readonly IrJsonFunctionEntry[];
}

/**
 * The JSON replacer: converts `bigint` values to `<digits>n` strings
 * (TypeScript literal notation) so they survive `JSON.stringify` and can
 * be losslessly parsed back by the Studio UI.
 *
 * @param _key - The current property key (unused).
 * @param value - The current property value.
 * @returns The JSON-safe representation.
 */
function bigintReplacer(_key: string, value: unknown): unknown {
  if (typeof value === "bigint") {
    return `${value.toString()}n`;
  }
  if (value instanceof Map || value instanceof Set) {
    const obj: Record<string, unknown> = {};
    if (value instanceof Map) {
      for (const [k, v] of value) {
        obj[String(k)] = v;
      }
    } else {
      let i: number = 0;
      for (const v of value) {
        obj[String(i)] = v;
        i += 1;
      }
    }
    return obj;
  }
  return value;
}

/**
 * Serialize a `ResolvedModule`-indexed AST workspace to a stable JSON string.
 *
 * Walks the resolved modules in iteration order, collects each module's
 * file paths and declaration names, and embeds the verbatim `RawModule`s
 * (with `bigint` literals stringified for JSON safety).
 *
 * @param target          - The CLI target string.
 * @param resolvedModules - The map of `ModuleId` to `ResolvedModule`.
 * @param workspace       - The workspace (for file-path resolution).
 * @returns A pretty-printed JSON string of the {@link AstJsonPayload}.
 */
export function serializeAstJson(
  target: string,
  resolvedModules: ReadonlyMap<number, ResolvedModule>,
  workspace: Workspace,
): string {
  const modules: AstJsonModuleEntry[] = [];
  for (const [moduleIdNum, resolved] of resolvedModules) {
    const filePaths: string[] = [];
    for (const rawMod of resolved.rawModules) {
      const p: string | undefined = workspace.resolveFilePath(rawMod.fileId);
      if (p !== undefined) {
        filePaths.push(p);
      }
    }
    const declNames: string[] = [];
    for (const rawMod of resolved.rawModules) {
      for (const decl of rawMod.decls) {
        const n: string | null = extractDeclNameHelper(decl);
        if (n !== null) {
          declNames.push(n);
        }
      }
    }
    const entry: AstJsonModuleEntry = {
      moduleId: moduleIdNum,
      namespace: resolved.namespace,
      filePaths,
      declNames,
      rawModules: resolved.rawModules,
    };
    modules.push(entry);
  }
  const payload: AstJsonPayload = {
    kind: "ast",
    target,
    modules,
  };
  return JSON.stringify(payload, bigintReplacer, 2);
}

/**
 * Serialize a `BorrowChecker`'s lowered MIR to a stable JSON string.
 *
 * Walks the resolved modules in iteration order, collects each module's
 * file paths, and embeds the per-function `MirFunction` records (with
 * `bigint` literals stringified for JSON safety). Generic MIR comes from
 * Phase 8; specialized MonoIr bodies are supplied by Phase 9.
 *
 * @param target          - The CLI target string.
 * @param borrowChecker   - The borrow checker (provides `mirOf(DefId)`).
 * @param resolvedModules - The map of `ModuleId` to `ResolvedModule`.
 * @param workspace       - The workspace (for file-path resolution).
 * @param specialized     - Specialized MonoIr instantiations from Phase 9.
 * @returns A pretty-printed JSON string of the {@link IrJsonPayload}.
 */
export function serializeMirJson(
  target: string,
  borrowChecker: BorrowChecker,
  resolvedModules: ReadonlyMap<number, ResolvedModule>,
  workspace: Workspace,
  specialized: readonly IrJsonFunctionEntry[] = [],
): string {
  const modules: IrJsonModuleEntry[] = [];
  for (const [moduleIdNum, resolved] of resolvedModules) {
    const filePaths: string[] = [];
    for (const rawMod of resolved.rawModules) {
      const p: string | undefined = workspace.resolveFilePath(rawMod.fileId);
      if (p !== undefined) {
        filePaths.push(p);
      }
    }
    const functions: IrJsonFunctionEntry[] = [];
    for (const rawMod of resolved.rawModules) {
      for (const decl of rawMod.decls) {
        if (decl.kind !== "Fun") {
          continue;
        }
        const funDecl: FunDecl = decl;
        const funName: string | null = extractDeclNameHelper(funDecl);
        if (funName === null) {
          continue;
        }
        const typeBinding = resolved.moduleScope.lookupLocal("type", funName);
        const valueBinding = resolved.moduleScope.lookupLocal("value", funName);
        const macroBinding = resolved.moduleScope.lookupLocal("macro", funName);
        const defId: DefId | null =
          typeBinding !== null
            ? typeBinding.defId
            : valueBinding !== null
              ? valueBinding.defId
              : macroBinding !== null
                ? macroBinding.defId
                : null;
        if (defId === null) {
          continue;
        }
        const mirResult = borrowChecker.mirOf(defId);
        functions.push({
          defId,
          name: funName,
          signatureType: mirResult.mir.signatureType,
          body: mirResult.mir.body,
          blockCount: mirResult.blockCount,
          instrCount: mirResult.instrCount,
        });
      }
    }
    const entry: IrJsonModuleEntry = {
      moduleId: moduleIdNum,
      namespace: resolved.namespace,
      filePaths,
      functions,
    };
    modules.push(entry);
  }
  const payload: IrJsonPayload = {
    kind: "ir",
    target,
    modules,
    specialized,
  };
  return JSON.stringify(payload, bigintReplacer, 2);
}
