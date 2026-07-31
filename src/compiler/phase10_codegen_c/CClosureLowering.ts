/**
 * @file CClosureLowering.ts
 * @module asterc.phase10_codegen_c.cclosure_lowering
 *
 * Closure lowering: environment struct + execution function pointer
 * bundle (Master Plan §17.7).
 *
 * Each Aster closure compiles to two C artifacts:
 *
 *  1. **Environment struct**: holds the pointers/values tracked by
 *     Phase 8 CFG. `ref` captures are stored as pointers; `move fun`
 *     captures are stored by value.
 *  2. **Execution function**: a static C function that takes the
 *     opaque `void*` environment pointer plus the closure's declared
 *     parameters and returns the closure's declared return type.
 *
 * The closure type itself is a struct containing the function pointer
 * and the environment struct (passed by value).
 *
 * Function item types (global `fun` references) coerce to a closure
 * struct with an empty environment struct (`ASTER_ZST_MEMBER`) and a
 * `_fn` pointer set to the global C function.
 */

import type { CEmitter } from "./CEmitter";
import { mangleClosureEnvName, mangleClosureCallName, mangleClosureTypeName } from "./CMangler";
import { sanitizeCIdent } from "./CTypeLayout";

/**
 * A single captured variable for a closure.
 *
 * Per §17.7, captures are either by reference (pointer) or by value
 * (move).
 */
export interface ClosureCapture {
  /** The source name of the captured variable. */
  readonly name: string;
  /** The C type name of the captured variable. */
  readonly cTypeName: string;
  /** Whether the capture is by reference (`true`) or by value (`false`). */
  readonly byReference: boolean;
}

/**
 * A single closure site awaiting emission.
 *
 * The codegen orchestrator collects one of these per closure expression
 * encountered while lowering the function body. The closure lowering
 * emits the environment struct, the execution function, and the
 * closure type struct for each site.
 */
export interface ClosureSite {
  /** The per-function closure index (unique within the enclosing function). */
  readonly closureIndex: number;
  /** The captured variables, in declaration order. */
  readonly captures: readonly ClosureCapture[];
  /** The C type names of the closure's parameters, in declaration order. */
  readonly paramTypeNames: readonly string[];
  /** The C type name of the closure's return type. */
  readonly returnTypeName: string;
  /**
   * The C statement text for the closure's body, as a list of lines
   * that will be emitted inside the execution function. The body
   * references the captured variables via `_c->_cap_<name>` and the
   * parameters via their declared names.
   */
  readonly bodyLines: readonly string[];
}

/**
 * The closure lowering.
 *
 * Constructed once per function being lowered. The lowering accumulates
 * {@link ClosureSite}s as the CStmtLowering walks the function body,
 * then emits all closure artifacts in a single pass at the end of the
 * function's translation unit.
 */
export class CClosureLowering {
  /** The accumulated closure sites. */
  private readonly sites: ClosureSite[] = [];

  /**
   * Register a single closure site for subsequent emission.
   *
   * @param site - The closure site.
   */
  public registerClosure(site: ClosureSite): void {
    this.sites.push(site);
  }

  /**
   * Emit all accumulated closure artifacts into the given emitter.
   *
   * Emits, for each closure site:
   *
   *  1. The environment struct typedef.
   *  2. The execution function definition.
   *  3. The closure type struct typedef.
   *
   * @param emitter - The C emitter to write to.
   */
  public emitAll(emitter: CEmitter): void {
    for (const site of this.sites) {
      this.emitSite(emitter, site);
    }
  }

  /**
   * Emit a single closure site.
   */
  private emitSite(emitter: CEmitter, site: ClosureSite): void {
    const envName: string = mangleClosureEnvName(site.closureIndex);
    const callName: string = mangleClosureCallName(site.closureIndex);
    const typeName: string = mangleClosureTypeName(site.closureIndex);
    emitter.appendBlank();
    emitter.appendComment(`Closure #${site.closureIndex}`);
    // 1. Environment struct.
    emitter.beginBlock(`typedef struct ${envName}_s`);
    if (site.captures.length === 0) {
      emitter.appendLine("ASTER_ZST_MEMBER;");
    } else {
      for (const cap of site.captures) {
        const capType: string = cap.byReference ? `${cap.cTypeName}*` : cap.cTypeName;
        emitter.appendLine(`${capType} _cap_${sanitizeCIdent(cap.name)};`);
      }
    }
    emitter.endBlockWith(` ${envName};`);
    // 2. Execution function.
    const paramDecls: string[] = [`${envName}* _c`];
    for (let i: number = 0; i < site.paramTypeNames.length; i += 1) {
      paramDecls.push(`${site.paramTypeNames[i]!} _arg${i}`);
    }
    const paramList: string = paramDecls.join(", ");
    emitter.beginBlock(`static ${site.returnTypeName} ${callName}(${paramList})`);
    // Cast the opaque environment pointer to the known struct type
    // (already done via the typed parameter above). Emit the body.
    for (const line of site.bodyLines) {
      emitter.appendLine(line);
    }
    emitter.endBlock();
    // 3. Closure type struct.
    emitter.beginBlock(`typedef struct ${typeName}_s`);
    emitter.appendLine(`${site.returnTypeName} (*_fn)(${paramList});`);
    emitter.appendLine(`${envName} _env;`);
    emitter.endBlockWith(` ${typeName};`);
  }

  /**
   * The total number of closure sites registered.
   */
  public get closureCount(): number {
    return this.sites.length;
  }
}

/**
 * Construct the closure-literal C expression for a single closure site.
 *
 * Per §17.7, the closure literal constructs the closure struct with
 * the function pointer set to the execution function and the
 * environment struct initialized from the captured variables.
 *
 * @param closureIndex - The per-function closure index.
 * @param captures     - The captured variables, in declaration order.
 * @returns The C expression text for the closure literal.
 */
export function closureLiteralExpr(
  closureIndex: number,
  captures: readonly ClosureCapture[],
): string {
  const callName: string = mangleClosureCallName(closureIndex);
  const typeName: string = mangleClosureTypeName(closureIndex);
  const envFields: string[] = [];
  for (const cap of captures) {
    const capRef: string = cap.byReference
      ? `&${sanitizeCIdent(cap.name)}`
      : sanitizeCIdent(cap.name);
    envFields.push(`._cap_${sanitizeCIdent(cap.name)} = ${capRef}`);
  }
  const envInit: string = envFields.length > 0 ? `{ ${envFields.join(", ")} }` : `{ 0 }`;
  return `(${typeName}){ ._fn = ${callName}, ._env = ${envInit} }`;
}
