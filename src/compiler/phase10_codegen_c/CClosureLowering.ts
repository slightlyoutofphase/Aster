/**
 * @file CClosureLowering.ts
 * @module asterc.phase10_codegen_c.cclosure_lowering
 *
 * Closure lowering: environment struct + execution function +
 * closure-struct literal (Master Plan §17.7).
 *
 * Each Aster closure compiles to three C artifacts:
 *
 *  1. **Environment struct typedef**: holds the pointers/values
 *     tracked by Phase 8 CFG. `ref`/`mut` captures are stored as
 *     pointers (`T* _cap_<name>`); `move fun` captures are stored by
 *     value (`T _cap_<name>`).
 *  2. **Exec function**: a static C function whose signature begins
 *     with `void* _env` (the opaque env pointer) followed by the
 *     closure's declared parameters. The body casts `_env` to the
 *     concrete env struct type and runs the closure body.
 *  3. **Closure struct literal**: emitted inline at the placeholder
 *     `Const Null` Assign site (Master Plan §17.7 step 3):
 *
 *     ```c
 *     _closure_env_t _env_<N>;
 *     _env_<N>._cap_<name> = <capture_expr>;
 *     ...
 *     _l<local> = (aster_fn_..._t){
 *         ._fn = _closure_<N>_call,
 *         ._env = (void*)&_env_<N>,
 *     };
 *     ```
 *
 * The closure TYPE itself (the `Fn` typedef) is now emitted by
 * {@link CTypeLayout.layoutFn} as a generic closure struct typedef
 * (`{ ret (*_fn)(void*, params...); void* _env; }`), so this module
 * no longer emits per-closure-site type structs.
 *
 * Function item types (global `fun` references coerced to closures)
 * are wrapped by {@link CExprLowering.lowerConstant}'s trampoline
 * path, which registers a trampoline via {@link registerTrampoline}.
 */

import type { CEmitter } from "./CEmitter";
import { sanitizeCIdent } from "./CTypeLayout";
import { mangleClosureEnvName, mangleClosureCallName } from "./CMangler";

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
 * The codegen orchestrator collects one of these per closure
 * expression encountered while lowering the function body. The
 * closure lowering emits the environment struct typedef and the
 * execution function for each site; the inline closure-struct
 * literal assignment is emitted at the placeholder Assign site by
 * {@link CStmtLowering.lowerAssign}.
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
   * The C statement text for the closure's exec function body, as a
   * list of lines that will be emitted inside the execution function
   * (after the `_closure_env_<index>_t* _c = ...` env-pointer cast).
   *
   * The body references the captured variables via `_c->_cap_<name>`
   * (with a leading `*` dereference for `byReference` captures) and
   * the parameters via their declared `_arg<N>` names.
   */
  readonly bodyLines: readonly string[];
  /**
   * Whether the closure's exec function returns `void` (no return
   * value). When `true`, the exec function emits no `return` statement
   * at the end of the body (relying on the closing `}`); when
   * `false`, the body's last statement is expected to be a `return`
   * statement emitted by the body lines.
   */
  readonly returnsVoid: boolean;
}

/**
 * A trampoline for a global `fun` reference coerced to a closure.
 *
 * Per Master Plan §17.7 ("Function item types"), a top-level `fun`
 * reference naturally coerces to a closure struct with an empty
 * environment (`NULL` env pointer) and a `_fn` pointer set to a
 * trampoline. The trampoline has the closure-call signature
 * (`ret (void* _env, params...)`) and forwards to the actual global
 * function, ignoring `_env`.
 */
export interface FunctionTrampoline {
  /** The mangled C name of the underlying global function. */
  readonly targetFunctionName: string;
  /** The mangled C name of the trampoline function. */
  readonly trampolineName: string;
  /** The C return type name of the underlying function. */
  readonly returnTypeName: string;
  /** The C parameter type names of the underlying function. */
  readonly paramTypeNames: readonly string[];
  /** Whether the underlying function returns `void`. */
  readonly returnsVoid: boolean;
}

/**
 * The closure lowering.
 *
 * Constructed once per compilation (shared across all module
 * translation units). The lowering accumulates {@link ClosureSite}s
 * and {@link FunctionTrampoline}s as the CStmtLowering walks each
 * function body, then emits all closure artifacts in a single pass
 * at the end of each translation unit.
 */
export class CClosureLowering {
  /** The accumulated closure sites. */
  private readonly sites: ClosureSite[] = [];
  /** The accumulated function trampolines (deduplicated by target name). */
  private readonly trampolines: Map<string, FunctionTrampoline> = new Map();
  /**
   * The module-unique closure index counter. Each closure site (across
   * ALL functions in the translation unit) gets a unique index so the
   * env struct typedef and exec function names don't collide. The
   * per-function CfgBuilder counter is only used to order sites within
   * a function; the MODULE-UNIQUE index is assigned here.
   */
  private closureIndexCounter: number = 0;

  /**
   * Allocate the next module-unique closure index. Called by
   * CStmtLowering BEFORE emitting the env-struct local declaration so
   * the local name and the registered site's index agree.
   *
   * @returns The next module-unique closure index.
   */
  public allocClosureIndex(): number {
    const idx: number = this.closureIndexCounter;
    this.closureIndexCounter += 1;
    return idx;
  }

  /**
   * Register a single closure site for subsequent emission.
   *
   * @param site - The closure site (with its module-unique closureIndex).
   */
  public registerClosure(site: ClosureSite): void {
    this.sites.push(site);
  }

  /**
   * Clear all accumulated closure sites (and trampolines) so the next
   * translation unit starts with an empty closure set
   * (TRANSPILER_REMEDIATION_PLAN.md Issue 6).
   *
   * The {@link CClosureLowering} instance is shared across every module
   * translation unit in a compilation. Without a per-module reset, closure
   * sites registered while lowering module A's function bodies would be
   * emitted into module B's `.c` file via {@link emitAll}, leaking dead
   * foreign closure bodies (e.g. a std `File::open` closure performing
   * POSIX `open` with captured capability flags) into unrelated primary
   * module translation units. Each module must emit only the closures
   * registered while lowering its own function bodies; calling this at
   * the start of every `emitModuleTranslationUnit` guarantees that.
   *
   * The `closureIndexCounter` is intentionally NOT reset so closure
   * env/exec names remain compilation-unique (no cross-module name
   * collisions even though each module's index range starts where the
   * previous one left off).
   */
  public resetForModule(): void {
    this.sites.length = 0;
    this.trampolines.clear();
  }

  /**
   * Register a trampoline for a global `fun` reference (Master Plan
   * §17.7 "Function item types"). Idempotent — registering the same
   * target function multiple times returns the same trampoline name.
   *
   * @param targetFunctionName - The mangled C name of the underlying
   *                              global function.
   * @param returnTypeName    - The C return type name.
   * @param paramTypeNames    - The C parameter type names.
   * @param returnsVoid       - Whether the function returns `void`.
   * @returns The trampoline's mangled C name.
   */
  public registerTrampoline(
    targetFunctionName: string,
    returnTypeName: string,
    paramTypeNames: readonly string[],
    returnsVoid: boolean,
  ): string {
    const existing: FunctionTrampoline | undefined = this.trampolines.get(targetFunctionName);
    if (existing !== undefined) {
      return existing.trampolineName;
    }
    const trampolineName: string = `_tramp_${sanitizeCIdent(targetFunctionName)}`;
    const trampoline: FunctionTrampoline = {
      targetFunctionName,
      trampolineName,
      returnTypeName,
      paramTypeNames,
      returnsVoid,
    };
    this.trampolines.set(targetFunctionName, trampoline);
    return trampolineName;
  }

  /**
   * Emit all accumulated closure artifacts into the given emitter.
   *
   * Emits, for each closure site:
   *
   *  1. The environment struct typedef.
   *  2. The execution function definition.
   *
   * Emits, for each registered trampoline:
   *
   *  1. A static trampoline function with the closure-call signature
   *     that forwards to the underlying global function.
   *
   * The closure TYPE struct is NOT emitted here — `layoutFn` now
   * emits a generic closure struct typedef per `Fn` TypeId.
   *
   * @param emitter - The C emitter to write to.
   */
  public emitAll(emitter: CEmitter): void {
    for (const site of this.sites) {
      this.emitSite(emitter, site);
    }
    for (const trampoline of this.trampolines.values()) {
      this.emitTrampoline(emitter, trampoline);
    }
  }

  /**
   * Emit a single closure site (env struct + exec function).
   */
  private emitSite(emitter: CEmitter, site: ClosureSite): void {
    const envName: string = mangleClosureEnvName(site.closureIndex);
    const callName: string = mangleClosureCallName(site.closureIndex);
    emitter.appendBlank();
    emitter.appendComment(`Closure #${site.closureIndex}`);
    // 1. Environment struct typedef.
    emitter.beginBlock(`typedef struct ${envName}_s`);
    if (site.captures.length === 0) {
      // Empty env struct — C requires at least one member. Use a
      // zero-sized char array (zero-width arrays are a GNU extension;
      // the asterisk prelude defines ASTER_ZST_MEMBER for this).
      emitter.appendLine("char _zst[0];");
    } else {
      for (const cap of site.captures) {
        const capType: string = cap.byReference ? `${cap.cTypeName}*` : cap.cTypeName;
        emitter.appendLine(`${capType} _cap_${sanitizeCIdent(cap.name)};`);
      }
    }
    emitter.endBlockWith(` ${envName};`);
    // 2. Execution function.
    const paramDecls: string[] = [`void* _env`];
    for (let i: number = 0; i < site.paramTypeNames.length; i += 1) {
      paramDecls.push(`${site.paramTypeNames[i]!} _arg${i}`);
    }
    const paramList: string = paramDecls.join(", ");
    emitter.beginBlock(`static ${site.returnTypeName} ${callName}(${paramList})`);
    // Cast the opaque env pointer to the known struct type so the
    // body's `_c->_cap_<name>` accesses resolve at C compile time.
    emitter.appendLine(`${envName}* _c = (${envName}*)_env;`);
    emitter.appendLine("(void)_c;");
    // Emit the body lines.
    for (const line of site.bodyLines) {
      emitter.appendLine(line);
    }
    emitter.endBlock();
  }

  /**
   * Emit a single trampoline function.
   */
  private emitTrampoline(emitter: CEmitter, trampoline: FunctionTrampoline): void {
    emitter.appendBlank();
    emitter.appendComment(`Trampoline for ${trampoline.targetFunctionName}`);
    const paramDecls: string[] = [`void* _env`];
    for (let i: number = 0; i < trampoline.paramTypeNames.length; i += 1) {
      paramDecls.push(`${trampoline.paramTypeNames[i]!} _arg${i}`);
    }
    const paramList: string = paramDecls.join(", ");
    emitter.beginBlock(
      `static ${trampoline.returnTypeName} ${trampoline.trampolineName}(${paramList})`,
    );
    emitter.appendLine("(void)_env;");
    const argList: string = trampoline.paramTypeNames
      .map((_: string, i: number) => `_arg${i}`)
      .join(", ");
    if (trampoline.returnsVoid) {
      emitter.appendLine(`${trampoline.targetFunctionName}(${argList});`);
    } else {
      emitter.appendLine(`return ${trampoline.targetFunctionName}(${argList});`);
    }
    emitter.endBlock();
  }

  /**
   * The total number of closure sites registered.
   */
  public get closureCount(): number {
    return this.sites.length;
  }

  /**
   * The total number of trampolines registered.
   */
  public get trampolineCount(): number {
    return this.trampolines.size;
  }
}

/**
 * Construct the closure-literal C expression for a single closure
 * site, ready to be assigned to the enclosing-function local.
 *
 * Per §17.7, the closure literal constructs the closure struct with
 * the function pointer set to the execution function and the env
 * pointer set to the address of the env-struct local.
 *
 * NOTE: With the post-remediation design, the env struct is emitted
 * as a separate local (declared just before the assignment) and the
 * closure literal's `._env` is `(void*)&_env_<N>`. The CStmtLowering
 * uses this helper when emitting the placeholder Assign site.
 *
 * @param closureIndex - The per-function closure index.
 * @param fnTypeName   - The C type name of the closure's `Fn` typedef.
 * @returns The C expression text for the closure literal.
 */
export function closureLiteralExpr(closureIndex: number, fnTypeName: string): string {
  const callName: string = mangleClosureCallName(closureIndex);
  return `(${fnTypeName}){ ._fn = ${callName}, ._env = (void*)&_closure_${closureIndex}_env_var }`;
}
