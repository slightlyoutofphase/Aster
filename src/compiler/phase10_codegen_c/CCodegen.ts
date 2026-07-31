/**
 * @file CCodegen.ts
 * @module asterc.phase10_codegen_c.ccodegen
 *
 * The Phase 10 C codegen orchestrator (Master Plan §16).
 *
 * The codegen consumes the flattened MIR (post-monomorphization) and
 * produces:
 *
 *  1. `aster_prelude.h` — the master header (forward declarations,
 *     type definitions, panic/unwind runtime).
 *  2. `aster_executor.h` + `aster_atomics.h` — the runtime headers
 *     copied verbatim from `src/libaster/c_runtime/`.
 *  3. `aster_workspace.h` — the shared workspace header containing
 *     ALL typedefs (structs, enums, unions, type aliases) and ALL
 *     function `extern` prototypes declared across the entire
 *     workspace. Every generated `.c` file `#include`s this header
 *     so cross-module references resolve cleanly at C compile time.
 *  4. One or more `<package>_<module>.c` files — one translation unit
 *     per module, containing function implementations, vtables, and
 *     string-literal pools. Functions are emitted as NON-static so
 *     they can be referenced from other translation units.
 *  5. `aster_main_wrapper.c` — the OS `main()` entry point for
 *     executable packages (§17.21).
 *
 * The orchestrator delegates to:
 *
 *  - {@link CTypeLayout} for type → C type name mapping.
 *  - {@link CDeclLowering} for top-level decl → C forward decl.
 *  - {@link CStmtLowering} + {@link CExprLowering} for MIR → C body.
 *  - {@link CVtableBuilder} for vtable emission.
 *  - {@link CPanicUnwind} for cleanup-frame boilerplate.
 *  - {@link CClosureLowering} for closure env structs.
 *  - {@link CAsyncLowering} for async state machines.
 *  - {@link IntrinsicRegistry} for @intrinsic interception.
 *  - {@link CEmitter} for text emission.
 */

import type { TypeId, TypeInterner, TypeRepr } from "../common/Types";
import type { DefId, SymbolEntry, ModuleId } from "../common/Symbol";
import type { DefTable } from "../phase4_resolve/DefTable";
import type { SignatureChecker, Signature } from "../phase5_signature_type/SignatureCheck";
import { signatureHasDeriveRuntimeInfo } from "../phase5_signature_type/SignatureCheck";
import type { BorrowChecker } from "../phase8_borrow/BorrowChecker";
import type { Monomorphizer } from "../phase9_mono/Monomorphizer";
import type { WorkspaceDag, WorkspaceDagPackage } from "../phase1_workspace/PackageLoader";
import type { Workspace, ModuleEntry } from "../driver/Workspace";
import type { ResolvedModule } from "../phase4_resolve/NameBinder";
import type { MirBody, MirFunction } from "../mir/MirNodes";
import type { MetaValue } from "../phase6_meta_ctfe/MetaVm";
import type { ConformDecl, TypeNode, PathType, Path } from "../phase3_parser/AstNodes";
import type { DiagnosticEngine } from "../driver/DiagnosticEngine";
import { makeDiagnostic } from "../driver/DiagnosticEngine";
import { SYNTHETIC_SPAN, span } from "../common/Span";
import { makeModuleId } from "../common/Symbol";
import {
  CEmitter,
  writeEmitter,
  writeCFile,
  standardPreamble,
  outputFilePath,
  type CCodegenOutput,
} from "./CEmitter";
import { CTypeLayout, sanitizeCIdent } from "./CTypeLayout";
import { CExprLowering } from "./CExprLowering";
import { CStmtLowering, type FinalizerMethodMap } from "./CStmtLowering";
import { cleanupMirBody } from "./MirCleanup";
import { CPanicUnwind } from "./CPanicUnwind";
import { CVtableBuilder } from "./CVtableBuilder";
import { CClosureLowering } from "./CClosureLowering";
import { CAsyncLowering } from "./CAsyncLowering";
import { getSharedIntrinsicRegistry } from "./IntrinsicRegistry";
import {
  generatePreludeHeader,
  generateRuntimeC,
  readExecutorHeader,
  readAtomicsHeader,
  generateMainWrapper,
  PRELUDE_HEADER_NAME,
  EXECUTOR_HEADER_NAME,
  ATOMICS_HEADER_NAME,
  RUNTIME_C_NAME,
} from "./RuntimeHeaders";
import {
  mangleName,
  mangleTypeInfoAccessorName,
  mangleVtableTypeName,
  mangleExistentialTypeName,
  mangleResultTypeName,
  mangleVtableInstanceName,
} from "./CMangler";
import { isExternallyDeclaredName } from "./CStdlibNames";

/**
 * The name of the shared workspace header emitted into the output
 * directory. Contains all typedefs + all function `extern` prototypes
 * so cross-module references resolve at C compile time.
 */
export const WORKSPACE_HEADER_NAME: string = "aster_workspace.h";

/**
 * The codegen orchestrator.
 *
 * Constructed once per compilation. The orchestrator holds shared
 * state (the type layout, the intrinsic registry, the vtable builder)
 * and emits all C files for the workspace.
 *
 * The codegen runs in THREE passes:
 *
 *  1. **Typedef pass**: walks every module's `topLevelDefIds` and
 *     forces the {@link CTypeLayout} to compute the typedef text for
 *     each struct/enum/union/opaque type. The typedefs are collected
 *     into a single shared `aster_workspace.h` header.
 *  2. **Prototype pass**: walks every module's function declarations
 *     and emits `extern` prototypes into the same shared header.
 *  3. **Definition pass**: emits one `.c` translation unit per module
 *     with the function bodies (NON-static so they're visible to the
 *     linker), vtables, and string-literal pools.
 */
export class CCodegen {
  /** The type interner. */
  private readonly interner: TypeInterner;
  /** The signature checker. */
  private readonly checker: SignatureChecker;
  /** The DefTable. */
  private readonly defTable: DefTable;
  /** The borrow checker (for MIR access). */
  private readonly borrowChecker: BorrowChecker;
  /** The monomorphizer registry (one per module, indexed by module ID). */
  private readonly monomorphizers: Map<number, Monomorphizer>;
  /** The workspace DAG. */
  private readonly workspaceDag: WorkspaceDag;
  /** The workspace. */
  private readonly workspace: Workspace;
  /** The diagnostic engine. */
  private readonly engine: DiagnosticEngine;
  /** The output directory. */
  private readonly outputDir: string;
  /** The shared type layout computer. */
  private readonly layout: CTypeLayout;
  /** The shared vtable builder. */
  private readonly vtableBuilder: CVtableBuilder;
  /** The shared closure lowering. */
  private readonly closureLowering: CClosureLowering;
  /** The shared async lowering. */
  private readonly asyncLowering: CAsyncLowering;
  /** The resolved modules map (from main.ts). */
  private readonly resolvedModules: Map<number, ResolvedModule>;
  /** The output file paths. */
  private readonly cFiles: string[] = [];
  /** The output header paths. */
  private readonly hFiles: string[] = [];
  /** The set of cTypeNames that have been forward-declared. */
  private readonly forwardDeclared: Set<string> = new Set();
  /** The set of cTypeNames currently being traversed to prevent circular dependency recursion. */
  private readonly visitingTypedefs: Set<string> = new Set();
  /** The total number of typedefs emitted. */
  private typedefCount: number = 0;
  /** The total number of function definitions emitted. */
  private functionCount: number = 0;
  /** The total number of string literals emitted. */
  private stringLiteralCount: number = 0;
  /** The total number of vtables emitted. */
  private vtableCount: number = 0;
  /** The total number of trampolines emitted. */
  private trampolineCount: number = 0;
  /** The cleanup-label counter (for unique labels across functions). */
  private cleanupCounter: number = 0;
  /**
   * Map from any DefId to its enclosing module's namespace path.
   *
   * Built once at construction time by walking every ResolvedModule's
   * `topLevelDefIds`. Used by the expression lowering and the vtable
   * builder to recover the canonical module namespace for a callee's
   * DefId (so the mangled C name matches the prototype emission in
   * `aster_workspace.h`).
   */
  private readonly defIdToNamespace: Map<number, string> = new Map();
  /**
   * Nominal type DefId → mangled `Finalizer::finalize` C symbol.
   * Built once at construction from every module's conformance tables
   * (Master Plan §17.9).
   */
  private readonly finalizerMethods: FinalizerMethodMap;
  /**
   * Map from each top-level `const`/`static` DefId to its CTFE-resolved
   * initializer value. Populated by the driver (main.ts) by calling
   * `CtfeInterpreter.evalConstInitializer` for every const/static in
   * the workspace. Used by {@link emitModuleConstStaticDefinitions} to
   * emit the actual compile-time-resolved value as the C initializer
   * (instead of the fallback `{0}` zero-initializer).
   */
  private readonly constValues: Map<number, MetaValue>;

  /**
   * Construct a codegen orchestrator.
   *
   * @param interner       - The type interner.
   * @param checker        - The signature checker.
   * @param defTable       - The DefTable.
   * @param borrowChecker  - The borrow checker.
   * @param monomorphizers - The per-module monomorphizer registry.
   * @param workspaceDag   - The workspace DAG.
   * @param workspace      - The workspace.
   * @param engine         - The diagnostic engine.
   * @param outputDir      - The output directory.
   * @param resolvedModules - The per-moduleId resolved module map.
   */
  public constructor(
    interner: TypeInterner,
    checker: SignatureChecker,
    defTable: DefTable,
    borrowChecker: BorrowChecker,
    monomorphizers: Map<number, Monomorphizer>,
    workspaceDag: WorkspaceDag,
    workspace: Workspace,
    engine: DiagnosticEngine,
    outputDir: string,
    resolvedModules: Map<number, ResolvedModule>,
    constValues: Map<number, MetaValue>,
  ) {
    this.interner = interner;
    this.checker = checker;
    this.defTable = defTable;
    this.borrowChecker = borrowChecker;
    this.monomorphizers = monomorphizers;
    void this.monomorphizers; // Reserved for future use: emit monomorphized MIR for generic call sites.
    this.workspaceDag = workspaceDag;
    this.workspace = workspace;
    this.engine = engine;
    this.outputDir = outputDir;
    this.resolvedModules = resolvedModules;
    this.constValues = constValues;
    this.buildDefIdNamespaceIndex();
    this.layout = new CTypeLayout(interner, checker, defTable, constValues);
    this.finalizerMethods = this.buildFinalizerMethodMap();
    const combinedExtendInstanceMethods: Map<string, DefId> = new Map();
    for (const resolved of resolvedModules.values()) {
      for (const [key, defId] of resolved.extendInstanceMethods) {
        combinedExtendInstanceMethods.set(key, defId);
      }
    }
    this.vtableBuilder = new CVtableBuilder(
      defTable,
      checker,
      (id: DefId) => this.namespaceOf(id),
      this.layout,
      (id, ns, name) => this.mangleFunctionName(id, ns, name),
      combinedExtendInstanceMethods,
    );
    this.closureLowering = new CClosureLowering();
    this.asyncLowering = new CAsyncLowering();
    void getSharedIntrinsicRegistry();
  }

  /**
   * Build the nominal-type → mangled-`Finalizer::finalize` map from
   * every resolved module's conformance tables (Master Plan §17.9).
   *
   * Only methods whose `conformanceMethodToInterface` qualifier is
   * `"Finalizer"` are recorded — an inherent method named `finalize`
   * that is not part of a Finalizer conformance is skipped.
   *
   * @returns The immutable finalizer method map.
   */
  private buildFinalizerMethodMap(): FinalizerMethodMap {
    const map: Map<DefId, string> = new Map();
    for (const resolved of this.resolvedModules.values()) {
      for (const [key, methodDefId] of resolved.extendInstanceMethods) {
        if (!key.endsWith("::finalize")) {
          continue;
        }
        const ifaceQual: string | undefined =
          resolved.conformanceMethodToInterface.get(methodDefId);
        // Accept Finalizer conformances. If the interface qualifier was
        // not recorded, still accept keys ending in `::finalize` when
        // the mangled name will include the Finalizer qualifier via
        // mangleFunctionName (which re-reads conformanceMethodToInterface).
        if (ifaceQual !== undefined && ifaceQual !== "Finalizer") {
          continue;
        }
        const typeDefIdStr: string = key.slice(0, key.length - "::finalize".length);
        const typeDefIdNum: number = Number(typeDefIdStr);
        if (!Number.isFinite(typeDefIdNum)) {
          continue;
        }
        const typeDefId: DefId = typeDefIdNum as DefId;
        const modulePath: string = this.namespaceOf(methodDefId) ?? resolved.namespace;
        const mangled: string = this.mangleFunctionName(methodDefId, modulePath, "finalize");
        // Only record symbols that are clearly Finalizer methods.
        if (ifaceQual === "Finalizer" || mangled.includes("__Finalizer")) {
          map.set(typeDefId, mangled);
        }
      }
    }
    return map;
  }

  /**
   * Build the `defIdToNamespace` index by walking every resolved
   * module's `topLevelDefIds`.
   *
   * Each top-level DefId is mapped to its module's `namespace` path
   * (e.g. `"core.meta.ast"`). This is the canonical module path used
   * by `mangleName` for prototype emission in `aster_workspace.h`, so
   * the call-site emission in {@link CExprLowering.lowerCall} must use
   * the same path to produce a matching mangled name.
   */
  private buildDefIdNamespaceIndex(): void {
    for (const resolved of this.resolvedModules.values()) {
      for (const defId of resolved.topLevelDefIds) {
        this.defIdToNamespace.set(defId, resolved.namespace);
      }
    }
  }

  /**
   * Look up the canonical module namespace for a given DefId.
   *
   * @param defId - The DefId (any top-level entity: function, struct,
   *                enum, union, interface, etc.).
   * @returns The module namespace path, or `undefined` if the DefId is
   *          not registered in any resolved module.
   */
  public namespaceOf(defId: DefId): string | undefined {
    return this.defIdToNamespace.get(defId);
  }

  /**
   * Mangle a function's C symbol name, qualifying it with the type
   * name when the function is an `extend`-block method (either a
   * static method or an instance method).
   *
   * Top-level functions are mangled as `_aster_<module>__<name>` (per
   * {@link mangleName}). Extend-block methods (e.g.
   * `extend FormatOptions { fun default() }` or
   * `extend DummyHeader { fun is_corrupt(self) }`) are mangled as
   * `_aster_<module>__<TypeName>__<method>` so that multiple types
   * each defining a method of the same name (e.g.
   * `extend Field { fun name(self) }` and
   * `extend TypeNode { fun name(self) }`) produce distinct C symbols.
   *
   * @param defId      - The function's DefId.
   * @param modulePath - The module's namespace path.
   * @param itemName   - The function's source-level name.
   * @returns The mangled C identifier.
   */
  public mangleFunctionName(defId: DefId, modulePath: string, itemName: string): string {
    // Issue 13: For conformance methods, mangle with BOTH the target
    // type name AND the interface qualifier (e.g.
    // `_aster_std__Stdout__write__Writer`,
    // `_aster_core__Text__at__Subscript_Range`) to avoid C symbol
    // collisions when a type conforms to multiple interfaces with
    // same-named methods. The interface qualifier includes generic args
    // (e.g. "Subscript_Range" vs "Subscript_RangeInclusive").
    for (const [, resolved] of this.resolvedModules) {
      const interfaceQualifier: string | undefined =
        resolved.conformanceMethodToInterface.get(defId);
      if (interfaceQualifier !== undefined) {
        const typeDefId: DefId | undefined = resolved.extendInstanceMethodToType.get(defId);
        const typeEntry: SymbolEntry | undefined =
          typeDefId !== undefined ? this.defTable.lookup(typeDefId) : undefined;
        const typeName: string = typeEntry !== undefined ? typeEntry.name : "Type";
        const qualifiedItemName: string = `${typeName}__${itemName}__${interfaceQualifier}`;
        return mangleName({
          modulePath,
          itemName: qualifiedItemName,
          typeArgFingerprints: [],
          witnessShort: null,
        });
      }
    }
    // Look up the extend-block method's target type DefId. Both
    // static methods (`extendMethodToType`) and instance methods
    // (`extendInstanceMethodToType`) are checked. The reverse maps
    // are stored on the ResolvedModule; we search every module's
    // maps (the DefId is globally unique, so at most one module
    // will have an entry for each).
    for (const [, resolved] of this.resolvedModules) {
      const staticTypeDefId: DefId | undefined = resolved.extendMethodToType.get(defId);
      const instanceTypeDefId: DefId | undefined = resolved.extendInstanceMethodToType.get(defId);
      const typeDefId: DefId | undefined = instanceTypeDefId ?? staticTypeDefId;
      if (typeDefId !== undefined) {
        const typeEntry: SymbolEntry | undefined = this.defTable.lookup(typeDefId);
        if (typeEntry !== undefined) {
          const qualifiedItemName: string = `${typeEntry.name}__${itemName}`;
          return mangleName({
            modulePath,
            itemName: qualifiedItemName,
            typeArgFingerprints: [],
            witnessShort: null,
          });
        }
      }
    }
    return mangleName({
      modulePath,
      itemName,
      typeArgFingerprints: [],
      witnessShort: null,
    });
  }

  /**
   * Run the full C codegen pipeline.
   *
   * Emits all C files for the workspace and returns the summary
   * statistics.
   *
   * @returns The codegen output summary.
   */
  public run(): CCodegenOutput {
    this.emitRuntimeHeaders();
    this.emitRuntimeDefinitionsC();
    this.collectVtableConformances();
    this.emitSharedWorkspaceHeader();
    for (const pkg of this.workspaceDag.packages) {
      for (const moduleId of pkg.moduleIds) {
        this.emitModuleTranslationUnit(moduleId, pkg);
      }
    }
    this.emitMainWrapperIfExecutable();
    return {
      cFiles: this.cFiles,
      hFiles: this.hFiles,
      typedefCount: this.typedefCount,
      functionCount: this.functionCount,
      stringLiteralCount: this.stringLiteralCount,
      vtableCount: this.vtableCount,
      trampolineCount: this.trampolineCount,
    };
  }

  /**
   * Emit the runtime headers into the output directory.
   */
  private emitRuntimeHeaders(): void {
    const preludePath: string = outputFilePath(this.outputDir, PRELUDE_HEADER_NAME);
    writeCFile(preludePath, generatePreludeHeader());
    this.hFiles.push(preludePath);
    const executorPath: string = outputFilePath(this.outputDir, EXECUTOR_HEADER_NAME);
    writeCFile(executorPath, readExecutorHeader());
    this.hFiles.push(executorPath);
    const atomicsPath: string = outputFilePath(this.outputDir, ATOMICS_HEADER_NAME);
    writeCFile(atomicsPath, readAtomicsHeader());
    this.hFiles.push(atomicsPath);
  }

  /**
   * Emit the `aster_runtime.c` translation unit that DEFINES the three
   * thread-local panic/unwind globals declared `extern` in
   * `aster_prelude.h`.
   *
   * Per Master Plan §17.9, every TU that includes `aster_prelude.h`
   * sees the `extern` declarations; exactly one TU must provide the
   * definitions or the linker will report them as undefined. This
   * method emits that TU exactly once per build, regardless of whether
   * the root package is an executable or a library.
   */
  private emitRuntimeDefinitionsC(): void {
    const runtimeCPath: string = outputFilePath(this.outputDir, RUNTIME_C_NAME);
    writeCFile(runtimeCPath, generateRuntimeC());
    this.cFiles.push(runtimeCPath);
  }

  /**
   * Walk the workspace's `conform` declarations and register each one
   * with the shared {@link CVtableBuilder}.
   *
   * Per Master Plan §17.8, each `conform T to I` block emits a static
   * vtable instance + trampoline functions per interface method. The
   * vtable builder accumulates these and emits them at the end of
   * each module's translation unit.
   */
  private collectVtableConformances(): void {
    for (const resolvedModule of this.resolvedModules.values()) {
      for (const rawMod of resolvedModule.rawModules) {
        for (const decl of rawMod.decls) {
          if (decl.kind === "Conform") {
            const conformDecl: ConformDecl = decl;
            const targetDefId: DefId | undefined = this.resolveTypePathDefId(
              conformDecl.targetType,
              resolvedModule,
            );
            const ifaceDefId: DefId | undefined = this.resolveTypePathDefId(
              conformDecl.ifaceType,
              resolvedModule,
            );
            if (targetDefId !== undefined && ifaceDefId !== undefined) {
              this.vtableBuilder.registerConformance(targetDefId, ifaceDefId);
            }
          }
        }
      }
    }
  }

  /**
   * Resolve a `TypeNode` path to its DefId using the module's scope.
   *
   * @param node        - The TypeNode (must be a Path).
   * @param resolved    - The resolved module (for scope lookup).
   * @returns The DefId, or `undefined` if not resolvable.
   */
  private resolveTypePathDefId(node: TypeNode, resolved: ResolvedModule): DefId | undefined {
    if (node.kind !== "Path") {
      const notPath: DefId | undefined = undefined;
      return notPath;
    }
    const pathNode: PathType = node;
    const path: Path = pathNode.path;
    if (path.segments.length === 0) {
      const emptyPath: DefId | undefined = undefined;
      return emptyPath;
    }
    const lastSeg: string = path.segments[path.segments.length - 1]!.name;
    const typeBinding = resolved.moduleScope.lookupLocal("type", lastSeg);
    if (typeBinding !== null) {
      return typeBinding.defId;
    }
    const valueBinding = resolved.moduleScope.lookupLocal("value", lastSeg);
    if (valueBinding !== null) {
      return valueBinding.defId;
    }
    const notFound: DefId | undefined = undefined;
    return notFound;
  }

  /**
   * Emit the shared `aster_workspace.h` header.
   *
   * This header is `#include`d by every generated `.c` file. It
   * contains:
   *
   *  1. All struct/enum/union/opaque typedefs (computed by walking
   *     every module's `topLevelDefIds` and forcing the CTypeLayout
   *     to materialize the typedef text).
   *  2. All function `extern` prototypes (so cross-module calls
   *     resolve at C compile time without "implicit declaration"
   *     warnings).
   *  3. All `extern` declarations for `extern "C"` FFI items.
   *  4. All `static const` declarations for top-level `const`s.
   *  5. All `static` declarations for top-level `static`s.
   *
   * Without this shared header, each `.c` file would only have
   * prototypes for its own module's functions, producing implicit-
   * declaration warnings whenever a function in module A calls a
   * function in module B.
   */
  private emitSharedWorkspaceHeader(): void {
    const emitter: CEmitter = new CEmitter();
    emitter.appendBlockComment(
      `aster_workspace.h — shared workspace header.\n` +
        `Generated by the asterc compiler. Do not edit by hand.\n\n` +
        `Contains all typedefs and function extern prototypes for\n` +
        `every module in the workspace. Included by every generated\n` +
        `.c file so cross-module references resolve cleanly.`,
    );
    emitter.appendBlank();
    emitter.appendDirective("ifndef ASTER_WORKSPACE_H");
    emitter.appendDirective("define ASTER_WORKSPACE_H");
    emitter.appendBlank();
    emitter.appendDirective(`include "${PRELUDE_HEADER_NAME}"`);
    emitter.appendBlank();
    // Pass 0: emit forward declarations for ALL struct/enum/union/opaque
    // types so cyclic references between types (e.g. Fn typedefs that
    // reference structs that have Fn-typed fields) resolve cleanly.
    emitter.appendComment("=== Forward declarations (all aggregate types) ===");
    for (const resolvedModule of this.resolvedModules.values()) {
      this.emitModuleForwardDecls(emitter, resolvedModule);
    }
    emitter.appendBlank();
    // Pass 0.5: emit all interface vtable typedefs so any code that
    // uses existential fat pointers (`any Interface`) can resolve the
    // vtable struct type at C compile time. This MUST run BEFORE Pass 1
    // (module typedefs) because the existential typedefs emitted in
    // Pass 1 reference the vtable typedef by name; emitting the vtable
    // typedefs after the existential typedefs would cause the C
    // compiler to report "unknown type name" for the vtable struct.
    emitter.appendComment("=== Interface vtable typedefs ===");
    this.emitInterfaceVtableTypedefs(emitter);
    emitter.appendBlank();
    // Pass 1: emit all struct/enum/union/opaque typedefs.
    emitter.appendComment("=== Type definitions (structs, enums, unions, opaque types) ===");
    for (const resolvedModule of this.resolvedModules.values()) {
      this.emitModuleTypedefs(emitter, resolvedModule);
    }
    emitter.appendBlank();
    // Pass 2: emit all function extern prototypes.
    emitter.appendComment("=== Function prototypes (all modules) ===");
    for (const resolvedModule of this.resolvedModules.values()) {
      this.emitModuleFunctionPrototypes(emitter, resolvedModule);
    }
    emitter.appendBlank();
    // Pass 3: emit all top-level const/static declarations.
    emitter.appendComment("=== Top-level const and static declarations ===");
    for (const resolvedModule of this.resolvedModules.values()) {
      this.emitModuleConstStaticDecls(emitter, resolvedModule);
    }
    emitter.appendBlank();
    // Pass 4: emit all extern FFI prototypes.
    emitter.appendComment('=== extern "C" FFI prototypes ===');
    for (const resolvedModule of this.resolvedModules.values()) {
      this.emitModuleExternDecls(emitter, resolvedModule);
    }
    emitter.appendBlank();
    // Pass 5: emit forward prototypes for every synthesized `TypeInfo`
    // accessor function (Spec §17.3). The accessor function definitions
    // are emitted into each type's defining translation unit by
    // `emitModuleTypeInfoVtables`; cross-module callers need an `extern`
    // prototype in the shared workspace header so the C compiler can
    // type-check the call site before the definition is visible.
    emitter.appendComment("=== @derive(RuntimeInfo) TypeInfo accessor prototypes (Spec §17.3) ===");
    for (const resolvedModule of this.resolvedModules.values()) {
      this.emitModuleTypeInfoPrototypes(emitter, resolvedModule);
    }
    emitter.appendBlank();
    // Pass 6: extern declarations for every conformance vtable instance
    // (Master Plan §17.8). Definitions live in one TU with external
    // linkage; coercion sites in other TUs need these declarations to
    // take `&_Concrete_module__Interface_vtable`.
    emitter.appendComment("=== Interface conformance vtable instances (Master Plan §17.8) ===");
    for (const pair of this.vtableBuilder.registeredPairs) {
      const concreteEntry: SymbolEntry | undefined = this.defTable.lookup(pair.concreteDefId);
      const ifaceEntry: SymbolEntry | undefined = this.defTable.lookup(pair.interfaceDefId);
      if (concreteEntry === undefined || ifaceEntry === undefined) {
        continue;
      }
      const ifaceModulePath: string = this.namespaceOf(pair.interfaceDefId) ?? ifaceEntry.name;
      const vtableTypeName: string = mangleVtableTypeName(ifaceModulePath, ifaceEntry.name);
      const vtableInstance: string = mangleVtableInstanceName(
        sanitizeCIdent(concreteEntry.name),
        sanitizeCIdent(ifaceEntry.name),
        ifaceModulePath,
      );
      emitter.appendLine(`extern const ${vtableTypeName} ${vtableInstance};`);
    }
    emitter.appendBlank();
    emitter.appendDirective("endif /* ASTER_WORKSPACE_H */");
    const path: string = outputFilePath(this.outputDir, WORKSPACE_HEADER_NAME);
    writeEmitter(path, emitter);
    this.hFiles.push(path);
  }

  /**
   * Emit forward declarations for all struct/enum/union/opaque types
   * in a single module.
   *
   * Forward declarations are incomplete struct types:
   *
   * ```c
   * typedef struct _aster_core__Foo_t_s _aster_core__Foo_t;
   * ```
   *
   * These allow cyclic references between types (e.g. a Fn typedef
   * that takes a `Waker*` parameter, where `Waker` itself has a
   * Fn-typed field that returns `Waker`) to resolve cleanly at C
   * compile time. The complete struct definitions are emitted in
   * Pass 1 by {@link emitModuleTypedefs}.
   */
  private emitModuleForwardDecls(emitter: CEmitter, resolved: ResolvedModule): void {
    for (const defId of resolved.topLevelDefIds) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined) {
        continue;
      }
      if (entry.kind === "interface") {
        const anyTypeId = this.interner.intern({
          kind: "Any",
          interfaces: [{ defId, args: [] }],
          assocBounds: [],
        });
        const record = this.layout.layoutOf(anyTypeId);
        if (record.requiresTypedef && record.typedefText !== null) {
          const cTypeName = record.cTypeName;
          if (!this.forwardDeclared.has(cTypeName)) {
            this.forwardDeclared.add(cTypeName);
            emitter.appendLine(`typedef struct ${cTypeName}_s ${cTypeName};`);
          }
        }
        continue;
      }
      if (
        entry.kind !== "struct" &&
        entry.kind !== "enum" &&
        entry.kind !== "union" &&
        entry.kind !== "opaqueType" &&
        entry.kind !== "typeAlias"
      ) {
        continue;
      }
      const sig: Signature = this.checker.signatureOf(defId);
      const typeId = this.interner.intern(sig.selfType);
      // Only forward-declare aggregate types (struct/enum/union/opaque).
      // Type aliases that resolve to primitives or functions do not
      // need forward declarations.
      const record = this.layout.layoutOf(typeId);
      if (record.requiresTypedef && record.typedefText !== null) {
        const cTypeName: string = record.cTypeName;
        // Skip if already forward-declared (deduplicate by cTypeName).
        if (this.forwardDeclared.has(cTypeName)) {
          continue;
        }
        this.forwardDeclared.add(cTypeName);
        // Only forward-declare if the typedef text starts with
        // `typedef struct` or `typedef union` (skip Fn typedefs, etc).
        // Unions MUST be forward-declared with the `union` tag kind,
        // because the actual definition uses `typedef union ${cTypeName}_s {...} ${cTypeName};`
        // (a tagged union). Emitting `typedef struct` for a union would
        // create a conflicting tag-typedef at the C level.
        if (record.typedefText.startsWith("typedef union")) {
          emitter.appendLine(`typedef union ${cTypeName}_s ${cTypeName};`);
        } else if (record.typedefText.startsWith("typedef struct")) {
          emitter.appendLine(`typedef struct ${cTypeName}_s ${cTypeName};`);
        }
      }
    }
  }

  /**
   * Emit all struct/enum/union/opaque typedefs for a single module
   * into the shared workspace header.
   *
   * Walks the module's `topLevelDefIds` and forces the CTypeLayout to
   * compute the typedef text for each type declaration.
   */
  private emitModuleTypedefs(emitter: CEmitter, resolved: ResolvedModule): void {
    for (const defId of resolved.topLevelDefIds) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined) {
        continue;
      }
      if (
        entry.kind !== "struct" &&
        entry.kind !== "enum" &&
        entry.kind !== "union" &&
        entry.kind !== "opaqueType" &&
        entry.kind !== "typeAlias"
      ) {
        continue;
      }
      const sig: Signature = this.checker.signatureOf(defId);
      const typeId = this.interner.intern(sig.selfType);
      // Recursively emit typedefs for all field types (which may
      // include Fn types, MutBypass[T] types, tuples, etc. that don't
      // appear as top-level decls but are referenced by struct fields).
      for (const field of sig.fields) {
        this.emitDependentTypedefs(emitter, this.interner.intern(field.ty));
      }
      // Now emit the struct/enum/union's own typedef.
      const record = this.layout.layoutOf(typeId);
      if (this.layout.isEmitted(record.cTypeName)) {
        continue;
      }
      this.layout.markEmitted(record.cTypeName);
      if (record.typedefText !== null) {
        emitter.appendComment(`TypeDef: ${entry.name} (DefId ${defId})`);
        for (const line of record.typedefText.split("\n")) {
          emitter.appendRaw(line);
        }
        emitter.appendBlank();
        this.typedefCount += 1;
      }
    }
    // Also walk function signatures for Fn-typed parameters and
    // return types (these may carry Fn typedefs that need emission).
    for (const defId of resolved.topLevelDefIds) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined || entry.kind !== "function") {
        continue;
      }
      const sig: Signature = this.checker.signatureOf(defId);
      if (sig.returnType !== null) {
        this.emitDependentTypedefs(emitter, this.interner.intern(sig.returnType));
      }
      for (const param of sig.params) {
        this.emitDependentTypedefs(emitter, this.interner.intern(param.ty));
      }
      if (sig.raises.length > 0) {
        const okTid = this.interner.intern(sig.returnType ?? { kind: "Void" });
        const errTid = this.interner.intern(sig.raises[0]!);
        this.emitDependentTypedefs(emitter, okTid);
        this.emitDependentTypedefs(emitter, errTid);
        const resultRecord = this.layout.registerResultType(okTid, errTid);
        if (!this.layout.isEmitted(resultRecord.cTypeName)) {
          this.layout.markEmitted(resultRecord.cTypeName);
          emitter.appendComment(`Result struct for raises function: ${entry.name}`);
          for (const line of resultRecord.typedefText!.split("\n")) {
            emitter.appendRaw(line);
          }
          emitter.appendBlank();
          this.typedefCount += 1;
        }
      }
    }
    // Finally, walk every function's MIR body and emit typedefs for
    // any composite types that appear only as local variable types.
    //
    // This is necessary because the typedef-emission passes above only
    // walk struct fields and function signatures — they don't see types
    // that are introduced inside function bodies (e.g. a local variable
    // of type `MutBypass[Task[T]]` inside `unsafe_detach[T]`). Without
    // this pass, those types' typedefs would never be emitted, causing
    // `unknown type name` errors at C compile time.
    //
    // We walk both the generic MIR (for never-monormorphized generic
    // functions like `unsafe_detach`, which are still emitted as
    // generic definitions) and the monomorphized MIR (for instantiated
    // generic functions). The `isEmitted` deduplication in
    // `emitDependentTypedefs` ensures each typedef is written only once.
    for (const defId of resolved.topLevelDefIds) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined || entry.kind !== "function") {
        continue;
      }
      const mirResult = this.borrowChecker.mirOf(defId);
      const mirFunc: MirFunction | null = mirResult.mir;
      if (mirFunc === null || mirFunc.body === null) {
        continue;
      }
      for (const local of mirFunc.body.locals) {
        this.emitDependentTypedefs(emitter, local.type);
      }
      // Also walk every instruction's rvalue and operand types, since
      // some instructions introduce intermediate types (e.g. Cast,
      // Aggregate) that may not appear as local types but still need
      // typedefs to be emitted.
      for (const block of mirFunc.body.blocks) {
        for (const instr of block.instructions) {
          this.emitInstrDependentTypedefs(emitter, instr);
        }
      }
    }
  }

  /**
   * Walk a single MIR instruction and emit any dependent typedefs its
   * rvalue references.
   *
   * This complements {@link emitDependentTypedefs} for local types by
   * covering intermediate types that appear in `Assign` rvalues (e.g.
   * the target type of a `Cast`, the element type of an `Aggregate`,
   * the result type of a `BinOp`) but may not be declared as locals.
   *
   * Only `Assign` instructions carry an rvalue; other instruction kinds
   * (`Borrow`, `Move`, `Copy`, `Call`, `Goto`, `Branch`, `Return`,
   * `Drop`, `Suspend`) reference places whose types are already covered
   * by the local-declaration pass above.
   *
   * @param emitter - The C emitter to write typedefs to.
   * @param instr   - The MIR instruction to scan.
   */
  private emitInstrDependentTypedefs(
    emitter: CEmitter,
    instr: import("../mir/MirNodes").MirInstr,
  ): void {
    if (instr.kind !== "Assign") {
      return;
    }
    const rv: import("../mir/MirNodes").Rvalue = instr.rvalue;
    switch (rv.kind) {
      case "BinOp":
        this.emitDependentTypedefs(emitter, rv.type);
        break;
      case "UnaryOp":
        this.emitDependentTypedefs(emitter, rv.type);
        break;
      case "Cast":
        this.emitDependentTypedefs(emitter, rv.type);
        break;
      case "Aggregate":
        this.emitDependentTypedefs(emitter, rv.ty);
        break;
      case "Repeat":
        this.emitDependentTypedefs(emitter, rv.type);
        break;
      case "Null":
        this.emitDependentTypedefs(emitter, rv.type);
        break;
      case "Use":
      case "Ref":
      case "Ptr":
      case "Len":
      case "Discriminant":
        // These rvalue kinds don't introduce a new type beyond what
        // their operands/places already reference.
        break;
      default:
        // Exhaustive fallback: no typedef emission needed.
        break;
    }
  }

  /**
   * Recursively emit typedefs for a single TypeId and all of its
   * structural dependencies (field types, inner types, etc.).
   *
   * Used by {@link emitModuleTypedefs} to ensure that all typedefs
   * required by a struct's fields are emitted into the shared
   * workspace header BEFORE the struct's own typedef is emitted.
   *
   * @param emitter - The C emitter to write to.
   * @param typeId  - The TypeId whose typedefs should be emitted.
   */
  private emitDependentTypedefs(emitter: CEmitter, typeId: import("../common/Types").TypeId): void {
    const record = this.layout.layoutOf(typeId);
    if (this.layout.isEmitted(record.cTypeName) || this.visitingTypedefs.has(record.cTypeName)) {
      return;
    }
    this.visitingTypedefs.add(record.cTypeName);
    try {
      // For composite types, recursively emit the inner types first.
      // This ensures dependencies are declared before the dependent type.
      const repr: import("../common/Types").TypeRepr = record.repr;
      switch (repr.kind) {
        case "MutBypass":
        case "Maybe":
        case "Task":
          // These have a single inner TypeId that must be emitted first.
          // The inner TypeId is recovered by re-interning the inner TypeRepr.
          this.emitDependentTypedefs(
            emitter,
            this.interner.intern(this.interner.resolve(this.innerTypeIdOf(repr))),
          );
          break;
        case "Span":
          this.emitDependentTypedefs(
            emitter,
            this.interner.intern(this.interner.resolve(repr.elem)),
          );
          break;
        case "Array":
          this.emitDependentTypedefs(
            emitter,
            this.interner.intern(this.interner.resolve(repr.elem)),
          );
          break;
        case "Ref":
          this.emitDependentTypedefs(
            emitter,
            this.interner.intern(this.interner.resolve(repr.inner)),
          );
          break;
        case "Ptr":
          this.emitDependentTypedefs(
            emitter,
            this.interner.intern(this.interner.resolve(repr.inner)),
          );
          break;
        case "Tuple":
          for (const elem of repr.elems) {
            this.emitDependentTypedefs(emitter, elem);
          }
          break;
        case "Fn":
          for (const p of repr.params) {
            this.emitDependentTypedefs(emitter, p);
          }
          this.emitDependentTypedefs(emitter, repr.ret);
          for (const r of repr.raises) {
            this.emitDependentTypedefs(emitter, r);
          }
          break;
        case "Sum":
          for (const a of repr.arms) {
            this.emitDependentTypedefs(emitter, a);
          }
          break;
        case "Struct":
        case "Enum":
        case "EnumVariant":
        case "Union":
        case "Opaque": {
          // For generic user-defined aggregate types, recursively emit
          // the generic arg types first. EnumVariant shares its parent
          // enum's layout (per Spec §8.5 line 697, isolated variants
          // are always injected into the parent enum at the first
          // binding boundary), so the same dependency-walk applies.
          for (const arg of repr.args) {
            this.emitDependentTypedefs(emitter, arg);
          }
          if (repr.kind === "Struct" || repr.kind === "Union") {
            const sig: Signature = this.checker.signatureOf(repr.defId);
            for (const field of sig.fields) {
              this.emitDependentTypedefs(emitter, this.interner.intern(field.ty));
            }
          }
          break;
        }
        case "StructRecord":
          for (const fieldTypeId of repr.fields.values()) {
            this.emitDependentTypedefs(emitter, fieldTypeId);
          }
          break;
        case "Any":
          // Existential types don't have inner typedefs to emit.
          break;
        case "Primitive":
        case "Never":
        case "Void":
        case "Error":
        case "TypeVar":
          // No recursive dependencies.
          break;
      }
      if (record.typedefText === null) {
        // When `requiresTypedef === false`, the cTypeName is either a
        // primitive (e.g. `int32_t`, defined by system headers), a
        // pointer (e.g. `T*`, no typedef needed), or a forward-
        // declaration placeholder returned by `CTypeLayout.layoutOpaque`
        // when an `Opaque<X>` placeholder refers to a struct/enum/union
        // mid-layout at this very moment. In the last case, calling
        // `markEmitted(cTypeName)` here would prevent the full struct
        // typedef from being emitted afterward by the outer
        // `emitModuleTypedefs` pass. Skip the mark so the full typedef
        // can still be emitted.
        if (record.requiresTypedef) {
          this.layout.markEmitted(record.cTypeName);
        }
        return;
      }
      if (!record.requiresTypedef) {
        // Same rationale as above: a record that has a typedefText but
        // `requiresTypedef === false` should NOT be emitted (and should
        // NOT mark its cTypeName as emitted). This branch is not reached
        // by any code path in the present implementation, but is guarded
        // here for defensive symmetry with the `typedefText === null`
        // branch.
        return;
      }
      this.layout.markEmitted(record.cTypeName);
      emitter.appendComment(`Dependent typedef: ${record.cTypeName}`);
      for (const line of record.typedefText.split("\n")) {
        emitter.appendRaw(line);
      }
      emitter.appendBlank();
      this.typedefCount += 1;
    } finally {
      this.visitingTypedefs.delete(record.cTypeName);
    }
  }

  /**
   * Extract the inner TypeId from a single-inner TypeRepr variant.
   *
   * @param repr - The TypeRepr (must be MutBypass, Maybe, or Task).
   * @returns The inner TypeId.
   */
  private innerTypeIdOf(
    repr: import("../common/Types").TypeRepr,
  ): import("../common/Types").TypeId {
    if (repr.kind === "MutBypass" || repr.kind === "Maybe") {
      return repr.inner;
    }
    if (repr.kind === "Task") {
      return repr.result;
    }
    // Unreachable for other kinds; return a sentinel.
    return this.interner.intern({ kind: "Error" });
  }

  /**
   * Emit all function `extern` prototypes for a single module into
   * the shared workspace header.
   *
   * Functions are declared `extern` (NOT static) so they can be
   * referenced from any translation unit that includes this header.
   */
  private emitModuleFunctionPrototypes(emitter: CEmitter, resolved: ResolvedModule): void {
    for (const defId of resolved.topLevelDefIds) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined) {
        continue;
      }
      if (entry.kind !== "function") {
        continue;
      }
      const sig: Signature = this.checker.signatureOf(defId);
      const mangledName: string =
        entry.kind === "function"
          ? this.mangleFunctionName(defId, resolved.namespace, entry.name)
          : mangleName({
              modulePath: resolved.namespace,
              itemName: entry.name,
              typeArgFingerprints: [],
              witnessShort: null,
            });
      let returnType: string;
      if (sig.raises.length > 0) {
        const okTid = this.interner.intern(sig.returnType ?? { kind: "Void" });
        const errTid = this.interner.intern(sig.raises[0]!);
        const resultRecord = this.layout.registerResultType(okTid, errTid);
        returnType = resultRecord.cTypeName;
      } else {
        returnType = this.returnTypeNameOf(sig.returnType);
      }
      const paramTypes: string[] = sig.params.map((p) => this.typeNameOf(p.ty));
      const paramList: string = paramTypes.length > 0 ? paramTypes.join(", ") : "void";
      emitter.appendLine(`extern ${returnType} ${mangledName}(${paramList});`);
    }
  }

  /**
   * Emit all top-level `const` and `static` declarations for a
   * single module into the shared workspace header.
   */
  private emitModuleConstStaticDecls(emitter: CEmitter, resolved: ResolvedModule): void {
    for (const defId of resolved.topLevelDefIds) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined) {
        continue;
      }
      if (entry.kind !== "constant" && entry.kind !== "static") {
        continue;
      }
      const sig: Signature = this.checker.signatureOf(defId);
      const cTypeName: string = this.typeNameOf(sig.selfType);
      const mangledName: string = mangleName({
        modulePath: resolved.namespace,
        itemName: entry.name,
        typeArgFingerprints: [],
        witnessShort: null,
      });
      if (entry.kind === "constant") {
        emitter.appendLine(`extern const ${cTypeName} ${mangledName};`);
      } else {
        emitter.appendLine(`extern ${cTypeName} ${mangledName};`);
      }
    }
  }

  /**
   * Emit all `extern "C"` FFI prototypes for a single module into
   * the shared workspace header.
   */
  private emitModuleExternDecls(emitter: CEmitter, resolved: ResolvedModule): void {
    for (const rawMod of resolved.rawModules) {
      for (const decl of rawMod.decls) {
        if (decl.kind !== "Extern") {
          continue;
        }
        for (const item of decl.decls) {
          if (item.kind === "Fun" && item.name.kind === "Name") {
            const externName: string = item.name.name;
            // Skip emission for any name that's already declared by the
            // C standard library headers (stdlib.h, string.h, stdio.h,
            // setjmp.h, stdint.h, stddef.h, stdbool.h) or by Aster's
            // own runtime headers (aster_prelude.h, aster_executor.h,
            // aster_atomics.h). Re-declaring these names with our own
            // prototype (e.g. `extern int malloc();`) produces
            // `conflicting types` errors at C compile time.
            if (isExternallyDeclaredName(externName)) {
              emitter.appendComment(
                `extern "C" ${externName}: suppressed (already declared by system/runtime header)`,
              );
              continue;
            }
            const defId: DefId | undefined = this.findDefIdByNameInModule(externName, resolved);
            if (defId === undefined) {
              emitter.appendLine(`extern int ${externName}(); /* extern C (unresolved) */`);
              continue;
            }
            const sig: Signature = this.checker.signatureOf(defId);
            const returnType: string = this.returnTypeNameOf(sig.returnType);
            const paramTypes: string[] = sig.params.map((p) => this.typeNameOf(p.ty));
            const paramList: string = paramTypes.length > 0 ? paramTypes.join(", ") : "void";
            emitter.appendLine(`extern ${returnType} ${externName}(${paramList});`);
          }
        }
      }
    }
  }

  /**
   * Emit synthesized `TypeInfo` vtables and accessor functions for
   * every struct / enum / union in a single module whose signature
   * carries the `@derive(RuntimeInfo)` attribute (Spec §17.3 —
   * "Reflection and Opt-In Runtime Metadata").
   *
   * For each such type, this method emits three C constructs into the
   * type's defining translation unit (NOT the shared workspace header,
   * since the data is definition, not declaration):
   *
   *   1. A `static const aster_FieldInfo_t[<N>]` array describing
   *      each declared field's source name, byte offset, and byte size.
   *   2. A `static const aster_TypeInfo_t` global carrying the type
   *      name, field_count, and a pointer+length over the FieldInfo
   *      array. Surface `.fields().len` reads are projected onto
   *      `fields_len` by CExprLowering.
   *   3. A `<mangled>__type_info()` accessor function that returns
   *      the `aster_TypeInfo_t` value by copy. The function is
   *      `extern`-visible so cross-module callers (resolved by the
   *      CfgBuilder's `extractCalleeDefId` and the CExprLowering's
   *      `lowerCall` via the `typeInfoAccessorCallees` set) can
   *      reference it by its mangled symbol name.
   *
   * The C struct layout (`aster_TypeInfo_t` with `name`, `field_count`,
   * `fields_ptr`, and `fields_len`) matches Spec §17.3. The body
   * typechecker still models the return as
   * `StructRecord { fields: Span[U8] }` so MIR locals stay typecheckable;
   * CTypeLayout aliases that record to `aster_TypeInfo_t`, and field
   * projection reconstructs an `aster_bytes_t` view from
   * `fields_ptr`/`fields_len`.
   */
  private emitModuleTypeInfoVtables(emitter: CEmitter, resolved: ResolvedModule): void {
    for (const defId of resolved.topLevelDefIds) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined) {
        continue;
      }
      if (entry.kind !== "struct" && entry.kind !== "enum" && entry.kind !== "union") {
        continue;
      }
      const sig: Signature = this.checker.signatureOf(defId);
      if (!signatureHasDeriveRuntimeInfo(sig)) {
        continue;
      }
      // Synthesize the FieldInfo array. Only struct / union fields
      // have meaningful byte offsets and sizes from the signature
      // (enums carry variant payload field metadata, not byte-layout
      // offsets — for enums we emit zero-offset/zero-size placeholder
      // entries since variant payloads are discriminator-tagged
      // unions, not fixed-layout structs).
      const fieldCount: number = sig.fields.length;
      const modulePath: string = resolved.namespace;
      const accessorName: string = mangleTypeInfoAccessorName(modulePath, entry.name);
      const fieldInfoArrayName: string = `${accessorName}__fields`;
      const typeInfoGlobalName: string = `${accessorName}__data`;
      emitter.appendComment(
        `@derive(RuntimeInfo) vtable for ${entry.name} (DefId ${defId}) — Spec §17.3`,
      );
      // 1. FieldInfo array.
      if (fieldCount === 0) {
        // Empty array — emit a 1-byte placeholder so the pointer is
        // non-null (C prohibits zero-length arrays under ISO C11,
        // though GCC/Clang support them as an extension).
        emitter.appendLine(`static const aster_FieldInfo_t ${fieldInfoArrayName}[1] = {`);
        emitter.appendLine(`    { (aster_text_t){ (uint8_t*)"<empty>", 7 }, 0, 0 },`);
        emitter.appendLine(`};`);
      } else {
        emitter.appendLine(
          `static const aster_FieldInfo_t ${fieldInfoArrayName}[${fieldCount}] = {`,
        );
        for (const field of sig.fields) {
          const fieldNameBytes: string = this.internStringLiteral(field.name);
          emitter.appendLine(
            `    { (aster_text_t){ (uint8_t*)${fieldNameBytes}, ${field.name.length} }, ${field.offset}, ${this.layout.layoutOf(this.interner.intern(field.ty)).sizeOf} },`,
          );
        }
        emitter.appendLine(`};`);
      }
      // 2. TypeInfo global (name + field_count + FieldInfo span).
      const typeNameBytes: string = this.internStringLiteral(entry.name);
      emitter.appendLine(`static const aster_TypeInfo_t ${typeInfoGlobalName} = {`);
      emitter.appendLine(`    (aster_text_t){ (uint8_t*)${typeNameBytes}, ${entry.name.length} },`);
      emitter.appendLine(`    ${fieldCount},`);
      emitter.appendLine(`    (aster_FieldInfo_t*)${fieldInfoArrayName},`);
      emitter.appendLine(`    ${fieldCount},`);
      emitter.appendLine(`};`);
      // 3. Accessor function — returns the TypeInfo value by copy.
      // The void parameter list is explicit so the prototype matches
      // K&R-style C callers as well as strict-prototype C compilers.
      emitter.appendLine(`aster_TypeInfo_t ${accessorName}(void) {`);
      emitter.appendLine(`    return ${typeInfoGlobalName};`);
      emitter.appendLine(`}`);
      emitter.appendBlank();
    }
  }

  /**
   * Intern a source-level string as a workspace-wide string literal
   * and return the C expression that references it.
   *
   * This is used by {@link emitModuleTypeInfoVtables} to materialize
   * field names and type names as UTF-8 string literals accessible
   * from the synthesized `TypeInfo` vtable.
   *
   * @param text - The source-level text to intern.
   * @returns A C string-literal expression (e.g. `"foo"`).
   */
  private internStringLiteral(text: string): string {
    // Emit as a C string literal with hex-escapes for non-printable
    // characters. The text is a Unicode scalar sequence; for the
    // common case (ASCII identifiers used as field/type names) we
    // emit the raw bytes. For non-ASCII, we emit `\xNN` escapes.
    let result: string = '"';
    for (let i: number = 0; i < text.length; i++) {
      const code: number = text.charCodeAt(i);
      if (code >= 0x20 && code < 0x7f && code !== 0x22 && code !== 0x5c) {
        result += text.charAt(i);
      } else {
        const hex: string = code.toString(16).padStart(2, "0");
        result += `\\x${hex}`;
      }
    }
    result += '"';
    return result;
  }

  /**
   * Emit `extern` prototypes for every synthesized `TypeInfo` accessor
   * function in a single module. Companion to {@link emitModuleTypeInfoVtables}
   * — the prototypes live in the shared workspace header so cross-module
   * callers can resolve the symbol at C compile time, while the
   * definitions live in the type's defining translation unit.
   *
   * Per Spec §17.3, the accessor function has the signature:
   *
   * ```c
   * aster_TypeInfo_t <mangled>__type_info(void);
   * ```
   *
   * It takes no arguments and returns the synthesized `TypeInfo` value
   * by copy. The return type `aster_TypeInfo_t` is defined in
   * `aster_prelude.h` (see {@link PRELUDE_TYPEINFO_VTABLE}).
   */
  private emitModuleTypeInfoPrototypes(emitter: CEmitter, resolved: ResolvedModule): void {
    for (const defId of resolved.topLevelDefIds) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined) {
        continue;
      }
      if (entry.kind !== "struct" && entry.kind !== "enum" && entry.kind !== "union") {
        continue;
      }
      const sig: Signature = this.checker.signatureOf(defId);
      if (!signatureHasDeriveRuntimeInfo(sig)) {
        continue;
      }
      const accessorName: string = mangleTypeInfoAccessorName(resolved.namespace, entry.name);
      emitter.appendLine(
        `extern aster_TypeInfo_t ${accessorName}(void); /* @derive(RuntimeInfo) for ${entry.name} */`,
      );
    }
  }

  /**
   * Emit vtable typedefs for every interface declaration in the
   * workspace.
   *
   * Per Master Plan §17.8 #1, each `interface` declaration compiles to
   * a vtable typedef struct (one function-pointer field per method)
   * plus an existential fat-pointer typedef. Both must be emitted into
   * the shared workspace header so any translation unit that holds an
   * `any Interface` value can resolve the vtable struct type at C
   * compile time.
   */
  private emitInterfaceVtableTypedefs(emitter: CEmitter): void {
    const forwardEmitted: Set<string> = new Set();
    for (const resolved of this.resolvedModules.values()) {
      for (const defId of resolved.topLevelDefIds) {
        const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
        if (entry !== undefined && entry.kind === "interface") {
          const ns: string | undefined = this.namespaceOf(defId);
          const modulePath: string = ns ?? entry.name;
          const existentialTypeName: string = mangleExistentialTypeName(modulePath, entry.name);
          if (!forwardEmitted.has(existentialTypeName)) {
            forwardEmitted.add(existentialTypeName);
            emitter.appendLine(`typedef struct ${existentialTypeName}_s ${existentialTypeName};`);
          }
        }
      }
    }
    const emitted: Set<string> = new Set();
    for (const resolved of this.resolvedModules.values()) {
      for (const defId of resolved.topLevelDefIds) {
        const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
        if (entry === undefined || entry.kind !== "interface") {
          continue;
        }
        const ns: string | undefined = this.namespaceOf(defId);
        const modulePath: string = ns ?? entry.name;
        const vtableTypeName: string = mangleVtableTypeName(modulePath, entry.name);
        if (emitted.has(vtableTypeName)) {
          continue;
        }
        emitted.add(vtableTypeName);
        const sig: Signature = this.checker.signatureOf(defId);
        emitter.appendComment(`Interface vtable: ${modulePath}::${entry.name}`);
        const fnFields = sig.fields.filter((f) => f.ty.kind === "Fn");
        if (fnFields.length === 0) {
          emitter.appendLine(`typedef struct { int _unused; } ${vtableTypeName};`);
        } else {
          for (const field of fnFields) {
            const fieldRepr: TypeRepr = field.ty;
            if (fieldRepr.kind === "Fn") {
              this.emitDependentTypedefs(emitter, fieldRepr.ret);
              for (let i = 1; i < fieldRepr.params.length; i++) {
                const pType: TypeId | undefined = fieldRepr.params[i];
                if (pType !== undefined) {
                  this.emitDependentTypedefs(emitter, pType);
                }
              }
              if (fieldRepr.raises.length > 0) {
                const okTid = fieldRepr.ret;
                const errTid = fieldRepr.raises[0]!;
                this.emitDependentTypedefs(emitter, okTid);
                this.emitDependentTypedefs(emitter, errTid);
                const resultRecord = this.layout.registerResultType(okTid, errTid);
                if (!this.layout.isEmitted(resultRecord.cTypeName)) {
                  this.layout.markEmitted(resultRecord.cTypeName);
                  emitter.appendComment(`Result struct for raises interface method: ${field.name}`);
                  for (const line of resultRecord.typedefText!.split("\n")) {
                    emitter.appendRaw(line);
                  }
                  emitter.appendBlank();
                  this.typedefCount += 1;
                }
              }
            }
          }
          emitter.beginBlock(`typedef struct ${vtableTypeName}_s`);
          for (const field of fnFields) {
            const methodName: string = sanitizeCIdent(field.name);
            const fieldRepr: TypeRepr = field.ty;
            if (fieldRepr.kind === "Fn") {
              const retLayout = this.layout.layoutOf(fieldRepr.ret);
              let retCType = retLayout.cTypeName === "aster_void_t" ? "void" : retLayout.cTypeName;
              if (fieldRepr.raises.length > 0) {
                const errLayout = this.layout.layoutOf(fieldRepr.raises[0]!);
                retCType = mangleResultTypeName(retLayout.cTypeName, errLayout.cTypeName);
              }
              const paramCTypes: string[] = ["void* _self"];
              for (let i = 1; i < fieldRepr.params.length; i++) {
                const pType: TypeId | undefined = fieldRepr.params[i];
                if (pType !== undefined) {
                  const pLayout = this.layout.layoutOf(pType);
                  paramCTypes.push(`${pLayout.cTypeName} _p${i}`);
                }
              }
              emitter.appendLine(
                `${retCType} (*${methodName})(${paramCTypes.join(", ")}); /* ${field.name} */`,
              );
            }
          }
          emitter.endBlockWith(` ${vtableTypeName};`);
        }
        this.typedefCount += 1;
        // Emit the existential struct typedef (`any_Interface_t`) so that
        // trampolines or function signatures referencing `any Interface`
        // find a complete struct definition in the workspace header.
        const anyTypeId = this.interner.intern({
          kind: "Any",
          interfaces: [{ defId, args: [] }],
          assocBounds: [],
        });
        this.emitDependentTypedefs(emitter, anyTypeId);
      }
    }
  }

  /**
   * Find the DefId for a declaration by name within a single module's
   * scope (preferred over the global DefTable.allEntries scan because
   * the same source name may exist in multiple modules).
   *
   * @param name     - The source-level name.
   * @param resolved - The resolved module to search.
   * @returns The DefId, or `undefined` if not found.
   */
  private findDefIdByNameInModule(name: string, resolved: ResolvedModule): DefId | undefined {
    const typeBinding = resolved.moduleScope.lookupLocal("type", name);
    if (typeBinding !== null) {
      return typeBinding.defId;
    }
    const valueBinding = resolved.moduleScope.lookupLocal("value", name);
    if (valueBinding !== null) {
      return valueBinding.defId;
    }
    const notFound: DefId | undefined = undefined;
    return notFound;
  }

  /**
   * Emit a single module's translation unit.
   *
   * The translation unit consists of:
   *
   *  1. The standard preamble (system includes + runtime includes).
   *  2. The `aster_workspace.h` include (resolves all cross-module
   *     references).
   *  3. Function definitions (NON-static so they're visible to the
   *     linker; the prototype is in `aster_workspace.h`).
   *  4. Top-level `const` and `static` definitions (with initializers).
   *  5. Vtable instances and trampolines.
   *  6. Closure env structs and async state machines.
   *  7. String-literal pools (at file scope, not function scope).
   */
  private emitModuleTranslationUnit(moduleId: ModuleId, _pkg: WorkspaceDagPackage): void {
    void _pkg;
    const moduleEntry: ModuleEntry | undefined = this.workspace.getModule(moduleId);
    if (moduleEntry === undefined) {
      return;
    }
    const resolved: ResolvedModule | undefined = this.resolvedModules.get(moduleId);
    const emitter: CEmitter = new CEmitter();
    emitter.appendRaw(standardPreamble(moduleEntry.namespace));
    emitter.appendDirective(`include "${WORKSPACE_HEADER_NAME}"`);
    emitter.appendBlank();
    if (resolved === undefined) {
      emitter.appendComment("No resolved module registered for this ID.");
      writeEmitter(
        outputFilePath(this.outputDir, `${this.sanitizeFileName(moduleEntry.namespace)}.c`),
        emitter,
      );
      return;
    }
    // Pass 1: emit all top-level const/static definitions.
    this.emitModuleConstStaticDefinitions(emitter, resolved);
    // Pass 2: collect string-literal pools from every function FIRST,
    // then emit them at the top of the translation unit. C requires
    // `static` file-scope declarations to appear BEFORE any function
    // body that references them. If we emit the pool after the
    // function body (as the previous implementation did), the C
    // compiler emits `undeclared identifier` errors for every literal.
    const functionDefIds: DefId[] = [];
    for (const defId of resolved.topLevelDefIds) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined) {
        continue;
      }
      if (entry.kind === "function") {
        // Per Spec §7.6 (FFI Extern Blocks): a `Fun` decl inside an
        // `extern "C" do ... end` block is a foreign-function
        // declaration. Its body is provided by the C ABI (e.g. the
        // C standard library), NOT by an Aster translation unit. The
        // C codegen must NOT emit a function definition for these
        // declarations; only the forward `extern` prototype (already
        // emitted by `CDeclLowerning.emitExternForward`) is needed.
        if (this.checker.isExternFunction(defId) || this.checker.isMetaFunction(defId)) {
          continue;
        }
        functionDefIds.push(defId);
      }
    }
    this.emitStringLiteralPools(emitter, functionDefIds, moduleEntry);
    // Pass 3: emit all function definitions.
    for (const defId of functionDefIds) {
      this.emitFunctionDefinition(emitter, defId, moduleEntry);
    }
    // Pass 4: emit vtables, closures, async state machines.
    this.vtableBuilder.emitAll(emitter);
    this.closureLowering.emitAll(emitter);
    this.asyncLowering.emitAll(emitter);
    // Update the vtable/trampoline counts from the builders (Issue 10).
    // The vtableBuilder emits vtables for every registered conformance
    // pair; the counts are reported in the E9009 summary.
    this.vtableCount += this.vtableBuilder.emittedVtableCount;
    this.trampolineCount += this.vtableBuilder.emittedTrampolineCount;
    // Pass 5: emit synthesized `TypeInfo` vtables and accessor
    // functions for every struct/enum/union in this module whose
    // signature carries `@derive(RuntimeInfo)` (Spec §17.3).
    this.emitModuleTypeInfoVtables(emitter, resolved);
    const fileName: string = `${this.sanitizeFileName(moduleEntry.namespace)}.c`;
    const filePath: string = outputFilePath(this.outputDir, fileName);
    writeEmitter(filePath, emitter);
    this.cFiles.push(filePath);
  }

  /**
   * Emit the string-literal pools for every function in the module at
   * the top of the translation unit.
   *
   * Each function's literals are emitted as `static const uint8_t[]`
   * arrays. The pools must appear at file scope BEFORE any function
   * body that references them, otherwise the C compiler will emit
   * `undeclared identifier` errors for the literal symbols.
   *
   * To collect the literals, this method constructs a temporary
   * CExprLowering for each function and walks its MIR body to intern
   * every string literal encountered. The pools are then emitted in
   * declaration order.
   *
   * @param emitter       - The C emitter to write to.
   * @param functionDefIds - The DefIds of all functions in the module.
   * @param moduleEntry   - The module entry (for namespace lookup).
   */
  private emitStringLiteralPools(
    emitter: CEmitter,
    functionDefIds: readonly DefId[],
    moduleEntry: ModuleEntry,
  ): void {
    let anyLiterals: boolean = false;
    for (const defId of functionDefIds) {
      const mirResult = this.borrowChecker.mirOf(defId);
      const mirFunc: MirFunction | null = mirResult.mir;
      if (mirFunc === null || mirFunc.body === null) {
        continue;
      }
      // Codegen-only cleanup on a clone — never mutate mir_of / AMU MIR.
      const cleanedBody: MirBody = cleanupMirBody(
        mirFunc.body,
        this.interner,
        this.layout,
        this.checker,
      );
      const cleanedFunc: MirFunction = { ...mirFunc, body: cleanedBody };
      const expr: CExprLowering = new CExprLowering(
        this.interner,
        this.layout,
        this.checker,
        this.defTable,
        cleanedFunc,
        (id: DefId) => this.namespaceOf(id),
        (id: DefId, mp: string, n: string) => this.mangleFunctionName(id, mp, n),
        mirResult.typeInfoAccessorCallees,
        null,
      );
      const stmt: CStmtLowering = new CStmtLowering(
        this.interner,
        this.layout,
        this.checker,
        this.defTable,
        cleanedFunc,
        expr,
        new CPanicUnwind(false, "void", this.cleanupCounter),
        new Map(),
        this.checker.signatureOf(defId).returnType,
        this.interner,
        this.finalizerMethods,
      );
      // Walk the MIR body to intern every string literal.
      stmt.lowerBody(new CEmitter(), cleanedBody);
      const count: number = expr.stringLiteralCount;
      if (count > 0) {
        if (!anyLiterals) {
          emitter.appendComment("=== String-literal pools (file scope) ===");
          anyLiterals = true;
        }
        expr.emitStringLiteralPool(emitter);
        this.stringLiteralCount += count;
      }
    }
    if (anyLiterals) {
      emitter.appendBlank();
    }
    void moduleEntry;
  }

  /**
   * Emit the top-level `const` and `static` definitions (with
   * initializers) for a single module.
   *
   * The declarations (without initializers) are emitted in
   * `aster_workspace.h`. This method emits the actual definitions
   * with their CTFE-resolved initializers.
   */
  private emitModuleConstStaticDefinitions(emitter: CEmitter, resolved: ResolvedModule): void {
    for (const defId of resolved.topLevelDefIds) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      if (entry === undefined) {
        continue;
      }
      if (entry.kind !== "constant" && entry.kind !== "static") {
        continue;
      }
      const sig: Signature = this.checker.signatureOf(defId);
      const cTypeName: string = this.typeNameOf(sig.selfType);
      const mangledName: string = mangleName({
        modulePath: resolved.namespace,
        itemName: entry.name,
        typeArgFingerprints: [],
        witnessShort: null,
      });
      // Look up the CTFE-resolved initializer value. If present and
      // representable as a C literal, emit it; otherwise fall back to
      // the zero-initializer `{0}` (which produces valid C but loses
      // the runtime value — the proper fix is in Phase 6 CTFE to
      // resolve more initializer kinds).
      const metaValue: MetaValue | undefined = this.constValues.get(defId);
      const initExpr: string = this.lowerMetaValueToCLiteral(metaValue, sig.selfType);
      if (entry.kind === "constant") {
        emitter.appendLine(`const ${cTypeName} ${mangledName} = ${initExpr};`);
      } else {
        emitter.appendLine(`${cTypeName} ${mangledName} = ${initExpr};`);
      }
    }
  }

  /**
   * Lower a CTFE-resolved {@link MetaValue} to a C initializer
   * expression suitable for use in a top-level `const`/`static`
   * definition.
   *
   * Supported variants:
   *  - `Int`    → integer literal cast to the declared C type
   *               (e.g. `((size_t)(40ULL))`).
   *  - `Bool`   → `1` or `0`.
   *  - `Unit`   → `{0}` (zero-initializer for ZST composites).
   *  - `Text`/`Bytes`/`Array`/`TypeInfo`/`AstList`/handle kinds →
   *    not yet supported; fall back to `{0}` to keep the C valid.
   *
   * When `metaValue` is `undefined` (CTFE did not resolve the
   * initializer), the fallback `{0}` is emitted.
   *
   * @param metaValue - The CTFE-resolved value, or `undefined`.
   * @param declType  - The declared type of the const/static (used to
   *                    determine the C type for integer casts).
   * @returns A C expression string suitable as an initializer.
   */
  private lowerMetaValueToCLiteral(
    metaValue: MetaValue | undefined,
    declType: import("../common/Types").TypeRepr,
  ): string {
    if (metaValue === undefined) {
      return "{0}";
    }
    switch (metaValue.kind) {
      case "Int": {
        const typeId: import("../common/Types").TypeId = this.interner.intern(declType);
        const record = this.layout.layoutOf(typeId);
        const cTypeName: string = record.cTypeName;
        const isUnsigned: boolean = cTypeName.startsWith("uint") || cTypeName === "size_t";
        const suffix: string = isUnsigned ? "U" : "";
        const n: string = metaValue.n.toString();
        if (cTypeName === "int64_t" || cTypeName === "uint64_t" || cTypeName === "size_t") {
          return `((${cTypeName})${n}${suffix}LL)`;
        }
        if (cTypeName.startsWith("int") || cTypeName.startsWith("uint")) {
          return `((${cTypeName})${n}${suffix})`;
        }
        return `${n}${suffix}`;
      }
      case "Bool":
        return metaValue.b ? "1" : "0";
      case "Unit":
        return "{0}";
      case "Text":
      case "Bytes":
      case "Array":
      case "TypeInfo":
      case "Field":
      case "AstList":
      case "DeclHandle":
      case "ExprHandle":
      case "TypeHandle":
      case "PatHandle":
        // Composite / AST-handle values are not yet representable as
        // compile-time C initializers. Fall back to zero to keep the
        // emitted C compilable; the runtime value is lost.
        return "{0}";
      default: {
        // Exhaustiveness guard — if MetaValue gains a new variant,
        // this default branch is hit and we fall back to {0}.
        const _exhaustive: never = metaValue;
        void _exhaustive;
        return "{0}";
      }
    }
  }

  /**
   * Emit a single function definition.
   *
   * Functions are emitted as NON-static so they're visible to the
   * linker (the `extern` prototype is in `aster_workspace.h`).
   */
  private emitFunctionDefinition(emitter: CEmitter, defId: DefId, moduleEntry: ModuleEntry): void {
    const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
    if (entry === undefined) {
      return;
    }
    const sig: Signature = this.checker.signatureOf(defId);
    const mirResult = this.borrowChecker.mirOf(defId);
    const mirFunc: MirFunction | null = mirResult.mir;
    if (mirFunc === null || mirFunc.body === null) {
      // Extern function: the prototype is already in the workspace header.
      return;
    }
    const mangledName: string = this.mangleFunctionName(defId, moduleEntry.namespace, entry.name);
    let returnType: string;
    if (sig.raises.length > 0) {
      const okTid = this.interner.intern(sig.returnType ?? { kind: "Void" });
      const errTid = this.interner.intern(sig.raises[0]!);
      const resultRecord = this.layout.registerResultType(okTid, errTid);
      returnType = resultRecord.cTypeName;
    } else {
      returnType = this.returnTypeNameOf(sig.returnType);
    }
    const paramTypes: string[] = sig.params.map((p) => this.typeNameOf(p.ty));
    emitter.appendBlank();
    emitter.appendComment(`Function: ${entry.name} (DefId ${defId})`);
    // Emit the function signature with named parameters (NON-static).
    const paramNames: string[] = sig.params.map(
      (_p, i) => `${paramTypes[i]!} _arg${i} __attribute__((unused))`,
    );
    const paramDecls: string = paramNames.length > 0 ? paramNames.join(", ") : "void";
    emitter.beginBlock(`${returnType} ${mangledName}(${paramDecls})`);
    // Codegen-only cleanup on a clone — never mutate mir_of / AMU MIR.
    const cleanedBody: MirBody = cleanupMirBody(
      mirFunc.body,
      this.interner,
      this.layout,
      this.checker,
    );
    const cleanedFunc: MirFunction = { ...mirFunc, body: cleanedBody };
    const expr: CExprLowering = new CExprLowering(
      this.interner,
      this.layout,
      this.checker,
      this.defTable,
      cleanedFunc,
      (id: DefId) => this.namespaceOf(id),
      (id: DefId, mp: string, n: string) => this.mangleFunctionName(id, mp, n),
      mirResult.typeInfoAccessorCallees,
      null,
    );
    const returnsValue: boolean =
      (sig.returnType !== null && sig.returnType.kind !== "Void") || sig.raises.length > 0;
    const panic: CPanicUnwind = new CPanicUnwind(returnsValue, returnType, this.cleanupCounter);
    this.cleanupCounter += 1;
    const stmt: CStmtLowering = new CStmtLowering(
      this.interner,
      this.layout,
      this.checker,
      this.defTable,
      cleanedFunc,
      expr,
      panic,
      new Map(),
      sig.returnType,
      this.interner,
      this.finalizerMethods,
      this.vtableBuilder,
    );
    stmt.lowerBody(emitter, cleanedBody);
    if (returnType !== "void" && returnType !== "aster_Void_ret_t") {
      const zstInit =
        sig.returnType !== null && this.layout.layoutOf(this.interner.intern(sig.returnType)).isZst
          ? "{}"
          : "{0}";
      const defaultRet: string =
        returnType === "aster_void_t"
          ? "return (aster_void_t){};"
          : `return (${returnType})${zstInit};`;
      emitter.appendLine(defaultRet);
    }
    emitter.endBlock();
    this.functionCount += 1;
  }

  /**
   * Compute the C type name for a single `TypeRepr`.
   */
  private typeNameOf(repr: TypeRepr | null): string {
    if (repr === null) {
      return "void";
    }
    const typeId = this.interner.intern(repr);
    const record = this.layout.layoutOf(typeId);
    return record.cTypeName;
  }

  /**
   * Compute the C return-type name for a function's declared return type.
   *
   * Per Master Plan §17.1, the Aster `Void` type compiles to a ZST
   * struct `aster_void_t` for use as a struct field or local
   * variable. When used as a function return type, however, the C
   * function signature should use `void` (aliased as
   * `aster_Void_ret_t` in the prelude) so that bare `return;`
   * statements are valid C. Using `aster_void_t` as the return type
   * would require every return to be `return ((aster_void_t){0});`,
   * which is needlessly verbose and triggers `-Wreturn-mismatch`
   * warnings whenever the MIR emits a bare `return;` (e.g. at the
   * end of a Void function).
   *
   * @param repr - The function's declared return TypeRepr, or `null`.
   * @returns The C return-type name. `void` for `null` or `Void`.
   */
  private returnTypeNameOf(repr: TypeRepr | null): string {
    if (repr === null) {
      return "void";
    }
    if (repr.kind === "Void") {
      return "aster_Void_ret_t";
    }
    return this.typeNameOf(repr);
  }

  /**
   * Sanitize a module namespace into a valid C file name.
   */
  private sanitizeFileName(namespace: string): string {
    return namespace.replace(/\.|::/g, "_");
  }

  /**
   * Emit the main wrapper for executable packages.
   */
  private emitMainWrapperIfExecutable(): void {
    const rootPkgName: string = this.workspaceDag.rootPackage;
    if (rootPkgName.length === 0) {
      return;
    }
    const rootPkg: WorkspaceDagPackage | undefined = this.workspaceDag.packages.find(
      (p: WorkspaceDagPackage) => p.name === rootPkgName,
    );
    if (rootPkg === undefined) {
      return;
    }
    if (rootPkg.target !== "executable") {
      return;
    }
    const mainDefId: DefId | undefined = this.findMainFunction();
    if (mainDefId === undefined) {
      this.engine.emit(
        makeDiagnostic(
          "warning",
          "E1001",
          "executable package declares no `main` function; skipping main wrapper emission",
          SYNTHETIC_SPAN,
          makeModuleId(0),
        ),
      );
      return;
    }
    const entry: SymbolEntry | undefined = this.defTable.lookup(mainDefId);
    if (entry === undefined) {
      return;
    }
    const moduleNamespace: string | undefined = this.namespaceOf(mainDefId);
    if (moduleNamespace === undefined) {
      return;
    }
    const mangledName: string = this.mangleFunctionName(mainDefId, moduleNamespace, entry.name);
    const wrapperText: string = generateMainWrapper(mangledName);
    const wrapperPath: string = outputFilePath(this.outputDir, "aster_main_wrapper.c");
    writeCFile(wrapperPath, wrapperText);
    this.cFiles.push(wrapperPath);
  }

  /**
   * Find the user's `main` function DefId in the root package.
   *
   * @returns The DefId of `main`, or `undefined` if not found.
   */
  private findMainFunction(): DefId | undefined {
    const mainEntry: SymbolEntry | undefined = this.defTable.allEntries.find(
      (e: SymbolEntry) => e.kind === "function" && e.name === "main",
    );
    return mainEntry?.defId;
  }

  /**
   * The shared type layout computer.
   */
  public get typeLayout(): CTypeLayout {
    return this.layout;
  }

  /**
   * The shared vtable builder.
   */
  public get vtables(): CVtableBuilder {
    return this.vtableBuilder;
  }

  /**
   * Emit a single diagnostic.
   *
   * @param severity - The diagnostic severity.
   * @param code     - The diagnostic code.
   * @param message  - The diagnostic message.
   * @param fileId   - The file ID (for span).
   * @param line     - The line number (1-based).
   * @param column   - The column number (1-based).
   */
  public emitDiagnostic(
    severity: "error" | "warning",
    code: string,
    message: string,
    fileId: import("../common/Span").FileId,
    line: number,
    column: number,
  ): void {
    this.engine.emit(
      makeDiagnostic(severity, code, message, span(fileId, line, column, 1), makeModuleId(0)),
    );
  }
}
