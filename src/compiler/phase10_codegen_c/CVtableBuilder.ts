/**
 * @file CVtableBuilder.ts
 * @module asterc.phase10_codegen_c.cvtable_builder
 *
 * Vtable construction for interface existentials (Master Plan §17.8).
 *
 * Each Aster `interface` declaration compiles to a static C vtable
 * structure (an array of function pointers). Concrete `conform T to I`
 * declarations emit:
 *
 *  1. A static trampoline function per method that casts the erased
 *     `void*` back to the known concrete layout and forwards the call.
 *  2. A static vtable instance in `.rodata` collecting all trampolines.
 *
 * Existentials (`any Interface`) compile to 2-word fat pointers (data
 * + vtable). Coercion from a concrete type to an existential
 * constructs the fat pointer at the coercion site.
 *
 * Intersection types `any (A & B)` compile to multi-vtable fat
 * pointers with one vtable pointer per interface. Method name
 * collisions are NOT an immediate error at construction time; the
 * hard compile error triggers only when the user attempts to invoke
 * a colliding method without full qualification (§6.9.1).
 */

import type { TypeId } from "../common/Types";
import type { CEmitter } from "./CEmitter";
import type { DefId, SymbolEntry } from "../common/Symbol";
import type { DefTable } from "../phase4_resolve/DefTable";
import type {
  SignatureChecker,
  Signature,
  TypeRepr,
} from "../phase5_signature_type/SignatureCheck";
import { BUILTINS_BY_DEFID } from "../common/Builtins";
import type { NamespaceResolver, FunctionNameMangler } from "./CExprLowering";
import type { CTypeLayout } from "./CTypeLayout";
import {
  mangleVtableTypeName,
  mangleExistentialTypeName,
  mangleTrampolineName,
  mangleVtableInstanceName,
  mangleResultTypeName,
} from "./CMangler";
import { sanitizeCIdent } from "./CTypeLayout";

/**
 * A single (ConcreteType, Interface) conformance pair awaiting vtable
 * emission.
 *
 * The codegen orchestrator collects one of these per `conform` block
 * in the source program. The vtable builder emits the trampoline
 * functions and the static vtable instance for each pair.
 */
export interface ConformancePair {
  /** The DefId of the concrete type (struct, enum, union, etc.). */
  readonly concreteDefId: DefId;
  /** The DefId of the interface. */
  readonly interfaceDefId: DefId;
}

/**
 * The vtable builder.
 *
 * Constructed once per compilation. The builder accumulates
 * {@link ConformancePair}s as the codegen walks the workspace's
 * `conform` declarations, then emits all trampolines and vtables in
 * a single pass at the end.
 */
export class CVtableBuilder {
  /** The DefTable (for resolving DefId → source name). */
  private readonly defTable: DefTable;
  /** The signature checker (for resolving interface method signatures). */
  private readonly checker: SignatureChecker;
  /** The C layout helper (for computing C parameter and return types). */
  private layout: CTypeLayout | null = null;
  /**
   * The namespace resolver callback. Recovers a DefId's canonical
   * module namespace path (e.g. `"core.meta.ast"`) so that the
   * mangled vtable typedef name matches the prototype emission in
   * `aster_workspace.h`.
   */
  private readonly namespaceResolver: NamespaceResolver;
  /** Optional function name mangler for resolving concrete method C names. */
  private functionNameMangler: FunctionNameMangler | null = null;
  /** Map of `${concreteDefId}::${methodName}` to concrete method DefId. */
  private extendInstanceMethods: ReadonlyMap<string, DefId> = new Map();
  /** The accumulated conformance pairs awaiting emission. */
  private readonly pairs: ConformancePair[] = [];
  /** The set of (concrete, interface) pairs already emitted. */
  private readonly emitted: Set<string> = new Set();
  /** The total number of trampolines emitted. */
  private trampolineCount: number = 0;
  /** The total number of vtable instances emitted. */
  private vtableCount: number = 0;

  /**
   * Construct a vtable builder.
   *
   * @param defTable         - The DefTable.
   * @param checker          - The signature checker.
   * @param namespaceResolver - Optional callback that resolves a DefId
   *                             to its enclosing module's namespace.
   * @param layout           - Optional CTypeLayout helper.
   * @param functionNameMangler - Optional function name mangler callback.
   * @param extendInstanceMethods - Optional map of instance method DefIds.
   */
  public constructor(
    defTable: DefTable,
    checker: SignatureChecker,
    namespaceResolver: NamespaceResolver = () => undefined,
    layout: CTypeLayout | null = null,
    functionNameMangler: FunctionNameMangler | null = null,
    extendInstanceMethods: ReadonlyMap<string, DefId> = new Map(),
  ) {
    this.defTable = defTable;
    this.checker = checker;
    this.namespaceResolver = namespaceResolver;
    this.layout = layout;
    this.functionNameMangler = functionNameMangler;
    this.extendInstanceMethods = extendInstanceMethods;
  }

  /**
   * Register a single conformance pair for subsequent vtable emission.
   *
   * @param concreteDefId - The concrete type's DefId.
   * @param interfaceDefId - The interface's DefId.
   */
  public registerConformance(concreteDefId: DefId, interfaceDefId: DefId): void {
    const key: string = `${concreteDefId}|${interfaceDefId}`;
    if (this.emitted.has(key)) {
      return;
    }
    this.pairs.push({ concreteDefId, interfaceDefId });
  }

  /**
   * Every registered (concrete, interface) conformance pair.
   *
   * Used by workspace-header emission to declare `extern const`
   * vtable instances so coercion sites in other translation units
   * can reference the symbols (Master Plan §17.8).
   */
  public get registeredPairs(): readonly ConformancePair[] {
    return this.pairs;
  }

  /**
   * Resolve the mangled C symbol name of the vtable instance for a
   * registered (concrete, interface) conformance pair.
   *
   * @param concreteDefId  - The concrete type's DefId.
   * @param interfaceDefId - The interface's DefId.
   * @returns The mangled vtable-instance identifier, or `null` when
   *          no such conformance was registered.
   */
  public vtableInstanceName(concreteDefId: DefId, interfaceDefId: DefId): string | null {
    const key: string = `${concreteDefId}|${interfaceDefId}`;
    const registered: boolean = this.pairs.some(
      (p: ConformancePair): boolean => `${p.concreteDefId}|${p.interfaceDefId}` === key,
    );
    if (!registered) {
      const absent: string | null = null;
      return absent;
    }
    const concreteEntry: SymbolEntry | undefined = this.defTable.lookup(concreteDefId);
    const interfaceEntry: SymbolEntry | undefined = this.defTable.lookup(interfaceDefId);
    if (concreteEntry === undefined || interfaceEntry === undefined) {
      const absent: string | null = null;
      return absent;
    }
    return mangleVtableInstanceName(
      this.modulePathOf(interfaceDefId),
      sanitizeCIdent(concreteEntry.name),
      sanitizeCIdent(interfaceEntry.name),
    );
  }

  /**
   * Emit all accumulated vtables and trampolines into the given emitter.
   *
   * Emits, for each (concrete, interface) pair:
   *
   *  1. The vtable typedef (if not already emitted for this interface).
   *  2. A static trampoline function per interface method.
   *  3. The vtable instance in `.rodata` with external linkage so
   *     existential coercion sites in other TUs can take its address
   *     (Master Plan §17.8).
   *
   * @param emitter - The C emitter to write to.
   */
  public emitAll(emitter: CEmitter): void {
    for (const pair of this.pairs) {
      this.emitPair(emitter, pair);
    }
  }

  /**
   * Emit a single (concrete, interface) conformance pair.
   */
  private emitPair(emitter: CEmitter, pair: ConformancePair): void {
    const key: string = `${pair.concreteDefId}|${pair.interfaceDefId}`;
    if (this.emitted.has(key)) {
      return;
    }
    this.emitted.add(key);
    const concreteEntry: SymbolEntry | undefined = this.defTable.lookup(pair.concreteDefId);
    const interfaceEntry: SymbolEntry | undefined = this.defTable.lookup(pair.interfaceDefId);
    if (concreteEntry === undefined || interfaceEntry === undefined) {
      return;
    }
    // Generic concrete types (`Heap[T]`, `Task[T]`, …) and intrinsic
    // generics (`Maybe`, `MutBypass`, …) must not emit unspecialized
    // trampolines that call non-existent template symbols. Per Master
    // Plan §17.8 / §19, vtable instances for those concretes are
    // monomorphized under
    // `_aster_<module>__<item>[__<type_args>][__W<witness_uuid_short>]`
    // and demanded from existential coercion sites. Skip the
    // unspecialized pair here.
    const concreteTypeSig: Signature = this.checker.signatureOf(pair.concreteDefId);
    const builtinEntry = BUILTINS_BY_DEFID.get(pair.concreteDefId);
    if (
      concreteTypeSig.genericParams.length > 0 ||
      (builtinEntry !== undefined && builtinEntry.genericParamNames.length > 0)
    ) {
      return;
    }
    const concreteName: string = sanitizeCIdent(concreteEntry.name);
    const interfaceName: string = sanitizeCIdent(interfaceEntry.name);
    // Emit the vtable typedef for this interface (if not already emitted).
    const vtableTypeName: string = mangleVtableTypeName(
      this.modulePathOf(pair.interfaceDefId),
      interfaceEntry.name,
    );
    const interfaceSig: Signature = this.checker.signatureOf(pair.interfaceDefId);
    // The interface's methods are the values in its signature's `fields`
    // (the SignatureChecker records interface methods as fields with
    // function-typed types). For our limited v0 emission, we emit
    // trampolines that forward to the mangled concrete method name.
    emitter.appendBlank();
    emitter.appendComment(`Conformance: ${concreteName} to ${interfaceName}`);
    // Emit one trampoline per interface method.
    const trampolineNames: string[] = [];
    for (const field of interfaceSig.fields) {
      if (field.ty.kind !== "Fn") {
        continue;
      }
      const methodName: string = sanitizeCIdent(field.name);
      const interfaceModulePath: string = this.modulePathOf(pair.interfaceDefId);
      const trampolineName: string = mangleTrampolineName(
        interfaceModulePath,
        concreteName,
        interfaceName,
        methodName,
      );
      const fieldRepr: TypeRepr = field.ty;
      let retCType: string = "void";
      let hasRet: boolean = false;
      const paramDecls: string[] = ["void* _self"];
      const forwardArgs: string[] = [];

      const keyPair: string = `${pair.concreteDefId as number}::${pair.interfaceDefId as number}::${methodName}`;
      const key: string = `${pair.concreteDefId as number}::${methodName}`;
      let methodDefId: DefId | undefined =
        this.extendInstanceMethods.get(keyPair) ?? this.extendInstanceMethods.get(key);
      if (methodDefId === undefined) {
        // Fallback 1: match by type name in case the concreteDefId is a monomorphized/stamped instance
        for (const [mKey, mVal] of this.extendInstanceMethods.entries()) {
          const parts = mKey.split("::");
          if (parts.length >= 2 && parts[parts.length - 1] === methodName) {
            const targetIdNum = parseInt(parts[0]!, 10);
            if (!isNaN(targetIdNum)) {
              const targetEntry = this.defTable.lookup(targetIdNum as DefId);
              if (targetEntry !== undefined && targetEntry.name === concreteEntry.name) {
                methodDefId = mVal;
                break;
              }
            }
          }
        }
      }
      if (methodDefId === undefined) {
        const found = this.defTable.allEntries.find(
          (e: SymbolEntry) =>
            e.kind === "function" &&
            e.name === methodName &&
            (e.parentModule === concreteEntry.parentModule ||
              concreteEntry.name === "MutBypass" ||
              concreteEntry.name === "Maybe" ||
              concreteEntry.name === "Task"),
        );
        if (found !== undefined) {
          methodDefId = found.defId;
        }
      }
      let concreteSig: Signature | null = null;
      if (methodDefId !== undefined) {
        concreteSig = this.checker.signatureOf(methodDefId);
        // Generic methods are only valid as MonoIr specializations under
        // §19 (`[__<type_args>][__W<witness_uuid_short>]`). Do not emit an
        // unspecialized trampoline that names a non-existent template.
        if (concreteSig.genericParams.length > 0) {
          continue;
        }
      }

      const concreteModulePath: string = this.modulePathOf(pair.concreteDefId);
      const mangledConcreteFn: string =
        methodDefId !== undefined && this.functionNameMangler !== null
          ? this.functionNameMangler(methodDefId, this.modulePathOf(methodDefId), methodName)
          : `_aster_${concreteModulePath.split(/\.|::/).join("__")}__${concreteName}__${methodName}`;

      if (this.layout !== null && fieldRepr.kind === "Fn") {
        const retLayout = this.layout.layoutOf(fieldRepr.ret);
        if (retLayout.cTypeName !== "aster_void_t" || fieldRepr.raises.length > 0) {
          retCType = retLayout.cTypeName;
          if (fieldRepr.raises.length > 0) {
            const errLayout = this.layout.layoutOf(fieldRepr.raises[0]!);
            retCType = mangleResultTypeName(retLayout.cTypeName, errLayout.cTypeName);
          }
          hasRet = true;
        }
        for (let i = 1; i < fieldRepr.params.length; i++) {
          const paramTypeId: TypeId | undefined = fieldRepr.params[i];
          if (paramTypeId !== undefined) {
            const pLayout = this.layout.layoutOf(paramTypeId);
            paramDecls.push(`${pLayout.cTypeName} _p${i}`);
            let fArg = `_p${i}`;
            if (concreteSig !== null && i < concreteSig.params.length) {
              const cParam = concreteSig.params[i];
              if (cParam !== undefined) {
                const cParamTid = this.checker.internerRef.intern(cParam.ty);
                const cParamLayout = this.layout.layoutOf(cParamTid);
                const cParamCType = cParamLayout.cTypeName;
                if (cParamCType !== pLayout.cTypeName) {
                  if (cParamCType.endsWith("*")) {
                    fArg = `(${cParamCType})_p${i}`;
                  } else {
                    fArg = `*((${cParamCType}*)_p${i})`;
                  }
                }
              }
            }
            forwardArgs.push(fArg);
          }
        }
      }

      let concreteRetCType: string = retCType;
      if (concreteSig !== null && concreteSig.returnType !== null && this.layout !== null) {
        const retTid: TypeId = this.checker.internerRef.intern(concreteSig.returnType);
        const cRecord = this.layout.layoutOf(retTid);
        concreteRetCType = cRecord.cTypeName === "aster_void_t" ? "void" : cRecord.cTypeName;
        if (concreteSig.raises.length > 0) {
          const errTid: TypeId = this.checker.internerRef.intern(concreteSig.raises[0]!);
          const errRecord = this.layout.layoutOf(errTid);
          concreteRetCType = mangleResultTypeName(cRecord.cTypeName, errRecord.cTypeName);
        }
      }

      // Function prototypes are already declared in aster_workspace.h

      let selfArg = "(void*)_self";
      if (concreteSig !== null && concreteSig.params.length > 0 && this.layout !== null) {
        const cSelfParam = concreteSig.params[0];
        if (cSelfParam !== undefined) {
          const cSelfTid = this.checker.internerRef.intern(cSelfParam.ty);
          const cSelfLayout = this.layout.layoutOf(cSelfTid);
          const cSelfCType = cSelfLayout.cTypeName;
          if (cSelfCType.endsWith("*") || cSelfCType === "void*") {
            selfArg = `(${cSelfCType})_self`;
          } else {
            selfArg = `*((${cSelfCType}*)_self)`;
          }
        }
      }

      emitter.beginBlock(
        `static inline __attribute__((unused)) ${retCType} ${trampolineName}(${paramDecls.join(", ")})`,
      );
      const argsStr: string = forwardArgs.length > 0 ? `, ${forwardArgs.join(", ")}` : "";
      const callExpr: string = `${mangledConcreteFn}(${selfArg}${argsStr})`;
      if (hasRet) {
        if (retCType !== concreteRetCType && retCType !== "void") {
          if (
            (retCType.endsWith("*") || retCType === "void*") &&
            (concreteRetCType.endsWith("*") || concreteRetCType === "void*")
          ) {
            emitter.appendLine(`return (${retCType})${callExpr};`);
          } else {
            emitter.appendLine(`${concreteRetCType} _res = ${callExpr};`);
            emitter.appendLine(`return *((${retCType}*)&_res);`);
          }
        } else {
          emitter.appendLine(`return ${callExpr};`);
        }
      } else {
        emitter.appendLine(`${callExpr};`);
      }
      emitter.endBlock();

      trampolineNames.push(trampolineName);
      this.trampolineCount += 1;
    }
    // Emit the vtable instance with external linkage (not `static`).
    // Coercion sites in other translation units take the address of
    // this symbol when building an `any Interface` fat pointer
    // (Master Plan §17.8). Trampolines remain `static` in this TU —
    // only the vtable instance itself is cross-TU visible. Include the
    // interface's module path in the instance name to avoid collisions
    // when two different modules define interfaces with the same
    // source name (e.g. `external_a.ExtService` and
    // `external_b.ExtService` both named `ExtService`).
    const interfaceModulePath: string = this.modulePathOf(pair.interfaceDefId);
    const vtableInstance: string = mangleVtableInstanceName(
      interfaceModulePath,
      concreteName,
      interfaceName,
    );
    if (trampolineNames.length === 0) {
      emitter.appendLine(
        `const ${vtableTypeName} ${vtableInstance} __attribute__((unused)) = { 0 };`,
      );
    } else {
      emitter.appendLine(`const ${vtableTypeName} ${vtableInstance} __attribute__((unused)) = {`);
      emitter.pushIndent();
      for (const tn of trampolineNames) {
        emitter.appendLine(`${tn},`);
      }
      emitter.popIndent();
      emitter.appendLine("};");
    }
    this.vtableCount += 1;
  }

  /**
   * Look up the module path for a DefId.
   *
   * First consults the {@link NamespaceResolver} callback (the
   * canonical source: returns the full module namespace path like
   * `"core.meta.ast"`). Falls back to the legacy lookup of walking
   * the `SymbolEntry.parentModule` chain if the callback returns
   * `undefined`.
   */
  private modulePathOf(defId: DefId): string {
    const resolved: string | undefined = this.namespaceResolver(defId);
    if (resolved !== undefined) {
      return resolved;
    }
    const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
    if (entry === undefined) {
      return "_anon";
    }
    if (entry.parentModule !== null) {
      const parentEntry: SymbolEntry | undefined = this.defTable.lookup(entry.parentModule);
      if (parentEntry !== undefined) {
        return parentEntry.name;
      }
    }
    return entry.name;
  }

  /**
   * The total number of trampolines emitted.
   */
  public get emittedTrampolineCount(): number {
    return this.trampolineCount;
  }

  /**
   * The total number of vtable instances emitted.
   */
  public get emittedVtableCount(): number {
    return this.vtableCount;
  }
}

/**
 * Emit the vtable typedef for a single interface declaration.
 *
 * Per §17.8 #1, the vtable is a struct of function pointers, one per
 * interface method. The self parameter is strictly erased to
 * `const void*` (ref) or `void*` (mut).
 *
 * @param emitter         - The C emitter to write to.
 * @param defTable        - The DefTable.
 * @param checker         - The signature checker.
 * @param interfaceDefId  - The interface's DefId.
 * @param namespaceResolver - Optional callback that resolves a DefId
 *                             to its enclosing module's namespace.
 * @param layout           - Optional CTypeLayout helper.
 */
export function emitInterfaceVtableTypedef(
  emitter: CEmitter,
  defTable: DefTable,
  checker: SignatureChecker,
  interfaceDefId: DefId,
  namespaceResolver: NamespaceResolver = () => undefined,
  layout: CTypeLayout | null = null,
): void {
  const entry: SymbolEntry | undefined = defTable.lookup(interfaceDefId);
  if (entry === undefined) {
    return;
  }
  const resolvedNs: string | undefined = namespaceResolver(interfaceDefId);
  const modulePath: string =
    resolvedNs ??
    (() => {
      if (entry.parentModule !== null) {
        const parentEntry: SymbolEntry | undefined = defTable.lookup(entry.parentModule);
        if (parentEntry !== undefined) {
          return parentEntry.name;
        }
      }
      return entry.name;
    })();
  const vtableTypeName: string = mangleVtableTypeName(modulePath, entry.name);
  const existentialTypeName: string = mangleExistentialTypeName(modulePath, entry.name);
  const sig: Signature = checker.signatureOf(interfaceDefId);
  emitter.appendBlank();
  emitter.appendComment(`Interface vtable: ${modulePath}::${entry.name}`);
  emitter.appendLine(`typedef struct ${existentialTypeName}_s ${existentialTypeName};`);
  if (sig.fields.length === 0) {
    emitter.appendLine(`typedef struct { int _unused; } ${vtableTypeName};`);
  } else {
    emitter.beginBlock(`typedef struct ${vtableTypeName}_s`);
    for (const field of sig.fields) {
      const methodName: string = sanitizeCIdent(field.name);
      const fieldRepr: TypeRepr = field.ty;
      let retCType = "void";
      const paramCTypes: string[] = ["void* _self"];
      if (layout !== null && fieldRepr.kind === "Fn") {
        const retLayout = layout.layoutOf(fieldRepr.ret);
        retCType = retLayout.cTypeName === "aster_void_t" ? "void" : retLayout.cTypeName;
        if (fieldRepr.raises.length > 0) {
          const errLayout = layout.layoutOf(fieldRepr.raises[0]!);
          retCType = mangleResultTypeName(retLayout.cTypeName, errLayout.cTypeName);
        }
        for (let i = 1; i < fieldRepr.params.length; i++) {
          const paramTypeId: TypeId | undefined = fieldRepr.params[i];
          if (paramTypeId !== undefined) {
            const pLayout = layout.layoutOf(paramTypeId);
            paramCTypes.push(`${pLayout.cTypeName} _p${i}`);
          }
        }
      }
      emitter.appendLine(
        `${retCType} (*${methodName})(${paramCTypes.join(", ")}); /* ${field.name} */`,
      );
    }
    emitter.endBlockWith(` ${vtableTypeName};`);
  }
  // Emit the existential fat-pointer typedef.
  emitter.beginBlock(`typedef struct ${existentialTypeName}_s`);
  emitter.appendLine(`void* _data;`);
  emitter.appendLine(`const ${vtableTypeName}* _vtable;`);
  emitter.endBlockWith(` ${existentialTypeName};`);
}
