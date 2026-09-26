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
import { notFound, type NotFound, type LookupResult, ok } from "../common/Result";
import type { NamespaceResolver, FunctionNameMangler } from "./CExprLowering";
import type { CTypeLayout } from "./CTypeLayout";
import {
  mangleVtableTypeName,
  mangleExistentialTypeName,
  mangleTrampolineName,
  mangleVtableInstanceName,
  mangleResultTypeName,
  escapeUnderscoreRuns,
} from "./CMangler";
import { sanitizeCIdent } from "./CTypeLayout";
import { getSharedIntrinsicRegistry, type IntrinsicRegistry } from "./IntrinsicRegistry";
import type { CodegenIceReporter } from "./CodegenIce";
import {
  CHECKED_ARITH_INTRINSICS,
  isFloatOperandType,
  lowerCheckedArithHelper,
  valueTypeIdOf,
} from "./CheckedArith";

/**
 * A single (ConcreteType, Interface) conformance pair awaiting vtable
 * emission.
 *
 * The codegen orchestrator collects one of these per `conform` block
 * in the source program. The vtable builder emits the trampoline
 * functions and the static vtable instance for each pair.
 *
 * `ownerNamespace` is the namespace of the module that DECLARES the
 * conformance (the `conform` block's own module). Emission
 * is ownership-scoped: a pair is emitted only into its owner module's
 * translation unit, so a root-package TU can never steal a
 * dependency-owned vtable definition (whose trampolines call method
 * symbols only the owner TU defines). Module TU emission order is
 * nondeterministic (async resolution order), so without ownership the
 * same build could link or fail at the linker run-to-run.
 */
export interface ConformancePair {
  /** The DefId of the concrete type (struct, enum, union, etc.). */
  readonly concreteDefId: DefId;
  /** The DefId of the interface. */
  readonly interfaceDefId: DefId;
  /** Namespace of the module that declares this conformance. */
  readonly ownerNamespace: string;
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
   * Mangled vtable-instance symbols DEFINED by emission so far, in
   * emission order (§17.8 external-linkage `const` instances).
   *
   * The §18.5 item 5 artifact manifest records these per emitting
   * package: a reuse build marks a re-registered pair whose instance
   * already lives inside a reused package's `.o` as emitted, so the
   * fresh translation units never duplicate the definition.
   */
  private readonly emittedInstanceSymbols: string[] = [];
  /**
   * The shared intrinsic-emission registry (§17.20). Consulted by
   * {@link emitPair} when a concrete conformance method carries an
   * `@intrinsic("…")` attribute, so the trampoline body emits the
   * intrinsic operation inline rather than naming a non-existent
   * standalone function (the `@intrinsic` body is a `panic` stub that
   * the C-emitter intercepts only at direct call sites — the
   * trampoline must therefore inline the same operation).
   */
  private readonly intrinsics: IntrinsicRegistry;

  /**
   * Optional fatal-ICE reporter (CodegenIce contract). Fired when an
   * `@intrinsic` arithmetic trampoline cannot resolve a checked-helper
   * operand type — emitting the registry's raw operator would be the
   * exact silent-wrong-arithmetic class, so §17.20's
   * no-fallback rule applies: fail closed.
   */
  private readonly reportFatal: CodegenIceReporter | null;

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
   * @param reportFatal - Optional fatal-ICE reporter (CodegenIce contract:
   *   halt immediately, write no translation units). Consulted when an
   *   `@intrinsic` arithmetic trampoline cannot resolve a checked-helper
   *   operand type — §17.20 forbids a silent raw-operator fallback.
   */
  public constructor(
    defTable: DefTable,
    checker: SignatureChecker,
    namespaceResolver: NamespaceResolver = () => undefined,
    layout: CTypeLayout | null = null,
    functionNameMangler: FunctionNameMangler | null = null,
    extendInstanceMethods: ReadonlyMap<string, DefId> = new Map(),
    reportFatal: CodegenIceReporter | null = null,
  ) {
    this.defTable = defTable;
    this.checker = checker;
    this.namespaceResolver = namespaceResolver;
    this.layout = layout;
    this.functionNameMangler = functionNameMangler;
    this.extendInstanceMethods = extendInstanceMethods;
    this.reportFatal = reportFatal;
    this.intrinsics = getSharedIntrinsicRegistry();
  }

  /**
   * Register a single conformance pair for subsequent vtable emission.
   *
   * @param concreteDefId - The concrete type's DefId.
   * @param interfaceDefId - The interface's DefId.
   * @param ownerNamespace - Namespace of the module declaring the
   *   conformance (emission ownership).
   */
  public registerConformance(
    concreteDefId: DefId,
    interfaceDefId: DefId,
    ownerNamespace: string,
  ): void {
    const key: string = `${concreteDefId}|${interfaceDefId}`;
    if (this.emitted.has(key)) {
      return;
    }
    for (const p of this.pairs) {
      if (p.concreteDefId === concreteDefId && p.interfaceDefId === interfaceDefId) {
        // Already registered — the first registration owns emission.
        return;
      }
    }
    this.pairs.push({ concreteDefId, interfaceDefId, ownerNamespace });
  }

  /**
   * Mark a conformance pair as already DEFINED outside this session's
   * translation units (Master Plan §18.5 item 5).
   *
   * Used when a reuse build proves the pair's vtable instance lives
   * inside a reused package's object file: `emitPair` then skips the
   * definition (no duplicate symbol at link time) while `pairs`
   * registration, `vtableInstanceName` lookups, and the workspace
   * header's `extern` declaration keep working.
   *
   * @param concreteDefId  - The concrete type's DefId.
   * @param interfaceDefId - The interface's DefId.
   */
  public markPairExternallyEmitted(concreteDefId: DefId, interfaceDefId: DefId): void {
    this.emitted.add(`${concreteDefId}|${interfaceDefId}`);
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
   * @returns `LookupResult<string>` — succeeds with the mangled vtable-instance
   *          identifier, or fails with `NotFound` when no such conformance
   *          was registered.
   */
  public vtableInstanceName(concreteDefId: DefId, interfaceDefId: DefId): LookupResult<string> {
    const key: string = `${concreteDefId}|${interfaceDefId}`;
    const registered: boolean = this.pairs.some(
      (p: ConformancePair): boolean => `${p.concreteDefId}|${p.interfaceDefId}` === key,
    );
    if (!registered) {
      return notFound<string>();
    }
    const concreteEntry: SymbolEntry | undefined = this.defTable.lookup(concreteDefId);
    const interfaceEntry: SymbolEntry | undefined = this.defTable.lookup(interfaceDefId);
    if (concreteEntry === undefined || interfaceEntry === undefined) {
      return notFound<string>();
    }
    return ok<string, NotFound>(
      mangleVtableInstanceName(
        this.modulePathOf(interfaceDefId),
        sanitizeCIdent(concreteEntry.name),
        sanitizeCIdent(interfaceEntry.name),
      ),
    );
  }

  /**
   * Emit all vtables and trampolines OWNED by the given module into the
   * given emitter.
   *
   * Emits, for each (concrete, interface) pair owned by
   * `ownerNamespace`:
   *
   *  1. The vtable typedef (if not already emitted for this interface).
   *  2. A static trampoline function per interface method.
   *  3. The vtable instance in `.rodata` with external linkage so
   *     existential coercion sites in other TUs can take its address
   *     (Master Plan §17.8).
   *
   * Pairs owned by OTHER modules are skipped here and emitted into
   * their own module's translation unit. The concrete-method symbols a
   * trampoline calls are defined by the owner module's TU; emitting a
   * dependency-owned pair into a foreign TU references symbols that TU
   * never defines (and may be pruned from the dependency's own
   * runtime-closure computation), which is a nondeterministic link
   * failure whose direction depends on module emission order.
   *
   * @param emitter - The C emitter to write to.
   * @param ownerNamespace - Namespace of the module whose pairs to emit.
   */
  public emitAll(emitter: CEmitter, ownerNamespace: string): void {
    for (const pair of this.pairs) {
      if (pair.ownerNamespace !== ownerNamespace) {
        continue;
      }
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
    // Generic operator interfaces (`Add[Rhs]` + associated `Output`) are
    // unspecialized templates. Do not emit trampolines that would demand
    // C layout of unsubstituted associated types (Master Plan §15.4 /
    // §17.8). Operator calls lower to mangled concrete methods.
    if (this.layout !== null && !this.layout.interfaceVtableIsCRepresentable(interfaceSig)) {
      return;
    }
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
      // Dereferenced-value argument forms for `@intrinsic` trampolines
      // (§17.20): intrinsic callbacks operate on values, so each param's
      // pointer is dereferenced to the pointee. Parallel to
      // {@link forwardArgs} which carries the C call-site forms (which
      // may be pointers for `ref T` params).
      const intrinsicFwdArgs: string[] = [];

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
          : // §19 uniqueness: escape each component of the fallback
            // composition so a `__`-run inside a user identifier cannot
            // forge a separator (matches the wired-mangler discipline).
            `_aster_${concreteModulePath
              .split(/\.|::/)
              .map((s) => escapeUnderscoreRuns(s))
              .join(
                "__",
              )}__${escapeUnderscoreRuns(concreteName)}__${escapeUnderscoreRuns(methodName)}`;

      if (this.layout !== null && fieldRepr.kind === "Fn") {
        const retCTypeName = this.layout.vtableOperandCType(fieldRepr.ret);
        if (!retCTypeName.ok) {
          continue;
        }
        if (retCTypeName.value !== "void" || fieldRepr.raises.length > 0) {
          retCType = retCTypeName.value;
          if (fieldRepr.raises.length > 0) {
            const errCTypeName = this.layout.vtableOperandCType(fieldRepr.raises[0]!);
            if (!errCTypeName.ok) {
              continue;
            }
            const retLayoutName: string =
              retCTypeName.value === "void" ? "aster_void_t" : retCTypeName.value;
            retCType = mangleResultTypeName(retLayoutName, errCTypeName.value);
          }
          hasRet = true;
        }
        for (let i = 1; i < fieldRepr.params.length; i++) {
          const paramTypeId: TypeId | undefined = fieldRepr.params[i];
          if (paramTypeId !== undefined) {
            const pCType = this.layout.vtableOperandCType(paramTypeId);
            if (!pCType.ok) {
              continue;
            }
            const pLayoutCType: string = pCType.value;
            paramDecls.push(`${pLayoutCType} _p${i}`);
            let fArg = `_p${i}`;
            // The dereferenced-value form of the argument, for
            // `@intrinsic` trampolines (§17.20). Intrinsic callbacks
            // operate on VALUES, so `ref T` params (which arrive as
            // pointers) must be dereferenced to the pointee before
            // being passed to the registry callback. The pointee type
            // is the concrete param's C type with any trailing `*`
            // stripped (e.g. `float*` → `float`).
            let intrinsicArg = `_p${i}`;
            if (concreteSig !== null && i < concreteSig.params.length) {
              const cParam = concreteSig.params[i];
              if (cParam !== undefined) {
                const cParamTid = this.checker.internerRef.intern(cParam.ty);
                const cParamLayout = this.layout.layoutOf(cParamTid);
                const cParamCType = cParamLayout.cTypeName;
                const pointee: string = cParamCType.endsWith("*")
                  ? cParamCType.slice(0, -1)
                  : cParamCType;
                intrinsicArg = pointee !== "void" ? `(*(${pointee}*)_p${i})` : `(*(void**)_p${i})`;
                if (cParamCType !== pLayoutCType) {
                  if (cParamCType.endsWith("*")) {
                    fArg = `(${cParamCType})_p${i}`;
                  } else {
                    fArg = `*((${cParamCType}*)_p${i})`;
                  }
                }
              }
            }
            forwardArgs.push(fArg);
            intrinsicFwdArgs.push(intrinsicArg);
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
      // The concrete self C type (stripped of any trailing `*` so it
      // names the pointee type). Used by the {@link buildIntrinsicSelfArg}
      // path below to emit a dereferenced lvalue for `@intrinsic`
      // trampolines — the intrinsic callbacks operate on values, not
      // pointers, so the trampoline must dereference `void* _self`.
      let concreteSelfCType: string | null = null;
      if (concreteSig !== null && concreteSig.params.length > 0 && this.layout !== null) {
        const cSelfParam = concreteSig.params[0];
        if (cSelfParam !== undefined) {
          const cSelfTid = this.checker.internerRef.intern(cSelfParam.ty);
          const cSelfLayout = this.layout.layoutOf(cSelfTid);
          const cSelfCType = cSelfLayout.cTypeName;
          concreteSelfCType = cSelfCType.endsWith("*") ? cSelfCType.slice(0, -1) : cSelfCType;
          if (cSelfCType.endsWith("*") || cSelfCType === "void*") {
            selfArg = `(${cSelfCType})_self`;
          } else {
            selfArg = `*((${cSelfCType}*)_self)`;
          }
        }
      }

      emitter.beginBlock(
        `static inline ASTER_UNUSED ${retCType} ${trampolineName}(${paramDecls.join(", ")})`,
      );
      const argsStr: string = forwardArgs.length > 0 ? `, ${forwardArgs.join(", ")}` : "";
      // Spec §17.20: `@intrinsic("…")` conformance methods (generated by
      // `core.ops.impls.aster`) have a `panic` stub body that the C-emitter
      // intercepts ONLY at direct call sites. The standalone mangled
      // function is therefore never emitted, and a trampoline that names it
      // produces an undefined reference at link time. When the concrete
      // method carries an `@intrinsic` attribute, inline the operation via
      // the {@link IntrinsicRegistry} instead — this fills the vtable slot
      // with a valid C expression and eliminates the undefined reference.
      const intrinsicName: string | undefined =
        concreteSig !== null ? this.findIntrinsicName(concreteSig) : undefined;
      let callExpr: string;
      if (intrinsicName !== undefined && concreteSig !== null) {
        const intrinsicCallback = this.intrinsics.lookup(intrinsicName);
        if (intrinsicCallback !== undefined) {
          // Build a dereferenced self lvalue so both binary ops (return
          // a value) and compound-assignment ops (mutate in place)
          // produce valid C. The pointee type is `concreteSelfCType`
          // (the self param's type with any trailing `*` stripped).
          const pointee: string =
            concreteSelfCType !== null && concreteSelfCType !== "void" ? concreteSelfCType : "void";
          const intrinsicSelf: string =
            pointee !== "void" ? `(*(${pointee}*)_self)` : `(*(void**)_self)`;
          const intrinsicArgs: readonly string[] = [intrinsicSelf, ...intrinsicFwdArgs];
          // §17.11 / §17.20 no-fallback: arithmetic operator
          // intrinsics MUST dispatch through the shared checked-helper
          // lowering BEFORE the registry callback — the registry emits raw
          // C operators (no overflow/div/shift traps) and 64-bit-hardcoded
          // wrap casts for `+%`/`-%`/`*%`, both silent-wrong for integer
          // widths (i128/u128 included) when reached through an existential
          // vtable slot. The operand VALUE TypeIds come from the CONCRETE
          // method's signature (self + params), borrow/pointer-stripped.
          const checkedRes: LookupResult<string> | null =
            this.layout !== null && CHECKED_ARITH_INTRINSICS.has(intrinsicName)
              ? this.lowerCheckedTrampolineArith(intrinsicName, concreteSig, intrinsicArgs)
              : null;
          if (checkedRes !== null) {
            if (checkedRes.ok) {
              callExpr = checkedRes.value;
            } else {
              // No dedicated integer helper for the operand type. The ONLY
              // legitimate registry fall-through is a float operand (IEEE
              // semantics; §17.11 mandates traps for integer arithmetic
              // only). Anything else is the silent-wrong-arithmetic class —
              // fail closed per the CodegenIce contract.
              const selfRepr = concreteSig.params[0]?.ty;
              const isFloat: boolean =
                selfRepr !== undefined &&
                isFloatOperandType(
                  this.checker.internerRef,
                  valueTypeIdOf(
                    this.checker.internerRef,
                    this.checker.internerRef.intern(selfRepr),
                  ),
                );
              if (!isFloat) {
                this.reportFatal?.(
                  "F0904",
                  `vtable trampoline for @intrinsic("${intrinsicName}") cannot resolve a checked-helper operand type (§17.20 no fallback)`,
                );
              }
              callExpr = intrinsicCallback(intrinsicArgs);
            }
          } else {
            callExpr = intrinsicCallback(intrinsicArgs);
          }
        } else {
          // Unknown intrinsic: fall back to the mangled call. This will
          // fail at link time if the vtable slot is ever instantiated,
          // surfacing the missing intrinsic registration loudly.
          callExpr = `${mangledConcreteFn}(${selfArg}${argsStr})`;
        }
      } else {
        callExpr = `${mangledConcreteFn}(${selfArg}${argsStr})`;
      }
      if (hasRet) {
        if (retCType !== concreteRetCType && retCType !== "void") {
          if (
            (retCType.endsWith("*") || retCType === "void*") &&
            (concreteRetCType.endsWith("*") || concreteRetCType === "void*")
          ) {
            emitter.appendLine(`return (${retCType})${callExpr};`);
          } else {
            // Type-erased return conversion: the interface method's
            // return type (retCType, e.g. `void*`) differs from the
            // concrete method's return type (concreteRetCType, e.g.
            // `int8_t`). The previous pattern
            //   `concreteRetCType _res = callExpr; return *((retCType*)&_res);`
            // was undefined behavior when sizeof(concreteRetCType) <
            // sizeof(retCType): the dereference read sizeof(retCType)
            // bytes from a stack local that only held
            // sizeof(concreteRetCType) initialized bytes, leaking
            // uninitialized stack data into the returned value.
            //
            // The well-defined conversion is a zero-initialized union
            // of the two types: the union is max(sizeof(concreteRetCType),
            // sizeof(retCType)) bytes, all initially zero. Writing the
            // concrete return value sets the first sizeof(concreteRetCType)
            // bytes; the remaining bytes stay zero. Reading the retCType
            // field returns a value whose low bytes are the concrete
            // return value and whose high bytes are zero — which is what
            // the caller's `((ConcreteRetT)void_ptr)` cast expects.
            //
            // Per master plan §17.8, the type-erased vtable model
            // assumes return values fit in a register (pointer-sized).
            // If a future method returns a composite larger than
            // `void*`, the union will be sizeof(composite) bytes and
            // the high bytes of the returned `void*` will be zero —
            // the caller's extraction cast must be updated separately.
            emitter.appendLine(`union { ${concreteRetCType} _v; ${retCType} _p; } _res_u = {0};`);
            emitter.appendLine(`_res_u._v = ${callExpr};`);
            emitter.appendLine(`return _res_u._p;`);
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
      emitter.appendLine(`const ${vtableTypeName} ${vtableInstance} ASTER_UNUSED = { 0 };`);
    } else {
      emitter.appendLine(`const ${vtableTypeName} ${vtableInstance} ASTER_UNUSED = {`);
      emitter.pushIndent();
      for (const tn of trampolineNames) {
        emitter.appendLine(`${tn},`);
      }
      emitter.popIndent();
      emitter.appendLine("};");
    }
    this.emittedInstanceSymbols.push(vtableInstance);
    this.vtableCount += 1;
  }

  /**
   * The mangled vtable-instance symbols DEFINED by emission so far, in
   * emission order (see the field doc for the §18.5 item 5 consumer).
   *
   * @returns The emitted instance symbol names.
   */
  public get definedInstanceSymbols(): readonly string[] {
    return this.emittedInstanceSymbols;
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

  /**
   * Attempt the §17.11 checked-helper lowering for an arithmetic
   * `@intrinsic` trampoline body (single-dispatch rule).
   *
   * Builds the operand VALUE TypeIds from the CONCRETE method's
   * signature — `params[0]` is the self operand, `params[i]` the i-th
   * argument — borrow/pointer-stripped via {@link valueTypeIdOf} so the
   * helper width is selected from the value type, not the `ref T` C
   * pointer form the conformance signature declares.
   *
   * @param intrinsicName - The `@intrinsic("…")` token (an arithmetic
   *   operator — the caller has checked {@link CHECKED_ARITH_INTRINSICS}).
   * @param concreteSig   - The concrete method's signature.
   * @param args          - The dereferenced value arguments (self first).
   * @returns The checked helper expression, or `NotFound` when no
   *   dedicated integer helper exists for the operand type (the caller
   *   then applies the float-only registry fall-through, else fails
   *   closed).
   */
  private lowerCheckedTrampolineArith(
    intrinsicName: string,
    concreteSig: Signature,
    args: readonly string[],
  ): LookupResult<string> {
    // `this.layout` is non-null at every call site (guarded by the
    // caller), but the helper requires it directly.
    if (this.layout === null) {
      return notFound<string>();
    }
    const argTypeIds: TypeId[] = [];
    for (let i = 0; i < args.length; i++) {
      // `ParamInfo.ty` is the canonical `TypeRepr`; intern it to the
      // TypeId the helper dispatch operates on.
      const paramRepr = concreteSig.params[i]?.ty;
      if (paramRepr === undefined) {
        return notFound<string>();
      }
      const paramTid: TypeId = this.checker.internerRef.intern(paramRepr);
      argTypeIds.push(valueTypeIdOf(this.checker.internerRef, paramTid));
    }
    return lowerCheckedArithHelper(
      this.checker.internerRef,
      this.layout,
      intrinsicName,
      args,
      argTypeIds,
    );
  }

  /**
   * Find the `@intrinsic("…")` attribute's string value in a concrete
   * conformance method's signature.
   *
   * Mirrors {@link CExprLowering.findIntrinsicName} so the vtable builder
   * can decide whether to inline an intrinsic operation in the trampoline
   * body (Spec §17.20) or emit a forwarding call to the mangled concrete
   * function.
   *
   * @param sig - The concrete method's signature.
   * @returns The intrinsic name, or `undefined` if not annotated.
   */
  private findIntrinsicName(sig: Signature): string | undefined {
    const intrinsicAttr = sig.attributes.find((a) => a.name === "intrinsic" && a.args.length > 0);
    if (intrinsicAttr === undefined) {
      const noAttr: string | undefined = undefined;
      return noAttr;
    }
    const arg = intrinsicAttr.args[0];
    if (arg === undefined || arg.kind !== "StringLit") {
      const notStr: string | undefined = undefined;
      return notStr;
    }
    return arg.value;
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
  if (layout !== null && !layout.interfaceVtableIsCRepresentable(sig)) {
    emitter.appendLine(`typedef struct ${vtableTypeName}_s ${vtableTypeName};`);
    emitter.beginBlock(`typedef struct ${existentialTypeName}_s`);
    emitter.appendLine(`void* _data;`);
    emitter.appendLine(`const ${vtableTypeName}* _vtable;`);
    emitter.endBlockWith(` ${existentialTypeName};`);
    return;
  }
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
        const retName = layout.vtableOperandCType(fieldRepr.ret);
        if (!retName.ok) {
          continue;
        }
        retCType = retName.value;
        if (fieldRepr.raises.length > 0) {
          const errName = layout.vtableOperandCType(fieldRepr.raises[0]!);
          if (!errName.ok) {
            continue;
          }
          const retLayoutName: string = retName.value === "void" ? "aster_void_t" : retName.value;
          retCType = mangleResultTypeName(retLayoutName, errName.value);
        }
        for (let i = 1; i < fieldRepr.params.length; i++) {
          const paramTypeId: TypeId | undefined = fieldRepr.params[i];
          if (paramTypeId !== undefined) {
            const pName = layout.vtableOperandCType(paramTypeId);
            if (!pName.ok) {
              continue;
            }
            paramCTypes.push(`${pName.value} _p${i}`);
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
