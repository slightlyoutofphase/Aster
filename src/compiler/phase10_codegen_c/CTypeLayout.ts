/**
 * @file CTypeLayout.ts
 * @module asterc.phase10_codegen_c.ctypelayout
 *
 * C type layout computation (Master Plan §16.2, §17.1, §17.2, §17.3,
 * §17.4, §17.5, §17.6, §17.7, §17.8, §17.10, §17.17, §17.22, §17.23).
 *
 * The {@link CTypeLayout} class is the codegen's authoritative source of
 * truth for "what C type name corresponds to this Aster {@link TypeId},
 * and what is its size, alignment, and ZST status?"
 *
 * The layout is computed lazily on first demand for each `TypeId` and
 * cached for the lifetime of the codegen. Recursive type cycles are
 * handled by emitting incomplete struct types in the forward-declaration
 * pass and complete struct types in the definition pass.
 *
 * The layout depends on the {@link SignatureChecker} (for struct/enum/
 * union field metadata) and the {@link TypeInterner} (for structural
 * type inspection). It does NOT depend on the MIR — MIR types are
 * already canonicalized `TypeId`s by Phase 5.
 */

import type { TypeId, TypeRepr, PrimitiveType, TypeInterner, AssocBound } from "../common/Types";
import { makeTypeId } from "../common/Types";
import type { DefId, SymbolEntry } from "../common/Symbol";
import type { DefTable } from "../phase4_resolve/DefTable";
import type { MetaValue } from "../phase6_meta_ctfe/MetaVm";
import {
  type SignatureChecker,
  type Signature,
  type FieldInfo,
  type LayoutInfo,
  signatureHasCAbiLayout,
} from "../phase5_signature_type/SignatureCheck";
import type { CodegenIceReporter } from "./CodegenIce";
import { lengthExceedsExactRange } from "../common/LengthGuard";
import { ok, notFound, type LookupResult, type NotFound } from "../common/Result";
import {
  mangleTypeNameWithArgs,
  mangleName,
  mangleEnumTagName,
  mangleSpanTypeName,
  mangleArrayTypeName,
  mangleTupleTypeName,
  mangleSumTypeName,
  mangleMutBypassTypeName,
  mangleTaskTypeName,
  mangleMaybeTypeName,
  mangleResultTypeName,
  mangleOpaqueTypeName,
  mangleVtableTypeName,
  mangleExistentialTypeName,
  sanitizeSegment,
} from "./CMangler";

/**
 * The computed C-level metadata for a single Aster {@link TypeId}.
 *
 * The {@link CTypeLayout} produces one `CTypeRecord` per `TypeId` on
 * first demand. The record is then cached for the lifetime of the
 * codegen so all subsequent references resolve in O(1).
 */
export interface CTypeRecord {
  /** The Aster `TypeId` this record describes. */
  readonly typeId: TypeId;
  /** The Aster `TypeRepr` for `typeId` (cached for convenience). */
  readonly repr: TypeRepr;
  /** The C type name (e.g. `aster_Point_t`, `int32_t`, `aster_text_t`). */
  readonly cTypeName: string;
  /** Whether the type is a Zero-Sized Type (ZST). */
  readonly isZst: boolean;
  /**
   * Whether the type requires a `typedef` declaration in the prelude.
   *
   * Primitive types (`int32_t`, etc.) and pointer types do NOT require
   * a typedef — they are already valid C type expressions. Structs,
   * enums, unions, spans, arrays, tuples, sums, etc. require a typedef
   * that the codegen must emit before any function body that uses them.
   */
  readonly requiresTypedef: boolean;
  /**
   * The C declaration text for the typedef, or `null` if no typedef is
   * required. Emitted exactly once per `TypeId` in the prelude.
   */
  readonly typedefText: string | null;
  /**
   * The estimated size in bytes, or `0` for ZSTs and types whose size
   * cannot be statically determined (e.g. opaque types in external
   * modules).
   */
  readonly sizeOf: number;
  /**
   * The estimated alignment in bytes, or `1` for ZSTs and types whose
   * alignment cannot be statically determined.
   */
  readonly alignOf: number;
}

/**
 * The C type-layout computer.
 *
 * Constructed once per compilation, shared across all module codegens.
 * The computer consults the {@link TypeInterner} and the
 * {@link SignatureChecker} to resolve each `TypeId` into its
 * {@link CTypeRecord}.
 *
 * Recursive type cycles (e.g. `struct Node { next: ptr Node }`) are
 * handled by emitting incomplete struct forward declarations first,
 * then complete struct definitions. The forward declaration is emitted
 * as `typedef struct aster_Node_s aster_Node_t;` and the definition as
 * `struct aster_Node_s { ... };` followed by the typedef.
 */
export class CTypeLayout {
  /** The type interner. */
  private readonly interner: TypeInterner;
  /** The signature checker (for struct/enum/union field metadata). */
  private readonly checker: SignatureChecker;
  /** The DefTable (for resolving DefId → source name). */
  private readonly defTable: DefTable;
  /** The map of CTFE-resolved constant values, keyed by DefId. */
  private readonly constValues: Map<number, MetaValue> | undefined;
  /**
   * Optional namespace resolver (DefId → module path), provided by
   * CCodegen.buildDefIdNamespaceIndex(). Used by modulePathOf() to
   * produce the same namespace-qualified names as CCodegen for vtable
   * and existential typedefs. Falls back to the DefTable parentModule
   * chain when undefined or when the lookup misses.
   */
  private readonly namespaceResolver: ((defId: DefId) => string | undefined) | undefined;
  /**
   * Optional ICE reporter. `layoutOf` of `Error`, unsubstituted
   * `TypeVar`, or associated-type / generic-param / `Self` / `Nat`
   * Opaque is always `F0906` / `F0907` (Master Plan §17).
   * There is no header/vtable exemption: if C is demanded for those
   * types, codegen is incomplete and must ICE.
   */
  private readonly ice: CodegenIceReporter | undefined;
  /** The cache of computed CTypeRecords, keyed by TypeId numeric value. */
  private readonly cache: Map<number, CTypeRecord> = new Map();
  /**
   * The set of TypeIds currently being computed (for recursive cycle
   * detection). When a cycle is detected, an incomplete forward
   * declaration is emitted and the type's `cTypeName` is returned
   * immediately.
   */
  private readonly inProgress: Set<number> = new Set();
  /**
   * The set of struct/enum/union `DefId`s currently being laid out
   * by `layoutStruct` / `layoutEnum` / `layoutUnion`.
   *
   * This is consulted by `layoutOpaque` to detect the case where an
   * `Opaque<X>` placeholder (left in a struct field's `Fn`-typed
   * parameter by Phase 5's recursive-resolution placeholder leak)
   * refers back to a struct/enum/union that is mid-layout at this
   * very moment. Without this check, `layoutOpaque` would re-dispatch
   * into the same struct's `layoutStruct` call, which would recurse
   * via the `Fn` field back into `layoutOpaque` — terminating only
   * when the inner `Fn` TypeId hits the non-aggregate fallback in
   * `makeForwardPlaceholder` and returns `void*`. The result is an
   * imprecise `void*` field type instead of the precise `Fn`
   * typedef.
   *
   * When the cycle is detected, `layoutOpaque` returns a placeholder
   * `CTypeRecord` whose `cTypeName` matches the struct's mangled name
   * (so the `Fn` typedef can reference it) but whose `requiresTypedef`
   * is `false` (so the full struct typedef is still emitted
   * afterward by the outer `layoutStruct` call).
   */
  private readonly defIdsInProgress: Set<DefId> = new Set();
  /**
   * The set of typedef cTypeNames that have been emitted so far.
   *
   * Used to ensure each typedef is emitted exactly once even if the
   * same cTypeName is produced by different TypeIds (e.g. an
   * Opaque-typed MutBypass[T] and a MutBypass-variant TypeRepr both
   * produce `aster_MutBypass_T_t`).
   */
  private readonly emittedTypedefs: Set<string> = new Set();
  /**
   * Human-readable layout walk for `F0906` / `F0907` messages
   * (aggregate name and field), so an unsubstituted hole names the
   * instantiation that demanded C layout.
   */
  private readonly layoutWalk: string[] = [];
  /**
   * Per-enum-TypeId record of which variants carry payload members,
   * recorded by {@link layoutEnum} while it emits the variant structs.
   *
   * This is the single source of truth for the union-membership rule:
   * a variant's `_data.<variant>` union member exists exactly when its
   * substituted payload contributes at least one non-ZST member. Drop
   * lowering and variant injection query it via
   * {@link enumVariantHasPayload} so no call site ever re-derives the
   * decision (the previous re-derivation laid out the RAW, unsubstituted
   * variant payload — an F0907 for any generic enum with payloads, and
   * inverted ZST semantics when a type argument is a ZST).
   */
  private readonly enumVariantPayloadFlags: Map<TypeId, boolean[]> = new Map();

  /**
   * Per-enum-TypeId variant struct typedef names (parallel to the enum's
   * signature field order), recorded by {@link layoutEnum} while the
   * variant structs are emitted — the same single-source-of-truth
   * discipline as {@link enumVariantPayloadFlags}. Consumed by the
   * variant-injection lowering to build the Master Plan §17.4 mandated
   * memset+tag+copy sequence (the payload store needs the variant
   * struct's typedef name for the whole-member copy).
   */
  private readonly enumVariantStructNames: Map<TypeId, string[]> = new Map();

  /**
   * Construct a `CTypeLayout`.
   *
   * @param interner          - The type interner.
   * @param checker           - The signature checker.
   * @param defTable          - The DefTable.
   * @param constValues       - Optional map of CTFE-resolved constant values.
   * @param namespaceResolver - Optional function resolving a DefId to its
   *                            module namespace path (e.g. `"core"`),
   *                            mirroring CCodegen.namespaceOf(). When
   *                            provided, modulePathOf() consults it first
   *                            so that vtable and existential typedef
   *                            names match CCodegen's emission.
   * @param ice               - Optional ICE reporter for `F0906`/`F0907`.
   */
  public constructor(
    interner: TypeInterner,
    checker: SignatureChecker,
    defTable: DefTable,
    constValues?: Map<number, MetaValue>,
    namespaceResolver?: (defId: DefId) => string | undefined,
    ice?: CodegenIceReporter,
  ) {
    this.interner = interner;
    this.checker = checker;
    this.defTable = defTable;
    this.constValues = constValues;
    this.namespaceResolver = namespaceResolver;
    this.ice = ice;
    this.emittedTypedefs.add("aster_span_uint8_t_t");
    this.emittedTypedefs.add("aster_text_t");
    this.emittedTypedefs.add("aster_bytes_t");
  }

  /**
   * Whether {@link layoutOf} would ICE because `typeId` is `Error`, an
   * unsubstituted `TypeVar`, or an associated-type / generic-param /
   * `Self` / `Nat` Opaque (Master Plan §17).
   *
   * Callers use this to skip unspecialized generic templates rather than
   * demanding C layout for types that are not C symbols. If layout is
   * still demanded, {@link layoutOf} ICEs.
   *
   * @param typeId - Type to inspect without computing C layout.
   * @returns `true` when the type is a codegen hole.
   */
  public isUnsubstitutedHole(typeId: TypeId): boolean {
    return this.isUnsubstitutedHoleId(typeId, new Set<number>());
  }

  /**
   * Whether `typeId` is an unspecialized generic template (TypeVar /
   * generic-param / associated-type / `Self` / `Nat`), as opposed to a
   * poisoned `{ kind: "Error" }` type.
   *
   * Templates are not C symbols (Master Plan §15.4). `Error` is not a
   * template: laying it out is `F0906`.
   *
   * @param typeId - Type to inspect without computing C layout.
   * @returns `true` when this is a generic template, not a C type.
   */
  public isGenericTemplateType(typeId: TypeId): boolean {
    return this.isGenericTemplateTypeId(typeId, new Set<number>());
  }

  /**
   * C type name for an interface-vtable operand (Master Plan §17.8).
   *
   * `Self` / `ref Self` / `ptr Self` erase to `void*` / `const void*`
   * without demanding layout (the existential ABI). Any associated
   * types (e.g. `Element` in `Maybe[Element]`) are also erased to `void*`.
   * Any other unsubstituted hole returns `null` so the caller can skip this
   * unspecialized interface template instead of emitting incorrect C.
   *
   * @param typeId - Method parameter, return, or `raises` type.
   * @returns The C type name, or `NotFound` when the type is not representable.
   */
  public vtableOperandCType(typeId: TypeId): LookupResult<string> {
    const erasedSelf: LookupResult<string> = this.vtableSelfEraseCType(typeId);
    if (erasedSelf.ok) {
      return erasedSelf;
    }
    const erasedAssoc: TypeId = this.eraseAssociatedTypesForVtable(typeId);
    if (this.isUnsubstitutedHole(erasedAssoc)) {
      return notFound<string>();
    }
    const record: CTypeRecord = this.layoutOf(erasedAssoc);
    return ok<string, NotFound>(record.cTypeName === "aster_void_t" ? "void" : record.cTypeName);
  }

  /**
   * Erase associated types in an interface method return/parameter type to `void*`.
   *
   * Per Master Plan §17.8, the type-erased vtable ABI erases abstract associated
   * types (such as `Element` in `Seq::next(self) -> Maybe[Element]`) to `void*`.
   *
   * @param typeId - The type to erase.
   * @returns The type with associated types replaced by `void*`.
   */
  public eraseAssociatedTypesForVtable(typeId: TypeId): TypeId {
    const repr = this.interner.resolve(typeId);
    switch (repr.kind) {
      case "TypeVar":
        return this.interner.intern({
          kind: "Ptr",
          inner: this.interner.intern({ kind: "Void" }),
        });
      case "Opaque": {
        const entry = this.defTable.lookup(repr.defId);
        if (
          entry !== undefined &&
          (entry.kind === "associatedType" || entry.kind === "genericParam")
        ) {
          return this.interner.intern({
            kind: "Ptr",
            inner: this.interner.intern({ kind: "Void" }),
          });
        }
        return typeId;
      }
      case "Ref":
        return this.interner.intern({
          kind: "Ref",
          inner: this.eraseAssociatedTypesForVtable(repr.inner),
          mutable: repr.mutable,
        });
      case "Ptr":
        return this.interner.intern({
          kind: "Ptr",
          inner: this.eraseAssociatedTypesForVtable(repr.inner),
        });
      case "Maybe":
        return this.interner.intern({
          kind: "Maybe",
          inner: this.eraseAssociatedTypesForVtable(repr.inner),
        });
      case "Task":
        return this.interner.intern({
          kind: "Task",
          result: this.eraseAssociatedTypesForVtable(repr.result),
        });
      case "Primitive":
      case "Struct":
      case "Enum":
      case "Union":
      case "Tuple":
      case "Array":
      case "Span":
      case "Fn":
      case "Sum":
      case "Never":
      case "Void":
      case "MutBypass":
      case "EnumVariant":
      case "Error":
      case "Any":
      case "StructRecord":
        return typeId;
    }
  }

  /**
   * Whether an interface's method signatures can be written as a shared
   * C vtable using only §17.8 `Self` erasure plus concrete layouts.
   *
   * Generic operator interfaces (`Add[Rhs]` with associated `Output`)
   * return `false`: they are templates, not C vtables, until associated
   * types and generic arguments are substituted.
   *
   * @param sig - Interface signature (`fields` are method `Fn` types).
   * @returns `true` when a complete vtable typedef may be emitted.
   */
  public interfaceVtableIsCRepresentable(sig: Signature): boolean {
    for (const field of sig.fields) {
      if (field.ty.kind !== "Fn") {
        continue;
      }
      const fn: TypeRepr = field.ty;
      if (!this.vtableOperandCType(fn.ret).ok) {
        return false;
      }
      for (let i = 1; i < fn.params.length; i += 1) {
        const paramTid: TypeId | undefined = fn.params[i];
        if (paramTid !== undefined && !this.vtableOperandCType(paramTid).ok) {
          return false;
        }
      }
      for (const raisesTid of fn.raises) {
        if (!this.vtableOperandCType(raisesTid).ok) {
          return false;
        }
      }
    }
    return true;
  }

  /**
   * Look up the {@link CTypeRecord} for a single {@link TypeId}.
   *
   * Computes the record on first demand and caches it. Subsequent
   * calls for the same `TypeId` return the cached record in O(1).
   *
   * @param typeId - The Aster `TypeId`.
   * @returns The `CTypeRecord` for `typeId`.
   */
  public layoutOf(typeId: TypeId): CTypeRecord {
    const key: number = typeId;
    const existing: CTypeRecord | undefined = this.cache.get(key);
    if (existing !== undefined) {
      return existing;
    }
    const repr: TypeRepr = this.interner.resolve(typeId);
    // Handle recursive cycles: if we're already computing this type,
    // return a forward-declaration placeholder. The complete typedef
    // will be emitted by the outer call once the cycle resolves.
    if (this.inProgress.has(key)) {
      const placeholder: CTypeRecord = this.makeForwardPlaceholder(typeId, repr);
      this.cache.set(key, placeholder);
      return placeholder;
    }
    this.inProgress.add(key);
    const record: CTypeRecord = this.computeLayout(typeId, repr);
    this.inProgress.delete(key);
    // Always overwrite the cache with the full record. The
    // placeholder that may have been set during the recursive
    // descent (when this same typeId was re-entered via a recursive
    // field type) was only needed to break the cycle for the inner
    // recursive call; once `computeLayout` finishes, the full record
    // is the correct result for all subsequent lookups. Keeping the
    // placeholder would cause subsequent lookups to return the
    // incomplete forward declaration, and the codegen would never
    // emit the full struct body (only the forward declaration),
    // producing "incomplete type" errors at C compile time.
    this.cache.set(key, record);
    return record;
  }

  /**
   * Public entry point for TypeVar substitution, used by
   * {@link CCodegen} to fix mono-prototype param types.
   */
  public substituteTypeVarsForCodegen(repr: TypeRepr, subst: Map<number, TypeId>): TypeRepr {
    return this.substituteTypeVars(repr, subst);
  }

  /**
   * Whether `typeId` is a `@repr(C)` struct (after peeling `Ref`/`Ptr`
   * and canonicalizing `Task[T]` to `struct Task`).
   *
   * @param typeId - Type of a value or pointer to a struct.
   * @returns `true` when the struct uses the C ABI layout.
   */
  public isReprCStruct(typeId: TypeId): boolean {
    const structReprRes: LookupResult<TypeRepr> = this.peelToStructRepr(typeId);
    if (!structReprRes.ok || structReprRes.value.kind !== "Struct") {
      return false;
    }
    const sig: Signature = this.checker.signatureOf(structReprRes.value.defId);
    return signatureHasCAbiLayout(sig);
  }

  /**
   * Whether `typeId` is a `@repr(transparent)` struct (Spec §13.2 /
   * Master Plan §17.4): its emitted C type is a BARE typedef of the
   * single non-ZST field's type — the wrapper is stripped, so member
   * access through it is identity and aggregate construction is the
   * inner value itself.
   *
   * @param typeId - Candidate type (Ref/Ptr layers are peeled).
   * @returns `true` when the type is a transparent struct.
   */
  public isTransparentStruct(typeId: TypeId): boolean {
    const structReprRes: LookupResult<TypeRepr> = this.peelToStructRepr(typeId);
    if (!structReprRes.ok || structReprRes.value.kind !== "Struct") {
      return false;
    }
    const sig: Signature = this.checker.signatureOf(structReprRes.value.defId);
    return sig.layout !== null && sig.layout.repr.kind === "Transparent";
  }

  /**
   * Whether field `fieldIndex` of `ownerTypeId` is a `@repr(C)`
   * function-typed field, lowered as a C function pointer rather than
   * a §17.7 closure struct.
   *
   * @param ownerTypeId - Struct (or Ref/Ptr to it) that owns the field.
   * @param fieldIndex  - MIR / signature field index.
   * @returns `true` when calls must use `field(args)`, not `._fn`/`._env`.
   */
  public isReprCFunctionPointerField(ownerTypeId: TypeId, fieldIndex: number): boolean {
    const structReprRes: LookupResult<TypeRepr> = this.peelToStructRepr(ownerTypeId);
    if (!structReprRes.ok || structReprRes.value.kind !== "Struct") {
      return false;
    }
    const structRepr: TypeRepr & { readonly kind: "Struct" } = structReprRes.value;
    const sig: Signature = this.checker.signatureOf(structRepr.defId);
    if (!signatureHasCAbiLayout(sig)) {
      return false;
    }
    const field: FieldInfo | undefined = sig.fields[fieldIndex];
    if (field === undefined) {
      return false;
    }
    const subst: Map<number, TypeId> = this.buildGenericSubst(sig, structRepr.args);
    const fieldTy: TypeRepr = this.substituteTypeVars(field.ty, subst);
    return fieldTy.kind === "Fn";
  }

  /**
   * Complete typedef shell text for a user `opaque type` used BY VALUE
   * (Spec §17.25 / Master Plan §17.25). The shared workspace header only
   * carries the incomplete forward declaration for an `opaque type`, and
   * the complete shell is emitted solely into the defining module's
   * translation unit; any OTHER translation unit that must lay the
   * opaque out by value (a coroutine frame field, a local held across a
   * `Suspend`) needs the shell emitted into its own TU first.
   *
   * @param typeId - Candidate type.
   * @returns The shell's C type name and text lines, or `notFound` when
   *          the type is not a shell-bearing opaque.
   */
  public opaqueShellTypedefFor(
    typeId: TypeId,
  ): LookupResult<{ readonly cTypeName: string; readonly lines: readonly string[] }> {
    const record: CTypeRecord = this.layoutOf(typeId);
    if (record.repr.kind !== "Opaque" || !record.requiresTypedef || record.typedefText === null) {
      return notFound<{ cTypeName: string; lines: readonly string[] }>();
    }
    return ok<{ cTypeName: string; lines: readonly string[] }>({
      cTypeName: record.cTypeName,
      lines: record.typedefText.split("\n"),
    });
  }

  /**
   * C type name of a named field on a struct (including `Task[T]`).
   *
   * @param typeId    - Struct or `Task` TypeId.
   * @param fieldName - Source field name (e.g. `vtable`).
   * @returns The field's C type name, or `NotFound`.
   */
  public namedFieldCTypeName(typeId: TypeId, fieldName: string): LookupResult<string> {
    const structReprRes: LookupResult<TypeRepr> = this.peelToStructRepr(typeId);
    if (!structReprRes.ok || structReprRes.value.kind !== "Struct") {
      return notFound<string>();
    }
    const structRepr: TypeRepr & { readonly kind: "Struct" } = structReprRes.value;
    const sig: Signature = this.checker.signatureOf(structRepr.defId);
    for (let i: number = 0; i < sig.fields.length; i += 1) {
      const f: FieldInfo = sig.fields[i]!;
      if (f.name !== fieldName) {
        continue;
      }
      const fieldTy: TypeRepr = this.instantiatedFieldType(
        structRepr.defId,
        structRepr.args,
        f.ty,
        i,
      );
      if (fieldTy.kind === "Fn" && signatureHasCAbiLayout(sig)) {
        return notFound<string>();
      }
      return ok<string, NotFound>(this.layoutOf(this.interner.intern(fieldTy)).cTypeName);
    }
    return notFound<string>();
  }

  /**
   * Compute the **instantiated** field type for a struct/union field,
   * applying TypeVar substitution AND const-generic-dependent array
   * length re-evaluation (Phase 4).
   *
   * This is the same transformation {@link layoutStruct} applies to each
   * field before laying it out. Exposing it as a public method lets
   * {@link CCodegen.emitDependentTypedefs} emit the typedef for the
   * *instantiated* field type (e.g. `aster_Array_float_16_t`) rather
   * than the generic field type (e.g. `aster_Array_void__0_t` with the
   * 0n sentinel length), so the C struct body's field-type reference
   * resolves to a defined typedef.
   *
   * @param defId      - The struct/union's DefId.
   * @param args       - The concrete generic argument `TypeId`s.
   * @param fieldTy    - The field's generic (pre-substitution) `TypeRepr`.
   * @param fieldIndex - Optional signature field index; used to look up
   *                     instantiation-time type-unquote results (Spec §11.9).
   * @returns The instantiated field `TypeRepr` (with TypeVars substituted
   *          and const-dependent array lengths folded).
   */
  public instantiatedFieldType(
    defId: DefId,
    args: readonly TypeId[],
    fieldTy: TypeRepr,
    fieldIndex?: number,
  ): TypeRepr {
    const spec: LookupResult<readonly TypeRepr[]> = this.checker.specializedStructFieldsOf(
      defId,
      args,
    );
    if (spec.ok) {
      if (fieldIndex !== undefined) {
        const specialized: TypeRepr | undefined = spec.value[fieldIndex];
        if (specialized !== undefined && specialized.kind !== "Error") {
          return specialized;
        }
      } else {
        const sig: Signature = this.checker.signatureOf(defId);
        const want: TypeId = this.interner.intern(fieldTy);
        const matches: TypeRepr[] = [];
        for (let i: number = 0; i < sig.fields.length; i += 1) {
          if (this.interner.intern(sig.fields[i]!.ty) === want) {
            const t: TypeRepr | undefined = spec.value[i];
            if (t !== undefined && t.kind !== "Error") {
              matches.push(t);
            }
          }
        }
        if (matches.length === 1) {
          return matches[0]!;
        }
      }
    }
    if (args.length === 0) {
      return fieldTy;
    }
    const sig: Signature = this.checker.signatureOf(defId);
    const subst: Map<number, TypeId> = this.buildGenericSubst(sig, args);
    let result: TypeRepr = this.substituteTypeVars(fieldTy, subst);
    if (result.kind === "Array" && result.length === 0n) {
      const constNameToValue: Map<string, bigint> = this.buildConstNameToValue(
        sig.genericParams,
        args,
      );
      if (constNameToValue.size > 0) {
        const origArrayTypeId: TypeId = this.interner.intern(fieldTy);
        const lengthExpr = this.checker.getArrayLengthExpr(origArrayTypeId);
        if (lengthExpr !== undefined) {
          const evaluated: bigint | null = this.checker.evalArrayLengthExpr(
            lengthExpr,
            constNameToValue,
          );
          if (evaluated !== null) {
            result = { kind: "Array", elem: result.elem, length: evaluated };
          }
        }
      }
    }
    return result;
  }

  /**
   * Construct a forward-declaration placeholder for a recursive type
   * cycle.
   *
   * The placeholder is an incomplete struct typedef: `typedef struct
   * aster_Foo_s aster_Foo_t;`. The complete definition is emitted by
   * the outer call once the cycle resolves.
   */
  private makeForwardPlaceholder(typeId: TypeId, repr: TypeRepr): CTypeRecord {
    if (
      repr.kind === "Struct" ||
      repr.kind === "Enum" ||
      repr.kind === "Union" ||
      repr.kind === "Opaque"
    ) {
      const defId: DefId = repr.defId;
      const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
      const name: string = entry !== undefined ? entry.name : `anon_${defId as number}`;
      const modulePath: string = this.modulePathOf(defId);
      // Phase 4: the forward placeholder must use the SAME mangled name
      // (including type-arg fingerprints) as the eventual definition
      // emitted by layoutStruct/layoutEnum/layoutUnion, otherwise the
      // forward `typedef struct X_s X_t;` and the complete definition
      // would carry different identifiers and C99 would diagnose a
      // conflicting tag-typedef.
      const typeArgFingerprints: string[] = this.computeTypeArgFingerprints(repr.args);
      const cTypeName: string = mangleTypeNameWithArgs(modulePath, name, typeArgFingerprints);
      // Use the `union` tag kind for unions and the `struct` tag kind for
      // all other aggregates (struct/enum/opaque). The actual definition
      // emitted by layoutUnion / layoutStruct / layoutEnum must match the
      // same tag kind, otherwise C99 will diagnose a conflicting tag-typedef.
      const tagKind: "struct" | "union" = repr.kind === "Union" ? "union" : "struct";
      return {
        typeId,
        repr,
        cTypeName,
        isZst: false,
        requiresTypedef: true,
        typedefText: `typedef ${tagKind} ${cTypeName}_s ${cTypeName};`,
        sizeOf: 0,
        alignOf: 1,
      };
    }
    // For non-aggregate types in a cycle, this is an ICE: a well-typed
    // program never needs a void* stand-in (Master Plan §17 / F0903).
    this.ice?.("F0903", `non-aggregate recursive type cycle in C layout (${repr.kind})`);
    return {
      typeId,
      repr,
      cTypeName: "aster_ice_cycle_t",
      isZst: false,
      requiresTypedef: false,
      typedefText: null,
      sizeOf: 0,
      alignOf: 1,
    };
  }

  /**
   * Compute the {@link CTypeRecord} for a single {@link TypeId} by
   * dispatching on the {@link TypeRepr} discriminant.
   */
  private computeLayout(typeId: TypeId, repr: TypeRepr): CTypeRecord {
    const walkLabel: string =
      repr.kind === "Struct" ||
      repr.kind === "Enum" ||
      repr.kind === "Union" ||
      repr.kind === "Opaque"
        ? `${repr.kind} ${this.defTable.lookup(repr.defId)?.name ?? "?"}`
        : repr.kind === "TypeVar"
          ? `TypeVar ${repr.id}`
          : repr.kind;
    this.layoutWalk.push(walkLabel);
    try {
      return this.computeLayoutDispatch(typeId, repr);
    } finally {
      this.layoutWalk.pop();
    }
  }

  /**
   * Discriminant dispatch for {@link computeLayout}.
   *
   * @param typeId - Interned type.
   * @param repr   - Resolved representation.
   * @returns Layout record.
   */
  private computeLayoutDispatch(typeId: TypeId, repr: TypeRepr): CTypeRecord {
    switch (repr.kind) {
      case "Primitive":
        return this.layoutPrimitive(typeId, repr.prim);
      case "Struct":
        return this.layoutStruct(typeId, repr.defId, repr.args);
      case "Enum":
        return this.layoutEnum(typeId, repr.defId, repr.args);
      case "EnumVariant":
        // An isolated enum variant shares its parent enum's layout
        // for codegen purposes. Per Spec §8.5 line 697, isolated
        // variants are always injected into the parent enum at
        // binding/return/argument boundaries, so this branch is
        // reached only when computing layout metadata for a
        // transient EnumVariant TypeRepr.
        return this.layoutEnum(typeId, repr.enumDefId, repr.args);
      case "Union":
        return this.layoutUnion(typeId, repr.defId, repr.args);
      case "Opaque":
        return this.layoutOpaque(typeId, repr.defId, repr.args);
      case "Ref":
        return this.layoutRef(typeId, repr.inner, repr.mutable);
      case "Ptr":
        return this.layoutPtr(typeId, repr.inner);
      case "Tuple":
        return this.layoutTuple(typeId, repr.elems);
      case "Array":
        return this.layoutArray(typeId, repr.elem, repr.length);
      case "Span":
        return this.layoutSpan(typeId, repr.elem);
      case "Fn":
        return this.layoutFn(typeId, repr.params, repr.ret, repr.raises);
      case "Sum":
        return this.layoutSum(typeId, repr.arms);
      case "StructRecord":
        return this.layoutStructRecord(typeId, repr.fields, repr.open);
      case "Any":
        return this.layoutAny(typeId, repr.interfaces);
      case "Never":
        return this.layoutNever(typeId);
      case "Void":
        return this.layoutVoid(typeId);
      case "TypeVar":
        return this.layoutTypeVar(typeId, repr.id);
      case "Task":
        return this.layoutTask(typeId, repr.result);
      case "MutBypass":
        return this.layoutMutBypass(typeId, repr.inner);
      case "Maybe":
        return this.layoutMaybe(typeId, repr.inner);
      case "Error":
        return this.layoutError(typeId);
    }
  }

  /**
   * Compute the layout for a primitive type (Master Plan §17.1).
   */
  private layoutPrimitive(typeId: TypeId, prim: PrimitiveType): CTypeRecord {
    const cName: string = primitiveCName(prim);
    const size: number = primitiveSizeOf(prim);
    const align: number = primitiveAlignOf(prim);
    return {
      typeId,
      repr: { kind: "Primitive", prim },
      cTypeName: cName,
      isZst: false,
      requiresTypedef: false,
      typedefText: null,
      sizeOf: size,
      alignOf: align,
    };
  }

  /**
   * Compute the layout for a struct type (Master Plan §17.3).
   *
   * This method also:
   *  - Produces a distinct C typedef per generic instantiation by
   *    including type-argument fingerprints in the mangled name (so
   *    `Matrix[F32,4,4]` ≠ `Matrix[F32,2,2]`).
   *  - Re-evaluates const-generic-dependent array lengths (e.g.
   *    `data: [T; Rows * Cols]`) using the instantiation's concrete
   *    const arguments, so the emitted C carries the correct element
   *    count (e.g. `float _data[16]` rather than `void* _data[0]`).
   */
  private layoutStruct(typeId: TypeId, defId: DefId, args: readonly TypeId[]): CTypeRecord {
    const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
    const name: string = entry !== undefined ? entry.name : `anon_${defId as number}`;
    const modulePath: string = this.modulePathOf(defId);
    const sig: Signature = this.checker.signatureOf(defId);
    const fields: readonly FieldInfo[] = sig.fields;
    const layout: LayoutInfo | null = sig.layout;
    // Phase 4: build a {genericParamName → const bigint} map by
    // decoding the const-generic arguments encoded in `args`. This lets
    // us re-evaluate const-dependent array length expressions at layout
    // time with the instantiation's concrete values.
    const constNameToValue: Map<string, bigint> =
      args.length > 0
        ? this.buildConstNameToValue(sig.genericParams, args)
        : new Map<string, bigint>();
    // Phase 4: include type-argument fingerprints in the mangled name so
    // distinct instantiations produce distinct C typedefs.
    const typeArgFingerprints: string[] = this.computeTypeArgFingerprints(args);
    const cTypeName: string = mangleTypeNameWithArgs(modulePath, name, typeArgFingerprints);
    const isReprC: boolean = signatureHasCAbiLayout(sig);
    // @repr(transparent) (Spec §13.2 / Master Plan §17.4): "Strips the
    // struct wrapper completely. The C-emitter just emits a `typedef`
    // mapping directly to the inner type." The emitted C type is a bare
    // typedef of the single non-ZST field's type; size/align are the
    // field's EXACTLY (no trailing round-up — a transparent wrapper of
    // an odd-sized inner must not grow). Field projections through the
    // wrapper lower as identity (CExprLowering consults
    // {@link isTransparentStruct}); more or fewer than one non-ZST field
    // is a contract violation and fails loudly (F0906), never a silent
    // wrapper.
    if (layout !== null && layout.repr.kind === "Transparent") {
      this.defIdsInProgress.add(defId);
      try {
        let innerRecord: CTypeRecord | null = null;
        for (let fi: number = 0; fi < fields.length; fi += 1) {
          const f: FieldInfo = fields[fi]!;
          const fieldTy: TypeRepr = this.instantiatedFieldType(defId, args, f.ty, fi);
          if (fieldTy.kind === "Error") {
            this.ice?.(
              "F0906",
              `layoutOf Error type during @repr(transparent) struct ${name} field ${f.name}`,
            );
            continue;
          }
          const fieldLayout: CTypeRecord = this.layoutOf(this.interner.intern(fieldTy));
          if (fieldLayout.isZst) {
            // §16.2.1 #2: ZST fields are stripped from composite layouts
            // — a transparent wrapper may carry any number of them.
            continue;
          }
          if (innerRecord !== null) {
            this.ice?.(
              "F0906",
              `@repr(transparent) struct ${name} has more than one non-ZST field — ` +
                `the emitted C type cannot map to a single inner type`,
            );
            continue;
          }
          innerRecord = fieldLayout;
        }
        if (innerRecord === null) {
          this.ice?.(
            "F0906",
            `@repr(transparent) struct ${name} has no non-ZST field — no inner type to map to`,
          );
          innerRecord = this.layoutOf(this.interner.intern({ kind: "Void" }));
        }
        const repr: TypeRepr = { kind: "Struct", defId, args: [...args] };
        const typedefText: string = `typedef ${innerRecord.cTypeName} ${cTypeName};`;
        return {
          typeId,
          repr,
          cTypeName,
          isZst: false,
          requiresTypedef: true,
          typedefText,
          sizeOf: innerRecord.sizeOf,
          alignOf: innerRecord.alignOf,
        };
      } finally {
        this.defIdsInProgress.delete(defId);
      }
    }
    this.defIdsInProgress.add(defId);
    try {
      const fieldDecls: string[] = [];
      const structMembers: { sizeOf: number; alignOf: number }[] = [];
      let hasNonZstField: boolean = false;
      for (let fi: number = 0; fi < fields.length; fi += 1) {
        const f: FieldInfo = fields[fi]!;
        let fieldTy: TypeRepr = this.instantiatedFieldType(defId, args, f.ty, fi);
        // Phase 4: re-evaluate const-generic-dependent array lengths.
        // When a field's array length is the 0n sentinel (because the
        // length expression referenced const-generic params that were
        // unbound at signature-resolution time), look up the stored
        // expression and evaluate it with the concrete const args.
        if (fieldTy.kind === "Array" && fieldTy.length === 0n && constNameToValue.size > 0) {
          const origArrayTypeId: TypeId = this.interner.intern(f.ty);
          const lengthExpr = this.checker.getArrayLengthExpr(origArrayTypeId);
          if (lengthExpr !== undefined) {
            const evaluated: bigint | null = this.checker.evalArrayLengthExpr(
              lengthExpr,
              constNameToValue,
            );
            if (evaluated !== null) {
              fieldTy = { kind: "Array", elem: fieldTy.elem, length: evaluated };
            }
          }
        }
        this.layoutWalk.push(`struct ${name} field ${f.name}`);
        if (fieldTy.kind === "Error") {
          if (
            this.checker.defHasPendingTypeUnquotes(defId) &&
            !this.checker.specializedStructFieldsOf(defId, args).ok
          ) {
            this.layoutWalk.pop();
            continue;
          }
          this.ice?.(
            "F0906",
            `layoutOf Error type (TypeId ${this.interner.intern(fieldTy) as number}) during Struct ${name} / struct ${name} field ${f.name} / Error`,
          );
          this.layoutWalk.pop();
          continue;
        }
        // Spec §13.2 `@repr(C)` maps function-typed fields to C function
        // pointers so `TaskVTable` / `Waker` match `aster_task_vtable_t`
        // / `aster_waker_t` (Master Plan §17.13, `aster_executor.h`).
        if (isReprC && fieldTy.kind === "Fn") {
          const fp = this.cAbiFunctionPointerField(f.name, fieldTy, cTypeName, defId);
          this.layoutWalk.pop();
          fieldDecls.push(fp.decl);
          hasNonZstField = true;
          structMembers.push({ sizeOf: fp.sizeOf, alignOf: fp.alignOf });
          continue;
        }
        const fieldLayout: CTypeRecord = this.layoutOf(this.interner.intern(fieldTy));
        this.layoutWalk.pop();
        if (fieldLayout.isZst) {
          // §16.2.1 #2: ZST fields are stripped from composite layouts.
          continue;
        }
        hasNonZstField = true;
        fieldDecls.push(`    ${fieldLayout.cTypeName} ${sanitizeCIdent(f.name)};`);
        structMembers.push({ sizeOf: fieldLayout.sizeOf, alignOf: fieldLayout.alignOf });
      }
      const structBody: string =
        fieldDecls.length > 0 ? fieldDecls.join("\n") : "    ASTER_ZST_MEMBER;";
      const isZst: boolean = !hasNonZstField;
      const repr: TypeRepr = { kind: "Struct", defId, args: [...args] };
      const attrs: { prefix: string; spec: string; suffix: string } = this.layoutAttributes(layout);
      const typedefText: string = `${attrs.prefix}typedef struct ${attrs.spec}${cTypeName}_s {\n${structBody}\n} ${cTypeName};${attrs.suffix}`;
      // The computed size/align must be the C model of the
      // EXACT typedef emitted above, computed over the INSTANTIATED
      // field layouts. Phase 5's `sig.layout` numbers are the generic
      // TEMPLATE's — computed on unsubstituted TypeVars (size 0) — so
      // trusting them under-reported every generic instantiation; and
      // the repr attributes (packed / align(N)) must participate because
      // the emitted typedef carries the corresponding ASTER_PACK /
      // ASTER_ALIGNED attributes, which change C's padding behavior.
      const structRepr = layout !== null ? layout.repr : ({ kind: "Default" } as const);
      const paddedStruct: { readonly size: number; readonly align: number } = this.padCompositeSize(
        structMembers,
        structRepr.kind === "Packed",
        structRepr.kind === "Align" ? structRepr.n : null,
      );
      return {
        typeId,
        repr,
        cTypeName,
        isZst,
        requiresTypedef: true,
        typedefText,
        sizeOf: isZst ? 0 : paddedStruct.size,
        alignOf: isZst ? 1 : paddedStruct.align,
      };
    } finally {
      this.defIdsInProgress.delete(defId);
    }
  }

  /**
   * Peel `Ref`/`Ptr` and canonicalize `Task[T]` to the `struct Task`
   * TypeRepr stored on the layout record.
   *
   * @param typeId - Starting type.
   * @returns The struct TypeRepr, or `NotFound`.
   */
  private peelToStructRepr(typeId: TypeId): LookupResult<TypeRepr> {
    let repr: TypeRepr = this.interner.resolve(typeId);
    while (repr.kind === "Ref" || repr.kind === "Ptr") {
      repr = this.interner.resolve(repr.inner);
    }
    if (repr.kind === "Task") {
      repr = this.layoutOf(this.interner.intern(repr)).repr;
    }
    if (repr.kind === "Struct") {
      return ok<TypeRepr, NotFound>(repr);
    }
    return notFound<TypeRepr>();
  }

  /**
   * Emit a `@repr(C)` function-typed field as a C function pointer
   * (Spec §13.2 / Master Plan §17.13). `Waker.wake_fn` takes `Waker`
   * by value, so the parameter uses the incomplete struct tag.
   *
   * @param fieldName            - Source field name.
   * @param fnTy                 - Substituted `Fn` TypeRepr.
   * @param enclosingStructCName - Mangled typedef name of the owner.
   * @param enclosingDefId       - Owner struct DefId.
   * @returns Field declaration text and pointer size/alignment.
   */
  private cAbiFunctionPointerField(
    fieldName: string,
    fnTy: TypeRepr & { readonly kind: "Fn" },
    enclosingStructCName: string,
    enclosingDefId: DefId,
  ): { readonly decl: string; readonly sizeOf: number; readonly alignOf: number } {
    const paramCTypes: string[] = fnTy.params.map((p: TypeId): string =>
      this.cAbiFunctionPointerParamOrRet(p, enclosingStructCName, enclosingDefId, false),
    );
    const params: string = paramCTypes.length > 0 ? paramCTypes.join(", ") : "void";
    const retC: string = this.cAbiFunctionPointerParamOrRet(
      fnTy.ret,
      enclosingStructCName,
      enclosingDefId,
      true,
    );
    let effectiveRet: string = retC;
    if (fnTy.raises.length > 0) {
      const errLayout: CTypeRecord = this.layoutOf(fnTy.raises[0]!);
      const okRet: string = retC === "void" ? this.layoutOf(fnTy.ret).cTypeName : retC;
      effectiveRet = mangleResultTypeName(okRet, errLayout.cTypeName);
    }
    const ident: string = sanitizeCIdent(fieldName);
    return {
      decl: `    ${effectiveRet} (*${ident})(${params});`,
      sizeOf: 8,
      alignOf: 8,
    };
  }

  /**
   * C type of one parameter or the return of a `@repr(C)` function
   * pointer. The enclosing struct is named via its incomplete tag
   * when it appears by value (recursive `Waker.wake_fn`).
   *
   * @param typeId               - Parameter or return TypeId.
   * @param enclosingStructCName - Mangled owner typedef name.
   * @param enclosingDefId       - Owner DefId.
   * @param isReturn             - `true` to map Void/Never to `void`.
   * @returns A C type expression.
   */
  private cAbiFunctionPointerParamOrRet(
    typeId: TypeId,
    enclosingStructCName: string,
    enclosingDefId: DefId,
    isReturn: boolean,
  ): string {
    const repr: TypeRepr = this.interner.resolve(typeId);
    if (repr.kind === "Void" || repr.kind === "Never") {
      return isReturn ? "void" : "aster_void_t";
    }
    if ((repr.kind === "Struct" || repr.kind === "Opaque") && repr.defId === enclosingDefId) {
      return `struct ${enclosingStructCName}_s`;
    }
    return this.layoutOf(typeId).cTypeName;
  }

  /**
   * Build a `{genericParamName → const bigint}` map by decoding the
   * const-generic arguments encoded in `args` (Phase 4).
   *
   * Each generic parameter whose corresponding argument was encoded by
   * {@link SignatureChecker.encodeConstArgValue} contributes an entry.
   * Type arguments (non-const generic parameters) are skipped.
   *
   * @param genericParams - The generic signature's `genericParams` list.
   * @param args          - The concrete argument `TypeId`s.
   * @returns The name→value map for const arguments.
   */
  private buildConstNameToValue(
    genericParams: readonly DefId[],
    args: readonly TypeId[],
  ): Map<string, bigint> {
    const result: Map<string, bigint> = new Map<string, bigint>();
    const n: number = Math.min(genericParams.length, args.length);
    for (let i: number = 0; i < n; i += 1) {
      const gp: DefId = genericParams[i]!;
      const entry: SymbolEntry | undefined = this.defTable.lookup(gp);
      if (entry === undefined) {
        continue;
      }
      const decoded: bigint | null = this.checker.decodeConstArg(args[i]!);
      if (decoded !== null) {
        result.set(entry.name, decoded);
      }
    }
    return result;
  }

  /**
   * Compute one sanitized fingerprint string per generic argument
   * (Phase 4 + Master Plan §19), so distinct instantiations of the
   * same aggregate type produce distinct mangled C typedef names.
   *
   * Per Master Plan §19, the mangled form is
   * `_aster_<module_path>__<item_name>[__<type_args>][__W<witness>]`,
   * and the rule for generic arguments is "canonical type name." The
   * spec illustration `fn add[I32]` → `_aster_mymod__add__I32` shows
   * that a type argument (`I32`) is folded into the mangled name. The
   * same rule applies to user-defined aggregate types: `Matrix[F32,4,4]`
   * must produce a different C typedef name than `Matrix[F64,4,4]`, and
   * `Heap[TaskA]` must differ from `Heap[TaskB]`. Failing to do so
   * produces a name collision at C link time (or a `redefinition of
   * typedef` diagnostic at C compile time when two instantiations land
   * in the same TU).
   *
   * Each argument is fingerprinted as follows:
   *
   *   - **Const-generic argument** (encoded by
   *     {@link SignatureChecker.encodeConstArgValue}): `k<value>`
   *     (e.g. `k4`, `k16`). The `k` prefix distinguishes the const
   *     value `4` from a hypothetical type named `4` (which cannot
   *     exist as a source identifier but is reserved here for
   *     unambiguous decoding).
   *   - **Type argument**: the canonical source-level type name as
   *     produced by {@link typeArgFingerprint} (e.g. `F32`, `Usize`,
   *     `Vec_F32` for a nested instantiation). This matches the
   *     Master Plan §19 rule exactly.
   *
   * The layout cache is keyed by `TypeId` (see {@link layoutOf}),
   * not by mangled name, so each distinct instantiation always
   * produces its own cache entry and its own `cTypeName`. There is
   * no consistency risk from folding type args into the mangled name;
   * the previous "intentionally excluded" comment was incorrect and
   * has been removed.
   *
   * @param args - The concrete argument `TypeId`s.
   * @returns One fingerprint per generic argument (empty for
   *          non-generic aggregates).
   */
  private computeTypeArgFingerprints(args: readonly TypeId[]): string[] {
    if (args.length === 0) {
      return [];
    }
    const fingerprints: string[] = [];
    for (const arg of args) {
      const decoded: bigint | null = this.checker.decodeConstArg(arg);
      if (decoded !== null) {
        fingerprints.push(`k${decoded}`);
      } else {
        fingerprints.push(this.typeArgFingerprint(arg));
      }
    }
    return fingerprints;
  }

  /**
   * Canonical source-level fingerprint for a single generic type
   * argument (Master Plan §19).
   *
   * The fingerprint is a stable ASCII string that uniquely identifies
   * the type argument's structure. Two structurally identical types
   * produce the same fingerprint; structurally different types produce
   * different fingerprints. The fingerprint is folded into the mangled
   * C name by {@link computeTypeArgFingerprints}, so it MUST be
   * collision-free across distinct types.
   *
   * The fingerprint format mirrors the Aster source-level type name
   * (per Master Plan §19 spec illustration `fn add[I32]` →
   * `__add__I32`):
   *
   *   - `Primitive`: the primitive name (`I32`, `F32`, `Usize`, …).
   *   - `Struct`/`Enum`/`Union`/`Opaque`: the source type name, with
   *     nested generic arguments appended as `_<arg>_<arg>…` (e.g.
   *     `Vec` becomes `Vec_F32` when instantiated as `Vec[F32]`).
   *   - `Span[T]`, `Maybe[T]`, `Ref[T]`, `Ptr[T]`, `MutBypass[T]`:
   *     the wrapper name prefixed (e.g. `Span_U8`, `Ref_I32`).
   *   - `Array[T, N]`: `Array_<T>_<N>` (e.g. `Array_F32_16`).
   *   - `Tuple[...]`: `Tuple_<T1>_<T2>_…`.
   *   - `Fn`: `Fn_<params>_<ret>`.
   *
   * The recursion ensures that nested instantiations (e.g.
   * `HashMap[String, HashA]` vs `HashMap[String, HashB]`) produce
   * distinct fingerprints even when the outer constructor name is
   * the same.
   *
   * Exposed publicly so {@link CCodegen} can reuse the same fingerprint
   * algorithm for function-name mangling (§19 mandates that the
   * fingerprint scheme be identical across type names and function
   * names; sharing one implementation eliminates drift).
   *
   * @param typeId - The concrete type argument's `TypeId`.
   * @returns The structural fingerprint string.
   */
  public typeArgFingerprint(typeId: TypeId): string {
    let repr: TypeRepr = this.interner.resolve(typeId);
    // Peel off reference/pointer/mut-bypass wrappers — these do not
    // contribute to type identity for fingerprinting purposes (a
    // `ref T` and a `T` are laid out the same when stored as a field
    // value; the wrapper only affects argument-passing convention).
    while (repr.kind === "Ref" || repr.kind === "Ptr" || repr.kind === "MutBypass") {
      repr = this.interner.resolve(repr.inner);
    }
    if (repr.kind === "Primitive") {
      return repr.prim;
    }
    if (
      repr.kind === "Struct" ||
      repr.kind === "Enum" ||
      repr.kind === "Union" ||
      repr.kind === "Opaque"
    ) {
      const entry: SymbolEntry | undefined = this.defTable.lookup(repr.defId);
      const baseName: string = entry !== undefined ? entry.name : `D${repr.defId as number}`;
      if (repr.args.length === 0) {
        return baseName;
      }
      // Recursively fingerprint nested generic arguments so distinct
      // instantiations of the same outer constructor produce distinct
      // fingerprints (e.g. `Vec[F32]` vs `Vec[F64]`).
      const argFingerprints: string[] = repr.args.map((arg: TypeId) =>
        this.typeArgFingerprint(arg),
      );
      return `${baseName}_${argFingerprints.join("_")}`;
    }
    if (repr.kind === "Span") {
      return `Span_${this.typeArgFingerprint(repr.elem)}`;
    }
    if (repr.kind === "Maybe") {
      return `Maybe_${this.typeArgFingerprint(repr.inner)}`;
    }
    if (repr.kind === "Array") {
      return `Array_${this.typeArgFingerprint(repr.elem)}_${repr.length.toString()}`;
    }
    if (repr.kind === "Tuple") {
      const elems: string = repr.elems.map((e: TypeId) => this.typeArgFingerprint(e)).join("_");
      return `Tuple_${elems}`;
    }
    if (repr.kind === "Sum") {
      const arms: string = repr.arms.map((a: TypeId) => this.typeArgFingerprint(a)).join("_");
      return `Sum_${arms}`;
    }
    if (repr.kind === "StructRecord") {
      const fields: string = Array.from(repr.fields.entries())
        .map(([n, t]: [string, TypeId]) => `${n}_${this.typeArgFingerprint(t)}`)
        .join("_");
      return `Record_${fields}${repr.open ? "_open" : ""}`;
    }
    if (repr.kind === "Any") {
      const ifaces: string = repr.interfaces
        .map((i) => {
          const argFps: string = i.args.map((a: TypeId) => this.typeArgFingerprint(a)).join("_");
          return `I${i.defId as number}_${argFps}`;
        })
        .join("_");
      return `Any_${ifaces}`;
    }
    if (repr.kind === "Task") {
      return `Task_${this.typeArgFingerprint(repr.result)}`;
    }
    if (repr.kind === "Fn") {
      const params: string = repr.params.map((p: TypeId) => this.typeArgFingerprint(p)).join("_");
      const ret: string = this.typeArgFingerprint(repr.ret);
      return `Fn_${params}_${ret}`;
    }
    if (repr.kind === "TypeVar") {
      return `Tv_${repr.id}`;
    }
    if (repr.kind === "Never") {
      return "Never";
    }
    if (repr.kind === "Void") {
      return "Void";
    }
    if (repr.kind === "EnumVariant") {
      // An isolated enum variant carries its parent enum's DefId and
      // the variant's source name. Both are folded into the fingerprint
      // so two variants of the same enum (`Result_Ok` vs `Result_Err`)
      // produce distinct fingerprints.
      const argFps: string = repr.args.map((a: TypeId) => this.typeArgFingerprint(a)).join("_");
      return `Var_${repr.enumDefId as number}_${sanitizeCIdent(repr.variantName)}_${argFps}`;
    }
    // `Error` and any future kind: fall back to a stable numeric tag so
    // the fingerprint is still unique per TypeId (the TypeId is unique
    // per instantiation, so this never collides with a real type).
    return `T${typeId as number}`;
  }

  /**
   * Compute the payload members of one enum variant, exactly as they are
   * emitted into the variant's isolated struct (Master Plan §17.4 #2).
   *
   * The variant's RAW payload type is substituted here — the single
   * substitution point for every payload-membership decision. Generic
   * enums store variant payloads in terms of their own type parameters,
   * so any consumer that lays out the raw payload hits an unsubstituted
   * `TypeVar` (F0907 — TypeVars have no C layout); every consumer goes
   * through this helper instead.
   *
   * ZST members are elided exactly as the emitted struct does: a member
   * whose layout is ZST contributes nothing. A variant whose payload is
   * a `StructRecord`/`Tuple` keeps one member per non-ZST leaf; a bare
   * payload keeps the single `_0` member.
   *
   * @param rawPayloadTy - The variant's payload type as stored in the
   *                       signature (possibly in terms of the enum's
   *                       own generic parameters).
   * @param subst        - The enum instantiation's generic substitution.
   * @returns The C members (name, type, size, alignment) in order.
   */
  private variantPayloadMembers(
    rawPayloadTy: TypeRepr,
    subst: Map<number, TypeId>,
  ): {
    readonly cTypeName: string;
    readonly member: string;
    readonly sizeOf: number;
    readonly alignOf: number;
  }[] {
    const payloadTy: TypeRepr = this.substituteTypeVars(rawPayloadTy, subst);
    if (payloadTy.kind === "StructRecord") {
      // Members are emitted in CANONICAL ALPHABETICAL order — the same
      // order layoutStructRecord uses for struct members and the MIR
      // Field projections / aggregate construction use (see
      // CfgBuilder.sortedStructRecordFieldNames). Iterating the
      // declaration-ordered map instead would place members in a
      // different order than every projection site assumes.
      const sortedNames: string[] = Array.from(payloadTy.fields.keys()).sort();
      const members: {
        readonly cTypeName: string;
        readonly member: string;
        readonly sizeOf: number;
        readonly alignOf: number;
      }[] = [];
      for (const fname of sortedNames) {
        const fl: CTypeRecord = this.layoutOf(payloadTy.fields.get(fname)!);
        if (fl.isZst) {
          continue;
        }
        members.push({
          cTypeName: fl.cTypeName,
          member: sanitizeCIdent(fname),
          sizeOf: fl.sizeOf,
          alignOf: fl.alignOf,
        });
      }
      return members;
    }
    if (payloadTy.kind === "Tuple") {
      const members: {
        readonly cTypeName: string;
        readonly member: string;
        readonly sizeOf: number;
        readonly alignOf: number;
      }[] = [];
      for (let ei: number = 0; ei < payloadTy.elems.length; ei += 1) {
        const fl: CTypeRecord = this.layoutOf(payloadTy.elems[ei]!);
        if (fl.isZst) {
          continue;
        }
        members.push({
          cTypeName: fl.cTypeName,
          member: `_${ei}`,
          sizeOf: fl.sizeOf,
          alignOf: fl.alignOf,
        });
      }
      return members;
    }
    // Single anonymous payload (tuple-of-one stored as bare type).
    const fieldLayout: CTypeRecord = this.layoutOf(this.interner.intern(payloadTy));
    if (fieldLayout.isZst) {
      return [];
    }
    return [
      {
        cTypeName: fieldLayout.cTypeName,
        member: "_0",
        sizeOf: fieldLayout.sizeOf,
        alignOf: fieldLayout.alignOf,
      },
    ];
  }

  /**
   * Whether the variant at `variantIndex` of the enum laid out as
   * `enumTypeId` carries payload members — i.e. whether the emitted
   * parent struct has a `_data.<variant>` union member for it.
   *
   * The flags are recorded by {@link layoutEnum} while the variant
   * structs are emitted, so this is the emitted C's membership by
   * construction, not a re-derivation. The parent's layout must have
   * been computed (every reference site does this first: the variant
   * structs only exist inside the parent's typedef); the `layoutOf`
   * demand here is O(1) on the cache hit.
   *
   * @param enumTypeId   - TypeId of the parent enum as laid out.
   * @param variantIndex - Index of the variant in the enum's signature.
   * @returns Whether the variant's isolated struct has payload members.
   */
  public enumVariantHasPayload(enumTypeId: TypeId, variantIndex: number): boolean {
    this.layoutOf(enumTypeId);
    const flags: readonly boolean[] | undefined = this.enumVariantPayloadFlags.get(enumTypeId);
    if (flags === undefined || variantIndex < 0 || variantIndex >= flags.length) {
      const walk: string =
        this.layoutWalk.length > 0 ? ` during ${this.layoutWalk.join(" / ")}` : "";
      this.ice?.(
        "F0907",
        `enum variant payload membership unknown (TypeId ${enumTypeId as number}, variant ${variantIndex})${walk}`,
      );
      // Conservative: assume the member exists. A spurious member
      // surfaces as a loud C compile error; wrongly skipping one would
      // silently corrupt payload access / finalization.
      return true;
    }
    return flags[variantIndex]!;
  }

  /**
   * The C typedef name of the isolated variant struct for the variant at
   * `variantIndex` of the enum laid out as `enumTypeId` — the exact name
   * {@link layoutEnum} emitted (same fingerprints), so the
   * variant-injection lowering's payload store references a typedef that
   * exists by construction.
   *
   * @param enumTypeId   - TypeId of the parent enum as laid out.
   * @param variantIndex - Index of the variant in the enum's signature.
   * @returns The variant struct's C typedef name.
   */
  public enumVariantStructNameOf(enumTypeId: TypeId, variantIndex: number): string {
    this.layoutOf(enumTypeId);
    const names: readonly string[] | undefined = this.enumVariantStructNames.get(enumTypeId);
    if (names === undefined || variantIndex < 0 || variantIndex >= names.length) {
      const walk: string =
        this.layoutWalk.length > 0 ? ` during ${this.layoutWalk.join(" / ")}` : "";
      this.ice?.(
        "F0907",
        `enum variant struct name unknown (TypeId ${enumTypeId as number}, variant ${variantIndex})${walk}`,
      );
      // Unreachable in practice (the ICE above aborts lowering); the
      // parent's own name keeps the signature total for the compiler.
      return this.layoutOf(enumTypeId).cTypeName;
    }
    return names[variantIndex]!;
  }

  /**
   * Compute the layout for an enum type (Master Plan §17.4).
   */
  private layoutEnum(typeId: TypeId, defId: DefId, args: readonly TypeId[]): CTypeRecord {
    const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
    const name: string = entry !== undefined ? entry.name : `anon_${defId as number}`;
    const modulePath: string = this.modulePathOf(defId);
    // Phase 4: distinct instantiations produce distinct C typedefs.
    const typeArgFingerprints: string[] = this.computeTypeArgFingerprints(args);
    const cTypeName: string = mangleTypeNameWithArgs(modulePath, name, typeArgFingerprints);
    const tagTypeName: string = mangleEnumTagName(modulePath, name, typeArgFingerprints);
    const sig: Signature = this.checker.signatureOf(defId);
    const fields: readonly FieldInfo[] = sig.fields;
    const subst: Map<number, TypeId> = this.buildGenericSubst(sig, args);
    this.defIdsInProgress.add(defId);
    try {
      const variantDecls: string[] = [];
      const variantStructDecls: string[] = [];
      const variantStructNames: string[] = [];
      // Per-variant payload-membership flags, recorded as the variant
      // structs are emitted and reused verbatim for the union below and
      // by enumVariantHasPayload() consumers — one source of truth.
      const variantHasPayload: boolean[] = [];
      let maxPayloadSize: number = 0;
      let maxPayloadAlign: number = 1;
      let hasPayload: boolean = false;
      // Emit the tag enum. An empty enum is invalid C, so we emit a
      // single placeholder variant `_empty` when the enum has no fields.
      variantDecls.push(`typedef enum {`);
      if (fields.length === 0) {
        variantDecls.push(`    ${cTypeName}_tag_empty = 0,`);
      }
      for (let i: number = 0; i < fields.length; i += 1) {
        const f: FieldInfo = fields[i]!;
        // One FieldInfo per variant (SignatureCheck.resolveEnumSignature).
        const sanitizedVariantName: string = sanitizeCIdent(f.name);
        const variantTag: string = `${cTypeName}_tag_${sanitizedVariantName}`;
        variantDecls.push(`    ${variantTag} = ${i},`);
        // Emit the isolated variant struct (§17.4 #2). Empty-variant
        // structs (ZSTs) emit only the ASTER_ZST_MEMBER.
        const variantCName: string = `${mangleName({ modulePath, itemName: name, typeArgFingerprints, witnessShort: null })}_${sanitizedVariantName}_t`;
        variantStructNames.push(variantCName);
        this.layoutWalk.push(`enum ${name} variant ${f.name}`);
        const members = this.variantPayloadMembers(f.ty, subst);
        this.layoutWalk.pop();
        variantHasPayload.push(members.length > 0);
        const payloadDecls: string[] = members.map((m) => `    ${m.cTypeName} ${m.member};`);
        const body: string =
          payloadDecls.length > 0 ? payloadDecls.join("\n") : "    ASTER_ZST_MEMBER;";
        // Use a UNIQUE struct tag for each variant (derived from the
        // variant's mangled name, not the parent enum's name). Using
        // the parent enum's struct tag for all variants causes
        // `redefinition of struct` errors at C compile time.
        variantStructDecls.push(`typedef struct ${variantCName}_s {\n${body}\n} ${variantCName};`);
        if (members.length > 0) {
          // The variant STRUCT is what enters the union — its
          // C size (padded members + trailing round-up) is the union
          // member's size, not the raw sum of payload member bytes
          // (`{ U8; U64; }` occupies 16 bytes, not 9).
          const variantSize: { readonly size: number; readonly align: number } =
            this.padCompositeSize(members);
          if (variantSize.size > maxPayloadSize) {
            maxPayloadSize = variantSize.size;
          }
          if (variantSize.align > maxPayloadAlign) {
            maxPayloadAlign = variantSize.align;
          }
          hasPayload = true;
        }
      }
      this.enumVariantPayloadFlags.set(typeId, variantHasPayload);
      this.enumVariantStructNames.set(typeId, variantStructNames);
      variantDecls.push(`} ${tagTypeName};`);
      // Emit the parent enum struct: tag + union of variants.
      const unionLines: string[] = [];
      for (let i: number = 0; i < fields.length; i += 1) {
        const sanitizedVariantName: string = sanitizeCIdent(fields[i]!.name);
        // The variant struct reference MUST use the same type-arg
        // fingerprints as the variant struct typedef emitted above.
        // Without this, the typedef name and the union member name
        // diverge for any enum that takes generic args (e.g.
        // `Result[T, E]` would typedef `Result_T_E_Ok_t` but reference
        // `Result_Ok_t` in the union — a C compile error).
        const vStruct: string = `${mangleName({ modulePath, itemName: name, typeArgFingerprints, witnessShort: null })}_${sanitizedVariantName}_t`;
        // Union membership mirrors the emitted variant struct exactly
        // (same substitution, same ZST elision) — a variant struct that
        // carries no payload members has no `_data` slot. Re-deriving
        // this from the RAW payload laid out the enum's unsubstituted
        // TypeVars (F0907 for every generic enum with payloads).
        if (!variantHasPayload[i]!) {
          continue;
        }
        unionLines.push(`        ${vStruct} ${sanitizedVariantName};`);
      }
      const unionBody: string = unionLines.join("\n");
      // The tag is stored as an explicit `uint64_t` — the
      // §6.6 Usize discriminant model — instead of a C enum whose size
      // is implementation-defined (the old 1/2/4-byte tag-size guesses
      // disagreed with the C compiler's 4-byte enum, so every computed
      // enum size/align diverged from the emitted typedef). The
      // `typedef enum` above remains the namespace for the per-variant
      // tag constants; every consumer switch/assigns them into the
      // uint64_t member, which C converts exactly.
      const parentBody: string =
        `typedef struct ${cTypeName}_s {\n    uint64_t _tag;\n` +
        (unionBody.length > 0
          ? `    union {\n${unionBody}\n    } _data;\n} ${cTypeName};`
          : `} ${cTypeName};`);
      const allDecls: string =
        `${variantDecls.join("\n")}\n\n` +
        `${variantStructDecls.join("\n\n")}\n\n` +
        `${parentBody}`;
      const repr: TypeRepr = { kind: "Enum", defId, args: [...args] };
      const tagged: { readonly size: number; readonly align: number } = this.taggedCompositeSize(
        hasPayload ? [{ sizeOf: maxPayloadSize, alignOf: maxPayloadAlign }] : [],
      );
      return {
        typeId,
        repr,
        cTypeName,
        isZst: false,
        requiresTypedef: true,
        typedefText: allDecls,
        sizeOf: tagged.size,
        alignOf: tagged.align,
      };
    } finally {
      this.defIdsInProgress.delete(defId);
    }
  }

  /**
   * Compute the layout for a union type (Master Plan §17.6).
   */
  private layoutUnion(typeId: TypeId, defId: DefId, args: readonly TypeId[]): CTypeRecord {
    const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
    const name: string = entry !== undefined ? entry.name : `anon_${defId as number}`;
    const modulePath: string = this.modulePathOf(defId);
    // Phase 4: distinct instantiations produce distinct C typedefs.
    const typeArgFingerprints: string[] = this.computeTypeArgFingerprints(args);
    const cTypeName: string = mangleTypeNameWithArgs(modulePath, name, typeArgFingerprints);
    const sig: Signature = this.checker.signatureOf(defId);
    const fields: readonly FieldInfo[] = sig.fields;
    this.defIdsInProgress.add(defId);
    try {
      const fieldDecls: string[] = [];
      let maxSize: number = 0;
      let maxAlign: number = 1;
      for (let fi: number = 0; fi < fields.length; fi += 1) {
        const f: FieldInfo = fields[fi]!;
        const fieldTy: TypeRepr = this.instantiatedFieldType(defId, args, f.ty, fi);
        this.layoutWalk.push(`union ${name} field ${f.name}`);
        const fieldLayout: CTypeRecord = this.layoutOf(this.interner.intern(fieldTy));
        this.layoutWalk.pop();
        if (fieldLayout.isZst) {
          continue;
        }
        fieldDecls.push(`    ${fieldLayout.cTypeName} ${sanitizeCIdent(f.name)};`);
        if (fieldLayout.sizeOf > maxSize) {
          maxSize = fieldLayout.sizeOf;
        }
        if (fieldLayout.alignOf > maxAlign) {
          maxAlign = fieldLayout.alignOf;
        }
      }
      const body: string = fieldDecls.length > 0 ? fieldDecls.join("\n") : "    ASTER_ZST_MEMBER;";
      // Use a tagged union form so that the forward declaration emitted by
      // `CCodegen.emitModuleForwardDecls` (`typedef union ${cTypeName}_s ${cTypeName};`)
      // is consistent with the complete definition. Anonymous unions cannot
      // be forward-declared in standard C; the tagged form resolves that
      // limitation and lets cyclic references between unions and other
      // aggregates compile cleanly.
      const typedefText: string = `typedef union ${cTypeName}_s {\n${body}\n} ${cTypeName};`;
      const repr: TypeRepr = { kind: "Union", defId, args: [...args] };
      // A C union's size is its maximum member size ROUNDED UP
      // to the union's alignment — `union { [U32; 3]; U64; }` is 16, not
      // 12. The raw max under-reported every padded union.
      return {
        typeId,
        repr,
        cTypeName,
        isZst: false,
        requiresTypedef: true,
        typedefText,
        sizeOf: this.alignUpTo(maxSize, maxAlign),
        alignOf: maxAlign,
      };
    } finally {
      this.defIdsInProgress.delete(defId);
    }
  }

  /**
   * Compute the layout for an opaque type (Master Plan §17.25).
   *
   * Per Spec §4.1, the builtin intrinsic types `MutBypass[T]`,
   * `Maybe[T]`, `Span[T]`, and `Task[T]` are predeclared as
   * `pub opaque type` in `core.aster`. When the codegen encounters
   * such an opaque type, it dispatches to the dedicated layout
   * method ({@link layoutMutBypass}, {@link layoutMaybe},
   * {@link layoutSpan}, {@link layoutTask}) instead of emitting an
   * incomplete struct.
   */
  private layoutOpaque(typeId: TypeId, defId: DefId, args: readonly TypeId[]): CTypeRecord {
    const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
    const name: string = entry !== undefined ? entry.name : `anon_${defId as number}`;
    if (entry !== undefined && (entry.kind === "associatedType" || entry.kind === "genericParam")) {
      this.ice?.(
        "F0907",
        `layoutOf unsubstituted associatedType/genericParam Opaque ${name} (DefId ${defId as number})`,
      );
      return {
        typeId,
        repr: { kind: "Opaque", defId, args: [...args] },
        cTypeName: "aster_ice_typevar_t",
        isZst: false,
        requiresTypedef: false,
        typedefText: null,
        sizeOf: 0,
        alignOf: 1,
      };
    }
    // `Self` and `Nat` are compile-time-only intrinsic types that
    // must never appear as concrete C types.
    if (name === "Self" || name === "Nat") {
      this.ice?.("F0907", `layoutOf unsubstituted ${name} Opaque (DefId ${defId as number})`);
      return {
        typeId,
        repr: { kind: "Opaque", defId, args: [...args] },
        cTypeName: "aster_ice_typevar_t",
        isZst: false,
        requiresTypedef: false,
        typedefText: null,
        sizeOf: 0,
        alignOf: 1,
      };
    }
    // Dispatch to the dedicated layout for builtin intrinsic types.
    // Spec §4.1 / Master Plan §17.2: `Text` and `Bytes` share the
    // Span[U8] fat-pointer layout and are defined in `aster_prelude.h`
    // as `aster_text_t` / `aster_bytes_t` (not per-module opaque shells).
    if (name === "Text" && args.length === 0) {
      return {
        typeId,
        repr: { kind: "Opaque", defId, args: [] },
        cTypeName: "aster_text_t",
        isZst: false,
        requiresTypedef: false,
        typedefText: null,
        sizeOf: 16,
        alignOf: 8,
      };
    }
    if (name === "Bytes" && args.length === 0) {
      return {
        typeId,
        repr: { kind: "Opaque", defId, args: [] },
        cTypeName: "aster_bytes_t",
        isZst: false,
        requiresTypedef: false,
        typedefText: null,
        sizeOf: 16,
        alignOf: 8,
      };
    }
    if (name === "MutBypass" && args.length >= 1) {
      return this.layoutMutBypass(typeId, args[0]!);
    }
    if (name === "Maybe" && args.length >= 1) {
      return this.layoutMaybe(typeId, args[0]!);
    }
    if (name === "Span" && args.length >= 1) {
      return this.layoutSpan(typeId, args[0]!);
    }
    if (name === "Task" && args.length >= 1) {
      return this.layoutTask(typeId, args[0]!);
    }
    // Recovery: Phase 5's `placeholderSignature` (Spec §10.3) returns
    // an `Opaque` selfType when a struct/enum/union's signature is
    // requested during its own recursive resolution (e.g. `Node`
    // contains `ptr Node` fields). The placeholder's `Opaque`
    // TypeRepr leaks into the signature's param/field TypeReprs and
    // is never replaced with the actual `Struct`/`Enum`/`Union`
    // TypeRepr after resolution completes. As a result, the codegen
    // may see `Opaque<Node>` even though `Node` is a regular struct.
    //
    // Detect this case by consulting the actual signature: if the
    // DefId resolves to a struct/enum/union (not an `opaque type`
    // declaration), dispatch to the dedicated layout function. This
    // recovers the named-field layout (`{ int32_t value; Node_t*
    // left; Node_t* right; }`) instead of the opaque byte-array
    // fallback (`{ uint8_t _opaque[24]; }`), which is critical for
    // field accesses like `r.value` / `r.left` / `r.right` to
    // compile.
    const actualSig: Signature = this.checker.signatureOf(defId);
    // Cycle detection: when an `Opaque<X>` placeholder refers to a
    // struct/enum/union whose layout is in progress at this very
    // moment (i.e. we are inside `layoutStruct(X)` / `layoutEnum(X)` /
    // `layoutUnion(X)` for the same `defId`), dispatching to that
    // same layout function would re-enter the field walk and
    // recurse infinitely via the `Fn`-typed field that introduced
    // the `Opaque` placeholder. The TypeId-level `inProgress` cycle
    // detection does NOT catch this case, because `Opaque<X>`'s
    // TypeId is distinct from `Struct<X>` / `Enum<X>` / `Union<X>`'s
    // TypeIds. The recursion would only terminate when the inner
    // `Fn` TypeId hits the non-aggregate fallback in
    // `makeForwardPlaceholder` and returns `void*`, producing an
    // imprecise `void*` field type instead of the precise `Fn`
    // typedef.
    //
    // The fix: return a placeholder `CTypeRecord` whose `cTypeName`
    // matches the struct/enum/union's mangled name (so any `Fn`
    // typedef that references this type as a parameter resolves
    // cleanly against the forward declaration emitted by Pass 0 in
    // `emitModuleForwardDecls`), with `requiresTypedef = false` and
    // `typedefText = null` so that `emitDependentTypedefs` does NOT
    // mark the cTypeName as emitted (which would prevent the full
    // struct typedef from being emitted afterward by the outer
    // `layoutStruct` call).
    if (this.defIdsInProgress.has(defId)) {
      const modulePath: string = this.modulePathOf(defId);
      // Phase 4: use the instantiation-specific mangled name so the
      // placeholder matches the eventual complete definition.
      const typeArgFingerprints: string[] = this.computeTypeArgFingerprints(args);
      const cTypeName: string = mangleTypeNameWithArgs(modulePath, name, typeArgFingerprints);
      return {
        typeId,
        repr: { kind: "Opaque", defId, args: [...args] },
        cTypeName,
        isZst: false,
        requiresTypedef: false,
        typedefText: null,
        sizeOf: 0,
        alignOf: 1,
      };
    }
    if (actualSig.kind === "struct") {
      return this.layoutStruct(typeId, defId, args);
    }
    if (actualSig.kind === "enum") {
      return this.layoutEnum(typeId, defId, args);
    }
    if (actualSig.kind === "union") {
      return this.layoutUnion(typeId, defId, args);
    }
    if (actualSig.kind === "interface") {
      const modulePath: string = this.modulePathOf(defId);
      const existentialCName: string = mangleExistentialTypeName(modulePath, name);
      return {
        typeId,
        repr: { kind: "Opaque", defId, args: [...args] },
        cTypeName: existentialCName,
        isZst: false,
        requiresTypedef: false,
        typedefText: null,
        sizeOf: 16,
        alignOf: 8,
      };
    }
    const modulePath: string = this.modulePathOf(defId);
    const cTypeName: string = mangleOpaqueTypeName(modulePath, name);
    const layout: LayoutInfo | null = actualSig.layout;
    // Per Master Plan §17.25, opaque types should be incomplete in
    // external modules and complete in the defining module. However,
    // the shared workspace header emits ALL typedefs in a single
    // header included by every translation unit, so we cannot
    // distinguish "defining module" from "external module" at the
    // type-layout level.
    //
    // If we emit the opaque type as an incomplete struct
    // (`typedef struct X_s X;`), then any function that returns the
    // opaque type by value will fail to compile ("return type is an
    // incomplete type"). To avoid this, we always emit a complete
    // struct with at least 1 byte. A future turn can implement
    // module-aware emission to restore the proper opacity.
    const opaqueSize: number = layout !== null ? Math.max(1, layout.size) : 1;
    const typedefText: string = `typedef struct ${cTypeName}_s {\n    uint8_t _opaque[${opaqueSize}];\n} ${cTypeName};`;
    const repr: TypeRepr = { kind: "Opaque", defId, args: [...args] };
    return {
      typeId,
      repr,
      cTypeName,
      isZst: false,
      requiresTypedef: true,
      typedefText,
      // The record must describe the EMITTED shell — a struct
      // whose only member is `uint8_t _opaque[N]` has C size N and C
      // alignment 1 (the byte-array member forces it), regardless of the
      // declaration's Phase-5 layout numbers.
      sizeOf: opaqueSize,
      alignOf: 1,
    };
  }

  /**
   * Compute the layout for a reference type (Master Plan §17.16).
   *
   * §17.2's canonical span emission is explicit that `data_ptr` "does not
   * use the C `const` keyword even for `ref`, because Aster's type system
   * handles all mutation bounds checking. Emitting `const` would cause
   * noisy compiler warnings during valid safe pointer casting/reborrowing
   * operations." Shared (`ref`) and mutable borrows of `Text` / `Bytes`
   * therefore lower to the SAME non-const `aster_text_t*` /
   * `aster_bytes_t*` pointer forms — the zero-overhead Text/Bytes ↔
   * Span[U8] interop of §4.1 (e.g. `as_slice`'s
   * `*(addr(*self) as ptr ref Span[Byte])` transmute) relies on the
   * pointer types being IDENTICAL, which a distinct const-qualified
   * struct type would break.
   */
  private layoutRef(typeId: TypeId, inner: TypeId, mutable: boolean): CTypeRecord {
    const innerLayout: CTypeRecord = this.layoutOf(inner);
    const cTypeName: string = `${innerLayout.cTypeName}*`;
    const repr: TypeRepr = { kind: "Ref", inner, mutable };
    return {
      typeId,
      repr,
      cTypeName,
      isZst: false,
      requiresTypedef: false,
      typedefText: null,
      sizeOf: 8,
      alignOf: 8,
    };
  }

  /**
   * Compute the layout for a raw pointer type (Master Plan §17.16).
   */
  private layoutPtr(typeId: TypeId, inner: TypeId): CTypeRecord {
    const innerRepr: TypeRepr = this.interner.resolve(inner);
    // `ptr ref T` shares the C layout of `ref T` (a single machine
    // pointer to `T`). Emitting `T**` would nest an extra indirection
    // and break unsafe identity transmutes such as `Text.as_slice`'s
    // `*(addr(*self) as ptr ref Span[Byte])` (Spec §4.1, §17.16).
    if (innerRepr.kind === "Ref") {
      return this.layoutOf(inner);
    }
    const innerLayout: CTypeRecord = this.layoutOf(inner);
    const cTypeName: string = innerLayout.isZst ? "void*" : `${innerLayout.cTypeName}*`;
    const repr: TypeRepr = { kind: "Ptr", inner };
    return {
      typeId,
      repr,
      cTypeName,
      isZst: false,
      requiresTypedef: false,
      typedefText: null,
      sizeOf: 8,
      alignOf: 8,
    };
  }

  /**
   * Round `value` up to the next multiple of `align`.
   *
   * Purely arithmetic on purpose: JavaScript bitwise operators truncate
   * to int32 and would silently corrupt layout arithmetic at 2 GiB and
   * beyond (see SignatureCheck.alignUp for the same reasoning).
   *
   * @param value - The value to round.
   * @param align - The alignment (power of 2 in practice).
   * @returns The rounded value.
   */
  private alignUpTo(value: number, align: number): number {
    if (align <= 1) {
      return value;
    }
    return Math.ceil(value / align) * align;
  }

  /**
   * C composite padding model shared by every structural size
   * computation (the "structural sizeof ignores padding" root fix).
   *
   * INVARIANT: for every typedef this class emits, the computed
   * `sizeOf`/`alignOf` must equal C's `sizeof`/`_Alignof` for that exact
   * typedef. ISO C places each struct member at the next offset aligned
   * to the member's alignment and rounds the total size up to the
   * composite's alignment; a raw byte-sum silently diverges whenever
   * padding exists — and every consumer of these numbers (the async
   * Task[T] memcpy paths, `_aster_spawn_value`'s byte copy, the CTFE /
   * MetaVm reflection oracles) would then read or report the wrong byte
   * extent with no diagnostic.
   *
   * @param members - Non-ZST members in declaration order.
   * @param packed  - `@packed` declaration: pack(1) semantics — no
   *                  padding anywhere, alignment 1 (both the GCC
   *                  `packed` attribute and the MSVC `pack(push, 1)`
   *                  pragma that the prelude emits).
   * @param alignN  - `@align(N)` declaration: the struct's alignment is
   *                  at least N (GCC `aligned(N)` attribute / MSVC
   *                  `declspec(align(N))` — both max(N, natural)).
   * @returns Size/alignment exactly as the C compiler computes them.
   */
  public padCompositeSize(
    members: ReadonlyArray<{ readonly sizeOf: number; readonly alignOf: number }>,
    packed: boolean = false,
    alignN: number | null = null,
  ): { readonly size: number; readonly align: number } {
    if (packed) {
      let packedSize: number = 0;
      for (const m of members) {
        packedSize += m.sizeOf;
      }
      return { size: packedSize, align: 1 };
    }
    let offset: number = 0;
    let align: number = 1;
    for (const m of members) {
      if (m.alignOf > align) {
        align = m.alignOf;
      }
      offset = this.alignUpTo(offset, m.alignOf) + m.sizeOf;
    }
    if (alignN !== null && alignN > align) {
      align = alignN;
    }
    return { size: this.alignUpTo(offset, align), align };
  }

  /**
   * C union size/alignment model: the union's size
   * is the maximum member size ROUNDED UP to the union's alignment (the
   * maximum member alignment), so `union { [U32; 3]; U64; }` is 16, not
   * 12.
   *
   * @param members - Non-ZST members.
   * @returns Size/alignment exactly as the C compiler computes them.
   */
  private unionCompositeSize(
    members: ReadonlyArray<{ readonly sizeOf: number; readonly alignOf: number }>,
  ): { readonly size: number; readonly align: number } {
    let maxSize: number = 0;
    let align: number = 1;
    for (const m of members) {
      if (m.sizeOf > maxSize) {
        maxSize = m.sizeOf;
      }
      if (m.alignOf > align) {
        align = m.alignOf;
      }
    }
    return { size: this.alignUpTo(maxSize, align), align };
  }

  /**
   * Size/alignment model for a tagged composite of the shape the
   * emitted sum/enum/Maybe typedefs use:
   * `struct { uint64_t _tag; union-or-member … _data; }` (the tag is
   * stored as an explicit `uint64_t`, matching the
   * §6.6 "Usize-sized tag" model in SignatureCheck and removing the
   * implementation-defined size of a C enum from every layout
   * computation; the `typedef enum` remains solely as the namespace for
   * the tag constants, which every consumer compares/assigns into the
   * uint64_t member).
   *
   * @param dataMembers - The payload members of the `_data` union (may
   *                      be empty for a payload-less enum).
   * @param directData  - When the payload is a direct member (Maybe's
   *                      `_data: T`) rather than a union, its size is
   *                      used verbatim (no union round-up — the member's
   *                      own size is already alignment-complete).
   * @returns The composite's size/alignment as C computes them.
   */
  private taggedCompositeSize(
    dataMembers: ReadonlyArray<{ readonly sizeOf: number; readonly alignOf: number }>,
    directData: boolean = false,
  ): { readonly size: number; readonly align: number } {
    const data: { readonly size: number; readonly align: number } = directData
      ? (() => {
          let maxSize: number = 0;
          let align: number = 1;
          for (const m of dataMembers) {
            if (m.sizeOf > maxSize) {
              maxSize = m.sizeOf;
            }
            if (m.alignOf > align) {
              align = m.alignOf;
            }
          }
          return { size: maxSize, align };
        })()
      : this.unionCompositeSize(dataMembers);
    const structAlign: number = Math.max(8, data.align);
    const dataOffset: number = this.alignUpTo(8, structAlign);
    return {
      size: this.alignUpTo(dataOffset + data.size, structAlign),
      align: structAlign,
    };
  }

  /**
   * Pointee layouts stored beside a tuple of references.
   *
   * Returns `null` unless every element is a non-zero-sized `Ref`.
   * Raw `Ptr` tuples stay as the callee wrote them: those pointers
   * address the caller's buffer (`merge_up` returns `ptr T` into the
   * slice). `Ref` tuples such as `(mut Span[T], mut Span[T])` address
   * headers the callee built in its own frame. Callers retarget each
   * `_i` at `_store_i` after the tuple value is copied into the
   * caller's frame (Master Plan §17.23).
   *
   * @param typeId - Tuple type, or any other type.
   * @returns One pointee layout per element, or `null`.
   */
  public refTupleStoreLayouts(typeId: TypeId): readonly CTypeRecord[] | null {
    const repr: TypeRepr = this.interner.resolve(typeId);
    if (repr.kind !== "Tuple" || repr.elems.length < 2) {
      const notRefTuple: readonly CTypeRecord[] | null = null;
      return notRefTuple;
    }
    return this.refTupleStoreLayoutsFromElems(repr.elems);
  }

  /**
   * Pointee layouts for a reference tuple's elements.
   *
   * @param elems - The tuple element types.
   * @returns One pointee layout per element, or `null` when any element
   *   is not a non-zero-sized reference.
   */
  private refTupleStoreLayoutsFromElems(elems: readonly TypeId[]): readonly CTypeRecord[] | null {
    if (elems.length < 2) {
      const tooSmall: readonly CTypeRecord[] | null = null;
      return tooSmall;
    }
    const stores: CTypeRecord[] = [];
    for (const elem of elems) {
      const elemRepr: TypeRepr = this.interner.resolve(elem);
      if (elemRepr.kind !== "Ref") {
        const notRef: readonly CTypeRecord[] | null = null;
        return notRef;
      }
      const pointee: CTypeRecord = this.layoutOf(elemRepr.inner);
      if (pointee.isZst) {
        const zstPointee: readonly CTypeRecord[] | null = null;
        return zstPointee;
      }
      stores.push(pointee);
    }
    return stores;
  }

  /**
   * Compute the layout for a tuple type (Master Plan §17.23).
   */
  private layoutTuple(typeId: TypeId, elems: readonly TypeId[]): CTypeRecord {
    if (elems.length === 1) {
      // 1-tuple has the same layout as the inner type.
      return this.layoutOf(elems[0]!);
    }
    const elemLayouts: CTypeRecord[] = elems.map((e: TypeId) => this.layoutOf(e));
    const elemCNames: string[] = elemLayouts.map((l: CTypeRecord) => l.cTypeName);
    const cTypeName: string = mangleTupleTypeName(elemCNames);
    const fieldDecls: string[] = [];
    let hasNonZstField: boolean = false;
    const sizeParts: { sizeOf: number; alignOf: number }[] = [];
    for (let i: number = 0; i < elemLayouts.length; i += 1) {
      const l: CTypeRecord = elemLayouts[i]!;
      if (l.isZst) {
        continue;
      }
      hasNonZstField = true;
      fieldDecls.push(`    ${l.cTypeName} _${i};`);
      sizeParts.push({ sizeOf: l.sizeOf, alignOf: l.alignOf });
    }
    // A tuple of references is returned by value. The referents are
    // often the callee's locals (a `mut Span` header built on that
    // stack). Copy each pointee into the tuple so the caller can
    // retarget `_i` at `_store_i` after the value lands in its frame.
    const stores: readonly CTypeRecord[] | null = this.refTupleStoreLayoutsFromElems(elems);
    if (stores !== null) {
      for (let i: number = 0; i < stores.length; i += 1) {
        const store: CTypeRecord = stores[i]!;
        fieldDecls.push(`    ${store.cTypeName} _store_${i};`);
        sizeParts.push({ sizeOf: store.sizeOf, alignOf: store.alignOf });
      }
    }
    const body: string = fieldDecls.length > 0 ? fieldDecls.join("\n") : "    ASTER_ZST_MEMBER;";
    const typedefText: string = `typedef struct ${cTypeName}_s {\n${body}\n} ${cTypeName};`;
    const repr: TypeRepr = { kind: "Tuple", elems: [...elems] };
    // Tuples never carry a Phase-5 LayoutInfo (no DefId), so
    // this structural model is the ONLY size source — it must apply the
    // C padding rules (the emitted `struct { _0; _1; … }` is padded by
    // the C compiler) rather than a raw byte-sum.
    const padded: { readonly size: number; readonly align: number } =
      this.padCompositeSize(sizeParts);
    return {
      typeId,
      repr,
      cTypeName,
      isZst: !hasNonZstField,
      requiresTypedef: true,
      typedefText,
      sizeOf: padded.size,
      alignOf: padded.align,
    };
  }

  /**
   * Compute the layout for an array type (Master Plan §17.16.1, §16.2.1 #3).
   */
  private layoutArray(typeId: TypeId, elem: TypeId, length: bigint): CTypeRecord {
    let resolvedLength: bigint = length;
    const constDefId = this.checker.arrayLengthConsts?.get(typeId);
    if (constDefId !== undefined) {
      const metaValue = this.constValues?.get(constDefId);
      if (metaValue !== undefined && metaValue.kind === "Int") {
        resolvedLength = metaValue.n;
      }
    }
    const elemLayout: CTypeRecord = this.layoutOf(elem);
    const cTypeName: string = mangleArrayTypeName(elemLayout.cTypeName, resolvedLength);
    if (elemLayout.isZst) {
      // ZST array: zero-length char array extension (§16.2.1 #3).
      // No numeric length is consumed on this path: the size is 0 and the
      // mangled name formats the `bigint` length directly, so an exact
      // `number` conversion is not required here. (The
      // `Array { elem: Void, length }` const-argument encoding is itself a
      // ZST array, which is why the representability guard below must not
      // run for ZST element layouts.)
      const typedefText: string = `typedef struct ${cTypeName}_s { ASTER_ZST_MEMBER; } ${cTypeName};`;
      const repr: TypeRepr = { kind: "Array", elem, length: resolvedLength };
      return {
        typeId,
        repr,
        cTypeName,
        isZst: true,
        requiresTypedef: true,
        typedefText,
        sizeOf: 0,
        alignOf: 1,
      };
    }
    if (lengthExceedsExactRange(resolvedLength)) {
      // Fail closed: the resolved length (including a const-path length
      // materialized from `arrayLengthConsts` above) cannot convert into
      // the JS `number` domain exactly, so the C array bound and the
      // size-of product would silently round. Emit the fatal ICE and
      // return a poisoned record — the ICE aborts the compilation and
      // discards every translation unit, so the record never reaches
      // emission.
      const walk: string =
        this.layoutWalk.length > 0 ? ` during ${this.layoutWalk.join(" / ")}` : "";
      this.ice?.(
        "F0903",
        `array length ${resolvedLength} is outside the representable range 0..(2^53 - 1)${walk}`,
      );
      return {
        typeId,
        repr: { kind: "Array", elem, length: resolvedLength },
        cTypeName,
        isZst: false,
        requiresTypedef: false,
        typedefText: null,
        sizeOf: 0,
        alignOf: 1,
      };
    }
    const len: number = Number(resolvedLength);
    const typedefText: string = `typedef struct ${cTypeName}_s { ${elemLayout.cTypeName} _data[${len}]; } ${cTypeName};`;
    const repr: TypeRepr = { kind: "Array", elem, length: resolvedLength };
    return {
      typeId,
      repr,
      cTypeName,
      isZst: false,
      requiresTypedef: true,
      typedefText,
      sizeOf: elemLayout.sizeOf * len,
      alignOf: elemLayout.alignOf,
    };
  }

  /**
   * Compute the layout for a span type (Master Plan §17.2).
   */
  private layoutSpan(typeId: TypeId, elem: TypeId): CTypeRecord {
    // `data_ptr` must match `layoutPtr(elem)` so ZST / Void elements
    // become `void*` (Master Plan §17.16 / §17.18), not `aster_void_t*`
    // or a double-indirect `void**` from string-concatenating a
    // `void*` element name.
    const elemPtrLayout: CTypeRecord = this.layoutOf(
      this.interner.intern({ kind: "Ptr", inner: elem }),
    );
    const elemLayout: CTypeRecord = this.layoutOf(elem);
    const cTypeName: string = mangleSpanTypeName(elemLayout.cTypeName);
    const typedefText: string = `typedef struct ${cTypeName}_s {\n    ${elemPtrLayout.cTypeName} data_ptr;\n    size_t len;\n} ${cTypeName};`;
    const repr: TypeRepr = { kind: "Span", elem };
    return {
      typeId,
      repr,
      cTypeName,
      isZst: false,
      requiresTypedef: true,
      typedefText,
      sizeOf: 16,
      alignOf: 8,
    };
  }

  /**
   * Compute the layout for a function type (Master Plan §17.7).
   *
   * Per §17.7, every `Fn` type is lowered into a **closure struct**
   * typedef containing:
   *
   *  - `._fn`: a function pointer whose signature begins with
   *    `void* _env` followed by the closure's declared parameters.
   *  - `._env`: an opaque `void*` environment pointer (the closure
   *    instance populates this with a pointer to its concrete
   *    environment struct; for a global `fun` reference coerced to a
   *    closure, the env is `NULL`).
   *
   * The concrete environment struct typedef is emitted per-closure-site
   * by {@link CClosureLowering.emitSite}; here we only emit the generic
   * closure struct typedef that names the type.
   */
  private layoutFn(
    typeId: TypeId,
    params: readonly TypeId[],
    ret: TypeId,
    raises: readonly TypeId[],
  ): CTypeRecord {
    // Function types compile to closure structs: a function pointer +
    // an environment struct (§17.7). The cTypeName is a mangled
    // typedef name; the actual typedef text emits the closure struct.
    const paramLayouts: CTypeRecord[] = params.map((p: TypeId) => this.layoutOf(p));
    const retLayout: CTypeRecord = this.layoutOf(ret);
    const paramCNames: string[] = paramLayouts.map((l: CTypeRecord) => l.cTypeName);
    // The _fn pointer takes `void* _env` as the first parameter so the
    // same closure struct typedef can carry any concrete environment
    // (Master Plan §17.7).
    const fnPtrParams: string =
      paramCNames.length > 0 ? `void* _env, ${paramCNames.join(", ")}` : "void* _env";
    // If the function raises, the actual return type is the result struct.
    // For Void/Never returns, use C `void` (matching `aster_Void_ret_t`)
    // so the `_fn` pointer's signature is compatible with exec functions
    // and trampolines that return `void` (Master Plan §17.7).
    const retRepr: TypeRepr = this.interner.resolve(ret);
    let effectiveRet: string =
      retRepr.kind === "Void" || retRepr.kind === "Never" ? "void" : retLayout.cTypeName;
    if (raises.length > 0) {
      const errLayout: CTypeRecord = this.layoutOf(raises[0]!);
      effectiveRet = mangleResultTypeName(retLayout.cTypeName, errLayout.cTypeName);
    }
    // Generate a deterministic typedef name from the parameter and
    // return type names.
    const fingerprint: string = `${effectiveRet}_${paramCNames.join("_")}`;
    const cTypeName: string = `aster_fn_${sanitizeCIdent(fingerprint)}_t`;
    const typedefText: string =
      `typedef struct ${cTypeName}_s { ` +
      `${effectiveRet} (*_fn)(${fnPtrParams}); ` +
      `void* _env; ` +
      `} ${cTypeName};`;
    const repr: TypeRepr = { kind: "Fn", params: [...params], ret, raises: [...raises] };
    return {
      typeId,
      repr,
      cTypeName,
      isZst: false,
      requiresTypedef: true,
      typedefText,
      // Function pointer (8) + env pointer (8) = 16 bytes per §17.7.
      sizeOf: 16,
      alignOf: 8,
    };
  }

  /**
   * Compute the layout for an anonymous sum type (Master Plan §17.5).
   */
  private layoutSum(typeId: TypeId, arms: readonly TypeId[]): CTypeRecord {
    // Preserve the Sum.arms order from the type interner (TypeId-sorted).
    // CfgBuilder / Discriminant Eq comparisons use that same index order;
    // sorting by C type name here made `_tag` values disagree with MIR
    // arm indices and broke `item is Text` / nested-union lowering.
    const armLayouts: CTypeRecord[] = arms.map((a: TypeId) => this.layoutOf(a));
    const armCNames: string[] = armLayouts.map((l: CTypeRecord) => l.cTypeName);
    const cTypeName: string = mangleSumTypeName(
      [...armCNames].sort((a: string, b: string) => (a < b ? -1 : a > b ? 1 : 0)),
    );
    const tagDecls: string[] = [`typedef enum {`];
    if (armLayouts.length === 0) {
      tagDecls.push(`    ${cTypeName}_tag_empty = 0,`);
    }
    for (let i: number = 0; i < armLayouts.length; i += 1) {
      const sanitized: string = sanitizeCIdent(armLayouts[i]!.cTypeName);
      tagDecls.push(`    ${cTypeName}_tag_${sanitized} = ${i},`);
    }
    tagDecls.push(`} ${cTypeName}_tag_t;`);
    // Union arm *field* names must NOT reuse the arm's C type name
    // (`aster_Bool_t aster_Bool_t;`, `uint32_t uint32_t;`). Those are keywords /
    // typedef names and are illegal as identifiers in ISO C11.
    // Positional `_arm_N` names stay valid and stable across arms.
    const unionDecls: string[] = [];
    for (let i: number = 0; i < armLayouts.length; i += 1) {
      const layout: CTypeRecord = armLayouts[i]!;
      if (layout.isZst) {
        continue;
      }
      unionDecls.push(`        ${layout.cTypeName} _arm_${i};`);
    }
    const unionBody: string =
      unionDecls.length > 0 ? `    union {\n${unionDecls.join("\n")}\n    } _data;` : "";
    // The tag is stored as an explicit `uint64_t` — the
    // §6.6/§17.5 tag model is an Usize-wide discriminant, and a C enum's
    // size is implementation-defined (4 bytes on the GCC/Clang/MSVC x64
    // targets), which made every computed sum size disagree with the
    // emitted typedef. The `typedef enum` above remains solely as the
    // namespace for the tag constants; every consumer (switch, `==`,
    // compound-literal `._tag =`) assigns/compares the constant into the
    // uint64_t member, which C converts exactly.
    const parentBody: string = `typedef struct ${cTypeName}_s {\n    uint64_t _tag;\n${unionBody}\n} ${cTypeName};`;
    const typedefText: string = `${tagDecls.join("\n")}\n\n${parentBody}`;
    const repr: TypeRepr = { kind: "Sum", arms: [...arms] };
    const tagged: { readonly size: number; readonly align: number } = this.taggedCompositeSize(
      armLayouts
        .filter((l: CTypeRecord) => !l.isZst)
        .map((l: CTypeRecord) => ({ sizeOf: l.sizeOf, alignOf: l.alignOf })),
    );
    return {
      typeId,
      repr,
      cTypeName,
      isZst: false,
      requiresTypedef: true,
      typedefText,
      sizeOf: tagged.size,
      alignOf: tagged.align,
    };
  }

  /**
   * Compute the layout for a structural record type (open/closed).
   *
   * Structural records are emitted as anonymous structs with the field
   * names preserved. Open records are emitted as closed structs (the
   * "open" property is a type-system concept, not a layout concept).
   */
  private layoutStructRecord(
    typeId: TypeId,
    fields: ReadonlyMap<string, TypeId>,
    open: boolean,
  ): CTypeRecord {
    const fieldNames: string[] = Array.from(fields.keys()).sort();
    // Special-case: when a synthesized StructRecord has the exact
    // shape `{ fields: Span[U8] }` (a single field named `fields`
    // whose type is `Span[U8]`), it is the body typechecker's
    // synthesized return type for `Type::info()` calls on
    // `@derive(RuntimeInfo)` types (Spec §17.3). The C codegen emits
    // the actual vtable as `aster_TypeInfo_t` (name + field_count +
    // fields_ptr/fields_len in `aster_prelude.h`), so we alias the
    // synthesized StructRecord to `aster_TypeInfo_t` here. Field
    // projection of `.fields` is rewritten in CExprLowering onto the
    // `fields_ptr`/`fields_len` span. This avoids a "conversion to
    // non-scalar type" C compile error when the call site assigns the
    // `aster_TypeInfo_t` return value into a local of the synthesized
    // StructRecord type — the two type names must match exactly.
    if (fieldNames.length === 1 && fieldNames[0] === "fields" && !open) {
      const fieldTypeId: TypeId = fields.get("fields")!;
      const fieldRepr: TypeRepr = this.interner.resolve(fieldTypeId);
      if (fieldRepr.kind === "Span") {
        const elemRepr: TypeRepr = this.interner.resolve(fieldRepr.elem);
        if (elemRepr.kind === "Primitive" && elemRepr.prim === "U8") {
          const repr: TypeRepr = { kind: "StructRecord", fields, open };
          return {
            typeId,
            repr,
            // Layout matches `aster_TypeInfo_t` in aster_prelude.h:
            // name (16) + field_count (8) + fields_ptr (8) + fields_len (8).
            cTypeName: "aster_TypeInfo_t",
            isZst: false,
            requiresTypedef: false,
            typedefText: null,
            sizeOf: 40,
            alignOf: 8,
          };
        }
      }
    }
    const fieldDecls: string[] = [];
    const recordMembers: { sizeOf: number; alignOf: number }[] = [];
    for (const name of fieldNames) {
      const ty: TypeId = fields.get(name)!;
      const fieldLayout: CTypeRecord = this.layoutOf(ty);
      if (fieldLayout.isZst) {
        continue;
      }
      fieldDecls.push(`    ${fieldLayout.cTypeName} ${sanitizeCIdent(name)};`);
      recordMembers.push({ sizeOf: fieldLayout.sizeOf, alignOf: fieldLayout.alignOf });
    }
    const body: string = fieldDecls.length > 0 ? fieldDecls.join("\n") : "    ASTER_ZST_MEMBER;";
    // Generate a unique name based on the field names + types.
    const fingerprint: string = fieldNames
      .map((n: string) => `${n}_${this.layoutOf(fields.get(n)!).cTypeName}`)
      .join("_");
    // Every field type's cTypeName ends in `_t` by the universal typedef
    // convention, so a non-empty fingerprint already ends in `_t`; append
    // the record suffix only when it is not already present. This keeps
    // the name injective (distinct fingerprints map to distinct names:
    // both-suffixed, both-unsuffixed, or differing tails) and avoids the
    // `_t_t` double-suffix artifact. The empty fingerprint (zero-field
    // record) still receives the suffix.
    const sanitizedFingerprint: string = sanitizeCIdent(fingerprint);
    const cTypeName: string = sanitizedFingerprint.endsWith("_t")
      ? `_record_${sanitizedFingerprint}`
      : `_record_${sanitizedFingerprint}_t`;
    const typedefText: string = `typedef struct ${cTypeName}_s {\n${body}\n} ${cTypeName};`;
    const repr: TypeRepr = { kind: "StructRecord", fields, open };
    // The emitted struct is padded by the C compiler — the
    // computed size/align must be the padded model, not the raw byte-sum.
    const padded: { readonly size: number; readonly align: number } =
      this.padCompositeSize(recordMembers);
    return {
      typeId,
      repr,
      cTypeName,
      isZst: fieldDecls.length === 0,
      requiresTypedef: true,
      typedefText,
      sizeOf: fieldDecls.length === 0 ? 0 : padded.size,
      alignOf: fieldDecls.length === 0 ? 1 : padded.align,
    };
  }

  /**
   * The §19 type-argument fingerprints for a generic interface
   * instance's concrete arguments: one sanitized C type name per
   * argument (the same encoding the struct mangler uses for generic
   * instantiations). Fails when any argument is an unsubstituted hole —
   * a template existential (`any I[T]` inside a generic body
   * pre-monomorphization, or a degraded checker state) has no
   * per-instance C identity and must fall back to the unparameterized
   * template names (which the vtable pipeline only completes for
   * template-representable interfaces — fail-closed elsewhere).
   *
   * @param args - The interface instance's concrete type arguments.
   * @returns One C-type-name fingerprint per argument, or `NotFound`.
   */
  public interfaceInstanceArgFingerprints(
    args: readonly TypeId[],
  ): LookupResult<readonly string[]> {
    if (args.length === 0) {
      return notFound<readonly string[]>();
    }
    const fingerprints: string[] = [];
    for (const arg of args) {
      if (this.isUnsubstitutedHole(arg)) {
        return notFound<readonly string[]>();
      }
      const record: CTypeRecord = this.layoutOf(arg);
      fingerprints.push(sanitizeSegment(record.cTypeName));
    }
    return ok<readonly string[], NotFound>(fingerprints);
  }

  /**
   * Compute the layout for an existential `any Interface` type (Master Plan §17.8).
   *
   * The vtable typedef name and the existential typedef name MUST match
   * the names emitted by {@link CCodegen.emitInterfaceVtableTypedefs}.
   * Both use {@link mangleVtableTypeName} / {@link mangleExistentialTypeName}
   * from {@link CMangler}, which produce fully-qualified names of the
   * form `_aster_<module>__<Interface>_vtable_t` and
   * `_aster_<module>__any_<Interface>_t` respectively. The vtable typedef
   * is emitted once per interface declaration into the shared workspace
   * header; this layout references it by name.
   *
   * A GENERIC interface instance (`any Source[U32]`) whose arguments are
   * fully concrete is its own C type: the per-instance mangled names
   * carry the arguments' C type names, and the referenced vtable typedef
   * is the per-instance one emitted alongside the existential by the
   * dependent-typedef walk. Template references (`args` empty or
   * unsubstituted) keep the unparameterized names.
   *
   * @param typeId     - The existential's TypeId.
   * @param interfaces - The interface set carried by the existential.
   * @returns The C-level layout record for the existential.
   */
  private layoutAny(
    typeId: TypeId,
    interfaces: ReadonlyArray<{ defId: DefId; args: TypeId[] }>,
  ): CTypeRecord {
    // The canonical interned repr carries the
    // existential's assocBounds (Spec §6.9); the reconstructed record
    // must agree with it instead of hardcoding `[]`.
    const sourceRepr: TypeRepr = this.interner.resolve(typeId);
    let assocBounds: ReadonlyArray<AssocBound> = [];
    if (sourceRepr.kind === "Any") {
      assocBounds = sourceRepr.assocBounds;
    }
    // Single-interface existential: 2-word fat pointer (data + vtable).
    // The vtable typedef is emitted by `CCodegen.emitInterfaceVtableTypedefs`
    // using `mangleVtableTypeName(modulePath, interfaceName)`. We
    // reference it here by the same mangled name so the C compiler can
    // resolve the type at compile time.
    if (interfaces.length === 1) {
      const iface: { defId: DefId; args: TypeId[] } = interfaces[0]!;
      const entry: SymbolEntry | undefined = this.defTable.lookup(iface.defId);
      const ifaceName: string = entry !== undefined ? entry.name : `anon_${iface.defId}`;
      const modulePath: string = this.modulePathOf(iface.defId);
      const argFingerprintsRes: LookupResult<readonly string[]> =
        this.interfaceInstanceArgFingerprints(iface.args);
      const argFingerprints: readonly string[] = argFingerprintsRes.ok
        ? argFingerprintsRes.value
        : [];
      const vtableCName: string = mangleVtableTypeName(modulePath, ifaceName, argFingerprints);
      const existentialCName: string = mangleExistentialTypeName(
        modulePath,
        ifaceName,
        argFingerprints,
      );
      const typedefText: string = `typedef struct ${existentialCName}_s {\n    void* _data;\n    const ${vtableCName}* _vtable;\n} ${existentialCName};`;
      const repr: TypeRepr = { kind: "Any", interfaces, assocBounds };
      return {
        typeId,
        repr,
        cTypeName: existentialCName,
        isZst: false,
        requiresTypedef: true,
        typedefText,
        sizeOf: 16,
        alignOf: 8,
      };
    }
    // Multi-interface existential: data + N vtable pointers. The
    // vtable typedef for each interface is emitted by
    // `emitInterfaceVtableTypedefs`; this layout references them by
    // their mangled names. The existential wrapper itself uses a
    // synthesized name composed from the constituent vtable names.
    const vtableCNames: string[] = interfaces.map((i: { defId: DefId; args: TypeId[] }) => {
      const entry: SymbolEntry | undefined = this.defTable.lookup(i.defId);
      const name: string = entry !== undefined ? entry.name : `anon_${i.defId}`;
      const modulePath: string = this.modulePathOf(i.defId);
      const argFingerprintsRes: LookupResult<readonly string[]> =
        this.interfaceInstanceArgFingerprints(i.args);
      return mangleVtableTypeName(
        modulePath,
        name,
        argFingerprintsRes.ok ? argFingerprintsRes.value : [],
      );
    });
    const cTypeName: string = `aster_any_${vtableCNames.map(sanitizeCIdent).join("_and_")}_t`;
    const vtFields: string = vtableCNames
      .map((n: string, i: number) => `    const ${n}* _vt_${i};`)
      .join("\n");
    const typedefText: string = `typedef struct ${cTypeName}_s {\n    void* _data;\n${vtFields}\n} ${cTypeName};`;
    const repr: TypeRepr = { kind: "Any", interfaces, assocBounds };
    return {
      typeId,
      repr,
      cTypeName,
      isZst: false,
      requiresTypedef: true,
      typedefText,
      sizeOf: 8 + 8 * vtableCNames.length,
      alignOf: 8,
    };
  }

  /**
   * Compute the layout for `Never` (Master Plan §17.1).
   */
  private layoutNever(typeId: TypeId): CTypeRecord {
    // `Never` is uninhabited at the type level. C has no uninhabited
    // value type that can be declared as a local, so share the Void
    // ZST struct layout. Assignments to Never locals are dropped as
    // ZST writes (same as Void).
    return {
      typeId,
      repr: { kind: "Never" },
      cTypeName: "aster_void_t",
      isZst: true,
      requiresTypedef: false,
      typedefText: null,
      sizeOf: 0,
      alignOf: 1,
    };
  }

  /**
   * Compute the layout for `Void` (Master Plan §17.1).
   */
  private layoutVoid(typeId: TypeId): CTypeRecord {
    return {
      typeId,
      repr: { kind: "Void" },
      cTypeName: "aster_void_t",
      isZst: true,
      requiresTypedef: false,
      typedefText: null,
      sizeOf: 0,
      alignOf: 1,
    };
  }

  /**
   * Recursively substitute {@link TypeVar} nodes in a {@link TypeRepr}
   * using the given mapping.  Used by {@link layoutStruct},
   * {@link layoutEnum}, and {@link layoutUnion} so that generic
   * struct/enum/union fields resolve to their concrete type arguments
   * (e.g. `Matrix[F32, 4, 4].data` gets `F32` instead of `void*`).
   */
  private substituteTypeVars(repr: TypeRepr, subst: Map<number, TypeId>): TypeRepr {
    // Helper: resolve a TypeId, substitute, intern back to TypeId.
    const sub = (tid: TypeId): TypeId => {
      const resolved: TypeRepr = this.substituteTypeVars(this.interner.resolve(tid), subst);
      return this.interner.intern(resolved);
    };
    switch (repr.kind) {
      case "TypeVar": {
        const replacement: TypeId | undefined = subst.get(repr.id);
        if (replacement !== undefined) {
          return this.interner.resolve(replacement);
        }
        return repr;
      }
      case "Struct":
      case "Enum":
      case "Union":
      case "Opaque":
        return {
          ...repr,
          args: repr.args.map(sub),
        };
      case "EnumVariant":
        return {
          ...repr,
          args: repr.args.map(sub),
        };
      case "Ref":
        return {
          ...repr,
          inner: sub(repr.inner),
        };
      case "Ptr":
        return {
          ...repr,
          inner: sub(repr.inner),
        };
      case "Tuple":
        return {
          ...repr,
          elems: repr.elems.map(sub),
        };
      case "Array":
        return {
          ...repr,
          elem: sub(repr.elem),
        };
      case "Span":
        return {
          ...repr,
          elem: sub(repr.elem),
        };
      case "Fn":
        return {
          ...repr,
          params: repr.params.map(sub),
          ret: sub(repr.ret),
          raises: repr.raises.map(sub),
        };
      case "Sum":
        return {
          ...repr,
          arms: repr.arms.map(sub),
        };
      case "StructRecord": {
        const newFields: [string, TypeId][] = [];
        for (const [fname, ftid] of repr.fields) {
          newFields.push([fname, sub(ftid)]);
        }
        return { ...repr, fields: new Map(newFields) };
      }
      case "Any":
        return {
          ...repr,
          interfaces: repr.interfaces.map((iface) => ({
            ...iface,
            args: iface.args.map(sub),
          })),
          assocBounds: repr.assocBounds.map((b) => ({
            ...b,
            args: b.args.map(sub),
            type: sub(b.type),
          })),
        };
      case "Task":
        return {
          ...repr,
          result: sub(repr.result),
        };
      case "MutBypass":
        return {
          ...repr,
          inner: sub(repr.inner),
        };
      case "Maybe":
        return {
          ...repr,
          inner: sub(repr.inner),
        };
      case "Primitive":
      case "Never":
      case "Void":
      case "Error":
        return repr;
    }
  }

  /**
   * Recursively detect codegen holes without calling {@link layoutOf}.
   *
   * @param typeId   - Type under inspection.
   * @param visiting - TypeIds on the current walk (cycle breaker).
   * @returns `true` if a hole is reachable from `typeId`.
   */
  private isUnsubstitutedHoleId(typeId: TypeId, visiting: Set<number>): boolean {
    const key: number = typeId;
    if (visiting.has(key)) {
      return false;
    }
    visiting.add(key);
    const repr: TypeRepr = this.interner.resolve(typeId);
    switch (repr.kind) {
      case "Error":
        return true;
      case "TypeVar":
        return true;
      case "Primitive":
      case "Never":
      case "Void":
        return false;
      case "Opaque": {
        const entry: SymbolEntry | undefined = this.defTable.lookup(repr.defId);
        if (
          entry !== undefined &&
          (entry.kind === "associatedType" || entry.kind === "genericParam")
        ) {
          return true;
        }
        if (entry !== undefined && (entry.name === "Self" || entry.name === "Nat")) {
          return true;
        }
        return repr.args.some((arg: TypeId): boolean => this.isUnsubstitutedHoleId(arg, visiting));
      }
      case "Ref":
        return this.isUnsubstitutedHoleId(repr.inner, visiting);
      case "Ptr":
        return this.isUnsubstitutedHoleId(repr.inner, visiting);
      case "Span":
        return this.isUnsubstitutedHoleId(repr.elem, visiting);
      case "Array":
        return this.isUnsubstitutedHoleId(repr.elem, visiting);
      case "Task":
        return this.isUnsubstitutedHoleId(repr.result, visiting);
      case "MutBypass":
        return this.isUnsubstitutedHoleId(repr.inner, visiting);
      case "Maybe":
        return this.isUnsubstitutedHoleId(repr.inner, visiting);
      case "Tuple":
        return repr.elems.some((elem: TypeId): boolean =>
          this.isUnsubstitutedHoleId(elem, visiting),
        );
      case "Sum":
        return repr.arms.some((arm: TypeId): boolean => this.isUnsubstitutedHoleId(arm, visiting));
      case "Fn":
        if (this.isUnsubstitutedHoleId(repr.ret, visiting)) {
          return true;
        }
        if (repr.params.some((p: TypeId): boolean => this.isUnsubstitutedHoleId(p, visiting))) {
          return true;
        }
        return repr.raises.some((r: TypeId): boolean => this.isUnsubstitutedHoleId(r, visiting));
      case "Struct":
      case "Enum":
      case "Union":
        return repr.args.some((arg: TypeId): boolean => this.isUnsubstitutedHoleId(arg, visiting));
      case "EnumVariant":
        return repr.args.some((arg: TypeId): boolean => this.isUnsubstitutedHoleId(arg, visiting));
      case "StructRecord":
        return Array.from(repr.fields.values()).some((fieldTid: TypeId): boolean =>
          this.isUnsubstitutedHoleId(fieldTid, visiting),
        );
      case "Any":
        for (const iface of repr.interfaces) {
          if (
            iface.args.some((arg: TypeId): boolean => this.isUnsubstitutedHoleId(arg, visiting))
          ) {
            return true;
          }
        }
        return repr.assocBounds.some((bound): boolean =>
          this.isUnsubstitutedHoleId(bound.type, visiting),
        );
    }
  }

  /**
   * Unspecialized generic template (not `{ kind: "Error" }`).
   *
   * @param typeId   - Type under inspection.
   * @param visiting - Cycle breaker.
   * @returns `true` when this is a generic template type.
   */
  private isGenericTemplateTypeId(typeId: TypeId, visiting: Set<number>): boolean {
    const key: number = typeId;
    if (visiting.has(key)) {
      return false;
    }
    visiting.add(key);
    const repr: TypeRepr = this.interner.resolve(typeId);
    switch (repr.kind) {
      case "Error":
        return false;
      case "TypeVar":
        return true;
      case "Primitive":
      case "Never":
      case "Void":
        return false;
      case "Opaque": {
        const entry: SymbolEntry | undefined = this.defTable.lookup(repr.defId);
        if (
          entry !== undefined &&
          (entry.kind === "associatedType" || entry.kind === "genericParam")
        ) {
          return true;
        }
        if (entry !== undefined && (entry.name === "Self" || entry.name === "Nat")) {
          return true;
        }
        return this.isGenericNominalTemplate(repr.defId, repr.args, visiting);
      }
      case "Ref":
        return this.isGenericTemplateTypeId(repr.inner, visiting);
      case "Ptr":
        return this.isGenericTemplateTypeId(repr.inner, visiting);
      case "Span":
        return this.isGenericTemplateTypeId(repr.elem, visiting);
      case "Array":
        return this.isGenericTemplateTypeId(repr.elem, visiting);
      case "Task":
        return this.isGenericTemplateTypeId(repr.result, visiting);
      case "MutBypass":
        return this.isGenericTemplateTypeId(repr.inner, visiting);
      case "Maybe":
        return this.isGenericTemplateTypeId(repr.inner, visiting);
      case "Tuple":
        return repr.elems.some((elem: TypeId): boolean =>
          this.isGenericTemplateTypeId(elem, visiting),
        );
      case "Sum":
        return repr.arms.some((arm: TypeId): boolean =>
          this.isGenericTemplateTypeId(arm, visiting),
        );
      case "Fn":
        if (this.isGenericTemplateTypeId(repr.ret, visiting)) {
          return true;
        }
        if (repr.params.some((p: TypeId): boolean => this.isGenericTemplateTypeId(p, visiting))) {
          return true;
        }
        return repr.raises.some((r: TypeId): boolean => this.isGenericTemplateTypeId(r, visiting));
      case "Struct":
      case "Enum":
      case "Union":
        return this.isGenericNominalTemplate(repr.defId, repr.args, visiting);
      case "EnumVariant":
        return this.isGenericNominalTemplate(repr.enumDefId, repr.args, visiting);
      case "StructRecord":
        return Array.from(repr.fields.values()).some((fieldTid: TypeId): boolean =>
          this.isGenericTemplateTypeId(fieldTid, visiting),
        );
      case "Any":
        for (const iface of repr.interfaces) {
          if (
            iface.args.some((arg: TypeId): boolean => this.isGenericTemplateTypeId(arg, visiting))
          ) {
            return true;
          }
        }
        return repr.assocBounds.some((bound): boolean =>
          this.isGenericTemplateTypeId(bound.type, visiting),
        );
    }
  }

  /**
   * A nominal type is an unspecialized generic template when any
   * argument is still a TypeVar / `Self` hole, or when the definition
   * has generic parameters but this TypeRepr carries no arguments
   * (`Counted` meaning `Counted[T]`, Master Plan §15.4).
   *
   * @param defId    - Struct / enum / union / opaque DefId.
   * @param args     - Instantiation arguments (empty = unspecialized).
   * @param visiting - Cycle breaker.
   * @returns `true` when this is not a C-representable instantiation.
   */
  private isGenericNominalTemplate(
    defId: DefId,
    args: readonly TypeId[],
    visiting: Set<number>,
  ): boolean {
    if (args.some((arg: TypeId): boolean => this.isGenericTemplateTypeId(arg, visiting))) {
      return true;
    }
    if (args.length > 0) {
      return false;
    }
    return this.checker.signatureOf(defId).genericParams.length > 0;
  }

  /**
   * Map a generic instantiation's type arguments onto every TypeVar id
   * that appears in the template signature (DefId, name, and position).
   *
   * AMU reload allocates fresh generic-param DefIds; field TypeVars may
   * still carry the encode-time ids. Matching only `genericParams[i]`
   * would leave `T` unsubstituted in `Maybe[Usize]` and ICE `F0907`.
   *
   * @param sig  - Aggregate signature.
   * @param args - Concrete type arguments (`Maybe[Usize]` → `[Usize]`).
   * @returns Substitution map (empty when `args` is empty).
   */
  private buildGenericSubst(sig: Signature, args: readonly TypeId[]): Map<number, TypeId> {
    const subst: Map<number, TypeId> = new Map();
    if (args.length === 0) {
      return subst;
    }
    const n: number = Math.min(sig.genericParams.length, args.length);
    for (let i: number = 0; i < n; i += 1) {
      subst.set(sig.genericParams[i]!, args[i]!);
    }
    for (let i: number = 0; i < n; i += 1) {
      const gpSym: SymbolEntry | undefined = this.defTable.lookup(sig.genericParams[i]!);
      if (gpSym === undefined) {
        continue;
      }
      for (const f of sig.fields) {
        this.bindTypeVarsByName(f.ty, gpSym.name, args[i]!, subst);
      }
    }
    if (sig.genericParams.length === 0) {
      subst.set(0, args[0]!);
      const ids: number[] = [];
      for (const f of sig.fields) {
        this.collectTypeVarIds(f.ty, ids);
      }
      const unique: number[] = [];
      for (const id of ids) {
        if (!subst.has(id) && !unique.includes(id)) {
          unique.push(id);
        }
      }
      if (unique.length === args.length) {
        for (let i: number = 0; i < unique.length; i += 1) {
          subst.set(unique[i]!, args[i]!);
        }
      } else if (unique.length > 0 && args.length === 1) {
        for (const id of unique) {
          subst.set(id, args[0]!);
        }
      }
    }
    return subst;
  }

  /**
   * Bind TypeVars in `repr` whose DefTable name equals `paramName`.
   *
   * @param repr      - Type that may mention TypeVars.
   * @param paramName - Generic parameter source name (`T`).
   * @param arg       - Concrete argument for that parameter.
   * @param subst     - Map to extend.
   */
  private bindTypeVarsByName(
    repr: TypeRepr,
    paramName: string,
    arg: TypeId,
    subst: Map<number, TypeId>,
  ): void {
    if (repr.kind === "TypeVar") {
      const sym: SymbolEntry | undefined = this.defTable.lookup(repr.id as DefId);
      if (sym !== undefined && sym.name === paramName) {
        subst.set(repr.id, arg);
      }
      return;
    }
    const ids: number[] = [];
    this.collectTypeVarIds(repr, ids);
    for (const id of ids) {
      const sym: SymbolEntry | undefined = this.defTable.lookup(id as DefId);
      if (sym !== undefined && sym.name === paramName) {
        subst.set(id, arg);
      }
    }
  }

  /**
   * Collect TypeVar ids reachable from `repr`.
   *
   * @param repr - Type to walk.
   * @param out  - Accumulator.
   */
  private collectTypeVarIds(repr: TypeRepr, out: number[]): void {
    switch (repr.kind) {
      case "TypeVar":
        out.push(repr.id);
        return;
      case "Ref":
      case "Ptr":
      case "MutBypass":
      case "Maybe":
        this.collectTypeVarIds(this.interner.resolve(repr.inner), out);
        return;
      case "Span":
      case "Array":
        this.collectTypeVarIds(this.interner.resolve(repr.elem), out);
        return;
      case "Task":
        this.collectTypeVarIds(this.interner.resolve(repr.result), out);
        return;
      case "Tuple":
        for (const e of repr.elems) {
          this.collectTypeVarIds(this.interner.resolve(e), out);
        }
        return;
      case "Sum":
        for (const a of repr.arms) {
          this.collectTypeVarIds(this.interner.resolve(a), out);
        }
        return;
      case "Fn":
        this.collectTypeVarIds(this.interner.resolve(repr.ret), out);
        for (const p of repr.params) {
          this.collectTypeVarIds(this.interner.resolve(p), out);
        }
        for (const r of repr.raises) {
          this.collectTypeVarIds(this.interner.resolve(r), out);
        }
        return;
      case "Struct":
      case "Enum":
      case "Union":
      case "Opaque":
        for (const a of repr.args) {
          this.collectTypeVarIds(this.interner.resolve(a), out);
        }
        return;
      case "EnumVariant":
        for (const a of repr.args) {
          this.collectTypeVarIds(this.interner.resolve(a), out);
        }
        return;
      case "StructRecord":
        for (const tid of repr.fields.values()) {
          this.collectTypeVarIds(this.interner.resolve(tid), out);
        }
        return;
      case "Any":
        for (const iface of repr.interfaces) {
          for (const a of iface.args) {
            this.collectTypeVarIds(this.interner.resolve(a), out);
          }
        }
        for (const bound of repr.assocBounds) {
          this.collectTypeVarIds(this.interner.resolve(bound.type), out);
        }
        return;
      case "Primitive":
      case "Never":
      case "Void":
      case "Error":
        return;
    }
  }

  /**
   * Whether `repr` is the interface `Self` type (Opaque or TypeVar).
   *
   * @param repr - Resolved type.
   * @returns `true` when this is unsubstituted `Self`.
   */
  private isSelfTypeRepr(repr: TypeRepr): boolean {
    if (repr.kind === "Opaque") {
      const entry: SymbolEntry | undefined = this.defTable.lookup(repr.defId);
      return entry !== undefined && entry.name === "Self";
    }
    if (repr.kind === "TypeVar") {
      const entry: SymbolEntry | undefined = this.defTable.lookup(repr.id as DefId);
      return entry !== undefined && entry.kind === "genericParam" && entry.name === "Self";
    }
    return false;
  }

  /**
   * §17.8 `Self` erasure for a vtable operand: `void*` / `const void*`,
   * or `null` when the type is not `Self` / `ref Self` / `ptr Self`.
   *
   * @param typeId - Vtable method operand type.
   * @returns Erased C type, or `NotFound` when the operand is not `Self`.
   */
  private vtableSelfEraseCType(typeId: TypeId): LookupResult<string> {
    const repr: TypeRepr = this.interner.resolve(typeId);
    if (this.isSelfTypeRepr(repr)) {
      return ok<string, NotFound>("void*");
    }
    if (repr.kind === "Ref" && this.isSelfTypeRepr(this.interner.resolve(repr.inner))) {
      return ok<string, NotFound>(repr.mutable ? "void*" : "const void*");
    }
    if (repr.kind === "Ptr" && this.isSelfTypeRepr(this.interner.resolve(repr.inner))) {
      return ok<string, NotFound>("void*");
    }
    return notFound<string>();
  }

  /**
   * Unsubstituted `TypeVar` has no C layout (Master Plan §17 / F0907).
   * The dummy record exists only so the current walk can unwind after
   * the ICE; aborted compilations discard every translation unit.
   *
   * @param typeId - Interned TypeVar TypeId.
   * @param id     - TypeVar id.
   * @returns A dummy record after firing `F0907`.
   */
  private layoutTypeVar(typeId: TypeId, id: number): CTypeRecord {
    const sym: SymbolEntry | undefined = this.defTable.lookup(id as DefId);
    const name: string = sym !== undefined ? sym.name : "?";
    const kind: string = sym !== undefined ? sym.kind : "unknown";
    const walk: string = this.layoutWalk.length > 0 ? ` during ${this.layoutWalk.join(" / ")}` : "";
    this.ice?.(
      "F0907",
      `layoutOf unsubstituted TypeVar id=${id} name=${name} kind=${kind} (TypeId ${typeId as number})${walk}`,
    );
    return {
      typeId,
      repr: { kind: "TypeVar", id },
      cTypeName: "aster_ice_typevar_t",
      isZst: false,
      requiresTypedef: false,
      typedefText: null,
      sizeOf: 0,
      alignOf: 1,
    };
  }

  /**
   * Compute the layout for a `Task[T]` type (Master Plan §17.13).
   *
   * `Task[T]` has a dual representation in the type system: `spawn`
   * produces `Task(T)` (TypeRepr kind "Task"), while method signatures
   * use `Struct(Task, [T])` (kind "Struct"). Both MUST resolve to the
   * same C type and struct layout to avoid incompatible pointer types.
   *
   * The canonical layout is `core.aster`'s `@repr(C) struct Task[T]`,
   * which has fields `coro_ptr`, `vtable`, `consumed`, `is_spawned`.
   * We delegate to `layoutStruct()` so that method bodies (cancel,
   * finalize, poll, etc.) that access these fields compile correctly.
   */
  private layoutTask(typeId: TypeId, result: TypeId): CTypeRecord {
    // Look up the Task struct DefId from the core module's type namespace.
    const coreScope = this.defTable.lookupModuleNamespace("core");
    if (coreScope !== undefined) {
      const taskBinding = coreScope.lookupLocal("type", "Task");
      if (taskBinding !== null) {
        // Delegate to layoutStruct with [result] as the type argument.
        // This produces the canonical core.aster struct layout with
        // fields coro_ptr, vtable, consumed, is_spawned — matching
        // what the Task method bodies expect.
        return this.layoutStruct(typeId, taskBinding.defId, [result]);
      }
    }
    // Fallback: if the core module is not available (single-file /
    // ephemeral-manifest builds), emit the SAME field layout as
    // core.aster's `@repr(C) struct Task[T]` — `coro_ptr`, `vtable`,
    // `consumed`, `is_spawned`. Every consumer hardcodes those names:
    // the async constructor (CAsyncLowering `_task.coro_ptr = _frame`),
    // the spawn/await intrinsics (CExprLowering `X.coro_ptr`,
    // `X.consumed = 1`, `X.is_spawned`), cancel lowering (CStmtLowering
    // `.coro_ptr = NULL`), and the runtime join helper
    // (`_aster_await_task(coro_ptr, vtable, is_spawned)`). The previous
    // fallback layout (`_frame`/`_ready`/`_cancelled`) matched nothing
    // and made single-file await builds emit non-compiling C with
    // reported success. `aster_Bool_t` (prelude typedef for
    // uint8_t) mirrors core's `consumed: Bool`/`is_spawned: Bool`
    // fields; size 8+8+1+1 → padded 24, align 8, as before.
    const resultLayout: CTypeRecord = this.layoutOf(result);
    const cTypeName: string = mangleTaskTypeName(resultLayout.cTypeName);
    const typedefText: string =
      `typedef struct ${cTypeName}_s {\n` +
      `    void* coro_ptr;\n` +
      `    const aster_task_vtable_t* vtable;\n` +
      `    aster_Bool_t consumed;\n` +
      `    aster_Bool_t is_spawned;\n` +
      `} ${cTypeName};`;
    const repr: TypeRepr = { kind: "Task", result };
    return {
      typeId,
      repr,
      cTypeName,
      isZst: false,
      requiresTypedef: true,
      typedefText,
      sizeOf: 24,
      alignOf: 8,
    };
  }

  /**
   * Compute the layout for a `MutBypass[T]` type (Master Plan §17.17).
   */
  private layoutMutBypass(typeId: TypeId, inner: TypeId): CTypeRecord {
    const innerLayout: CTypeRecord = this.layoutOf(inner);
    const cTypeName: string = mangleMutBypassTypeName(innerLayout.cTypeName);
    const typedefText: string = `typedef struct ${cTypeName}_s { ${innerLayout.cTypeName} _inner; } ${cTypeName};`;
    const repr: TypeRepr = { kind: "MutBypass", inner };
    return {
      typeId,
      repr,
      cTypeName,
      isZst: innerLayout.isZst,
      requiresTypedef: true,
      typedefText,
      sizeOf: innerLayout.sizeOf,
      alignOf: innerLayout.alignOf,
    };
  }

  /**
   * Compute the layout for a `Maybe[T]` type (Master Plan §17.4).
   *
   * For pointer-typed payloads, the niche optimization is applied
   * (NULL = none). For non-pointer payloads, the standard tagged-union
   * layout is used.
   */
  private layoutMaybe(typeId: TypeId, inner: TypeId): CTypeRecord {
    const innerLayout: CTypeRecord = this.layoutOf(inner);
    const cTypeName: string = mangleMaybeTypeName(innerLayout.cTypeName);
    const repr: TypeRepr = { kind: "Maybe", inner };
    // For pointer-typed payloads, apply niche optimization.
    if (innerLayout.cTypeName.endsWith("*")) {
      const typedefText: string = `typedef struct ${cTypeName}_s { ${innerLayout.cTypeName} _ptr; } ${cTypeName};`;
      return {
        typeId,
        repr,
        cTypeName,
        isZst: false,
        requiresTypedef: true,
        typedefText,
        sizeOf: 8,
        alignOf: 8,
      };
    }
    // Standard tagged union for non-pointer payloads. The tag
    // is stored as an explicit `uint64_t` (matching layoutSum/layoutEnum
    // and the §6.6 Usize-discriminant model), and the computed size/align
    // are the C model of the emitted typedef — the previous `1 + inner`
    // computation counted neither the real tag width nor the padding
    // that C inserts between the 8-byte tag and an aligned `_data`
    // member (`Maybe[U64]` occupies 16 bytes, not 9).
    const typedefText: string =
      `typedef enum { ${cTypeName}_tag_none = 0, ${cTypeName}_tag_some = 1 } ${cTypeName}_tag_t;\n` +
      `typedef struct ${cTypeName}_s {\n    uint64_t _tag;\n    ${innerLayout.cTypeName} _data;\n} ${cTypeName};`;
    const tagged: { readonly size: number; readonly align: number } = this.taggedCompositeSize(
      [{ sizeOf: innerLayout.sizeOf, alignOf: innerLayout.alignOf }],
      true,
    );
    return {
      typeId,
      repr,
      cTypeName,
      isZst: false,
      requiresTypedef: true,
      typedefText,
      sizeOf: tagged.size,
      alignOf: tagged.align,
    };
  }

  /**
   * Compute the layout for the `Error` (poison) type.
   *
   * Poisoned `{ kind: "Error" }` structures must never reach C
   * lowering (Master Plan §6.3). If they do, this is `fatal` `F0906`.
   */
  private layoutError(typeId: TypeId): CTypeRecord {
    const walk: string = this.layoutWalk.length > 0 ? ` during ${this.layoutWalk.join(" / ")}` : "";
    this.ice?.("F0906", `layoutOf Error type (TypeId ${typeId as number})${walk}`);
    return {
      typeId,
      repr: { kind: "Error" },
      cTypeName: "aster_ice_error_t",
      isZst: false,
      requiresTypedef: false,
      typedefText: null,
      sizeOf: 0,
      alignOf: 1,
    };
  }

  /**
   * Look up the module path for a DefId via its SymbolEntry.
   *
   * @param defId - The DefId.
   * @returns The module namespace path, or `"_anon"` if unknown.
   */
  private modulePathOf(defId: DefId): string {
    // Consult the namespace resolver first (CCodegen.namespaceOf)
    // so that vtable and existential typedef names match the names
    // emitted by CCodegen.emitInterfaceVtableTypedefs(). This fixes
    // the mismatch where the vtable typedef uses `namespaceOf` →
    // `_aster_core__Equatable_vtable_t` but the existential struct
    // reference fell back to `entry.name` →
    // `_aster_Equatable__Equatable_vtable_t`.
    if (this.namespaceResolver !== undefined) {
      const ns: string | undefined = this.namespaceResolver(defId);
      if (ns !== undefined) {
        return ns;
      }
    }
    const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
    if (entry === null || entry === undefined) {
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
   * Convert a {@link LayoutInfo} repr into the macro tokens that apply
   * the repr to a struct definition, in compiler-portable form: the
   * prelude's portability macros expand per compiler family (GCC/Clang
   * use attribute syntax, MSVC uses the pack pragma and declspec
   * alignment — Master Plan §17.14 and §6.2.1).
   *
   * @param layout - The layout info, or `null` for default layout.
   * @returns `prefix` lines emitted before `typedef`, `spec` tokens
   *          emitted between `struct` and the tag, and `suffix` lines
   *          emitted after the typedef's closing `;`.
   */
  private layoutAttributes(layout: LayoutInfo | null): {
    prefix: string;
    spec: string;
    suffix: string;
  } {
    if (layout === null) {
      return { prefix: "", spec: "", suffix: "" };
    }
    switch (layout.repr.kind) {
      case "Default":
      case "C":
      case "Transparent":
        return { prefix: "", spec: "", suffix: "" };
      case "Packed":
        return {
          prefix: "ASTER_PACK_PUSH\n",
          spec: "ASTER_PACKED_STRUCT_ATTR ",
          suffix: "\nASTER_PACK_POP",
        };
      case "Align":
        return { prefix: "", spec: `ASTER_ALIGNED_STRUCT(${layout.repr.n}) `, suffix: "" };
    }
  }

  /**
   * The set of all typedef cTypeNames that have been emitted so far.
   *
   * Used by the codegen orchestrator to emit each typedef exactly
   * once across the workspace.
   */
  public get emittedTypedefSet(): readonly string[] {
    return Array.from(this.emittedTypedefs);
  }

  /**
   * Mark a typedef as emitted so subsequent references skip the
   * emission.
   *
   * @param cTypeName - The C type name whose typedef was emitted.
   */
  public markEmitted(cTypeName: string): void {
    this.emittedTypedefs.add(cTypeName);
  }

  /**
   * Check whether a typedef has already been emitted.
   *
   * @param cTypeName - The C type name to check.
   * @returns `true` iff the typedef was already emitted.
   */
  public isEmitted(cTypeName: string): boolean {
    return this.emittedTypedefs.has(cTypeName);
  }

  /**
   * Register and lay out a result-struct type for a function that raises.
   *
   * Per §17.10, functions with a non-empty `raises` list return a tagged result
   * struct which contains an `_is_err` flag, and a union of `_ok` and `_err`.
   *
   * @param okTypeId  - The TypeId of the success (Ok) payload.
   * @param errTypeId - The TypeId of the error (Err) payload.
   * @returns The CTypeRecord describing the result struct.
   */
  public registerResultType(okTypeId: TypeId, errTypeId: TypeId): CTypeRecord {
    if (
      this.interner.resolve(okTypeId).kind === "TypeVar" ||
      this.interner.resolve(errTypeId).kind === "TypeVar" ||
      this.isGenericTemplateType(okTypeId) ||
      this.isGenericTemplateType(errTypeId)
    ) {
      this.ice?.(
        "F0907",
        `registerResultType demanded C layout of generic template ok=${this.interner.resolve(okTypeId).kind} err=${this.interner.resolve(errTypeId).kind}`,
      );
    }
    const okLayout = this.layoutOf(okTypeId);
    const errLayout = this.layoutOf(errTypeId);
    const cTypeName = mangleResultTypeName(okLayout.cTypeName, errLayout.cTypeName);

    const typedefText =
      `typedef struct {\n` +
      `    uint8_t _is_err;\n` +
      `    union {\n` +
      `        ${okLayout.cTypeName} _ok;\n` +
      `        ${errLayout.cTypeName} _err;\n` +
      `    };\n` +
      `} ${cTypeName};`;

    // C-true model of the emitted result struct — the union of
    // the ok/err payloads (rounded up to its alignment), placed after the
    // 1-byte `_is_err` flag at the next aligned offset, with the total
    // rounded up to the struct's alignment.
    const unionSize: { readonly size: number; readonly align: number } = this.unionCompositeSize([
      { sizeOf: okLayout.sizeOf, alignOf: okLayout.alignOf },
      { sizeOf: errLayout.sizeOf, alignOf: errLayout.alignOf },
    ]);
    const structAlign: number = Math.max(1, unionSize.align);
    const dataOffset: number = this.alignUpTo(1, structAlign);
    const resultSize: { readonly size: number; readonly align: number } = {
      size: this.alignUpTo(dataOffset + unionSize.size, structAlign),
      align: structAlign,
    };

    return {
      typeId: makeTypeId(-1),
      repr: { kind: "Error" },
      cTypeName,
      isZst: false,
      requiresTypedef: true,
      typedefText,
      // The computed size must be the C model of the emitted
      // `{ uint8_t _is_err; union { _ok; _err; }; }` — flag, padding to
      // the union's alignment, union, trailing round-up. The previous
      // `1 + max(ok, err)` computation counted none of those steps.
      sizeOf: resultSize.size,
      alignOf: resultSize.align,
    };
  }
}

/**
 * Map an Aster primitive type name to its C type name.
 *
 * Per Master Plan §17.1.
 *
 * @param prim - The Aster primitive type name.
 * @returns The C type name.
 */
export function primitiveCName(prim: PrimitiveType): string {
  switch (prim) {
    case "Bool":
      return "aster_Bool_t";
    case "I8":
      return "int8_t";
    case "I16":
      return "int16_t";
    case "I32":
      return "int32_t";
    case "I64":
      return "int64_t";
    case "I128":
      return "aster_I128_t";
    case "U8":
      return "uint8_t";
    case "U16":
      return "uint16_t";
    case "U32":
      return "uint32_t";
    case "U64":
      return "uint64_t";
    case "U128":
      return "aster_U128_t";
    case "Isize":
      return "intptr_t";
    case "Usize":
      return "size_t";
    case "F32":
      return "float";
    case "F64":
      return "double";
    case "Char":
      return "uint32_t";
  }
}

/**
 * Compute the size in bytes of an Aster primitive type.
 *
 * @param prim - The Aster primitive type name.
 * @returns The size in bytes.
 */
export function primitiveSizeOf(prim: PrimitiveType): number {
  switch (prim) {
    case "Bool":
      return 1;
    case "I8":
      return 1;
    case "I16":
      return 2;
    case "I32":
      return 4;
    case "I64":
      return 8;
    case "I128":
      return 16;
    case "U8":
      return 1;
    case "U16":
      return 2;
    case "U32":
      return 4;
    case "U64":
      return 8;
    case "U128":
      return 16;
    case "Isize":
      return 8;
    case "Usize":
      return 8;
    case "F32":
      return 4;
    case "F64":
      return 8;
    case "Char":
      return 4;
  }
}

/**
 * Compute the alignment in bytes of an Aster primitive type.
 *
 * The values model the Master Plan's 64-bit host targets (LP64):
 * `Isize`/`Usize` are pointer-sized 8 bytes, matching the `intptr_t` /
 * `size_t` C types of §17.1. I128/U128 alignment is 16 on every compiler
 * family: GCC/Clang provide it through the native `__int128` type, and
 * the prelude's soft two-limb fallback struct is explicitly 16-byte
 * aligned so the transpiler-side and C-side layouts agree everywhere.
 *
 * @param prim - The Aster primitive type name.
 * @returns The alignment in bytes.
 */
export function primitiveAlignOf(prim: PrimitiveType): number {
  return primitiveSizeOf(prim);
}

/**
 * Sanitize an Aster source identifier into a valid C identifier.
 *
 * Replaces non-identifier characters with `_`. Preserves the original
 * name as much as possible for debugging readability.
 *
 * @param name - The source name.
 * @returns A valid C identifier.
 */
export function sanitizeCIdent(name: string): string {
  if (name.length === 0) {
    return "_";
  }
  let out: string = "";
  for (let i: number = 0; i < name.length; i += 1) {
    const c: string = name.charAt(i);
    if ((c >= "A" && c <= "Z") || (c >= "a" && c <= "z") || (c >= "0" && c <= "9") || c === "_") {
      out += c;
    } else {
      out += "_";
    }
  }
  const first: string = out.charAt(0);
  if (!((first >= "A" && first <= "Z") || (first >= "a" && first <= "z") || first === "_")) {
    out = `_${out}`;
  }
  return out;
}
