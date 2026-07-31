/**
 * @file CDeclLowering.ts
 * @module asterc.phase10_codegen_c.cdecl_lowering
 *
 * Top-level declaration lowering: Aster `Decl` AST nodes → C
 * forward declarations, typedefs, and function signatures
 * (Master Plan §16.1, §17.3, §17.4, §17.6, §17.8, §17.18, §17.19).
 *
 * The decl lowering runs in TWO passes:
 *
 *  1. Forward-declaration pass: emits all typedefs and function
 *     prototypes BEFORE any function body. This ensures C can resolve
 *     forward references (mutual recursion, cross-module references).
 *  2. Definition pass: emits the function bodies (delegated to
 *     {@link CStmtLowering} and {@link CExprLowering}).
 *
 * Per §17.18, top-level `const` declarations compile to `static const`
 * C declarations; `static` declarations compile to `static` (mutable)
 * C declarations; `extern` blocks compile to `extern` declarations
 * with no body.
 */

import type { CEmitter } from "./CEmitter";
import type { DefId, SymbolEntry } from "../common/Symbol";
import type { DefTable } from "../phase4_resolve/DefTable";
import type { SignatureChecker, Signature } from "../phase5_signature_type/SignatureCheck";
import type { TypeInterner, TypeId, TypeRepr } from "../common/Types";
import type {
  Decl,
  FunDecl,
  ConstDecl,
  StaticDecl,
  ExternDecl,
  StructDecl,
  EnumDecl,
  UnionDecl,
} from "../phase3_parser/AstNodes";
import { CTypeLayout } from "./CTypeLayout";
import { mangleName, mangleConstName, mangleStaticName } from "./CMangler";
import { isExternallyDeclaredName } from "./CStdlibNames";

/**
 * The top-level declaration lowering.
 *
 * Constructed once per module being lowered. The lowering walks the
 * module's declarations and emits each one's C-level forward
 * declaration. Function bodies are emitted separately by the
 * definition pass.
 */
export class CDeclLowering {
  /** The DefTable. */
  private readonly defTable: DefTable;
  /** The signature checker. */
  private readonly checker: SignatureChecker;
  /** The type interner. */
  private readonly interner: TypeInterner;
  /** The type layout computer. */
  private readonly layout: CTypeLayout;
  /** The module's namespace path (e.g. `core.maybe`). */
  private readonly modulePath: string;
  /** The set of function DefIds emitted as forward declarations. */
  private readonly emittedForward: Set<number> = new Set();

  /**
   * Construct a decl lowering for a single module.
   *
   * @param defTable   - The DefTable.
   * @param checker    - The signature checker.
   * @param interner   - The type interner.
   * @param layout     - The type layout computer.
   * @param modulePath - The module's namespace path.
   */
  public constructor(
    defTable: DefTable,
    checker: SignatureChecker,
    interner: TypeInterner,
    layout: CTypeLayout,
    modulePath: string,
  ) {
    this.defTable = defTable;
    this.checker = checker;
    this.interner = interner;
    this.layout = layout;
    this.modulePath = modulePath;
  }

  /**
   * Emit the forward declarations for all top-level declarations in
   * the module.
   *
   * @param emitter - The C emitter to write to.
   * @param decls   - The module's top-level declarations.
   */
  public emitForwardDeclarations(emitter: CEmitter, decls: readonly Decl[]): void {
    for (const decl of decls) {
      this.emitForwardDecl(emitter, decl);
    }
  }

  /**
   * Emit the forward declaration for a single top-level declaration.
   */
  private emitForwardDecl(emitter: CEmitter, decl: Decl): void {
    switch (decl.kind) {
      case "Fun":
        this.emitFunForward(emitter, decl);
        break;
      case "Struct":
        this.emitAggregateForward(emitter, decl, "struct");
        break;
      case "Enum":
        this.emitAggregateForward(emitter, decl, "enum");
        break;
      case "Union":
        this.emitAggregateForward(emitter, decl, "union");
        break;
      case "Interface":
        // Interface vtable typedefs are emitted by the CVtableBuilder.
        break;
      case "Const":
        this.emitConstForward(emitter, decl);
        break;
      case "Static":
        this.emitStaticForward(emitter, decl);
        break;
      case "Extern":
        this.emitExternForward(emitter, decl);
        break;
      case "TypeAlias":
        // Type aliases share the same typedef mechanism as their
        // underlying type. The CTypeLayout handles the typedef
        // emission.
        break;
      case "Module":
      case "Import":
      case "Conform":
      case "Extend":
      case "UsingTypeToInterface":
      case "UsingFromExpression":
      case "UnquoteDecl":
      case "ErrorDecl":
        // These do not produce C-level forward declarations.
        break;
    }
  }

  /**
   * Emit the forward declaration for a single function.
   *
   * Per §17.18, function prototypes are emitted as `static` (for
   * non-`pub` functions) or as plain prototypes (for `pub` functions
   * exported via the AMU Section 3 export interface).
   */
  private emitFunForward(emitter: CEmitter, decl: FunDecl): void {
    if (decl.modifiers.some((m) => m.kind === "Meta")) {
      return;
    }
    if (decl.name.kind !== "Name") {
      return;
    }
    const defId: DefId | undefined = this.findDefIdByName(decl.name.name);
    if (defId === undefined) {
      return;
    }
    if (this.emittedForward.has(defId)) {
      return;
    }
    this.emittedForward.add(defId);
    const sig: Signature = this.checker.signatureOf(defId);
    const mangledName: string = mangleName({
      modulePath: this.modulePath,
      itemName: decl.name.name,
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
      returnType = this.typeNameOf(sig.returnType);
    }
    const paramTypes: string[] = sig.params.map((p) => this.typeNameOf(p.ty));
    const paramList: string = paramTypes.length > 0 ? paramTypes.join(", ") : "void";
    emitter.appendLine(`static ${returnType} ${mangledName}(${paramList});`);
  }

  /**
   * Emit the typedef for a single struct/enum/union declaration.
   *
   * The actual typedef text is computed by {@link CTypeLayout} and
   * cached. The decl lowering just delegates to the layout and emits
   * the typedef text verbatim.
   */
  private emitAggregateForward(
    emitter: CEmitter,
    decl: StructDecl | EnumDecl | UnionDecl,
    _kind: "struct" | "enum" | "union",
  ): void {
    void _kind;
    if (decl.name.kind !== "Name") {
      return;
    }
    const defId: DefId | undefined = this.findDefIdByName(decl.name.name);
    if (defId === undefined) {
      return;
    }
    const sig: Signature = this.checker.signatureOf(defId);
    const selfTypeId: TypeId = this.interner.intern(sig.selfType);
    const record = this.layout.layoutOf(selfTypeId);
    if (this.layout.isEmitted(record.cTypeName)) {
      return;
    }
    this.layout.markEmitted(record.cTypeName);
    if (record.typedefText !== null) {
      emitter.appendLine(record.typedefText);
    }
  }

  /**
   * Emit the forward declaration for a single const.
   *
   * Per §17.18, top-level `const` declarations compile to `static
   * const` C declarations.
   */
  private emitConstForward(emitter: CEmitter, decl: ConstDecl): void {
    if (decl.name.kind !== "Name") {
      return;
    }
    const defId: DefId | undefined = this.findDefIdByName(decl.name.name);
    if (defId === undefined) {
      return;
    }
    const sig: Signature = this.checker.signatureOf(defId);
    const cTypeName: string = this.typeNameOf(sig.selfType);
    const mangledName: string = mangleConstName(this.modulePath, decl.name.name);
    emitter.appendLine(`static const ${cTypeName} ${mangledName};`);
  }

  /**
   * Emit the forward declaration for a single static.
   *
   * Per §17.18, top-level `static` declarations compile to `static`
   * (mutable) C declarations.
   */
  private emitStaticForward(emitter: CEmitter, decl: StaticDecl): void {
    if (decl.name.kind !== "Name") {
      return;
    }
    const defId: DefId | undefined = this.findDefIdByName(decl.name.name);
    if (defId === undefined) {
      return;
    }
    const sig: Signature = this.checker.signatureOf(defId);
    const cTypeName: string = this.typeNameOf(sig.selfType);
    const mangledName: string = mangleStaticName(this.modulePath, decl.name.name);
    emitter.appendLine(`static ${cTypeName} ${mangledName};`);
  }

  /**
   * Emit the forward declarations for a single `extern` block.
   *
   * Per §17.19, `extern "C"` declarations compile to C `extern`
   * declarations with no body.
   *
   * Names already declared by the C standard library headers or by
   * Aster's own runtime headers (aster_prelude.h, aster_executor.h,
   * aster_atomics.h) are suppressed to avoid `conflicting types`
   * errors at C compile time.
   */
  private emitExternForward(emitter: CEmitter, decl: ExternDecl): void {
    for (const item of decl.decls) {
      if (item.kind === "Fun") {
        const funItem: FunDecl = item;
        if (funItem.name.kind !== "Name") {
          continue;
        }
        const externName: string = funItem.name.name;
        if (isExternallyDeclaredName(externName)) {
          // Suppress: the name is already declared by a system or
          // runtime header. Re-emitting our own prototype would
          // produce a conflicting-types error.
          continue;
        }
        const defId: DefId | undefined = this.findDefIdByName(externName);
        if (defId === undefined) {
          emitter.appendLine(`extern int ${externName}(); /* extern "C" */`);
          continue;
        }
        const sig: Signature = this.checker.signatureOf(defId);
        const returnType: string = this.typeNameOf(sig.returnType);
        const paramTypes: string[] = sig.params.map((p) => this.typeNameOf(p.ty));
        const paramList: string = paramTypes.length > 0 ? paramTypes.join(", ") : "void";
        emitter.appendLine(`extern ${returnType} ${externName}(${paramList});`);
      }
    }
  }

  /**
   * Find the DefId for a declaration by name via the DefTable.
   *
   * @param name - The source-level name.
   * @returns The DefId, or `undefined` if not found.
   */
  private findDefIdByName(name: string): DefId | undefined {
    const matching: SymbolEntry | undefined = this.defTable.allEntries.find(
      (e: SymbolEntry) => e.name === name,
    );
    return matching?.defId;
  }

  /**
   * Compute the C type name for a single `TypeRepr`.
   *
   * @param repr - The Aster TypeRepr.
   * @returns The C type name.
   */
  private typeNameOf(repr: TypeRepr | null): string {
    if (repr === null) {
      return "void";
    }
    const typeId: TypeId = this.interner.intern(repr);
    const record = this.layout.layoutOf(typeId);
    return record.cTypeName;
  }

  /**
   * Get the mangled name for a function.
   *
   * @param defId - The function's DefId.
   * @returns The mangled C name.
   */
  public mangledFunName(defId: DefId): string {
    const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
    const name: string = entry !== undefined ? entry.name : `anon_${defId}`;
    return mangleName({
      modulePath: this.modulePath,
      itemName: name,
      typeArgFingerprints: [],
      witnessShort: null,
    });
  }

  /**
   * Look up the `@intrinsic("...")` attribute for a function, if any.
   *
   * @param decl - The function declaration.
   * @returns The intrinsic name, or `undefined` if not annotated.
   */
  public static intrinsicNameOf(decl: FunDecl): string | undefined {
    const intrinsicAttr = decl.attributes.find((a) => a.name === "intrinsic" && a.args.length > 0);
    if (intrinsicAttr === undefined) {
      const noAttr: string | undefined = undefined;
      return noAttr;
    }
    const arg = intrinsicAttr.args[0]!;
    if (arg.kind !== "StringLit") {
      const notStr: string | undefined = undefined;
      return notStr;
    }
    return arg.value;
  }

  /**
   * Look up the `@borrowstrip` attribute for a function.
   *
   * @param decl - The function declaration.
   * @returns `true` iff the function is annotated with `@borrowstrip`.
   */
  public static hasBorrowStrip(decl: FunDecl): boolean {
    for (const attr of decl.attributes) {
      if (attr.name === "borrowstrip") {
        return true;
      }
    }
    return false;
  }
}
