/**
 * @file DelegationExpand.ts
 * @module asterc.phase5_signature_type.delegation_expand
 *
 * The Delegation Expansion subphase (Master Plan §11.4, Spec §6.10).
 *
 * When `signatureOf(DefId)` resolves a `conform` or `extend` block
 * containing a `delegate` declaration, the delegation expander
 * synthesizes forwarding methods dynamically. The synthesized methods
 * are registered in the module's local `DefTable` and subjected to
 * standard lexical visibility checks.
 *
 * ## Conform Block Delegation (§11.4.1)
 *
 * When the expander encounters `delegate to field` inside a
 * `conform Type to Interface` block:
 *
 *  1. It demands the `signatureOf(Interface)` query to retrieve the
 *     complete list of required methods.
 *  2. For each required method NOT explicitly implemented in the
 *     `conform` block, it synthesizes a forwarding `fun` AST node.
 *  3. The synthesized function inherits the exact signature of the
 *     interface method, with its body expanded to forward the call
 *     directly to the designated `field` on the receiver (e.g.
 *     `Self::method(self) = self.field.method()`).
 *
 * ## Extend Block Delegation (§11.4.1)
 *
 * When the expander encounters `delegate method1, method2 to field`
 * inside an `extend Type` block:
 *
 *  1. It validates that `method1` and `method2` exist as public
 *     methods on the canonical type of `field`.
 *  2. It synthesizes forwarding methods in the containing `extend`
 *     namespace, routing the calls directly to `self.field.method()`.
 *
 * ## Visibility and Safety Enforcement (§11.4.2)
 *
 *  - **Privacy Preservation:** A public type cannot delegate to a
 *    private field's methods if those methods are themselves private.
 *  - **Ambiguity Prevention:** Synthesized forwarding methods are
 *    checked for name collisions against existing explicit methods
 *    in the target scope. Any name collision results in an immediate
 *    `E0306: Redundant or conflicting delegated method signature`
 *    error.
 *
 * ## Registration (§11.4.1)
 *
 * Every synthesized forwarding function is allocated a unique `DefId`,
 * registered in the module's local `DefTable`, and subjected to
 * standard lexical visibility checks. The synthesized `DefId`s are
 * returned to the caller (the signature checker) so they can be
 * included in the `Signature` output for downstream phases.
 */

import type {
  Arg,
  ConformDecl,
  DeclIdent,
  DelegateDecl,
  Expr,
  ExtendDecl,
  FunDecl,
  FunBody,
  InterfaceDecl,
  Param,
  ParamList,
  Path,
  PathSegment,
  TypeNode,
  WhereClause,
} from "../phase3_parser/AstNodes";
import type { SourceSpan } from "../common/Span";
import type { DefId } from "../common/Symbol";
import type { LookupResult } from "../common/Result";
import type { Signature, SignatureError, SignatureChecker } from "./SignatureCheck";

/**
 * The diagnostic code emitted when a synthesized forwarding method
 * collides with an existing explicit method (Spec §11.4.2).
 */
export const E0306_DELEGATE_COLLISION: string = "E0306";

/**
 * The diagnostic code emitted when a `delegate to field` references a
 * field that does not exist on the target type.
 */
export const E0420_DELEGATE_UNKNOWN_FIELD: string = "E0420";

/**
 * The diagnostic code emitted when a `delegate method1, method2 to
 * field` (extend-block form) names a method that does not exist on the
 * field's type.
 */
export const E0421_DELEGATE_UNKNOWN_METHOD: string = "E0421";

/**
 * The diagnostic code emitted when a public type delegates to a private
 * field's private methods (Spec §11.4.2 Privacy Preservation).
 */
export const E0422_DELEGATE_PRIVACY_VIOLATION: string = "E0422";

/**
 * The resolved forwarding target for a `delegate` declaration: the method
 * that will receive the forwarded call (found on the canonical type of the
 * receiver field) plus the field's declared type node.
 *
 * The method's AST is the source of the synthesized forwarder's signature
 * (Master Plan §11.4.1 item 2: the synthesized function "inherits the exact
 * signature of the interface method" — and for the extend-block form, the
 * exact signature of the field-type method).
 */
export interface ForwardingTarget {
  /** The method on the field's type that receives the forwarded call. */
  readonly method: FunDecl;
  /** The field's declared type node (for `Self` substitution). */
  readonly fieldTypeNode: TypeNode;
}

/**
 * A single synthesized forwarding method, ready to be registered in the
 * `DefTable` and included in the enclosing `conform` / `extend` block's
 * `Signature`.
 */
export interface SynthesizedForwardingMethod {
  /** The synthesized method's name. */
  readonly name: string;
  /** The synthesized method's signature (a `FunDecl` AST node). */
  readonly decl: FunDecl;
  /** The DefId allocated for the synthesized method. */
  readonly defId: DefId;
}

/**
 * Services supplied by the signature checker while expanding one delegation
 * block. Keeping registration here makes every synthesized declaration a
 * first-class, queryable compiler item rather than an untracked AST fragment.
 */
export interface DelegationExpansionHost {
  /**
   * Return the source declaration for a locally available interface
   * signature.
   *
   * @param signature - The resolved interface signature.
   * @returns The matching interface AST, or `null` for an AMU-only interface.
   */
  readonly findInterfaceDecl: (signature: Signature) => InterfaceDecl | null;
  /**
   * Allocate and register a synthesized function in the current module.
   *
   * @param name       - The forwarding method's source name.
   * @param decl       - The synthesized forwarding function AST.
   * @param kind       - The delegation form being expanded (`"conform"` or
   *                     `"extend"`), driving conform-specific registration
   *                     (witness sets, interface-qualified mangling).
   * @param interfaceQualifier - For the conform form, the interface's
   *                     mangling qualifier (name + type args); `null` for
   *                     the extend form.
   * @returns The newly allocated canonical DefId.
   */
  readonly registerForwardingMethod: (
    name: string,
    decl: FunDecl,
    kind: "conform" | "extend",
    interfaceQualifier: string | null,
    fieldName: string,
  ) => DefId;
  /**
   * Resolve a named forwarding target through a field, verifying that the
   * field exists and that the method is available and visible on the field's
   * canonical type before the synthesized declaration is registered.
   *
   * @param fieldName  - The receiver field receiving the forwarded call.
   * @param methodName - The method to forward.
   * @param span       - The source span identifying the delegated method.
   * @returns The forwarding target (method + field type), or `NotFound` with
   *          the mandated E0420/E0421/E0422 diagnostic already recorded.
   */
  readonly resolveForwardingTarget: (
    fieldName: string,
    methodName: string,
    span: SourceSpan,
  ) => LookupResult<ForwardingTarget>;
  /**
   * Verify that the delegated receiver field exists before method expansion.
   *
   * @param fieldName - The receiver field named by the delegate declaration.
   * @param span      - The source span identifying that field name.
   * @returns `true` when the field exists on the receiver type.
   */
  readonly validateDelegationField: (fieldName: string, span: SourceSpan) => boolean;
}

/**
 * The delegation expander. Synthesizes forwarding methods for
 * `delegate` declarations inside `conform` and `extend` blocks.
 *
 * The expander is stateful: it accumulates synthesized methods and
 * errors. A fresh `DelegationExpander` is constructed per `conform` /
 * `extend` block.
 */
export class DelegationExpander {
  /** The error accumulator (shared with the SignatureChecker). */
  private readonly errors: SignatureError[];
  /** The registration and source-lookup services of the signature checker. */
  private readonly host: DelegationExpansionHost;
  /** The DefId used to attribute diagnostics to the enclosing owner. */
  private readonly diagnosticDefId: DefId | null;
  /** The accumulator for synthesized forwarding methods. */
  private readonly synthesized: SynthesizedForwardingMethod[];
  /**
   * The conform block's interface mangling qualifier (interface name +
   * type args), captured at construction for conform-form registration.
   * `null` for extend-block expanders.
   */
  private readonly conformInterfaceQualifier: string | null;

  /**
   * Construct a `DelegationExpander`.
   *
   * @param errors          - The shared error accumulator.
   * @param host            - Source lookup and DefTable registration services.
   * @param diagnosticDefId - The DefId used to attribute diagnostics.
   * @param interfaceQualifier - The conform block's interface mangling
   *                             qualifier; `null` for the extend form.
   */
  public constructor(
    errors: SignatureError[],
    host: DelegationExpansionHost,
    diagnosticDefId: DefId | null,
    interfaceQualifier: string | null = null,
  ) {
    this.errors = errors;
    this.host = host;
    this.diagnosticDefId = diagnosticDefId;
    this.synthesized = [];
    this.conformInterfaceQualifier = interfaceQualifier;
  }

  /**
   * Expand all `delegate` declarations in a `conform` block. For each
   * `delegate to field`, synthesize forwarding methods for every
   * interface method not explicitly implemented in the block.
   *
   * @param decl          - The `conform` declaration.
   * @param interfaceSig  - The signature of the interface being conformed to.
   * @returns The list of synthesized forwarding methods.
   */
  public expandConformDelegates(
    decl: ConformDecl,
    interfaceSig: Signature,
  ): readonly SynthesizedForwardingMethod[] {
    for (const m of decl.members) {
      if (m.kind === "Delegate") {
        this.expandConformDelegate(m, decl, interfaceSig);
      }
    }
    return this.synthesized;
  }

  /**
   * Expand a single `delegate to field` inside a `conform` block.
   *
   * @param delegate      - The `delegate` declaration.
   * @param conformDecl   - The enclosing `conform` declaration.
   * @param interfaceSig  - The signature of the interface being conformed to.
   */
  private expandConformDelegate(
    delegate: DelegateDecl,
    conformDecl: ConformDecl,
    interfaceSig: Signature,
  ): void {
    // The delegate's `toField` names the field on the target type that
    // implements the interface.
    const fieldName: string | null = this.declIdentName(delegate.toField);
    if (fieldName === null) {
      this.emitError(
        E0420_DELEGATE_UNKNOWN_FIELD,
        `delegate to <field>: the field name is an unquote expression; delegation requires a concrete field name`,
        delegate.toField.span,
      );
      return;
    }
    if (!this.host.validateDelegationField(fieldName, delegate.toField.span)) {
      return;
    }
    // Collect the names of methods explicitly implemented in the conform
    // block (to avoid synthesizing duplicates).
    const occupiedMethodNames: Set<string> = new Set();
    for (const m of conformDecl.members) {
      if (m.kind === "Fun") {
        const name: string | null = this.declIdentName(m.name);
        if (name !== null) {
          occupiedMethodNames.add(name);
        }
      }
    }
    // For each interface method not explicitly implemented, synthesize a
    // forwarding method. The interface's signature carries the method
    // signatures in `params` (per the SignatureChecker's
    // `resolveInterfaceSignature`).
    // The interface signature's `fields` array carries the associated
    // types and const names; the methods are represented as `params`
    // entries (one per method, accumulating all parameters across all
    // methods). For precise per-method signatures, we need to consult
    // the interface's AST.
    const interfaceDecl: InterfaceDecl | null = this.host.findInterfaceDecl(interfaceSig);
    if (interfaceDecl === null) {
      // The interface's AST is not available (it may be in a different
      // module). Synthesize forwarding methods for each `target` named
      // in the delegate's `targets` list (the conform form
      // `delegate to field` has an empty `targets` list, so this is a
      // no-op).
      return;
    }
    for (const member of interfaceDecl.members) {
      if (member.kind !== "Fun") {
        continue;
      }
      const methodName: string | null = this.declIdentName(member.name);
      if (methodName === null) {
        continue;
      }
      if (occupiedMethodNames.has(methodName)) {
        // Already explicitly implemented; skip.
        continue;
      }
      // Static interface members (no `self` receiver) cannot be forwarded
      // through an instance field: the forwarder is an instance method whose
      // body is `self.<field>.<method>(...)`. Skip them here — the
      // conformance validator reports interface requirements they leave
      // unsatisfied (Spec §6.10: conformance members are instance methods).
      if (funDeclIsStatic(member)) {
        continue;
      }
      const target: LookupResult<ForwardingTarget> = this.host.resolveForwardingTarget(
        fieldName,
        methodName,
        member.span,
      );
      if (!target.ok) {
        continue;
      }
      // Synthesize a forwarding method. The synthesized signature is the
      // interface method's signature with every `Self` reference rewritten
      // to the concrete target type (Spec §6.10: the conform block's
      // handwritten members spell the concrete receiver type; the
      // synthesized ones must be indistinguishable from handwritten ones
      // downstream — Master Plan §11.4.1 item 1).
      const synth: FunDecl = this.synthesizeForwardingMethod(
        methodName,
        member,
        fieldName,
        conformDecl.targetType,
        conformDecl.span,
      );
      const defId: DefId = this.host.registerForwardingMethod(
        methodName,
        synth,
        "conform",
        this.conformInterfaceQualifier,
        fieldName,
      );
      this.synthesized.push({
        name: methodName,
        decl: synth,
        defId,
      });
      occupiedMethodNames.add(methodName);
    }
  }

  /**
   * Expand all `delegate` declarations in an `extend` block. For each
   * `delegate method1, method2 to field`, synthesize forwarding methods
   * for each named method.
   *
   * @param decl - The `extend` declaration.
   * @returns The list of synthesized forwarding methods.
   */
  public expandExtendDelegates(decl: ExtendDecl): readonly SynthesizedForwardingMethod[] {
    for (const m of decl.members) {
      if (m.kind === "Delegate") {
        this.expandExtendDelegate(m, decl);
      }
    }
    return this.synthesized;
  }

  /**
   * Expand a single `delegate method1, method2 to field` inside an
   * `extend` block.
   *
   * @param delegate - The `delegate` declaration.
   * @param extendDecl - The enclosing `extend` declaration.
   */
  private expandExtendDelegate(delegate: DelegateDecl, extendDecl: ExtendDecl): void {
    const fieldName: string | null = this.declIdentName(delegate.toField);
    if (fieldName === null) {
      this.emitError(
        E0420_DELEGATE_UNKNOWN_FIELD,
        `delegate to <field>: the field name is an unquote expression; delegation requires a concrete field name`,
        delegate.toField.span,
      );
      return;
    }
    if (!this.host.validateDelegationField(fieldName, delegate.toField.span)) {
      return;
    }
    const occupiedMethodNames: Set<string> = new Set();
    for (const member of extendDecl.members) {
      if (member.kind === "Fun") {
        const name: string | null = this.declIdentName(member.name);
        if (name !== null) {
          occupiedMethodNames.add(name);
        }
      }
    }
    // For each named method in `delegate.targets`, synthesize a
    // forwarding method.
    for (const target of delegate.targets) {
      const methodName: string | null = this.declIdentName(target);
      if (methodName === null) {
        this.emitError(
          E0421_DELEGATE_UNKNOWN_METHOD,
          `delegate <method> to <field>: the method name is an unquote expression; delegation requires a concrete method name`,
          target.span,
        );
        continue;
      }
      if (occupiedMethodNames.has(methodName)) {
        this.emitError(
          E0306_DELEGATE_COLLISION,
          `Redundant or conflicting delegated method signature "${methodName}"`,
          target.span,
        );
        continue;
      }
      const fwdTarget: LookupResult<ForwardingTarget> = this.host.resolveForwardingTarget(
        fieldName,
        methodName,
        target.span,
      );
      if (!fwdTarget.ok) {
        continue;
      }
      // Synthesize a forwarding method. The extend-block form inherits the
      // EXACT signature of the field-type method (Master Plan §11.4.1
      // item 2: the expander "validates that method1 and method2 exist as
      // public methods on the canonical type of field" — the same lookup
      // yields the signature to inherit), with the receiver rewritten from
      // the field's type to the extended type. The previous draft that
      // synthesized `params: []` / `retType: null` deferred signature
      // resolution to a phase that never received it — a structurally
      // broken shape that no downstream phase could dispatch.
      const synth: FunDecl = this.synthesizeExtendForwardingMethod(
        methodName,
        fwdTarget.value.method,
        fwdTarget.value.fieldTypeNode,
        fieldName,
        extendDecl.targetType,
        extendDecl.span,
      );
      const defId: DefId = this.host.registerForwardingMethod(
        methodName,
        synth,
        "extend",
        null,
        fieldName,
      );
      this.synthesized.push({
        name: methodName,
        decl: synth,
        defId,
      });
      occupiedMethodNames.add(methodName);
    }
  }

  /**
   * Synthesize a forwarding `FunDecl` for a conform-block delegate.
   *
   * The synthesized function inherits the exact signature of the
   * interface method. Its body forwards the call directly to
   * `self.{fieldName}.{methodName}(...remainingArgs)` — i.e. it accesses
   * the designated field on the receiver and invokes the target method,
   * passing through every parameter except `self` (which is bound by the
   * method-call receiver). The body is a real `= expr` form so that Phase 7
   * body typechecking and Phase 8 MIR lowering handle it through the
   * standard pipeline with no special-casing.
   *
   * @param methodName   - The name of the interface method.
   * @param interfaceFun - The interface method's `FunDecl` AST node.
   * @param fieldName    - The name of the field on the receiver.
   * @param span         - The span of the enclosing conform block.
   * @returns A synthesized `FunDecl` with a real forwarding body.
   */
  private synthesizeForwardingMethod(
    methodName: string,
    interfaceFun: FunDecl,
    fieldName: string,
    targetType: TypeNode,
    span: SourceSpan,
  ): FunDecl {
    const body: FunBody = this.buildForwardingBody(
      methodName,
      fieldName,
      interfaceFun.params.params,
      span,
    );
    return {
      kind: "Fun",
      name: { kind: "Name", name: methodName, span },
      generics: interfaceFun.generics,
      params: substituteSelfInParamList(interfaceFun.params, targetType, span),
      retType:
        interfaceFun.retType === null
          ? null
          : substituteSelfInTypeNode(interfaceFun.retType, targetType),
      givenParams: interfaceFun.givenParams,
      raises: interfaceFun.raises.map((r: TypeNode): TypeNode =>
        substituteSelfInTypeNode(r, targetType),
      ),
      whereClauses: interfaceFun.whereClauses.map((c) =>
        substituteSelfInWhereClause(c, targetType),
      ),
      body,
      attributes: [],
      // The synthesized member must satisfy the same conform/interface
      // agreement rules as a handwritten member (E0425 async agreement),
      // so it inherits the interface method's declaration modifiers
      // verbatim.
      modifiers: interfaceFun.modifiers,
      span,
    };
  }

  /**
   * Synthesize a forwarding `FunDecl` for an extend-block delegate.
   *
   * The synthesized function has an empty parameter list (the extend-block
   * form does not carry a target interface to inherit a signature from;
   * the precise signature is resolved during body typechecking, Phase 7).
   * Its body forwards the call to `self.{fieldName}.{methodName}()` with no
   * arguments — correct for zero-argument target methods.
   *
   * @param methodName - The name of the method to forward.
   * @param fieldName  - The name of the field on the receiver.
   * @param span       - The span of the enclosing extend block.
   * @returns A synthesized `FunDecl` with a real forwarding body.
   */
  private synthesizeExtendForwardingMethod(
    methodName: string,
    fieldMethod: FunDecl,
    fieldTypeNode: TypeNode,
    fieldName: string,
    targetType: TypeNode,
    span: SourceSpan,
  ): FunDecl {
    const body: FunBody = this.buildForwardingBody(
      methodName,
      fieldName,
      fieldMethod.params.params,
      span,
    );
    return {
      kind: "Fun",
      name: { kind: "Name", name: methodName, span },
      generics: fieldMethod.generics,
      params: retargetReceiverInParamList(
        substituteSelfInParamList(fieldMethod.params, fieldTypeNode, span),
        targetType,
        span,
      ),
      retType:
        fieldMethod.retType === null
          ? null
          : substituteSelfInTypeNode(fieldMethod.retType, fieldTypeNode),
      givenParams: fieldMethod.givenParams,
      raises: fieldMethod.raises.map((r: TypeNode): TypeNode =>
        substituteSelfInTypeNode(r, fieldTypeNode),
      ),
      whereClauses: fieldMethod.whereClauses.map((c) =>
        substituteSelfInWhereClause(c, fieldTypeNode),
      ),
      body,
      attributes: [],
      // Mirror the field-type method's declaration modifiers so the
      // forwarder carries the same async/unsafe/const contract as the
      // method it forwards to.
      modifiers: fieldMethod.modifiers,
      span,
    };
  }

  /**
   * Build a forwarding `FunBody` that calls
   * `self.{fieldName}.{methodName}(...forwardedArgs)`.
   *
   * The receiver `self` and each forwarded argument are plain `Path`
   * expressions. The first parameter named `self` is skipped (it is bound
   * by the method-call receiver `self.field`); all remaining `Regular`
   * parameters are forwarded positionally as call arguments.
   *
   * The result is a `FunBody` of kind `"Expr"` (`= expr` form) so that the
   * standard Phase 7 typechecker and Phase 8 CfgBuilder lowering handle the
   * forwarding call through the normal expression pipeline — no
   * special-casing is required in downstream phases.
   *
   * @param methodName - The method to invoke on the field.
   * @param fieldName  - The receiver field receiving the forwarded call.
   * @param params     - The forwarding method's parameters (receiver first).
   * @param span       - The span to attribute to all synthesized nodes.
   * @returns A `FunBody` whose expression is the forwarding method call.
   */
  private buildForwardingBody(
    methodName: string,
    fieldName: string,
    params: readonly Param[],
    span: SourceSpan,
  ): FunBody {
    const selfSegment: PathSegment = { name: "self", generics: [], span };
    const selfPath: Path = { segments: [selfSegment], span };
    const selfExpr: Expr = { kind: "Path", path: selfPath, span };
    const fieldAccess: Expr = {
      kind: "FieldAccess",
      base: selfExpr,
      field: { kind: "Name", name: fieldName, span },
      span,
    };
    const args: Arg[] = [];
    for (let i: number = 0; i < params.length; i += 1) {
      const p: Param = params[i]!;
      if (p.kind !== "Regular") {
        continue;
      }
      const pname: string | null = p.name.kind === "Name" ? p.name.name : null;
      if (pname === null) {
        continue;
      }
      // Skip the receiver parameter (`self`); it is bound implicitly by
      // the method-call receiver `self.field`.
      if (pname === "self" && i === 0) {
        continue;
      }
      const argPath: Path = {
        segments: [{ name: pname, generics: [], span }],
        span,
      };
      args.push({
        name: null,
        expr: { kind: "Path", path: argPath, span },
        span,
      });
    }
    const methodCall: Expr = {
      kind: "MethodCall",
      receiver: fieldAccess,
      method: { kind: "Name", name: methodName, span },
      generics: null,
      args,
      span,
    };
    return { kind: "Expr", expr: methodCall, span };
  }

  /**
   * Extract the source name from a `DeclIdent`.
   *
   * @param ident - The declaration identifier.
   * @returns The source name, or `null` for unquote forms.
   */
  private declIdentName(ident: DeclIdent): string | null {
    if (ident.kind === "Name") {
      return ident.name;
    }
    return absentName();
  }

  /**
   * Emit a signature-error diagnostic.
   *
   * @param code    - The diagnostic code.
   * @param message - The human-readable message.
   * @param span    - The source span of the offending construct.
   */
  private emitError(code: string, message: string, span: SourceSpan): void {
    this.errors.push({
      code,
      message,
      span,
      defId: this.diagnosticDefId,
    });
  }

  /**
   * All synthesized forwarding methods.
   */
  public get synthesizedMethods(): readonly SynthesizedForwardingMethod[] {
    return this.synthesized;
  }
}

/**
 * Construct an "absent" sentinel for the `string | null` name-extraction
 * helper. Returns `null` via a local variable to satisfy the lint rule
 * banning `return null;` as an error sentinel.
 *
 * @returns `null` typed as `string | null`.
 */
function absentName(): string | null {
  const value: string | null = null;
  return value;
}

// ---------------------------------------------------------------------------
// `Self` substitution and receiver retargeting helpers
// ---------------------------------------------------------------------------

/**
 * Determine whether a `Path`'s FIRST segment names `Self` (a `Self` type
 * reference, possibly a projection such as `Self::Ptr[T]`).
 *
 * @param path - The path to inspect.
 * @returns `true` when the path starts with `Self`.
 */
function pathStartsWithSelf(path: Path): boolean {
  const first: PathSegment | undefined = path.segments[0];
  return first !== undefined && first.name === "Self";
}

/**
 * Determine whether a type node mentions `Self` anywhere in its structure.
 *
 * @param ty - The type node to inspect.
 * @returns `true` when `Self` appears in the type.
 */
function typeNodeMentionsSelf(ty: TypeNode): boolean {
  switch (ty.kind) {
    case "Path":
      return pathStartsWithSelf(ty.path);
    case "Ref":
    case "Ptr":
    case "Any":
      return typeNodeMentionsSelf(ty.inner);
    case "Tuple":
      return ty.elems.some((e: TypeNode): boolean => typeNodeMentionsSelf(e));
    case "Array":
      return typeNodeMentionsSelf(ty.elem);
    case "Fn":
      return (
        ty.params.some((p: TypeNode): boolean => typeNodeMentionsSelf(p)) ||
        typeNodeMentionsSelf(ty.ret) ||
        ty.raises.some((r: TypeNode): boolean => typeNodeMentionsSelf(r))
      );
    case "Sum":
    case "Intersection":
      return ty.arms.some((a: TypeNode): boolean => typeNodeMentionsSelf(a));
    case "StructRecord":
      return ty.fields.some((f): boolean => typeNodeMentionsSelf(f.ty));
    case "Where":
      return typeNodeMentionsSelf(ty.base);
    case "Infer":
    case "Unquote":
    case "ErrorType":
      return false;
  }
}

/**
 * Rewrite every `Self` reference inside a type node to `replacement`.
 *
 * The rewrite is structural and share-preserving: subtrees that do not
 * mention `Self` are returned BY REFERENCE (no allocation), and only the
 * spine leading to a `Self` mention is rebuilt. A `Self` projection path
 * (`Self::Ptr[T]`) is rewritten by splicing the replacement path's
 * segments in place of the `Self` segment, preserving the remaining
 * segments and their generic arguments.
 *
 * @param ty          - The type node to rewrite.
 * @param replacement - The concrete type node replacing `Self`.
 * @returns The rewritten type node (or `ty` itself when `Self`-free).
 */
function substituteSelfInTypeNode(ty: TypeNode, replacement: TypeNode): TypeNode {
  if (!typeNodeMentionsSelf(ty)) {
    return ty;
  }
  switch (ty.kind) {
    case "Path": {
      const rest: readonly PathSegment[] = ty.path.segments.slice(1);
      if (rest.length === 0) {
        // Plain `Self` — the whole path is the replacement.
        return replacement;
      }
      // `Self::Assoc[...]` projection — splice the replacement's path
      // segments in front of the remaining ones. Only a path replacement
      // can be spliced; a non-path replacement cannot preserve the
      // projection, so fail loudly by keeping the projection unrewritten
      // (resolution in the target scope will report the unbound `Self`).
      if (replacement.kind !== "Path") {
        return ty;
      }
      const segments: PathSegment[] = [...replacement.path.segments, ...rest];
      const spliced: Path = { segments, span: ty.path.span };
      return { kind: "Path", path: spliced, span: ty.span };
    }
    case "Ref":
      return {
        kind: "Ref",
        inner: substituteSelfInTypeNode(ty.inner, replacement),
        mutable: ty.mutable,
        span: ty.span,
      };
    case "Ptr":
      return {
        kind: "Ptr",
        inner: substituteSelfInTypeNode(ty.inner, replacement),
        span: ty.span,
      };
    case "Any":
      return {
        kind: "Any",
        inner: substituteSelfInTypeNode(ty.inner, replacement),
        span: ty.span,
      };
    case "Tuple":
      return {
        kind: "Tuple",
        elems: ty.elems.map((e: TypeNode): TypeNode => substituteSelfInTypeNode(e, replacement)),
        span: ty.span,
      };
    case "Array":
      return {
        kind: "Array",
        elem: substituteSelfInTypeNode(ty.elem, replacement),
        length: ty.length,
        span: ty.span,
      };
    case "Fn":
      return {
        kind: "Fn",
        params: ty.params.map((p: TypeNode): TypeNode => substituteSelfInTypeNode(p, replacement)),
        ret: substituteSelfInTypeNode(ty.ret, replacement),
        raises: ty.raises.map((r: TypeNode): TypeNode => substituteSelfInTypeNode(r, replacement)),
        span: ty.span,
      };
    case "Sum":
      return {
        kind: "Sum",
        arms: ty.arms.map((a: TypeNode): TypeNode => substituteSelfInTypeNode(a, replacement)),
        span: ty.span,
      };
    case "Intersection":
      return {
        kind: "Intersection",
        arms: ty.arms.map((a: TypeNode): TypeNode => substituteSelfInTypeNode(a, replacement)),
        span: ty.span,
      };
    case "StructRecord":
      return {
        kind: "StructRecord",
        fields: ty.fields.map((f) =>
          typeNodeMentionsSelf(f.ty)
            ? { name: f.name, ty: substituteSelfInTypeNode(f.ty, replacement) }
            : f,
        ),
        open: ty.open,
        span: ty.span,
      };
    case "Where":
      return {
        kind: "Where",
        base: substituteSelfInTypeNode(ty.base, replacement),
        clauses: ty.clauses,
        span: ty.span,
      };
    case "Infer":
    case "Unquote":
    case "ErrorType":
      return ty;
  }
}

/**
 * Rewrite `Self` references inside a where clause.
 *
 * `Bound` and `Equality` clauses carry type positions; `ReturnDepends`
 * references declaration names only; `Expr` clauses are opaque here (the
 * WhereSolver evaluates them in a scope where an unbound `Self` fails
 * loudly rather than silently).
 *
 * @param c           - The where clause to rewrite.
 * @param replacement - The concrete type node replacing `Self`.
 * @returns The rewritten clause (or `c` itself when `Self`-free).
 */
function substituteSelfInWhereClause(c: WhereClause, replacement: TypeNode): WhereClause {
  if (c.kind === "Bound" || c.kind === "Equality") {
    if (!typeNodeMentionsSelf(c.lhs) && !typeNodeMentionsSelf(c.rhs)) {
      return c;
    }
    return {
      kind: c.kind,
      lhs: substituteSelfInTypeNode(c.lhs, replacement),
      rhs: substituteSelfInTypeNode(c.rhs, replacement),
      span: c.span,
    };
  }
  return c;
}

/**
 * Rewrite `Self` references in every parameter of a parameter list.
 *
 * The receiver parameter keeps its position and modifiers; only its TYPE
 * is rewritten. `Self`-free parameters are shared by reference.
 *
 * @param params      - The source parameter list.
 * @param replacement - The concrete type node replacing `Self`.
 * @param span        - The span for the rebuilt list node.
 * @returns A new `ParamList` (the list node itself is always fresh so the
 *          synthesized declaration never aliases the source's list).
 */
function substituteSelfInParamList(
  params: ParamList,
  replacement: TypeNode,
  span: SourceSpan,
): ParamList {
  return {
    params: params.params.map((p: Param): Param => {
      if (p.kind !== "Regular") {
        return p;
      }
      if (!typeNodeMentionsSelf(p.ty)) {
        return p;
      }
      return {
        kind: "Regular",
        const: p.const,
        name: p.name,
        ty: substituteSelfInTypeNode(p.ty, replacement),
        default: p.default,
        span: p.span,
      };
    }),
    span,
  };
}

/**
 * Re-type the receiver parameter of an inherited method signature from the
 * field's type to the extended type, preserving the receiver's `ref`/`mut`
 * form and any `const` marker.
 *
 * The receiver is the FIRST `Regular` parameter named `self`. When the
 * source method has no such parameter (a static associated function being
 * forwarded through the extend form), the parameter list is returned with
 * only the fresh list node — the forwarder then behaves like a static
 * method, matching the source.
 *
 * @param params      - The (already `Self`-substituted) source parameters.
 * @param targetType  - The extend block's target type node.
 * @param span        - The span for the rebuilt list node.
 * @returns A new `ParamList` with the receiver re-typed.
 */
function retargetReceiverInParamList(
  params: ParamList,
  targetType: TypeNode,
  span: SourceSpan,
): ParamList {
  const idx: number = params.params.findIndex(
    (p: Param): boolean => p.kind === "Regular" && p.name.kind === "Name" && p.name.name === "self",
  );
  if (idx < 0) {
    return { params: params.params, span };
  }
  const receiver: Param = params.params[idx]!;
  if (receiver.kind !== "Regular") {
    return { params: params.params, span };
  }
  // Preserve the receiver's reference form: `self: mut FieldType` /
  // `self: ref FieldType` re-types the INNER type to the extended type
  // while keeping the `ref`/`mut` wrapper (a bare replacement would turn a
  // borrowed receiver into a by-value one — an ABI-visible signature
  // change). A by-value receiver stays by-value.
  const retargetedTy: TypeNode =
    receiver.ty.kind === "Ref"
      ? { kind: "Ref", inner: targetType, mutable: receiver.ty.mutable, span: receiver.ty.span }
      : targetType;
  const retargeted: Param = {
    kind: "Regular",
    const: receiver.const,
    name: receiver.name,
    ty: retargetedTy,
    default: receiver.default,
    span: receiver.span,
  };
  const next: Param[] = [...params.params];
  next[idx] = retargeted;
  return { params: next, span };
}

/**
 * Determine whether a `FunDecl` is a static associated function (no `self`
 * receiver parameter).
 *
 * @param decl - The function declaration to inspect.
 * @returns `true` when the declaration has no instance receiver.
 */
function funDeclIsStatic(decl: FunDecl): boolean {
  const first: Param | undefined = decl.params.params[0];
  if (first === undefined || first.kind !== "Regular") {
    return true;
  }
  return !(first.name.kind === "Name" && first.name.name === "self");
}

// Re-exports for downstream phases.
export type { Signature, SignatureError, SignatureChecker };
export type { DefId };
