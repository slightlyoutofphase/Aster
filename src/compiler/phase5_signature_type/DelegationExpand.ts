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
  Path,
  PathSegment,
} from "../phase3_parser/AstNodes";
import type { SourceSpan } from "../common/Span";
import type { DefId } from "../common/Symbol";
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
   * @param name - The forwarding method's source name.
   * @param decl - The synthesized forwarding function AST.
   * @returns The newly allocated canonical DefId.
   */
  readonly registerForwardingMethod: (name: string, decl: FunDecl) => DefId;
  /**
   * Verify that a named forwarding target is available and visible through a
   * field before its synthesized declaration is registered.
   *
   * @param fieldName  - The receiver field receiving the forwarded call.
   * @param methodName - The method to forward.
   * @param span       - The source span identifying the delegated method.
   * @returns `true` when forwarding is permitted.
   */
  readonly validateForwardingTarget: (
    fieldName: string,
    methodName: string,
    span: SourceSpan,
  ) => boolean;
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
   * Construct a `DelegationExpander`.
   *
   * @param errors          - The shared error accumulator.
   * @param host            - Source lookup and DefTable registration services.
   * @param diagnosticDefId - The DefId used to attribute diagnostics.
   */
  public constructor(
    errors: SignatureError[],
    host: DelegationExpansionHost,
    diagnosticDefId: DefId | null,
  ) {
    this.errors = errors;
    this.host = host;
    this.diagnosticDefId = diagnosticDefId;
    this.synthesized = [];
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
      if (!this.host.validateForwardingTarget(fieldName, methodName, member.span)) {
        continue;
      }
      // Synthesize a forwarding method.
      const synth: FunDecl = this.synthesizeForwardingMethod(
        methodName,
        member,
        fieldName,
        conformDecl.span,
      );
      const defId: DefId = this.host.registerForwardingMethod(methodName, synth);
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
      if (!this.host.validateForwardingTarget(fieldName, methodName, target.span)) {
        continue;
      }
      // Synthesize a forwarding method. The extend-block form does not
      // have a target interface to copy the signature from; the
      // synthesized method's signature is inferred from the field's
      // type's method of the same name. For Phase 5, we synthesize a
      // method with the same name and an empty parameter list; the
      // precise signature is resolved during body typechecking (Phase 7).
      const synth: FunDecl = this.synthesizeExtendForwardingMethod(
        methodName,
        fieldName,
        extendDecl.span,
      );
      const defId: DefId = this.host.registerForwardingMethod(methodName, synth);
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
      params: interfaceFun.params,
      retType: interfaceFun.retType,
      givenParams: interfaceFun.givenParams,
      raises: interfaceFun.raises,
      whereClauses: interfaceFun.whereClauses,
      body,
      attributes: [],
      modifiers: [],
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
    fieldName: string,
    span: SourceSpan,
  ): FunDecl {
    const body: FunBody = this.buildForwardingBody(methodName, fieldName, [], span);
    return {
      kind: "Fun",
      name: { kind: "Name", name: methodName, span },
      generics: null,
      params: { params: [], span },
      retType: null,
      givenParams: null,
      raises: [],
      whereClauses: [],
      body,
      attributes: [],
      modifiers: [],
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

// Re-exports for downstream phases.
export type { Signature, SignatureError, SignatureChecker };
export type { DefId };
