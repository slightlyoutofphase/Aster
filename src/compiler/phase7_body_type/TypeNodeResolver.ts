/**
 * @file TypeNodeResolver.ts
 * @module asterc.phase7_body_type.type_node_resolver
 *
 * Standalone TypeNode → TypeId resolver.
 *
 * Extracted from {@link BodyChecker} into its own module so that
 * {@link ExprChecker} and {@link StmtChecker} can resolve type
 * annotations without creating a circular import with
 * {@link BodyChecker} (which imports both checkers).
 *
 * The resolver walks the TYPE namespace of the module scope (where
 * builtin primitive types like `Usize`, `Bool`, `I32` are registered
 * by Phase 4's prelude binding), not the VALUE namespace. This is the
 * canonical entry point for resolving explicit type annotations on
 * `let`/`var` bindings, `as` casts, and struct field initializers.
 */

import type { TypeNode } from "../phase3_parser/AstNodes";
import type { TypeId, TypeRepr, TypeInterner, InterfaceInstance } from "../common/Types";
import { errorType } from "../common/Types";
import type { Scope } from "../phase4_resolve/DefTable";
import { lookupInScopeChain } from "../phase4_resolve/DefTable";
import type { SignatureChecker, Signature } from "../phase5_signature_type/SignatureCheck";
import { BUILTINS_BY_NAME, BUILTINS_BY_DEFID } from "../common/Builtins";

/**
 * Resolve a `TypeNode` to a `TypeId` using the signature checker and
 * the current scope chain.
 *
 * @param node        - The AST type node.
 * @param moduleScope - The module-top scope (for name resolution).
 * @param checker     - The signature checker.
 * @param interner    - The type interner.
 * @returns The resolved TypeId.
 */
export function resolveTypeNodeWithScope(
  node: TypeNode,
  moduleScope: Scope,
  checker: SignatureChecker,
  interner: TypeInterner,
): TypeId {
  const repr: TypeRepr = resolveTypeReprInternal(node, moduleScope, checker, interner);
  return interner.intern(repr);
}

/**
 * Resolve a `TypeNode` to a `TypeRepr`.
 */
function resolveTypeReprInternal(
  node: TypeNode,
  moduleScope: Scope,
  checker: SignatureChecker,
  interner: TypeInterner,
): TypeRepr {
  switch (node.kind) {
    case "Path": {
      const name: string = node.path.segments[0]?.name ?? "_";
      const binding =
        lookupInScopeChain(moduleScope, "type", name) ?? moduleScope.lookupLocal("type", name);
      if (binding !== null) {
        const builtin = BUILTINS_BY_DEFID.get(binding.defId);
        if (builtin !== undefined && builtin.prim !== null) {
          return { kind: "Primitive", prim: builtin.prim };
        }
        const sig: Signature = checker.signatureOf(binding.defId);
        // Resolve the path's generic args (e.g. `[U64]` in
        // `ChannelReceiver[U64]`) and construct the TypeRepr with
        // those concrete args. Using `sig.selfType` directly would
        // leave the interface's generic params as TypeVars, breaking
        // downstream substitution (e.g. `rx.recv()` on
        // `any ChannelReceiver[U64]` would return
        // `Task[Maybe[TypeVar]]` instead of `Task[Maybe[U64]]`).
        const args: TypeId[] = (node.path.segments[0]?.generics ?? []).map((g) => {
          if (g.kind === "Type") {
            return interner.intern(resolveTypeReprInternal(g.ty, moduleScope, checker, interner));
          }
          return checker.encodeConstGenericExprArg(g.expr);
        });
        // Spec §8.5 line 696: "A variant `Enum.variant` can be used"
        // anywhere a type is expected." When the path has a second
        // segment and the first segment resolves to an enum
        // signature, treat the second segment as a variant name and
        // produce an `EnumVariant` TypeRepr. This enables type
        // annotations like `ref LogLevel.error` (the type of a value
        // known to carry specifically the `error` variant).
        if (
          sig.kind === "enum" &&
          node.path.segments.length === 2 &&
          node.path.segments[1]!.generics.length === 0
        ) {
          const variantName: string = node.path.segments[1]!.name;
          return { kind: "EnumVariant", enumDefId: binding.defId, variantName, args };
        }
        return typeReprFromSignature(sig, args, checker, interner);
      }
      const builtinEntry = BUILTINS_BY_NAME.get(name);
      if (builtinEntry !== undefined) {
        if (builtinEntry.prim !== null) {
          return { kind: "Primitive", prim: builtinEntry.prim };
        }
        const sig: Signature = checker.signatureOf(builtinEntry.defId);
        const args: TypeId[] = (node.path.segments[0]?.generics ?? []).map((g) => {
          if (g.kind === "Type") {
            return interner.intern(resolveTypeReprInternal(g.ty, moduleScope, checker, interner));
          }
          return checker.encodeConstGenericExprArg(g.expr);
        });
        return typeReprFromSignature(sig, args, checker, interner);
      }
      return errorType();
    }
    case "Ref":
      return {
        kind: "Ref",
        inner: resolveTypeNodeWithScope(node.inner, moduleScope, checker, interner),
        mutable: node.mutable,
      };
    case "Ptr":
      return {
        kind: "Ptr",
        inner: resolveTypeNodeWithScope(node.inner, moduleScope, checker, interner),
      };
    case "Any": {
      // `any T` is an existential trait object. The inner `T` may be:
      //   - A single interface (e.g. `any ChannelReceiver[U64]` →
      //     inner is `ChannelReceiver[U64]` resolved to
      //     `Opaque { defId, args }`).
      //   - An intersection of interfaces (e.g.
      //     `any (Logger & Flusher)` → inner is `Intersection([...])`
      //     resolved to multiple `Opaque` instances).
      //   - Another `Any` (rare; flatten).
      //
      // We resolve the inner TypeNode and collect every interface
      // instance it mentions, then produce a single `Any` TypeRepr
      // carrying all of them. Per Spec §6.9.1: "`any (A & B)` denotes
      // an existential object dynamically guaranteeing multiple
      // capabilities via unified virtual dispatch."
      const innerRepr: TypeRepr = resolveTypeReprInternal(
        node.inner,
        moduleScope,
        checker,
        interner,
      );
      const ifaces: InterfaceInstance[] = collectInterfaceInstances(innerRepr, checker);
      return { kind: "Any", interfaces: ifaces, assocBounds: [] };
    }
    case "Tuple": {
      const elems: TypeId[] = node.elems.map((e) =>
        resolveTypeNodeWithScope(e, moduleScope, checker, interner),
      );
      return { kind: "Tuple", elems };
    }
    case "Array": {
      const elem: TypeId = resolveTypeNodeWithScope(node.elem, moduleScope, checker, interner);
      // Resolve the length through the signature checker's const-length
      // evaluator: literal and const-foldable length expressions fold
      // immediately; const item / const-generic lengths are recorded for
      // re-evaluation at layout time (deferral marker) instead of
      // silently collapsing to an empty-array length that was never
      // declared (Master Plan §3).
      const placeholder: TypeRepr = { kind: "Array", elem, length: 0n };
      const arrayTypeId: TypeId = interner.intern(placeholder);
      const length: bigint = checker.resolveArrayLength(node.length, arrayTypeId);
      return { kind: "Array", elem, length };
    }
    case "Fn": {
      const params: TypeId[] = node.params.map((p) =>
        resolveTypeNodeWithScope(p, moduleScope, checker, interner),
      );
      const ret: TypeId = resolveTypeNodeWithScope(node.ret, moduleScope, checker, interner);
      const raises: TypeId[] = node.raises.map((r) =>
        resolveTypeNodeWithScope(r, moduleScope, checker, interner),
      );
      return { kind: "Fn", params, ret, raises };
    }
    case "Sum": {
      const arms: TypeId[] = node.arms.map((a) =>
        resolveTypeNodeWithScope(a, moduleScope, checker, interner),
      );
      return { kind: "Sum", arms };
    }
    case "Intersection": {
      // An intersection type `A & B & C` represents a value that
      // conforms to all of `A`, `B`, and `C` simultaneously. When the
      // arms are interfaces (the common case), the intersection is the
      // interface set of an existential object — i.e. it is the
      // underlying representation of `any (A & B & C)`.
      //
      // We resolve each arm and collect every interface instance into
      // a single `Any` TypeRepr. Non-interface arms are silently
      // dropped (they would be a type-system violation, which the
      // body typechecker reports separately).
      //
      // Per Spec §6.9.1: "intersection types compose multiple
      // interface capabilities into a single existential vtable
      // boundary."
      if (node.arms.length === 0) {
        return errorType();
      }
      const ifaces: InterfaceInstance[] = [];
      for (const arm of node.arms) {
        const armRepr: TypeRepr = resolveTypeReprInternal(arm, moduleScope, checker, interner);
        for (const iface of collectInterfaceInstances(armRepr, checker)) {
          ifaces.push(iface);
        }
      }
      return { kind: "Any", interfaces: ifaces, assocBounds: [] };
    }
    case "StructRecord": {
      const fields: Map<string, TypeId> = new Map();
      for (const f of node.fields) {
        if (f.name.kind === "Name") {
          fields.set(f.name.name, resolveTypeNodeWithScope(f.ty, moduleScope, checker, interner));
        }
      }
      return { kind: "StructRecord", fields, open: node.open };
    }
    case "Where": {
      // Spec §6.9: a where-qualified type in a
      // local-annotation position (`let s: any Sequence where Element == U32 = x`)
      // converts its clauses into the base existential's assocBounds via
      // the shared Phase 5 producer. The previous handler returned the
      // Error repr here, poisoning the entire body with F0014.
      const baseRepr: TypeRepr = resolveTypeReprInternal(node.base, moduleScope, checker, interner);
      return checker.applyExistentialAssocBounds(baseRepr, node.clauses);
    }
    case "Infer":
    case "Unquote":
    case "ErrorType":
      return errorType();
  }
}

/**
 * Collect every {@link InterfaceInstance} mentioned by a {@link TypeRepr}.
 *
 * Used by the `Any` and `Intersection` cases to flatten an arbitrary
 * inner type into the interface set of an existential trait object.
 * Recognized shapes:
 *
 *  - `Opaque { defId, args }` where `defId` resolves to an interface
 *    signature → contributes one `InterfaceInstance`.
 *  - `Any { interfaces, ... }` → contributes every interface in
 *    `interfaces` (flattening nested existentials).
 *  - Other shapes (Struct, Enum, Primitive, etc.) → contribute
 *    nothing. A non-interface inner type is a type-system violation
 *    that the body typechecker reports separately; here we silently
 *    drop it to avoid masking the real diagnostic with a cascading
 *    resolver error.
 *
 * @param repr    - The resolved TypeRepr to scan.
 * @param checker - The signature checker (for interface-signature
 *                  verification).
 * @returns An array of `InterfaceInstance`s (possibly empty).
 */
function collectInterfaceInstances(repr: TypeRepr, checker: SignatureChecker): InterfaceInstance[] {
  if (repr.kind === "Opaque") {
    const sig: Signature = checker.signatureOf(repr.defId);
    if (sig.kind === "interface") {
      return [{ defId: repr.defId, args: repr.args }];
    }
    return [];
  }
  if (repr.kind === "Any") {
    return [...repr.interfaces];
  }
  return [];
}

/**
 * Construct a `TypeRepr` from a signature and concrete generic args.
 *
 * Mirrors {@link SignatureChecker.typeReprFromSignature} but is
 * accessible from the body typechecker (which cannot call the private
 * method directly). For struct/enum/union/interface signatures, the
 * TypeRepr is constructed with the provided `args` directly. For
 * typeAlias signatures whose selfType is a builtin intrinsic
 * (Maybe/Span/Task/MutBypass), the alias's selfType is substituted
 * with the args.
 *
 * @param sig       - The target type's signature.
 * @param args      - The concrete generic args (from the path).
 * @param checker   - The signature checker (for substitution).
 * @param interner  - The type interner.
 * @returns The constructed `TypeRepr`.
 */
function typeReprFromSignature(
  sig: Signature,
  args: readonly TypeId[],
  checker: SignatureChecker,
  interner: TypeInterner,
): TypeRepr {
  void interner;
  if (sig.kind === "struct") {
    return { kind: "Struct", defId: sig.defId, args: [...args] };
  }
  if (sig.kind === "enum") {
    return { kind: "Enum", defId: sig.defId, args: [...args] };
  }
  if (sig.kind === "union") {
    return { kind: "Union", defId: sig.defId, args: [...args] };
  }
  if (sig.kind === "interface" || sig.kind === "typeAlias") {
    // For non-opaque type aliases whose selfType is a builtin
    // intrinsic (Maybe/Span/Task/MutBypass), substitute the args
    // into the alias's selfType.
    if (
      sig.kind === "typeAlias" &&
      sig.selfType.kind !== "Opaque" &&
      sig.selfType.kind !== "Error"
    ) {
      return checker.substituteTypeVars(sig.selfType, sig.genericParams, args);
    }
    return { kind: "Opaque", defId: sig.defId, args: [...args] };
  }
  // Functions, consts, statics, etc. cannot appear in type position.
  return errorType();
}
