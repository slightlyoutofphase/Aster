/**
 * @file TypePositionUnquotes.ts
 * @module asterc.driver.type_position_unquotes
 *
 * AST walkers that collect type-position `Unquote` inner expressions from
 * declaration boundary type nodes, used by the QueryOrchestrator's
 * top-level macro expansion bookkeeping.
 *
 * "Type position" means the type annotations of a declaration's signature
 * surface — parameter types, return types, `raises` clause types, `given`
 * parameter types, field types, variant payload types, interface member
 * signatures, const-generic parameter type bounds, and type-alias
 * targets. Function and method *bodies* are deliberately never walked:
 * body-position unquotes belong to the body expansion pass, not the
 * declaration-signature bookkeeping these walkers serve.
 *
 * Every function is a total, side-effect-free tree walk (the `out` list
 * is the caller's accumulator) with no `this` context.
 */

import type {
  TypeNode,
  Expr,
  FunDecl,
  GenericParams,
  StructDecl,
  EnumDecl,
  EnumVariantPayload,
  UnionDecl,
  InterfaceDecl,
  InterfaceMember,
  TypeAliasDecl,
} from "../phase3_parser/AstNodes";

/**
 * Collect type-position `Unquote` inner expressions from a TypeNode tree.
 *
 * @param ty  - The type node to walk.
 * @param out - Destination list of unquote inner expressions.
 */
export function collectTypePositionUnquotes(ty: TypeNode, out: Expr[]): void {
  switch (ty.kind) {
    case "Unquote":
      out.push(ty.expr);
      for (const g of ty.generics) {
        if (g.kind === "Type") {
          collectTypePositionUnquotes(g.ty, out);
        }
      }
      return;
    case "Path":
      for (const seg of ty.path.segments) {
        for (const g of seg.generics) {
          if (g.kind === "Type") {
            collectTypePositionUnquotes(g.ty, out);
          }
        }
      }
      return;
    case "Tuple":
      for (const elem of ty.elems) {
        collectTypePositionUnquotes(elem, out);
      }
      return;
    case "Array":
      collectTypePositionUnquotes(ty.elem, out);
      return;
    case "Ref":
    case "Ptr":
    case "Any":
      collectTypePositionUnquotes(ty.inner, out);
      return;
    case "Fn":
      for (const p of ty.params) {
        collectTypePositionUnquotes(p, out);
      }
      collectTypePositionUnquotes(ty.ret, out);
      for (const r of ty.raises) {
        collectTypePositionUnquotes(r, out);
      }
      return;
    case "Sum":
    case "Intersection":
      for (const arm of ty.arms) {
        collectTypePositionUnquotes(arm, out);
      }
      return;
    case "StructRecord":
      for (const f of ty.fields) {
        collectTypePositionUnquotes(f.ty, out);
      }
      return;
    case "Where":
      collectTypePositionUnquotes(ty.base, out);
      return;
    case "Infer":
    case "ErrorType":
      return;
  }
}

/**
 * Collect type-position unquotes from a FunDecl boundary (params, return,
 * raises, where clauses) — never from the body.
 *
 * @param decl - The function declaration.
 * @param out  - Destination list.
 */
export function collectTypePositionUnquotesFromFun(decl: FunDecl, out: Expr[]): void {
  for (const p of decl.params.params) {
    if (p.kind === "Regular") {
      collectTypePositionUnquotes(p.ty, out);
    }
  }
  if (decl.retType !== null) {
    collectTypePositionUnquotes(decl.retType, out);
  }
  for (const r of decl.raises) {
    collectTypePositionUnquotes(r, out);
  }
  if (decl.givenParams !== null) {
    for (const p of decl.givenParams.params) {
      if (p.kind === "Regular") {
        collectTypePositionUnquotes(p.ty, out);
      }
    }
  }
}

/**
 * Collect type-position unquotes from const-generic parameter type bounds.
 *
 * @param generics - The generic params to walk.
 * @param out      - Destination list.
 */
export function collectTypePositionUnquotesFromGenericParams(
  generics: GenericParams,
  out: Expr[],
): void {
  for (const p of generics.params) {
    if (p.kind === "Const") {
      collectTypePositionUnquotes(p.ty, out);
    }
  }
}

/**
 * Collect type-position unquotes from a StructDecl — walks tuple fields
 * and named field types, plus const-generic parameter type bounds.
 *
 * @param decl - The struct declaration.
 * @param out  - Destination list.
 */
export function collectTypePositionUnquotesFromStruct(decl: StructDecl, out: Expr[]): void {
  if (decl.generics !== null) {
    collectTypePositionUnquotesFromGenericParams(decl.generics, out);
  }
  if (decl.tupleFields !== null) {
    for (const ty of decl.tupleFields) {
      collectTypePositionUnquotes(ty, out);
    }
  }
  if (decl.fields !== null) {
    for (const f of decl.fields) {
      collectTypePositionUnquotes(f.ty, out);
    }
  }
}

/**
 * Collect type-position unquotes from an EnumDecl — walks variant payload
 * types (both tuple and struct forms), plus const-generic parameter type
 * bounds.
 *
 * @param decl - The enum declaration.
 * @param out  - Destination list.
 */
export function collectTypePositionUnquotesFromEnum(decl: EnumDecl, out: Expr[]): void {
  if (decl.generics !== null) {
    collectTypePositionUnquotesFromGenericParams(decl.generics, out);
  }
  for (const v of decl.variants) {
    if (v.payload !== null) {
      collectTypePositionUnquotesFromVariantPayload(v.payload, out);
    }
  }
}

/**
 * Collect type-position unquotes from an enum variant payload.
 *
 * @param payload - The variant payload.
 * @param out     - Destination list.
 */
export function collectTypePositionUnquotesFromVariantPayload(
  payload: EnumVariantPayload,
  out: Expr[],
): void {
  if (payload.kind === "Tuple") {
    for (const ty of payload.types) {
      collectTypePositionUnquotes(ty, out);
    }
  } else {
    for (const f of payload.fields) {
      collectTypePositionUnquotes(f.ty, out);
    }
  }
}

/**
 * Collect type-position unquotes from a UnionDecl — walks union field
 * types, plus const-generic parameter type bounds.
 *
 * @param decl - The union declaration.
 * @param out  - Destination list.
 */
export function collectTypePositionUnquotesFromUnion(decl: UnionDecl, out: Expr[]): void {
  if (decl.generics !== null) {
    collectTypePositionUnquotesFromGenericParams(decl.generics, out);
  }
  for (const f of decl.fields) {
    collectTypePositionUnquotes(f.ty, out);
  }
}

/**
 * Collect type-position unquotes from an InterfaceDecl — walks member
 * signatures (FunDecl boundaries), associated type bounds, and
 * interface const types, plus const-generic parameter type bounds.
 *
 * @param decl - The interface declaration.
 * @param out  - Destination list.
 */
export function collectTypePositionUnquotesFromInterface(decl: InterfaceDecl, out: Expr[]): void {
  if (decl.generics !== null) {
    collectTypePositionUnquotesFromGenericParams(decl.generics, out);
  }
  for (const m of decl.members) {
    collectTypePositionUnquotesFromInterfaceMember(m, out);
  }
}

/**
 * Collect type-position unquotes from a single interface member.
 *
 * @param m   - The interface member.
 * @param out - Destination list.
 */
export function collectTypePositionUnquotesFromInterfaceMember(
  m: InterfaceMember,
  out: Expr[],
): void {
  switch (m.kind) {
    case "Fun":
      collectTypePositionUnquotesFromFun(m, out);
      break;
    case "TypeAlias":
      if (m.aliased !== null) {
        collectTypePositionUnquotes(m.aliased, out);
      }
      break;
    case "InterfaceConst":
      collectTypePositionUnquotes(m.ty, out);
      break;
    case "AssociatedType":
      // Associated types have no type-position unquotes in their
      // declaration (they are abstract type slots).
      break;
    case "ErrorDecl":
      break;
  }
}

/**
 * Collect type-position unquotes from a TypeAliasDecl — walks the
 * aliased type, plus const-generic parameter type bounds.
 *
 * @param decl - The type-alias declaration.
 * @param out  - Destination list.
 */
export function collectTypePositionUnquotesFromTypeAlias(decl: TypeAliasDecl, out: Expr[]): void {
  if (decl.generics !== null) {
    collectTypePositionUnquotesFromGenericParams(decl.generics, out);
  }
  if (decl.aliased !== null) {
    collectTypePositionUnquotes(decl.aliased, out);
  }
}
