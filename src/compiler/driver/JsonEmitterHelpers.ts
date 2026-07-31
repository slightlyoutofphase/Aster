/**
 * @file JsonEmitterHelpers.ts
 * @module asterc.driver.json_emitter_helpers
 *
 * Standalone helpers used by {@link JsonEmitter}. Kept in a separate
 * module so the helper logic can be unit-tested in isolation.
 */

import type { Decl } from "../phase3_parser/AstNodes";

/**
 * Extract the source name from a declaration's `DeclIdent`.
 *
 * This is the same logic as `extractDeclName` in `main.ts`, but
 * factored out so the JSON emitter does not need to import the full
 * CLI module (which would create a circular dependency).
 *
 * @param decl - The declaration.
 * @returns The source name, or `null` if the declaration has no name.
 */
export function extractDeclNameHelper(decl: Decl): string | null {
  if (
    decl.kind === "Module" ||
    decl.kind === "Import" ||
    decl.kind === "Extern" ||
    decl.kind === "Conform" ||
    decl.kind === "Extend" ||
    decl.kind === "UsingTypeToInterface" ||
    decl.kind === "UsingFromExpression" ||
    decl.kind === "UnquoteDecl" ||
    decl.kind === "ErrorDecl"
  ) {
    const value: string | null = null;
    return value;
  }
  if (
    decl.kind === "Const" ||
    decl.kind === "Static" ||
    decl.kind === "Fun" ||
    decl.kind === "Struct" ||
    decl.kind === "Enum" ||
    decl.kind === "Union" ||
    decl.kind === "Interface" ||
    decl.kind === "TypeAlias"
  ) {
    if (decl.name.kind === "Name") {
      return decl.name.name;
    }
  }
  const value: string | null = null;
  return value;
}
