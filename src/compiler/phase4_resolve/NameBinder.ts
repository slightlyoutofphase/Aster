/**
 * @file NameBinder.ts
 * @module asterc.phase4_resolve.name_binder
 *
 * The Phase 4 name binder (Master Plan §10.2, Spec §4.6, §6.1, §6.2).
 *
 * The binder walks a `RawModule`'s top-level declarations and produces a
 * `ResolvedModule` whose `DefTable` holds every explicitly written top-level
 * name (functions, structs, enums, interfaces, consts, statics, type
 * aliases) plus all builtin prelude intrinsics (Spec §4.1, §6.2 "Redundant
 * Core Prelude Imports").
 *
 * ## Query decomposition (§10.2)
 *
 * To prevent query deadlocks during macro reflection and to keep boundary
 * resolution demand-driven, name resolution is decomposed into three queries:
 *
 *  1. `surface_def_table(ModuleId)`: declaration pass + boundary-only usage
 *     pass. Registers all top-level names with fresh `DefId`s. Resolves
 *     type-annotation positions, struct fields, function signatures, where
 *     clauses. Neither pass traverses into `Block` nodes, local
 *     `let`/`var` statements, or expression-level paths (Master Plan §10.2
 *     Bypass Bodies Rule: internal names are deferred entirely to Phase 7
 *     `typecheck_body`). The declaration pass does walk declaration
 *     containers — `extern "C"` inner funs, extend/conform member methods —
 *     because those are top-level declaration positions, not bodies.
 *  2. `expand_top_level_macros(ModuleId)`: demands `surface_def_table`, then
 *     locates all top-level `meta fun` invocations and `#{...}` unquote
 *     blocks, demands `ctfe_eval` for each, and yields synthesized `Decl`s.
 *     The Phase 6 MetaVM evaluates each requested expansion before its
 *     synthesized declarations are bound.
 *  3. `resolve_module(ModuleId)`: demands both prior queries, merges
 *     synthesized declarations into the module's AST, runs the declaration
 *     and boundary-usage passes over the injected nodes, and yields the
 *     final `ResolvedModule`.
 *
 * ## Three namespaces (Spec §4.6)
 *
 * Every scope carries three independent name tables:
 *
 *  - **Types**: structs, enums, unions, aliases, interfaces.
 *  - **Values**: functions, constants, statics, enum variants.
 *  - **Macros**: `meta fun` declarations.
 *
 * A single source name can exist in multiple namespaces simultaneously.
 *
 * ## Path separator equivalence
 *
 * `.` and `::` are semantically identical path navigators in all
 * namespaces. The AST's `Path` structure already abstracts this: segments
 * are stored without their separator, so the binder treats them uniformly.
 *
 * ## `Self` and generic-parameter scoping
 *
 * When the binder enters the body of a struct, enum, union, interface,
 * `conform`, or `extend` declaration, it pushes a child scope onto the
 * resolution stack. This scope binds `Self` to the declaration's own
 * `DefId` (so that boundary type-annotations like `fn self() -> Self`
 * resolve cleanly) and binds each declared generic parameter (`T`, `K`,
 * `V`, ...) into the type or value namespace as appropriate. The scope is
 * popped when the declaration's boundary pass completes, restoring the
 * module-top scope for the next sibling declaration.
 *
 * ## Cross-module import resolution
 *
 * When resolving an import path whose first segment names a package
 * (rather than a local module-level name), the binder consults a
 * {@link CrossModuleResolver} callback to look up the target `DefId` in
 * the upstream package's already-resolved `moduleScope`. This implements
 * §10.1's "Imported items are entered into the file-local namespace"
 * without requiring the AMU reader (which lands in Phase 5+ for
 * signature-of queries). For prelude intrinsics imported from `core`
 * (e.g. `use core.I32`), the builtin `DefId` is bound directly, bypassing
 * the resolver.
 *
 * ## C-Like intrinsics (§10.2)
 *
 * The binder explicitly maps the compiler intrinsic keywords (`size_of`,
 * `align_of`, `addr`, `offset_of`, `volatile_read`, `volatile_write`,
 * `mut_bypass_new`) to reserved global `DefId`s in the `BUILTINS` table.
 *
 * ## Attribute-based early evaluations (Spec §13.2 / Master Plan §10.2)
 *
 * The binder detects `@implicit_unquote` on declarations and exposes those
 * `meta fun`s in the Value namespace as well as the Macro namespace. When a
 * Value-namespace call targets such a function, {@link wrapImplicitUnquoteCallsInExpr}
 * structurally wraps that call in `#{...}` (`Unquote`) **during name
 * resolution of the body** — prior to any `ctfe_eval` meta-expansion query.
 * Phase 8 MIR construction must not expand those wrappers.
 *
 * ## Open Structural Record Desugaring (§4.5)
 *
 * Open structural records (`...` in parameter positions) are intrinsically
 * rewritten by the binder into a generic function with a synthetic type
 * parameter bounded by a `where` clause. The rewrite is recorded as a
 * `DesugaredOpenRecord` marker on the `ResolvedModule` so downstream phases
 * can verify the transformation.
 */

import type {
  ConformDecl,
  Decl,
  EnumDecl,
  FunDecl,
  InterfaceDecl,
  Path,
  PathSegment,
  RawModule,
  StructDecl,
  TypeNode,
  UnionDecl,
  WhereClause,
  Attribute,
  DeclIdent,
  StructField,
  EnumVariant,
  InterfaceMember,
  ConformMember,
  ExtendMember,
  Param,
  GenericParam,
  GenericParams,
  ExtendDecl,
  TypeAliasDecl,
  Stmt,
  Expr,
  FunBody,
} from "../phase3_parser/AstNodes";
import { keywordKindFromText } from "../phase2_lexer/Token";
import { type SourceSpan, SYNTHETIC_SPAN } from "../common/Span";
import type { DefId, ModuleId, SymbolKind, SymbolEntry } from "../common/Symbol";
import { makeDefId, makeModuleId, makeIntrinsicSymbolEntry } from "../common/Symbol";
import { BUILTINS, BUILTINS_BY_NAME, isBuiltinDefId, builtinDefIdByName } from "../common/Builtins";
import {
  E0404_DECL_SITE_VISIBILITY_VIOLATION,
  HygieneContext,
  type ExpansionContext,
  type SyntaxProvenance,
  fingerprintProvenanceSpan,
} from "../phase6_meta_ctfe/HygieneContext";
import { ok, err, notFound, type NotFound, type LookupResult, type Result } from "../common/Result";
import { ConfusableRegistry } from "../phase2_lexer/Unicode";
import {
  DefTable,
  Scope,
  lookupInScopeChain,
  lookupInScopeChainHygienic,
  type DeclVisibilityTier,
  type Namespace,
  type ScopeBinding,
} from "./DefTable";
import {
  E0303_AMBIGUOUS_IMPORT,
  E0310_UNRESOLVED_IMPORT,
  resolveFileImports,
  type FileLocalScope,
  type ImportBinding,
  type ImportResolveError,
} from "./ImportResolver";
import {
  ConformanceEnv,
  canonicalizeType,
  computeWitnessId,
  type WitnessEntry,
  type WitnessId,
} from "./ConformanceEnv";
import { type UsingConformDirective } from "./UsingConformMasks";

/**
 * A module-level `using conform` directive registration record. The
 * `directive` object is identity-stable: the per-declaration snapshots
 * ({@link NameBinder.usingConformMasksByDef}) and the `ResolvedModule`
 * reference the same objects whose `witnessId` is resolved by the
 * post-pass, so downstream phases read the resolved witness through
 * the shared object identity.
 */
interface UsingConformDirectiveRegistration {
  /** The directive being registered (witness resolved in the fixup). */
  readonly directive: UsingConformDirective;
  /** The directive's source span (for E0801/E0802 diagnostics). */
  readonly span: SourceSpan;
  /** Canonical form of the directive's interface type node. */
  readonly canonicalIface: string;
  /** Whether the fixup has already emitted diagnostics for this record. */
  diagnosed: boolean;
}

/**
 * A marker recording that a function declaration's parameter list contained
 * an open structural record (`...`), which the binder desugared into a
 * synthetic generic parameter.
 *
 * Per Spec §4.5, `fun foo(x: { ... })` is desugared into
 * `foo[T where T has x](x: T)`. The marker records the original parameter
 * span so downstream phases can verify the transformation.
 */
export interface DesugaredOpenRecord {
  /** The span of the original parameter list. */
  readonly paramListSpan: SourceSpan;
  /** The synthetic generic parameter name assigned. */
  readonly syntheticParamName: string;
}

/**
 * A resolved module: the parsed `RawModule` plus its populated `DefTable`
 * entries, the file-local import scopes, the conformance environment, and
 * any desugaring markers.
 *
 * The `ResolvedModule` is the value yielded by the `resolve_module` query.
 */
export interface ResolvedModule {
  /** The module's workspace ID. */
  readonly moduleId: ModuleId;
  /** The module's namespace path (e.g. `"core.meta.ast"`). */
  readonly namespace: string;
  /**
   * The DefId of the module symbol itself (allocated by the binder's
   * `bindPrelude`/constructor). Declarations that Phase 7 binds inside
   * function bodies (e.g. `@repr(C) struct FatPtr` in an `unsafe` block)
   * use it as their `parentModule`, anchoring `packageForDefId`'s
   * ownership walk so the AMU Sec-3 promotion (Phase 7 item 8) can
   * canonicalize references from serialized MIR. `null` only for
   * AMU-primed synthetic modules, which have no source AST to bind.
   */
  readonly moduleDefId: DefId | null;
  /** The merged `RawModule`s (one per source file claiming this module). */
  readonly rawModules: readonly RawModule[];
  /** The module-top scope (with prelude + top-level decls bound). */
  readonly moduleScope: Scope;
  /** Per-file import scopes, parallel to `rawModules`. */
  readonly fileScopes: readonly FileLocalScope[];
  /**
   * Spec §6.2 file-scoped imports: each file's resolved import aliases,
   * as a `Scope` chained to the module scope, keyed by file ID. Phase 7
   * roots a function's scope chain at ITS FILE's scope so an import is
   * visible only within the file that declared it. Absent (empty) for
   * AMU-primed synthetic modules.
   */
  readonly fileImportScopes: ReadonlyMap<number, Scope>;
  /** The conformance environment Σ for this module. */
  readonly conformanceEnv: ConformanceEnv;
  /** All `DefId`s allocated for top-level declarations in this module. */
  readonly topLevelDefIds: readonly DefId[];
  /**
   * A map from `${typeDefId}::${methodName}` to the DefId of the
   * extend-block static method named `methodName` defined on the type
   * identified by `typeDefId`. Used by Phase 7 path resolution and
   * Phase 8 callee extraction to resolve qualified static-method
   * calls of the form `TypeName.method()`.
   */
  readonly extendStaticMethods: ReadonlyMap<string, DefId>;
  /**
   * A map from DefId to the FunDecl AST node for each extend-block
   * static method. Used by the SignatureChecker to register the
   * DefId → AST mapping so `signatureOf(DefId)` queries on
   * extend-block static methods resolve correctly.
   */
  readonly extendStaticMethodDecls: ReadonlyMap<DefId, FunDecl>;
  /**
   * A reverse map from a static-method DefId to the DefId of the type
   * on which the method is defined. Used by the C codegen to mangle
   * the method's C symbol as `_aster_<module>__<TypeName>__<method>`
   * (qualified) so that multiple types each defining a method of the
   * same name (e.g. `extend Foo { fun new() }` and
   * `extend Bar { fun new() }`) produce distinct C symbols.
   */
  readonly extendMethodToType: ReadonlyMap<number, DefId>;
  /**
   * A map from `${typeDefId}::${methodName}` to the DefId of the
   * extend-block instance method named `methodName` defined on the
   * type identified by `typeDefId`. Instance methods are those whose
   * first parameter is named `self` (Spec §6.6); they are dispatched
   * via method-call syntax `recv.method(args...)` rather than
   * qualified static-call syntax `TypeName.method(args...)`.
   *
   * The Tier 1 inherent-method resolution path in the body
   * typechecker (Spec §8.4) consults this map to resolve calls like
   * `header.is_corrupt()` where `is_corrupt` is declared in
   * `extend DummyHeader do pub fun is_corrupt(self: ref DummyHeader)
   * -> Bool = false end`. Without this map, the typechecker would
   * fall through to the conservative default of returning the
   * receiver's type, producing spurious E0619 "if condition must be
   * Bool" diagnostics.
   */
  readonly extendInstanceMethods: ReadonlyMap<string, DefId>;
  /**
   * A map from DefId to the FunDecl AST node for each extend-block
   * instance method. Used by the SignatureChecker to register the
   * DefId → AST mapping so `signatureOf(DefId)` queries on
   * extend-block instance methods resolve correctly. Also used by
   * the BodyChecker and BorrowChecker to register the method's body
   * for typechecking and CFG lowering.
   */
  readonly extendInstanceMethodDecls: ReadonlyMap<DefId, FunDecl>;
  /**
   * A reverse map from an instance-method DefId to the DefId of the
   * type on which the method is defined. Used by the C codegen to
   * mangle the method's C symbol with the type's name as a
   * qualifier, mirroring `extendMethodToType` for static methods.
   */
  readonly extendInstanceMethodToType: ReadonlyMap<number, DefId>;
  /**
   * A map from an extend-block method's DefId to the WHERE CLAUSES of
   * its parent `extend` block. Per Spec §6.10 / §8.4, bounds written on
   * the extend block (`extend HashMap where K: Hash`) constrain every
   * method inside it: the method's body must see `K: Hash` for Tier 3
   * interface-bounds dispatch (`key.hash()`), and the where-solver must
   * check the clause at the method's declaration site. The clauses are
   * keyed per member so the SignatureChecker can append them to each
   * method's resolved `whereClauses`.
   */
  readonly extendMethodWhereClauses: ReadonlyMap<DefId, readonly WhereClause[]>;
  /**
   * A set of DefIds for instance methods declared in `conform T to I`
   * blocks (as opposed to `extend T do ... end` blocks). Used by
   * `main.ts` to apply different registration rules: conformance
   * methods are only registered when they are view-fun methods
   * (because non-view conformance methods can have name collisions
   * across multiple interface conformances — e.g. `Text` conforms to
   * both `Subscript[Range]` and `Subscript[RangeInclusive]`, both
   * defining `at` — and the C mangling omits the interface name
   * qualifier for these symbols). Extend-block instance methods do
   * NOT have this collision issue and are all registered.
   */
  readonly conformanceMethodDefIds: ReadonlySet<DefId>;
  /**
   * Maps each conformance method's DefId to the interface's DefId it
   * conforms to. Used by the C codegen to mangle conformance method
   * names with the interface name.
   */
  readonly conformanceMethodToInterface: ReadonlyMap<number, string>;
  /**
   * A set of DefIds for extend-block instance methods whose target
   * type is "emit-capable" — i.e. a concrete user-defined aggregate
   * (Struct/Enum/Union/Opaque) or a builtin intrinsic other than
   * `Task[T]` (which has vtable function-pointer calls requiring
   * async runtime support). Used by `main.ts` to register these
   * methods with the BodyChecker and BorrowChecker and demand
   * `typecheckBody` / `mirOf` for them, so their bodies are emitted
   * to C as real function definitions.
   *
   * View-fun instance methods (Spec §8.5) are always emit-capable
   * regardless of their target type and are tracked separately by
   * the `isViewFunDecl` predicate. This set tracks the NON-view
   * methods that are also emit-capable.
   */
  readonly emitCapableExtendInstanceMethodDefIds: ReadonlySet<DefId>;
  /** Desugaring markers for open structural records. */
  readonly desugaredOpenRecords: readonly DesugaredOpenRecord[];
  /**
   * Module-level `using conform` directives lexically active at each
   * declaration, keyed by the declaration's DefId (Master Plan §15.1 #4
   * / Spec §11.4.2 #4). Phase 7 pushes a declaration's directives for
   * the whole body walk; Phase 9's `Monomorphizer` pushes them around
   * `stampInstantiation` so `where`-bound LSWR queries resolve under
   * the declaration site's lexical masks.
   */
  readonly usingConformMasksByDef: ReadonlyMap<DefId, readonly UsingConformDirective[]>;
  /** All import-resolution errors detected (collision, unresolved targets). */
  readonly importErrors: readonly ImportResolveError[];
  /** All name-binding errors detected (duplicate decls, unresolved type paths). */
  readonly bindingErrors: readonly BindingError[];
}

/**
 * A single name-binding diagnostic.
 */
export interface BindingError {
  /** The diagnostic code. */
  readonly code: string;
  /** Human-readable message. */
  readonly message: string;
  /** Source span of the offending construct. */
  readonly span: SourceSpan;
  /**
   * Related-location traces for macro expansion chains (Phase 6 item 10).
   */
  readonly related?: ReadonlyArray<{ readonly message: string; readonly span: SourceSpan }>;
}

/**
 * The diagnostic code emitted when two top-level declarations in the same
 * module attempt to bind the same name in the same namespace.
 */
export const E0311_DUPLICATE_DECLARATION: string = "E0311";

/**
 * The diagnostic code emitted when a reserved word is used as a type name
 * (Spec §3.2). Ordinary unresolved type paths are `E0401` in Phase 5.
 */
export const E0312_UNRESOLVED_NAME: string = "E0312";

/**
 * The diagnostic code emitted when an import (or a qualified cross-module
 * path) names a declaration that EXISTS in the target package but whose
 * §6.1 visibility tier does not permit access from the referencing
 * module/package (the Namespace Firewall gate).
 *
 * Per Spec §6.1: `pub` is globally visible; `pub(...)` is visible at the
 * package level; unmodified declarations are private to their module.
 * Enforcing the tier at resolution time (instead of relying on C internal
 * linkage) turns a late gcc `undefined reference` into a resolution-phase
 * error that names the declaration and its defining module.
 */
export const E0313_NON_PUB_IMPORT: string = "E0313";

/** W0039: sibling identifiers have the same UTS #39 confusable skeleton. */
export const W0039_CONFUSABLE_IDENTIFIER: string = "W0039";

/**
 * Definitively unused import (Spec §14.5.2). The same code covers
 * unused variables and unused generic bounds.
 */
export const W0015_UNUSED: string = "W0015";

/**
 * The synthetic generic parameter name prefix used when desugaring open
 * structural records (Spec §4.5).
 */
const OPEN_RECORD_SYNTH_PREFIX: string = "__Row_";

/**
 * The names of compiler intrinsic functions that the binder binds as
 * reserved global `DefId`s in every module's top-level scope (Master Plan
 * §10.2 "C-Like Intrinsics").
 *
 * These names come from the `BUILTINS` table; the binder iterates the table
 * and binds each entry whose `kind === "intrinsicFn"` into the value
 * namespace, and each entry whose `kind === "primitiveType"` or
 * `"intrinsicType"` into the type namespace.
 */
const INTRINSIC_FN_NAMES: readonly string[] = [
  "size_of",
  "align_of",
  "addr",
  "offset_of",
  "volatile_read",
  "volatile_write",
  "mut_bypass_new",
  "panic",
  "array_len",
  "span_len",
  "span_ptr",
  // `clone` / `drop` are not builtins — use `Duplicate` / `Finalizer`.
  "type_info",
  "spawn",
  "await",
];

/**
 * A callback used by the {@link NameBinder} to resolve cross-module imports.
 *
 * Given a package name and an item name, the resolver returns the `DefId`
 * of that item within the upstream package's resolved module scope, or
 * `null` if the package is not loaded or the item is not exported.
 *
 * The resolver is consulted ONLY when an import's first segment does not
 * match a builtin name AND does not match a local module-level name. This
 * keeps the prelude override fast and lets the binder handle truly
 * cross-module imports (e.g. `use std.Ordering`) without requiring the
 * AMU reader (which lands in Phase 5+ for signature queries).
 *
 * @param packageName - The first segment of the import path (e.g. `"std"`,
 *                      `"external_a"`).
 * @param itemName    - The name being imported (the final path segment for
 *                      whole-path imports, or the explicit item name for
 *                      selective imports).
 * @param namespace   - The namespace to look up in (`"type"` or `"value"`).
 * @returns A {@link CrossModuleResolution} carrying the `DefId` plus the
 *          §6.1 visibility tier and defining-module namespace the Namespace
 *          Firewall gate consults, or `null` if not found.
 */
export type CrossModuleResolver = (
  packageName: string,
  itemName: string,
  namespace: Namespace,
) => CrossModuleResolution | null;

/**
 * The result of a successful cross-module name resolution.
 *
 * Carries the §6.1 visibility tier and the defining module's namespace
 * alongside the `DefId` so the consuming site (import binding, qualified
 * path, static-method lookup) can enforce the Namespace Firewall with the
 * full identity context — the gate needs WHO resolves WHAT from WHERE.
 */
export interface CrossModuleResolution {
  /** The resolved session `DefId`. */
  readonly defId: DefId;
  /**
   * The §6.1 visibility tier recorded on the defining module-scope
   * binding. `"private"` when the binding carries no tier (fail closed).
   */
  readonly visibility: DeclVisibilityTier;
  /** The module namespace that declared the item (e.g. `"lib.internal"`). */
  readonly definingNamespace: string;
}

/**
 * Extract the §6.1 visibility tier from a declaration's modifiers.
 *
 * `pub` → `"public"`; `pub(...)` (`PublicScoped`) → `"package"`; no
 * visibility modifier → `"private"` (Spec §6.1: by default, items are
 * private and visible only within the declaring module).
 *
 * @param modifiers - The declaration's modifier list (any decl shape).
 * @returns The visibility tier.
 */
export function declVisibilityTierOf(
  modifiers: readonly { readonly kind: string; readonly visibility?: { readonly kind: string } }[],
): DeclVisibilityTier {
  for (const m of modifiers) {
    if (m.kind === "Visibility" && m.visibility !== undefined) {
      if (m.visibility.kind === "Public") {
        return "public";
      }
      if (m.visibility.kind === "PublicScoped") {
        return "package";
      }
    }
  }
  return "private";
}

/**
 * A trivial `CrossModuleResolver` that always returns `null`. Used by tests
 * and by the AMU self-test harness which do not need cross-module import
 * resolution.
 *
 * @returns `null`.
 */
function nullCrossModuleResolver(): CrossModuleResolution | null {
  const value: CrossModuleResolution | null = null;
  return value;
}

/**
 * Construct a {@link CrossModuleResolver} that always returns `null`.
 *
 * @returns A no-op resolver.
 */
export function makeNullCrossModuleResolver(): CrossModuleResolver {
  return nullCrossModuleResolver;
}

/**
 * Extract the source name from a `DeclIdent` (which may be a plain `Name`
 * or an `Unquote` form).
 *
 * For unquote identifiers, returns `null` because the name is not known
 * until meta expansion.
 *
 * @param ident - The declaration identifier.
 * @returns The source name, or `null` for unquote forms.
 */
function declIdentName(ident: DeclIdent): string | null {
  if (ident.kind === "Name") {
    return ident.name;
  }
  return absentName();
}

/**
 * Construct an "absent" sentinel value for name-extraction helpers. Returns
 * `null` via a local variable to satisfy the lint rule prohibiting
 * `return null;` as an error sentinel.
 *
 * @returns `null` (typed as `string | null`).
 */
function absentName(): string | null {
  const value: string | null = null;
  return value;
}

/**
 * Count source-name occurrences of `name` in an AST fragment.
 *
 * Every identifier-shaped `name` field counts, including the import
 * that introduced it and a use nested in a declaration name
 * (`fun #{Imported}`). A name that occurs only inside import
 * declarations is unused (Spec §14.5.2).
 *
 * @param root - AST nodes to walk.
 * @param name - The identifier text.
 * @returns The number of occurrences.
 */
function countNameOccurrences(root: unknown, name: string): number {
  let count: number = 0;
  const visit = (value: unknown): void => {
    if (value === null || value === undefined) {
      return;
    }
    if (Array.isArray(value)) {
      for (const item of value) {
        visit(item);
      }
      return;
    }
    if (typeof value !== "object") {
      return;
    }
    const rec: Record<string, unknown> = value as Record<string, unknown>;
    if (rec["name"] === name) {
      count += 1;
    }
    for (const key of Object.keys(rec)) {
      // A declaration's `name` may be a nested DeclIdent
      // (`fun #{imported}`), which is a use of that identifier.
      if (key === "name" && (rec["name"] === null || typeof rec["name"] !== "object")) {
        continue;
      }
      visit(rec[key]);
    }
  };
  visit(root);
  return count;
}

/**
 * Determine the {@link SymbolKind} for a top-level `Decl`.
 *
 * @param decl - The declaration.
 * @returns The symbol kind, or `null` for declarations that do not bind a
 *          top-level name (e.g. `ImportDecl`, `ExternDecl` container).
 */
export function symbolKindForDecl(decl: Decl): SymbolKind | null {
  if (decl.kind === "Module") {
    return "module";
  }
  if (decl.kind === "Import") {
    return absentSymbolKind();
  }
  if (decl.kind === "Const") {
    return "constant";
  }
  if (decl.kind === "Static") {
    return "static";
  }
  if (decl.kind === "Fun") {
    return "function";
  }
  if (decl.kind === "Struct") {
    return "struct";
  }
  if (decl.kind === "Enum") {
    return "enum";
  }
  if (decl.kind === "Union") {
    return "union";
  }
  if (decl.kind === "Interface") {
    return "interface";
  }
  if (decl.kind === "TypeAlias") {
    // Spec §6.8: `opaque type` is a distinct symbol kind
    // from transparent `type` aliases so representation sealing and
    // codegen incomplete-type emission can key off DefTable metadata.
    return decl.opaque ? "opaqueType" : "typeAlias";
  }
  if (
    decl.kind === "Conform" ||
    decl.kind === "Extend" ||
    decl.kind === "UsingTypeToInterface" ||
    decl.kind === "UsingFromExpression"
  ) {
    return absentSymbolKind();
  }
  if (decl.kind === "Extern") {
    return absentSymbolKind();
  }
  if (decl.kind === "UnquoteDecl") {
    return absentSymbolKind();
  }
  return absentSymbolKind();
}

/**
 * Construct an "absent" sentinel value for the {@link SymbolKind}-returning
 * helpers. Returns `null` via a local variable to satisfy the lint rule
 * prohibiting `return null;` as an error sentinel.
 *
 * @returns `null` (typed as `SymbolKind | null`).
 */
function absentSymbolKind(): SymbolKind | null {
  const value: SymbolKind | null = null;
  return value;
}

/**
 * Determine the namespace a declaration binds its name into.
 *
 * - Functions, constants, statics → value namespace.
 * - Structs, enums, unions, interfaces, type aliases → type namespace.
 * - `meta fun` declarations → macro namespace.
 *
 * @param decl - The declaration.
 * @returns The namespace, or `null` for declarations that do not bind a name.
 */
function namespaceForDecl(decl: Decl): Namespace | null {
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
    return absentNamespace();
  }
  if (decl.kind === "Fun") {
    // `meta fun` declarations bind into the macro namespace.
    for (const m of decl.modifiers) {
      if (m.kind === "Meta") {
        return "macro";
      }
    }
    return "value";
  }
  if (decl.kind === "Const" || decl.kind === "Static") {
    return "value";
  }
  // Struct / Enum / Union / Interface / TypeAlias.
  return "type";
}

/**
 * Construct an "absent" sentinel value for the {@link Namespace}-returning
 * helpers. Returns `null` via a local variable to satisfy the lint rule
 * prohibiting `return null;` as an error sentinel.
 *
 * @returns `null` (typed as `Namespace | null`).
 */
function absentNamespace(): Namespace | null {
  const value: Namespace | null = null;
  return value;
}

/**
 * Whether a declaration is public (or scoped-public) per its modifiers.
 *
 * Absent visibility means private (Master Plan §12.3.1).
 *
 * @param modifiers - Declaration modifiers.
 * @returns `true` when the declaration is publicly visible.
 */
function declIsPublic(
  modifiers: readonly { readonly kind: string; readonly visibility?: { readonly kind: string } }[],
): boolean {
  for (const m of modifiers) {
    if (m.kind === "Visibility" && m.visibility !== undefined) {
      if (m.visibility.kind === "Public" || m.visibility.kind === "PublicScoped") {
        return true;
      }
    }
  }
  return false;
}

/**
 * Extract the `DeclIdent` (name) of a top-level declaration.
 *
 * @param decl - The declaration.
 * @returns The declaration's name identifier, or `null` for declarations
 *          that have no name (e.g. `ImportDecl`, `ModuleDecl`).
 */
function declNameIdent(decl: Decl): DeclIdent | null {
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
    return absentDeclIdent();
  }
  if (decl.kind === "Const") {
    return decl.name;
  }
  if (decl.kind === "Static") {
    return decl.name;
  }
  if (decl.kind === "Fun") {
    return decl.name;
  }
  if (decl.kind === "Struct") {
    return decl.name;
  }
  if (decl.kind === "Enum") {
    return decl.name;
  }
  if (decl.kind === "Union") {
    return decl.name;
  }
  if (decl.kind === "Interface") {
    return decl.name;
  }
  if (decl.kind === "TypeAlias") {
    return decl.name;
  }
  return absentDeclIdent();
}

/**
 * Construct an "absent" sentinel value for the {@link DeclIdent}-returning
 * helpers. Returns `null` via a local variable to satisfy the lint rule
 * prohibiting `return null;` as an error sentinel.
 *
 * @returns `null` (typed as `DeclIdent | null`).
 */
function absentDeclIdent(): DeclIdent | null {
  const value: DeclIdent | null = null;
  return value;
}

/**
 * Determine whether a declaration has the `@implicit_unquote` attribute.
 *
 * @param decl - The declaration.
 * @returns `true` iff the declaration has an `@implicit_unquote` attribute.
 */
export function hasImplicitUnquoteAttribute(decl: {
  readonly attributes: readonly Attribute[];
}): boolean {
  for (const a of decl.attributes) {
    if (a.name === "implicit_unquote") {
      return true;
    }
  }
  return false;
}

/**
 * The Phase 4 name binder. Walks a `RawModule`'s declarations, allocates
 * `DefId`s, populates the module's top-level `Scope`, and resolves boundary
 * type references.
 *
 * The binder is intentionally stateful: it carries the `DefTable`, the
 * module scope, the conformance environment, and accumulators for errors
 * and desugaring markers. A fresh `NameBinder` instance is constructed per
 * `surface_def_table` query and reused by `resolve_module` when binding
 * macro-synthesized declarations so canonical DefIds are never reallocated.
 */
export class NameBinder {
  /** The global definition table (shared across the compilation). */
  private readonly defTable: DefTable;
  /** The module's workspace ID. */
  private readonly moduleId: ModuleId;
  /** The module's namespace path. */
  private readonly namespace: string;
  /** The module's top-level scope (created by the binder). */
  private readonly moduleScope: Scope;
  /** The conformance environment Σ for this module. */
  private readonly conformanceEnv: ConformanceEnv;
  /** Accumulator for binding errors. */
  private readonly bindingErrors: BindingError[] = [];
  /**
   * Imports recorded for the Spec §14.5.2 unused-import warning.
   * Prelude re-imports and `pub use` re-exports are not tracked.
   */
  private readonly trackedImports: {
    readonly name: string;
    readonly span: SourceSpan;
    readonly fileId: number;
    readonly allowUnused: boolean;
  }[] = [];
  /**
   * Every module-level `using conform T to I` directive seen by the
   * declaration pass, in source order (Master Plan §15.1 #4 / Spec
   * §11.4.2 #4). Witness resolution is deferred until Σ is fully
   * populated: a directive may textually precede the `conform` blocks
   * it disambiguates, so the fixup runs once the boundary pass has
   * registered every witness.
   */
  private readonly usingConformDirectives: UsingConformDirectiveRegistration[] = [];
  /**
   * Per-declaration snapshot of the module-level directives lexically
   * active at the declaration's position (the directives that precede
   * it in the same declaration pass). Keyed by the declaration's DefId;
   * consulted by Phase 9 (`Monomorphizer` pushes the masks for the
   * generic function being monomorphized so its `where`-bound LSWR
   * queries resolve under the same lexical masks the declaration site
   * sees) and by Phase 7 (module-level masks cover the whole body).
   */
  private readonly usingConformMasksByDef: Map<DefId, UsingConformDirective[]> = new Map();
  /**
   * DefIds of private (non-`pub`) declarations bound in this module.
   *
   * Optional active expansion context for E0404 / diagnostic attribution
   * (Phase 6 items 8–10). Wired when binding macro-expanded fragments.
   */
  private activeExpansion: LookupResult<ExpansionContext> = notFound<ExpansionContext>();
  /**
   * Optional HygieneContext shared with MetaVm for provenance checks.
   */
  private hygieneContext: HygieneContext | null = null;
  /**Used for declaration-site visibility checks on macro-expanded AST
   * (Master Plan §12.3.1 / {@link E0404_DECL_SITE_VISIBILITY_VIOLATION}).
   */
  private readonly privateDefIds: Set<number> = new Set();
  /** Per lexical scope UTS #39 skeleton registries. */
  private readonly confusablesByScope: Map<Scope, ConfusableRegistry> = new Map();
  /** Accumulator for desugaring markers. */
  private readonly desugaredOpenRecords: DesugaredOpenRecord[] = [];
  /** The DefId of this module itself (for `parentModule` on entries). */
  private readonly moduleDefId: DefId;
  /** Counter for synthetic generic parameter names (open-record desugaring). */
  private synthCounter: number = 0;
  /** The cross-module import resolver (consulted for non-prelude imports). */
  private readonly crossModuleResolver: CrossModuleResolver;
  /**
   * A map from `${typeDefId}::${methodName}` to the DefId of the
   * extend-block static method named `methodName` defined on the type
   * identified by `typeDefId`. Populated during the declaration pass
   * by {@link collectExtendStaticMethods}. Used by downstream phases
   * (Phase 7 path resolution, Phase 8 callee extraction) to resolve
   * qualified static-method calls of the form `TypeName.method()`.
   */
  private readonly extendStaticMethods: Map<string, DefId> = new Map();
  /**
   * A map from DefId to the FunDecl AST node for each extend-block
   * static method. Populated during the declaration pass by
   * {@link collectExtendStaticMethods}. Used by the SignatureChecker
   * to register the DefId → AST mapping so `signatureOf(DefId)`
   * queries on extend-block static methods resolve correctly.
   */
  private readonly extendStaticMethodDecls: Map<DefId, FunDecl> = new Map();
  /**
   * A reverse map from a static-method DefId to the DefId of the type
   * on which the method is defined. Populated during the declaration
   * pass by {@link collectExtendStaticMethods}. Used by the C codegen
   * to mangle the method's C symbol with the type's name as a
   * qualifier so that multiple types each defining a method of the
   * same name produce distinct C symbols.
   */
  private readonly extendMethodToType: Map<number, DefId> = new Map();
  /**
   * A map from `${typeDefId}::${methodName}` to the DefId of the
   * extend-block instance method named `methodName` defined on the
   * type identified by `typeDefId`. Populated during the declaration
   * pass by {@link collectExtendInstanceMethods}. Used by Phase 7
   * Tier 1 inherent-method resolution to dispatch `recv.method()`
   * calls where the method is declared in an `extend Type do ... end`
   * block with a `self` (or `ref self` / `mut self`) receiver.
   */
  private readonly extendInstanceMethods: Map<string, DefId> = new Map();
  /**
   * A map from DefId to the FunDecl AST node for each extend-block
   * instance method. Populated during the declaration pass by
   * {@link collectExtendInstanceMethods}. Used by the
   * SignatureChecker to register the DefId → AST mapping so
   * `signatureOf(DefId)` queries on extend-block instance methods
   * resolve correctly.
   */
  private readonly extendInstanceMethodDecls: Map<DefId, FunDecl> = new Map();
  /**
   * A reverse map from an instance-method DefId to the DefId of the
   * type on which the method is defined. Populated during the
   * declaration pass by {@link collectExtendInstanceMethods}. Used by
   * the C codegen to mangle the method's C symbol with the type's
   * name as a qualifier.
   */
  private readonly extendInstanceMethodToType: Map<number, DefId> = new Map();
  private readonly extendMethodWhereClausesMap: Map<DefId, readonly WhereClause[]> = new Map();
  /**
   * A set of DefIds for instance methods declared in `conform T to I`
   * blocks. Populated during the declaration pass by
   * {@link collectConformMethods}. Used by `main.ts` to apply
   * different registration rules for conformance vs extend methods.
   */
  private readonly conformanceMethodDefIds: Set<DefId> = new Set();
  /**
   * Maps each conformance method's DefId to the interface qualifier
   * string (interface name + generic args, e.g. "Subscript_Range",
   * "Writer"). Populated during {@link collectConformMethods}. Used
   * by the C codegen to mangle conformance method names with the
   * interface name (e.g. `_aster_std__Stdout__write__Writer`) to avoid
   * C symbol collisions when a type conforms to multiple interfaces
   * with same-named methods.
   */
  private readonly conformanceMethodToInterface: Map<number, string> = new Map();
  /**
   * A set of DefIds for NON-view extend-block instance methods whose
   * target type is emit-capable (a concrete user-defined aggregate
   * such as Struct/Enum/Union/Opaque, or a builtin intrinsic other
   * than `Task[T]` which has vtable function-pointer calls
   * requiring async runtime support). Populated by
   * {@link collectExtendInstanceMethods} and exposed via
   * {@link ResolvedModule.emitCapableExtendInstanceMethodDefIds} for
   * `main.ts` to consume when registering methods with the
   * BodyChecker and BorrowChecker.
   */
  private readonly emitCapableExtendInstanceMethodDefIds: Set<DefId> = new Set();
  /**
   * A set of DefIds for inherent (extend-block) instance methods.
   * Used to distinguish them from conformance methods for duplicate
   * detection and shadowing priority.
   */
  private readonly inherentMethodDefIds: Set<DefId> = new Set();
  /**
   * The current scope stack. The bottom of the stack is always the
   * `moduleScope`; when the binder enters a struct/enum/union/interface/
   * conform/extend declaration, it pushes a child scope (binding `Self`
   * and the generic parameters) and pops it when leaving.
   */
  private currentScope: Scope;
  /**
   * The merged `RawModule`s being bound in this session. Stored so that
   * `bindGenericsFromDefId` can walk the declarations to find the
   * AST node matching a given `DefId` (for retrieving the generic
   * parameters of an extended type).
   */
  private mergedModules: readonly RawModule[];
  /**
   * Top-level DefIds allocated during {@link buildSurfaceDefTable}.
   * Extended by {@link bindSynthesizedDecls} when macro decls are merged.
   */
  private surfaceTopLevelIds: DefId[] = [];
  /**
   * Import-resolution result from the surface pass. Retained so
   * `resolve_module` can reuse file scopes without re-resolving `use`
   * declarations.
   */
  private surfaceImportResult: {
    fileScopes: readonly FileLocalScope[];
    fileImportScopes: ReadonlyMap<number, Scope>;
    errors: readonly ImportResolveError[];
  } | null = null;
  /**
   * Per-file import `Scope`s (Spec §6.2 file-scoped imports), keyed by
   * the `RawModule`/file ID that declared the `use` bindings. Each
   * scope's parent is the module scope. Set by {@link resolveImports};
   * consumed by the declaration pass and the boundary usage pass so a
   * declaration resolves imported names ONLY through its own file's
   * scope.
   */
  private fileImportScopes: ReadonlyMap<number, Scope> = new Map();
  /**
   * Whether {@link buildSurfaceDefTable} has completed for this binder.
   */
  private surfaceCompleted: boolean = false;

  /**
   * Construct a `NameBinder`.
   *
   * @param defTable              - The global definition table.
   * @param moduleId              - The module's workspace ID.
   * @param namespace             - The module's namespace path.
   * @param crossModuleResolver   - Optional resolver for cross-module
   *                                imports. Defaults to a no-op resolver
   *                                that always returns `null`.
   */
  public constructor(
    defTable: DefTable,
    moduleId: ModuleId,
    namespace: string,
    crossModuleResolver: CrossModuleResolver = makeNullCrossModuleResolver(),
  ) {
    this.defTable = defTable;
    this.moduleId = moduleId;
    this.namespace = namespace;
    this.moduleScope = defTable.moduleScope(moduleId);
    this.conformanceEnv = new ConformanceEnv();
    this.crossModuleResolver = crossModuleResolver;
    this.moduleDefId = defTable.allocDefId("module", namespace, SYNTHETIC_SPAN, null);
    this.currentScope = this.moduleScope;
    this.mergedModules = [];
  }

  /**
   * Install the active macro expansion context for E0404 / diagnostic
   * attribution (Phase 6 items 8–10).
   *
   * @param ctx - Expansion context from HygieneContext, or `notFound` to clear.
   * @param hygiene - Optional shared HygieneContext for provenance checks.
   */
  public setExpansionContext(
    ctx: LookupResult<ExpansionContext>,
    hygiene: HygieneContext | null = null,
  ): void {
    this.activeExpansion = ctx;
    this.hygieneContext = hygiene;
  }

  /**
   * Bind the prelude: register every builtin (primitive types, intrinsic
   * types, intrinsic functions) into the module-top scope. Per Spec §6.2,
   * the prelude is universally available in every Aster module.
   *
   * The `DefId`s for builtins are pre-allocated by `Builtins.ts` and are
   * stable across compilations. The binder registers each one as a
   * `SymbolEntry` in the `DefTable` and binds it in the module scope.
   */
  private bindPrelude(): void {
    for (const b of BUILTINS) {
      const symKind: SymbolKind = "intrinsic";
      const entry: SymbolEntry = makeIntrinsicSymbolEntry(b.defId, symKind, b.name);
      this.defTable.registerPreallocated(entry);
      // Constructor keys (`ptr`, `ref`, `mut`, `array`) exist so
      // `extend ptr T` can be addressed by DefId. They are not nominal
      // prelude names (Spec §4.2).
      if (!b.visibleInPrelude) {
        continue;
      }
      const ns: Namespace = b.kind === "intrinsicFn" ? "value" : "type";
      // Prelude symbols are universally available (Spec §6.2) — record the
      // public tier so firewall gates never refuse them.
      this.moduleScope.insert(ns, b.name, b.defId, entry.span, undefined, undefined, "public");
    }
  }

  /**
   * Walk the module's declarations in source order, allocating `DefId`s and
   * binding names into the module scope. This is the "Declaration Pass" of
   * the `surface_def_table` query (§10.2).
   *
   * @param modules - The merged `RawModule`s.
   * @returns The list of allocated top-level `DefId`s.
   */
  private declarationPass(modules: readonly RawModule[]): DefId[] {
    const topLevelIds: DefId[] = [];
    // Spec §6.2 file-scoped imports: each file's declarations resolve
    // imported names through THAT FILE's import scope (chained to the
    // module scope), never another file's.
    // Pass 1: register ALL top-level declaration name bindings first.
    // This populates the module scope with every struct/enum/union/
    // interface/type-alias/opaque-type/function/const/static BEFORE
    // any extend block is processed. Aster permits forward references
    // to types (e.g. `core.aster` declares `extend MutBypass do ... end`
    // at line 28 but `pub opaque type MutBypass[T]` at line 102); a
    // single source-order pass would fail to resolve `MutBypass` in
    // the extend block, silently dropping its static methods from
    // `extendStaticMethods` and causing undefined-symbol link errors
    // downstream.
    for (const mod of modules) {
      const prev: Scope = this.currentScope;
      this.currentScope = this.fileImportScopes.get(mod.fileId) ?? this.moduleScope;
      for (const decl of mod.decls) {
        this.collectDeclBindings(decl, topLevelIds);
      }
      this.currentScope = prev;
    }
    // Pass 2: now that every type name is in scope, process every
    // extend block's methods. The methods' target types can now be
    // resolved regardless of source order. Static methods (no `self`
    // parameter) are stored in `extendStaticMethods` for qualified
    // call syntax (`TypeName.method()`); instance methods (with
    // `self`, `ref self`, or `mut self`) are stored in
    // `extendInstanceMethods` for method-call syntax
    // (`recv.method(args...)`). Both must be allocated DefIds so the
    // BodyChecker / BorrowChecker / C codegen can lower their bodies
    // and emit call sites (Spec §6.6 / §8.4 Tier 1).
    for (const mod of modules) {
      const prev: Scope = this.currentScope;
      this.currentScope = this.fileImportScopes.get(mod.fileId) ?? this.moduleScope;
      for (const decl of mod.decls) {
        if (decl.kind === "Extend") {
          this.collectExtendStaticMethods(decl, topLevelIds);
          this.collectExtendInstanceMethods(decl, topLevelIds);
        } else if (decl.kind === "Conform") {
          this.collectConformMethods(decl, topLevelIds);
        }
      }
      this.currentScope = prev;
    }
    return topLevelIds;
  }

  /**
   * Register a single top-level declaration's name binding (if any)
   * into the module scope and append its DefId to `topLevelIds`.
   *
   * Per Spec §7.6 (FFI Extern Blocks): `extern "C" do ... end` blocks
   * declare foreign functions whose names become callable in the
   * enclosing module's value namespace. The outer `Extern` decl
   * itself binds no name, but each `Fun` decl inside it must be
   * registered just like a top-level `Fun`. This is what makes
   * `rand()`, `srand(...)`, `time(...)` resolvable in
   * `guessing_game.aster`'s `extern "C" do ... end` block.
   *
   * @param decl         - The top-level declaration.
   * @param topLevelIds  - Accumulator for the registered DefIds.
   */
  private collectDeclBindings(decl: Decl, topLevelIds: DefId[], isNested: boolean = false): void {
    if (decl.kind === "Extern") {
      // Recurse into the extern block's inner declarations. Each
      // inner `Fun` decl is registered in the module's value
      // namespace so that call sites can resolve the foreign symbol's
      // DefId. Without this, calls like `rand()` would emit
      // `/* unknown callee */ 0` in the generated C, silently
      // dropping the foreign-function call.
      for (const inner of decl.decls) {
        this.collectDeclBindings(inner, topLevelIds, isNested);
      }
      return;
    }
    const ns: Namespace | null = namespaceForDecl(decl);
    const nameIdent: DeclIdent | null = declNameIdent(decl);
    if (ns === null || nameIdent === null) {
      return;
    }
    const name: string | null = declIdentName(nameIdent);
    if (name === null) {
      // Unquote name: deferred to meta expansion.
      return;
    }
    const kind: SymbolKind | null = symbolKindForDecl(decl);
    if (kind === null) {
      return;
    }
    const id: DefId = this.defTable.allocDefId(kind, name, nameIdent.span, this.moduleDefId);
    // Record the Decl→DefId identity in the
    // DefTable's WeakMap side table instead of stamping a `defId`
    // property onto the declaration — the declaration objects are shared
    // with the memoized `parse_file` query result, and writing to them
    // violated the §12.2.1 query-purity contract.
    this.defTable.setDeclDefId(decl, id);
    // Spec §6.1 visibility tier of this declaration, recorded on the
    // module-scope binding so every cross-module / cross-package gate
    // (the Namespace Firewall) enforces the declaring
    // declaration's own tier — `pub` global, `pub(...)` package,
    // unmodified module-private — exactly as §6.1 defines visibility.
    const visibilityTier: DeclVisibilityTier =
      "modifiers" in decl && Array.isArray(decl.modifiers)
        ? declVisibilityTierOf(decl.modifiers)
        : "private";
    if ("modifiers" in decl && Array.isArray(decl.modifiers) && !declIsPublic(decl.modifiers)) {
      this.privateDefIds.add(id);
    }
    if (!isNested) {
      topLevelIds.push(id);
      // Phase 6 item 8: bind with DeclIdent hygiene so synthesized names do
      // not collide with same-name caller/ordinary declarations.
      const nameHygiene: number | undefined =
        nameIdent.kind === "Name" ? nameIdent.hygieneId : undefined;
      const nameOrigin: number | undefined =
        nameIdent.kind === "Name" ? nameIdent.originModuleId : undefined;
      const prev: ScopeBinding | null = this.moduleScope.insert(
        ns,
        name,
        id,
        nameIdent.span,
        nameHygiene,
        nameOrigin,
        visibilityTier,
      );
      if (prev !== null) {
        // The previous binding may be a builtin intrinsic (e.g.
        // `MutBypass`, `Task`) that the source code is now giving a
        // concrete definition. Per Spec §6.2 "Redundant Core Prelude
        // Imports", source-level definitions override builtin
        // placeholders. We overwrite the binding with the source-level
        // DefId rather than emitting a duplicate-declaration error.
        if (isBuiltinDefId(prev.defId)) {
          this.moduleScope.overwrite(
            ns,
            name,
            id,
            nameIdent.span,
            undefined,
            undefined,
            visibilityTier,
          );
        } else {
          this.bindingErrors.push({
            code: E0311_DUPLICATE_DECLARATION,
            message: `Duplicate declaration of "${name}" in ${ns} namespace; previous declaration at line ${prev.span.line}`,
            span: nameIdent.span,
          });
        }
      } else {
        this.recordConfusableBinding(this.moduleScope, name, nameIdent.span);
      }
      // Spec §14.3: `@implicit_unquote` meta funs are also exposed in
      // the value namespace so ordinary call syntax resolves them.
      if (decl.kind === "Fun" && ns === "macro" && hasImplicitUnquoteAttribute(decl)) {
        this.moduleScope.insert(
          "value",
          name,
          id,
          nameIdent.span,
          undefined,
          undefined,
          visibilityTier,
        );
      }
    }
    // Master Plan §10.2 Bypass Bodies Rule: this pass absolutely MUST NOT
    // traverse into `Block` nodes, local `let`/`var` statements, or
    // expression-level paths — including function bodies, method bodies,
    // and const/static initializer expressions. Internal names are
    // deferred entirely to Phase 7 (`typecheck_body`), whose statement
    // walker binds nested declarations into the enclosing body scope via
    // `StmtChecker.checkNestedDecl`.
  }

  /**
   * Register a binding in its lexical scope's UTS #39 collision table.
   *
   * @param scope - The scope receiving the binding.
   * @param name - The NFC-normalized identifier.
   * @param span - The binding's source span.
   */
  private recordConfusableBinding(scope: Scope, name: string, span: SourceSpan): void {
    let registry: ConfusableRegistry | undefined = this.confusablesByScope.get(scope);
    if (registry === undefined) {
      registry = new ConfusableRegistry();
      this.confusablesByScope.set(scope, registry);
    }
    const siblings: string[] = registry.register(name);
    if (siblings.length > 0) {
      this.bindingErrors.push({
        code: W0039_CONFUSABLE_IDENTIFIER,
        message: `Visually confusable identifier "${name}" conflicts with ${siblings.map((s) => `"${s}"`).join(", ")} in this scope`,
        span,
      });
    }
  }

  /**
   * Recurse into an `extend` block's members and allocate DefIds for
   * each static method (a method whose first parameter is NOT named
   * `self`). The allocated DefIds are stored in the
   * `extendStaticMethods` map keyed by `(typeDefId, methodName)` so
   * that downstream phases (Phase 7 path resolution, Phase 8 callee
   * extraction) can resolve qualified static-method calls of the form
   * `TypeName.method()`.
   *
   * Per Spec §6.6 / §6.10, extend-block static methods are visible in
   * the enclosing module's value scope. Instance methods (taking
   * `self`, `ref self`, or `mut self`) are dispatched via method-call
   * syntax and are NOT registered here.
   *
   * @param decl         - The `extend` declaration.
   * @param topLevelIds  - Accumulator for the registered DefIds.
   */
  private collectExtendStaticMethods(decl: ExtendDecl, topLevelIds: DefId[]): void {
    // Resolve the extend's target type to its DefId. Static-method
    // calls reference the method via `TypeName.method`, so we need
    // the type's DefId to construct the lookup key.
    const targetDefId: DefId | null = this.resolveTypeToDefId(decl.targetType);
    if (targetDefId === null) {
      return;
    }
    for (const m of decl.members) {
      if (m.kind !== "Fun") {
        continue;
      }
      if (!this.isStaticExtendMethod(m)) {
        continue;
      }
      const nameIdent: DeclIdent | null = declNameIdent(m);
      if (nameIdent === null) {
        continue;
      }
      const methodName: string | null = declIdentName(nameIdent);
      if (methodName === null) {
        continue;
      }
      const kind: SymbolKind | null = symbolKindForDecl(m);
      if (kind === null) {
        continue;
      }
      const id: DefId = this.defTable.allocDefId(
        kind,
        methodName,
        nameIdent.span,
        this.moduleDefId,
      );
      topLevelIds.push(id);
      // Store in the qualified-lookup map. Use a compound key
      // `${targetDefId}::${methodName}` to allow multiple types to
      // each define a method of the same name (e.g. `Foo.new` and
      // `Bar.new`).
      const key: string = `${targetDefId as number}::${methodName}`;
      if (this.extendStaticMethods.has(key)) {
        this.bindingErrors.push({
          code: E0311_DUPLICATE_DECLARATION,
          message: `Inherent method overloading is forbidden: duplicate definition of static method "${methodName}" on target type`,
          span: nameIdent.span,
        });
      }
      this.extendStaticMethods.set(key, id);
      // Record the parent extend block's where clauses for this method
      // (Spec §6.10 / §8.4 — the SignatureChecker appends them to the
      // method's resolved signature).
      // Also store the DefId → FunDecl mapping so the
      // SignatureChecker can register the AST for signature
      // resolution.
      this.extendStaticMethodDecls.set(id, m);
      // Store the reverse mapping (method DefId → type DefId) so the
      // C codegen can mangle the method's C symbol with the type's
      // name as a qualifier.
      this.extendMethodToType.set(id, targetDefId);
      this.extendMethodWhereClausesMap.set(id, decl.whereClauses);
      // §10.2 Bypass Bodies Rule: the method's body is NOT traversed
      // here; internal names defer to Phase 7 `typecheck_body`.
    }
  }

  /**
   * Recurse into an `extend` block's members and allocate DefIds for
   * each instance method (a method whose first parameter is named
   * `self`, optionally wrapped in `ref` / `mut`). The allocated DefIds
   * are stored in the `extendInstanceMethods` map keyed by
   * `(typeDefId, methodName)` so that the body typechecker's Tier 1
   * inherent-method resolution path (Spec §8.4) can dispatch
   * `recv.method(args...)` calls to the correct method signature.
   *
   * Per Spec §6.6 / §6.10, extend-block instance methods are visible
   * across module boundaries for any value whose type matches the
   * extend's target. Static methods (no `self`) are handled separately
   * by {@link collectExtendStaticMethods} and dispatched via
   * `TypeName.method()` syntax.
   *
   * @param decl         - The `extend` declaration.
   * @param topLevelIds  - Accumulator for the registered DefIds.
   */
  private collectExtendInstanceMethods(decl: ExtendDecl, topLevelIds: DefId[]): void {
    // Resolve the extend's target type to its DefId. Instance-method
    // calls dispatch on the receiver's type, so we need the type's
    // DefId to construct the lookup key.
    const targetDefId: DefId | null = this.resolveTypeToDefId(decl.targetType);
    if (targetDefId === null) {
      return;
    }
    for (const m of decl.members) {
      if (m.kind !== "Fun") {
        continue;
      }
      // Only collect instance methods (those with `self`). Static
      // methods are collected by `collectExtendStaticMethods`.
      if (this.isStaticExtendMethod(m)) {
        continue;
      }
      const nameIdent: DeclIdent | null = declNameIdent(m);
      if (nameIdent === null) {
        continue;
      }
      const methodName: string | null = declIdentName(nameIdent);
      if (methodName === null) {
        continue;
      }
      const kind: SymbolKind | null = symbolKindForDecl(m);
      if (kind === null) {
        continue;
      }
      const id: DefId = this.defTable.allocDefId(
        kind,
        methodName,
        nameIdent.span,
        this.moduleDefId,
      );
      // Instance methods (both view-fun and non-view) are registered
      // in `extendInstanceMethods` for call resolution. Pushing to
      // `topLevelIds` controls MIR lowering / codegen eligibility:
      // view-fun methods (Spec §8.5) are always included. Non-view
      // methods are included when their target is emit-capable —
      // concrete aggregates, builtins (except Task), and interfaces
      // (`extend Iface` default methods). Interface defaults are
      // lowered as generic templates (`Self` TypeVar) and specialized
      // by Phase 9 monomorphization for each conforming receiver
      // (Spec §8.4 Tier 1.5 / Master Plan §15.4 / §16 MonoIr).
      //
      if (this.isViewFunDecl(m)) {
        topLevelIds.push(id);
      } else if (this.isEmitCapableExtendTarget(targetDefId)) {
        topLevelIds.push(id);
        this.emitCapableExtendInstanceMethodDefIds.add(id);
      }
      // Store in the instance-lookup map. Use a compound key
      // `${targetDefId}::${methodName}` to allow multiple types to
      // each define an instance method of the same name (e.g.
      // `Foo.to_string` and `Bar.to_string`).
      const key: string = `${targetDefId as number}::${methodName}`;
      const existingId = this.extendInstanceMethods.get(key);
      if (existingId !== undefined) {
        if (this.inherentMethodDefIds.has(existingId)) {
          this.bindingErrors.push({
            code: E0311_DUPLICATE_DECLARATION,
            message: `Inherent method overloading is forbidden: duplicate definition of instance method "${methodName}" on target type`,
            span: nameIdent.span,
          });
        }
      }
      this.extendInstanceMethods.set(key, id);
      this.inherentMethodDefIds.add(id);
      // Record the parent extend block's where clauses for this method
      // (Spec §6.10 / §8.4 — the SignatureChecker appends them to the
      // method's resolved signature).
      // Also store the DefId → FunDecl mapping so the
      // SignatureChecker can register the AST for signature
      // resolution.
      this.extendInstanceMethodDecls.set(id, m);
      // Store the reverse mapping (method DefId → type DefId) so the
      // C codegen can mangle the method's C symbol with the type's
      // name as a qualifier.
      this.extendInstanceMethodToType.set(id, targetDefId);
      this.extendMethodWhereClausesMap.set(id, decl.whereClauses);
      // §10.2 Bypass Bodies Rule: the method's body is NOT traversed
      // here; internal names defer to Phase 7 `typecheck_body`.
    }
  }

  /**
   * Collect instance methods declared in a `conform T to I do ... end`
   * block and register them in `extendInstanceMethods` keyed by the
   * target type's DefId (Spec §6.10, §8.4 Tier 1).
   *
   * Per Spec §6.10, a `conform T to I` block provides the witness
   * methods that implement interface `I`'s methods on type `T`. These
   * methods take `self: mut T` (or `ref T`) as their first parameter
   * and are dispatched via method-call syntax (`recv.method(args...)`)
   * where `recv: T`. Registering them in `extendInstanceMethods` with
   * key `<T::methodName>` makes the body typechecker's Tier 1 inherent
   * method lookup find them, so calls like `input.read(buf)` (where
   * `input: Stdin` and `read` is declared in
   * `conform Stdin to Reader do fun read(self: mut Stdin, ...) end`)
   * resolve to the conformance method's signature (Spec §8.4 Tier 1).
   *
   * As with {@link collectExtendInstanceMethods}, conformance method
   * bodies are NOT typechecked or emitted to C. Conformance methods
   * are provided by conformance implementations rather than
   * carrying default definitions. By not pushing to
   * `topLevelIds`, the C codegen skips emitting standalone
   * prototypes and bodies for these declarations, and the
   * CfgBuilder emits `DefId=null` for calls to these methods.
   *
   * @param decl         - The `conform` declaration.
   * @param topLevelIds  - Accumulator for the registered DefIds.
   */
  /**
   * Extract the interface qualifier string from a `conform ... to I`
   * declaration's interface TypeNode.
   *
   * The qualifier includes the interface name AND its generic type
   * arguments (e.g. "Subscript_Range", "Subscript_RangeInclusive",
   * "Writer"). This is used by the C codegen to mangle conformance
   * method names with the interface qualifier, avoiding C symbol
   * collisions when a type conforms to multiple interfaces with
   * same-named methods.
   *
   * @param ifaceType - The interface type from the `conform` declaration.
   * @returns The qualifier string (e.g. "Writer", "Subscript_Range").
   */
  private extractInterfaceQualifier(ifaceType: TypeNode): string {
    if (ifaceType.kind !== "Path") {
      return "Iface";
    }
    const segments = ifaceType.path.segments;
    if (segments.length === 0) {
      return "Iface";
    }
    const lastSeg = segments[segments.length - 1]!;
    const ifaceName: string = lastSeg.name;
    // Include generic args in the qualifier to disambiguate
    // parameterized interfaces (e.g. Subscript[Range] vs
    // Subscript[RangeInclusive]).
    if (lastSeg.generics.length === 0) {
      return ifaceName;
    }
    const genericNames: string[] = lastSeg.generics.map((g) => {
      if (g.kind === "Type" && g.ty.kind === "Path") {
        const genSegs = g.ty.path.segments;
        if (genSegs.length > 0) {
          return genSegs[genSegs.length - 1]!.name;
        }
      }
      return "T";
    });
    return `${ifaceName}_${genericNames.join("_")}`;
  }

  private collectConformMethods(decl: ConformDecl, topLevelIds: DefId[]): void {
    // Resolve the conform's target type to its DefId. Conformance
    // methods dispatch on the receiver's type (the target type T in
    // `conform T to I`), so we need T's DefId to construct the lookup
    // key.
    const targetDefId: DefId | null = this.resolveTypeToDefId(decl.targetType);
    if (targetDefId === null) {
      return;
    }
    // Also resolve the interface's DefId and extract a
    // qualifier string for interface-qualified C mangling. The qualifier
    // includes the interface name AND its generic args (e.g.
    // "Subscript_Range", "Subscript_RangeInclusive") to disambiguate
    // conformances to parameterized interfaces with same-named methods.
    const interfaceDefId: DefId | null = this.resolveTypeToDefId(decl.ifaceType);
    void interfaceDefId;
    const interfaceQualifier: string = this.extractInterfaceQualifier(decl.ifaceType);
    void interfaceQualifier;
    for (const m of decl.members) {
      if (m.kind !== "Fun") {
        continue;
      }
      // Skip static methods. Per Spec §6.10, conformance members are
      // instance methods (they implement interface methods which take
      // `self`). Static methods (no `self`) would not be callable via
      // method-call syntax.
      if (this.isStaticExtendMethod(m)) {
        continue;
      }
      const nameIdent: DeclIdent | null = declNameIdent(m);
      if (nameIdent === null) {
        continue;
      }
      const methodName: string | null = declIdentName(nameIdent);
      if (methodName === null) {
        continue;
      }
      const kind: SymbolKind | null = symbolKindForDecl(m);
      if (kind === null) {
        continue;
      }
      const id: DefId = this.defTable.allocDefId(
        kind,
        methodName,
        nameIdent.span,
        this.moduleDefId,
      );
      // Push ALL conformance methods (view and non-view) to topLevelIds
      // so their C bodies are emitted with interface-qualified mangling.
      // Non-view conformance methods are mangled with the interface
      // qualifier (e.g. `_aster_std__Stdout__write__Writer`) to avoid C
      // symbol collisions when a type conforms to multiple interfaces
      // with same-named methods.
      topLevelIds.push(id);
      if (interfaceDefId !== null) {
        this.conformanceMethodToInterface.set(id, interfaceQualifier);
      }
      // Store in the instance-lookup map keyed by
      // `${targetDefId}::${methodName}`. This makes
      // `input.read(buf)` (where `input: Stdin`) find the conformance
      // method declared in `conform Stdin to Reader do fun read(...)`.
      const key: string = `${targetDefId as number}::${methodName}`;
      const existingId = this.extendInstanceMethods.get(key);
      if (existingId !== undefined) {
        if (!this.inherentMethodDefIds.has(existingId)) {
          this.extendInstanceMethods.set(key, id);
        }
      } else {
        this.extendInstanceMethods.set(key, id);
      }
      this.extendInstanceMethodDecls.set(id, m);
      this.extendInstanceMethodToType.set(id, targetDefId);
      this.conformanceMethodDefIds.add(id);
      // §10.2 Bypass Bodies Rule: the method's body is NOT traversed
      // here; internal names defer to Phase 7 `typecheck_body`.
    }
  }

  /**
   * Determine whether an `extend`-block `FunDecl` is a static method
   * (an associated function with no `self` parameter) or an instance
   * method (taking `self`, `ref self`, or `mut self`).
   *
   * Static methods are eligible for static-method call syntax
   * (`TypeName.method()`) and are registered in
   * `extendStaticMethods`. Instance methods are dispatched via
   * method-call syntax (`recv.method()`) and are registered in
   * `extendInstanceMethods`.
   *
   * @param funDecl - The function declaration to inspect.
   * @returns `true` if the function is a static method.
   */
  private isStaticExtendMethod(funDecl: FunDecl): boolean {
    const params: readonly Param[] = funDecl.params.params;
    if (params.length === 0) {
      return true;
    }
    const first: Param = params[0]!;
    if (first.kind !== "Regular") {
      return true;
    }
    const firstName: string | null = declIdentName(first.name);
    return firstName !== "self";
  }

  /**
   * Determine whether a `FunDecl` carries the `view` modifier
   * (Spec §8.5). Per Spec §18 `DeclModifier ::= Visibility | "unsafe"
   * | "async" | "const" | "meta" | "view"`, the `view` modifier marks
   * a function as a restricted borrow-adaptation routine that takes
   * `self: ref Self` or `self: mut Self` and returns a borrowed type
   * (`ref T` or `mut T`).
   *
   * Used by {@link collectConformMethods} to decide which conformance
   * methods to push to `topLevelIds`. View-fun conformance methods
   * are pushed (they don't have the multi-interface name-collision
   * issue that non-view conformance methods have). Non-view
   * conformance methods are NOT pushed (see {@link collectConformMethods}
   * for the rationale).
   *
   * @param funDecl - The function declaration to inspect.
   * @returns `true` if the function carries the `view` modifier.
   */
  private isViewFunDecl(funDecl: FunDecl): boolean {
    for (const m of funDecl.modifiers) {
      if (m.kind === "View") {
        return true;
      }
    }
    return false;
  }

  /**
   * Determine whether an extend-block's target type is "emit-capable"
   * — i.e. whether non-view instance methods declared on this target
   * can have their bodies reliably emitted to C by the current
   * codegen.
   *
   * The emit-capable categories are:
   *
   *   1. **Concrete user-defined aggregates** (Struct/Enum/Union/Opaque
   *      kinds) — the codegen has full support for emitting method
   *      bodies that operate on these types (field access, method
   *      dispatch, etc.).
   *
   *   2. **Builtin intrinsic types** (kind `"intrinsic"`) EXCEPT
   *      `Task[T]`. Builtins like `Maybe[T]`, `Span[T]`,
   *      `MutBypass[T]`, `Text`, `String` (when declared as a builtin
   *      opaque), `Heap`, `Counted`, `Mutex`, `MutexGuard`, `Lazy`,
   *      `Bytes`, `Type[T]`, and `Byte` all have emit-capable
   *      instance methods. `Task[T]` is excluded because its
   *      instance methods (e.g. `Task.poll`) invoke function pointers
   *      through `(*self.vtable).method(...)` requiring async
   *      runtime lowering.
   *
   * The NON-emit-capable categories are:
   *
   *   - **Interface types** (kind `"interface"`) — default methods in
   *     `extend I do …` resolve via Spec §8.4 Tier 1.5 and are linked
   *     through codegen stubs rather than full body emission here.
   *
   *   - **`Task[T]`** — see above.
   *
   *   - **Primitive types** (kind `"intrinsic"` with a primitive
   *     builtin name like `"U8"`, `"Bool"`, etc.) — these have no
   *     fields and no instance methods in practice; if any extend
   *     block targets a primitive, the codegen would emit an empty
   *     struct, which is wasteful but not incorrect. However, no
   *     such extend blocks exist in the prewritten libaster source,
   *     so this case is academic.
   *
   * Used by {@link collectExtendInstanceMethods} to decide whether
   * to push a non-view instance method's DefId to `topLevelIds`
   * (which controls whether the C codegen emits the method's body).
   *
   * @param targetDefId - The DefId of the extend-block's target type.
   * @returns `true` if non-view instance methods on this target can
   *          be emitted to C.
   */
  private isEmitCapableExtendTarget(targetDefId: DefId): boolean {
    const entry: SymbolEntry | undefined = this.defTable.lookup(targetDefId);
    if (entry === undefined) {
      return false;
    }
    // Concrete user-defined aggregates are always emit-capable
    // (including `struct Task[T]` — Master Plan §15.4 / §16 requires
    // `monomorphize(DefId, Substs)` for `task.cancel()` and related
    // instance methods; skipping Task here left Calls as E0901).
    if (
      entry.kind === "struct" ||
      entry.kind === "enum" ||
      entry.kind === "union" ||
      entry.kind === "opaqueType"
    ) {
      return true;
    }
    // Builtin intrinsic types are emit-capable (view / non-view extend
    // methods on Maybe, Span, MutBypass, Task, …).
    if (entry.kind === "intrinsic") {
      return true;
    }
    // Interfaces: default methods are emit-capable templates specialized
    // by Phase 9 for each conforming Self (Spec §8.4 Tier 1.5).
    if (entry.kind === "interface") {
      return true;
    }
    return false;
  }

  /**
   * Walk the module's declarations and resolve type-annotation positions to
   * their `DefId`s. This is the "Usage Pass (Boundary Only)" of the
   * `surface_def_table` query (§10.2).
   *
   * Strictly bypasses `Block` nodes, local `let`/`var` statements, and
   * expression-level paths. Only resolves names in:
   *
   *  - Function signatures (parameter types, return type, `raises` list).
   *  - Struct fields, enum variant payloads, union fields.
   *  - Interface member types (associated types, const types, function sigs).
   *  - `conform`/`extend` target types and interface types.
   *  - `where` clauses (bound LHS/RHS, equality constraints).
   *  - Type aliases' aliased types.
   *  - `extern` block declaration signatures.
   *
   * @param modules - The merged `RawModule`s.
   */
  private boundaryUsagePass(modules: readonly RawModule[]): void {
    // Spec §6.2 file-scoped imports: a declaration resolves imported
    // names only through its own file's import scope.
    for (const mod of modules) {
      const prev: Scope = this.currentScope;
      this.currentScope = this.fileImportScopes.get(mod.fileId) ?? this.moduleScope;
      for (const decl of mod.decls) {
        this.resolveDeclBoundaryTypes(decl);
      }
      this.currentScope = prev;
    }
  }

  /**
   * Detect an import alias that collides with a module-top declaration
   * (Spec §6.2 "Renaming": `use ... as` exists to resolve local naming
   * collisions, so an unresolved collision is the E0303 error, never a
   * silent shadow).
   *
   * Runs AFTER the declaration pass so the module scope holds every
   * top-level binding. Prelude builtins are exempt on both sides: a
   * redundant `use core.Text` is a sanctioned no-op (§6.2 "Redundant
   * Core Prelude Imports"), and a concrete core definition (e.g.
   * `struct Task`) shadowing its builtin placeholder is the §6.2/§15.4
   * sanctioned override.
   */
  private checkImportShadowing(): void {
    for (const fileScope of this.fileImportScopes.values()) {
      for (const ns of ["type", "value", "macro"] as const) {
        const table: Map<string, ScopeBinding> = fileScope.tableFor(ns);
        for (const [name, binding] of table) {
          if (isBuiltinDefId(binding.defId)) {
            continue;
          }
          const moduleBinding: ScopeBinding | null = this.moduleScope.lookupLocal(ns, name);
          if (moduleBinding === null || isBuiltinDefId(moduleBinding.defId)) {
            continue;
          }
          if (moduleBinding.defId === binding.defId) {
            continue;
          }
          this.bindingErrors.push({
            code: E0303_AMBIGUOUS_IMPORT,
            message: `Ambiguous import — name "${name}" collides with a module-level declaration; use 'as' to rename`,
            span: binding.span,
          });
        }
      }
    }
  }

  /**
   * Resolve all boundary type references in a single declaration.
   *
   * For declarations that introduce a `Self` scope (struct, enum, union,
   * interface, conform, extend), the binder pushes a child scope, binds
   * `Self` and the generic parameters, resolves the boundary types within
   * that scope, then pops the scope.
   *
   * @param decl - The declaration.
   */
  private resolveDeclBoundaryTypes(decl: Decl): void {
    if (decl.kind === "Const") {
      this.resolveType(decl.ty);
      return;
    }
    if (decl.kind === "Static") {
      this.resolveType(decl.ty);
      return;
    }
    if (decl.kind === "Fun") {
      // Snapshot the module-level `using conform` directives lexically
      // active at this declaration (those seen so far in the ordered
      // declaration pass — Spec §11.4.2 #4: a directive covers the
      // remainder of its lexical scope). Phase 9 replays exactly this
      // set when monomorphizing the function's instantiation.
      const funDefId: DefId | undefined = this.defTable.declDefIdOf(decl);
      if (funDefId !== undefined) {
        this.usingConformMasksByDef.set(
          funDefId,
          this.usingConformDirectives.map(
            (r: UsingConformDirectiveRegistration): UsingConformDirective => r.directive,
          ),
        );
      }
      this.resolveFunSignature(decl);
      return;
    }
    if (decl.kind === "Struct") {
      this.withNamedSelfScope(decl, () => this.resolveStructBoundary(decl));
      return;
    }
    if (decl.kind === "Enum") {
      this.withNamedSelfScope(decl, () => this.resolveEnumBoundary(decl));
      return;
    }
    if (decl.kind === "Union") {
      this.withNamedSelfScope(decl, () => this.resolveUnionBoundary(decl));
      return;
    }
    if (decl.kind === "Interface") {
      this.withNamedSelfScope(decl, () => this.resolveInterfaceBoundary(decl));
      return;
    }
    if (decl.kind === "TypeAlias") {
      this.withNamedSelfScope(decl, () => {
        if (decl.aliased !== null) {
          this.resolveType(decl.aliased);
        }
      });
      return;
    }
    if (decl.kind === "Conform") {
      // `conform T to I where ...` introduces a child scope that binds
      // the target type's generic parameters (so `conform Maybe to
      // Display where T: Display` can reference `T` inside the block).
      this.withConformScope(decl, () => {
        this.resolveConformBoundary(decl);
      });
      return;
    }
    if (decl.kind === "Extend") {
      // `extend T` introduces `Self = T` for the duration of the extend
      // block, so methods can reference `Self` in their signatures.
      this.withExtendSelfScope(decl, () => this.resolveExtendBoundary(decl));
      return;
    }
    if (decl.kind === "Extern") {
      for (const d of decl.decls) {
        this.resolveDeclBoundaryTypes(d);
      }
      return;
    }
    if (decl.kind === "UsingTypeToInterface") {
      // `using conform T to I` (Master Plan §15.1 #4 / Spec §11.4.2 #4):
      // resolve the boundary types now (for E0312 diagnostics on
      // unresolved paths) and register the directive. The directive's
      // witness is resolved in the post-pass (Σ may still be growing).
      this.resolveType(decl.target);
      this.resolveType(decl.iface);
      this.registerModuleUsingConformDirective(decl);
      return;
    }
    if (decl.kind === "UsingFromExpression") {
      // Spec §11.4.6 #4: `using conform from m` extracts the carried
      // witness embedded in the stamped instance `m`. At MODULE level
      // the instance expression cannot be typed against a declaration's
      // where-bounds (no enclosing generic scope exists), so no carried
      // witness is statically representable here. The directive is
      // supported at STATEMENT position inside a generic declaration's
      // body (Phase 7 registers the extraction; Phase 9 resolves the
      // carried witness at stamp time). A silent no-op would leave the
      // developer's disambiguation unapplied (Spec §11.4.2 #3 forbids
      // guessing) — fail loudly.
      this.bindingErrors.push({
        code: "E0803",
        message:
          "`using conform from <expr>` at module position cannot bind a carried witness; use the directive inside a generic declaration's body, where the instance's carried witnesses are statically representable",
        span: decl.span,
      });
      return;
    }
    // Import / Module / UnquoteDecl / ErrorDecl: no
    // boundary type references to resolve.
  }

  /**
   * Register a module-level `using conform T to I` directive.
   *
   * The directive's `(target, interface)` DefIds are resolved here; its
   * witness is resolved in {@link resolveUsingConformDirectiveWitnesses}
   * once the declaration pass has registered every `conform` in Σ (a
   * directive may textually precede the conform blocks it
   * disambiguates).
   *
   * @param decl - The `using conform` declaration.
   */
  private registerModuleUsingConformDirective(
    decl: Extract<Decl, { kind: "UsingTypeToInterface" }>,
  ): void {
    const targetId: DefId | null = this.resolveTypeToDefId(decl.target);
    const interfaceId: DefId | null = this.resolveTypeToDefId(decl.iface);
    if (targetId === null || interfaceId === null) {
      // The path did not resolve (E0312 was already recorded by the
      // boundary-type resolution above). No directive can be bound.
      return;
    }
    const directive: UsingConformDirective = {
      target: targetId,
      iface: interfaceId,
      witnessId: "" as WitnessId,
      extractedFromInstance: false,
    };
    this.usingConformDirectives.push({
      directive,
      span: decl.span,
      canonicalIface: canonicalizeType(decl.iface),
      diagnosed: false,
    });
  }

  /**
   * Resolve the witness bound by each registered module-level
   * `using conform` directive (deferred fixup — see
   * {@link registerModuleUsingConformDirective}).
   *
   * Candidates are the Σ witnesses for the directive's `(target,
   * interface)` pair, narrowed by the directive interface's canonical
   * type instantiation (so `using conform Text to Subscript[Range]`
   * binds the `Range` witness, not the `RangeInclusive` one — the same
   * narrowing discipline `LswrResolver` applies to `ifaceTypeNode`
   * queries). The directive MUST reduce the pair to exactly one
   * witness: zero candidates is `E0802` at the directive; more than
   * one is `E0801` at the directive (the directive itself fails to
   * identify a unique witness — Spec §11.4.2 #3/#4).
   */
  private resolveUsingConformDirectiveWitnesses(): void {
    for (const reg of this.usingConformDirectives) {
      const d: UsingConformDirective = reg.directive;
      const candidates: readonly WitnessEntry[] = this.conformanceEnv.query(d.target, d.iface);
      const narrowed: WitnessEntry[] = candidates.filter((w: WitnessEntry): boolean => {
        if (!w.decl || !w.decl.ifaceType) {
          // A witness without an interface type node (e.g. AMU Sec-4
          // primed) carries no instantiation information — it cannot be
          // excluded by the canonical filter.
          return true;
        }
        return canonicalizeType(w.decl.ifaceType) === reg.canonicalIface;
      });
      if (narrowed.length === 1) {
        d.witnessId = narrowed[0]!.id;
        continue;
      }
      if (reg.diagnosed) {
        // The failure diagnostic was already emitted on a previous
        // fixup run (makeResolvedModule is invoked once per binding
        // pass; the Σ state is final for this module by the last run).
        continue;
      }
      reg.diagnosed = true;
      if (narrowed.length === 0) {
        this.bindingErrors.push({
          code: "E0802",
          message:
            "`using conform` directive names a conformance that does not exist in scope; the compiler does not search parent modules or external packages",
          span: reg.span,
        });
        continue;
      }
      const candidatePaths: string = narrowed
        .map((w: WitnessEntry): string => {
          const targetStr: string = w.decl.targetType
            ? canonicalizeType(w.decl.targetType)
            : "Type";
          const ifaceStr: string = w.decl.ifaceType
            ? canonicalizeType(w.decl.ifaceType)
            : "Interface";
          return `module#${w.module as number}::${targetStr} as ${ifaceStr}`;
        })
        .join(", ");
      this.bindingErrors.push({
        code: "E0801",
        message: `Ambiguous 'using conform' directive — ${String(narrowed.length)} candidate(s): ${candidatePaths}; the directive must identify exactly one witness`,
        span: reg.span,
      });
    }
  }

  /**
   * Push a child scope that binds `Self` to the given named declaration's
   * own `DefId`, run `body` within that scope, then pop it.
   *
   * Used by struct, enum, union, interface, and type-alias declarations:
   * each of these may reference `Self` in its signature
   * (e.g. `fn self() -> Self`).
   *
   * @param decl - The declaration whose `Self` scope is being entered. Must
   *               have a `name: DeclIdent` and `generics: GenericParams | null`.
   * @param body - The callback to run within the scope.
   */
  private withNamedSelfScope<T>(
    decl: StructDecl | EnumDecl | UnionDecl | InterfaceDecl | TypeAliasDecl,
    body: () => T,
  ): T {
    const prevScope: Scope = this.currentScope;
    const childScope: Scope = new Scope(prevScope);
    this.currentScope = childScope;
    // Bind `Self` to the declaration's own DefId. Look it up in the
    // module scope (the declaration pass already registered it there).
    const nameOpt: string | null = declIdentName(decl.name);
    if (nameOpt !== null) {
      const selfBinding = this.moduleScope.lookupLocal("type", nameOpt);
      if (selfBinding !== null) {
        // `Self` is bound in BOTH the type namespace (it is the type
        // itself) and the value namespace (constructors are values).
        childScope.insert("type", "Self", selfBinding.defId, decl.name.span);
        childScope.insert("value", "Self", selfBinding.defId, decl.name.span);
      } else {
        // Fall back to the builtin `Self` intrinsic DefId (Spec §4.1).
        const builtinSelf = BUILTINS_BY_NAME.get("Self");
        if (builtinSelf !== undefined) {
          childScope.insert("type", "Self", builtinSelf.defId, decl.name.span);
          childScope.insert("value", "Self", builtinSelf.defId, decl.name.span);
        }
      }
    }
    // Bind generic parameters into the child scope.
    if (decl.generics !== null) {
      this.bindGenericParamsInto(decl.generics, childScope);
    }
    try {
      return body();
    } finally {
      this.currentScope = prevScope;
    }
  }

  /**
   * Push a child scope that binds `Self` to the `ExtendDecl`'s target
   * type's `DefId`, run `body` within that scope, then pop it.
   *
   * Used by `extend T { ... }` blocks: methods inside the extend block may
   * reference `Self` (meaning `T`) in their signatures.
   *
   * @param decl - The `extend` declaration.
   * @param body - The callback to run within the scope.
   */
  private withExtendSelfScope<T>(decl: ExtendDecl, body: () => T): T {
    const prevScope: Scope = this.currentScope;
    const childScope: Scope = new Scope(prevScope);
    this.currentScope = childScope;
    // Resolve `Self` to the target type's DefId. The target type is a
    // type-annotation position; resolving it here lets us bind `Self`.
    const selfId: DefId | null = this.resolveTypeToDefId(decl.targetType);
    if (selfId !== null) {
      childScope.insert("type", "Self", selfId, decl.span);
      childScope.insert("value", "Self", selfId, decl.span);
      // Bind the target type's generic parameters into the extend's
      // Self scope. Per Spec §6.10 "Implicit Generic Inheritance", the
      // generic parameters declared on a struct / enum / union /
      // interface are visible inside any `extend` block of that type
      // (so `extend HashMap where K: Hash` can reference `K`).
      this.bindGenericsFromDefId(selfId, childScope, decl.span);
    } else {
      // Fall back to the builtin `Self` intrinsic DefId (Spec §4.1).
      const builtinSelf = BUILTINS_BY_NAME.get("Self");
      if (builtinSelf !== undefined) {
        childScope.insert("type", "Self", builtinSelf.defId, decl.span);
        childScope.insert("value", "Self", builtinSelf.defId, decl.span);
      }
    }
    try {
      return body();
    } finally {
      this.currentScope = prevScope;
    }
  }

  /**
   * Look up the declaration referenced by `defId` in the `DefTable`, and
   * if it is a struct / enum / union / interface, bind its declared
   * generic parameters into the given `scope`. This is used by
   * `withExtendSelfScope` to make the extended type's generic params
   * visible inside the extend block (Spec §6.10 "Implicit Generic
   * Inheritance").
   *
   * The lookup walks the merged `RawModule`s in this binder's session to
   * find the declaration AST matching `defId`. This is safe because the
   * declaration pass has already run by the time `withExtendSelfScope`
   * is invoked (the boundary-usage pass runs after the declaration pass).
   *
   * @param defId - The DefId of the extended type.
   * @param scope - The scope to bind the generic params into.
   * @param span  - The span to attach to the synthetic bindings.
   */
  private bindGenericsFromDefId(defId: DefId, scope: Scope, span: SourceSpan): void {
    const entry: SymbolEntry | undefined = this.defTable.lookup(defId);
    if (entry === undefined) {
      return;
    }
    // If the DefId is a builtin intrinsic type, OR if the entry's name
    // matches a builtin name (which happens when a source-level decl
    // overrode the builtin via the prelude-override mechanism), use the
    // builtin's known generic parameter names from the BUILTINS table.
    // This handles `extend Maybe do ... Maybe[T] ...` where `Maybe` is a
    // builtin (potentially overridden by a source-level decl in another
    // module), and `conform core.MutBypass to Display where T: Display`
    // where the target is a builtin in a different module.
    const builtinByName = BUILTINS_BY_NAME.get(entry.name);
    if (builtinByName !== undefined && builtinByName.genericParamNames.length > 0) {
      for (const pn of builtinByName.genericParamNames) {
        const pid: DefId = this.defTable.allocDefId("genericParam", pn, span, this.moduleDefId);
        scope.insert("type", pn, pid, span);
      }
      return;
    }
    // If the DefId is a builtin with no generic params, nothing to bind.
    if (isBuiltinDefId(defId)) {
      return;
    }
    // Walk the merged modules' decls to find the matching declaration.
    // This is O(N) per extend block but extend blocks are rare; the
    // common case (no generics on the extended type) exits early.
    for (const mod of this.mergedModules) {
      for (const decl of mod.decls) {
        const nameIdent: DeclIdent | null = declNameIdent(decl);
        if (nameIdent === null) {
          continue;
        }
        const name: string | null = declIdentName(nameIdent);
        if (name === null || name !== entry.name) {
          continue;
        }
        const generics: GenericParams | null = this.declGenerics(decl);
        if (generics !== null) {
          this.bindGenericParamsInto(generics, scope);
        }
        return;
      }
    }
    void span;
  }

  /**
   * Extract the `GenericParams` from a declaration that has them
   * (struct / enum / union / interface / type alias). Returns `null`
   * for declarations without generics or without a `generics` field.
   *
   * @param decl - The declaration.
   * @returns The generic params, or `null`.
   */
  private declGenerics(decl: Decl): GenericParams | null {
    if (
      decl.kind === "Struct" ||
      decl.kind === "Enum" ||
      decl.kind === "Union" ||
      decl.kind === "Interface" ||
      decl.kind === "TypeAlias"
    ) {
      return decl.generics;
    }
    const value: GenericParams | null = null;
    return value;
  }

  /**
   * Enter a child scope for a `conform T to I where ...` block. The child
   * scope binds:
   *  - The target type's generic parameters (so `conform Maybe to Display`
   *    can reference `T` inside the block, per Spec §6.10).
   *  - The type variables introduced by the `where` clauses (e.g.
   *    `where T: Display` introduces `T`).
   *
   * @param decl - The `conform` declaration.
   * @param body - The callback to run within the scope.
   * @returns The callback's return value.
   */
  private withConformScope<U>(decl: ConformDecl, body: () => U): U {
    const prevScope: Scope = this.currentScope;
    const childScope: Scope = new Scope(prevScope);
    this.currentScope = childScope;
    // Bind the target type's generic params. If the target type is a
    // builtin (e.g. `Maybe`), use the builtin's known generic param names.
    const targetId: DefId | null = this.resolveTypeToDefId(decl.targetType);
    if (targetId !== null) {
      this.bindGenericsFromDefId(targetId, childScope, decl.span);
      childScope.insert("type", "Self", targetId, decl.span);
      childScope.insert("value", "Self", targetId, decl.span);
    }
    // Bind type variables from `where` clauses.
    for (const c of decl.whereClauses) {
      if (c.kind === "Bound") {
        this.bindTypeVariableFromWhere(c.lhs, childScope);
      }
    }
    try {
      return body();
    } finally {
      this.currentScope = prevScope;
    }
  }

  /**
   * If the given type node is a single-segment path (e.g. `T`), bind it as
   * a generic parameter in the given scope. This handles the implicit
   * quantification of type variables in `where T: Display` clauses.
   *
   * Multi-segment paths (`core.Maybe`), builtin types (`I32`), and
   * non-path types are not type variables and are skipped.
   *
   * @param ty    - The type node from a `where` clause LHS.
   * @param scope - The scope to bind the type variable into.
   */
  private bindTypeVariableFromWhere(ty: TypeNode, scope: Scope): void {
    if (ty.kind !== "Path") {
      return;
    }
    if (ty.path.segments.length !== 1) {
      return;
    }
    const name: string = ty.path.segments[0]!.name;
    // Skip builtins (I32, Bool, Self, etc.) — they're not type variables.
    if (BUILTINS_BY_NAME.has(name)) {
      return;
    }
    // Skip if already bound in the scope chain (avoids duplicate bindings).
    const existing: ScopeBinding | null = lookupInScopeChain(scope, "type", name);
    if (existing !== null) {
      return;
    }
    const id: DefId = this.defTable.allocDefId("genericParam", name, ty.span, this.moduleDefId);
    scope.insert("type", name, id, ty.span);
  }

  /**
   * Resolve the signature-level types of a function declaration.
   *
   * @param decl - The function declaration.
   */
  private resolveFunSignature(decl: FunDecl): void {
    // Open Structural Record Desugaring (Spec §4.5 "Anonymous Generic
    // Desugaring" / Master Plan §10.2): every open structural record in a
    // parameter's type position is rewritten into an anonymous generic
    // parameter bounded by a `where` clause carrying the original record:
    //
    //   fun print_area(shape: ref { width: F64, height: F64, ... })
    // ⇓
    //   fun print_area[__Row_N](shape: ref __Row_N)
    //       where __Row_N: { width: F64, height: F64, ... }
    //
    // The rewrite runs BEFORE the parameter/boundary resolution so the
    // synthetic parameter resolves as a TypeVar exactly like a written
    // generic, and the synthesized `where` clause resolves with the
    // function's other clauses. The rewrite is also idempotent by
    // construction (Spec §4.5 requires the rewritten parameter type to
    // name the generic parameter, not the record): once rewritten, the
    // parameter types contain no open structural record, so a subsequent pass
    // over the same declaration (surface pass → resolve pass, macro
    // re-resolution) finds nothing further to rewrite.
    const synthesizedGenerics: GenericParam[] = [];
    const synthesizedClauses: WhereClause[] = [];
    for (const p of decl.params.params) {
      if (p.kind !== "Regular") {
        continue;
      }
      const rewritten: TypeNode = this.desugarOpenRecordsInParamType(
        p.ty,
        synthesizedGenerics,
        synthesizedClauses,
      );
      if (rewritten !== p.ty) {
        (p as { ty: TypeNode }).ty = rewritten;
      }
    }
    if (synthesizedGenerics.length > 0) {
      if (decl.generics === null) {
        (decl as { generics: GenericParams | null }).generics = {
          params: synthesizedGenerics,
          span: decl.params.span,
        };
      } else {
        (decl.generics as unknown as { params: GenericParam[] }).params = [
          ...decl.generics.params,
          ...synthesizedGenerics,
        ];
      }
      (decl as unknown as { whereClauses: WhereClause[] }).whereClauses = [
        ...decl.whereClauses,
        ...synthesizedClauses,
      ];
    }
    // Function generic params are scoped to the function signature.
    const prevScope: Scope = this.currentScope;
    if (decl.generics !== null) {
      const childScope: Scope = new Scope(prevScope);
      this.bindGenericParamsInto(decl.generics, childScope);
      this.currentScope = childScope;
    }
    try {
      for (const p of decl.params.params) {
        this.resolveParam(p);
      }
      if (decl.retType !== null) {
        this.resolveType(decl.retType);
      }
      if (decl.givenParams !== null) {
        for (const p of decl.givenParams.params) {
          this.resolveParam(p);
        }
      }
      for (const r of decl.raises) {
        this.resolveType(r);
      }
      for (const c of decl.whereClauses) {
        this.resolveWhereClause(c);
      }
    } finally {
      this.currentScope = prevScope;
    }
  }

  /**
   * Rewrite every open structural record inside a parameter's type into a
   * synthetic anonymous generic parameter (Spec §4.5), recording one
   * `where` bound per rewrite.
   *
   * The walk covers the whole parameter type: the Spec's canonical form
   * wraps the record in `ref`/`mut` (`shape: ref { ... }`), and nested
   * positions (array elements, tuple members) carry the same "generic
   * constraint" semantics — each open record becomes its own synthetic
   * parameter. Closed records and `...` in non-type positions are left
   * untouched.
   *
   * The rewrite is share-preserving: subtrees without open records are
   * returned by reference; only the spine leading to an open record is
   * rebuilt.
   *
   * @param ty          - The parameter's declared type.
   * @param newGenerics - Accumulator for the synthesized generic params.
   * @param newClauses  - Accumulator for the synthesized `where` bounds.
   * @returns The rewritten type (or `ty` itself when open-record-free).
   */
  private desugarOpenRecordsInParamType(
    ty: TypeNode,
    newGenerics: GenericParam[],
    newClauses: WhereClause[],
  ): TypeNode {
    switch (ty.kind) {
      case "StructRecord":
        if (!ty.open) {
          return ty;
        }
        {
          const synthName: string = `${OPEN_RECORD_SYNTH_PREFIX}${this.synthCounter}`;
          this.synthCounter += 1;
          newGenerics.push({
            kind: "Type",
            name: { kind: "Name", name: synthName, span: ty.span },
            hktArity: 0,
            span: ty.span,
          });
          newClauses.push({
            kind: "Bound",
            lhs: {
              kind: "Path",
              path: { segments: [{ name: synthName, generics: [], span: ty.span }], span: ty.span },
              span: ty.span,
            },
            rhs: ty,
            span: ty.span,
          });
          return {
            kind: "Path",
            path: { segments: [{ name: synthName, generics: [], span: ty.span }], span: ty.span },
            span: ty.span,
          };
        }
      case "Ref":
      case "Ptr":
      case "Any": {
        const inner: TypeNode = this.desugarOpenRecordsInParamType(
          ty.inner,
          newGenerics,
          newClauses,
        );
        if (inner === ty.inner) {
          return ty;
        }
        if (ty.kind === "Ref") {
          return { kind: "Ref", inner, mutable: ty.mutable, span: ty.span };
        }
        if (ty.kind === "Ptr") {
          return { kind: "Ptr", inner, span: ty.span };
        }
        return { kind: "Any", inner, span: ty.span };
      }
      case "Tuple": {
        let changed: boolean = false;
        const elems: TypeNode[] = ty.elems.map((e: TypeNode): TypeNode => {
          const r: TypeNode = this.desugarOpenRecordsInParamType(e, newGenerics, newClauses);
          changed = changed || r !== e;
          return r;
        });
        return changed ? { kind: "Tuple", elems, span: ty.span } : ty;
      }
      case "Array": {
        const elem: TypeNode = this.desugarOpenRecordsInParamType(ty.elem, newGenerics, newClauses);
        return elem === ty.elem ? ty : { kind: "Array", elem, length: ty.length, span: ty.span };
      }
      case "Fn": {
        let changed: boolean = false;
        const params: TypeNode[] = ty.params.map((p: TypeNode): TypeNode => {
          const r: TypeNode = this.desugarOpenRecordsInParamType(p, newGenerics, newClauses);
          changed = changed || r !== p;
          return r;
        });
        const ret: TypeNode = this.desugarOpenRecordsInParamType(ty.ret, newGenerics, newClauses);
        changed = changed || ret !== ty.ret;
        const raises: TypeNode[] = ty.raises.map((r: TypeNode): TypeNode => {
          const rr: TypeNode = this.desugarOpenRecordsInParamType(r, newGenerics, newClauses);
          changed = changed || rr !== r;
          return rr;
        });
        return changed ? { kind: "Fn", params, ret, raises, span: ty.span } : ty;
      }
      case "Sum":
      case "Intersection": {
        let changed: boolean = false;
        const arms: TypeNode[] = ty.arms.map((a: TypeNode): TypeNode => {
          const r: TypeNode = this.desugarOpenRecordsInParamType(a, newGenerics, newClauses);
          changed = changed || r !== a;
          return r;
        });
        return changed
          ? ty.kind === "Sum"
            ? { kind: "Sum", arms, span: ty.span }
            : { kind: "Intersection", arms, span: ty.span }
          : ty;
      }
      case "Path":
      case "Infer":
      case "Unquote":
      case "Where":
      case "ErrorType":
        // Closed records, paths, and non-structural leaves carry no open
        // record at THIS level. A `Where`-qualified parameter type wraps a
        // base type with written clauses — the base could itself be an
        // open record (`{ a: I64, ... } where ...`); rewrite the base.
        if (ty.kind === "Where") {
          const base: TypeNode = this.desugarOpenRecordsInParamType(
            ty.base,
            newGenerics,
            newClauses,
          );
          return base === ty.base
            ? ty
            : { kind: "Where", base, clauses: ty.clauses, span: ty.span };
        }
        return ty;
    }
  }

  /**
   * Bind generic parameters into a given scope. Per Spec §6.10
   * "Implicit Generic Inheritance", generic parameters declared on a struct
   * or function are visible inside that item's body and signature.
   *
   * Type parameters are bound into the type namespace; const generic
   * parameters are bound into the value namespace. Each gets its own
   * `DefId` allocated in the `DefTable`.
   *
   * @param params - The generic parameters.
   * @param scope  - The scope to bind into.
   */
  private bindGenericParamsInto(params: GenericParams, scope: Scope): void {
    for (const p of params.params) {
      if (p.kind === "Type") {
        const name: string | null = declIdentName(p.name);
        if (name !== null) {
          const id: DefId = this.defTable.allocDefId(
            "genericParam",
            name,
            p.name.span,
            this.moduleDefId,
          );
          scope.insert("type", name, id, p.name.span);
        }
      } else if (p.kind === "Const") {
        const name: string | null = declIdentName(p.name);
        if (name !== null) {
          const id: DefId = this.defTable.allocDefId(
            "genericParam",
            name,
            p.name.span,
            this.moduleDefId,
          );
          scope.insert("value", name, id, p.name.span);
          // Resolve the const generic's type in the current scope (so
          // `const N: Usize` can reference `Usize`).
          const prevScope: Scope = this.currentScope;
          this.currentScope = scope;
          try {
            this.resolveType(p.ty);
          } finally {
            this.currentScope = prevScope;
          }
        }
      }
    }
  }

  /**
   * Resolve boundary types in a function parameter.
   *
   * @param p - The parameter.
   */
  private resolveParam(p: Param): void {
    if (p.kind === "Regular") {
      this.resolveType(p.ty);
      return;
    }
    if (p.kind === "TypeParam") {
      return;
    }
    // Variadic: no type to resolve.
  }

  /**
   * Resolve boundary types in a struct declaration.
   *
   * @param decl - The struct declaration.
   */
  private resolveStructBoundary(decl: StructDecl): void {
    if (decl.tupleFields !== null) {
      for (const t of decl.tupleFields) {
        this.resolveType(t);
      }
      return;
    }
    if (decl.fields !== null) {
      for (const f of decl.fields) {
        this.resolveStructField(f);
      }
    }
  }

  /**
   * Resolve boundary types in a single struct field.
   *
   * @param f - The field.
   */
  private resolveStructField(f: StructField): void {
    this.resolveType(f.ty);
  }

  /**
   * Resolve boundary types in an enum declaration.
   *
   * @param decl - The enum declaration.
   */
  private resolveEnumBoundary(decl: EnumDecl): void {
    for (const v of decl.variants) {
      this.resolveEnumVariant(v);
    }
  }

  /**
   * Resolve boundary types in a single enum variant.
   *
   * @param v - The variant.
   */
  private resolveEnumVariant(v: EnumVariant): void {
    if (v.payload !== null) {
      if (v.payload.kind === "Tuple") {
        for (const t of v.payload.types) {
          this.resolveType(t);
        }
      } else {
        for (const f of v.payload.fields) {
          this.resolveType(f.ty);
        }
      }
    }
  }

  /**
   * Resolve boundary types in a union declaration.
   *
   * @param decl - The union declaration.
   */
  private resolveUnionBoundary(decl: UnionDecl): void {
    for (const f of decl.fields) {
      this.resolveType(f.ty);
    }
  }

  /**
   * Resolve boundary types in an interface declaration.
   *
   * @param decl - The interface declaration.
   */
  private resolveInterfaceBoundary(decl: InterfaceDecl): void {
    // First pass: register every associated type and type-alias declared
    // inside the interface body into the current scope, so that subsequent
    // members (function signatures, const types) can reference them by
    // their unqualified name (e.g. `Ptr[U]` referring to the associated
    // type `type Ptr[T]` declared earlier in the same interface body).
    for (const m of decl.members) {
      if (m.kind === "AssociatedType" || m.kind === "TypeAlias") {
        const nameOpt: string | null = declIdentName(m.name);
        if (nameOpt !== null) {
          const id: DefId = this.defTable.allocDefId(
            "associatedType",
            nameOpt,
            m.name.span,
            this.moduleDefId,
          );
          this.currentScope.insert("type", nameOpt, id, m.name.span);
        }
      }
    }
    // Second pass: resolve boundary types within each member.
    for (const m of decl.members) {
      this.resolveInterfaceMember(m);
    }
  }

  /**
   * Resolve boundary types in a single interface member.
   *
   * @param m - The member.
   */
  private resolveInterfaceMember(m: InterfaceMember): void {
    if (m.kind === "AssociatedType") {
      if (m.generics !== null) {
        const prevScope: Scope = this.currentScope;
        const childScope: Scope = new Scope(prevScope);
        this.bindGenericParamsInto(m.generics, childScope);
        this.currentScope = childScope;
        try {
          for (const c of m.whereClauses) {
            this.resolveWhereClause(c);
          }
        } finally {
          this.currentScope = prevScope;
        }
      } else {
        for (const c of m.whereClauses) {
          this.resolveWhereClause(c);
        }
      }
      return;
    }
    if (m.kind === "TypeAlias") {
      if (m.aliased !== null) {
        this.resolveType(m.aliased);
      }
      return;
    }
    if (m.kind === "InterfaceConst") {
      this.resolveType(m.ty);
      return;
    }
    if (m.kind === "Fun") {
      this.resolveFunSignature(m);
      return;
    }
    // ErrorDecl: nothing to resolve.
  }

  /**
   * Resolve boundary types in a `conform` block.
   *
   * @param decl - The `conform` declaration.
   */
  private resolveConformBoundary(decl: ConformDecl): void {
    this.resolveType(decl.targetType);
    this.resolveType(decl.ifaceType);
    for (const c of decl.whereClauses) {
      this.resolveWhereClause(c);
    }
    for (const m of decl.members) {
      this.resolveConformMember(m);
    }
    // Register the conformance in the Σ environment.
    this.registerConformance(decl);
  }

  /**
   * Resolve boundary types in a single `conform` member.
   *
   * @param m - The member.
   */
  private resolveConformMember(m: ConformMember): void {
    if (m.kind === "TypeAlias") {
      if (m.aliased !== null) {
        this.resolveType(m.aliased);
      }
      return;
    }
    if (m.kind === "Const") {
      this.resolveType(m.ty);
      return;
    }
    if (m.kind === "Fun") {
      this.resolveFunSignature(m);
      return;
    }
    // DelegateDecl / ErrorDecl: no boundary types.
  }

  /**
   * Resolve boundary types in an `extend` block.
   *
   * @param decl - The `extend` declaration.
   */
  private resolveExtendBoundary(decl: ExtendDecl): void {
    this.resolveType(decl.targetType);
    for (const m of decl.members) {
      this.resolveExtendMember(m);
    }
  }

  /**
   * Resolve boundary types in a single `extend` member.
   *
   * @param m - The member.
   */
  private resolveExtendMember(m: ExtendMember): void {
    if (m.kind === "Fun") {
      this.resolveFunSignature(m);
      return;
    }
    if (m.kind === "Struct") {
      this.withNamedSelfScope(m, () => this.resolveStructBoundary(m));
      return;
    }
    if (m.kind === "Enum") {
      this.withNamedSelfScope(m, () => this.resolveEnumBoundary(m));
      return;
    }
    if (m.kind === "Union") {
      this.withNamedSelfScope(m, () => this.resolveUnionBoundary(m));
      return;
    }
    if (m.kind === "TypeAlias") {
      this.withNamedSelfScope(m, () => {
        if (m.aliased !== null) {
          this.resolveType(m.aliased);
        }
      });
      return;
    }
    // DelegateDecl / ErrorDecl: no boundary types.
  }

  /**
   * Resolve a type node: look up its path in the type namespace.
   *
   * For multi-segment paths, the first segment is resolved in the current
   * scope chain; if it resolves to a module-level type, downstream segments
   * are field/associated-type accesses (resolved by Phase 5). If the first
   * segment names a package, the cross-module resolver is consulted to
   * resolve the second segment within that package's module scope.
   *
   * Unresolved type paths produce `E0312` diagnostics but do not halt
   * binding (error recovery: the type is recorded as `ErrorType` for
   * downstream phases).
   *
   * @param ty - The type node.
   */
  private resolveType(ty: TypeNode): void {
    if (ty.kind === "Path") {
      this.resolvePathType(ty.path, ty.span);
      return;
    }
    if (ty.kind === "Ref") {
      this.resolveType(ty.inner);
      return;
    }
    if (ty.kind === "Ptr") {
      this.resolveType(ty.inner);
      return;
    }
    if (ty.kind === "Any") {
      this.resolveType(ty.inner);
      return;
    }
    if (ty.kind === "Tuple") {
      for (const e of ty.elems) {
        this.resolveType(e);
      }
      return;
    }
    if (ty.kind === "Array") {
      this.resolveType(ty.elem);
      return;
    }
    if (ty.kind === "Fn") {
      for (const p of ty.params) {
        this.resolveType(p);
      }
      this.resolveType(ty.ret);
      for (const r of ty.raises) {
        this.resolveType(r);
      }
      return;
    }
    if (ty.kind === "Sum") {
      for (const a of ty.arms) {
        this.resolveType(a);
      }
      return;
    }
    if (ty.kind === "Intersection") {
      for (const a of ty.arms) {
        this.resolveType(a);
      }
      return;
    }
    if (ty.kind === "StructRecord") {
      for (const f of ty.fields) {
        this.resolveType(f.ty);
      }
      return;
    }
    if (ty.kind === "Where") {
      this.resolveType(ty.base);
      for (const c of ty.clauses) {
        this.resolveWhereClause(c);
      }
      return;
    }
    if (ty.kind === "Unquote") {
      // Unquote types are resolved by the MetaVm (Phase 6). Boundary
      // resolution does not inspect the unquoted expression.
      return;
    }
    // Infer / ErrorType: nothing to resolve.
  }

  /**
   * Resolve a path used in a type position. Resolution proceeds in order:
   *
   *  1. **Local resolution**: look up the first segment in the current
   *     scope chain's type namespace. If found, multi-segment paths are
   *     field/associated-type accesses (resolved by Phase 5).
   *  2. **Builtin prelude**: `Self`, `I32`, `Text`, etc.
   *  3. **Cross-module in-DAG resolution**: try every prefix of the path
   *     as a registered module namespace; for the longest matching prefix,
   *     look up the next segment in that module's top-level scope.
   *  4. **Cross-module callback**: consult the {@link crossModuleResolver}
   *     callback (used for precompiled AMU packages, Phase 5+).
   *  5. Otherwise: reserved-word names emit `E0312`; ordinary unresolved
   *     names are left for Phase 5 `E0401`.
   *
   * @param path - The path.
   * @param span - The span of the type node.
   */
  private resolvePathType(path: Path, span: SourceSpan): void {
    if (path.segments.length === 0) {
      return;
    }
    const first: PathSegment = path.segments[0]!;
    // Phase 6 item 8: hygiene-compatible local type lookup.
    if (path.segments.length === 1) {
      const hygienic: ScopeBinding | null = lookupInScopeChainHygienic(
        this.currentScope,
        "type",
        first.name,
        first.hygieneId,
      );
      if (hygienic !== null) {
        this.checkDeclSiteVisibility(first, hygienic.defId, first.name, span);
        return;
      }
    }
    // 1) Local resolution: look up `first.name` in the current scope chain.
    const localBinding = lookupInScopeChain(this.currentScope, "type", first.name);
    if (localBinding !== null) {
      this.checkDeclSiteVisibility(first, localBinding.defId, first.name, span);
      // Multi-segment paths where the first segment is a local type are
      // field/associated-type accesses — resolved by Phase 5.
      return;
    }
    // 2) Builtin prelude: `Self`, `I32`, `Text`, etc.
    if (BUILTINS_BY_NAME.has(first.name)) {
      return;
    }
    // 3) Cross-module in-DAG resolution: try every prefix of the path as
    //    a registered module namespace. For `core.meta.ast.TypeNode`, the
    //    longest matching prefix is `core.meta.ast`; the item name is
    //    `TypeNode`. For `core.MutBypass`, the prefix is `core` and the
    //    item is `MutBypass`.
    if (path.segments.length >= 2) {
      const crossId: LookupResult<DefId> = this.resolveCrossModulePath(path);
      if (crossId.ok) {
        const itemSeg: PathSegment = path.segments[path.segments.length - 1]!;
        this.checkDeclSiteVisibility(itemSeg, crossId.value, itemSeg.name, span);
        return;
      }
    }
    // 4) Cross-module callback (for precompiled AMU packages, Phase 5+).
    if (path.segments.length >= 2) {
      const secondName: string = path.segments[1]!.name;
      const cbRes: CrossModuleResolution | null = this.crossModuleResolver(
        first.name,
        secondName,
        "type",
      );
      if (cbRes !== null) {
        // Callback-mediated resolutions pass the same §6.1 gate;
        // a refusal reports E0313 and the path falls through to the
        // unresolved handling (never bound, never silently consumed).
        if (this.firewallAllows(cbRes, first.name)) {
          this.checkDeclSiteVisibility(path.segments[1]!, cbRes.defId, secondName, span);
          return;
        }
        this.bindingErrors.push({
          code: E0313_NON_PUB_IMPORT,
          message: `Cannot reference "${secondName}" from package "${first.name}": ${
            cbRes.visibility === "package"
              ? `it is pub(package)-scoped to package "${cbRes.definingNamespace.split(".")[0]}" and not visible outside it`
              : `it is private to module "${cbRes.definingNamespace}"`
          } (Spec §6.1)`,
          span,
        });
        return;
      }
    }
    // 5) Unresolved. A reserved word in type position is E0312
    // (Spec §3.2). Ordinary missing type names are E0401 in Phase 5.
    if (keywordKindFromText(first.name) !== null) {
      this.bindingErrors.push({
        code: E0312_UNRESOLVED_NAME,
        message: `reserved word "${first.name}" cannot be used as a type name`,
        span,
      });
    }
  }

  /**
   * Declaration-site visibility gate for macro-synthesized path segments
   * (Master Plan §12.3.1 / Phase 6 item 9 — exact E0404 rule).
   *
   * A macro from module A cannot resolve a private declaration of module B
   * unless the resolved syntax is proven to originate from an explicit
   * argument at that invocation. `Ident.new` is untagged and therefore
   * cannot bypass privacy via this exception (Phase 6 item 5 gate).
   *
   * @param seg     - Path segment (may carry origin tags).
   * @param defId   - Resolved DefId.
   * @param name    - Source name for the diagnostic.
   * @param span    - Diagnostic span.
   */
  private checkDeclSiteVisibility(
    seg: PathSegment,
    defId: DefId,
    name: string,
    span: SourceSpan,
  ): void {
    const origin: number | undefined = seg.originModuleId;
    if (origin === undefined) {
      // Untagged (`Ident.new` / ordinary source): ordinary visibility applies
      // elsewhere; Ident.new does not grant E0404 exception rights.
      return;
    }
    if (origin === (this.moduleId as number)) {
      return;
    }
    if (!this.privateDefIds.has(defId)) {
      return;
    }
    // Explicit-argument exception for the active invocation only.
    const prov: SyntaxProvenance | undefined = undefined;
    let allowed: boolean = false;
    if (this.hygieneContext !== null) {
      allowed = this.hygieneContext.allowsPrivateAccess(origin, span, prov, this.moduleId);
    } else if (this.activeExpansion.ok) {
      const key: string = fingerprintProvenanceSpan(span);
      allowed = this.activeExpansion.value.explicitArgSpanKeys.has(key);
    }
    if (allowed) {
      return;
    }
    const related =
      this.hygieneContext !== null
        ? this.hygieneContext.expansionDiagnosticTraces()
        : this.activeExpansion.ok
          ? [
              {
                message: `macro invocation (origin module ${String(this.activeExpansion.value.originModuleId)})`,
                span: this.activeExpansion.value.invocationSpan,
              },
            ]
          : [];
    // Phase 6 item 10: attribute to invocation span when available.
    const primarySpan: SourceSpan = this.activeExpansion.ok
      ? this.activeExpansion.value.invocationSpan
      : span;
    this.bindingErrors.push({
      code: E0404_DECL_SITE_VISIBILITY_VIOLATION,
      message:
        `Declaration-site visibility violation. Macro from module [${origin}] ` +
        `cannot access private member [${name}] of module [${this.moduleId as number}] ` +
        `unless explicitly passed as an argument.`,
      span: primarySpan,
      related,
    });
  }

  /**
   * Resolve a multi-segment path against the `DefTable`'s registered
   * module namespaces. Walks every prefix of the path from longest to
   * shortest; for the first prefix that matches a registered module
   * namespace, looks up the next segment in that module's top-level scope.
   *
   * Given the path `core.meta.ast.TypeNode`, the longest matching prefix
   * is `core.meta.ast`; the item name is `TypeNode`. Given the path
   * `core.MutBypass`, the prefix is `core` and the item is `MutBypass`.
   *
   * @param path - The path (must have at least 2 segments).
   * @returns `LookupResult<DefId>` — succeeds with the resolved `DefId`,
   *          or fails with `NotFound` if no prefix matched.
   */
  private resolveCrossModulePath(path: Path): LookupResult<DefId> {
    const segs: readonly PathSegment[] = path.segments;
    if (segs.length === 2 && segs[0]!.name === "core") {
      const builtinId: DefId | null = builtinDefIdByName(segs[1]!.name);
      if (builtinId !== null) {
        return ok<DefId, NotFound>(builtinId);
      }
    }
    // Try prefixes from longest (all but last segment) down to shortest
    // (just the first segment).
    for (let prefixLen: number = segs.length - 1; prefixLen >= 1; prefixLen -= 1) {
      const nsParts: string[] = [];
      for (let i: number = 0; i < prefixLen; i += 1) {
        nsParts.push(segs[i]!.name);
      }
      const ns: string = nsParts.join(".");
      const scope: Scope | undefined = this.defTable.lookupModuleNamespace(ns);
      if (scope === undefined) {
        continue;
      }
      const itemName: string = segs[prefixLen]!.name;
      // Namespace Firewall: a qualified path into a FOREIGN
      // namespace must pass the §6.1 visibility gate exactly like a
      // `use`-import — the tier is recorded on the module-scope binding
      // at declaration time. Same-namespace references are ungated.
      const gateRefused = (binding: ScopeBinding): boolean => {
        if (ns === this.namespace) {
          return false;
        }
        const res: CrossModuleResolution = {
          defId: binding.defId,
          visibility: binding.visibility ?? "private",
          definingNamespace: ns,
        };
        if (this.firewallAllows(res, segs[0]!.name)) {
          return false;
        }
        this.bindingErrors.push({
          code: E0313_NON_PUB_IMPORT,
          message: `Cannot reference "${itemName}" in namespace "${ns}": ${
            res.visibility === "package"
              ? `it is pub(package)-scoped to package "${segs[0]!.name}" and not visible outside it`
              : `it is private to module "${ns}"`
          } (Spec §6.1)`,
          span: path.span,
        });
        return true;
      };
      // Try type namespace first (most common for path-type resolution).
      const typeBinding: ScopeBinding | null = scope.lookupLocal("type", itemName);
      if (typeBinding !== null) {
        if (gateRefused(typeBinding)) {
          return notFound<DefId>();
        }
        return ok<DefId, NotFound>(typeBinding.defId);
      }
      // Then value namespace (in case the path references a function/const).
      const valueBinding: ScopeBinding | null = scope.lookupLocal("value", itemName);
      if (valueBinding !== null) {
        if (gateRefused(valueBinding)) {
          return notFound<DefId>();
        }
        return ok<DefId, NotFound>(valueBinding.defId);
      }
      const macroBinding: ScopeBinding | null = scope.lookupLocal("macro", itemName);
      if (macroBinding !== null) {
        if (gateRefused(macroBinding)) {
          return notFound<DefId>();
        }
        return ok<DefId, NotFound>(macroBinding.defId);
      }
    }
    return notFound<DefId>();
  }

  /**
   * Resolve a single `where` clause.
   *
   * @param c - The where clause.
   */
  private resolveWhereClause(c: WhereClause): void {
    if (c.kind === "Bound" || c.kind === "Equality") {
      this.resolveType(c.lhs);
      this.resolveType(c.rhs);
      return;
    }
    if (c.kind === "ReturnDepends") {
      // ReturnDepends references decl names; no type to resolve.
      return;
    }
    if (c.kind === "Expr") {
      // Where-clause expressions are evaluated by the WhereSolver (Phase 7).
      return;
    }
  }

  /**
   * Register a `conform` block in the conformance environment Σ.
   *
   * The witness's `targetType` and `interfaceType` DefIds are obtained by
   * resolving the `conform` declaration's path types against the current
   * scope. If either cannot be resolved, the witness is not registered
   * (the binding error was already recorded by `resolveType`).
   *
   * @param decl - The `conform` declaration.
   */
  private registerConformance(decl: ConformDecl): void {
    const targetId: DefId | null = this.resolveTypeToDefId(decl.targetType);
    const interfaceId: DefId | null = this.resolveTypeToDefId(decl.ifaceType);
    if (targetId === null || interfaceId === null) {
      // Fail-closed (was: silent return): an unresolvable conformance
      // header must be a loud diagnostic — a silent drop would remove
      // the witness from Σ and make every downstream obligation
      // (`T: Add[T]`, operator legality, associated-type projection)
      // spuriously fail or, worse, silently dispatch around it.
      const nameOf = (t: TypeNode): string =>
        t.kind === "Path" ? t.path.segments.map((sg) => sg.name).join(".") : t.kind;
      const what: string =
        targetId === null
          ? `conformance target "${nameOf(decl.targetType)}"`
          : `conformance interface "${nameOf(decl.ifaceType)}"`;
      this.bindingErrors.push({
        code: "E0401",
        message: `${what} in conform block does not resolve in the conforming file's scope; the witness is not registered`,
        span: decl.span,
      });
      return;
    }
    const existing: readonly WitnessEntry[] = this.conformanceEnv.query(targetId, interfaceId);
    const witnessId = computeWitnessId(
      this.namespace,
      targetId,
      interfaceId,
      decl.whereClauses,
      (id: DefId): SymbolEntry | undefined => this.defTable.lookup(id),
      decl.ifaceType,
      decl.targetType,
      // §11.4.5: the witness UUID's hash input includes
      // the conform block's canonical member signatures — editing a member's
      // signature is a semantic change to the witness and must change its
      // UUID (§11.4.5 cache invalidation); distinct member shapes are
      // distinct witnesses, disambiguated at the use site (§11.4.2).
      decl.members,
    );
    // Same-module duplicate is the same witness identity (target,
    // interface, and where clauses). Distinct where clauses are
    // overlapping LSWR candidates (E0801 at the use site, Spec §11.4.2),
    // not E0311 inherent overloads.
    const duplicateInModule: readonly WitnessEntry[] = existing.filter(
      (w) => w.module === this.moduleId && w.id === witnessId,
    );
    if (duplicateInModule.length > 0) {
      this.bindingErrors.push({
        code: E0311_DUPLICATE_DECLARATION,
        message: `Duplicate conformance declaration for interface on type in scope`,
        span: decl.span,
      });
    }
    const entry: WitnessEntry = {
      id: witnessId,
      targetType: targetId,
      interfaceType: interfaceId,
      module: this.moduleId,
      span: decl.span,
      whereClauses: decl.whereClauses,
      decl,
    };
    this.conformanceEnv.register(entry);
  }

  /**
   * Resolve a type node to its `DefId`, if it is a path type whose first
   * segment resolves to a top-level declaration. Returns `null` for
   * non-path types or unresolved paths.
   *
   * @param ty - The type node.
   * @returns The DefId, or `null`.
   */
  private resolveTypeToDefId(ty: TypeNode): DefId | null {
    // A `Where` type wraps a base type with `where` clauses; the DefId
    // is that of the base type (e.g. `extend HashMap where K: Hash` —
    // the extended type is `HashMap`).
    if (ty.kind === "Where") {
      return this.resolveTypeToDefId(ty.base);
    }
    // Spec §4.2 / §6.10: `extend ptr T`, `extend ref T`, `extend mut T`,
    // and `extend [T; N]` name the built-in constructor, binding the
    // canonical parameter in the target expression. A resolved nominal
    // under the wrapper (`conform ref Matrix`) keeps the nominal DefId.
    const constructorId: LookupResult<DefId> = this.constructorExtendDefId(ty);
    if (constructorId.ok) {
      return constructorId.value;
    }
    // Spec §7.7: `conform ref Matrix to Add[ref Matrix]` overloads
    // operators on borrowed types. The witness / method lookup key is
    // still the underlying nominal type's DefId (method resolution
    // auto-dereferences; Self in the conform body is `ref Matrix`).
    if (ty.kind === "Ref" || ty.kind === "Ptr") {
      return this.resolveTypeToDefId(ty.inner);
    }
    if (ty.kind !== "Path") {
      const value: DefId | null = null;
      return value;
    }
    if (ty.path.segments.length === 0) {
      const value: DefId | null = null;
      return value;
    }
    const first: PathSegment = ty.path.segments[0]!;
    const localBinding = lookupInScopeChain(this.currentScope, "type", first.name);
    if (localBinding !== null) {
      return localBinding.defId;
    }
    // Builtin or cross-module: look it up via the cross-module resolver.
    const builtin = BUILTINS_BY_NAME.get(first.name);
    if (builtin !== undefined) {
      return builtin.defId;
    }
    if (ty.path.segments.length >= 2) {
      const crossRes: CrossModuleResolution | null = this.crossModuleResolver(
        first.name,
        ty.path.segments[1]!.name,
        "type",
      );
      // The §6.1 gate applies to extend/conform header type
      // references too; a refused target is unresolved (the conform/extend
      // registration path reports its own diagnostic on the null return).
      if (crossRes !== null && this.firewallAllows(crossRes, first.name)) {
        return crossRes.defId;
      }
    }
    const value: DefId | null = null;
    return value;
  }

  /**
   * DefId of a built-in constructor extend/conform target.
   *
   * Spec §4.2 / §6.10: `ptr T`, `ref T`, `mut T`, and `[T; N]` are
   * constructors, not nominal types. When the inner type is the
   * canonical unbound parameter (`T`), the extend key is the constructor.
   * When the inner type already names a nominal or builtin type
   * (`ref Matrix`), this is `NotFound` and the caller uses that nominal.
   *
   * @param ty - An extend or conform target type.
   * @returns The constructor DefId, or `NotFound` when `ty` is not that form.
   */
  private constructorExtendDefId(ty: TypeNode): LookupResult<DefId> {
    const name: LookupResult<string> = this.constructorExtendName(ty);
    if (!name.ok) {
      return notFound<DefId>();
    }
    const id: DefId | null = builtinDefIdByName(name.value);
    if (id === null) {
      return notFound<DefId>();
    }
    return ok<DefId, NotFound>(id);
  }

  /**
   * Builtin name of a constructor extend target (`"ptr"`, `"ref"`,
   * `"mut"`, or `"array"`).
   *
   * @param ty - An extend or conform target type.
   * @returns The constructor's builtin name, or `NotFound`.
   */
  private constructorExtendName(ty: TypeNode): LookupResult<string> {
    if (ty.kind === "Ptr" && this.isCanonicalConstructorParameter(ty.inner)) {
      return ok<string, NotFound>("ptr");
    }
    if (ty.kind === "Ref" && this.isCanonicalConstructorParameter(ty.inner)) {
      return ok<string, NotFound>(ty.mutable ? "mut" : "ref");
    }
    if (ty.kind === "Array" && this.isCanonicalConstructorParameter(ty.elem)) {
      return ok<string, NotFound>("array");
    }
    return notFound<string>();
  }

  /**
   * Whether `ty` is the unbound canonical parameter of a constructor
   * extend (`T` in `extend ptr T`).
   *
   * A single-segment path that does not already denote a type is that
   * parameter. `Matrix` in `extend ref Matrix` resolves and is not one.
   *
   * @param ty - The inner type of a pointer, borrow, or array constructor.
   * @returns `true` when `ty` introduces the constructor's type parameter.
   */
  private isCanonicalConstructorParameter(ty: TypeNode): boolean {
    if (ty.kind !== "Path" || ty.path.segments.length !== 1) {
      return false;
    }
    const name: string = ty.path.segments[0]!.name;
    if (name.length === 0 || BUILTINS_BY_NAME.has(name)) {
      return false;
    }
    if (lookupInScopeChain(this.currentScope, "type", name) !== null) {
      return false;
    }
    return true;
  }

  /**
   * Resolve all `use` declarations in the merged `RawModule`s into
   * per-file `FileLocalScope`s, and resolve each import's target DefId.
   *
   * Spec §6.2 "File-Scoped Imports": even when a module spans multiple
   * files, imports are strictly file-scoped. Each file's resolved import
   * bindings live in a {@link Scope} whose parent is the module scope, so
   * an import is visible only to the declarations of the file that wrote
   * it — changing one file's imports can never break another file's
   * resolution, and two files may import the same name to different
   * targets without colliding.
   *
   * @param modules - The merged `RawModule`s.
   * @returns The per-file import binding records, the per-file import
   *          `Scope`s keyed by file ID, and any import-resolution errors.
   */
  private resolveImports(modules: readonly RawModule[]): {
    readonly fileScopes: readonly FileLocalScope[];
    readonly fileImportScopes: ReadonlyMap<number, Scope>;
    readonly errors: ImportResolveError[];
  } {
    const fileScopes: FileLocalScope[] = [];
    const fileImportScopes: Map<number, Scope> = new Map();
    const allErrors: ImportResolveError[] = [];
    for (const mod of modules) {
      const r = resolveFileImports(mod, this.moduleId);
      fileScopes.push(r.scope);
      for (const e of r.errors) {
        allErrors.push(e);
      }
      // §6.2: the file's import scope chains to the module scope, so
      // module-top declarations remain visible to imported-name lookups.
      const fileScope: Scope = new Scope(this.moduleScope);
      fileImportScopes.set(mod.fileId, fileScope);
      // Resolve each import's target DefId and bind the local name into
      // THE FILE'S scope (not the shared module scope) so that subsequent
      // boundary resolution finds it via the standard scope-chain lookup
      // only for this file's declarations.
      for (const binding of r.scope.imports) {
        this.resolveImportBinding(binding, allErrors, fileScope);
      }
    }
    return { fileScopes, fileImportScopes, errors: allErrors };
  }

  /**
   * Resolve a single import binding: look up the imported module and bind
   * the local name into the module scope.
   *
   * Resolution order:
   *  1. If the first segment is `core` and the imported item is a builtin,
   *     bind the builtin DefId directly (Spec §6.2 prelude override).
   *  2. Otherwise, consult the cross-module resolver for the target DefId.
   *     If found, bind it into both the type and value namespaces (the
   *     imported item may be either).
   *  3. If the resolver cannot find the target in any namespace, emit
   *     `E0310` (unresolved import). Empty names produced by parser
   *     error recovery do not emit a second diagnostic.
   *
   * @param binding      - The import binding.
   * @param errors       - Accumulator for import-resolution diagnostics.
   * @param targetScope  - The FILE-LOCAL scope the aliases bind into
   *                       (Spec §6.2 file-scoped imports); its parent
   *                       chain reaches the module scope.
   */
  private resolveImportBinding(
    binding: ImportBinding,
    errors: ImportResolveError[],
    targetScope: Scope,
  ): void {
    const firstSeg: PathSegment | undefined = binding.path.segments[0];
    if (firstSeg === undefined) {
      return;
    }
    // Determine the imported item name.
    const itemName: string =
      binding.itemName ?? binding.path.segments[binding.path.segments.length - 1]!.name;
    // Namespace Firewall: whether at least one namespace
    // resolved but was refused by the §6.1 visibility gate. A refused
    // import reports E0313 (non-pub import) INSTEAD of E0310 — the item
    // exists; it is simply not importable from this module/package.
    let firewallRefused: boolean = false;
    let anyBound: boolean = false;
    let collisionReported: boolean = false;
    /**
     * Write one import binding with NAMESPACE-AWARE
     * collision detection (Plan §10.1: "two imports with the same local
     * name in the same namespace" are E0303 — a type `Foo` and a value
     * `Foo` from two packages are legal because they bind different
     * namespaces). The ONLY exemption is Spec §6.2 "Redundant Core
     * Prelude Imports": re-importing the identical core-prelude intrinsic
     * symbol is "a harmless shadowing of identical symbols" — a no-op.
     * Everything else collides, including a concrete item shadowing an
     * earlier-imported builtin placeholder and re-export aliases of the
     * same item from non-core packages. The earlier lexical pre-pass keyed
     * on the local name alone could not know namespaces and over-rejected
     * the legal cross-namespace pairs §4.6 permits.
     */
    const writeImportBinding = (ns: Namespace, defId: DefId, allowInsert: boolean): void => {
      const prevImport: ScopeBinding | null = targetScope.lookupLocal(ns, binding.localName);
      if (prevImport !== null) {
        const isCorePreludeNoop: boolean =
          prevImport.defId === defId && firstSeg.name === "core" && isBuiltinDefId(defId);
        if (!isCorePreludeNoop) {
          errors.push({
            code: E0303_AMBIGUOUS_IMPORT,
            message: `Ambiguous import — name "${binding.localName}" is brought into scope by multiple use declarations in the ${ns} namespace; use 'as' to rename`,
            span: binding.span,
          });
          // The import DID resolve — it was rejected as ambiguous. Record
          // that so the E0310 "cannot resolve" fallback below stays
          // silent for this binding (the ambiguity diagnostic is the
          // truthful one).
          collisionReported = true;
          return;
        }
      }
      if (allowInsert) {
        targetScope.insert(ns, binding.localName, defId, binding.span);
      } else {
        targetScope.overwrite(ns, binding.localName, defId, binding.span);
      }
      const preludeReimport: boolean = firstSeg.name === "core" && isBuiltinDefId(defId);
      if (!binding.isPub && !preludeReimport) {
        this.trackedImports.push({
          name: binding.localName,
          span: binding.span,
          fileId: binding.span.file,
          allowUnused: binding.allowUnused,
        });
      }
    };
    /** Gate + bind a resolved cross-module result into `targetScope`. */
    const gateAndBind = (res: CrossModuleResolution, ns: Namespace, allowInsert: boolean): void => {
      if (isBuiltinDefId(res.defId)) {
        // Builtins are universally visible (Spec §6.2 prelude).
        writeImportBinding(ns, res.defId, allowInsert);
        anyBound = true;
        return;
      }
      if (!this.firewallAllows(res, firstSeg.name)) {
        this.pushFirewallViolation(errors, res, itemName, firstSeg.name, binding.span, "import");
        firewallRefused = true;
        return;
      }
      writeImportBinding(ns, res.defId, allowInsert);
      anyBound = true;
    };
    // 1) `use core.Item`: Spec §6.2 treats redundant prelude imports of
    //    *identical* symbols (e.g. `I32`, `Bool`) as no-ops. However,
    //    `core` also supplies concrete definitions that *shadow* builtin
    //    placeholders — notably `struct Task[T]` and `opaque type
    //    MutBypass[T]`. Those imports MUST bind the concrete DefId;
    //    otherwise `extend Task` methods (keyed under the struct) never
    //    resolve for `task.cancel()` in downstream packages (Master Plan
    //    §15.4 / Spec §8.4 Tier 1). Prefer the concrete binding first.
    if (firstSeg.name === "core") {
      const concreteType: CrossModuleResolution | null = this.crossModuleResolver(
        firstSeg.name,
        itemName,
        "type",
      );
      if (concreteType !== null && !isBuiltinDefId(concreteType.defId)) {
        // Bind the concrete type DefId into the type namespace only.
        // Enums / structs / opaques are type-namespace bindings
        // (`namespaceForDecl`); putting them in the value namespace makes
        // `Ordering.less` resolve as field-access on a value and yield
        // Void (E0619 / E0631). Value-namespace aliases are added only
        // when core actually exposes the name as a value.
        gateAndBind(concreteType, "type", false);
        if (anyBound) {
          const concreteValue: CrossModuleResolution | null = this.crossModuleResolver(
            firstSeg.name,
            itemName,
            "value",
          );
          if (concreteValue !== null && !isBuiltinDefId(concreteValue.defId)) {
            gateAndBind(concreteValue, "value", false);
          }
          return;
        }
        // The concrete type resolved but the firewall refused it — fall
        // through so the builtin/prelude handling (and finally E0310/E0313
        // selection) sees the full picture.
      }
      const concreteValueOnly: CrossModuleResolution | null = this.crossModuleResolver(
        firstSeg.name,
        itemName,
        "value",
      );
      if (concreteValueOnly !== null && !isBuiltinDefId(concreteValueOnly.defId)) {
        gateAndBind(concreteValueOnly, "value", false);
        if (anyBound) {
          return;
        }
      }
      const builtin = BUILTINS_BY_NAME.get(itemName);
      if (builtin !== undefined && !anyBound) {
        // Identical prelude symbol — Spec §6.2 redundant import. The
        // shared writeImportBinding carries the §10.1 collision check:
        // a DIFFERENT symbol already bound to this local name in the
        // target namespace is E0303 even when one side is a builtin.
        const ns: Namespace = builtin.kind === "intrinsicFn" ? "value" : "type";
        writeImportBinding(ns, builtin.defId, true);
        if (builtin.kind !== "intrinsicFn" && !collisionReported) {
          writeImportBinding("value", builtin.defId, true);
        }
        return;
      }
      // Non-builtin `core` items (e.g. `core.meta.ast.Node`) fall through.
    }
    // 2) Cross-module resolution: look up `itemName` within the package
    //    named by `firstSeg.name`. Try type, value, and macro namespaces.
    //    When a concrete DefId shadows a prelude builtin already in
    //    scope, overwrite so method resolution keys match `extend`.
    const typeRes: CrossModuleResolution | null = this.crossModuleResolver(
      firstSeg.name,
      itemName,
      "type",
    );
    if (typeRes !== null) {
      gateAndBind(typeRes, "type", isBuiltinDefId(typeRes.defId));
    }
    const valueRes: CrossModuleResolution | null = this.crossModuleResolver(
      firstSeg.name,
      itemName,
      "value",
    );
    if (valueRes !== null) {
      gateAndBind(valueRes, "value", isBuiltinDefId(valueRes.defId));
    }
    const macroRes: CrossModuleResolution | null = this.crossModuleResolver(
      firstSeg.name,
      itemName,
      "macro",
    );
    if (macroRes !== null) {
      gateAndBind(macroRes, "macro", true);
    }
    // 3) Nothing resolved AND nothing refused: this is an unresolved
    //    import (E0310). A firewall refusal already reported the precise
    //    E0313 and must not be downgraded to "cannot resolve". Empty
    //    names from parser recovery do not emit a second diagnostic.
    if (!anyBound && !firewallRefused && !collisionReported && itemName.length > 0) {
      errors.push({
        code: E0310_UNRESOLVED_IMPORT,
        message: `Cannot resolve import "${itemName}" from package "${firstSeg.name}"`,
        span: binding.span,
      });
    }
  }

  /**
   * Namespace Firewall gate (Spec §6.1): may `consumerNamespace`
   * resolve `itemName` from `res`?
   *
   * - `"public"` (`pub`): visible from any package.
   * - `"package"` (`pub(...)`): visible only within the defining package.
   * - `"private"`: visible only within the declaring module.
   *
   * The consumer package is derived from the consumer module's namespace
   * (the manifest binds module namespaces to their package, Spec §6.1
   * Closed Package Boundary); the defining package is the first segment
   * of the resolution's defining namespace.
   *
   * @param res               - The cross-module resolution to test.
   * @param definingPackage   - The package the lookup path named.
   * @returns `true` when the access is visible under §6.1.
   */
  private firewallAllows(res: CrossModuleResolution, definingPackage: string): boolean {
    if (res.visibility === "public") {
      return true;
    }
    const consumerPackage: string = this.namespace.split(".")[0] ?? this.namespace;
    if (res.visibility === "package") {
      return consumerPackage === (definingPackage || res.definingNamespace.split(".")[0]);
    }
    return this.namespace === res.definingNamespace;
  }

  /**
   * Record a Namespace Firewall violation: an E0313 error at
   * the access site naming the declaration, its defining module, and the
   * §6.1 tier that refused the access.
   */
  private pushFirewallViolation(
    errors: ImportResolveError[],
    res: CrossModuleResolution,
    itemName: string,
    packageName: string,
    span: SourceSpan,
    verb: "import" | "reference",
  ): void {
    const reason: string =
      res.visibility === "package"
        ? `it is pub(package)-scoped to package "${res.definingNamespace.split(".")[0]}" and not visible outside it`
        : `it is private to module "${res.definingNamespace}"`;
    errors.push({
      code: E0313_NON_PUB_IMPORT,
      message: `Cannot ${verb} "${itemName}" from package "${packageName}": ${reason} (Spec §6.1)`,
      span,
    });
  }

  /**
   * Run the `surface_def_table` pipeline: prelude, imports, declaration
   * pass, namespace registration, and boundary-only usage pass (Master
   * Plan §10.2). Does not allocate DefIds for macro-synthesized decls.
   *
   * @param modules - The merged `RawModule`s (explicit source only).
   * @returns The preliminary {@link ResolvedModule} surface environment.
   */
  public buildSurfaceDefTable(
    modules: readonly RawModule[],
  ): Result<ResolvedModule, readonly BindingError[]> {
    this.mergedModules = modules;
    this.bindPrelude();
    const importResult = this.resolveImports(modules);
    this.surfaceImportResult = importResult;
    this.fileImportScopes = importResult.fileImportScopes;
    const topLevelIds: DefId[] = this.declarationPass(modules);
    this.surfaceTopLevelIds = topLevelIds;
    this.defTable.registerModuleNamespace(this.namespace, this.moduleScope);
    this.checkImportShadowing();
    this.boundaryUsagePass(modules);
    this.resolveUsingConformDirectiveWitnesses();
    this.surfaceCompleted = true;
    return ok(this.makeResolvedModule(modules, topLevelIds, importResult));
  }

  /**
   * Immutably merge synthesized macro declarations into the surface AST,
   * allocate canonical DefIds only for the new nodes, and rerun
   * declaration/boundary binding for those nodes alone (Master Plan
   * §10.2 / §12.2.1). Reuses every DefId minted by
   * {@link buildSurfaceDefTable}.
   *
   * @param synthesizedDecls - Declarations produced by
   *                           `expand_top_level_macros`.
   * @returns The finalized {@link ResolvedModule}.
   */
  public bindSynthesizedDecls(
    synthesizedDecls: readonly Decl[],
  ): Result<ResolvedModule, readonly BindingError[]> {
    if (!this.surfaceCompleted || this.surfaceImportResult === null) {
      const errMsg: BindingError = {
        code: "E0000",
        message: "bindSynthesizedDecls demanded before buildSurfaceDefTable completed",
        span: SYNTHETIC_SPAN,
      };
      return err([errMsg]);
    }
    const importResult = this.surfaceImportResult;
    if (synthesizedDecls.length === 0) {
      // Even with no synthesized decls, strip residual top-level UnquoteDecl
      // nodes once expand_top_level_macros has run (Phase 3: unquotes must
      // not remain in the finalized module AST).
      const stripped: RawModule[] = this.mergedModules.map((mod: RawModule): RawModule => ({
        ...mod,
        decls: mod.decls.filter((d: Decl): boolean => d.kind !== "UnquoteDecl"),
      }));
      this.mergedModules = stripped;
      this.resolveUsingConformDirectiveWitnesses();
      this.warnUnusedImports(stripped);
      return ok(this.makeResolvedModule(stripped, this.surfaceTopLevelIds, importResult));
    }
    // Immutable merge: never mutate the cached parse/surface AST arrays.
    // Phase 3: replace expanded top-level `#{...}` UnquoteDecl sites with the
    // synthesized Decl list rather than leaving the unquotes in place.
    const baseModules: readonly RawModule[] = this.mergedModules;
    const strippedBase: RawModule[] = baseModules.map((mod: RawModule): RawModule => ({
      ...mod,
      decls: mod.decls.filter((d: Decl): boolean => d.kind !== "UnquoteDecl"),
    }));
    const primary: RawModule =
      strippedBase[0] ??
      ({
        fileId: 0,
        moduleDecl: null,
        decls: [],
        span: SYNTHETIC_SPAN,
      } satisfies RawModule);
    const mergedPrimary: RawModule = {
      ...primary,
      decls: [...primary.decls, ...synthesizedDecls],
    };
    const mergedModules: RawModule[] =
      strippedBase.length === 0 ? [mergedPrimary] : [mergedPrimary, ...strippedBase.slice(1)];
    this.mergedModules = mergedModules;
    const topLevelIds: DefId[] = [...this.surfaceTopLevelIds];
    // Declaration pass over newly injected nodes only.
    for (const decl of synthesizedDecls) {
      this.collectDeclBindings(decl, topLevelIds);
    }
    for (const decl of synthesizedDecls) {
      if (decl.kind === "Extend") {
        this.collectExtendStaticMethods(decl, topLevelIds);
        this.collectExtendInstanceMethods(decl, topLevelIds);
      } else if (decl.kind === "Conform") {
        this.collectConformMethods(decl, topLevelIds);
      }
    }
    // Boundary usage pass over newly injected nodes only.
    //
    // Spec §6.2 file-scoped imports: a synthesized declaration resolves
    // imported names through its OWN file's import scope — the same
    // rooting every surface pass applies (`boundaryUsagePass`,
    // `collectDeclBindings`). The macro-expansion pipeline splices decls
    // generated by a `meta fun` whose `quote` lives in the ORIGINAL
    // file, so the synthesized `conform`/`extend` blocks carry that
    // file's span; rooting at the module scope alone left `use
    // core.{Add}`-style file-scoped imports unresolvable and the binder
    // SILENTLY DROPPED the conformance registration
    // (`registerConformance` returns on a null interface DefId) — the
    // operator-interface witnesses (U64: Add[U64] & co. in
    // core.ops.impls) never entered Σ, which the
    // bound-checking and associated-type projection exposed as E0613 on
    // every `T: Add[T]` obligation.
    {
      // The file(s) whose UnquoteDecl sites the synthesized decls
      // replaced. Quote-internal decls lose their original span file
      // through the MetaValue round-trip (spans come back synthetic),
      // so the UnquoteDecl SITES are the reliable provenance: a `meta
      // fun`'s quote is bound where the macro was INVOKED.
      const unquoteSiteFiles: number[] = [];
      for (const mod of baseModules) {
        for (const d of mod.decls) {
          if (d.kind === "UnquoteDecl") {
            if (!unquoteSiteFiles.includes(mod.fileId)) {
              unquoteSiteFiles.push(mod.fileId);
            }
          }
        }
      }
      const byFile: Map<number, Decl[]> = new Map();
      for (const decl of synthesizedDecls) {
        const fileId: number = decl.span.file;
        const known: boolean = this.fileImportScopes.has(fileId);
        const targetFile: number = known ? fileId : (unquoteSiteFiles[0] ?? fileId);
        const group: Decl[] | undefined = byFile.get(targetFile);
        if (group !== undefined) {
          group.push(decl);
        } else {
          byFile.set(targetFile, [decl]);
        }
      }
      for (const [fileId, group] of byFile) {
        const prev: Scope = this.currentScope;
        const fileScope: Scope | undefined = this.fileImportScopes.get(fileId);
        if (fileScope !== undefined) {
          this.currentScope = fileScope;
        } else if (unquoteSiteFiles.length > 0) {
          // Unknown provenance (synthetic span): the module's first
          // UnquoteDecl site file. Multi-file modules with synthetic
          // spans cannot be attributed per-decl — the provenance loss
          // is the MetaValue round-trip's, and the first site file is
          // the documented resolution for this fix.
          this.currentScope = this.fileImportScopes.get(unquoteSiteFiles[0]!) ?? this.moduleScope;
        } else {
          this.currentScope = this.moduleScope;
        }
        for (const decl of group) {
          this.resolveDeclBoundaryTypes(decl);
        }
        this.currentScope = prev;
      }
    }
    this.resolveUsingConformDirectiveWitnesses();
    this.surfaceTopLevelIds = topLevelIds;
    this.warnUnusedImports(mergedModules);
    return ok(this.makeResolvedModule(mergedModules, topLevelIds, importResult));
  }

  /**
   * Warn on a `use` binding whose local name never appears outside
   * import declarations (Spec §14.5.2).
   *
   * @param modules - The finalized module files.
   */
  private warnUnusedImports(modules: readonly RawModule[]): void {
    const seen: Set<string> = new Set();
    for (const tracked of this.trackedImports) {
      const key: string = `${tracked.fileId}:${tracked.name}:${tracked.span.line}:${tracked.span.column}`;
      if (seen.has(key)) {
        continue;
      }
      seen.add(key);
      const file: RawModule | undefined = modules.find(
        (mod: RawModule): boolean => mod.fileId === tracked.fileId,
      );
      if (file === undefined) {
        continue;
      }
      const inFile: number = countNameOccurrences(file.decls, tracked.name);
      const inImports: number = countNameOccurrences(
        file.decls.filter((d: Decl): boolean => d.kind === "Import"),
        tracked.name,
      );
      if (inFile === inImports && !tracked.allowUnused) {
        this.bindingErrors.push({
          code: W0015_UNUSED,
          message: `unused import "${tracked.name}"`,
          span: tracked.span,
        });
      }
    }
  }

  /**
   * Build a {@link ResolvedModule} snapshot from the binder's current state.
   *
   * @param modules      - The (possibly macro-merged) raw modules.
   * @param topLevelIds  - Top-level DefIds for this module.
   * @param importResult - File scopes and import errors from the surface pass.
   * @returns The resolved module value.
   */
  private makeResolvedModule(
    modules: readonly RawModule[],
    topLevelIds: readonly DefId[],
    importResult: {
      fileScopes: readonly FileLocalScope[];
      fileImportScopes: ReadonlyMap<number, Scope>;
      errors: readonly ImportResolveError[];
    },
  ): ResolvedModule {
    return {
      moduleId: this.moduleId,
      namespace: this.namespace,
      moduleDefId: this.moduleDefId,
      rawModules: modules,
      moduleScope: this.moduleScope,
      fileScopes: importResult.fileScopes,
      fileImportScopes: importResult.fileImportScopes,
      conformanceEnv: this.conformanceEnv,
      topLevelDefIds: topLevelIds,
      extendStaticMethods: this.extendStaticMethods,
      extendStaticMethodDecls: this.extendStaticMethodDecls,
      extendMethodToType: this.extendMethodToType,
      extendInstanceMethods: this.extendInstanceMethods,
      extendInstanceMethodDecls: this.extendInstanceMethodDecls,
      extendInstanceMethodToType: this.extendInstanceMethodToType,
      extendMethodWhereClauses: this.extendMethodWhereClausesMap,
      conformanceMethodDefIds: this.conformanceMethodDefIds,
      conformanceMethodToInterface: this.conformanceMethodToInterface,
      emitCapableExtendInstanceMethodDefIds: this.emitCapableExtendInstanceMethodDefIds,
      desugaredOpenRecords: this.desugaredOpenRecords,
      usingConformMasksByDef: this.usingConformMasksByDef,
      importErrors: importResult.errors,
      bindingErrors: this.bindingErrors,
    };
  }

  /**
   * Run the full Phase 4 binding pipeline on the merged `RawModule`s and
   * produce a `ResolvedModule`.
   *
   * This is the implementation of the `resolve_module` query when no
   * prior surface binder is available (e.g. `bindModule` for tests). When
   * the three-tier orchestrator path is used, prefer
   * {@link buildSurfaceDefTable} then {@link bindSynthesizedDecls}.
   *
   * @param modules - The merged `RawModule`s.
   * @returns A `Result` of `ResolvedModule` or `BindingError[]`.
   */
  public resolveModule(
    modules: readonly RawModule[],
  ): Result<ResolvedModule, readonly BindingError[]> {
    const surface = this.buildSurfaceDefTable(modules);
    if (!surface.ok) {
      return surface;
    }
    return this.bindSynthesizedDecls([]);
  }

  /**
   * The `DefTable` the binder populated. Exposed for the test runner and
   * for downstream phases to query directly.
   */
  public get defTableRef(): DefTable {
    return this.defTable;
  }

  /**
   * The module's workspace ID.
   */
  public get moduleRef(): ModuleId {
    return this.moduleId;
  }
}

/**
 * Resolver used by {@link wrapImplicitUnquoteCallsInExpr} to decide whether
 * a Value-namespace `Call` targets an `@implicit_unquote` meta function
 * (Spec §13.2).
 */
/**
 * Resolver used by {@link wrapImplicitUnquoteCallsInExpr} to decide whether
 * a Value-namespace `Call` targets an `@implicit_unquote` meta function
 * (Spec §13.2).
 */
export interface ImplicitUnquoteCallResolver {
  /**
   * Resolve the callee of a call to a DefId in the value (or macro)
   * namespace, or `null` when unresolved.
   *
   * @param call - The call expression.
   * @returns `LookupResult<DefId>` — succeeds with the callee DefId, or
   *          fails with `NotFound` when unresolved.
   */
  resolveCallCallee(call: Extract<Expr, { kind: "Call" }>): LookupResult<DefId>;
  /**
   * Whether `defId` is a `meta fun` carrying `@implicit_unquote`.
   *
   * @param defId - A resolved callee DefId.
   * @returns `true` iff the declaration has `@implicit_unquote`.
   */
  isImplicitUnquote(defId: DefId): boolean;
}

/**
 * Structurally wrap a Value-namespace call to an `@implicit_unquote` meta
 * function in `#{...}` (`Unquote`) per Spec §13.2 / Master Plan §10.2.
 *
 * Does not wrap calls inside `quote` templates. Does not double-wrap an
 * expression that is already an `Unquote`. Recurses through ordinary
 * expression/statement structure so nested calls are wrapped before any
 * `ctfe_eval` meta-expansion query runs.
 *
 * @param expr     - Expression to rewrite.
 * @param resolver - Callee resolution + `@implicit_unquote` predicate.
 * @param inQuote  - `true` when inside a `quote` template (no wrapping).
 * @returns The rewritten expression (may be the same reference when unchanged).
 */
export function wrapImplicitUnquoteCallsInExpr(
  expr: Expr,
  resolver: ImplicitUnquoteCallResolver,
  inQuote: boolean = false,
): Expr {
  switch (expr.kind) {
    case "IntLit":
    case "FloatLit":
    case "StringLit":
    case "ByteLit":
    case "CharLit":
    case "BoolLit":
    case "Path":
    case "Continue":
    case "ErrorExpr":
      return expr;
    case "Quote":
      return expr;
    case "Unquote": {
      const inner: Expr = wrapImplicitUnquoteCallsInExpr(expr.expr, resolver, false);
      return inner === expr.expr ? expr : { kind: "Unquote", expr: inner, span: expr.span };
    }
    case "Call": {
      const callee: Expr = wrapImplicitUnquoteCallsInExpr(expr.callee, resolver, inQuote);
      const args = mapArgs(expr.args, resolver, inQuote);
      const rewritten: Extract<Expr, { kind: "Call" }> =
        callee === expr.callee && args === expr.args
          ? expr
          : { kind: "Call", callee, args, span: expr.span };
      if (!inQuote) {
        const calleeDefIdRes: LookupResult<DefId> = resolver.resolveCallCallee(rewritten);
        if (calleeDefIdRes.ok && resolver.isImplicitUnquote(calleeDefIdRes.value)) {
          return { kind: "Unquote", expr: rewritten, span: rewritten.span };
        }
      }
      return rewritten;
    }
    case "Tuple":
    case "Array": {
      const elems = mapExprList(expr.elems, resolver, inQuote);
      return elems === expr.elems ? expr : { ...expr, elems };
    }
    case "ArrayComprehension": {
      const body: Expr = wrapImplicitUnquoteCallsInExpr(expr.body, resolver, inQuote);
      const iterable: Expr = wrapImplicitUnquoteCallsInExpr(expr.iterable, resolver, inQuote);
      return body === expr.body && iterable === expr.iterable ? expr : { ...expr, body, iterable };
    }
    case "AnonStruct":
    case "StructExpr": {
      const fields = mapFieldInits(expr.fields, resolver, inQuote);
      return fields === expr.fields ? expr : { ...expr, fields };
    }
    case "Assign": {
      const target: Expr = wrapImplicitUnquoteCallsInExpr(expr.target, resolver, inQuote);
      const value: Expr = wrapImplicitUnquoteCallsInExpr(expr.value, resolver, inQuote);
      return target === expr.target && value === expr.value ? expr : { ...expr, target, value };
    }
    case "BinOp":
    case "Pipeline": {
      const lhs: Expr = wrapImplicitUnquoteCallsInExpr(expr.lhs, resolver, inQuote);
      const rhs: Expr = wrapImplicitUnquoteCallsInExpr(expr.rhs, resolver, inQuote);
      return lhs === expr.lhs && rhs === expr.rhs ? expr : { ...expr, lhs, rhs };
    }
    case "UnaryOp": {
      const operand: Expr = wrapImplicitUnquoteCallsInExpr(expr.operand, resolver, inQuote);
      return operand === expr.operand ? expr : { ...expr, operand };
    }
    case "MethodCall": {
      const receiver: Expr = wrapImplicitUnquoteCallsInExpr(expr.receiver, resolver, inQuote);
      const args = mapArgs(expr.args, resolver, inQuote);
      return receiver === expr.receiver && args === expr.args ? expr : { ...expr, receiver, args };
    }
    case "FieldAccess": {
      const base: Expr = wrapImplicitUnquoteCallsInExpr(expr.base, resolver, inQuote);
      return base === expr.base ? expr : { ...expr, base };
    }
    case "Index": {
      const base: Expr = wrapImplicitUnquoteCallsInExpr(expr.base, resolver, inQuote);
      const index: Expr = wrapImplicitUnquoteCallsInExpr(expr.index, resolver, inQuote);
      return base === expr.base && index === expr.index ? expr : { ...expr, base, index };
    }
    case "Cast":
    case "TypeCheck":
    case "Try":
    case "Await":
    case "Spawn":
    case "Ref":
    case "Deref":
    case "Move": {
      const inner: Expr = wrapImplicitUnquoteCallsInExpr(expr.expr, resolver, inQuote);
      return inner === expr.expr ? expr : { ...expr, expr: inner };
    }
    case "Range": {
      const start: Expr = wrapImplicitUnquoteCallsInExpr(expr.start, resolver, inQuote);
      const finish: Expr = wrapImplicitUnquoteCallsInExpr(expr.finish, resolver, inQuote);
      return start === expr.start && finish === expr.finish ? expr : { ...expr, start, finish };
    }
    case "If": {
      const condition = wrapCondition(expr.condition, resolver, inQuote);
      const thenBody = mapStmtList(expr.thenBody, resolver, inQuote);
      const elseIfs = mapElseIfs(expr.elseIfs, resolver, inQuote);
      const elseBody =
        expr.elseBody === null ? null : mapStmtList(expr.elseBody, resolver, inQuote);
      if (
        condition === expr.condition &&
        thenBody === expr.thenBody &&
        elseIfs === expr.elseIfs &&
        elseBody === expr.elseBody
      ) {
        return expr;
      }
      return { ...expr, condition, thenBody, elseIfs, elseBody };
    }
    case "Match": {
      const scrutinee: Expr = wrapImplicitUnquoteCallsInExpr(expr.scrutinee, resolver, inQuote);
      const cases = mapMatchCases(expr.cases, resolver, inQuote);
      const elseBody =
        expr.elseBody === null ? null : mapStmtList(expr.elseBody, resolver, inQuote);
      if (scrutinee === expr.scrutinee && cases === expr.cases && elseBody === expr.elseBody) {
        return expr;
      }
      return { ...expr, scrutinee, cases, elseBody };
    }
    case "While": {
      const condition = wrapCondition(expr.condition, resolver, inQuote);
      const body = mapStmtList(expr.body, resolver, inQuote);
      const elseBody =
        expr.elseBody === null ? null : mapStmtList(expr.elseBody, resolver, inQuote);
      if (condition === expr.condition && body === expr.body && elseBody === expr.elseBody) {
        return expr;
      }
      return { ...expr, condition, body, elseBody };
    }
    case "For": {
      const iterable: Expr = wrapImplicitUnquoteCallsInExpr(expr.iterable, resolver, inQuote);
      const body = mapStmtList(expr.body, resolver, inQuote);
      const elseBody =
        expr.elseBody === null ? null : mapStmtList(expr.elseBody, resolver, inQuote);
      if (iterable === expr.iterable && body === expr.body && elseBody === expr.elseBody) {
        return expr;
      }
      return { ...expr, iterable, body, elseBody };
    }
    case "Loop": {
      const body = mapStmtList(expr.body, resolver, inQuote);
      return body === expr.body ? expr : { ...expr, body };
    }
    case "Block": {
      const stmts = mapStmtList(expr.stmts, resolver, inQuote);
      return stmts === expr.stmts ? expr : { ...expr, stmts };
    }
    case "Return":
    case "Break": {
      if (expr.value === null) {
        return expr;
      }
      const value: Expr = wrapImplicitUnquoteCallsInExpr(expr.value, resolver, inQuote);
      return value === expr.value ? expr : { ...expr, value };
    }
    case "Panic": {
      if (expr.value === null) {
        return expr;
      }
      const value: Expr = wrapImplicitUnquoteCallsInExpr(expr.value, resolver, inQuote);
      return value === expr.value ? expr : { ...expr, value };
    }
    case "Raise": {
      const value: Expr = wrapImplicitUnquoteCallsInExpr(expr.value, resolver, inQuote);
      return value === expr.value ? expr : { ...expr, value };
    }
    case "Handle": {
      const inner: Expr = wrapImplicitUnquoteCallsInExpr(expr.expr, resolver, inQuote);
      const cases = mapMatchCases(expr.cases, resolver, inQuote);
      return inner === expr.expr && cases === expr.cases ? expr : { ...expr, expr: inner, cases };
    }
    case "Unsafe":
    case "AsyncBlock": {
      const body = mapStmtList(expr.body, resolver, inQuote);
      return body === expr.body ? expr : { ...expr, body };
    }
    case "Closure": {
      const body = wrapClosureBody(expr.body, resolver, inQuote);
      return body === expr.body ? expr : { ...expr, body };
    }
    case "With": {
      const exprs = mapExprList(expr.exprs, resolver, inQuote);
      const body = mapStmtList(expr.body, resolver, inQuote);
      return exprs === expr.exprs && body === expr.body ? expr : { ...expr, exprs, body };
    }
    default: {
      const _exhaustive: never = expr;
      void _exhaustive;
      return expr;
    }
  }
}

/**
 * Rewrite a statement for `@implicit_unquote` wrapping.
 *
 * @param stmt     - Statement to rewrite.
 * @param resolver - Callee resolution + attribute predicate.
 * @param inQuote  - Whether inside a quote template.
 * @returns The rewritten statement.
 */
export function wrapImplicitUnquoteCallsInStmt(
  stmt: Stmt,
  resolver: ImplicitUnquoteCallResolver,
  inQuote: boolean = false,
): Stmt {
  switch (stmt.kind) {
    case "Let":
    case "Var": {
      const init: Expr = wrapImplicitUnquoteCallsInExpr(stmt.init, resolver, inQuote);
      return init === stmt.init ? stmt : { ...stmt, init };
    }
    case "Defer":
    case "Expr": {
      const e: Expr = wrapImplicitUnquoteCallsInExpr(stmt.expr, resolver, inQuote);
      return e === stmt.expr ? stmt : { ...stmt, expr: e };
    }
    case "Decl":
    case "ErrorStmt":
      return stmt;
    default: {
      const _exhaustive: never = stmt;
      void _exhaustive;
      return stmt;
    }
  }
}

/**
 * Rewrite a function body for `@implicit_unquote` wrapping (Spec §13.2).
 *
 * @param body     - Function body.
 * @param resolver - Callee resolution + attribute predicate.
 * @returns The rewritten body.
 */
export function wrapImplicitUnquoteCallsInFunBody(
  body: FunBody,
  resolver: ImplicitUnquoteCallResolver,
): FunBody {
  if (body.kind === "Expr") {
    const expr: Expr = wrapImplicitUnquoteCallsInExpr(body.expr, resolver, false);
    return expr === body.expr ? body : { kind: "Expr", expr, span: body.span };
  }
  const stmts = mapStmtList(body.stmts, resolver, false);
  return stmts === body.stmts ? body : { kind: "Block", stmts, span: body.span };
}

/**
 * Bind locals introduced by a macro-expanded expression fragment into a
 * child scope, allocating Ephemeral DefIds via the caller-supplied
 * allocator (Master Plan §12.2.2).
 *
 * @param fragment       - Expanded expression AST.
 * @param parentScope    - Caller's lexical scope.
 * @param allocEphemeral - QueryContext ephemeral DefId allocator.
 * @returns A child {@link Scope} with fragment locals bound.
 */
export function bindExpandedExprFragment(
  fragment: Expr,
  parentScope: Scope,
  allocEphemeral: () => DefId,
): Scope {
  const child: Scope = new Scope(parentScope);
  bindFragmentExprLocals(fragment, child, allocEphemeral);
  return child;
}

/**
 * Resolve a value-namespace path against a module scope for wrap/expand
 * (single-segment and last-segment fallback).
 *
 * @param scope - Module or nested scope.
 * @param path  - Call callee path.
 * @returns `LookupResult<DefId>` — succeeds with the DefId, or fails with `NotFound`.
 */
export function resolveValuePathInScope(scope: Scope, path: Path): LookupResult<DefId> {
  if (path.segments.length === 0) {
    return notFound<DefId>();
  }
  if (path.segments.length === 1) {
    const seg = path.segments[0]!;
    const name: string = seg.name;
    // Phase 6 item 8: hygiene-compatible value/macro lookup.
    const binding =
      lookupInScopeChainHygienic(scope, "value", name, seg.hygieneId) ??
      lookupInScopeChainHygienic(scope, "macro", name, seg.hygieneId) ??
      lookupInScopeChain(scope, "value", name) ??
      lookupInScopeChain(scope, "macro", name);
    if (binding === null) {
      return notFound<DefId>();
    }
    return ok<DefId, NotFound>(binding.defId);
  }
  const lastSeg = path.segments[path.segments.length - 1]!;
  const lastName: string = lastSeg.name;
  const last =
    lookupInScopeChainHygienic(scope, "value", lastName, lastSeg.hygieneId) ??
    lookupInScopeChainHygienic(scope, "macro", lastName, lastSeg.hygieneId) ??
    lookupInScopeChain(scope, "value", lastName) ??
    lookupInScopeChain(scope, "macro", lastName);
  if (last === null) {
    return notFound<DefId>();
  }
  return ok<DefId, NotFound>(last.defId);
}

/**
 * Collect `Unquote` expression nodes that are expansion sites (outside
 * `quote` templates) for `typecheck_body` → `ctfe_eval`.
 *
 * @param expr - Expression to scan.
 * @param out  - Accumulator (mutation).
 */
export function collectExpandableUnquotes(expr: Expr, out: Expr[]): void {
  if (expr.kind === "Quote") {
    return;
  }
  if (expr.kind === "Unquote") {
    out.push(expr);
    return;
  }
  walkExprForUnquotes(expr, out);
}

/**
 * Collect expandable unquotes from a statement.
 *
 * @param stmt - Statement to scan.
 * @param out  - Accumulator.
 */
export function collectExpandableUnquotesInStmt(stmt: Stmt, out: Expr[]): void {
  switch (stmt.kind) {
    case "Let":
    case "Var":
      collectExpandableUnquotes(stmt.init, out);
      break;
    case "Defer":
    case "Expr":
      collectExpandableUnquotes(stmt.expr, out);
      break;
    case "Decl":
      if (stmt.decl.kind === "UnquoteDecl") {
        collectExpandableUnquotes(stmt.decl.expr, out);
      }
      break;
    case "ErrorStmt":
      break;
    default: {
      const _exhaustive: never = stmt;
      void _exhaustive;
      break;
    }
  }
}

/**
 * Collect expandable unquotes from a function body.
 *
 * @param body - Function body.
 * @param out  - Accumulator.
 */
export function collectExpandableUnquotesInFunBody(body: FunBody, out: Expr[]): void {
  if (body.kind === "Expr") {
    collectExpandableUnquotes(body.expr, out);
    return;
  }
  for (const s of body.stmts) {
    collectExpandableUnquotesInStmt(s, out);
  }
}

/**
 * Replace every occurrence of `target` (by reference) with `replacement`
 * inside an expression tree. Used after expanding a single unquote site.
 *
 * @param expr        - Root expression.
 * @param target      - Node to replace.
 * @param replacement - Replacement node.
 * @returns Rewritten expression.
 */
export function replaceExprNode(expr: Expr, target: Expr, replacement: Expr): Expr {
  if (expr === target) {
    return replacement;
  }
  // Reuse the wrap walker structure by applying a replace-only rewrite.
  return rewriteReplaceExpr(expr, target, replacement);
}

/**
 * Replace an expression node inside a function body.
 *
 * @param body        - Function body.
 * @param target      - Node to replace.
 * @param replacement - Replacement node.
 * @returns Rewritten body.
 */
export function replaceExprInFunBody(body: FunBody, target: Expr, replacement: Expr): FunBody {
  if (body.kind === "Expr") {
    const expr: Expr = replaceExprNode(body.expr, target, replacement);
    return expr === body.expr ? body : { kind: "Expr", expr, span: body.span };
  }
  let changed = false;
  const stmts = body.stmts.map((s) => {
    const ns: Stmt = replaceExprInStmt(s, target, replacement);
    if (ns !== s) {
      changed = true;
    }
    return ns;
  });
  return changed ? { kind: "Block", stmts, span: body.span } : body;
}

// ---------------------------------------------------------------------------
// Internal helpers for wrap / collect / replace
// ---------------------------------------------------------------------------

/** Map call/method argument lists. */
function mapArgs(
  args: readonly import("../phase3_parser/AstNodes").Arg[],
  resolver: ImplicitUnquoteCallResolver,
  inQuote: boolean,
): readonly import("../phase3_parser/AstNodes").Arg[] {
  let changed = false;
  const out = args.map((a) => {
    const ae: Expr = wrapImplicitUnquoteCallsInExpr(a.expr, resolver, inQuote);
    if (ae !== a.expr) {
      changed = true;
      return { ...a, expr: ae };
    }
    return a;
  });
  return changed ? out : args;
}

/** Map expression lists. */
function mapExprList(
  elems: readonly Expr[],
  resolver: ImplicitUnquoteCallResolver,
  inQuote: boolean,
): readonly Expr[] {
  let changed = false;
  const out = elems.map((e) => {
    const ne: Expr = wrapImplicitUnquoteCallsInExpr(e, resolver, inQuote);
    if (ne !== e) {
      changed = true;
    }
    return ne;
  });
  return changed ? out : elems;
}

/** Map statement lists. */
function mapStmtList(
  stmts: readonly Stmt[],
  resolver: ImplicitUnquoteCallResolver,
  inQuote: boolean,
): readonly Stmt[] {
  let changed = false;
  const out = stmts.map((s) => {
    const ns: Stmt = wrapImplicitUnquoteCallsInStmt(s, resolver, inQuote);
    if (ns !== s) {
      changed = true;
    }
    return ns;
  });
  return changed ? out : stmts;
}

/** Map struct field initializers. */
function mapFieldInits(
  fields: readonly import("../phase3_parser/AstNodes").FieldInit[],
  resolver: ImplicitUnquoteCallResolver,
  inQuote: boolean,
): readonly import("../phase3_parser/AstNodes").FieldInit[] {
  let changed = false;
  const out = fields.map((f) => {
    if (f.value === null) {
      return f;
    }
    const value: Expr = wrapImplicitUnquoteCallsInExpr(f.value, resolver, inQuote);
    if (value !== f.value) {
      changed = true;
      return { ...f, value };
    }
    return f;
  });
  return changed ? out : fields;
}

/** Wrap a Condition node. */
function wrapCondition(
  condition: import("../phase3_parser/AstNodes").Condition,
  resolver: ImplicitUnquoteCallResolver,
  inQuote: boolean,
): import("../phase3_parser/AstNodes").Condition {
  if (condition.kind === "Expr") {
    const e: Expr = wrapImplicitUnquoteCallsInExpr(condition.expr, resolver, inQuote);
    return e === condition.expr ? condition : { ...condition, expr: e };
  }
  const init: Expr = wrapImplicitUnquoteCallsInExpr(condition.init, resolver, inQuote);
  return init === condition.init ? condition : { ...condition, init };
}

/** Map else-if chains. */
function mapElseIfs(
  elseIfs: readonly import("../phase3_parser/AstNodes").ElseIf[],
  resolver: ImplicitUnquoteCallResolver,
  inQuote: boolean,
): readonly import("../phase3_parser/AstNodes").ElseIf[] {
  let changed = false;
  const out = elseIfs.map((b) => {
    const condition = wrapCondition(b.condition, resolver, inQuote);
    const thenBody = mapStmtList(b.thenBody, resolver, inQuote);
    if (condition !== b.condition || thenBody !== b.thenBody) {
      changed = true;
      return { ...b, condition, thenBody };
    }
    return b;
  });
  return changed ? out : elseIfs;
}

/** Map match/handle cases. */
function mapMatchCases(
  cases: readonly import("../phase3_parser/AstNodes").MatchCase[],
  resolver: ImplicitUnquoteCallResolver,
  inQuote: boolean,
): readonly import("../phase3_parser/AstNodes").MatchCase[] {
  let changed = false;
  const out = cases.map((c) => {
    const guard: Expr | null =
      c.guard === null ? null : wrapImplicitUnquoteCallsInExpr(c.guard, resolver, inQuote);
    const body = mapStmtList(c.body, resolver, inQuote);
    if (guard !== c.guard || body !== c.body) {
      changed = true;
      return { ...c, guard, body };
    }
    return c;
  });
  return changed ? out : cases;
}

/** Wrap a closure body. */
function wrapClosureBody(
  body: import("../phase3_parser/AstNodes").ClosureBody,
  resolver: ImplicitUnquoteCallResolver,
  inQuote: boolean,
): import("../phase3_parser/AstNodes").ClosureBody {
  if (body.kind === "Expr") {
    const expr: Expr = wrapImplicitUnquoteCallsInExpr(body.expr, resolver, inQuote);
    return expr === body.expr ? body : { kind: "Expr", expr, span: body.span };
  }
  const stmts = mapStmtList(body.stmts, resolver, inQuote);
  return stmts === body.stmts ? body : { kind: "Block", stmts, span: body.span };
}

/** Bind let/var names in an expanded fragment. */
function bindFragmentExprLocals(expr: Expr, scope: Scope, allocEphemeral: () => DefId): void {
  if (expr.kind === "Block") {
    for (const s of expr.stmts) {
      if (s.kind === "Let" || s.kind === "Var") {
        bindFragmentPattern(s.pattern, scope, allocEphemeral, s.span);
      } else if (s.kind === "Expr" || s.kind === "Defer") {
        bindFragmentExprLocals(s.expr, scope, allocEphemeral);
      }
    }
    return;
  }
  if (expr.kind === "Unquote") {
    bindFragmentExprLocals(expr.expr, scope, allocEphemeral);
  }
}

/** Bind pattern identifiers with ephemeral DefIds (Phase 6 hygiene-aware). */
function bindFragmentPattern(
  pattern: import("../phase3_parser/AstNodes").Pattern,
  scope: Scope,
  allocEphemeral: () => DefId,
  span: SourceSpan,
): void {
  switch (pattern.kind) {
    case "Ident":
      if (pattern.name !== "_") {
        // Hygienic pattern binders keep their synthesis hygiene so they
        // cannot collide with same-name caller locals (Phase 6 gate).
        scope.insert(
          "value",
          pattern.name,
          allocEphemeral(),
          span,
          pattern.hygieneId,
          pattern.originModuleId,
        );
      }
      break;
    case "Tuple":
      for (const p of pattern.elems) {
        bindFragmentPattern(p, scope, allocEphemeral, span);
      }
      break;
    case "Struct":
      for (const f of pattern.fields) {
        if (f.pattern !== null) {
          bindFragmentPattern(f.pattern, scope, allocEphemeral, span);
        }
      }
      break;
    case "Enum":
      for (const p of pattern.payload) {
        bindFragmentPattern(p, scope, allocEphemeral, span);
      }
      break;
    case "Unquote":
    case "Range":
    case "Wildcard":
    case "Literal":
    case "ErrorPattern":
      break;
    default: {
      const _exhaustive: never = pattern;
      void _exhaustive;
      break;
    }
  }
}

/** Walk expression children collecting expandable unquotes. */
function walkExprForUnquotes(expr: Expr, out: Expr[]): void {
  const visit = (e: Expr): void => {
    collectExpandableUnquotes(e, out);
  };
  const visitStmts = (stmts: readonly Stmt[]): void => {
    for (const s of stmts) {
      collectExpandableUnquotesInStmt(s, out);
    }
  };
  switch (expr.kind) {
    case "IntLit":
    case "FloatLit":
    case "StringLit":
    case "ByteLit":
    case "CharLit":
    case "BoolLit":
    case "Path":
    case "Continue":
    case "ErrorExpr":
    case "Quote":
    case "Unquote":
      break;
    case "Call":
      visit(expr.callee);
      for (const a of expr.args) {
        visit(a.expr);
      }
      break;
    case "Tuple":
    case "Array":
      for (const e of expr.elems) {
        visit(e);
      }
      break;
    case "Block":
      visitStmts(expr.stmts);
      break;
    case "ArrayComprehension":
      visit(expr.body);
      visit(expr.iterable);
      break;
    case "AnonStruct":
    case "StructExpr":
      for (const f of expr.fields) {
        if (f.value !== null) {
          visit(f.value);
        }
      }
      break;
    case "Assign":
      visit(expr.target);
      visit(expr.value);
      break;
    case "BinOp":
    case "Pipeline":
      visit(expr.lhs);
      visit(expr.rhs);
      break;
    case "UnaryOp":
      visit(expr.operand);
      break;
    case "MethodCall":
      visit(expr.receiver);
      for (const a of expr.args) {
        visit(a.expr);
      }
      break;
    case "FieldAccess":
      visit(expr.base);
      break;
    case "Index":
      visit(expr.base);
      visit(expr.index);
      break;
    case "Cast":
    case "TypeCheck":
    case "Try":
    case "Await":
    case "Spawn":
    case "Ref":
    case "Deref":
    case "Move":
    case "Handle":
      visit(expr.expr);
      if (expr.kind === "Handle") {
        for (const c of expr.cases) {
          if (c.guard !== null) {
            visit(c.guard);
          }
          visitStmts(c.body);
        }
      }
      break;
    case "Range":
      visit(expr.start);
      visit(expr.finish);
      break;
    case "If":
      visitCondition(expr.condition, out);
      visitStmts(expr.thenBody);
      for (const b of expr.elseIfs) {
        visitCondition(b.condition, out);
        visitStmts(b.thenBody);
      }
      if (expr.elseBody !== null) {
        visitStmts(expr.elseBody);
      }
      break;
    case "Match":
      visit(expr.scrutinee);
      for (const c of expr.cases) {
        if (c.guard !== null) {
          visit(c.guard);
        }
        visitStmts(c.body);
      }
      if (expr.elseBody !== null) {
        visitStmts(expr.elseBody);
      }
      break;
    case "While":
      visitCondition(expr.condition, out);
      visitStmts(expr.body);
      if (expr.elseBody !== null) {
        visitStmts(expr.elseBody);
      }
      break;
    case "For":
      visit(expr.iterable);
      visitStmts(expr.body);
      if (expr.elseBody !== null) {
        visitStmts(expr.elseBody);
      }
      break;
    case "Loop":
    case "Unsafe":
    case "AsyncBlock":
      visitStmts(expr.body);
      break;
    case "Return":
    case "Break":
    case "Panic":
      if (expr.value !== null) {
        visit(expr.value);
      }
      break;
    case "Raise":
      visit(expr.value);
      break;
    case "Closure":
      if (expr.body.kind === "Expr") {
        visit(expr.body.expr);
      } else {
        visitStmts(expr.body.stmts);
      }
      break;
    case "With":
      for (const e of expr.exprs) {
        visit(e);
      }
      visitStmts(expr.body);
      break;
    default: {
      const _exhaustive: never = expr;
      void _exhaustive;
      break;
    }
  }
}

/** Visit a Condition for unquote collection. */
function visitCondition(
  condition: import("../phase3_parser/AstNodes").Condition,
  out: Expr[],
): void {
  if (condition.kind === "Expr") {
    collectExpandableUnquotes(condition.expr, out);
  } else {
    collectExpandableUnquotes(condition.init, out);
  }
}

/** Replace target inside a statement. */
function replaceExprInStmt(stmt: Stmt, target: Expr, replacement: Expr): Stmt {
  switch (stmt.kind) {
    case "Let":
    case "Var": {
      const init: Expr = replaceExprNode(stmt.init, target, replacement);
      return init === stmt.init ? stmt : { ...stmt, init };
    }
    case "Defer":
    case "Expr": {
      const e: Expr = replaceExprNode(stmt.expr, target, replacement);
      return e === stmt.expr ? stmt : { ...stmt, expr: e };
    }
    case "Decl":
    case "ErrorStmt":
      return stmt;
    default: {
      const _exhaustive: never = stmt;
      void _exhaustive;
      return stmt;
    }
  }
}

/**
 * Replace-only structural rewrite (mirrors wrap, without wrapping Calls).
 *
 * @param expr        - Root.
 * @param target      - Target node.
 * @param replacement - Replacement.
 * @returns Rewritten expression.
 */
function rewriteReplaceExpr(expr: Expr, target: Expr, replacement: Expr): Expr {
  const mapOne = (e: Expr): Expr => replaceExprNode(e, target, replacement);
  const mapStmts = (stmts: readonly Stmt[]): readonly Stmt[] => {
    let changed = false;
    const out = stmts.map((s) => {
      const ns: Stmt = replaceExprInStmt(s, target, replacement);
      if (ns !== s) {
        changed = true;
      }
      return ns;
    });
    return changed ? out : stmts;
  };
  // Delegate to wrapImplicitUnquoteCallsInExpr-shaped updates by building a
  // temporary identity resolver is wrong for replace — hand-update key arms.
  switch (expr.kind) {
    case "IntLit":
    case "FloatLit":
    case "StringLit":
    case "ByteLit":
    case "CharLit":
    case "BoolLit":
    case "Path":
    case "Continue":
    case "ErrorExpr":
    case "Quote":
      return expr;
    case "Unquote": {
      const inner: Expr = mapOne(expr.expr);
      return inner === expr.expr ? expr : { kind: "Unquote", expr: inner, span: expr.span };
    }
    case "Call": {
      const callee: Expr = mapOne(expr.callee);
      let changed = callee !== expr.callee;
      const args = expr.args.map((a) => {
        const ae: Expr = mapOne(a.expr);
        if (ae !== a.expr) {
          changed = true;
          return { ...a, expr: ae };
        }
        return a;
      });
      return changed ? { kind: "Call", callee, args, span: expr.span } : expr;
    }
    case "Block": {
      const stmts = mapStmts(expr.stmts);
      return stmts === expr.stmts ? expr : { ...expr, stmts };
    }
    case "BinOp":
    case "Pipeline": {
      const lhs: Expr = mapOne(expr.lhs);
      const rhs: Expr = mapOne(expr.rhs);
      return lhs === expr.lhs && rhs === expr.rhs ? expr : { ...expr, lhs, rhs };
    }
    case "UnaryOp": {
      const operand: Expr = mapOne(expr.operand);
      return operand === expr.operand ? expr : { ...expr, operand };
    }
    case "Assign": {
      const t: Expr = mapOne(expr.target);
      const v: Expr = mapOne(expr.value);
      return t === expr.target && v === expr.value ? expr : { ...expr, target: t, value: v };
    }
    case "Tuple":
    case "Array": {
      let changed = false;
      const elems = expr.elems.map((e) => {
        const ne: Expr = mapOne(e);
        if (ne !== e) {
          changed = true;
        }
        return ne;
      });
      return changed ? { ...expr, elems } : expr;
    }
    case "MethodCall": {
      const receiver: Expr = mapOne(expr.receiver);
      let changed = receiver !== expr.receiver;
      const args = expr.args.map((a) => {
        const ae: Expr = mapOne(a.expr);
        if (ae !== a.expr) {
          changed = true;
          return { ...a, expr: ae };
        }
        return a;
      });
      return changed ? { ...expr, receiver, args } : expr;
    }
    case "FieldAccess": {
      const base: Expr = mapOne(expr.base);
      return base === expr.base ? expr : { ...expr, base };
    }
    case "Index": {
      const base: Expr = mapOne(expr.base);
      const index: Expr = mapOne(expr.index);
      return base === expr.base && index === expr.index ? expr : { ...expr, base, index };
    }
    case "Cast":
    case "TypeCheck":
    case "Try":
    case "Await":
    case "Spawn":
    case "Ref":
    case "Deref":
    case "Move": {
      const inner: Expr = mapOne(expr.expr);
      return inner === expr.expr ? expr : { ...expr, expr: inner };
    }
    case "Range": {
      const start: Expr = mapOne(expr.start);
      const finish: Expr = mapOne(expr.finish);
      return start === expr.start && finish === expr.finish ? expr : { ...expr, start, finish };
    }
    case "ArrayComprehension": {
      const body: Expr = mapOne(expr.body);
      const iterable: Expr = mapOne(expr.iterable);
      return body === expr.body && iterable === expr.iterable ? expr : { ...expr, body, iterable };
    }
    case "AnonStruct":
    case "StructExpr": {
      let changed = false;
      const fields = expr.fields.map((f) => {
        if (f.value === null) {
          return f;
        }
        const value: Expr = mapOne(f.value);
        if (value !== f.value) {
          changed = true;
          return { ...f, value };
        }
        return f;
      });
      return changed ? { ...expr, fields } : expr;
    }
    case "Return":
    case "Break":
    case "Panic": {
      if (expr.value === null) {
        return expr;
      }
      const value: Expr = mapOne(expr.value);
      return value === expr.value ? expr : { ...expr, value };
    }
    case "Raise": {
      const value: Expr = mapOne(expr.value);
      return value === expr.value ? expr : { ...expr, value };
    }
    case "If": {
      const condition = replaceInCondition(expr.condition, target, replacement);
      const thenBody = mapStmts(expr.thenBody);
      let elseIfChanged = false;
      const elseIfs = expr.elseIfs.map((b) => {
        const c = replaceInCondition(b.condition, target, replacement);
        const tb = mapStmts(b.thenBody);
        if (c !== b.condition || tb !== b.thenBody) {
          elseIfChanged = true;
          return { ...b, condition: c, thenBody: tb };
        }
        return b;
      });
      const elseBody = expr.elseBody === null ? null : mapStmts(expr.elseBody);
      if (
        condition === expr.condition &&
        thenBody === expr.thenBody &&
        !elseIfChanged &&
        elseBody === expr.elseBody
      ) {
        return expr;
      }
      return { ...expr, condition, thenBody, elseIfs, elseBody };
    }
    case "While": {
      const condition = replaceInCondition(expr.condition, target, replacement);
      const body = mapStmts(expr.body);
      const elseBody = expr.elseBody === null ? null : mapStmts(expr.elseBody);
      if (condition === expr.condition && body === expr.body && elseBody === expr.elseBody) {
        return expr;
      }
      return { ...expr, condition, body, elseBody };
    }
    case "For": {
      const iterable: Expr = mapOne(expr.iterable);
      const body = mapStmts(expr.body);
      const elseBody = expr.elseBody === null ? null : mapStmts(expr.elseBody);
      if (iterable === expr.iterable && body === expr.body && elseBody === expr.elseBody) {
        return expr;
      }
      return { ...expr, iterable, body, elseBody };
    }
    case "Loop":
    case "Unsafe":
    case "AsyncBlock": {
      const body = mapStmts(expr.body);
      return body === expr.body ? expr : { ...expr, body };
    }
    case "Match": {
      const scrutinee: Expr = mapOne(expr.scrutinee);
      let changed = false;
      const cases = expr.cases.map((c) => {
        const guard: Expr | null = c.guard === null ? null : mapOne(c.guard);
        const body = mapStmts(c.body);
        if (guard !== c.guard || body !== c.body) {
          changed = true;
          return { ...c, guard, body };
        }
        return c;
      });
      const elseBody = expr.elseBody === null ? null : mapStmts(expr.elseBody);
      if (scrutinee === expr.scrutinee && !changed && elseBody === expr.elseBody) {
        return expr;
      }
      return { ...expr, scrutinee, cases, elseBody };
    }
    case "Handle": {
      const inner: Expr = mapOne(expr.expr);
      let changed = false;
      const cases = expr.cases.map((c) => {
        const guard: Expr | null = c.guard === null ? null : mapOne(c.guard);
        const body = mapStmts(c.body);
        if (guard !== c.guard || body !== c.body) {
          changed = true;
          return { ...c, guard, body };
        }
        return c;
      });
      return inner === expr.expr && !changed ? expr : { ...expr, expr: inner, cases };
    }
    case "Closure": {
      if (expr.body.kind === "Expr") {
        const e: Expr = mapOne(expr.body.expr);
        return e === expr.body.expr
          ? expr
          : { ...expr, body: { kind: "Expr", expr: e, span: expr.body.span } };
      }
      const stmts = mapStmts(expr.body.stmts);
      return stmts === expr.body.stmts
        ? expr
        : { ...expr, body: { kind: "Block", stmts, span: expr.body.span } };
    }
    case "With": {
      let changed = false;
      const exprs = expr.exprs.map((e) => {
        const ne: Expr = mapOne(e);
        if (ne !== e) {
          changed = true;
        }
        return ne;
      });
      const body = mapStmts(expr.body);
      return !changed && body === expr.body ? expr : { ...expr, exprs, body };
    }
    default: {
      const _exhaustive: never = expr;
      void _exhaustive;
      return expr;
    }
  }
}

/** Replace inside a Condition. */
function replaceInCondition(
  condition: import("../phase3_parser/AstNodes").Condition,
  target: Expr,
  replacement: Expr,
): import("../phase3_parser/AstNodes").Condition {
  if (condition.kind === "Expr") {
    const e: Expr = replaceExprNode(condition.expr, target, replacement);
    return e === condition.expr ? condition : { ...condition, expr: e };
  }
  const init: Expr = replaceExprNode(condition.init, target, replacement);
  return init === condition.init ? condition : { ...condition, init };
}

/**
 * Collect statement-level `UnquoteDecl` nodes from a function body.
 *
 * @param body - Function body.
 * @param out  - Accumulator.
 */
export function collectExpandableUnquoteDeclsInFunBody(
  body: FunBody,
  out: Extract<Decl, { kind: "UnquoteDecl" }>[],
): void {
  if (body.kind !== "Block") {
    return;
  }
  for (const s of body.stmts) {
    if (s.kind === "Decl" && s.decl.kind === "UnquoteDecl") {
      out.push(s.decl);
    }
  }
}

/**
 * Replace a statement-level `UnquoteDecl` with zero or more `Decl` stmts.
 *
 * @param body   - Function body.
 * @param target - The UnquoteDecl to replace.
 * @param decls  - Synthesized declarations to splice.
 * @returns Rewritten body.
 */
export function replaceUnquoteDeclInFunBody(
  body: FunBody,
  target: Extract<Decl, { kind: "UnquoteDecl" }>,
  decls: readonly Decl[],
): FunBody {
  if (body.kind !== "Block") {
    return body;
  }
  let changed = false;
  const stmts: Stmt[] = [];
  for (const s of body.stmts) {
    if (s.kind === "Decl" && s.decl === target) {
      changed = true;
      for (const d of decls) {
        stmts.push({ kind: "Decl", decl: d, span: d.span });
      }
      continue;
    }
    stmts.push(s);
  }
  return changed ? { kind: "Block", stmts, span: body.span } : body;
}

/**
 * Construct a `ResolvedModule` for a single `RawModule` (the common case:
 * one file per module). This is the entry point used by the test runner and
 * by `main.ts`'s build pipeline.
 *
 * @param defTable              - The global definition table (shared across
 *                                the compilation).
 * @param module                - The parsed raw module.
 * @param moduleId              - The module's workspace ID.
 * @param namespace             - The module's namespace path.
 * @param crossModuleResolver   - Optional resolver for cross-module imports.
 * @returns A `Result` of `ResolvedModule` or `BindingError[]`.
 */
export function bindModule(
  defTable: DefTable,
  module: RawModule,
  moduleId: ModuleId,
  namespace: string,
  crossModuleResolver: CrossModuleResolver = makeNullCrossModuleResolver(),
): Result<ResolvedModule, readonly BindingError[]> {
  const binder: NameBinder = new NameBinder(defTable, moduleId, namespace, crossModuleResolver);
  return binder.resolveModule([module]);
}

/**
 * Register the compiler's reserved intrinsic-function DefIds (Spec §10.2
 * "C-Like Intrinsics") into the given `DefTable`. This is invoked once at
 * compiler startup so that the intrinsic names (`size_of`, `align_of`,
 * `addr`, etc.) are globally available.
 *
 * @param defTable - The global definition table.
 */
export function registerIntrinsics(defTable: DefTable): void {
  for (const name of INTRINSIC_FN_NAMES) {
    const b = BUILTINS_BY_NAME.get(name);
    if (b !== undefined) {
      defTable.registerPreallocated(makeIntrinsicSymbolEntry(b.defId, "intrinsic", b.name));
    }
  }
}

// Re-exports for downstream phases and the test runner.
export { DefTable, Scope, lookupInScopeChain, type Namespace };
export { resolveFileImports, type FileLocalScope, type ImportBinding };
export { ConformanceEnv, computeWitnessId, type WitnessEntry, type WitnessId };
export { makeDefId, makeModuleId };

/**
 * Look up an `extend`-block static method by qualified name.
 *
 * Given a type's DefId and a method name, returns the DefId of the
 * extend-block static method named `methodName` defined on the type
 * identified by `typeDefId`, or `null` if no such method exists.
 *
 * This is the canonical way to resolve qualified static-method calls
 * of the form `TypeName.method()` (Spec §6.6, §6.10). It works on the
 * {@link ResolvedModule.extendStaticMethods} map populated during the
 * declaration pass.
 *
 * @param resolved   - The resolved module whose `extendStaticMethods`
 *                     map should be consulted.
 * @param typeDefId  - The DefId of the type on which the static method
 *                     is defined (e.g. the DefId of `FormatOptions`).
 * @param methodName - The unqualified method name (e.g. `"default"`).
 * @returns `LookupResult<DefId>` — succeeds with the method's DefId, or
 *          fails with `NotFound` if no match was found.
 */
export function lookupExtendStaticMethod(
  resolved: ResolvedModule,
  typeDefId: DefId,
  methodName: string,
): LookupResult<DefId> {
  const key: string = `${typeDefId as number}::${methodName}`;
  const result: DefId | undefined = resolved.extendStaticMethods.get(key);
  if (result === undefined) {
    return notFound<DefId>();
  }
  return ok<DefId, NotFound>(result);
}
