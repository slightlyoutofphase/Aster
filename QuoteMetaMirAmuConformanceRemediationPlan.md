# Quote, Meta-MIR, and AMU Conformance Remediation Plan

## Purpose

This plan replaces the current quote/template side-table implementation with the architecture required by:

- `AsterLanguageSpecificationFinal.md` §§11.5–11.10, 14.1–14.6.5, and the quote/unquote grammar in §18.
- `AsterToCTranspilerImplementationMasterPlan.md` §§3.1–3.5, 5–6.5, 10.1–10.2, 11.1–11.3, 12.1–12.4, 13, 14.1, 14.10, and 18.1–18.5.1.

Existing implementation details are not compatibility constraints. Every conflicting path must be deleted. No phase in this plan is optional, and no item may be deferred past the final acceptance gate.

## Non-negotiable conformance rules

1. `MetaVm` and `CtfeInterpreter` execute MIR. They never interpret a source AST.
2. `ctfe_eval` demands `mir_of`; local compile-time code is typechecked and lowered just in time, while dependency compile-time code is loaded on demand from AMU Section 5.
3. A `quote do ... end` is compiled into self-contained MIR which constructs typed compiler AST handles when the MetaVM executes it.
4. `#{expr}` is ordinary compile-time MIR evaluation whose resulting typed handle or `AstList` is inserted at the exact structural splice point.
5. No AMU section contains a raw parser AST, a quote template, JSON syntax data, a process-local AST handle, a process-local table index, or a source-dependent reconstruction key.
6. AMU Section 5 always contains executable MIR for every `const fun` and `meta fun`, as well as generic and `@inline` functions.
7. AMU-only dependency meta execution must work without reading, parsing, binding, typechecking, or lowering the dependency's source.
8. Function and type references in Section 5 use the specified partitioned 32-bit Canonical ID spaces: Intrinsic, Local, and Foreign. Executable linkage never depends on negative sentinel DefIds, overloaded integer literals, session DefIds, or string-name remapping.
9. Every meta invocation receives a fresh hygiene context. Synthesized identifiers retain the macro definition's origin module, while explicitly passed syntax retains caller provenance.
10. Declaration-site visibility, call-site diagnostic spans, the 100-level synthesis-depth limit, capabilities sandboxing, meta-to-const call discipline, CTFE step limits, asynchronous yielding, determinism, taint barriers, and query-edge persistence apply identically to source-lowered and AMU-loaded meta MIR.
11. `src/libaster/core/core.meta.ast.aster` is the public Aster source API available to downstream Aster programmers writing meta functions. It is not the compiler's internal AST definition, not the quote-lowering implementation, and not a schema that must enumerate every variant in `AstNodes.ts`.
12. The compiler-internal AST is the complete discriminated-union model in `src/compiler/phase3_parser/AstNodes.ts`. Quote lowering must cover that model exhaustively without creating one compiler intrinsic per AST variant.
13. Every fallible boundary returns `Result` from `src/compiler/common/Result.ts`; diagnostics are first-class values, ordinary semantic failures are not JavaScript exceptions, and poisoned query results never reach AMU serialization.

## Current code that must be removed

The following mechanisms are non-conformant and must not survive the remediation:

- `QUOTE_SYNTH_DEFID`, `handleQuoteSynthesis`, `registerQuoteBody`, `quoteBodyTable`, quote-body indices, and every comment or test that describes that protocol.
- `QuoteBodyRegistrar`, `BorrowChecker.setQuoteBodyRegistrar`, `CfgBuilder.quoteBodyRegistrar`, and the orchestration wiring that connects them.
- The `tryMirOfAmuIntercept` exception which refuses Section 5 MIR for `meta fun`.
- The private `MirBuilder` in `CtfeInterpreter.ts`, including its FunDecl fallback, standalone expression fallback, quote lowering, global name resolver, sentinel intrinsic DefIds, MIR cache, and blocking evaluation paths.
- Temporary top-level macro DefIds, the temporary module-local `CtfeInterpreter`, and direct AST-to-MIR work inside `expand_top_level_macros`.
- `@implicit_unquote` expansion during Phase 8 MIR construction.
- Direct-call operands encoded as `Const(Int(DefId))`.
- Portable MIR linkage through `irDefTables`, qualified-name lookup, bare-name fallback, or session-DefId reconstruction.
- Quote-result heuristics such as treating a single quoted path as a `TypeNode` without using the typed expected result.
- Partial quote traversals that silently retain unsupported AST nodes, return `Unit`, leave residual `Unquote` nodes, or manufacture `Null` placeholders.
- Treating “untagged” as proof that syntax was explicitly supplied by the caller.
- Applying the root package's meta capabilities to every meta function regardless of the defining package.
- A parsed-but-unused `--profile-meta` flag and the absence of the specified AMU inspection command.

## Target architecture

### 1. One owner for quote semantics

`phase6_meta_ctfe/QuoteExpander.ts` is the sole owner of:

- Structural traversal of quoted `Decl`, `Stmt`, `Expr`, `TypeNode`, `Pattern`, declaration identifiers, parameters, generic arguments, attributes, conditions, match cases, fields, and every other nested union from `AstNodes.ts`.
- Compilation of that structure into MIR constructor operations.
- Structural placement and category validation of unquote results.
- Flat-splicing declaration `AstList` values into module/top-level declaration positions per Master Plan §12.3.
- Injecting `AstList`/`Array` sequences of expression handles into statement and expression list positions per Spec §11.6 (as required by prewritten `std.aster` macros such as `print`).
- Construction-time hygiene, origin, provenance, and call-site span assignment.
- Conversion from compiler-AST arena handles back into the typed AST fragment returned to resolution or body typechecking.

`CfgBuilder` owns general typed-AST-to-MIR control-flow construction. Its `Quote` arm delegates the complete quote node to `QuoteExpander`; it does not inspect the quote body, collect unquotes, allocate template indices, or know how quoted syntax is represented.

`MetaVm` owns MIR execution and the compiler AST arena. It does not parse quotes or walk source AST templates. It executes the constructor MIR emitted by `QuoteExpander`.

`NameBinder` and the localized body binder own AST re-entry, DefId assignment, hygiene-aware binding, and declaration-site visibility checks after MetaVM execution.

### 2. Self-contained quote constructor MIR

Implement one stable compiler-internal AST-arena construction primitive in Intrinsic Canonical-ID Space. This is a VM construction operation used by compiler-generated quote MIR; it is not a function added to `core.meta.ast.aster`.

The primitive accepts:

- A stable syntactic category and variant discriminant.
- A deterministic ordered aggregate of primitive fields, optional-value tags, child handles, and child aggregates.
- The active meta invocation context supplied by the VM, not serialized as source AST data.

`QuoteExpander` emits a bottom-up MIR constructor program:

1. Static leaf data becomes ordinary MIR constants.
2. Child syntax is constructed first.
3. Ordered child collections use ordinary MIR `Aggregate` values.
4. Exactly one generic arena-construction call creates each typed compiler AST object that needs a public handle.
5. Parent construction consumes the resulting child handles and aggregates.
6. The final value is `DeclHandle`, `ExprHandle`, `TypeHandle`, `PatHandle`, or `AstList`, matching the typechecked quote result.

There is no registry containing one intrinsic per AST node. The complete internal AST shape is handled by exhaustive discriminated-union switches in `QuoteExpander`, derived directly from `AstNodes.ts`. The single generic construction primitive is the execution boundary between constructor MIR and the compiler AST arena.

Master Plan §12.3's example phrase “MIR instructions that call compiler intrinsics (e.g. `ast_ident_new()`)” means quote bodies become executable MIR that constructs AST through compiler intrinsics. It does **not** require one public intrinsic per `AstNodes.ts` variant. Public `ast_ident_new` / `Ident.new` remains the finite hygiene escape hatch from `core.meta.ast.aster`. Quoted static identifiers receive hygiene-tagged arena construction through the single internal primitive; they must not be lowered as unconditional `Ident.new` calls, because that would strip hygiene.

The Section 5 representation of a quote therefore contains only normal MIR instructions, primitive constants, aggregates, and Canonical-ID-linked calls. It contains no `Stmt[]`, `Expr`, `Decl`, `TypeNode`, `Pattern`, parser object, template blob, AST handle, or table lookup key.

### 3. Typed quote result selection

Quote category selection must be driven by Phase 7 type information:

- A quote expected as `Decl` produces `DeclHandle`.
- A quote expected as `Expr` produces `ExprHandle`.
- A quote expected as `TypeNode` produces `TypeHandle`.
- A quote expected as `Pattern` produces `PatHandle`.
- A multi-declaration quote or declaration-list splice produces `AstList[Decl]`.

Extend `TypedBody` so the MIR lowerer can retrieve the resolved `TypeId` and expected type for every expression, including `Quote` and `Unquote`. Eliminate syntax heuristics. An ambiguous or category-incompatible quote fails through normal type diagnostics before MIR emission.

### 4. Unquote compilation and splicing

For every `Unquote` encountered while compiling a quote:

1. Invoke the normal Phase 8 expression lowerer through a callback supplied to `QuoteExpander`.
2. Execute the resulting MIR in the current meta environment when the surrounding quote executes.
3. Validate the resulting `MetaValue` against the exact structural position. The Master Plan §12.1 `MetaValue` union has no separate `IdentHandle`; public `Ident` values are `DeclHandle` payloads whose arena object is an identifier node:
   - declaration position: `DeclHandle`, or an `AstList` of declarations that flat-splices into the containing declaration list (§12.3);
   - expression position: `ExprHandle`;
   - type position: `TypeHandle`;
   - pattern position: `PatHandle`;
   - identifier position: `DeclHandle` carrying an `Ident` arena object (from quote construction or `Ident.new`);
   - statement/expression list position: either a single element of the list's category, or an `AstList`/`Array` of that category which is expanded in order into the surrounding list (Spec §11.6 injection; required by `std.aster`'s `#{statements[0..stmt_idx]}`).
4. Insert the value directly into the parent constructor operands.
5. Reject a missing, mismatched, or residual unquote as a compile-time error; never leave an `Unquote` node in returned AST and never substitute `Unit` or `Null`.

Nested quotes create nested constructor MIR. An unquote is evaluated only by the quote level which immediately contains it.

### 5. Public `core.meta.ast` API boundary

Keep `src/libaster/core/core.meta.ast.aster` strictly as the declared downstream Aster API:

- Its opaque `Decl`, `Expr`, `TypeNode`, `Pattern`, `Ident`, `AstList`, `TypeInfo`, and `Field` types remain public source-level abstractions.
- Its existing `@intrinsic` functions are resolved like ordinary declarations to canonical DefIds and intercepted by their declared intrinsic names during compile-time MIR execution.
- `Ident.new` remains the explicit hygiene escape hatch.
- Reflection and literal-constructor functions remain exactly the finite API mandated by Master Plan §12.1.

Do not add functions for every `AstNodes.ts` variant. Do not use this Aster file as the internal quote-constructor schema. Do not make the parser, CfgBuilder, or AMU layer depend on this source file's physical AST.

## Ordered implementation phases

Each phase must satisfy its gate before the next begins.

### Phase 1 — Make the three-tier resolver real

Files:

- `src/compiler/driver/QueryOrchestrator.ts`
- `src/compiler/driver/Driver.ts`
- `src/compiler/phase4_resolve/NameBinder.ts`
- `src/compiler/phase4_resolve/DefTable.ts`
- `src/compiler/phase4_resolve/ImportResolver.ts`
- `src/compiler/phase5_signature_type/SignatureCheck.ts`
- `src/compiler/phase7_body_type/BodyChecker.ts`

Work:

1. Make `surface_def_table(ModuleId)` perform the actual declaration pass and boundary-only usage pass required by Master Plan §10.2. This query returns preliminary DefTable/name bindings for explicit declarations; it does **not** compute Phase 5 `signature_of` contracts.
2. Allocate stable canonical DefIds for every explicitly written top-level declaration during that query. Return the preliminary module scope, declaration-by-DefId map, ownership metadata, and the `use`/import bindings required to resolve names that appear in those explicit declaration boundaries (signatures, fields, interface bounds, where clauses). Without those import bindings, `expand_top_level_macros` cannot demand `typecheck_body`/`mir_of` for local meta functions that mention imported names such as `core.meta.ast`.
3. Ensure repeated demands return the same memoized identities; `resolve_module` must reuse them rather than allocating replacements.
4. Make `signature_of(DefId)`, `typecheck_body(DefId)`, and `mir_of(DefId)` locate their declaration and owning module through query results instead of setup-order-dependent mutable registration.
5. Permit an explicitly declared local `meta fun` demanded by `expand_top_level_macros` to typecheck against the completed surface environment without demanding finalized `resolve_module`.
6. Keep function bodies completely outside the surface usage pass.
7. Make `resolve_module` immutably merge synthesized declarations, assign canonical DefIds to the newly generated top-level items, rerun declaration/boundary binding only for the new AST, and return a fresh finalized AST/module result.
8. Preserve the Ephemeral DefId partition for generated locals and expression-level expansion bindings; no ephemeral ID may enter AMU data. Expose the thread-safe ephemeral DefId allocator on `QueryContext` exactly as Master Plan §12.2.2 requires, and allocate every expression-level expansion binding through it.

Gate:

- `expand_top_level_macros -> ctfe_eval -> mir_of -> typecheck_body -> signature_of -> surface_def_table` completes through `QueryContext.demand`.
- No temporary DefId map, global resolver, private CTFE instance, or chronological checker setup is involved.
- Query cycles are reported by the existing per-execution-path cycle detector with the complete query path.

### Phase 2 — Establish the single Phase 8 MIR path

Files:

- `src/compiler/phase7_body_type/BodyChecker.ts`
- `src/compiler/phase7_body_type/ExprChecker.ts`
- `src/compiler/phase7_body_type/StmtChecker.ts`
- `src/compiler/phase7_body_type/TypeNodeResolver.ts`
- `src/compiler/phase8_borrow/CfgBuilder.ts`
- `src/compiler/phase8_borrow/BorrowChecker.ts`
- `src/compiler/phase6_meta_ctfe/CtfeInterpreter.ts`
- `src/compiler/driver/QueryOrchestrator.ts`

Work:

1. Extend the Phase 7 result with expression TypeIds, expected types, resolved callees, and all metadata CfgBuilder needs. CfgBuilder must consume this typed result instead of independently guessing semantic facts.
2. Define a deterministically interned `ctfe_eval` key containing the callee/initializer DefId, canonical compile-time argument values, structural fingerprints for AST-handle arguments, caller query identity, package-relative call-site span, and nested expansion path. Never key macro results solely by callee DefId, raw arena-handle number, or object identity.
3. Make `mir_of` the only AST-to-MIR query path for:
   - `fun`, `const fun`, and `meta fun` bodies;
   - `const` and `static` initializers;
   - top-level unquote expressions evaluated by `expand_top_level_macros`;
   - type-position unquote expressions evaluated during `signature_of`;
   - expression/statement-level unquote/macro bodies evaluated during `typecheck_body` via `ctfe_eval`.
   Ordinary caller bodies are lowered only after those expansions have already rewritten the typed AST; Phase 8 never expands macros itself.
4. Assign query-local ephemeral DefIds to standalone initializer/unquote expression bodies and register those bodies in the query-owned declaration registry. Their MIR is executable in memory but never exportable or serializable. Allocate those IDs through the `QueryContext` ephemeral allocator.
5. Add CfgBuilder entry points for function bodies and synthetic expression bodies so both use the same lowering implementation. During borrow checking of meta/const bodies, opaque AST-handle locals and values are Spec §11.6 by-value arena objects and must not participate in the Region Graph as ordinary loans.
6. Rewrite `ctfe_eval` so its provider always awaits `ctx.demand("mir_of", key)` and passes the resulting `MirFunction` to the interpreter.
7. Remove `CtfeInterpreter.MirBuilder`, `buildExpr`, `lowerFunDecl`, FunDecl providers, private MIR caches, global name resolution, and every private AST-to-MIR helper.
8. Remove synchronous/blocking MetaVM execution. All nested meta/const calls use the async MIR interpreter so 10,000-step yielding and the global step limit apply uniformly.
9. Remove direct `BorrowChecker.mirOf` callbacks from CtfeInterpreter. Nested calls demand MIR through the active query context and record dependency edges.

Gate:

- A repository search finds no AST-to-MIR builder under `phase6_meta_ctfe`.
- Every CTFE entry records a `ctfe_eval -> mir_of` edge.
- Local, recursive, nested, and initializer CTFE all execute Phase 8 MIR.

### Phase 3 — Move all macro execution before ordinary MIR lowering

Files:

- `src/compiler/phase4_resolve/NameBinder.ts`
- `src/compiler/phase5_signature_type/AttributeEval.ts`
- `src/compiler/phase5_signature_type/SignatureCheck.ts`
- `src/compiler/phase7_body_type/BodyChecker.ts`
- `src/compiler/phase7_body_type/ExprChecker.ts`
- `src/compiler/phase7_body_type/StmtChecker.ts`
- `src/compiler/phase8_borrow/CfgBuilder.ts`
- `src/compiler/phase8_borrow/BorrowChecker.ts`
- `src/compiler/driver/QueryOrchestrator.ts`

Work:

1. Perform `@implicit_unquote` wrapping during name-resolution queries exactly as Spec §13.2 requires: when a Value-namespace call targets an `@implicit_unquote` meta function, wrap that call in `#{...}` before any meta-expansion query runs. Do not expand those wrappers during Phase 8 MIR construction. Actual expansion remains `ctfe_eval` demanded from `typecheck_body`, `signature_of`, or `expand_top_level_macros`.
2. For expression and statement expansion, suspend `typecheck_body`, demand `ctfe_eval`, route the returned AST through a localized NameBinder, allocate Ephemeral DefIds via the `QueryContext` allocator, and then typecheck the injected fragment in the caller's lexical scope.
3. For type-level unquote, suspend `signature_of`, demand `ctfe_eval`, require a `TypeHandle`, and recursively resolve the returned `TypeNode`.
4. For top-level unquote, have `expand_top_level_macros` demand `ctfe_eval` and return flattened declarations to `resolve_module`.
5. Remove `ImplicitUnquoteExpander` from CfgBuilder and BorrowChecker.
6. Make any ordinary `Unquote` that reaches CfgBuilder outside a `Quote` an internal compiler error and a tainted query result; it is no longer an expansion mechanism at Phase 8.

Gate:

- CfgBuilder handles `Unquote` only as a structural child delegated to QuoteExpander.
- Generated expression/statement fragments are locally rebound and typechecked before MIR.
- Top-level expansion never mutates a cached parsed AST.

### Phase 4 — Rewrite QuoteExpander as the quote-to-MIR compiler

Files:

- `src/compiler/phase6_meta_ctfe/QuoteExpander.ts`
- `src/compiler/phase6_meta_ctfe/HygieneContext.ts`
- `src/compiler/phase7_body_type/BodyChecker.ts`
- `src/compiler/phase8_borrow/CfgBuilder.ts`
- `src/compiler/mir/MirNodes.ts`
- `src/compiler/common/Builtins.ts`

Work:

1. Delete the current template registration, DFS splice collector, side-table synthesis, and partial AST cloning implementation.
2. Define the single stable AST-arena construction primitive in Intrinsic Canonical-ID Space.
3. Define a typed MIR-emission interface used by QuoteExpander for locals, assignments, aggregates, calls, block continuation, ordinary unquote-expression lowering, and diagnostics.
4. Implement exhaustive quote compilation for every variant reachable from:
   - `Decl` and declaration members;
   - `Stmt`;
   - `Expr`;
   - `TypeNode`;
   - `Pattern`;
   - `DeclIdent`;
   - all nested helper unions and records in `AstNodes.ts`.
5. Use exhaustive `never` checks. Adding a future AST variant must fail TypeScript compilation until quote lowering is implemented.
6. Emit children before parents and use deterministic source order for every collection.
7. Emit textual leaf data as ordinary MIR string constants (`Constant.Str` or the equivalent in-memory MIR form). Remapping those strings to Section 1 `StringIndex` values is exclusively an AMU write-time responsibility; QuoteExpander must not invent AMU string-pool offsets while constructing MIR.
8. Obtain the final quote category from TypedBody metadata.
9. Compile each immediate unquote through the ordinary expression-lowering callback and enforce position-specific handle types, including:
   - declaration-list flat-splicing of `AstList[Decl]` (§12.3);
   - statement/expression-list injection of `AstList`/`Array` expression sequences (Spec §11.6; `std.aster` `print`/`println`).
10. Compile nested quotes recursively without evaluating their inner unquotes at the outer quote level.
11. Return one typed handle or a correctly typed `AstList`; implement declaration flat-splicing and statement/expression list injection exactly once in this module.
12. Make CfgBuilder's `Quote` arm a direct delegation with no quote-specific state.

Gate:

- The emitted MIR graph contains every static constructor operand and every dynamic splice operand needed to execute the quote; cloning the MIR into a fresh VM with no template state produces the same typed AST result.
- No process-local quote index or AST object is present in MIR or AMU.
- No per-AST-variant intrinsic registry exists.
- No quote-specific logic remains in CfgBuilder beyond delegation.

### Phase 5 — Make MetaVM execute constructor MIR and only constructor MIR

Files:

- `src/compiler/phase6_meta_ctfe/MetaVm.ts`
- `src/compiler/phase6_meta_ctfe/QuoteExpander.ts`
- `src/compiler/phase6_meta_ctfe/CtfeInterpreter.ts`
- `src/compiler/phase6_meta_ctfe/HygieneContext.ts`
- `src/compiler/driver/QueryOrchestrator.ts`

Work:

1. Delete `QUOTE_SYNTH_DEFID`, both quote-synthesis interception branches, `handleQuoteSynthesis`, and all negative sentinel intrinsic IDs.
2. Resolve source-declared `@intrinsic` functions by canonical DefId and their serialized signature metadata.
3. Execute the one compiler-internal arena-construction primitive by delegating to QuoteExpander's typed constructor, passing only MIR-evaluated operands and the active expansion context.
4. Keep the finite public interception set mandated by Master Plan §12.1:
   - the actual functions declared in `core.meta.ast.aster`;
   - required reflection operations;
   - required literal constructors;
   - the specified compile-time-safe core intrinsics.
5. Do not add an interception entry for each `AstNodes.ts` variant.
6. Keep AST arena handles compilation-local and impossible to serialize.
7. Enforce meta-to-meta/const-only calls from function-kind metadata, including AMU-loaded functions.
8. Execute every MIR instruction under the same asynchronous step counter, 10,000-step event-loop yielding, configured hard limit, unsafe-operation verification, and error Result path.
9. Mutate `MetaValue` primitive wrappers in-place inside the interpreter environment exactly as Master Plan §12.4 requires; do not allocate a fresh MetaValue object for every arithmetic/store update in tight CTFE loops.
10. Attach profiling counters and elapsed time to every `const`/`meta` call when `--profile-meta` is enabled.

Gate:

- MetaVM never receives a parser AST as executable input.
- The only AST values crossing the VM boundary are typed arena handles and `AstList` values.
- Constructor MIR, ordinary meta calls, and public `core.meta.ast` calls all use the same asynchronous execution, error, step, and profiling machinery.
- AST-handle MetaValues never enter the Region Graph as ordinary loans; Spec §11.6 opaque AST handles remain by-value CTFE-arena objects during `mir_of`/borrow checking of meta and const bodies.

### Phase 6 — Implement complete hygiene and provenance

Files:

- `src/compiler/phase6_meta_ctfe/HygieneContext.ts`
- `src/compiler/phase6_meta_ctfe/QuoteExpander.ts`
- `src/compiler/phase6_meta_ctfe/MetaVm.ts`
- `src/compiler/phase3_parser/AstNodes.ts`
- `src/compiler/phase4_resolve/NameBinder.ts`
- `src/compiler/phase7_body_type/BodyChecker.ts`

Work:

1. Define an expansion context containing:
   - fresh `HygieneId`;
   - deterministic invocation identity derived from the interned `ctfe_eval` key;
   - macro definition `OriginModuleId`;
   - macro invocation span;
   - parent expansion identity/depth;
   - explicit-argument provenance records.
2. Derive fresh HygieneIds from deterministic invocation identities rather than concurrent completion order, so parallel query scheduling cannot change generated AST identity or AMU bytes.
3. Push a fresh context for every meta invocation, including nested meta calls, and pop it deterministically on success or failure.
4. Tag every identifier-bearing node created by quote constructor MIR with the active hygiene and origin.
5. Make `Ident.new` produce untagged hygiene while retaining the creating macro's origin and synthesized provenance. Untagged names may bind in caller scope but do not become “explicit arguments.”
6. Mark syntax supplied through an unquote argument with caller-provided provenance and preserve its source span/parentage.
7. Audit every identifier representation in `AstNodes.ts`, not only `PathSegment` and `DeclIdent`, so declarations, patterns, fields, variants, labels, attributes, and nested paths carry the required resolution context.
8. In NameBinder, require both:
   - hygiene compatibility for binding; and
   - declaration-site visibility authorization.
9. Implement the exact E0404 rule: a macro from module A cannot resolve a private declaration of module B unless the resolved syntax is proven to originate from an explicit argument at that invocation.
10. Attribute diagnostics produced by generated syntax to the precise macro invocation span while retaining related traces for the macro definition and nested expansion chain.
11. Enforce the depth limit of 100 across the entire nested synthesis stack.

Gate:

- Same-name caller locals and synthesized locals cannot collide.
- Separate invocations cannot bind to one another's synthesized identifiers.
- `Ident.new` is the only hygiene escape hatch.
- `Ident.new` cannot bypass declaration-site privacy.
- Explicitly passed syntax is accepted only for the invocation that received it.
- Expansion context contains no process-global mutable identity whose value depends on parallel query completion order.

### Phase 7 — Replace MIR call linkage with Canonical IDs

Files:

- `src/compiler/mir/MirNodes.ts`
- `src/compiler/common/Builtins.ts`
- `src/compiler/phase8_borrow/CfgBuilder.ts`
- `src/compiler/phase6_meta_ctfe/MetaVm.ts`
- `src/compiler/driver/QueryOrchestrator.ts`
- `src/compiler/amu/AmuFormat.ts`
- `src/compiler/amu/AmuWriter.ts`
- `src/compiler/amu/AmuReader.ts`

Work:

1. Represent every statically resolved direct callee as `Constant.GlobalRef`; integer constants remain numeric values only.
2. Reserve stable Intrinsic-Space Canonical IDs for actual compiler primitives, including the single arena-construction primitive.
3. At AMU write time, map each `GlobalRef` to:
   - Intrinsic Space for compiler primitives;
   - Local Space for an index into the sorted Section 3 exports;
   - Foreign Space for an index into the sorted Section 2b foreign symbol table.
4. At targeted Section 5 read time, resolve those IDs through the current AMU reader and dependency readers without name guessing.
5. Delete `irDefTables`, dense DefId-name arrays, `defExportNameForMir`, `resolveMirDefName`, `remapCallFuncOperand`, bare-name fallback, and every special path for `Const(Int)` callees.
6. Encode nominal references in each MIR block's type data with partitioned Canonical IDs. Remove session DefIds and name-based nominal-type repair from executable IR.
7. Include every referenced foreign function/type in Section 2b and verify its dependency hash before VM execution.
8. Include every local `const fun`/`meta fun` helper transitively reachable from serialized compile-time MIR. Local Space Canonical IDs are defined by Spec §14.3.1 as indices into Section 3; therefore every Sec5-referenced local helper must have a Section 3 record so Local Space linkage is well-formed. Public exports remain externally importable. Non-exported helpers receive Section 3 records solely for Local Space addressing; their signature contracts mark them non-importable, and import resolution / external `signature_of` consumers must never expose them. Do not invent a parallel private-ID space outside the three Spec partitions.
9. Make unresolved, malformed, or out-of-range Canonical IDs a hard AMU/compilation error. Never alias them to the enclosing function or emit a callable placeholder.
10. Store MIR strings by Section 1 `StringIndex` as required by Spec §14.3.1.

Gate:

- Every Section 5 call and type reference is a valid partitioned Canonical ID.
- AMU-loaded meta MIR does not consult source names or the global DefTable to repair linkage.
- The same AMU bytes resolve identically in a fresh process.

### Phase 8 — Complete Section 5 meta persistence and interception

Files:

- `src/compiler/amu/AmuFormat.ts`
- `src/compiler/amu/AmuWriter.ts`
- `src/compiler/amu/AmuReader.ts`
- `src/compiler/driver/CacheManager.ts`
- `src/compiler/driver/QueryOrchestrator.ts`
- `src/compiler/mir/MirNodes.ts`

Work:

1. Serialize MIR for every `const fun` and `meta fun` without exception. Keep Master Plan §14.10 `mir_of_module(ModuleId)` as the sole CacheManager aggregation point that triggers `AmuWriter`; individual `mir_of` completions must not race-write `.amu` files.
2. Remove the meta-function read-intercept skip. `mir_of` must attempt a valid Section 5 hit before source queries for every dependency meta function.
3. Add explicit serialized function execution metadata needed without source:
   - ordinary/const/meta/extern classification;
   - public/non-importable visibility;
   - signature and return AST-handle type;
   - intrinsic attribute identity or an explicit no-intrinsic tag;
   - defining package identity hash and defining module path (Section 1 `StringIndex` / workspace `ModuleId` identity — not a fourth Canonical-ID partition);
   - the defining package's exact `read_env`, `filesystem`, and `network` capability bits.
4. Keep this metadata in the typed signature/IR contracts; never serialize the declaration AST.
5. Bump the AMU compatibility version for the binary contract change. Reject older cache files and rebuild them atomically; do not attempt heuristic compatibility.
6. Keep the fixed six-section layout, little-endian encoding, 44-byte header, and `0xFFFFFFFF` sentinel rules.
7. Replace recursive variable-width MIR encoding with a 16-byte fixed-node codec. Each block begins with the exact `U32` payload byte length; variadic instructions encode an overflow-node count and consume exactly that many contiguous 16-byte nodes.
8. Validate every block length, node count, overflow count, opcode, operand range, local index, block target, type reference, and Canonical ID before execution.
9. Keep reader loading zero-allocation for Sections 0–4. Deserialize only the demanded Section 5 block for `mir_of`, `ctfe_eval`, macro expansion, or monomorphization.
10. Keep the Taint Barrier: any error/fatal in a module or dependency prevents poisoned MIR/signatures from being written.
11. Sort strings, exports, conformances, dependencies, foreign symbols, IR selection, and query edges deterministically.
12. Serialize and restore the exact `ctfe_eval -> mir_of`, reflection, signature, and nested-call dependency edges in Section 6.
13. Compute IR hashes from canonical Section 5 bytes independently of signature hashes. A meta-body-only change invalidates only queries whose persisted edges demanded that executable body; a signature change follows the broader Section 3 invalidation path.
14. Serialize no absolute path. Any persisted diagnostic/debug path is canonicalized relative to the package root.

Gate:

- A dependency `meta fun` executes from Section 5 with its source tree unavailable.
- On an AMU hit, the dependency's `parse_file`, `surface_def_table`, `resolve_module`, `signature_of`, `typecheck_body`, and local source `mir_of` lowering providers are not invoked for that function.
- AMU output is byte-for-byte deterministic across two clean builds with identical inputs.
- No AST-shaped object or template data appears in any AMU schema.
- AMU writes occur only through successful untainted `mir_of_module` aggregation.

### Phase 9 — Make capabilities and reflection query-driven

Files:

- `src/compiler/phase6_meta_ctfe/MetaVm.ts`
- `src/compiler/phase6_meta_ctfe/CtfeInterpreter.ts`
- `src/compiler/phase5_signature_type/SignatureCheck.ts`
- `src/compiler/driver/QueryOrchestrator.ts`
- `src/compiler/driver/Workspace.ts`
- `src/compiler/phase1_workspace/PackageLoader.ts`

Work:

1. Resolve the active capability set from the package which defines the currently executing meta function.
2. Validate dependency SRI before loading or executing its meta MIR.
3. Apply ephemeral CLI `--allow-meta-*` overrides only to the ephemeral root package described by Spec §14.6.4.
4. Trap unauthorized environment, filesystem, network, or subprocess operations immediately with E0401.
5. Route `Type.info`, field/method/variant reflection, layout queries, and bounds queries through `QueryContext.demand` so dependencies are recorded and cycle detection remains correct.
6. Return complete compile-time reflection data required by Spec §11.10 while retaining its read-only privacy safeguards.
7. Enforce E0403 from serialized function-kind metadata when a meta function calls an ordinary runtime or extern function.
8. Enforce E0501 for unverifiable unsafe CTFE operations and E0502 at the CTFE-to-runtime value boundary.

Gate:

- Capability behavior is determined by the defining package, not the build root.
- Reflection from source and AMU-loaded macros records identical query dependencies.
- No dependency meta code executes before SRI validation.

### Phase 10 — Implement required observability

Files:

- `src/compiler/main.ts`
- `src/compiler/driver/QueryOrchestrator.ts`
- `src/compiler/phase6_meta_ctfe/MetaVm.ts`
- `src/compiler/amu/AmuReader.ts`
- `src/compiler/amu/AmuDumper.ts`

Work:

1. Make `--profile-meta` emit exact measured per-function totals for step count, elapsed compile time, call count, and step-limit failures.
2. Sort profiling records deterministically by canonical function identity and support both human and JSON diagnostic/output modes.
3. Add the specified `asterc dump <file.amu>` command.
4. Print AMU headers, dependencies, foreign symbols, exported signatures, conformance witnesses, function execution kinds, query edges, and human-readable unresolved Section 5 MIR.
5. Ensure the dump path uses `AmuReader` and never parses an AST or reconstructs a source module.

Gate:

- The emitted dump proves that dependency meta functions contain self-contained constructor MIR and valid Canonical IDs.
- Profiling includes nested source and AMU-loaded meta/const execution.

### Phase 11 — Delete all obsolete paths and stale claims

Files:

- Every source, test, and documentation file containing removed symbols or architecture descriptions.

Work:

1. Delete all obsolete fields, callbacks, caches, constructors, imports, sentinels, fallbacks, comments, and tests identified above.
2. Remove comments that describe phases as chronological setup prerequisites.
3. Remove comments claiming quote templates or AST bodies are registered beside MIR.
4. Remove comments claiming meta Section 5 reads must be skipped.
5. Remove tests that pass because source fallback hides an invalid AMU hit.
6. Do not leave deprecated aliases or compatibility wrappers.

Gate:

Repository searches under `src/` and the test harness return no matches for:

- `QUOTE_SYNTH`
- `registerQuoteBody`
- `quoteBodyTable`
- `QuoteBodyRegistrar`
- `setQuoteBodyRegistrar`
- `handleQuoteSynthesis`
- `setGlobalDefIdResolver`
- the private `class MirBuilder` in `CtfeInterpreter.ts`
- meta-specific Section 5 read skipping
- direct callee DefIds encoded as integer constants
- `irDefTables`

(The remediation plan document itself may still name those symbols when describing deletion targets; that is not a surviving implementation path.)

## Verification matrix

### Static architecture checks

- TypeScript exhaustive switches cover all `AstNodes.ts` quote-reachable variants.
- No Phase 6 source file lowers a FunDecl or expression AST to MIR.
- No Phase 8 component owns quote templates or runs macro expansion.
- No AMU type imports parser AST types.
- No public `core.meta.ast.aster` function was added merely to mirror an internal AST variant.
- Public `Ident` values remain `DeclHandle` MetaValues with identifier arena payloads; no invented fourth handle kind is added to Master Plan §12.1's `MetaValue` union unless the master plan itself is amended.
- `QueryContext` exposes the ephemeral DefId allocator used by expression-level expansion.
- AMU emission is gated exclusively on `mir_of_module`.
- All changed TypeScript exports have useful TypeDoc documentation.
- No `any` is present.

### AMU round-trip checks

Extend `src/compiler/driver/AmuSelfTest.ts` and `src/compiler/test_runner.ts` to verify:

1. Every MIR instruction/rvalue/operand/constant/projection still round-trips.
2. Intrinsic, Local, and Foreign Canonical-ID calls round-trip and resolve.
3. Quote constructor MIR round-trips byte-for-byte and executes after reader reload.
4. Function execution kind and capability identity round-trip.
5. Malformed tags, offsets, lengths, overflow counts, and Canonical IDs fail closed.
6. No reader path allocates a whole-file object graph.
7. Two writes of the same module produce identical bytes.

### Existing-source semantic checks

Use the prewritten Aster sources only. Do not add or edit Aster test programs.

- `core.ops.impls.aster` exercises declaration quotes, type/identifier/attribute splices, and large-scale top-level flat expansion.
- `std.aster` exercises declaration quotes, expression/block quotes, arrays of AST handles, range subscripts into those arrays, statement-list injection via `#{statements[0..stmt_idx]}`, reflection, `Ident.new`, nested meta calls, and `@implicit_unquote`.
- `comprehensive_good_code.aster` exercises local type-level computation and generated getters.
- `comprehensive_good_code_part_two.aster` exercises reflection-driven type-level computation.
- `guessing_game.aster` and `const_fun_quick_test.aster` guard ordinary runtime and const behavior.
- `comprehensive_bad_code.aster` remains immutable and must continue producing all required diagnostics.

### Source-free dependency checks

Add TypeScript harness stages that:

1. Build `core` and `std` AMUs from the prewritten sources via `mir_of_module` / CacheManager emission.
2. Start a fresh compiler orchestration instance.
3. Make dependency source loading unavailable while leaving the AMUs and manifests available.
4. Compile the prewritten downstream good-code packages.
5. Assert nonzero Section 5 `mir_of` intercepts for dependency meta functions.
6. Assert zero dependency `parse_file` / `surface_def_table` / `resolve_module` / `signature_of` / `typecheck_body` / local source CfgBuilder invocations on those hits.
7. Compare generated expansion ASTs, signatures, MIR, diagnostics, and final runtime output against a clean source-backed build.

### Hygiene and security checks

Use TypeScript unit construction around existing AST types and binders, plus the prewritten programs, to verify:

- fresh invocation IDs;
- nested expansion depth;
- caller/synthesized same-name isolation;
- explicit-argument provenance;
- `Ident.new` untagging without privacy bypass;
- E0404 across module boundaries;
- call-site spans and nested related traces;
- E0401 capability denial;
- E0403 meta-to-runtime denial;
- E0402 step limit;
- E0405 depth limit;
- E0501 unsafe CTFE rejection;
- E0502 CTFE-pointer leakage rejection;
- tainted AMU write prevention.

### Required commands and final gate

Run, in order:

1. `npm run lint`
2. `npm test`
3. Direct CLI `tsx src/compiler/main.ts` builds for every prewritten good package with `--emit amu`, `--emit c`, `--emit obj`, and `--emit bin` where the package has a complete link environment.
4. Direct CLI bad-code build and diagnostic coverage validation.
5. `asterc dump` over generated `core` and `std` AMUs.
6. Source-free dependency compilation.
7. Reproducibility comparison of two clean AMU builds.

Completion requires all of the following:

- `npm run lint` is clean.
- The full test suite passes.
- All existing required good programs compile, and all required runnable non-interactive programs link/run successfully through Clang.
- The bad-code diagnostic matrix remains complete.
- Source-free dependency meta expansion passes.
- AMU bytes are deterministic.
- Every obsolete symbol/path search is empty.
- Every rule and gate in this document is satisfied; none remains marked for later work.
