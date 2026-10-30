# Aster → C Transpiler: Comprehensive Implementation Plan

---

## Table of Contents

1. [Guiding Principles](#1-guiding-principles)
2. [Repository Layout & Folder Structure](#2-repository-layout--folder-structure)
3. [Architecture Philosophy for Self-Hosting Readiness](#3-architecture-philosophy-for-self-hosting-readiness)
4. [Module Map](#4-module-map)
5. [Compilation Pipeline Overview (Demand-Driven Architecture)](#5-compilation-pipeline-overview-demand-driven-architecture)
6. [Phase 0: Bootstrap, Tooling, AMU, MIR, and Test Harness](#6-phase-0-bootstrap-tooling-amu-mir-and-test-harness)
7. [Phase 1: Workspace, Manifests, and Cryptographic Loading](#7-phase-1-workspace-manifests-and-cryptographic-loading)
8. [Phase 2: Lexer](#8-phase-2-lexer)
9. [Phase 3: Parser and AST](#9-phase-3-parser-and-ast)
10. [Phase 4: Name and Import Resolution](#10-phase-4-name-and-import-resolution)
11. [Phase 5: Signature Typechecking](#11-phase-5-signature-typechecking)
12. [Phase 6: Meta Expansion and Compile-Time Function Evaluation (CTFE)](#12-phase-6-meta-expansion-and-compile-time-function-evaluation-ctfe)
13. [Phase 7: Body Typechecking and Effect Checking](#13-phase-7-body-typechecking-and-effect-checking)
14. [Phase 8: Borrow Inference (Region Graph Model) & MIR Lowering](#14-phase-8-borrow-inference-region-graph-model--mir-lowering)
15. [Phase 9: LSWR, Witness Stamping, and Monomorphization](#15-phase-9-lswr-witness-stamping-and-monomorphization)
16. [Phase 10: C Code Generation](#16-phase-10-c-code-generation)
17. [C Code Generation — Feature Reference](#17-c-code-generation--feature-reference)
18. [AMU Format and Incremental Build System](#18-amu-format-and-incremental-build-system)
19. [Name Mangling Scheme](#19-name-mangling-scheme)
20. [Test Harness and CI Strategy](#20-test-harness-and-ci-strategy)
21. [Aster Transpiler Studio (UI Architecture)](#22-aster-transpiler-studio-ui-architecture)
22. [Appendix A: Checklist of All Specification Sections](#23-appendix-a-checklist-of-all-specification-sections)

---

## Implementation Sequence Overview

Implement in strict order. Do not begin a milestone until all preceding milestones fully meet their acceptance criteria and have been validated by unit tests. Every "phase" mentioned in this overview corresponds to a logical grouping of Query Providers, all of which are described in comprehensively detailed individual sections later in the document.

### Milestone 0 — The Driver, MIR, & AMU Foundation
Before parsing any code, the fundamental compiler plumbing, query database, MIR structures, and serialization format must exist.
- Implement `common/Span.ts`, `common/Symbol.ts`, `common/Types.ts`, `common/Result.ts`, `common/Builtins.ts`.
- Implement `mir/MirNodes.ts` (Core Flat Intermediate Representation types).
- Implement `driver/DiagnosticEngine.ts`, `driver/Workspace.ts`, `driver/CacheManager.ts`, and `driver/Driver.ts` (The Query Engine).
- Implement `main.ts`.
- Implement `amu/AmuFormat.ts`, `amu/AmuReader.ts`, and `amu/AmuWriter.ts` (Full Sections 0–5).
- **Acceptance:** You can execute the CLI to create dummy errors, and serialize/deserialize arbitrary MIR structures through the AMU binary DataView mapping layers.

### Milestone 1 — Workspace, Manifests, and Cryptographic Loading (Phase 1)
- Implement `phase1_workspace/ManifestParser.ts` to structurally parse `package.manifest`.
- Implement `phase1_workspace/SriValidator.ts` to calculate and verify Merkle-style SRI locks.
- Implement `phase1_workspace/PackageLoader.ts` to resolve the package dependency DAG and enforce the Namespace Firewall boundaries.
- **Acceptance:** The workspace loader securely scans package layouts, detects invalid directory changes, and aborts on hash mismatch.

### Milestone 2 — Lexer + Parser (Phases 2–3)
- Implement `phase2_lexer/Lexer.ts`, `phase2_lexer/Token.ts`, and `phase2_lexer/Unicode.ts`.
- Implement `phase3_parser/Precedence.ts`, `phase3_parser/AstNodes.ts`, and `phase3_parser/Parser.ts`.
- **Acceptance:** All four test programs parse into raw ASTs without syntax exceptions.

### Milestone 3 — Name Resolution and Conformance Environment (Phase 4)
- Implement `phase4_resolve/ImportResolver.ts` and `phase4_resolve/NameBinder.ts` as query providers to build the `DefTable`.
- Implement `phase4_resolve/ConformanceEnv.ts` to extract the lexical Σ (Witness environment).
- Register compiler language primitives and early evaluate `@implicit_unquote` boundaries.
- **Acceptance:** Top-level paths and local scopes bind correctly to `DefId` values.

### Milestone 4 — Signature Typechecking & Delegation Expansion (Phase 5)
- Implement `phase5_signature_type/SignatureCheck.ts` to resolve the program's structural boundaries (struct fields, function parameters, interface layouts).
- Implement `phase5_signature_type/AttributeEval.ts`.
- Implement `phase5_signature_type/DelegationExpand.ts`.
- Generate canonical `TypeRepr` layouts and reflective `TypeInfo` metadata while bypassing function bodies.
- **Acceptance:** Core reflection schemas are ready to be queried by meta VM functions.

### Milestone 5 — Meta VM and Compile-Time Evaluation (Phase 6)
- Implement `phase6_meta_ctfe/MetaVm.ts` as a sandboxed MIR bytecode interpreter with capability interceptions.
- Implement `phase6_meta_ctfe/CtfeInterpreter.ts` with async yielding to prevent Node.js loop freezing.
- Implement `phase6_meta_ctfe/QuoteExpander.ts` and `phase6_meta_ctfe/HygieneContext.ts`.
- Connect the Query Engine so the MetaVM can recursively demand `mir_of(DefId)` for compile-time functions.
- **Acceptance:** Static const values resolve, and macro unquotes inject typed syntax nodes.

### Milestone 6 — Body Typechecking and Effect Checking (Phase 7)
- Implement `phase7_body_type/BodyChecker.ts` and bidirectional HM inference over function expressions.
- Implement `phase7_body_type/EffectChecker.ts` and `phase7_body_type/LinearTypeChecker.ts` to prevent Task leaks.
- Implement `phase7_body_type/WhereSolver.ts`.
- **Acceptance:** The "bad" test program correctly emits compile errors on type mismatch or effect leaks.

### Milestone 7 — Borrow Inference & MIR Lowering (Phase 8)
- Implement `phase8_borrow/CfgBuilder.ts` to construct the flat MIR Control Flow Graphs. **(The AST formally ceases to exist after this step).**
- Implement `phase8_borrow/RegionGraph.ts`, `phase8_borrow/LoanTracker.ts`, `phase8_borrow/AsyncBorrowCheck.ts`, and the `phase8_borrow/BorrowChecker.ts` orchestrator.
- Serialize the fully type-checked generic MIR by outputting the complete 6-section AMU file via `AmuWriter.ts`.
- **Acceptance:** Safe borrows pass data-flow checks, and illegal reference aliasings emit detailed invalidation traces.

### Milestone 8 — LSWR, Witness Stamping, and Monomorphization (Phase 9)
- Implement `phase9_mono/LswrResolver.ts` to resolve interface queries against the Conformance Environment.
- Implement `phase9_mono/WitnessStamper.ts` and `phase9_mono/Monomorphizer.ts`.
- **Acceptance:** Generics are monomorphized in MIR, witness UUIDs are stamped, and upstream AMU blocks are deserialized into the local MIR graph.

### Milestone 9 — C Code Generation (Phase 10)
- Implement `phase10_codegen_c/CCodegen.ts`, `phase10_codegen_c/CTypeLayout.ts`, `phase10_codegen_c/CDeclLowering.ts`, `phase10_codegen_c/CStmtLowering.ts`, `phase10_codegen_c/CExprLowering.ts`, `phase10_codegen_c/CAsyncLowering.ts`, `phase10_codegen_c/CClosureLowering.ts`, `phase10_codegen_c/CVtableBuilder.ts`, `phase10_codegen_c/CPanicUnwind.ts`, `phase10_codegen_c/CMangler.ts`, `phase10_codegen_c/IntrinsicRegistry.ts`, `phase10_codegen_c/CEmitter.ts`, and `phase10_codegen_c/RuntimeHeaders.ts`.
- **Acceptance:** Monomorphized MIR compiles to safe, strict-aliasing compliant `.c` and `.h` structures with exact intrinsic conversions, correctly utilizing the embedded runtime headers for atomics and the executor.

### Milestone 10 — Hardening & Transpiler Studio (Phase 11)
- Verify that Phase 11 compiles the generated C using GCC or Clang.
- Implement the React/Vite Studio UI (`src/ui/` and `src/server/StudioServer.ts`) to interactively visualize AST/MIR structures and CLI diagnostics.
- **Acceptance:** The workspace compiles end-to-end and runs successfully.

## 1. Guiding Principles

These rules are non-negotiable for this implementation and must be enforced at every layer.

### 1.1 Correctness First (No Mocking, No Shortcuts)

The compiler pipeline and the generated C code must faithfully and functionally enforce **every semantic guarantee** Aster makes. There are **NO** placeholders, mocked phases, or "to-do" stubs permitted. You are required to implement the literal, working algorithms. Concretely:

- **No Bypassed Phases:** You MUST write the complete, functionally working TypeScript algorithms for complex logic like the Compile-Time Function Evaluation (CTFE) Virtual Machine and the flow-sensitive Region Graph Borrow Checker. They cannot be stubbed out, simplified, or hardcoded to unconditionally return success.
- **Checked Arithmetic:** The generated C code MUST physically include explicit runtime overflow checks for all numeric operations (branching to an actual panic handler), unless the explicit wrapping operators (`+%`, `-%`, `*%`) are used.
- **Bounds-Checked Indexing:** The generated C code MUST physically enforce array and slice bounds at runtime prior to any memory access.
- **Deterministic Drop Order:** The compiler MUST implement the exact control-flow-sensitive static analysis required to inject explicit `drop()` function calls into the generated C code at the precise points dictated by lexical scope, consumption rules, and partial moves.
- **Linear Type Enforcement & Structured Concurrency:** The type-checker MUST physically track and explicitly reject compilation if linear `Task[T]` consumption rules or structured concurrency lifetime invariants are violated.
- **Strict-Aliasing & Atomics Compliance:** The generated C code must compile cleanly without Undefined Behavior, including Type-Based Alias Analysis (TBAA) compliance, and implement correct C11 atomic handoffs for the standard library's synchronization primitives.

### 1.2 C is the New Assembly

The generated C code is **not** intended for human reading. It is to be treated exactly as a native compiler would treat raw IR or machine code output:
- No pretty indentation requirements
- No "readable" identifier names (everything is mangled)
- No avoidance of `goto`, `setjmp`, `longjmp`, void-pointer casting, or manual layout control
- Every language semantic maps to a concrete, zero-overhead C construct
- The C-emitter is authorized and expected to use compiler-specific intrinsics (like `__builtin_add_overflow`) and attributes to achieve safe systems performance.

### 1.3 Self-Hosting Readiness

The TypeScript compiler implementation is architecturally pre-structured for eventual translation into Aster itself. Concretely:
- **No class hierarchies for domain data.** All core data types are plain discriminated-union objects (`{ readonly kind: "...", ... }`) — the direct analog of Aster `enum` variants.
- **No mutable state inside query providers.** Each provider is a memoized pure function.
- **No TypeScript-specific metaprogramming** (decorators, reflect-metadata, etc.). The compiler does not eat its own tail.
- **Explicit error return values.** All fallible functions return `Result<T, DiagnosticError>` rather than throwing, mirroring Aster's `raises` effects.
- **Module boundaries** correspond one-to-one with the Aster module system — each TS `src/compiler/phaseN/` folder is a candidate Aster module.

### 1.4 Exhaustive Language Specification Coverage

Every single section of the Aster language specification (found in `./AsterLanguageSpecificationFinal.md`) must be explicitly addressed. No feature is "left for later" or "not yet implemented" without a hard compile-error rejection at the analysis phase indicating the specific missing capability.

---

## 2. Repository Layout & Folder Structure

```
workspaceroot/
├── eslint.config.js
├── tsconfig.json
├── package.json
├── vite.config.ts            ← Studio UI Vite Config (Airgapped from compiler)
└── src/
    ├── ui/                   ← Studio UI React/Vite Frontend
    │   ├── components/
    │   ├── App.tsx + main.tsx
    │   └── index.html
    ├── server/               ← Studio UI Express Backend (Spawns asterc CLI)
    │   └── StudioServer.ts
    ├── compiler/             ← ALL pure compiler source code lives here
    │   ├── main.ts           ← CLI entry point (`asterc`)
    │   ├── test_runner.ts    ← Test harness script for compiling and validating test packages.
    │   ├── driver/
    │   │   ├── Driver.ts             ← The demand-driven Query Engine orchestrator.
    │   │   ├── Workspace.ts          ← Represents loaded DAG of packages and modules.
    │   │   ├── CacheManager.ts       ← Evaluates SRI/AMU hashes and caches individual query results.
    │   │   └── DiagnosticEngine.ts   ← Centralized error and warning formatting.
    │   ├── common/
    │   │   ├── Span.ts               ← Source location tracking (file, line, col, length).
    │   │   ├── Symbol.ts             ← Global DefId allocation and symbol taxonomy.
    │   │   ├── Types.ts              ← The canonical TypeRepr discriminated union.
    │   │   ├── Result.ts             ← Strict Result<T, E> monad.
    │   │   └── Builtins.ts           ← Hardcoded DefIds for core language primitives.
    │   ├── mir/              ← Core Flat Intermediate Representation schemas
    │   │   └── MirNodes.ts           ← Elemental MIR instructions (Assign, Goto, Branch, etc.) and Aggregate MIR module representation.
    │   ├── amu/              ← STANDALONE AMU serializing layer
    │   │   ├── AmuFormat.ts          ← TypeScript representation of AMU relational schemas.
    │   │   ├── AmuReader.ts          ← Zero-allocation mmap-style binary reader.
    │   │   └── AmuWriter.ts          ← Serializes AmuFormat to deterministic binary files.
    │   ├── phase1_workspace/ ← Filesystem, dependencies, manifests.
    │   │   ├── ManifestParser.ts     ← Parses package.manifest structural records.
    │   │   ├── PackageLoader.ts      ← Loads DAG, enforces Namespace Firewall.
    │   │   └── SriValidator.ts       ← Calculates and verifies cryptographic Merkle hashes.
    │   ├── phase2_lexer/
    │   │   ├── Lexer.ts              ← Translates UTF-8 strings to Token arrays.
    │   │   ├── Token.ts              ← Token definitions and keyword taxonomies.
    │   │   └── Unicode.ts            ← UAX#31 identifier verification and NFC normalization.
    │   ├── phase3_parser/
    │   │   ├── Parser.ts             ← LL(k) recursive descent parser.
    │   │   ├── AstNodes.ts           ← Complete raw Aster AST representation.
    │   │   └── Precedence.ts         ← Precedence climbing mapping.
    │   ├── phase4_resolve/   ← Name resolution & environments.
    │   │   ├── ImportResolver.ts     ← Resolves `use` statement imports.
    │   │   ├── NameBinder.ts         ← Binds paths/locals and reserves intrinsic DefIds.
    │   │   └── ConformanceEnv.ts     ← Populates the witness table Σ.
    │   ├── phase5_signature_type/ ← Signature Typechecking.
    │   │   ├── SignatureCheck.ts     ← Resolves boundary declarations and generic bounds.
    │   │   ├── AttributeEval.ts      ← Evaluates implicit unquotes and validates attributes.
    │   │   └── DelegationExpand.ts   ← Synthesizes forwarding signatures for delegate.
    │   ├── phase6_meta_ctfe/ ← Sandboxed Compile-time evaluation.
    │   │   ├── MetaVm.ts             ← Sandboxed MIR bytecode interpreter for meta functions.
    │   │   ├── CtfeInterpreter.ts    ← Evaluates compile-time const MIR with step limits.
    │   │   ├── HygieneContext.ts     ← Generates unique hygiene IDs for macro expansions.
    │   │   └── QuoteExpander.ts      ← Splicing and AST re-entry to Parser/Resolve.
    │   ├── phase7_body_type/  ← Typechecks internal function expressions.
    │   │   ├── BodyChecker.ts        ← Bidirectional inference for expressions.
    │   │   ├── EffectChecker.ts      ← Raises, async, and unsafe effect boundaries.
    │   │   ├── LinearTypeChecker.ts  ← Tracking linear Task consumption and leaks.
    │   │   └── WhereSolver.ts        ← Generic constraint predicate solver.
    │   ├── phase8_borrow/     ← Borrow checking and MIR Lowering.
    │   │   ├── BorrowChecker.ts      ← Orchestrates all phase 8 functionality
    │   │   ├── CfgBuilder.ts         ← Lowers typed AST bodies to flat MIR Control Flow Graphs.
    │   │   ├── RegionGraph.ts        ← Lifetimes & liveness dataflow analysis.
    │   │   ├── LoanTracker.ts        ← Issues and validates Shared/Unique access loans.
    │   │   └── AsyncBorrowCheck.ts   ← Scoped yields and async borrow validity.
    │   ├── phase9_mono/       ← LSWR and Monomorphization.
    │   │   ├── LswrResolver.ts       ← Resolves generic constraints against Σ.
    │   │   ├── WitnessStamper.ts     ← Allocates deterministic witness UUIDs.
    │   │   └── Monomorphizer.ts      ← Clones and substitutes concrete types in MIR.
    │   └── phase10_codegen_c/
    │       ├── CCodegen.ts           ← Orchestrator.
    │       ├── CTypeLayout.ts        ← C struct layouts, alignment, and name mangling.
    │       ├── CDeclLowering.ts      ← Generates C structures and static type reflection data structures.
    │       ├── CStmtLowering.ts      ← Translates MIR control flow and drops to C basic blocks.
    │       ├── CExprLowering.ts      ← Translates MIR assignments and operations to C.
    │       ├── CAsyncLowering.ts     ← Generates State Machine coroutine structs from MIR.
    │       ├── CClosureLowering.ts   ← Emits closure environment structs and call redirection tables.
    │       ├── CVtableBuilder.ts     ← Generates static intersected vtables and TypeInfo.
    │       ├── CPanicUnwind.ts       ← Unwind jumps and defer scope cleanup.
    │       ├── CMangler.ts           ← Computes deterministic ASCII-safe C identifier names.
    │       ├── IntrinsicRegistry.ts  ← Universal registry for @intrinsic calls.
    │       ├── CEmitter.ts           ← Formats and writes C/H files.
    │       └── RuntimeHeaders.ts     ← Static executor and atomic configurations.
    │
    └── libaster/
        ├── core/
        │   ├── package.manifest
        │   ├── core.aster
        │   ├── core_meta_ast.aster
        │   └── core_ops_impls.aster
        ├── std/
        │   ├── package.manifest
        │   └── std.aster
        ├── external/            ← External dependency test packages
        │   ├── external_a/
        │   │   ├── package.manifest
        │   │   └── external_a.aster
        │   └── external_b/
        │       ├── package.manifest
        │       └── external_b.aster
        ├── c_runtime/
        │   ├── aster_executor.h
        │   └── aster_atomics.h
        └── test/                ← All comprehensive test packages
            ├── comprehensive_good_code/
            │   ├── package.manifest
            │   └── comprehensive_good_code.aster
            ├── comprehensive_good_code_part_two/
            │   ├── package.manifest
            │   └── comprehensive_good_code_part_two.aster
            ├── comprehensive_bad_code/
            │   ├── package.manifest
            │   └── comprehensive_bad_code.aster
            ├── guessing_game/
            │   ├── package.manifest
            │   └── guessing_game.aster
            └── const_fun_quick_test/
                ├── package.manifest
                └── const_fun_quick_test.aster
```

---

## 3. Architecture Philosophy for Self-Hosting Readiness

### 3.1 Data Model Conventions

Every AST node, IR node, and domain type must be a TypeScript discriminated union with a `readonly kind` string field:

```typescript
// Mirrors Aster enum variants — translates directly to:
// enum Expr do
//     IntLiteral(value: I64, suffix: Maybe[NumericSuffix], span: Span)
//     Add(lhs: Expr, rhs: Expr, span: Span)
//     ...
// end
export type Expr =
  | { readonly kind: "IntLiteral"; value: bigint; suffix: NumericSuffix | null; span: SourceSpan }
  | { readonly kind: "Add"; lhs: Expr; rhs: Expr; span: SourceSpan }
  | { readonly kind: "FunctionCall"; callee: Expr; args: Arg[]; span: SourceSpan }
  // ... all other variants
```

**No class inheritance.** No `abstract class AstNode`. All data is plain readonly objects.

### 3.2 Query Provider Convention (Asynchronous & Edge-Tracked)

Because the Compile-Time Function Evaluation (CTFE) engine must explicitly yield to the Node.js event loop to prevent V8 thread-locking, all queries in the demand-driven architecture must be inherently asynchronous.

To enable fine-grained incremental cache invalidation (Section 18.5), the Query Database must mathematically track which queries depend on which other queries. Therefore, query providers do not receive a raw `QueryDatabase` object; they receive a contextual `QueryContext` that intercepts and records demand edges.

```typescript
// The context tracks the caller to build the internal Directed Acyclic Graph (DAG)
export interface QueryContext {
  readonly callerKey: string;
  // Demanding a query automatically registers an edge: callerKey -> requestedKey
  demand<K, V>(queryName: string, key: K): Promise<Result<V, Diagnostic[]>>;
}

// Pattern: async query(key: Key, ctx: QueryContext) => Promise<Result<Value, Diagnostic[]>>
export type QueryFn<K, V> = (key: K, ctx: QueryContext) => Promise<Result<V, Diagnostic[]>>;

export async function resolve_imports(
  module_id: ModuleId,
  ctx: QueryContext
): Promise<Result<ResolvedModule, Diagnostic[]>>
```

### 3.2.1 Query Cache Key Interning

Because the global Query Database (`Map<QueryKey, Promise<Result>>`) relies on strict equality for cache hits, compound query parameters (arrays, objects) must be mathematically interned into primitive string or integer keys to prevent redundant execution.

- **Primitive Keys:** Queries taking a single `DefId` or `ModuleId` use the numeric ID directly as the cache key.
- **Compound Keys:** Queries taking multiple arguments, such as `monomorphize(DefId, Substs)` where `Substs` is a `TypeId[]`, MUST deterministically stringify or bit-pack their arguments.
  - *Example:* A demand for `monomorphize` on `DefId` 14 with generic arguments mapping to `TypeId` 5 and 9 must be interned by the `QueryContext` into a string key: `"14:5,9"`.
- This guarantees `O(1)` cache hits across completely distinct AST branches demanding the same generic instantiation, avoiding catastrophic memory leaks and redundant C-code emission.

### 3.3 Result Type

```typescript
export type Result<T, E> =
  | { readonly ok: true;  readonly value: T }
  | { readonly ok: false; readonly error: E }

export function ok<T, E>(value: T): Result<T, E> { return { ok: true, value } }
export function err<T, E>(error: E): Result<T, E> { return { ok: false, error } }
```

### 3.4 Symbol and DefId

Every named entity in the program receives a globally unique `DefId` (an opaque integer). All cross-phase references use `DefId`, never raw string names. This mirrors Aster's compiler-internal canonical ID model from §14.3.

```typescript
export type DefId = number & { readonly __brand: "DefId" }
```

**Ephemeral DefId Space:** To prevent identifier collisions during concurrent expression-level typechecking and macro expansion, the ID space is mathematically partitioned. Top-level exports and canonical module items use positive integer `DefId`s (which map to AMU Canonical IDs). Local variables inside function blocks, closures, and expression-level macro expansions are allocated strictly from an **Ephemeral DefId Space** (e.g., negative integers, or a bit-masked upper range). Ephemeral IDs are never serialized to the `.amu`.

### 3.5 TypeRepr — Canonical Type Representation

After name resolution, every type is represented as a `TypeRepr` discriminated union. `TypeRepr` values are interned (identical structural types always map to the same canonical `TypeId`), enabling O(1) type equality:

```typescript
export type TypeId = number & { readonly __brand: "TypeId" }

// Represents a specific instantiated interface (e.g., Parser[Text])
export type InterfaceInstance = {
  readonly defId: DefId;       // The ID of the base interface declaration
  readonly args: TypeId[];     // Generic parameters, if any
}

// Represents the bound of an associated type (e.g., Element == U8)
export type AssocBound = {
  readonly assocDefId: DefId;  // The ID of the `type Element` declaration inside the interface
  readonly args: TypeId[];     // Required to track GAT instantiations
  readonly type: TypeId;       // The concrete type it is bound to (e.g., U8)
}

export type TypeId = number & { readonly __brand: "TypeId" }

// Represents a specific instantiated interface (e.g., Parser[Text])
export type InterfaceInstance = {
  readonly defId: DefId;       // The ID of the base interface declaration
  readonly args: TypeId[];     // Generic parameters, if any
}

// Represents the bound of an associated type (e.g., Element == U8)
export type AssocBound = {
  readonly assocDefId: DefId;  // The ID of the `type Element` declaration inside the interface
  readonly args: TypeId[];     // Required to track GAT instantiations
  readonly type: TypeId;       // The concrete type it is bound to (e.g., U8)
}

export type TypeRepr =
  | { readonly kind: "Primitive"; prim: PrimitiveType }
  | { readonly kind: "Struct";    defId: DefId; args: TypeId[] }
  | { readonly kind: "Enum";      defId: DefId; args: TypeId[] }
  | { readonly kind: "Ref";       inner: TypeId; mutable: boolean }
  | { readonly kind: "Ptr";       inner: TypeId }
  | { readonly kind: "Tuple";     elems: TypeId[] }
  | { readonly kind: "Array";     elem: TypeId; length: bigint }
  | { readonly kind: "Span";      elem: TypeId }
  | { readonly kind: "Fn";        params: TypeId[]; ret: TypeId; raises: TypeId[] }
  | { readonly kind: "Sum";       arms: TypeId[] }    // anonymous A|B|C, normalized sorted
  | { readonly kind: "StructRecord"; fields: Map<string, TypeId>; open: boolean }
  | {
      readonly kind: "Any";

      // Handles both single interfaces and intersections: `any (Reader & Parser[Text])`
      // Must be canonically sorted FIRST by `defId`, and THEN recursively by the `args` array
      // during construction to guarantee O(1) deterministic structural equality.
      readonly interfaces: ReadonlyArray<InterfaceInstance>;

      // Handles existential associated types: `where Element == U8`
      // Must be canonically sorted by `assocDefId` during construction.
      readonly assocBounds: ReadonlyArray<AssocBound>;
    }
  | { readonly kind: "Never" }
  | { readonly kind: "Void" }
  | { readonly kind: "TypeVar";   id: number }        // unresolved inference variable
  | { readonly kind: "Task";      result: TypeId }
  | { readonly kind: "MutBypass"; inner: TypeId }
  | { readonly kind: "Maybe";     inner: TypeId }
  | { readonly kind: "Union";     defId: DefId; args: TypeId[] }
  | { readonly kind: "Opaque";    defId: DefId; args: TypeId[] }
  // Poison state for error recovery. Any operation involving an Error type natively evaluates to Error without emitting new diagnostics.
  | { readonly kind: "Error" }
```

---

## 4. Module Map

The following TypeScript modules correspond to the final Aster modules they will compile into after bootstrapping (once they have been rewritten one-by-one in Aster such that they can then be transpiled to C using the initial Typescript transpiler implemented by this plan, when it is finished):

| TypeScript Source Path | Target Aster Module (Post-Bootstrap) | Purpose & Architectural Boundary |
|---|---|---|
| `src/compiler/main.ts` | `asterc.main` | Compiler CLI entry point and argument parsing orchestrator. |
| `src/compiler/driver/Driver.ts` | `asterc.driver.orchestrator` | The demand-driven Query Engine orchestrator. |
| `src/compiler/driver/Workspace.ts` | `asterc.driver.workspace` | Memory representation of packages, modules, and file assets. |
| `src/compiler/driver/CacheManager.ts` | `asterc.driver.cache` | Evaluates SRI/AMU hashes and caches individual query results. |
| `src/compiler/driver/DiagnosticEngine.ts` | `asterc.driver.diagnostic` | Centralized formatter and printer for errors and warnings. |
| `src/compiler/common/Span.ts` | `asterc.common.span` | Source location tracking structure (file index, line, column, length). |
| `src/compiler/common/Symbol.ts` | `asterc.common.symbol` | Global `DefId` allocation, symbol tracking, and taxonomy. |
| `src/compiler/common/Types.ts` | `asterc.common.types` | Canonical `TypeRepr` and `TypeId` representation schemas. |
| `src/compiler/common/Result.ts` | `asterc.common.result` | Strict monadic `Result[T, E]` type representation. |
| `src/compiler/common/Builtins.ts` | `asterc.common.builtins` | Hardcoded `DefId` allocations for intrinsic language primitives. |
| `src/compiler/mir/MirNodes.ts` | `asterc.mir.nodes` | Elemental MIR instructions (Assign, Goto, Branch, etc.) and Aggregate MIR module representation |
| `src/compiler/amu/AmuFormat.ts` | `asterc.amu.format` | Logical schema definitions for the relational 6-section AMU layout. |
| `src/compiler/amu/AmuReader.ts` | `asterc.amu.reader` | Zero-allocation binary parser mapping files directly via DataViews. |
| `src/compiler/amu/AmuWriter.ts` | `asterc.amu.writer` | Serialization engine writing deterministic, sorted binary AMU files. |
| `src/compiler/phase1_workspace/ManifestParser.ts` | `asterc.phase1.manifest` | Out-of-syntax parser for `package.manifest` files. |
| `src/compiler/phase1_workspace/PackageLoader.ts` | `asterc.phase1.loader` | Resolves dependency DAG and enforces Namespace Firewalls. |
| `src/compiler/phase1_workspace/SriValidator.ts` | `asterc.phase1.sri` | Computes and verifies Merkle package identity and lock hashes. |
| `src/compiler/phase2_lexer/Lexer.ts` | `asterc.phase2.lexer` | Translates validated UTF-8 source strings into raw token arrays. |
| `src/compiler/phase2_lexer/Token.ts` | `asterc.phase2.token` | Complete token definition mappings and keyword tables. |
| `src/compiler/phase2_lexer/Unicode.ts` | `asterc.phase2.unicode` | UAX#31 identifier validation and NFC normalization. |
| `src/compiler/phase3_parser/Parser.ts` | `asterc.phase3.parser` | Hand-written LL(k) parser with token-lookahead error recovery. |
| `src/compiler/phase3_parser/AstNodes.ts` | `asterc.phase3.ast` | Raw structural AST node discriminated-union definitions. |
| `src/compiler/phase3_parser/Precedence.ts` | `asterc.phase3.precedence` | Operator mapping definitions for precedence climbing. |
| `src/compiler/phase4_resolve/ImportResolver.ts` | `asterc.phase4.import` | Evaluates file-local scope and module alias imports. |
| `src/compiler/phase4_resolve/NameBinder.ts` | `asterc.phase4.binder` | Maps textual identifiers to permanent, unique `DefId`s. |
| `src/compiler/phase4_resolve/ConformanceEnv.ts` | `asterc.phase4.conformance` | Populates the local module witness environment Σ. |
| `src/compiler/phase5_signature_type/SignatureCheck.ts` | `asterc.phase5.signature` | Typifies external boundary layouts, structures, and parameters. |
| `src/compiler/phase5_signature_type/AttributeEval.ts` | `asterc.phase5.attribute` | Evaluates structural properties, layout markers, and macros. |
| `src/compiler/phase5_signature_type/DelegationExpand.ts`| `asterc.phase5.delegate` | Synthesizes forwarding method boundaries for `delegate` blocks. |
| `src/compiler/phase6_meta_ctfe/MetaVm.ts` | `asterc.phase6.metavm` | Sandboxed MIR bytecode interpreter running macro expansions. |
| `src/compiler/phase6_meta_ctfe/CtfeInterpreter.ts` | `asterc.phase6.ctfe` | Evaluates compile-time const MIR with step limits. |
| `src/compiler/phase6_meta_ctfe/HygieneContext.ts` | `asterc.phase6.hygiene` | Generates macro expansion tags to prevent variable leaks. |
| `src/compiler/phase6_meta_ctfe/QuoteExpander.ts` | `asterc.phase6.quote` | Manages quote templates and AST injection unquote splicing. |
| `src/compiler/phase7_body_type/BodyChecker.ts` | `asterc.phase7.body` | Performs bidirectional type inference on block-level statements. |
| `src/compiler/phase7_body_type/EffectChecker.ts` | `asterc.phase7.effect` | Enforces structural constraints on raises, async, and unsafe barriers. |
| `src/compiler/phase7_body_type/LinearTypeChecker.ts` | `asterc.phase7.linear` | Enforces linear `Task[T]` consumption invariants and bounds. |
| `src/compiler/phase7_body_type/WhereSolver.ts` | `asterc.phase7.where` | HM solver validating associated types and constraint requirements. |
| `src/compiler/phase8_borrow/CfgBuilder.ts` | `asterc.phase8.cfg` | Lowers fully typified AST bodies into flat MIR representations. |
| `src/compiler/phase8_borrow/RegionGraph.ts` | `asterc.phase8.region` | Builds lifetimes and data-flow liveness graphs. |
| `src/compiler/phase8_borrow/LoanTracker.ts` | `asterc.phase8.loan` | Tracks shared/unique loan instances and flags invalidation paths. |
| `src/compiler/phase8_borrow/AsyncBorrowCheck.ts` | `asterc.phase8.async` | Asserts borrow consistency across async task yield boundaries. |
| `src/compiler/phase9_mono/LswrResolver.ts` | `asterc.phase9.lswr` | Resolves interface queries to a single witness instance in Σ. |
| `src/compiler/phase9_mono/WitnessStamper.ts` | `asterc.phase9.witness` | Generates deterministic UUIDs for generic instantiation types. |
| `src/compiler/phase9_mono/Monomorphizer.ts` | `asterc.phase9.monomorphizer` | Specializes generic declarations and inline items to static MIR. |
| `src/compiler/phase10_codegen_c/CCodegen.ts` | `asterc.phase10.codegen` | Code-generation pipeline orchestrator mapping MIR structures. |
| `src/compiler/phase10_codegen_c/CTypeLayout.ts` | `asterc.phase10.layout` | Computes struct size, padding alignment, and zero-size layouts. |
| `src/compiler/phase10_codegen_c/CDeclLowering.ts` | `asterc.phase10.decl` | Translates struct, union, and enum declarations to target C typedefs. |
| `src/compiler/phase10_codegen_c/CStmtLowering.ts` | `asterc.phase10.stmt` | Transforms MIR basic blocks, branches, and drops to C control flow. |
| `src/compiler/phase10_codegen_c/CExprLowering.ts` | `asterc.phase10.expr` | Lowers MIR assignments, references, and casts to C statements. |
| `src/compiler/phase10_codegen_c/CAsyncLowering.ts` | `asterc.phase10.async` | Restructures async MIR blocks into cooperative state machine structs. |
| `src/compiler/phase10_codegen_c/CClosureLowering.ts` | `asterc.phase10.closure` | Encapsulates environments and routes closure parameters. |
| `src/compiler/phase10_codegen_c/CVtableBuilder.ts` | `asterc.phase10.vtable` | Builds interface-conforming fat-pointer records and TypeInfo. |
| `src/compiler/phase10_codegen_c/CPanicUnwind.ts` | `asterc.phase10.unwind` | Inserts `setjmp`/`longjmp` recovery structures and defer scopes. |
| `src/compiler/phase10_codegen_c/CMangler.ts` | `asterc.phase10.mangler` | Converts type names and paths into ASCII-safe, unique C labels. |
| `src/compiler/phase10_codegen_c/IntrinsicRegistry.ts` | `asterc.phase10.intrinsic` | Intercepts operations marked `@intrinsic` and substitutes inline C operations. |
| `src/compiler/phase10_codegen_c/CEmitter.ts` | `asterc.phase10.emitter` | Formats and writes C/H files. |
| `src/compiler/phase10_codegen_c/RuntimeHeaders.ts` | `asterc.phase10.headers` | Embeds the C runtime headers (`aster_executor.h`, `aster_atomics.h`). |

---

## 5. Compilation Pipeline Overview (Demand-Driven Architecture)

Aster uses a **Demand-Driven (Query-Based) Architecture** (similar to Rust's Salsa framework or C#'s Roslyn). Instead of executing in rigid chronological passes where the entire project is parsed, then type-checked, then lowered, the compiler acts as a memoized database of pure functions (queries).

This completely eliminates the circular dependency between macro expansion, type introspection, and MIR lowering natively:

```text
[Driver] ── asks ──► `codegen_c(Workspace)`
                           │
                           ├── demands ──► `monomorphize(main)`
                           │                     │
                           │                     ├── demands ──► `mir_of(main)` ◄─── [Writes Full AMU to disk if dirty]
                           │                     │                     │
                           │                     │                     ├── demands ──► `typecheck_body(main)`
                           │                     │                     │
                           │                     │                     └── demands ──► `signature_of(main)` ◄─── [Reads AMU Sec 3 & 4 if cached]
                           │                     │                                           │
                           │                     │                                           └── demands ──► `resolve_module(...)` ◄─── [Reads AMU Sec 0, 1 & 2 if cached]
                           │                     │
                           │                     └── demands ──► `lswr_resolve(Constraint)`
                           │
                           └── (If macro hit) ── demands ──► `ctfe_eval(MacroDefId)`
                                                                       │
                                                                       └── demands ──► `mir_of(MacroDefId)` ◄─── [Reads AMU Sec 5 if cached dependency]
                                                                                             │
                                                                                             └── demands ──► `typecheck_body(MacroDefId)`
                                                                                                                   │
                                                                                                                   └── demands ──► `signature_of(...)`
```

**Always-On AMU Caching:**
The `.amu` binary format is not merely an alternative output target; it is the **persistent, disk-backed cache** of the Query Database itself.
1. **Validation & Resolution:** When a module is resolved, the engine immediately reads **Sections 0, 1, and 2** to verify cryptographic SRI hashes and populate the identifier string pool.
2. **Signature Queries:** The engine attempts to answer `signature_of` queries by reading **Sections 3 and 4** from the cache.
3. **Execution Queries:** The engine attempts to answer `mir_of` queries for macros or monomorphization by reading **Section 5** from the cache.
If a module's source has changed (or no `.amu` exists), the engine executes the query by parsing and typechecking the source, and then **always** automatically serializes the full 6-section result into a fresh `.amu` file to accelerate future queries and linking.

**How it solves the Compile-Time Execution Paradox:**
When the compiler encounters a `meta fun` or `const fun` macro call inside `typecheck_body`, it doesn't need a special separate pass to run it. It simply requests the `ctfe_eval` query for that macro. The query engine automatically traverses backwards, demanding the MIR, which demands the type-checked body of the macro. The macro is compiled "just-in-time" into MIR and executed by the VM, and the resulting AST is spliced back into the original caller's context to finish typechecking.

Because of this, **"Phases" in this document refer to Logical Query Stages (groups of related queries), not strictly chronological steps.**

Each query is memoized. If an error occurs during a query, the error is attached to the query's result and the engine halts dependent computations gracefully.

### 5.1 Query Cycle Detection (Async-Safe)

Because the compiler evaluates lazily via a dependency graph rather than strict chronological passes, user-authored code containing logical cycles (e.g., a `meta fun A` that demands the signature of `Type B`, whose layout evaluates a `const fun` that calls `meta fun A`) will cause infinite recursion.

The `QueryDatabase` (`driver/Driver.ts`) MUST implement strict, async-safe cycle detection:
1. **Per-Execution-Path Tracking:** Cycle detection absolutely cannot use a global `Set`. Because Node.js processes queries concurrently, a global `Set` would falsely flag concurrent, independent demands for the same key as a cycle. Instead, the active call stack must be tracked strictly **per execution path**.
2. **Contextual Stack:** The `QueryContext` (defined in Section 3.2) must carry an immutable array or linked list of the active query keys that led to its execution (the `callStack`).
3. **Cycle Trap:** When `ctx.demand(queryName, key)` is invoked, it checks if `(queryName, key)` already exists in its local `callStack`.
   - If it **does** exist in the local stack, it is a true circular dependency. The context MUST instantly short-circuit and return `E0000: Cyclic query dependency detected`. This guarantees the compiler gracefully reports the exact loop path without crashing.
   - If it **does not** exist in the local stack, but *is* currently executing in a completely different concurrent path (tracked globally by the database), it is NOT a cycle. The context simply `await`s the pending Promise provided by the global memoization cache.
*(Note: Because macro expansion and `const fun` evaluation naturally demand `mir_of`, which in turn demands `typecheck_body`, this cycle trap natively prevents macros from infinitely recursing or attempting to inspect the `signature_of` a type that the macro itself is currently in the process of generating).*

---

## 6. Phase 0: Bootstrap, Tooling, AMU, MIR, and Test Harness

### 6.1 Project Initialization

- Install all dependencies from `package.json` exactly as provided.
- Confirm `eslint.config.js` is applied globally.
- Add `vite.config.ts` only for the optional browser studio frontend. The compiler itself (`asterc`) runs via `tsx src/compiler/main.ts`.

### 6.2 CLI Entry Point (`src/compiler/main.ts`)

The CLI accepts:
```text
asterc build <package.manifest | single.aster> [--output <dir>] [--emit c|amu|obj|bin|ast-json|ir-json] [--cc <path>] [--panic abort|unwind] [--profile-meta] [--allow-meta-*] [--ctfe-step-limit <number>] [--max-errors <number>] [-Werror] [-Wno-<warning-code>] [--format human|json]
asterc pkg lock <package.manifest_or_dir>
```

The driver:
1. Parses CLI flags into a `CompilerConfig` value object. The `--ctfe-step-limit` overrides the default 10,000,000 operation limit. The `--max-errors flag` (default: 50) caps the number of error level diagnostics before the compiler forces an early intra-phase halt. `--format json` forces all stderr output to emit structural JSON arrays for Studio/LSP consumption.
2. If `pkg lock` is invoked, calculates the Package Identity Hash per §14.6.5 and injects it into the `package.manifest` file.
3. Loads the package workspace via `phase1_workspace/PackageLoader.ts`.
4. Constructs the central `QueryDatabase` and registers all query providers.
5. Invokes the root queries (e.g., `codegen_workspace`), which demand-drive the rest of the compilation dynamically based on dependencies.
6. Emits all diagnostics to stderr with file:line:col anchors.

### 6.2.1 CLI `--emit` Output Modes

The `--emit` flag dictates the terminal query requested from the Query Engine:

- `--emit amu`: The driver demands the `update_amu_cache(Workspace)` query. The compiler evaluates the workspace through MIR generation, writes the `.amu` files to disk (as it inherently does when encountering dirty code), and then halts without proceeding to monomorphization or C codegen.
- `--emit c`: The driver demands the `codegen_c(Workspace)` query. The compiler implicitly updates all `.amu` caches as a natural prerequisite to generating MIR, and then emits the raw, mangled `.c` and `.h` files to the output directory.
- `--emit obj`: The driver demands `emit_object(Workspace)`. It performs the same steps as `--emit c`, and then invokes the system C compiler (`gcc` or `clang` or `msvc` as specified by `--cc`) on the generated `.c` files to produce native object files (`.o` or `.obj`).
- `--emit ast-json`: The driver requests `parse_file` for all files and dumps the raw AST arrays.
- `--emit ir-json`: The driver requests `monomorphize_all` and dumps the complete `MonoIr` structure to stdout.

### 6.2.2 The `pkg lock` Merkle Hash Generator

When `asterc pkg lock` is invoked, the driver executes the precise mathematical hashing requirements from Spec §14.6.5:
1. Parse the existing `package.manifest` structurally (ignoring the current `hash` field).
2. Gather all `.aster` files enclosed by the `modules` Namespace Firewall constraint.
3. **Canonicalize and sort** the filesystem paths alphabetically to ensure identical OS traversal order.
4. Read the exact UTF-8 byte contents of each file.
5. Feed the sorted paths, the UTF-8 file bytes, and the structural byte-representation of the `package.manifest` into a deterministic cryptographic hash function (such as SHA-256).
6. Rewrite the `package.manifest` to explicitly include this generated `hash: "0x..."` value.

### 6.2.3 Synthesizing Ephemeral Boundaries (Single-File CLI Mode)

When the user runs `asterc build script.aster` (providing a single source file instead of a `package.manifest`), the CLI orchestrator intercepts the call to satisfy Spec §14.6.4 and §14.6.5.

The CLI executes the following logic internally to synthesize the ephemeral context:
1. **Determine Target:** The orchestrator runs a fast-pass over the file's raw text. If it detects a top-level `main` function, it defaults to `--target executable`. Otherwise, it defaults to `--target library` (unless explicitly overridden via CLI flags).
2. **Synthesize Manifest:** The CLI allocates a synthetic `PackageManifest` object in memory:
   - `name`: Derived from the file's basename (e.g., `"script"`).
   - `modules`: A single-element array containing the basename `["script"]`.
   - `dependencies`: Empty (`{}`).
   - `meta_capabilities`: All set to `false` unless explicitly granted by `--allow-meta-*` CLI flags.
3. **Synthesize Hash:** The CLI reads the UTF-8 bytes of `script.aster`, applies SHA-256, and injects this hash directly into the synthetic `PackageManifest`.
4. **Handoff:** This synthetic manifest object is passed directly into the `PackageLoader`. Because the loader is architected to operate on the TypeScript interface `PackageManifest` rather than performing its own disk I/O, the rest of the compiler remains completely unaware that the manifest never existed on disk.

### 6.3 Diagnostic Engine (`driver/DiagnosticEngine.ts`)

All diagnostics are first-class values:
```typescript
export type Severity = "fatal" | "error" | "warning" | "note"

export type Trace = {
  readonly message: string;
  readonly span: SourceSpan;
}

export type QuickFix = {
  readonly message: string;
  readonly replacementText: string;
  readonly span: SourceSpan;
}

export type Diagnostic = {
  readonly severity: Severity
  readonly code:     string       // e.g. "E0001", "W0015"
  readonly message:  string
  readonly span:     SourceSpan
  readonly related:  ReadonlyArray<Trace>        // Satisfies §14.5.1 "chain-reaction trace paths"
  readonly quickfixes: ReadonlyArray<QuickFix>   // Satisfies §14.5.4 "structured quick-fix payloads"
}
```

Diagnostics are **never** thrown as JavaScript exceptions. They are collected into an array within the `DiagnosticEngine`.

**Query Hitting and Error Poisoning:**
- **`fatal`**: Used ONLY for catastrophic systemic failures (e.g., Invalid UTF-8, File I/O failure, SRI Hash Mismatch, Namespace Firewall breach). Emitting a `fatal` diagnostic instantly aborts execution and terminates the process.
- **`error`**: Used for standard semantic violations (e.g., Type Mismatch, Unresolved Name, Borrow Violation). Emitting an `error` increments the error count and substitutes an ephemeral, in-memory placeholder (such as `{ kind: "ErrorExpr" }` or `{ kind: "Error" }` in `TypeRepr`) into the query result. This "poisoning" exists **strictly in memory** to prevent the current query from crashing, allowing the compiler to continue analyzing the rest of the AST and report multiple diagnostics.
However, if a query yields a poisoned result, downstream queries dependent on it will short-circuit. **These poisoned in-memory structures never reach the MIR lowering stage, and are absolutely NEVER serialized into the binary `.amu` format.** The AMU format remains strictly reserved for perfectly validated, successful compilations. If the total error count exceeds `--max-errors`, the engine halts immediately.

**Memoization of Poison:** Crucially, when a query provider emits an `error` diagnostic and yields a poisoned result (like an `Error` TypeRepr), the Query Engine **must still memoize this poisoned result** in the active, ephemeral Node.js memory graph for the duration of the process. This prevents the compiler from redundantly re-executing the failing query, which would otherwise result in duplicate error diagnostics being printed to the console every time a downstream query demands that same dependency.

**Taint Tracking:** To prevent the compiler from serializing mathematically invalid AST/MIR structures to the persistent `.amu` disk cache, the `DiagnosticEngine` must maintain a Taint Registry. Whenever a query emits an `error` or `fatal` diagnostic, the `DiagnosticEngine` intrinsically flags the originating `ModuleId` (and all modules that structurally depend on it) as **Tainted**. The "Taint Barrier" (Section 14.10) checks this registry to guarantee that in-memory poison is never written to disk.

### 6.4 Test Harness

The test harness is a TypeScript script (`src/compiler/test_runner.ts`) that:
1. **Must** compile `comprehensive_good_code.aster`, `comprehensive_good_code_part_two.aster`, `guessing_game.aster`, and `const_fun_quick_test.aster` (via the proper `package.manifest`-loading transpiler CLI, with their depenencies loaded correctly). All four **must** succeed (zero error-level diagnostics, generated C **must** compile and link successfully with a C compiler if available for testing when C code generation is fully implemented).
2. **Must** compile `comprehensive_bad_code.aster` (with its dependencies loaded correctly). It **must** fail with all of the appropriate diagnostics emitted for each compiler part relative to the content of the code at that time (you may read its contents to verify if necessary but you are prohibited from editing it).
3. Reports a PASS/FAIL summary of emitted diagnostics or lack thereof to stdout.

The test runner must be runnable as `npm run test` (add this to `package.json` `scripts`). CI should run this on every commit.

### 6.5 Common Types and Architecture Base

To establish the compiler's foundational data structures, the driver and common modules must be implemented before any parsing occurs. This includes the CLI orchestrators (`driver/Driver.ts`, `main.ts`, `driver/Workspace.ts`), the full AMU serialization format (Sections 0-5), the common MIR types, and the shared data models (`common/Span.ts`, `common/Symbol.ts`, `common/Types.ts`, `common/Result.ts`, `common/Builtins.ts`).

---

## 7. Phase 1: Workspace, Manifests, and Cryptographic Loading

**Input:** `package.manifest` files, dependency paths
**Output:** `WorkspaceDag` mapping packages, module scopes, and AMU binaries
**Source:** `phase1_workspace/`

### 7.1 Package Manifest (`ManifestParser.ts`)

In accordance with Spec §14.6.1, the `package.manifest` uses a simple structural-record-esque syntax that is **natively evaluated by the compiler's dedicated manifest file parser.** To be clear, `package.manifest` files are **NOT** Aster source code and the manifest file parser is **NOT** related to the Phase 3 source code parser. The manifest file parser extracts the following explicitly validated fields:

```typescript
type PackageManifest = {
  name: string
  hash?: string              // Package Identity Hash (Merkle lock, §14.6.5)
  version: string            // SemVer string
  target: "library" | "executable"
  modules: string[]          // allowed module namespace list (Namespace Firewall §14.6.2)
  dependencies: Record<string, { version: string; hash: string }> // SRI hash locks (§14.6.5)
  meta_capabilities: {
    read_env: boolean
    filesystem: boolean
    network: boolean
  }
}
```

**Namespace Firewall (§14.6.2):** For every parsed source file within the package, the compiler strictly validates that the `module` declaration path exists within the `modules` array. If a file attempts to claim a module path not explicitly authorized in the manifest, the compiler must instantly halt with a fatal security violation: `E0301: Module path not declared in Namespace Firewall of package.manifest`.

**Ephemeral Mode (§14.6.4, §14.6.5):** If the compiler is invoked on a single `.aster` file without a physical `package.manifest`, the compiler intrinsically synthesizes an ephemeral manifest in memory:
- `name = basename`
- `modules = [basename]`
- All `meta_capabilities = false`.
- The Package Identity Hash is synthesized directly from the normalized UTF-8 bytes of the single file, bypassing directory-level Merkle generation.
- Because `PackageLoader.ts` consumes the TypeScript `PackageManifest` interface natively, it treats this memory-synthesized object identically to a disk-backed manifest. The pipeline executes without special-case logic downstream.

### 7.2 Package Loader & Cryptographic Verification (`PackageLoader.ts`, `SriValidator.ts`)

The `PackageLoader` recursively maps and loads all dependency packages. For `core` and `std`, the packages are bundled at `src/libaster/core/` and `src/libaster/std/`. For this transpiler implementation, 3rd party packages are located by filesystem path relative to a configured `ASTER_PATH` environment variable.

**Dependency Hash Validation (SRI Lock, §14.6.5):**
To guarantee reproducible software supply chains, the `SriValidator` MUST perform strict cryptographic verification before parsing any dependency code.

1. **Calculate the Package Identity Hash (Merkle Derivation):** For each loaded dependency, the loader dynamically calculates a Merkle-style hash. It must:
   - Walk the dependency's directory to gather all `.aster` files enclosed by its `modules` boundary.
   - Strictly **canonicalize and alphabetically sort** the filesystem paths.
   - Read the exact byte-for-byte UTF-8 contents of those files.
   - Read the structural contents of the dependency's `package.manifest` (explicitly stripping/excluding the `hash` field's own value from the calculation).
   - Feed these ordered inputs into a deterministic cryptographic hash function (such as SHA-256).
2. **Enforce the Lock:** The loader strictly compares this dynamically calculated hash against the `hash` string explicitly written inside the parent package's `dependencies` block.
3. **Fatal Mismatch:** If the hashes differ by even a single bit, the loader must refuse to parse the dependency and immediately abort compilation with `E0305: Fatal Dependency Integrity Hash Mismatch`.

**Dependency loading order:** Topological sort of the dependency graph. Circular dependencies are a hard error: `E0302: Circular package dependency detected`.

**Workspace Dag Generation:** The finalized output of Phase 1 is a structural `WorkspaceDag` object mapping each module's verified file lists, package security capabilities, and associated `.amu` cache coordinates. Phase 1 is completely independent of syntactic Aster analysis or `DefId` allocation, acting as a structural firewall layer.

---

## 8. Phase 2: Lexer

**Input:** Raw UTF-8 source bytes
**Output:** `Token[]` via `lex_file(file_id)` query
**Source:** `phase2_lexer/Lexer.ts`

### 8.1 Token Types (`Token.ts`)

```typescript
export type TokenKind =
  // Literals
  | "IntLit" | "FloatLit" | "StringLit" | "ByteLit" | "CharLit"
  // Identifiers and keywords (all spec keywords from §3.2 are individual kinds)
  | "Ident"
  | "module" | "use" | "pub" | "static" | "const" | "fun"
  | "struct" | "enum" | "union" | "interface" | "conform" | "using"
  | "extend" | "type" | "opaque" | "extern" | "meta" | "view"
  | "given" | "with" | "is" | "if" | "then" | "else"
  | "match" | "case" | "when" | "while" | "for" | "in" | "loop"
  | "break" | "continue" | "return" | "let" | "var" | "ref"
  | "mut" | "move" | "defer" | "raise" | "raises" | "handle"
  | "try" | "panic" | "async" | "await" | "spawn" | "unsafe"
  | "any" | "where" | "depends" | "Self" | "do" | "end" | "as"
  | "to" | "delegate" | "ptr" | "and" | "or" | "quote"
  | "true" | "false"
  // Punctuation/operators (all from §3.6 and §18 grammar)
  | "(" | ")" | "[" | "]" | "{" | "}"
  | "." | ".." | "..=" | "..." | "::" | ":"  | ","  | ";"| "?"
  | "=" | "=>" | "->"
  | "+" | "-" | "*" | "/" | "%" | "!" | "~"
  | "+%" | "-%" | "*%"
  | "&" | "|" | "^" | "<<" | ">>"
  | "+=" | "-=" | "*=" | "/=" | "%=" | "+%=" | "-%=" | "*%="
  | "&=" | "|=" | "^=" | "<<=" | ">>="
  | "==" | "!=" | "<" | ">" | "<=" | ">="
  | "|>"
  | "#{"                         // unquote operator
  | "@"
  | "'"                          // label prefix
  | "Newline" | "Semicolon"      // terminators
  | "EOF"
```

Each `Token` carries:
```typescript
export type Token = {
  readonly kind:    TokenKind
  readonly text:    string        // raw lexeme
  readonly span:    SourceSpan
  readonly value?:  LiteralValue  // parsed value for literals
}
```

### 8.2 UTF-8 Validation

Before tokenizing, validate that the source bytes are valid UTF-8. On failure, emit `E0001: Source file contains invalid UTF-8` and abort.

### 8.3 Unicode Identifier Handling (`Unicode.ts`)

Implementing §3.5 requirements:

**XID_Start / XID_Continue (UAX #31):**
Use a precomputed lookup table for the Unicode properties. The identifier start character is:
- ASCII letter, underscore, or any Unicode code point ≥ U+00A0 with XID_Start.

Subsequent characters: XID_Continue.

**NFC Normalization:**
After lexing an identifier, apply NFC normalization. All symbol table lookups compare against NFC-normalized forms.

**UTS #39 Confusable Warnings:**
Maintain a per-scope table of identifier characters for the current lexical scope. After name resolution, scan sibling bindings for Unicode confusables and emit `W0039` warnings.

### 8.4 Newline Significance (§3.6)

Newlines are significant statement terminators **unless** one of the following is true:
- The current token is an operator: `+`, `-`, `*`, `/`, `%`, `+%`, `-%`, `*%`, `&`, `|`, `^`, `<<`, `>>`, `and`, `or`, `==`, `!=`, `<`, `>`, `<=`, `>=`, `=`, `|>`, `..`, `..=`, `,`, `->`, `=>`, `:`
- We are inside unclosed `(`, `[`, or `{`

In these cases, the newline token is suppressed and not emitted.

### 8.5 Literal Parsing

**Integers:**
- Decimal: strip underscores, parse as `BigInt`.
- Hex (`0x`): strip underscores, parse.
- Binary (`0b`): strip underscores, parse.
- Suffix: if the literal is followed immediately (no space) by `_` then an identifier, record the suffix (e.g., `u8`, `i32`, `f64`, `usize`).
- Range validation happens in the `typecheck_body` query when the target type is known.

**Floats:**
- Standard `1.0`, `1e4`, `1.5e-3`. Strip underscores.
- Suffix: same as integers (`_f32`, `_f64`).
- IEEE 754: store as a string internally until typechecking assigns the concrete float type.

**Strings (`"..."`):**
- Process escape sequences: `\\`, `\"`, `\n`, `\r`, `\t`, `\0`, `\u{XXXXXX}`.
- For `\u{...}`: parse hex digits, validate the code point is a Unicode scalar value (not a surrogate U+D800–U+DFFF, not > U+10FFFF). Emit `E0002: Invalid Unicode scalar value in string literal` on failure.
- Store as raw UTF-8 string with escapes resolved.

**Byte strings (`b"..."`):**
- Same as strings but restricted: `\u{...}` sequences must resolve to values ≤ 255.
- Store as `Uint8Array`.

**Char literals (`'...'`):**
- Single character or escape sequence.
- `\u{...}` validated as Unicode scalar value (must not be surrogate).
- Store as code point `number`.

### 8.6 Line Comments and Block Comments

- `//` comments: consume to end of line (newline not consumed).
- `/* ... */` block comments: **nested** (per §3.4). Track nesting depth. Implement carefully to avoid consuming surrounding content.
- Comments are discarded from the token stream.

---

## 9. Phase 3: Parser and AST

**Input:** `Token[]` via `lex_file`
**Output:** `RawModule` via `parse_file(file_id)`
**Source:** `phase3_parser/Parser.ts`, `phase3_parser/AstNodes.ts`
**Note:** Beyond the information below, keep in mind there is also a comprehensive EBNF for the language at the end of `AsterLanguageSpecificationFinal.md` that can be referenced as needed.

### 9.1 AST Node Taxonomy (`AstNodes.ts`)

Every node carries a `span: SourceSpan`. The complete discriminated-union AST for every grammar production in §18 must be represented. Key categories:

**Declarations:**
```typescript
export type ErrorDecl = { kind: "ErrorDecl"; span: SourceSpan }

export type Decl =
  | ModuleDecl | ImportDecl | ConstDecl | StaticDecl | FunDecl
  | StructDecl | EnumDecl | UnionDecl | InterfaceDecl | ConformDecl
  | ExtendDecl | TypeAliasDecl | OpaqueTypeDecl | ExternDecl
  | UsingConformDecl | UnquoteDecl
  | ErrorDecl

export type UsingConformDecl =
  | { kind: "UsingTypeToInterface"; target: TypeNode; iface: TypeNode; span: SourceSpan }
  | { kind: "UsingFromExpression"; expr: Expr; span: SourceSpan }

// Delegate is strictly an internal block member, not a general Decl.
export type DelegateDecl = { kind: "Delegate"; targets: string[]; toField: string; span: SourceSpan }

// Explicit member unions matching EBNF Section 18
export type ConformMember =
  | TypeAliasDecl | ConstDecl | FunDecl | DelegateDecl
  | ErrorDecl

export type ExtendMember =
  | FunDecl | DelegateDecl | StructDecl | EnumDecl | UnionDecl | TypeAliasDecl
  | ErrorDecl
```

**Statements:**
```typescript
export type Stmt =
  | { kind: "Let";   mutable: false; pattern: Pattern; typeAnn: TypeNode|null; init: Expr; moveMode: boolean }
  | { kind: "Var";   mutable: true;  pattern: Pattern; typeAnn: TypeNode|null; init: Expr; moveMode: boolean }
  | { kind: "Defer"; expr: Expr }
  | { kind: "Expr";  expr: Expr }
  | { kind: "Decl";  decl: Decl }
  | { kind: "ErrorStmt"; span: SourceSpan }
```

**Expressions (every production in §18, complete):**
```typescript
export type Expr =
  | { kind: "IntLit";          value: bigint; suffix: string|null }
  | { kind: "FloatLit";        value: string; suffix: string|null }
  | { kind: "StringLit";       value: string }
  | { kind: "ByteLit";         value: Uint8Array }
  | { kind: "CharLit";         codePoint: number }
  | { kind: "BoolLit";         value: boolean }
  | { kind: "Path";            segments: PathSegment[] }
  | { kind: "Tuple";           elems: Expr[] }
  | { kind: "Array";           elems: Expr[] }
  | { kind: "ArrayComprehension"; body: Expr; iterMode: IterMode; pattern: Pattern; iterable: Expr }
  | { kind: "AnonStruct";      fields: FieldInit[] }
  | { kind: "StructExpr";      path: PathSegment[]; fields: FieldInit[] }
  | { kind: "Assign";          target: Expr; op: AssignOp; value: Expr }
  | { kind: "BinOp";           op: BinOp; lhs: Expr; rhs: Expr }
  | { kind: "UnaryOp";         op: UnaryOp; operand: Expr }
  | { kind: "Call";            callee: Expr; args: Arg[] }
  | { kind: "MethodCall";      receiver: Expr; method: string; generics: TypeNode[]; args: Arg[] }
  | { kind: "FieldAccess";     base: Expr; field: string }
  | { kind: "Index";           base: Expr; index: Expr; failable: boolean }
  | { kind: "Cast";            expr: Expr; targetType: TypeNode }
  | { kind: "TypeCheck";       expr: Expr; checkType: TypeNode }  // `is` operator
  | { kind: "Pipeline";        lhs: Expr; rhs: Expr }            // |>
  | { kind: "Range";           start: Expr; finish: Expr; inclusive: boolean }
  | { kind: "If";              condition: Condition; thenBody: Stmt[]; elseIfs: ElseIf[]; elseBody: Stmt[]|null }
  | { kind: "Match";           scrutinee: Expr; cases: MatchCase[]; elseBody: Stmt[]|null }
  | { kind: "While";           label: string|null; condition: Condition; body: Stmt[]; elseBody: Stmt[]|null }
  | { kind: "For";             label: string|null; iterMode: IterMode; pattern: Pattern; iterable: Expr; body: Stmt[]; elseBody: Stmt[]|null }
  | { kind: "Loop";            label: string|null; body: Stmt[] }
  | { kind: "Block";           stmts: Stmt[] }
  | { kind: "Return";          value: Expr|null }
  | { kind: "Break";           label: string|null; value: Expr|null }
  | { kind: "Continue";        label: string|null }
  | { kind: "Raise";           value: Expr }
  | { kind: "Panic";           value: Expr|null }
  | { kind: "Try";             expr: Expr }
  | { kind: "Handle";          expr: Expr; cases: MatchCase[] }
  | { kind: "Unsafe";          body: Stmt[] }
  | { kind: "Await";           expr: Expr }
  | { kind: "Spawn";           expr: Expr }
  | { kind: "Closure";         moveCapture: boolean; params: Param[]; retType: TypeNode|null; body: ClosureBody }
  | { kind: "AsyncBlock";      moveCapture: boolean; body: Stmt[] }
  | { kind: "With";            exprs: Expr[]; body: Stmt[] }
  | { kind: "Quote";           body: Stmt[] }
  | { kind: "Unquote";         expr: Expr }
  | { kind: "Ref";             expr: Expr; mutable: boolean }     // explicit ref/mut
  | { kind: "Deref";           expr: Expr }                       // * prefix
  | { kind: "Move";            expr: Expr }                       // move prefix
  | { kind: "ErrorExpr";       span: SourceSpan }
```

**Types (§18 `Type` grammar):**
```typescript
export type TypeNode =
  | { kind: "Path";        segments: PathSegment[]; generics: TypeNode[] }
  | { kind: "Ref";         inner: TypeNode; mutable: boolean }
  | { kind: "Ptr";         inner: TypeNode }
  | { kind: "Any";         inner: TypeNode }
  | { kind: "Tuple";       elems: TypeNode[] }
  | { kind: "Array";       elem: TypeNode; length: Expr }
  | { kind: "Fn";          params: TypeNode[]; ret: TypeNode; raises: TypeNode[] }
  | { kind: "Sum";         arms: TypeNode[] }                    // A | B
  | { kind: "Intersection"; arms: TypeNode[] }                  // A & B
  | { kind: "StructRecord"; fields: { name: string; ty: TypeNode }[]; open: boolean }
  | { kind: "Infer" }                                            // _
  | { kind: "Unquote";     expr: Expr }
  | { kind: "Where";       base: TypeNode; clauses: WhereClause[] }
```

**Patterns:**
```typescript
export type Pattern =
  | { kind: "Wildcard" }
  | { kind: "Ident";   name: string; mutable: boolean; byRef: boolean; byMove: boolean }
  | { kind: "Literal"; value: Expr }
  | { kind: "Range";   start: Expr; finish: Expr; inclusive: boolean }
  | { kind: "Tuple";   elems: Pattern[] }
  | { kind: "Struct";  path: PathSegment[]|null; fields: PatField[]; rest: boolean }
  | { kind: "Enum";    path: PathSegment[];      payload: Pattern[] }
  | { kind: "Unquote"; expr: Expr }
```

### 9.2 Parser Implementation Strategy

The grammar is LL(k) (§3.6). Use a hand-written recursive-descent parser with 2–3 tokens of lookahead. This style is the most natural to eventually translate into Aster itself.

**Key parsing subtleties:**

**Newline handling:** The lexer's token stream passes through a `TokenStream` wrapper that implements the newline-suppression rules from §7.4.

**Tuple vs. parenthesized expression (§3.6):** A trailing comma is required for 1-tuples: `(x,)`. Without it, `(x)` is a grouped expression.

**Generic arguments `[...]` vs. array index `[...]`:** These are contextually disambiguated: after a path segment followed by `[`, if the token can begin a type (a path, `ref`, `mut`, `ptr`, `any`, `(`, `[`, `{`), treat as generic args.

**`=` vs. `=>` in match cases:** The parser must avoid consuming `=>` as an assignment in the match arm body grammar.

**`fun` declarations vs. closure expressions:** A `fun` at expression level that is not a `meta fun` / `async fun` / etc. declaration is a closure expression.

**`do ... end` block parsing:** Every `do` introduces a `BlockBody` sequence. The parser reads `Statement Terminator` pairs until it encounters `end`. A bare expression at the end (without a trailing terminator) is the block's value expression.

**Precedence climbing for expressions:** Implement the exact precedence hierarchy from §3.6 (using `phase2_parser/Precedence.ts`):
```
mul > add > shift > bitwise > comparison > logical_and > logical_or > range > pipeline > assign
```
All binary operators are left-associative. Assignment is right-associative. The `is` type-check operator is a comparison-level production.

**`|` ambiguity:** In type positions, `A | B` is a sum type. In expression positions, `a | b` is bitwise OR. In type-only positions (parameter types, return types, `let T = ...` in `conform` etc.), `|` is always a sum type. In expression positions, `|` is always bitwise OR.

**`where` clauses:** Attached to function declarations and `conform` / `extend` blocks. Parsed after the return type and `raises` clause.

### 9.3 Error Recovery

After a parse error, the parser synchronizes to the next clean boundary: the next `Terminator`, or the matching `end` for an unclosed `do`. This allows collection of multiple parse errors per compilation.

---

## 10. Phase 4: Name and Import Resolution

**Input:** `parse_file` queries
**Output:** `ResolvedModule` via the `resolve_module(module_id)` query
**Source:** `phase4_resolve/`

### 10.1 Import Resolution & AMU Interaction (`ImportResolver.ts`)

When the `resolve_module` query executes, it processes `use` declarations in declaration order. Support:
- `use Module.path` — imports a path segment
- `use Module.path.{Item1, Item2 as Renamed}` — selective import with optional renaming
- `use Module.path as Alias` — renaming a whole module path

Imported items are entered into the file-local namespace. Name collisions (two imports with the same local name in the same namespace) are `E0303: Ambiguous import — use 'as' to rename`.

**Zero-Allocation AMU loading (§14.2, §14.3.1):** When the `resolve_module` query attempts to import from a precompiled upstream library package, the query engine automatically loads its `.amu` file via `src/compiler/amu/AmuReader.ts`.
- `AmuReader` memory-maps the binary `.amu` into a `DataView`.
- It validates the **Dependency Manifest (Section 2)** to ensure SRI lock integrity.
- It maps the **String Pool (Section 1)** into the compiler's identifier cache to resolve canonical `DefId`s natively without allocating countless JavaScript string copies.
- It bypasses loading executable IR logic entirely.

### 10.2 Name Binder and DefTable (`NameBinder.ts`)

**AST-Level Module Aggregation vs. File Boundaries (§6.1):** All `RawModule[]` results from `parse_file` sharing the exact same module path are logically merged into a *single* `ResolvedModule` sharing a single, unified `DefTable` and visibility scope.

To prevent query deadlocks during macro reflection and to satisfy the Spec §14.1 mandate to **strictly bypass function bodies**, name resolution is decoupled into three distinct query phases:

1. **`surface_def_table(ModuleId)` Query:**
   - **Declaration Pass:** Scans the raw AST and registers all explicitly written top-level names (types, functions, consts, statics, interfaces, enums, structs) into a preliminary `DefTable`, assigning each a unique `DefId`.
   - **Usage Pass (Boundary Only):** Resolves name references to their `DefId`s *strictly* within type-annotation positions, interface boundaries, struct fields, function signatures, and `where` clauses.
   - **Bypass Bodies Rule:** This query absolutely MUST NOT traverse into `Block` nodes, local `let`/`var` statements, or expression-level paths. Internal names are deferred entirely to Phase 7 (`typecheck_body`).

2. **`expand_top_level_macros(ModuleId)` Query:**
   - Demands `surface_def_table(ModuleId)`.
   - Locates all top-level `meta fun` invocations and `#{...}` unquote blocks.
   - Demands `ctfe_eval` for each. Because the `surface_def_table` is already cached, these macros can safely execute reflection queries (e.g., `T.info()`) without triggering a cyclic dependency on the module's own resolution.
   - Yields an `AstList` of newly synthesized `Decl` nodes.

3. **`resolve_module(ModuleId)` Query (Finalized):**
   - Demands both `surface_def_table` and `expand_top_level_macros`.
   - Merges the synthesized macro declarations into the module's AST.
   - Runs the Declaration and Boundary Usage passes over the newly injected nodes, assigning them `DefId`s and enforcing hygiene.
   - Yields the final, complete `ResolvedModule` environment.

**Namespace segregation (§4.6):** Three distinct namespaces per scope — Types, Values, Macros. A name can exist in multiple simultaneously.

**Path Separator Equivalence:** The Name Resolver treats `.` and `::` as semantically identical path navigators in all namespaces.

**C-Like Intrinsics (Language Primitives):**
The `NameBinder` explicitly maps hardcoded compiler intrinsic keywords (`size_of`, `align_of`, `addr`, `offset_of`, `volatile_read`, `volatile_write`, `mut_bypass_new`) to reserved global `DefId`s.

**Attribute-Based Early Evaluations:**
Detects `@implicit_unquote` on declarations. If a standard function call resolves to an `@implicit_unquote` macro, it is structurally wrapped in an `Unquote` AST node on the fly to seamlessly route to Meta Expansion.

**Open Structural Record Desugaring (§4.5):** Detects open structural records (`...`) in parameter positions and intrinsically rewrites the AST node into a generic function with a synthetic type parameter bounded by a `where` clause.

### 10.3 Conformance Environment (Σ) (`ConformanceEnv.ts`)

Each lexical module maintains a `ConformanceEnv` mapping `(TypeId, InterfaceId) → WitnessId[]`. The `resolve_module` query populates Σ with:
- All `conform` blocks defined locally.
- All conformances transitively imported via `use` (from the source type's home module).

Multiple witnesses for the same `(TypeId, InterfaceId)` pair are recorded (they will be resolved to errors or disambiguated by the `lswr_resolve` query at the point of use).

---

## 11. Phase 5: Signature Typechecking

**Input:** `DefId`s generated by Name Binding
**Output:** Canonical `TypeRepr` layouts via the `signature_of(DefId)` query
**Source:** `phase5_signature_type/`

Because the compiler architecture is demand-driven, there is no circular dependency ("Catch-22") between macros and type-checking. Boundary signatures are computed via the `signature_of(DefId)` query completely independently of the `typecheck_body(DefId)` query. This allows macros to invoke `T.info()` to request boundary types *without* triggering the type-checking of unexpanded function bodies.

### 11.1 Structural Boundary Analysis (`SignatureCheck.ts`)

The `signature_of(DefId)` query analyzes and resolves the concrete type signatures for:
- Struct layouts, fields, and padding constraints.
- Enum and Union variant declarations.
- Interface signatures, GAT boundaries, and associated type constraints.
- Top-level function signatures (parameters, return types, `raises` channels, and `where` constraints).
- Global `const` and `static` value types.
- **Type-Level Unquote Interception:** While `signature_of` strictly ignores expressions inside function bodies, it **must not** bypass `Unquote` (`#{...}`) AST nodes located in type-annotation positions (e.g., struct fields, function parameters, or return types). When it encounters a type-level unquote (Spec §11.9), `signature_of` must explicitly suspend and demand `ctfe_eval(UnquoteExpr)` from the Query Engine. It takes the resulting `TypeNode` synthesized by the MetaVM and recursively resolves it into a canonical `TypeRepr` to finalize the structural boundary of the parent item.

This query strictly **bypasses** the internal logic, statements, and expression blocks inside function bodies.

**AMU Read Timing (§14.3.1):** When `signature_of` needs to resolve boundaries containing types defined in external upstream packages, the Query Engine reads **Section 3 (Export Interface)** and **Section 4 (Conformance Manifest)** of the target `.amu` file. It loads these lightweight signature contracts and witness structures into the query cache, completely bypassing Section 5 (Executable MIR).

### 11.2 Canonical Type Synthesis and Reflective Metadata

Resolving the boundaries compiles them into their canonical `TypeRepr` layouts.
- Struct layout dimensions and alignments are calculated statically.
- The complete `TypeInfo` and `Field` reflection metadata objects are synthesized.
- Interface conformance trees are verified.

This ensures that when compile-time meta VMs run, they can fully access accurate reflection APIs (`T.info()`) and evaluate generic constraints (`T: Display`) over all defined types.

### 11.3 Early Attribute Verification (`AttributeEval.ts`)

Validate structural constraints on all attached attributes:
- Validate `@repr(C)`, `@repr(transparent)`, `@packed`, and `@align(N)` layouts.
- Verify generic parameter bounds.
- Ensure `@intrinsic` structures match compiler target constraints.

### 11.4 Delegation Expansion Subphase (`DelegationExpand.ts`)

When `signature_of` resolves a `conform` or `extend` block containing a `delegate` declaration, it synthesizes forwarding methods dynamically.

#### 11.4.1 Expansion Mechanics
1. **Conform Block Delegation:** When the expander encounters `delegate to field` inside a `conform Type to Interface` block:
   - It demands the `signature_of(Interface)` query to retrieve the complete list of required methods.
   - For each required method not explicitly implemented in the `conform` block, it synthesizes a forwarding `fun` AST node.
   - The synthesized function inherits the exact signature of the interface method, with its body expanded to forward the call directly to the designated `field` on the receiver (e.g., `Self::method(self) = self.field.method()`).
2. **Extend Block Delegation:** When the expander encounters `delegate method1, method2 to field` inside an `extend Type` block:
   - It validates that `method1` and `method2` exist as public methods on the canonical type of `field`.
   - It synthesizes forwarding methods in the containing `extend` namespace, routing the calls directly to `self.field.method()`.
3. **Registration:** Every synthesized forwarding function is allocated a unique `DefId`, registered in the module's local `DefTable`, and subjected to standard lexical visibility checks.

#### 11.4.2 Visibility and Safety Enforcement
- **Privacy Preservation:** The expander asserts that a public type cannot delegate to a private field's methods if those methods are themselves private.
- **Ambiguity Prevention:** Synthesized forwarding methods are checked for name collisions against existing explicit methods in the target scope. Any name collision results in an immediate `E0306: Redundant or conflicting delegated method signature` error.

---

## 12. Phase 6: Meta Expansion and Compile-Time Function Evaluation (CTFE)

**Input:** Demand from `typecheck_body(DefId)` hitting a macro/const
**Output:** Expanded AST fragments or Evaluated Const values via `ctfe_eval(DefId)`
**Source:** `phase6_meta_ctfe/`

### 12.1 Metavm sandboxed execution (`MetaVm.ts`)

When a macro or constant needs to be evaluated, the Query Engine invokes `ctfe_eval(DefId)`.

**Solving the Compile-Time Paradox Natively:**
The MetaVM is a sandboxed **MIR bytecode interpreter**. To execute a `meta fun`, a `const fun`, or the initializer of a `const` or `static` item, the `ctfe_eval` query internally demands `mir_of(DefId)`.
1. If the item is in a pre-compiled dependency, `mir_of` queries the `AmuReader` to extract the bytecode from Section 5 of the `.amu` (the function body, or the item's initializer block).
2. If the macro is defined locally, the Query Engine recursively demands `typecheck_body(DefId)` for the macro itself, which naturally typechecks it and lowers it into MIR *just in time* for the MetaVM to execute it.

The MetaVM executes using the following internal runtime values:
```typescript
type MetaValue =
  | { kind: "DeclHandle";  id: number }  // Opaque handle to compiler's AST builder
  | { kind: "ExprHandle";  id: number }
  | { kind: "TypeHandle";  id: number }
  | { kind: "PatHandle";   id: number }
  | { kind: "Int";         n: bigint }
  | { kind: "Bool";        b: boolean }
  | { kind: "Text";        s: string }
  | { kind: "Array";       items: MetaValue[] }
  | { kind: "TypeInfo";    info: MetaTypeInfo }
  | { kind: "AstList";     items: MetaValue[] }
```

**Capabilities Sandbox (§11.5, §14.6.3):** The MetaVm exposes no file I/O, no network I/O, no environment variable access, and no subprocess spawning unless the package's `meta_capabilities` record explicitly grants them. Violations abort compilation with `E0401: Meta capability violation`.

**Step Limit:** Track an instruction step counter. If it exceeds a configurable limit (default: 10,000,000 steps), emit `E0402: CTFE step limit exceeded in meta function` and abort.

**`meta fun` may only call `const fun`** (§11.8): At call sites inside meta code, verify the target is either another `meta fun` or a `const fun`. Otherwise: `E0403: meta function cannot call non-const runtime function`.

**Compile-Time Meta Intrinsics:** To execute core library macros, the MetaVm implements a Compile-Time Meta Intrinsics Interception Table mapping all `core.meta.ast` AST-manipulation intrinsics (e.g., `expr_unwrap_tuple`, `ast_ident_new`, `expr_is_tuple`, `expr_into_list`, `ast_list_len`, `ast_list_get`) directly to native TypeScript handler functions. Furthermore, this interception table explicitly handles Reflection Intrinsics (e.g., `type_info_fields`, `field_name`, `type_node_name`, `type_node_is_generic_instantiation_of`) by wiring them directly into the Query Engine so that macros can dynamically demand struct fields and type bounds at compile time. It also explicitly wires the Literal Constructor intrinsics (e.g., `expr_from_text`, `expr_from_usize`, `expr_from_byte`, `expr_from_bool`) so the AST API can synthesize new values.

### 12.2 Macro Expansion Integration

Because macro expansions can generate new struct definitions, function signatures, enum variants, or local statement blocks, the expanded AST must be reintegrated gracefully:

#### 12.2.1 Declaration-Level Integration (Demand-Driven Phasing)

Because `resolve_module` acts as a memoized, pure query, it cannot passively "detect" new code while simultaneously allowing macros to perform reflection on the module currently being built.

Instead of a monolithic fixed-point loop, top-level macro expansion natively leverages the three-tier resolution pipeline established in Section 10.2:

1. When `resolve_module(ModuleId)` executes, it internally demands the `expand_top_level_macros(ModuleId)` query.
2. `expand_top_level_macros` executes all top-level macro invocations. If a macro utilizes the AST Reflection API (e.g., `T.info()`), the MetaVM safely demands `signature_of(T)`. This succeeds without deadlocking because `signature_of` relies on `surface_def_table`, which has already cleanly finished executing.
3. The synthesized `Decl` AST nodes are returned to `resolve_module`.
4. **Immutable Synthesis:** Because the Query Engine is memoized, `resolve_module` MUST NOT mutate the original raw AST array returned by `parse_file` (e.g., via `Array.prototype.splice`). Instead, it allocates and returns a *new* cloned AST array containing the original nodes interspersed with the newly synthesized macro nodes. It then binds their identifiers and caches the finalized `DefTable`.

#### 12.2.2 Expression and Statement-Level Integration
When a macro expands an unquote block (`#{...}`) inside a function body:
1. The parent `typecheck_body` query encounters the macro and demands `ctfe_eval`.
2. The query returns a locally synthesized expression AST fragment.
3. The newly synthesized expression AST fragment is immediately routed through a localized instance of the Name Binder. This hygienically binds all newly injected identifiers (such as local variables and called functions) within the parent's lexical scope. Crucially, any local bindings synthesized by the macro must be allocated from the **Ephemeral DefId Space** (via a thread-safe allocator provided by the `QueryContext`) to guarantee they never collide with the module's canonical Export Interface IDs. newly synthesized expression AST fragment is immediately routed through a localized instance of the Name Binder. This hygienically binds all newly injected identifiers (such as local variables and called functions) to their valid `DefId`s within the parent's lexical scope.
4. The AST fragment is merged seamlessly into the active `typecheck_body` stream and checked.

#### 12.2.3 Recursion and Depth Safeguards
If a macro recursively generates nested declarations or expressions exceeding a nesting depth of 100 iterations, the query engine aborts with `E0405: Infinite recursion in macro AST synthesis`.

### 12.3 Quote/Unquote & Hygiene (`QuoteExpander.ts`, `HygieneContext.ts`)

When the compiler parses `quote do ... end` blocks, it translates them into MIR instructions that call compiler intrinsics (e.g. `ast_ident_new()`). When the MetaVM evaluates this MIR, it produces `MetaValue::DeclHandle`, `MetaValue::ExprHandle`, etc.

`#{expr}` (unquote) evaluates `expr` in the current meta execution context and splices the resulting AST value into the surrounding quote template.

**Macro Expansion to Multiple Declarations:** The Quote Expander supports flat-splicing. When a top-level unquote block evaluates to an `AstList` containing multiple `Decl` objects, the compiler flattens and inserts these declarations individually into the containing module AST, rather than nesting them in a single node.

Each `meta fun` invocation generates a unique `HygieneId`. All identifiers synthesized inside a macro are tagged with this `HygieneId`. During name resolution of the expanded output, hygienic identifiers only bind to other identifiers sharing the same `HygieneId`.

To intentionally "escape hygiene" and bind to a user-scope identifier, the AST API provides `ast.Ident.new("name")` which creates an untagged identifier. This is the only mechanism for generating non-hygienic names.

### 12.3.1 Declaration-Site Visibility Restrictions (§11.7)

To prevent macro expansions from bypassing language safety and visibility barriers, the `NameBinder` and `QuoteExpander` must strictly enforce declaration-site visibility boundaries during hygiene resolution:

1. **The Boundary Constraint**: When a macro defined in Module $A$ is expanded inside Module $B$, any AST nodes synthesized by Module $A$'s macro are forbidden from referencing private declarations (types, values, or macros) of Module $B$ unless those specific symbols were explicitly passed as arguments from Module $B$ to the macro invocation site.
2. **Resolution Mechanics**:
   - The compiler tags every identifier in the expanded AST with both a `HygieneId` and its `OriginModuleId` (the module where the macro was defined).
   - When resolving names in the expanded AST, if an identifier's `OriginModuleId` does not match the target module's `ModuleId`, the `NameBinder` checks if the resolved `DefId` is private.
   - If the target `DefId` is private and was not mapped to an argument in the macro's evaluation context (verified by matching `Span` parentage back to the original macro call site), resolution must fail immediately.
3. **Diagnostic**:
   - On violation, the binder must emit: `E0404: Declaration-site visibility violation. Macro from module [A] cannot access private member [x] of module [B] unless explicitly passed as an argument.`

### 12.4 Compile-Time Function Evaluation (CTFE) (`CtfeInterpreter.ts`)

CTFE evaluates:
- `const` declarations whose initializers are `const fun` calls or literal expressions.
- `const fun` bodies called with compile-time-known arguments.
- Const generic parameters (type-level constants).
- Compile-time overflow checks on numeric literals.
- `static` initializers (which must be completely evaluable at compile time).
- `meta fun` helper calls to `const fun`.

The CTFE interpreter executes MIR bytecode. It uses the same `MetaValue` system extended with memory slots for local variables (defined in `phase6_meta_ctfe/CtfeInterpreter.ts`).

Supports:
- All arithmetic with overflow checking (panic = compile error).
- `if`/`match`/`while`/`for` control flow (via MIR branches).
- Struct construction and field access.
- Function calls to other `const fun`.
- `unsafe` blocks (subjected to UB sanitizer — any non-verifiable operation aborts with `E0501: Unsafe operation unverifiable in CTFE`).
- Recursive calls (step-limited as in MetaVm).

**Execution Architecture (Node.js Constraints):** To execute heavy mathematical loops (like cryptographic sieves) without violating the language sandbox or crashing the TypeScript runtime, the interpreter strictly implements:
1. **Asynchronous Gas Yielding:** The interpreter evaluates the MIR asynchronously (`Promise`-based). To prevent locking the single-threaded V8 engine and blocking I/O or garbage collection, the interpreter maintains a step counter. Every 10,000 steps, it must explicitly yield to the event loop using `await new Promise(resolve => setImmediate(resolve))`.
2. **Step Limit Enforcement:** If the internal step counter exceeds the configured `--ctfe-step-limit`, it halts evaluation and emits `E0402: CTFE step limit exceeded`.
3. **In-Place Register Mutation:** To prevent V8 Out-Of-Memory (OOM) crashes caused by garbage collection thrashing during tight loops (e.g., `i += 1`), the interpreter's local variable environment (`env.get("i")`) mutates `MetaValue` primitive wrappers in-place rather than allocating a new object per operation.

**The Leak Boundary (§6.4.1):** A `const fun` may internally allocate during CTFE, but the final yielded value must be a flat, structurally verifiable value. If the result contains a pointer derived from an internal CTFE allocation (not from a `static`/`const`), it is `E0502: const value cannot contain runtime pointer to CTFE allocation`.

### 12.5 Const Generic Substitution

When resolving generic instantiations, the query engine substitutes const generic parameters with their evaluated values throughout the MIR.

---

## 13. Phase 7: Body Typechecking and Effect Checking

**Input:** `typecheck_body(DefId)` query
**Output:** Fully Typed AST Node (where every sub-expression carries a `TypeId`)
**Source:** `phase7_body_type/` (orchestrated by `BodyChecker.ts`)

When the `typecheck_body(DefId)` query is invoked for a function, it evaluates the internal expressions of that function.

### 13.1 Type Inference (`BodyChecker.ts`)

Use bidirectional type inference (§4.7): push expected types "inward" from binding sites and function parameters. Pull inferred types "outward" from literals and expressions.

**Local Name Binding (Deferred Resolution):**
Because Phase 4 explicitly bypasses function bodies to preserve query performance, the `BodyChecker` must instantiate a localized `LocalNameBinder` as its very first step. Before type equations are generated, it walks the internal block statements, assigning ephemeral `DefId`s to `let`/`var` bindings, resolving expression-level paths against the parent module's `DefTable`, and resolving scoped imports (`use` inside functions). If an identifier cannot be resolved, it emits `E0304: Unresolved name` and assigns an `ErrorDefId`.

**AMU Read Timing (§14.3.1):** When type-checking calls crossing package boundaries, `typecheck_body` relies on the `signature_of` query to load the **Export Interface (Section 3)** and **Conformance Manifest (Section 4)** of the `.amu` files. It strictly **bypasses** Section 5 (Executable MIR), ensuring type-checking is fast and memory-efficient.

Implement a standard **Hindley-Milner** constraint solver extended for Aster's specific rules:
- Generate type equations from expression structure.
- Unify type variables using a union-find structure.
- Instantiate generics by creating fresh type variables for each call site.

**Literal type fitting (§4.7):** Untyped integer literals default to `I64` if unconstrained. Untyped float literals default to `F64`. Suffix overrides the type. Validate that the literal value fits in the assigned type.

**Numeric type mismatch:** `1_u8 + 1_u32` is a type error. There are no implicit arithmetic widening conversions.

### 13.2 Permitted Implicit Coercions (§4.7)

**Exactly three coercions, strictly non-chaining:**

1. **Variant injection:** An expression of type `Shape.circle` coerces to `Shape` in coercion-permitted positions: argument passing, return, `let` binding, `match` scrutinee, struct field init, array element.

2. **Borrow adaptation:**
   - `mut T` → `ref T` at argument sites.
   - Applying a `view fun` at a function argument site when exactly one valid `view` exists for the mismatch (§8.5). If zero or more than one views exist, `E0601: No unambiguous view conversion`.
   - A `var` local → `ref` or `mut` borrow (implicit address-of at call sites).
   - View conversions: must be `ref Self → ref T`, cannot allocate, cannot raise, cannot suspend.

3. **Numeric literal fitting:** Untyped `123` fits into `U8` when expected type is `U8` and the value ≤ 255.

**Coercion chains are forbidden:** `Shape.circle → Shape → any Drawable` is two coercions and is rejected. The programmer must apply them one at a time via explicit intermediate bindings.

### 13.3 Type Checking Rules for All Constructs

**Error Recovery in Type Inference:** If an expression fails to type-check (e.g., numeric type mismatch `1_u8 + 1_u32`), the `BodyChecker` emits the appropriate `E06xx` error diagnostic, assigns the canonical `{ kind: "Error" }` `TypeId` to the expression, and continues checking the sibling statements. Any subsequent operations utilizing an `Error` type silently evaluate to `Error` without cascading redundant diagnostics.

**`if` expression (§7.1):**
- Condition must be `Bool` or a pattern-binding condition. No "truthiness" coercion.
- No `else` branch: both then-branch type must be `Void` (or `Never`), else `E0602: if-expression without else branch must have Void branches`.
- With `else`: unify branch types: same type → T; `Never` arms are ignored; differing types → anonymous sum type `T1 | T2`. Unifiable to the context's expected type only.

**`match` (§7.2):**
- Exhaustiveness checking: for sealed enums, all variants must be covered. For `when` guards, the arm is treated as non-exhaustive.
- `else` allowed as fallback.
- Open primitive domains (`I32`, `Text`, etc.) require `else` or mathematically exhaustive range coverage.

**Anonymous sum types and flow typing (§7.2.1):**
- `id is Text` inside an `if` narrows the binding `id` to `Text` within the truthy branch.
- `is` operator LHS must be a sum type; RHS must be one of its constituent types.

**`match` and sum types:** Tagged with compiler-generated discriminants. Pattern matching against sum type arms desugars to tag checks.

**`for` desugaring (§7.3.1):**
- For primitive contiguous types (`[T; N]`, `Span[T]`, `Range`): lower directly to counter loop (§7.3.2).
- For user types: desugar to `var _iter = (binding_mode collection).iterate(); while _iter.next() ...`.
- `IterMode` (`ref`, `mut`, `move`) specifies how to borrow/take the collection before calling `iterate`.

**Array Comprehensions:** The Type Checker validates the types of the loop expression and iterable.

**`defer` (§7.4):**
- Collect deferred expressions in a LIFO queue per scope.
- Deferred expressions must be infallible (cannot use `raises` or `try`). They must not `await`. Enforce both: `E0603` and `E0604`.

**`raise` / `handle` / `try` (§7.6):**
- `raise E` is only legal inside a function declaring `raises E` (or a compatible supertype). `E0605: raise of undeclared error type`.
- `try expr`: `expr` must return a value of a function type with `raises`. The error types are propagated to the calling function's declared `raises`. If the calling function does not declare them: `E0606: try propagates undeclared error type`.
- `handle`: match arms cover error variants of the expression's raises set. Uncovered arms are implicitly re-raised.

**Multiple `raises` (§7.6):** A function `raises IOError, ParseError` produces `IOError | ParseError` as the error channel type internally.

**`panic` (§7.6.1):** Always type-checks (never an error), evaluates to `Never`.

**`loop`, `while`, `for` as expressions (§7.3):**
- `break value` inside a `loop`: all `break` values must unify to the loop's result type.
- Loops without `else` evaluate to `Void`.
- Loops with `else` evaluate to: the type of the `else` block (if no `break` is taken).

**`return`:** Validates against the enclosing function's return type.

**`async fun` / `async do` (§12.1):**
- Return type of an `async fun` declared as `-> T` is implicitly wrapped to `Task[T]`.
- `await` is only permitted inside an `async` context. `E0607: await outside async context`.
- `spawn expr`: `expr` must be an `async` block or async function call. Produces `Task[T]`.

**`unsafe` blocks (§13.1):**
- Track "unsafe context" per block. Operations requiring `unsafe` (pointer deref, pointer arith, union field read, FFI calls, certain casts) are `E0608: unsafe operation in safe context` outside an `unsafe` block.

**`with` blocks (§8.6):**
- Build a `ContextEnv` mapping injected types to injected expressions.
- When resolving calls inside the `with` block: if a callee requires a `given` parameter of a type present in `ContextEnv`, inject it automatically.

**Const and static (§6.3):**
- `const` initializers must be `const fun` calls, literals, or references to other `const` values.
- `static` initializers must be compile-time evaluable (no runtime function calls, no FFI).
- Mutating a `var static` is `unsafe`.

**Struct fields with defaults (§6.5):**
- When constructing a struct and omitting a field that has a default, substitute the default expression.

**Operator desugaring (§7.7):**
- `a + b` → `Add::add(a, b)` for non-primitive types. For primitive types with `@intrinsic`: emit C operator directly.
- `a[i]` → `Subscript::at(a, i)` or `at_mut` depending on context.
- `a[?i]` → Failable indexing is restricted *exclusively* to intrinsic primitive types (`[T; N]`, `Span[T]`, `Text`, `Bytes`) where the compiler can natively evaluate the bounds check before access. The Type Checker must explicitly reject `[?i]` on custom types implementing `Subscript`, as the interface provides no infallible bounds-check hook, meaning it would unconditionally trap instead of yielding `Maybe.none`.
- `a |> f(b)` → `f(a, b)` (pure syntactic rewrite before type inference).
- Compound assignments (`+=`) → `AddAssign::add_assign(mut self, other)`.
- `+%` wrapping → `WrapAdd::wrap_add`.
- `==`, `!=`, `<`, `>` etc. → `Equatable::eq`, `Less::lt`, etc.
- The Type Checker must treat primitive arrays (`[T; N]`) and spans (`Span[T]`) as *intrinsically conforming* to `Subscript[Range]` and `Subscript[Usize]` in all scopes, generating the appropriate type-check signatures and virtual method resolution trees automatically without requiring a physical conformance block.

**`@derive(Copy)` (§5.2):**
- Marks the type as copyable. Structural composites (arrays, tuples, records) are copyable only if all members are `Copy`.
- Copyable values are **implicitly copied** when passed by value or assigned.
- Non-copyable values obey move semantics.

**Partial moves (§5.2):**
- Track per-field move status. Error if a partially-moved struct is used as a whole or dropped (if it has a `Finalizer`).
- `Finalizer` types cannot be partially moved: `E0609: type with Finalizer cannot be partially moved`.

**Method Call Disambiguation Hierarchy (§8.4):** When resolving a method call, the Type Checker must enforce the strict 3-tier resolution order: 1. Exact inherent method match (`extend`), 2. Exact interface method match (via Σ), 3. Generic bounds matching. The compiler must linearly evaluate these tiers and reject the program if ambiguity persists at any single tier, avoiding fallback chains or silent coercions.

**FFI Existential Boundary Ban (§13.3):** The Type Checker must explicitly reject any function signature within an `extern "C"` block that contains an `any Interface` existential type, as C cannot natively unpack Aster's fat-pointer vtable ABI.

### 13.4 Effect Checking (`EffectChecker.ts`)

Effect Checker enforces correctness across explicit execution boundaries:
- Ensure `await` only triggers inside an `async` context.
- Ensure fallible functions annotated with `raises` only propagate through explicit `try`, `raise`, or `handle` constructs.
- Ensure that `unsafe` context rules block safe-space pointer executions.

### 13.4.1 Effect Checking and Static Typing for Closures (§8.2)

The `EffectChecker` and `BodyChecker` must cooperate to enforce the structural and safety boundaries of closure definitions. When type-checking a `{ kind: "Closure", ... }` AST node, the compiler must assert the following four invariants:

1. **Mutable Capture Inversion**:
   - The `BodyChecker` must scan all variables captured by the closure. If any captured variable is bound via `var` or as a `mut` reference, and is modified inside the closure, the closure's synthesized type is automatically inferred as a mutable function type: `mut (Args) -> Ret` (represented in `TypeRepr` as an `Fn` with its mutability modifier set).
   - A mutable closure cannot be called through a shared reference (`ref`) to the closure itself.
2. **Strict Recursion Ban**:
   - Closures are forbidden from calling themselves recursively (directly or transitively) unless they are explicitly placed behind a level of compiler indirection.
   - Indirection is defined as being stored within an explicit raw pointer (`ptr`), an existential vtable pointer, or a heap-allocated box (`Heap[_]`).
   - If the closure's `DefId` is accessed inside its own body without such indirection, emit: `E0614: Direct recursion in closure is forbidden without pointer or heap indirection.`
3. **Non-Local Return Prevention**:
   - A `return` statement inside a closure body strictly returns control flow from the closure itself, not the enclosing function scope.
   - The type of the `return` expression must unify with the closure's declared or inferred return type. The compiler must reject any attempts to execute non-local returns (e.g., returning from an outer parent function from within an inner closure body).
4. **Captured Borrow Escape Analysis**:
   - Any reference (`ref` or `mut`) captured by the closure must have a lifetime that strictly outlives the closure's own lifetime.
   - If a closure captures a local reference and is returned from the function scope, or stored in a place that survives the parent scope, the `LinearTypeChecker` and `BorrowChecker` must flag this escape as undefined behavior.
   - On violation, emit: `E0615: Captured borrow outlives closure scope (closure escapes capture site).`

### 13.5 Linear Type Checking (`LinearTypeChecker.ts`)

`Task[T]` is a linear type (§12.1). After type checking, the linear checker verifies:
- Every `Task[T]` binding is consumed by exactly one of: `await`, `await task.cancel()`, or `unsafe_detach`.
- If a `Task[T]` goes out of scope without being consumed: `E0610: Task must be awaited, cancelled, or detached`.
- If in an unwinding path, consumption is handled by `Finalizer` (runtime check with `aster_is_unwinding()`).

**Linear Anti-Leak Theorem (§12.2.1):**
**Transitivity of the Linear Anti-Leak Bound (§12.2.1):** The `LinearTypeChecker.ts` and the CFG unification engine must recursively traverse composite types (structs, tuples, arrays). If a `Task[T]` (or any composite containing a `Task[T]`) carries a `depends(...)` constraint linked to a local borrow region, the parent struct intrinsically inherits the Non-Cyclic Bound and is strictly forbidden from being moved into `MutBypass[_]`. This boundary is enforced natively by the compiler during Phase 8 (Borrow Inference). Any attempt to unify a type carrying a Non-Cyclic Bound with `MutBypass[T]` triggers `E0611: Task with borrowed regions cannot be moved into MutBypass`.

### 13.5.1 Spawn Capture Analysis and Anti-Leak Bounds

To satisfy the data-race-free guarantees of safe code (§9.1) **without** relying on implicit "auto-traits" (like Rust's `Send`/`Sync`) or any library-level literal interfaces, Aster enforces thread safety purely through **Structural Exclusivity**, **Compiler-Enforced Thread Safety Rulesets**, and **Linear Anti-Leak Bounds**. Phase 7 (`BodyChecker` and `LinearTypeChecker`) analyzes `spawn` environments to enforce these rules.

```text
[spawn expr] ──► Capture Environment Analysis ──► Determine Mode (move, ref, mut)
                                                         │
                                                         ├──► mut / ref: Attach local `depends` bounds
                                                         └──► move: Empty bounds (Safe for unsafe_detach)
```

#### 13.5.1.1 Thread Safety Concepts and Compiler-Enforced Rulesets
There is **not** (and was never meant to be) any kind of library-level literal `Send` or `Share` interface in Aster. The equivalent of what those represent in other programming languages are rather intended to be literally **THREAD SAFETY CONCEPTS / RULESETS** that are wholly and deterministically enforced internally by the Aster compiler/transpiler itself.

During typechecking of concurrent contexts, the compiler performs structural type analysis to enforce these internal thread safety invariants:
1. **`Send` Safety Ruleset (Thread Transferability):** Any value captured by value (`move`) inside a `spawn` block, or transmitted through a standard library communication channel, must satisfy the internal `Send` thread safety ruleset (verifying that the type contains no thread-unsafe state or unshared interior mutability like `MutBypass`).
2. **`Share` Safety Ruleset (Concurrent Reference Sharing):** Any reference (`ref T`) captured by a parallel task or shared across concurrent execution contexts must satisfy the internal `Share` thread safety ruleset (verifying that `T` contains no thread-unsafe interior mutability like `MutBypass`).

#### 13.5.1.2 Capture and Parameter Analysis
- **Spawn Block Captures:** During typechecking of `spawn expr` and `spawn move async do` constructs, the solver analyzes the environment of the synthesized task structure. If a captured variable's type fails to satisfy the internal `Send` thread safety ruleset, the compiler rejects the program with `E0616: Captured type [T] inside spawn block violates Send thread safety ruleset`.
- **Reference Shared Checking:** If a task captures a shared reference `ref T` to a local variable, the compiler asserts that `T` satisfies the internal `Share` thread safety ruleset. If `T` fails to satisfy the `Share` ruleset (such as a type containing a thread-unsafe interior-mutability cell like `MutBypass`), the compiler rejects the program with `E0617: Shared reference to thread-unsafe type [T] violates Share thread safety ruleset`.
- **FFI Capability Check:** The compiler strictly prevents passing generic parameters that violate the internal `Send` thread safety ruleset into any foreign concurrent scheduler API.

### 13.6 Object Safety (§6.9)

An interface is object-safe (usable as `any Interface`) only if:
- No method returns `Self` (other than via the receiver).
- No method takes `Self` by value (other than the receiver).
- No unbound associated types or constants at the existential boundary.
- If `any Interface where Element == U8` is used, the associated type is resolved.

Non-object-safe interfaces used as `any`: `E0612: Interface is not object-safe`.

Using the explicit array-based structure of `TypeRepr` for existentials, Phase 7 performs a trivial O(1) set-difference check: it queries the `interfaces` array for all associated type `DefId`s they define, and subtracts the `assocDefId`s provided in the `assocBounds` array. If the remainder is not empty, it instantly emits `E0612: Interface is not object-safe`.

### 13.7 `where` Clause Solver (`WhereSolver.ts`)

Evaluate `where` clauses using the decidable predicates from §11.2:
- `T: Interface` — interface conformance check.
- `T == U` — structural type equality.
- `N == M` — const numeric equality.
- `size_of(T) <= N`, `align_of(T) <= N`.
- `T.Element == U` — associated type projection.

No disjunction inside `where`. No recursive bounds. Unknown predicates: `E0613: Invalid where predicate`.

---

## 14. Phase 8: Borrow Inference (Region Graph Model) & MIR Lowering

**Input:** `mir_of(DefId)` query
**Output:** Flat MIR Basic Blocks
**Source:** `phase8_borrow/` (orchestrated by `BorrowChecker.ts`)

When `mir_of(DefId)` executes, it demands `typecheck_body(DefId)` and then performs **The Great Lowering**. The AST is completely converted into flat MIR basic blocks. The hierarchical AST is discarded; all subsequent queries (Monomorphization, AMU emission, C Codegen) strictly consume this MIR. This implements the formalism from §9.7 of the specification. The key insight is that this checker operates on the Control Flow Graph (CFG), not the raw AST.

The Phase 8 pipeline is partitioned into distinct modular components orchestrated by `BorrowChecker.ts`:
- **`BorrowChecker.ts`**: Main Phase 8 orchestrator. Coordinates CFG construction, Region Graph building, liveness analysis, loan tracking, async yield borrow verification, anti-leak bound verification, and MIR basic block emission.
- **`CfgBuilder.ts`**: Converts typified AST bodies into flat MIR Control Flow Graphs (CFG), lowering control structures, drops, and async yield/suspension points into SSA-style basic blocks.
- **`RegionGraph.ts`**: Constructs lifetime/region dependency graphs and origin sets, tracking loan liveness and region unification (`depends`) across basic blocks.
- **`LoanTracker.ts`**: Tracks active shared (`ref`) and unique (`mut`) loans, enforcing aliasing invariants, structural reborrowing, and invalidation rules (§9.7.2).
- **`AsyncBorrowCheck.ts`**: Validates async state machine continuations, `await` yield points (`Suspend`), scoped spawning borrow bounds (§12.2, §12.6), anti-leak boundaries (§12.2.1), and compiler-enforced thread safety rulesets.

### 14.1 CFG Construction (`CfgBuilder.ts`)

Convert each function body into a CFG of basic blocks. Each basic block contains a flat sequence of MIR instructions. All loop structures (`for`, `while`), `match` branches, and nested expressions are flattened into explicit jumps and temporary SSA-style assignments.

```typescript
type MirInstr =
  | { kind: "Assign";   place: Place; rvalue: Rvalue }
  | { kind: "Borrow";   dest: Place; place: Place; mode: "Shared" | "Unique" }
  | { kind: "Move";     dest: Place; src: Place }
  | { kind: "Copy";     dest: Place; src: Place }
  | { kind: "Call";     dest: Place; func: Operand; args: Operand[]; next: BlockId; unwind: BlockId|null }
  | { kind: "Goto";     target: BlockId }
  | { kind: "Branch";   cond: Operand; then: BlockId; else: BlockId }
  | { kind: "Return";   value: Operand }
  | { kind: "Drop";     place: Place }
  | { kind: "Suspend";  resumeBlock: BlockId }   // async await points
```

`Place` is a base local variable optionally suffixed with projections (field access, deref, index).

### 14.2 Loan and Origin Tracking (`LoanTracker.ts`, `RegionGraph.ts`)

Per §9.7.1:
- **Loan:** `{ id: LoanId; place: Place; mode: "Shared" | "Unique" }`
- **Origin:** A set of `LoanId`s. Every reference type carries an `Origin` in the borrow checker's internal representation.

### 14.3 Liveness Analysis

Run a standard backward liveness analysis on the CFG. A loan `L` is live at a CFG node if there is a forward path from that node to a use of an origin containing `L`.

### 14.4 Invalidation Rules (§9.7.2)

At every CFG node, check:
1. **Read access** to a `Place P`: Reject if any live `Unique loan` covers `P` or an ancestor/child of `P`.
2. **Write access** to a `Place P`: Reject if any live loan (Shared or Unique) covers `P`.
3. **Move access** from a `Place P`: Reject if any live loan covers `P`. Also mark the loan(s) covering `P` as invalidated.

Diagnostic: `E0701: Cannot [read|write|move] place [P]: conflicting borrow [origin]`.

### 14.5 Structural Reborrowing (§9.7.3)

When a `ref T` containing origin `O_A` is passed to a function expecting `ref T` with origin `O_B`, the compiler generates a **reborrow**: a new loan derived from `O_A` with a strictly shorter liveness. Invariance of generics means `Span[ref T]` with long origin and `Span[ref T]` with short origin are distinct. Reborrowing solves this at function call sites.

### 14.6 `depends` API Boundary Rules (§8.1.1)

For each function with a `where return depends(a, b)` clause:
- The returned reference's origin is the union of the origins of `a` and `b`.
- If no `depends` clause and the function returns a reference with multiple input borrows: `E0702: Ambiguous return borrow — specify depends clause`.
- **Single borrow elision:** If exactly one input borrow and the return is also a borrow, elide `depends` automatically.

### 14.7 Struct Borrow Capture (§6.5)

A struct with borrow fields captures the union of all field origins. When returned from a function, it participates in `depends` exactly like a primitive reference.

### 14.8 Async Borrow Analysis (`AsyncBorrowCheck.ts`)

`AsyncBorrowCheck.ts` performs specialized CFG-level borrow analysis for asynchronous state machines, `spawn` execution contexts, and yield boundaries (§12.2, §12.6):

1. **Yield Invalidation Verification (§12.6):**
   - For each `await` yield/suspension point (`Suspend` instruction) in an async function's MIR CFG, `AsyncBorrowCheck.ts` verifies that no unique loan (`mut`) active across the suspension boundary is concurrently accessible or mutated from the parent context.
   - Formally implements the **Yield Invalidation Theorem (§12.6)**: if a task holds $L(P, \text{Unique})$, the parent's CFG recognizes $P$ as locked and cannot transition $P$ until the task's state machine is fully destructed.

2. **Scoped Spawning Borrow Unification (§12.2):**
   - When `spawn` captures local stack references (e.g., `ref Database` or `mut Database`), `AsyncBorrowCheck.ts` intrinsically attaches `depends(...)` origin constraints to the resulting `Task[T]` join handle.
   - Unifies the parent stack frame's CFG liveness constraint with the task handle's object termination, proving that spawned tasks cannot outlive captured stack variables.

3. **Linear Anti-Leak Bound Enforcement (§12.2.1):**
   - In conjunction with `BorrowChecker.ts`, `AsyncBorrowCheck.ts` verifies the **Transitivity of the Linear Anti-Leak Bound**: any `Task[T]` (or composite struct containing a `Task[T]`) carrying a `depends(...)` constraint linked to local borrow regions is categorically forbidden from being moved into `MutBypass[T]`.
   - Violations trigger compiler diagnostic `E0611: Task with borrowed regions cannot be moved into MutBypass`.

4. **Compiler-Enforced Thread Safety Verification:**
   - Evaluates structural type invariants for values transferred (`move`) or references shared (`ref`) across async task and thread boundaries.
   - Asserts that references shared across task boundaries contain no unshared interior mutability (`MutBypass`), enforcing the compiler's internal `Share` thread safety ruleset deterministically without relying on any literal library interfaces.

### 14.9 MutBypass

`MutBypass[T]` removes shared/unique aliasing rules for the wrapped type in the borrow checker. Accesses to `MutBypass` contents are only valid in `unsafe` blocks and are entirely the programmer's responsibility.

### 14.10 AMU Cache Emission (Always-On)

To guarantee Deferred Leaf Monomorphization (Spec §14.2) and incremental speed, AMU generation is an always-on persistent caching mechanism intrinsic to the Query Engine, not a separate output path.

Because the query engine evaluates concurrently, the `CacheManager` absolutely MUST NOT trigger `.amu` serialization upon the completion of a single `mir_of(DefId)` query, as this would cause catastrophic disk thrashing and race conditions. Instead, the Query Engine introduces an aggregate query: `mir_of_module(ModuleId)`.

1. **Aggregation:** `mir_of_module(ModuleId)` internally executes `Promise.all` on `mir_of(DefId)` for every exportable item in the module's `DefTable`.
2. **Interception:** Whenever `mir_of_module` successfully resolves, the `CacheManager` intercepts the aggregated result and delegates to `amu/AmuWriter.ts`.
3. **The Taint Barrier:** Before the `CacheManager` invokes `AmuWriter.ts` to serialize the generic MIR into a `.amu` file, it MUST explicitly query the `DiagnosticEngine`'s Taint Registry. If the target `ModuleId` is flagged as Tainted (because it, or one of its dependencies, generated an `error`-level diagnostic during typechecking), the serialization is strictly aborted. Poisoned memory structures are absolutely NEVER written to disk.
4. **Successful Emission:** Assuming the module is clean, `AmuWriter.ts` takes the aggregated MIR, sorts the string pool alphabetically, computes the Package Identity Hash, and writes the file atomically. This ensures downstream consumers can safely instantiate bounds instantly without introducing lexical hygiene collisions.

---

## 15. Phase 9: LSWR, Witness Stamping, and Monomorphization

**Input:** `monomorphize(DefId, Substs)` query
**Output:** Fully concrete, monomorphized MIR
**Source:** `phase9_mono/`

### 15.1 LSWR Resolution (`LswrResolver.ts`)

At every generic function call site, the query engine invokes `lswr_resolve` against the Conformance Environment (Σ) for the calling module:

1. Filter Σ for witnesses satisfying `(T, Interface)` → set `W_match`.
2. If `|W_match| == 1`: bind the witness permanently.
3. If `|W_match| > 1`: Emit `E0801: Ambiguous conformance for [Interface] on [T] — use 'using conform' to disambiguate`. List all conflicting module paths in the `related` traces. The resolver binds to an `ErrorWitnessId` to prevent crashing and continues.
4. `using conform Path to Witness`: masks other witnesses in Σ for the lexical duration. Reduces `|W_match|` to 1.
5. If `|W_match| == 0`: `E0802: No conformance for [Interface] on [T] in scope`.

**No fallback chain search (§11.4.2).** If not in the file's explicit lexical tree, it does not exist.

**Associated Type Soundness (§11.4.3):** All associated types are projected from the single resolved witness. Overlapping conformances with differing associated types must be explicitly disambiguated at every projection site.

**Existential Method Resolution:** When the compiler encounters a method call on an existential (e.g., `my_any.parse()`), it looks up the method's signature. Having the exact `InterfaceInstance` available in the existential's canonical `TypeRepr` allows the compiler to instantly substitute the generic parameters (e.g., swapping `Input` for `Text` in `Parser[Text]`) to yield the correct type signature for the method call, perfectly aligning with the LSWR model.

### 15.2 Witness Stamping (§11.4.4) (`WitnessStamper.ts`)

Each instantiation of a generic type records the UUID of the witness used. `HashMap[String] <built with HashA>` is a different type from `HashMap[String] <built with HashB>`. Witness UUIDs are deterministically derived from a hash of the `conform` block's canonical MIR + module path + constraints (§11.4.5).

### 15.3 Carried Witness Polymorphism (§11.4.6)

When a stamped generic instance is passed to another module:
- **Opaque Acceptance:** The receiving function treats the witness stamp as an opaque existential parameter.
- **Instance-Bound Precedence:** Methods on the stamped instance use the carried witness, bypassing the local Σ.
- **`using conform from m`:** Extracts the carried witness and binds it to the local scope.

### 15.4 Monomorphization (`Monomorphizer.ts`)

For each generic function call site with a resolved witness, the engine demands `monomorphize(DefId, Substs)`:
- **AMU Intercept (§14.3.1):** If the function being monomorphized resides in an external library, `monomorphize` queries the `AmuReader` for the target's **IR Block Offset (Section 5)** to deserialize the generic execution logic or `@inline` functions directly into the local MIR graph.
- Substitute all type parameters with their concrete `TypeId`s.
- Substitute all const parameters.
- Inline associated type projections.
- Generate a mangled name (see §19).

**Deduplication and Cache Key Interning:**
The query engine naturally caches `monomorphize(DefId, Substs)`. To ensure Node.js correctly registers cache hits for array-based arguments, the `Monomorphizer` explicitly formats the query key as a deterministic string (e.g., `"${DefId}:${Substs.join(',')}"`) per Section 3.2.1. If the exact same generic instantiation is requested twice, the memoized MIR instance is reused. This guarantees deferred leaf monomorphization (§14.2) occurs efficiently without redundant MIR cloning or redundant C emission.

**Closures:** Each closure definition generates an anonymous struct type and a monomorphized `call` function. The environment struct contains all captured variables with their binding modes.

---

## 16. Phase 10: C Code Generation

**Input:** `MonoIr` (Flat MIR, yielded via upstream monomorphization queries)
**Output:** One or more `.c` files (translation units) + one master header for the runtime
**Source:** `phase10_codegen_c/`

### 16.1 C Translation Unit Strategy

The codegen consumes the flattened MIR and produces:
1. `aster_prelude.h` — forward declarations and type definitions for all generated types.
2. One or more `<package>_<module>.c` files — function implementations consisting of basic blocks, `goto`s, and SSA assignments.
3. `aster_main_wrapper.c` — the C `main()` that calls Aster's `main` (for executable packages only).

To orchestrate this, `CCodegen.ts` manages the pipeline, delegating tasks to specific lowerings: `CTypeLayout.ts` for memory layout, `CExprLowering.ts` for MIR expressions and assignments, `CAsyncLowering.ts` for state machines, `CPanicUnwind.ts` for drop/defer chains, `CVtableBuilder.ts` for interface existentials, and finally `CEmitter.ts` to serialize the raw C text to disk.

**Standard Includes:** Every generated `.c` file starts strictly with:
```c
#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include <setjmp.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h> // For memcmp (structural view matching)
```

**Runtime Includes:** The `CCodegen.ts` emitter injects `#include "aster_executor.h"` and `#include "aster_atomics.h"` into the generated `.c` files. This resolves the `extern "C"` atomic declarations from `core.aster` directly to the `static inline` C11 implementations provided by the static `aster_atomics.h` file, shifting the burden of hardware mapping entirely onto the system C compiler.

**Compiler Invocations:** The driver automatically invokes the C compiler (GCC/Clang/MSVC) based on the `--cc` flag. To guarantee that interior mutability (Section 17.17, `MutBypass`) does not trigger Undefined Behavior under C's Type-Based Alias Analysis (TBAA) rules, the driver MUST inject the `-fno-strict-aliasing` flag into the `gcc`/`clang` invocation arguments by default. To aid standard optimization, the C-emitter is authorized to apply the C99 `restrict` qualifier to arguments derived directly from Aster `mut T` unique references, as Phase 8 Region Graph guarantees their exclusive provenance.

### 16.2 C Type Layout (`CTypeLayout.ts`)

For every `TypeId`, compute:
- **C type name** (mangled)
- **C type declaration** (`typedef struct { ... } ...`)
- **`sizeof` equivalent** (computed structurally from field types)
- **`alignof` equivalent**
- **Whether the type is a ZST** (zero-sized type)

#### 16.2.1 Zero-Sized Type Representation and Array Safety
To maintain compatibility with standard C compilers while guaranteeing absolute heap safety, the representation of Zero-Sized Types (ZSTs) is split:

1. **Standalone ZST Structs:** Standalone ZST variables and structures are represented as empty structs where supported, or as structs containing an explicit zero-length character array extension:

   ```c
   // Standalone ZST definition (GCC/Clang/MSVC compliant)
   #ifndef ASTER_ZST_DEFINED
   #define ASTER_ZST_DEFINED

   // Standard layout representation for Zero-Sized Types across compilers
   #if defined(__GNUC__) || defined(__clang__)
       // GCC and Clang natively optimize zero-length arrays to 0 bytes
       #define ASTER_ZST_MEMBER char _zst[0]
   #elif defined(_MSC_VER)
       // MSVC permits zero-length arrays but may enforce 1-byte size.
       // We use MSVC-specific pragmas to minimize padding hazards where possible.
       #define ASTER_ZST_MEMBER char _zst[0]
   #else
       // Fallback for strictly conforming ISO C engines
       #define ASTER_ZST_MEMBER char _zst[0]
   #endif

   typedef struct {
       ASTER_ZST_MEMBER;
   } ZSTName_t;

   typedef struct {
       ASTER_ZST_MEMBER;
   } aster_Array_ZST_N_t;

   #endif /* ASTER_ZST_DEFINED */
  ```

This ensures that sizeof(ZSTName_t) evaluates strictly to 0 bytes in compilers supporting the zero-length array extension.

2. Array and Composite Strip Rule: If a composite type (such as a struct, tuple, or array) contains a ZST field or array, the C-emitter completely strips and omits those fields from the final emitted C structure layout. This guarantees that parent composite sizes do not silently grow when compiled on platform compilers that do not support zero-sized members.

3. ZST Array Sizing: An array of ZSTs (e.g., `[ZST; N]`) is lowered to a structure containing a zero-length character array extension to prevent size mismatch regressions on MSVC (which evaluates empty structures as 1 byte):

```c
typedef struct { char _zst[0]; } aster_Array_ZST_N_t;
```

This guarantees that `sizeof(aster_Array_ZST_N_t)` evaluates strictly to 0 bytes on GCC, Clang, and compatible compilers, matching Aster's size_of calculations exactly. This prevents memory allocation mismatches where Aster allocates 0 bytes on the heap but C-level array writes access non-zero memory offsets, eliminating the hazard of out-of-bounds heap overwrites.

### 16.3 Proper Taxonomy of Intrinsics and Attributes

To prevent brittle hardcoding exceptions inside the emitter, the compiler organizes language operations into two distinct classes:

#### 16.3.1 C-Like Intrinsics (Language Primitives)
These are keywords or core generic capabilities recognized by the parser and typechecker inherently. They are not attributes.
- **Examples:** `size_of[T]()`, `align_of[T]()`, `addr(x)`, `offset_of(S, f)`, `volatile_read`, `volatile_write`, `mut_bypass_new`.
- **Handling:** Resolved early in `phase4_resolve/NameBinder.ts` to reserved canonical `DefId`s. `phase10_codegen_c/CExprLowering.ts` has explicit MIR-node translations for them (e.g., lowering `size_of` directly to the C `sizeof` operator).

#### 16.3.2 Attribute-Based `@intrinsic` Interceptions (`IntrinsicRegistry.ts`)
The `@intrinsic("Name")` attribute is used inside `core.ops.impls.aster` to tell the backend: *"Do not emit a normal function call here. Instead, ask the IntrinsicRegistry what to emit."*

The compiler instantiates a centralized `IntrinsicRegistry`. This is a map of identifier strings to C-Emission Callback functions:
- When `CExprLowering.ts` encounters a MIR `Call` instruction whose target `DefId` contains an `@intrinsic(expr)` attribute, it looks up the string literal or stringified expr in the registry and invokes the mapped callback.
- **Missing Interceptions:** If the C-emitter fails to intercept an intrinsic, it will fall back to compiling the function body. Because the `core` library defines these bodies as `panic "Compiler failure"`, the compiled C code will unconditionally crash at runtime.
- For detailed information on specific code generation patterns, argument adaptation, and the complete interception table, refer to **Section 17.20 (Hardcoded Interception of Primitive Intrinsics)**.

#### 16.3.3 The `@borrowstrip` Attribute
This attribute works in tandem with `@intrinsic` operators (like `Equatable` or `Add`). Operator conformances require `ref T` to satisfy the generic interface, but at the C level, we want to perform raw hardware operations (`lhs == rhs`) rather than pointer comparisons (`*lhs_ptr == *rhs_ptr`).
- If `CExprLowering.ts` sees `@borrowstrip` attached to an intercepted call, it modifies the arguments *before* passing them to the `IntrinsicRegistry` callback. It structurally strips the pointer indirection (dereferencing the `ref` in the MIR), ensuring the C-emitter receives the raw, unboxed values for the C operator.
- If the argument is an opaque reference variable (e.g., an `int32_t* p` passed down from a generic function), the emitter falls back to explicitly dereferencing it `(*p)` to load the register value.
- The concrete codegen translation forms for this stripping behavior are detailed in **Section 17.20**.

---

## 17. C Code Generation — Feature Reference

This section specifies the exact C lowering strategy for every Aster language feature. The generated C code must mirror these exact layouts to satisfy the Aster test harness.

### 17.1 Primitive Types

| Aster | C | Notes |
|---|---|---|
| `I8` | `int8_t` | |
| `I16` | `int16_t` | |
| `I32` | `int32_t` | |
| `I64` | `int64_t` | Aster untyped integer literals default here. |
| `I128` | `__int128` | Or `struct { uint64_t lo, hi; }` on MSVC. |
| `U8` / `Byte` | `uint8_t` | |
| `U16` | `uint16_t` | |
| `U32` | `uint32_t` | |
| `U64` | `uint64_t` | |
| `U128` | `unsigned __int128` | |
| `Isize` | `intptr_t` | Matches pointer width. |
| `Usize` | `size_t` | Matches pointer width. |
| `F32` | `float` | IEEE 754 compliant. |
| `F64` | `double` | Aster untyped float literals default here. |
| `Bool` | `uint8_t` | 0 = false, 1 = true |
| `Char` | `uint32_t` | Unicode scalar value. |
| `Void` | `void` / `aster_void_t` | `void` in return pos; ZST struct `aster_void_t` in value pos. |
| `Never` | `_Noreturn void` | Emitted as `_Noreturn void` return; unreachable code after. |
| `Nat` | `size_t` | Const generic natural numbers natively lower to `size_t`. |

### 17.2 Text, Bytes, Span

Spans are dynamically sized fat pointers consisting of a pointer and a length. `Text` and `Bytes` share the exact same structural memory layout as `Span[U8]` to enable zero-overhead conversions and standard C library string interop, fulfilling Spec §4.1.

```c
// aster: ref Span[T] and mut Span[T]
// C-emitter: Note that `data_ptr` does not use the C `const` keyword even for `ref`,
// because Aster's type system handles all mutation bounds checking. Emitting `const`
// would cause noisy compiler warnings during valid safe pointer casting/reborrowing operations.
typedef struct {
    T* data_ptr;
    size_t len;
} aster_span_T_t;

// Emitted once globally: Canonical definition
typedef struct {
    uint8_t* data_ptr;
    size_t len;
} aster_text_t;

typedef struct {
    uint8_t* data_ptr;
    size_t len;
} aster_bytes_t;

// String literals ("Hello Aster") are intrinsically evaluated into .rodata.
// To prevent C compiler errors regarding discarding `const` qualifiers when mapping
// to the universal `uint8_t*` data pointer, the C-emitter explicitly casts the literal
// and the driver injects `-Wno-discarded-qualifiers` (or `#pragma GCC diagnostic ignored`).
static const uint8_t _str_literal_0[] = { 'H', 'e', 'l', 'l', 'o', '\0' };
static const aster_text_t _text_literal_0 = { (uint8_t*)_str_literal_0, 5 };
```

### 17.3 Structs

```c
// Aster: pub struct Point do pub x: F64; pub y: F64; end
typedef struct {
    double x;
    double y;
} aster_Point_t;

// Aster: Tuple struct pub struct Color(U8, U8, U8)
// C-emitter: Tuple fields are numerically indexed and prefixed with `_`.
typedef struct {
    uint8_t _0;
    uint8_t _1;
    uint8_t _2;
} aster_Color_t;
```

**Layout Modifiers:**
- **Default:** By default, the C-compiler will pad structs according to platform ABI (e.g. `double` aligned to 8 bytes). This fulfills Aster's "unspecified layout" optimization freedom.
- **`@repr(C)`**: Emitted verbatim with no compiler extensions, matching C-struct rules exactly.
- **`@packed`**: C-emitter attaches `__attribute__((packed))` (or `#pragma pack(1)` on MSVC) to strip padding.
- **`@align(N)`**: C-emitter attaches `__attribute__((aligned(N)))`.
- **`@repr(transparent)`**: Strips the struct wrapper completely. The C-emitter just emits a `typedef` mapping directly to the inner type. (e.g., `typedef int32_t aster_TransparentInt_t;`).

Struct field defaults: when constructing without specifying a defaulted field, the CTFE-evaluated default is substituted at the call site in MIR.

### 17.4 Enums (Tagged Unions)

Enums natively generate memory-efficient C tagged unions.

```c
// Aster:
// pub enum Shape do
//     circle(radius: F64)
//     rect(width: F64, height: F64)
// end

// 1. The Tag: The C-emitter uses `uint8_t`, `uint16_t`, or `uint32_t`
// depending on how many variants exist, to save space.
typedef enum {
    aster_Shape_tag_circle = 0,
    aster_Shape_tag_rect   = 1,
} aster_Shape_tag_t;

// 2. The Isolated Variant Types: Because Aster allows `Shape.circle` to act as an
// independent type (§6.6), they get their own untagged structs.
typedef struct { double radius; } aster_Shape_circle_t;
typedef struct { double width; double height; } aster_Shape_rect_t;

// 3. The Parent Enum:
typedef struct {
    aster_Shape_tag_t _tag;
    union {
        aster_Shape_circle_t circle;
        aster_Shape_rect_t   rect;
    } _data;
} aster_Shape_t;
```

**Niche optimization for `Maybe[ptr T]`:** The compiler identifies enums matching the exact structure of `Maybe` where the inner payload is a pointer. It optimizes the layout to avoid the tag byte entirely, using `NULL` as the `none` discriminant:
```c
// Size equals exactly sizeof(T*)
typedef struct { T* _ptr; } aster_Maybe_ptrT_t;
// Logic: _ptr == NULL -> none; _ptr != NULL -> some.
```

**Variant injection (The implicit coercion, §6.6):** When a variant type (e.g., `Shape.circle`) is bound to an `enum` variable (e.g., `Shape`), the MIR emits a structural cast. At the C level, this is:
```c
// Lowering: let s: Shape = Shape.circle(radius: 5.0)
aster_Shape_circle_t circle_val = { 5.0 };
aster_Shape_t injected;

// Clean-zero initialize the entire memory footprint of the tagged union
memset(&injected, 0, sizeof(aster_Shape_t));

injected._tag = aster_Shape_tag_circle;
injected._data.circle = circle_val; // Safe copy, no stack leakage
```

**Empty variants (ZSTs):** Have a discriminant value only, no union payload field.

### 17.5 Anonymous Sum Types (`A | B | C`)

Anonymous sum types share the tagged union layout of enums. The tags are generated sequentially. The variant ordering MUST be determined by sorting the canonical names of the types alphabetically to ensure stable layouts across module boundaries.

```c
// Aster: I32 | Text
// C-emitter: I32 comes before Text alphabetically.
typedef enum {
    _sum_I32_Text_tag_I32 = 0,
    _sum_I32_Text_tag_Text = 1
} _sum_I32_Text_tag_t;

typedef struct {
    _sum_I32_Text_tag_t _tag;
    union {
        int32_t I32;
        aster_text_t Text;
    } _data;
} _sum_I32_Text_t;
```

Flow typing (`is` operator) at the C level is compiled into a simple switch/if check against the `_tag` field.

### 17.6 Unions (`union` keyword)

```c
// Aster: pub union Word do u: U32; f: F32; end
// C-emitter: Strictly raw overlapping C union. No safety tag.
typedef union {
    uint32_t u;
    float f;
} aster_Word_t;
```

Reading a union field is always generated inside an `unsafe` block in Aster. No tag, no runtime safety.

### 17.7 Closures (`CClosureLowering.ts`)

Closures generate two C artifacts: an environment struct, and an execution function pointer bundle.

```c
// Aster: fun(x: I64) => x + y
// (Where `y` is an external variable captured by reference)

// 1. Environment Struct: The struct holds the pointers/values tracked by Phase 8 CFG.
typedef struct {
    int64_t* _cap_y;  // ref capture (pointer)
} _closure_1_env_t;

// 2. The Execution Function:
static int64_t _closure_1_call(void* _env, int64_t arg0) {
    // Cast the opaque void* back to the correct environment struct
    _closure_1_env_t* _c = (_closure_1_env_t*)_env;
    // Execute body using the mapped capture variables
    return arg0 + *(_c->_cap_y);
}

// 3. The Closure Type: This struct is what actually gets passed around as `(I64) -> I64`
typedef struct {
    int64_t (*_fn)(void*, int64_t);
    _closure_1_env_t _env;
} _closure_1_t;
```

**`move fun(...)` capture:** All captured values are physically copied by value into `_env`. The pointers are omitted.

**Function item types:** A global `fun` reference naturally coerces to a closure struct with an empty environment struct (`char _zst[0]`) and a `_fn` pointer set to the global C function.

### 17.8 Interfaces and Vtables (`CVtableBuilder.ts`)

Interfaces are lowered into static C vtable structures (arrays of function pointers). Existentials (`any Interface`) are lowered into 2-word fat pointers.

```c
// Aster: interface Drawable do fun draw(self: ref Self) -> Void end

// 1. The Vtable Definition:
typedef struct {
    // The self parameter is strictly erased to `const void*` (ref) or `void*` (mut)
    void (*draw)(const void* self);
} aster_Drawable_vtable_t;

// 2. The Existential Type (any Drawable):
typedef struct {
    void*                           _data;    // Instance pointer
    const aster_Drawable_vtable_t*  _vtable;  // VTable pointer
} aster_any_Drawable_t;

// 3. Concrete Witness Emission (e.g. `conform Point to Drawable`):
// The C-emitter generates a static trampoline function to safely cast the erased pointer.
static void _Point_draw_trampoline(const void* self) {
    // Safe cast from void back to the known concrete layout
    const aster_Point_t* _self = (const aster_Point_t*)self;
    _aster_Point_draw_MANGLE(_self); // Call the actual implemented function
}

// Emitted into .rodata
static const aster_Drawable_vtable_t _Point_Drawable_vtable = { _Point_draw_trampoline };

// 4. Coercion from Point to any Drawable at the concrete coercion site:
// Lowering: let d: any Drawable = point_value
aster_any_Drawable_t existential;
existential._data   = (void*)&point_value;
existential._vtable = &_Point_Drawable_vtable;
```

**Intersection types `any (A & B)`:** The Type Checker guarantees canonical sorting. The C-emitter outputs a multi-vtable fat pointer:
```c
typedef struct {
    void*                    _data;
    const A_vtable_t*        _vt_A;
    const B_vtable_t*        _vt_B;
} aster_any_A_and_B_t;
```

Method name collisions between intersected interfaces are **not** an immediate error when constructing the existential. The Type Checker and C-emitter permit the creation, passing, and storing of `any (A & B)` fat pointers even if methods collide. The hard compile error must *only* trigger if the user attempts to invoke `obj.colliding_method()` without fully qualifying it as `InterfaceA::colliding_method(obj)` (§6.9.1). Furthermore, by explicitly listing `interfaces` in the canonical `TypeRepr`, the C-emitter (`CVtableBuilder.ts`) knows exactly how many vtable pointers to inject into the `aster_any_..._t` C struct without having to query a separate constraint solver.

**Existential Slicing of Intersection Types:** When an intersection type fat pointer (e.g., `aster_any_A_and_B_t` containing `_data`, `_vt_A`, and `_vt_B`) is passed to a function expecting a single interface `any A` or `any B`, `CExprLowering.ts` generates an inline slice assignment mapping the common `_data` pointer and the specific target vtable pointer (e.g. `_vt_A`) into a new single-interface fat pointer struct `aster_any_A_t`.

### 17.9 Panic and Unwinding (`CPanicUnwind.ts`)

Aster guarantees execution of `defer` blocks and `Finalizer` methods during a `panic` unwind (§7.6.1). Because C lacks exceptions, the C-emitter utilizes `<setjmp.h>` structured around Thread-Local Storage (`_Thread_local`) to implement the unwind chain.

**Thread-local unwinding stack:**
```c
// In aster_runtime.h (emitted and included in all translation units)
#include <setjmp.h>
#include <stdlib.h>

// Represents a node in the dynamic unwind chain
typedef struct _aster_unwind_frame {
    jmp_buf _jb;
    struct _aster_unwind_frame* _prev;
} _aster_unwind_frame_t;

// Thread-local state pointers
_Thread_local _aster_unwind_frame_t* _aster_unwind_top = NULL;
_Thread_local uint8_t _aster_is_unwinding = 0;
_Thread_local const char* _aster_panic_msg = NULL;
```

**`aster_is_unwinding()` intrinsic:**
```c
// Allows safe code and Linear Types (Tasks) to detect if they are being dropped due to a panic.
static inline uint8_t aster_is_unwinding(void) {
    return _aster_is_unwinding;
}
```

**`panic` expression lowering:**
```c
static _Noreturn void _aster_panic_impl(const char* msg, const char* file, int line) {
    if (_aster_is_unwinding) {
        // Double panic aborts the process immediately (§7.6.1)
        fprintf(stderr, "Double panic detected during unwinding, aborting\n");
        abort();
    }
    _aster_is_unwinding = 1;
    _aster_panic_msg = msg;
    fprintf(stderr, "panic at %s:%d: %s\n", file, line, msg);

    // Jump up the stack to the nearest registered cleanup frame
    if (_aster_unwind_top != NULL) {
        longjmp(_aster_unwind_top->_jb, 1);
    }

    // If no handlers remain, hard abort.
    abort();
}
#define aster_panic(msg) _aster_panic_impl(msg, __FILE__, __LINE__)
```

### **Scope unwind frame injection:**
Every function scope that has `defer` blocks, `Finalizer` local variables, or `try`/`handle` boundaries emits the following structure:

```c
// 1. Setup the jump target and push the unwind frame
_aster_unwind_frame_t _uf;
_uf._prev = _aster_unwind_top;
_aster_unwind_top = &_uf; // Push frame

// setjmp returns 0 on initial setup. If longjmp is called, it returns 1.
if (setjmp(_uf._jb)) {
    // Unwinding path: bypass remaining function logic and jump directly to cleanup
    goto _cleanup_1;
}

// 2. Normal function body executes here.
// TRANSPILER RULE: If the function returns a value (is not Void):
// - Declare a temporary variable at the top of the C function: `<type> _final_result;`
// - Translate any inner Aster `return <expr>;` statements to:
//       _final_result = <expr>;
//       goto _cleanup_1;
// - If the function is Void, translate inner `return;` to:
//       goto _cleanup_1;

// Fall through naturally into the cleanup block on normal exit

_cleanup_1:
    // POP EXACTLY ONCE (Safe for both normal exit and panic unwind)
    _aster_unwind_top = _uf._prev;

    // ... deferred expressions emitted in reverse order ...
    // ... finalizer method calls emitted ...

    // If this cleanup was triggered by a panic, continue propagating the panic UP the stack
    if (_aster_is_unwinding) {
        if (_aster_unwind_top != NULL) {
            longjmp(_aster_unwind_top->_jb, 1);
        } else {
            abort();
        }
    }

    // TRANSPILER RULE: Emit the final return here
    // - If the function returns a value: return _final_result;
    // - If the function is Void: return;
```

**Normal Control-Flow Drop Emission:** Based on the CFG liveness analysis from Phase 8, `CStmtLowering.ts` emits explicit finalizer calls (e.g., `_aster_Heap_finalize(&obj);`) at the exact block coordinates where a variable becomes dead, is reassigned, or is safely partially moved. Struct fields are emitted in reverse declaration order.

### 17.10 `raises` Error Passing

Functions with `raises` return a tagged result struct mapping to a zero-overhead `C` union:
```c
// Aster: fun parse_nat(s: Text) -> Usize raises ParseError
typedef struct {
    uint8_t _is_err;
    union {
        size_t _ok;
        aster_ParseError_t _err;
    };
} _result_Usize_ParseError_t;

static _result_Usize_ParseError_t aster_parse_nat_MANGLED(aster_text_t s) {
    _result_Usize_ParseError_t _r;

    if (/* error condition */) {
        _r._is_err = 1;
        _r._err = /* ParseError.BadDigit */;
        return _r;
    }

    _r._is_err = 0;
    _r._ok = result_value;
    return _r;
}
```

**`try expr` lowering:**
```c
_result_Usize_ParseError_t _tmp = aster_parse_nat_MANGLED(text);
if (_tmp._is_err) {
    // Implicitly construct the outer function's error type and return
    return _make_err_result(_tmp._err);
}
size_t n = _tmp._ok;
```

**`handle` expression lowering:**
```c
_result_T_Err_t _tmp = expr;
T _handle_result;
if (_tmp._is_err) {
    switch (_tmp._err._tag) {
        case aster_ParseError_tag_BadDigit: _handle_result = 0; break;
        case aster_ParseError_tag_Empty:    _handle_result = 1; break;
        // unhandled cases: re-raise
        default: return _make_err_result(_tmp._err);
    }
} else {
    _handle_result = _tmp._ok;
}
```

### 17.11 Checked Arithmetic

Default integer operations use GCC/Clang builtins to satisfy Aster's mandate that integer overflow traps/panics in safe code:
```c
// a + b for int64_t with panic on overflow
int64_t _aster_add_i64(int64_t a, int64_t b) {
    int64_t result;
    if (__builtin_add_overflow(a, b, &result)) aster_panic("Integer overflow");
    return result;
}
```

Wrapping variants (`+%`, `-%`, `*%`) intentionally strip the overflow checks:
```c
static inline int64_t _aster_wrap_add_i64(int64_t a, int64_t b) {
    // Cast to unsigned to ensure defined overflow behavior in C, then cast back.
    return (int64_t)((uint64_t)a + (uint64_t)b);
}
```

Zero-division and out-of-range shifts are checked immediately prior to execution:
```c
if (b == 0) aster_panic("Division by zero");
if (shift >= 64 || shift < 0) aster_panic("Shift out of range");
```

### 17.12 Bounds Checking & Array Comprehensions

Bounds checking must be physically present in the C code before the index occurs:
```c
// Aster: arr[i]
if (_idx >= N) aster_panic("Index out of bounds");
T* _elem = &arr._data[_idx];

// Aster: span[i]
if (_idx >= _span.len) aster_panic("Index out of bounds");

// Aster: Failable indexing arr[?i]
aster_Maybe_refT_t _r;
if (_idx < _span.len) {
    _r._tag = MAYBE_SOME;
    _r._data.some = &_span.data_ptr[_idx];
} else {
    _r._tag = MAYBE_NONE;
}
```

### 17.13 Async State Machines (`CAsyncLowering.ts`)

Each `async fun` or `async do` block is completely restructured in C into a cooperative coroutine struct. The MIR CFG natively links the async steps into blocks. The C-emitter translates these basic blocks using a state jump table.

```c
// Aster: async fun fetch_data(url: Text) -> Bytes raises HttpError

// 1. The States (derived directly from MIR Suspend instructions)
typedef enum {
    _SM_fetch_data_state_INIT   = 0,
    _SM_fetch_data_state_AWAIT1 = 1,
    _SM_fetch_data_state_DONE   = 255,
    _SM_fetch_data_state_CANCEL = 254,
} _SM_fetch_data_state_t;

// 2. The Frame Struct (holds local variables across yields)
typedef struct {
    _SM_fetch_data_state_t _state;
    aster_text_t _p_url;
    int32_t _fd;
    _result_Bytes_HttpError_t _result;
    uint8_t _cancelled;
    aster_Task_Bytes_t _subtask;
} _SM_fetch_data_t;

// 3. The Poll Implementation
static int32_t _SM_fetch_data_poll(void* _coro, aster_waker_t _waker) {
    _SM_fetch_data_t* _f = (_SM_fetch_data_t*)_coro;

    switch (_f->_state) {
        case _SM_fetch_data_state_INIT: {
            if (_f->_cancelled) goto _cancel_fetch_data;

            // Advance state and yield back to scheduler
            _f->_state = _SM_fetch_data_state_AWAIT1;
            return 1; // 1 == PENDING
        }
        case _SM_fetch_data_state_AWAIT1: {
            if (_f->_cancelled) goto _cancel_fetch_data;

            // Store result and conclude execution
            _f->_result._is_err = 0;
            _f->_result._ok = /* HTTP result bytes */;

            _f->_state = _SM_fetch_data_state_DONE;
            return 0; // 0 == READY (Task Complete)
        }

        _cancel_fetch_data:
            // Cooperative cancellation logic (cleanup resources)
            _f->_state = _SM_fetch_data_state_DONE;
            return 0; // 0 == READY
    }
    aster_panic("Invalid async state jump");
}

// 4. Task Data Accessors
static void* _SM_fetch_data_get_result(void* _coro) {
    return &((_SM_fetch_data_t*)_coro)->_result;
}
static void _SM_fetch_data_cancel(void* _coro) {
    ((_SM_fetch_data_t*)_coro)->_cancelled = 1;
}
static void _SM_fetch_data_destroy(void* _coro) { free(_coro); }

// 5. The Internal Vtable
static const aster_task_vtable_t _SM_fetch_data_vtable = {
    _SM_fetch_data_poll,
    _SM_fetch_data_get_result,
    _SM_fetch_data_cancel,
    _SM_fetch_data_destroy,
};

// 6. The Function Call (Constructor)
aster_Task_Bytes_t _call_fetch_data(aster_text_t url) {
    // Heap allocate the frame.
    // Aster relies on the caller (or scheduler) to eventually call _destroy.
    _SM_fetch_data_t* _frame = malloc(sizeof(_SM_fetch_data_t));
    _frame->_state = _SM_fetch_data_state_INIT;
    _frame->_p_url = url;
    _frame->_cancelled = 0;

    return (aster_Task_Bytes_t){ _frame, &_SM_fetch_data_vtable, 0, 0 };
}
```

### 17.14 `defer` in Async

Because C `setjmp` bounds are tied strictly to the synchronous stack trace, `defer` operations inside `async` contexts cannot use `setjmp`. The C-emitter explicitly inserts flags inside the `_SM` frame struct representing whether a defer has fired. The `_SM_poll` loop intrinsically executes these cleanup operations immediately prior to exiting the `DONE` state or entering the `CANCEL` branch.

### 17.15 Context Parameters (`given`) and `with` Blocks

Context parameters are purely desugared into hidden function parameters during Typechecking. The C-emitter handles them as standard additional arguments appended to the end of the signature.

```c
// Aster: fun create_buffer(size: Usize) -> Heap[Span[U8]] given alloc: mut Allocator
// At C level: alloc is simply passed as the final parameter.
aster_HeapSpanU8_t _aster_create_buffer_MANGLE(
    size_t size,
    aster_any_Allocator_t* _given_alloc
);
```

### 17.16 Raw Pointers, `unsafe`, and Pointer Arithmetic

Raw pointers `ptr T` are represented as C `T*`. All pointer arithmetic is compiled to direct C pointer arithmetic, with special handling applied to Zero-Sized Types (ZSTs).

#### 17.16.1 Zero-Sized Type (ZST) Pointer Arithmetic
Because ZSTs have a size of `0` bytes in Aster but standard C may evaluate empty structs with a size of `1` (or crash on empty subscripts), the C-emitter intercepts all pointer indexing, slicing, and arithmetic operations targeting ZST pointers:

- **Offset Elision:** Any pointer increment, decrement, or offset operation targeting a ZST pointer (e.g., `ptr + offset`) is optimized at code-generation time to directly return the base pointer unmodified:
   ```c
   // Aster: let next_ptr = base_ptr + 5 (where base_ptr is ptr ZST)
   // Emitted C:
   ZSTName_t* next_ptr = base_ptr;
   ```
- **Dereference Elision:** Reading or writing through a ZST pointer is entirely elided and generates no memory load or store instructions in the emitted C code, as ZSTs carry no physical state.
- **Pointer-to-Integer Casts:** Pointer-to-integer casts are strictly routed through `uintptr_t` or `intptr_t` before casting to the target type to prevent C compiler warnings and pointer truncation on 64-bit architectures.

### 17.17 `MutBypass[T]`

`MutBypass[T]` wraps `T` to explicitly instruct the system C compiler to bypass Type-Based Alias Analysis (TBAA) for that specific structure, ensuring complex graph mutations do not trigger optimization bugs.

```c
typedef struct { T _inner; } aster_MutBypass_T_t;
```
**Strict Aliasing Compliance:** Emitting direct pointer casts against this struct violates C TBAA. The CLI driver explicitly passes `-fno-strict-aliasing` to `gcc` or `clang` by default.

### 17.18 `static` and `const` Declarations

```c
// Aster: const X: I64 = 42
static const int64_t _aster_const_X_MANGLE = 42LL;

// Aster: static Y: I64 = 0
static int64_t _aster_static_Y_MANGLE = 0;

// Aster: var static Z: Mutex[I64] (must use unsafe to mutate directly)
// CTFE resolves the initialization payload before emitting the C declaration.
static aster_Mutex_I64_t _aster_static_Z_MANGLE = { ... payload ... };
```

### 17.19 `extern` Declarations and FFI

```c
// Aster: extern "C" do fun strlen(s: ptr Byte) -> Usize end
extern size_t strlen(const uint8_t* s);
```

**Variadic FFI Type Promotion:** For `extern` functions declared with `...` (such as `snprintf`), the parser/type-checker permit arbitrary trailing parameters. The C-emitter emits these arguments directly, relying on native C compiler variadic promotion rules.

**Closure passing across FFI boundaries:** Passing any closure that has a non-empty environment (captures variables) to a foreign function expecting a C-style function pointer is a hard compile-time type mismatch error. Only global, static function items (which capture no variables and have empty environment structs) are permitted to coerce to naked C function pointers across the FFI boundary.

### 17.20 Hardcoded Interception of Primitive Intrinsics

The `libaster/core/core.ops.impls.aster` file utilizes `meta fun` to programmatically generate the conformance blocks for standard primitive arithmetic. The resulting expanded AST contains functions annotated with `@intrinsic("...")` (e.g., `@intrinsic("+")`, `@intrinsic("<<")`), and potentially `@borrowstrip`.

The C-emitter is expanded with an explicit, exhaustive lookup table matching every possible intrinsic operator string generated by the `core.ops` meta-expansions. It translates these calls directly to the equivalent C operators wrapped in overflow-handling code. The C-emitter MUST NOT emit standard function calls for these methods.

If a MIR `Call` instruction is routed to a `DefId` bearing an `@intrinsic` annotation, the C-emitter MUST intercept it:
1. **Arithmetic Intrinsics** (e.g., `"+"`, `"-"`): Emit the raw C expression `(lhs + rhs)`, wrapped in the explicit runtime overflow-checking logic.
2. **Bitwise/Comparative Intrinsics** (e.g., `"<<"`, `"<"`): Emit the raw C equivalent `(lhs < rhs)`.
3. **The `@borrowstrip` Annotation:** If the intercepted function is ALSO annotated with `@borrowstrip`, the C-emitter modifies the arguments at the call site before emitting the C code.
   - If the MIR argument is a direct borrow (e.g., `ref x`), strip the `ref` and emit the underlying value `x` directly into the C operator. It does **not** emit `*(&x == &y)`. This guarantees primitives are operated on strictly by-value in the generated C, avoiding pointer overhead.
   - If the argument is an opaque reference variable (an `int32_t* p` passed down from a generic function), dereference it `(*p)`.
4. **Architectural Intrinsics:** Intercept `@intrinsic("mut_bypass_new")` and lower it to a direct, zero-overhead C struct initialization: `(aster_MutBypass_T_t){ ._inner = value }`. Intercept `@intrinsic("aster_await_cancellation")`—rather than emitting a standard function call, lower it into a state machine yield (`return 1; /* PENDING */`) that polls the executor until the background task is destroyed.

You must comprehensively audit `core.ops.impls.aster` and ensure **every single** intrinsic string dynamically generated by `meta fun` is explicitly handled in your C-emitter's interception table. There is no fallback.

### 17.21 `main` Entry Point Wrapper (§14.7)

When compiling an executable, the C compiler produces an `aster_main_wrapper.c` containing the actual OS entry point. It constructs the Aster span structure from the C `argv` strings, validates them, and hands them off.

```c
#define ASTER_EXECUTOR_IMPL
#include "aster_executor.h"

// Forward declare the mangled user's main function
extern void _aster_main_MANGLE(aster_span_text_t args);

int main(int argc, char** argv) {
    // Convert OS args into the required Aster text structs.
    // To prevent stack overflow attacks on systems with massive argument lists (e.g., via xargs),
    // we use stack allocation for reasonable sizes and fallback to the heap for large lists.
    aster_text_t* _arg_texts;
    uint8_t _needs_free = 0;

    if (argc <= 256) {
        _arg_texts = (aster_text_t*)alloca(sizeof(aster_text_t) * (size_t)argc);
    } else {
        _arg_texts = (aster_text_t*)malloc(sizeof(aster_text_t) * (size_t)argc);
        if (!_arg_texts) abort(); // Out of memory
        _needs_free = 1;
    }

    for (int i = 0; i < argc; i++) {
        size_t len = strlen((const char*)argv[i]);
        _arg_texts[i].data_ptr = (uint8_t*)argv[i];
        _arg_texts[i].len = len;
    }

    // Construct the final span
    aster_span_text_t _args = { _arg_texts, (size_t)argc };

    // Invoke user's code
    _aster_main_MANGLE(_args);

    aster_executor_shutdown();
    if (_needs_free) free(_arg_texts);
    return 0; // Return value translation emitted conditionally based on user's main signature.
}
```

### 17.22 Range Expressions

Primitive loops and slices across Ranges are lowered directly into raw integer tracking variables inside the MIR CFG. For variables explicitly bound to the `Range` or `RangeInclusive` type:

```c
// Aster: 0..10
typedef struct { size_t start; size_t finish; } aster_Range_t;
aster_Range_t _r = { 0, 10 };

// Aster: 0..=10
typedef struct { size_t start; size_t finish_inclusive; } aster_RangeInclusive_t;
```

### 17.23 Tuples

```c
// Aster: (I32, F64)
typedef struct { int32_t _0; double _1; } _tuple_I32_F64_t;
```
1-tuple `(x,)` has the same layout as the inner type. Tuple access by index `t.0` → `t._0`.

### 17.24 Pattern Matching Lowering

Pattern matching is completely lowered to MIR conditional branches and tag checks. The C-emitter simply translates MIR `Branch` instructions into C `if/else` and `goto` statements.

**Structural View match:** Because `Text` and `Bytes` compile to fat pointer structs, they cannot be checked via simple register comparison. MIR lowers `match` branches operating on `Text` or `Bytes` into conditional jumps utilizing `memcmp` or equivalent structural boundary evaluation to satisfy structural value equality (§7.9).

### 17.25 `opaque type`

```c
// Aster: opaque type FileHandle  — in its defining module:
typedef struct { uint64_t _fd; } aster_FileHandle_t;

// In external modules: The opaque barrier is upheld by emitting an incomplete C type:
typedef struct aster_FileHandle_s aster_FileHandle_t;
```

### 17.26 Runtime Reflection Metadata

Section 11.10 mandates that if a type is cast to a runtime existential (`any Interface`) or is annotated with `@derive(RuntimeInfo)`, the compiler must emit reflection metadata into the compiled binary. `phase10_codegen_c/CVtableBuilder.ts` generates static, read-only C `struct` representations (placed in `.rodata`) that map to the memory layout of the `TypeInfo` and `Field` opaque types defined in `core.meta.ast.aster`. When `Type::info()` is invoked in runtime code (as opposed to compile-time meta code), the C-emitter lowers the invocation into a direct pointer reference to these statically emitted structs.

---

## 18. AMU Format and Incremental Build System

To guarantee perfect compliance with §14.2, §14.3, and §14.4 of the Language Specification, the compiler driver reads and writes the binary `.amu` files using the strict layout detailed below.

### 18.1 Standalone AMU Architecture

The AMU reader and writer are designed as a **completely standalone serialization layer** (`amu/AmuFormat.ts`, `AmuReader.ts`, `AmuWriter.ts`).
- It does not depend on compiler phase states or AST structures.
- It operates strictly on plain TypeScript interface schemas (`AmuFormat`) representing the relational binary structures.
- The rest of the compiler is built to consume `AmuFormat` records directly. When the Query Engine needs external definitions, it queries the `AmuReader` instance. When the pipeline finishes, it dumps its un-monomorphized generic state into `AmuWriter`.

### 18.2 Binary Layout Specification (Little-Endian)

#### Section 0: File Header (44 Bytes)
| Byte Offset | Size (Bytes) | Type | Field Name | Description |
|---|---|---|---|---|
| `0x00` | 4 | `char[4]` | `magic` | Must be exactly `0x41 0x4D 0x55 0x00` (`"AMU\0"`) |
| `0x04` | 4 | `uint32` | `version` | Compiler compatibility version |
| `0x08` | 8 | `uint64` | `module_hash` | The Package Identity Hash (Merkle root lock) |
| `0x10` | 4 | `uint32` | `sec1_offset` | Byte offset to Section 1 (String Pool) |
| `0x14` | 4 | `uint32` | `sec2_offset` | Byte offset to Section 2 (Dependency Manifest) |
| `0x18` | 4 | `uint32` | `sec2b_offset`| Byte offset to the Foreign Symbol Table |
| `0x1C` | 4 | `uint32` | `sec3_offset` | Byte offset to Section 3 (Exports) |
| `0x20` | 4 | `uint32` | `sec4_offset` | Byte offset to Section 4 (Conformances) |
| `0x24` | 4 | `uint32` | `sec5_offset` | Byte offset to Section 5 (Typed IR Blocks) |
| `0x28` | 4 | `uint32` | `sec6_offset` | Byte offset to Section 6 (Query Dependency Graph) |

*Note on Scale Limitations: Because section offsets utilize `uint32`, a single `.amu` file cannot mathematically exceed 4GB. This is an intentional architectural ceiling; libraries exceeding 4GB of canonical IR must be split into multiple modules.*

#### Section 1: String and Identifier Pool
A contiguous array of null-terminated (`\0`) UTF-8 strings.
- **Rule of Determinism:** The string pool must be completely deduplicated and sorted alphabetically before writing.
- **Addressing:** A `StringIndex` is a `uint32` representing the raw byte offset of the string *relative to the start of Section 1*.

#### Section 2: Dependency Manifest
A flat, packed array. Each entry is **12 bytes**:
- `0x00` (8 bytes): `Dependency Hash` (`uint64`) - The required SRI lock for this dependency.
- `0x08` (4 bytes): `Path StringIndex` (`uint32`)

#### Foreign Symbol Table (Embedded adjacent to Section 2)
A flat, packed array that pairs a dependency with a remote Canonical ID. Each entry is **8 bytes**:
- `0x00` (4 bytes): `Dependency Manifest Index` (`uint32`)
- `0x04` (4 bytes): `Remote Canonical ID` (`uint32`)

#### Section 3: Export Interface (Signatures)
A flat, packed array. Each entry is **25 bytes**:
- `0x00` (4 bytes): `Canonical ID` (`uint32`)
- `0x04` (1 byte):  `Item Kind` (`uint8`)
- `0x05` (4 bytes): `Name StringIndex` (`uint32`)
- `0x09` (8 bytes): `Signature Hash` (`uint64`)
- `0x11` (4 bytes): `Signature Offset` (`uint32`) (Offset into Section 5 for the serialized bounds/types API contract)
- `0x15` (4 bytes): `IR Block Offset` (`uint32`) (Offset into Section 5 for executable MIR logic)

**Sentinel Rule:** If an item is fully compiled into the target object (`.o`) file and does not require deferred monomorphization, its `IR Block Offset` is strictly written as `0xFFFFFFFF`.
- **Exception:** Functions marked `const fun` or `meta fun` must ALWAYS serialize their MIR blocks into Section 5 to enable Compile-Time Function Evaluation in downstream modules, even if they are fully compiled into the target `.o` file.
- **Exception (Items):** Every `const` and `static` item must ALWAYS serialize its initializer as an IR block bound to the item's own Section 3 export (the same zero-parameter body `ctfe_eval` executes for the item). A downstream module without upstream source then evaluates the item's value from Section 5 — including a private item referenced from a serialized generic or `@inline` body — even when the item is materialized in the target `.o` file.

#### Section 4: Conformance Manifest (Witness Tables)
A flat, packed array. Each entry is **40 bytes**:
- `0x00` (4 bytes):  `Target Type ID` (`uint32`)
- `0x04` (4 bytes):  `Interface ID` (`uint32`)
- `0x08` (16 bytes): `Witness UUID` (`uint8[16]`)
- `0x18` (8 bytes):  `IR Hash` (`uint64`)
- `0x20` (4 bytes):  `Signature Offset` (`uint32`)
- `0x24` (4 bytes):  `IR Block Offset` (`uint32`)

**Sentinel Rule:** The exact same `0xFFFFFFFF` sentinel rule applies to `IR Block Offset` here if the conformance methods are fully materialized in the `.o` file.

#### Section 5: Typed IR Blocks
Contiguous, sequentially packed binary representations of the intermediate representation (MIR) nodes.
**Contents (§14.3.1):** This section contains the actual executable logic for `const fun`, `meta fun`, generic functions awaiting monomorphization, explicitly `@inline` functions, AND the initializer of every `const` and `static` item.
- Each distinct IR block begins with a `uint32` length prefix specifying the number of serialized instruction bytes.
- **Node Structure:** Instructions are stored as flat arrays of fixed-width MIR nodes. To accommodate instructions requiring variadic operands, the primary instruction node encodes an overflow count, dictating that it strictly consumes the subsequent $N$ contiguous nodes.
- **Linkage:** Function calls and type references are strictly linked using Canonical IDs (`uint32`). The 32-bit integer space is explicitly partitioned via bit-masking to denote origin: Intrinsic Space (compiler primitives), Local Space (index into Section 3), and Foreign Space (index into the Foreign Symbol Table).

#### Section 6: Query Dependency Graph (Fine-Grained Invalidation Edges)
To preserve fine-grained sub-file invalidation across cold CLI boots, this section stores the exact inter-item query demands recorded during compilation. It is a flat, packed array of edge records. Each entry is **8 bytes**:
- `0x00` (4 bytes): `Caller Canonical ID` (`uint32`)
- `0x04` (4 bytes): `Demanded Canonical ID` (`uint32`)
- **Usage:** On a cold boot, the `CacheManager` parses this section to reconstruct the reverse-dependency DAG in memory, allowing it to invalidate only the specific downstream functions that demanded a changed upstream signature.

### 18.3 Memory-Mapped Implementation in Node.js

The Spec §14.3 demands that `.amu` loading incurs *zero deserialization object-allocation overhead*. Because this is a TypeScript project, the `AmuReader.ts` simulates native `mmap` performance:
- When a dependency package is loaded, `AmuReader.ts` reads the `.amu` binary directly into a single Node.js `Buffer`.
- It wraps the `Buffer` in a native `DataView`.
- All identifier resolutions, export queries, and Conformance Environment (Σ) searches are executed directly over the `DataView` via zero-allocation byte math (e.g., `dataView.getUint32(offset)`), searching the sorted arrays via binary search.
- **Strict Bypassing:** The reader MUST NOT parse the entire `.amu` file into a JSON-like TypeScript object tree. It only deserializes a specific MIR Block (Section 5) on-demand when the Query Engine actively executes `monomorphize`, `ctfe_eval`, or `expand_macro` queries over it.

### 18.4 Determinism Enforcement

To fulfill the rigorous reproducibility constraints (§14.4), `AmuWriter.ts` ensures:
- The string pool is canonically sorted.
- The exported declarations in Section 3 and conformances in Section 4 are explicitly sorted by `Canonical ID` prior to binary emission, preventing hash fluctuations caused by iterating over unordered V8 Maps.

### 18.5 Incremental Build Evaluation (`CacheManager.ts`)

Because Aster uses a Demand-Driven Query Architecture, the `.amu` binary inherently acts as a serialized query cache. It is **always** generated for compiled packages and **always** consumed on subsequent runs.
1. **Query Interception:** When queries are demanded for a dependency, `CacheManager` checks `.aster-cache/<Package_Hash>/`. If a valid `.amu` exists, it intercepts the queries instantly:
   - `resolve_module` reads **Sections 0, 1, and 2** to verify SRI locks and populate the identifier string pool.
   - `signature_of` reads **Sections 3 and 4** to resolve type boundaries.
   - `mir_of` reads **Section 5** to deserialize executable bytecode.
   This perfectly bypasses parsing, name binding, and typechecking for cached dependencies.
2. **Cache Priming:** If the AMU is missing or dirty (e.g., SRI hash mismatch), the query executes normally from source. Upon completion of the aggregate `mir_of_module(ModuleId)` query, `CacheManager` automatically serializes the newly generated generic MIR, signatures, and strings into a full 6-section `.amu` file so it is ready for the next run or downstream dependents.
3. **Phase Pruning:** When a module recompiles, the driver compares the newly generated AMU block signatures against the previously cached version's headers.
4. **Signature Diffing:** If Section 3 (Exports) or Section 4 (Witness UUIDs) changed, downstream dependencies specifically querying those `DefId` signatures are invalidated, forcing their dependent queries to rerun.
5. **IR-Only Diffing:** If only an internal `IR Block Offset` hash changes (such as optimizing a local loop), the `signature_of` query result remains identical. Consequently, downstream modules dependent only on the signature are completely bypassed. The driver skips all AST/MIR queries for the downstream modules and only re-invokes the system linker to merge the newly emitted `.o` files, drastically saving compilation time.

### 18.5.1 DAG Registration and Cold-Boot Persistence

The Sub-File Partial Invalidation logic (described in §14.3.2) is powered by the explicit dependency edges captured by `QueryContext.demand()`. To ensure this works both in resident watch-mode and across cold CLI invocations, the compiler maintains and serializes this DAG.

1. **Edge Recording:** During compilation, whenever `ctx.demand("signature_of", B)` is called from within the execution of `typecheck_body(A)`, the `CacheManager` records a directed edge in memory: `A -> depends_on -> B`.
2. **Serialization:** When `mir_of_module` completes and `AmuWriter.ts` generates the `.amu` file, it dumps these recorded edges into **Section 6 (Query Dependency Graph)**.
3. **Cold-Boot Reconstruction:** When the developer modifies a file and re-triggers the build from a cold boot, the `AmuReader` immediately loads Section 6 from all cached `.amu` files to reconstruct the global reverse-dependency DAG in Node.js memory.
4. **Invalidation Propagation:** The `CacheManager` diffs the new `signature_of(B)` hash against the cached version. If it has changed, it traverses the reconstructed DAG in reverse, actively invalidating the cache entries for `typecheck_body(A)` and forcing `A` to be re-evaluated.
5. **Stable Boundaries:** If the internal MIR of `B` changes, but `signature_of(B)` remains identical, the DAG traversal naturally stops at `B`. `typecheck_body(A)` is never invalidated, safely bypassing recompilation of downstream modules.

---

## 19. Name Mangling Scheme

All generated C identifiers use a deterministic mangling scheme to avoid collisions:

```
_aster_<module_path>__<item_name>[__<type_args>][__W<witness_uuid_short>]
```

Examples:
- `core::maybe::Maybe_some` → `_aster_core__maybe__Maybe_some`
- `fn add[I32]` → `_aster_mymod__add__I32`
- `conform HashMap[String] to Hash` with witness UUID `a1b2c3d4` → `_aster_mymod__HashMap_String__Wa1b2c3d4`

**Rules (`CMangler.ts`):**
- Module path separators (`::` or `.`) → double underscore `__`
- Generic arguments: `_` followed by canonical type name
- Witness UUID: `__W` followed by 8 hex digits (truncated SHA-256 of the full UUID)
- All output names are strictly ASCII; any Aster identifier with non-ASCII characters is hashed to an ASCII digest.
- The mangling is deterministic: identical inputs always produce identical outputs.
- Monomorphized instances of the same function with different type arguments produce different mangled names.

---

## 20. Test Harness and CI Strategy

### 20.1 Test Cases

Five test programs are provided in `src/libaster/test/`:

| Program | Expected Result | What it validates |
|---|---|---|
| `comprehensive_good_code` | Compiles and links successfully | All language features used correctly |
| `comprehensive_good_code_part_two` | Compiles and links successfully | Additional coverage of spec features |
| `guessing_game` | Compiles and links successfully | Standard I/O, control flow, loops, and POSIX FFI execution |
| `const_fun_quick_test` | Compiles and links successfully | Standard I/O, constant evaluation |
| `comprehensive_bad_code` | Compiler emits individual errors in all the places it should at any given time | Rejection of spec-violating code |

The exact content of these programs is deliberately subject to change. Good programs must produce a runnable binary that exits with code 0. The bad code test should produce the same number of diagnostics as actual individual errors present in the code at any given time.

### 20.2 Test Runner (`src/compiler/test_runner.ts`)

```typescript
async function runTests(): Promise<void> {
  const results: TestResult[] = []

  for (const name of ["comprehensive_good_code", "comprehensive_good_code_part_two", "guessing_game", "const_fun_quick_test"]) {
    // Standard execution
    const r = await compileAndRun(`src/libaster/test/${name}/package.manifest`)
    results.push({ name, passed: r.exitCode === 0 && r.diagnosticErrors === 0 })
  }

  // Bad code requires structured diagnostic validation via --format json
  const badR = await compile(`src/libaster/test/comprehensive_bad_code/package.manifest`, ["--format", "json", "--max-errors", "100"])

  // Validate that the compiler successfully collected multiple distinct errors across the file
  // without halting on the very first syntax or type error.
  const diagnostics = JSON.parse(badR.stdout);
  const errorCount = diagnostics.filter(d => d.severity === "error" || d.severity === "fatal").length;

  results.push({ name: "comprehensive_bad_code", passed: badR.exitCode !== 0 && errorCount > 1 })

  printSummary(results)
  process.exit(results.every(r => r.passed) ? 0 : 1)
}
```

### 20.3 Regression Test Isolation

The test harness must work correctly regardless of changes to the specific content of the test programs. The only invariants are:
- Good programs: zero error diagnostics, binary exit code 0.
- Bad program: at least one error diagnostic.

### 20.4 Adding Unit Tests for Compiler Phases

Each query provider should have unit tests covering:
- **Lexer:** All token kinds, all escape sequences, newline significance rules, UTF-8 rejection, NFC normalization.
- **Parser:** All grammar productions, error recovery, precedence climbing edge cases.
- **Type checker:** Every rule from §13, especially the three permitted coercions, the `if` unification rules, and linear type checking.
- **Borrow checker:** Core invalidation scenarios, `depends` elision, async yield safety.
- **LSWR:** Single match, ambiguity error, `using conform` disambiguation.
- **Codegen:** Spot-check that specific Aster snippets produce the expected C output patterns.

---

---

## 21. Aster Transpiler Studio (UI Architecture)

### 21.1 The "Absolute Airgap" Principle

The transpiler project includes a web-based IDE frontend (the "Studio"), configured via `package.json` with React, Vite, Tailwind CSS, and Express. To maintain strict alignment with the "Self-Hosting Readiness" and "C is the New Assembly" principles, the core transpiler remains completely airgapped from the UI.

**Rule:** The compiler codebase (`src/compiler/`) must never import, reference, or acknowledge the existence of React, Express, Vite, or the DOM. It remains a pure, CLI-first pipeline. The UI acts strictly as an out-of-process consumer of the CLI.

### 21.2 Directory Structure Isolation

The repository layout isolates the Studio components, keeping them structurally isolated from the compiler:

```
workspaceroot/
└── src/
    ├── compiler/             ← The pure compiler CLI (airgapped)
    ├── server/               ← Express API backend
    │   └── StudioServer.ts   ← Child process orchestrator
    └── ui/                   ← React/Vite Frontend
        ├── components/
        └── App.tsx
```

### 21.3 Integration Mechanism: Out-of-Process Execution

The Studio UI integrates with the transpiler exclusively by spawning the CLI pipeline as an external process.

1. **Submission:** The React frontend (`src/ui/`) collects the user's source code and sends it via HTTP POST to the Express server (`src/server/`).
2. **Ephemeral Workspace:** The Express server writes the received source code to an ephemeral, temporary directory on disk.
3. **CLI Invocation:** The server invokes the transpiler CLI using Node's `child_process.spawn`:
   ```bash
   tsx src/compiler/main.ts build <temp_dir>/main.aster --emit c --format json
   ```
4. **Structured Output:** The server captures the CLI's `stdout` and `stderr`. If the compilation succeeds, it reads the generated C code from the disk. If it fails, it parses the structured diagnostics.
5. **Response:** The server returns a standardized JSON payload back to the React UI containing the generated C code, the emitted AMU format, and any localized diagnostics to be rendered in the browser editor.

### 21.4 CLI Requirements for Studio Support

To facilitate the UI without polluting the compiler architecture, the `asterc` CLI supports machine-readable output modes:

- **`--format json`**: When this flag is provided, the CLI driver suppresses human-readable terminal output and instead prints an array of JSON objects to `stdout`. Each object represents a `Diagnostic` or phase completion status.
- **`--emit ast-json`** / **`--emit ir-json`**: The CLI is capable of serializing its internal intermediate representations (like the Raw AST or the `MonoIr`) to JSON and dumping them to stdout.

This architecture guarantees that the UI remains a decoupled visualization tool, while the transpiler remains a rigorous, specification-compliant CLI tool ready for eventual self-hosting.

---

## 22. Appendix A: Checklist of All Specification Sections

| Spec Section | Phase | Status Tracking |
|---|---|---|
| §3.5 Unicode identifiers (UAX#31, NFC, UTS#39) | Phase 2 | Checked |
| §3.6 Lexical details, grammar, newline significance | Phase 2–2 | Checked |
| §4.1 Primitive types and implicit prelude | Phase 5, Phase 7 | Checked |
| §4.2 Composite types | Phase 5, Phase 7 | Checked |
| §4.3 Nominal types | Phase 5, Phase 7 | Checked |
| §4.4 Type equality rules | Phase 5, Phase 7 | Checked |
| §4.5 Structural records, open/closed, `...` vs `..` | Phase 5, Phase 7 | Checked |
| §4.6 Namespaces and resolution | Phase 4 | Checked |
| §4.7 Core type theory: no subtyping, 3 coercions, HKT, bidirectional inference | Phase 7 | Checked |
| §5.1–5.2 Local bindings, move semantics, partial moves, @derive(Copy) | Phase 7–8 | Checked |
| §5.3 Borrowing, `ref`/`mut` | Phase 8 | Checked |
| §6.1–6.3 Scopes, modules, const/static | Phase 4, Phase 6 | Checked |
| §6.4 Functions, default args, const fun | Phase 5, Phase 7 | Checked |
| §6.4.1 const fun rules, CTFE | Phase 6 | Checked |
| §6.5 Structs, defaults, borrow capture | Phase 5, Phase 7, Phase 8 | Checked |
| §6.6 Enums, variant types, injection, niche optimization | Phase 5, Phase 10 | Checked |
| §6.7 Unions | Phase 5, Phase 10 | Checked |
| §6.8 Type aliases, opaque types | Phase 5, Phase 10 | Checked |
| §6.9 Interfaces, object safety, GATs, `Self` | Phase 5, Phase 7 | Checked |
| §6.9.1 Interface intersection | Phase 7, Phase 10 | Checked |
| §6.9.2 Existential borrow semantics | Phase 8 | Checked |
| §6.10 Conformance, implicit generic inheritance, LSWR intro | Phase 9 | Checked |
| §6.11 Extension blocks, nested types | Phase 4, Phase 5, Phase 7 | Checked |
| §6.12 FFI extern | Phase 5, Phase 10 | Checked |
| §6.13 Delegation | Phase 5, Phase 7 | Checked |
| §7.1 if, pattern-binding condition, unification rules | Phase 7, Phase 10 | Checked |
| §7.2 match, exhaustiveness, guards, case order | Phase 7, Phase 10 | Checked |
| §7.2.1 Flow typing, `is` operator | Phase 7, Phase 10 | Checked |
| §7.3 Loops, loop as expression, else branch | Phase 7, Phase 10 | Checked |
| §7.3.1–7.3.3 for desugaring, primitive lowering, streaming iterators | Phase 7, Phase 10 | Checked |
| §7.4 defer | Phase 7, Phase 10 | Checked |
| §7.5 Pattern bindings, move/ref/mut modes | Phase 7, Phase 8 | Checked |
| §7.6 raise/handle/try, effect checking | Phase 7, Phase 10 | Checked |
| §7.6.1 panic, unwinding, linear type exemption | Phase 7, Phase 10 | Checked |
| §7.7 Arithmetic, overflow, wrapping, operator overloading | Phase 7, Phase 10 | Checked |
| §7.8 Subscript, slicing, failable indexing | Phase 7, Phase 10 | Checked |
| §7.9 Comparison, ordering | Phase 7 | Checked |
| §7.10 Pipeline operator | Phase 3 (syntactic) | Checked |
| §8.1 Parameter passing, borrow insertion | Phase 7 | Checked |
| §8.1.1 Depends, elision rules | Phase 8 | Checked |
| §8.2 Closures, capture modes | Phase 7, Phase 9, Phase 10 | Checked |
| §8.3 Methods, call sugar | Phase 7 | Checked |
| §8.4 Overloading forbidden | Phase 7 | Checked |
| §8.5 View conversions | Phase 7 | Checked |
| §8.6 Context parameters, `given`/`with` | Phase 7, Phase 10 | Checked |
| §9.1 Safe code guarantees | All phases | Checked |
| §9.2 Deterministic destruction | Phase 8, Phase 10 | Checked |
| §9.3 Raw pointers, unsafe | Phase 7, Phase 10 | Checked |
| §9.4 Storage placement | Phase 10 | Checked |
| §9.5 Borrow inference | Phase 8 | Checked |
| §9.6 MutBypass | Phase 7, Phase 8, Phase 10 | Checked |
| §9.7 Borrow formalism (loans, origins, places) | Phase 8 | Checked |
| §11.1 Generic functions and where | Phase 7, Phase 9 | Checked |
| §11.2 Where clauses, decidability | Phase 7, Phase 9 | Checked |
| §11.3 Associated types, GATs | Phase 5, Phase 7 | Checked |
| §11.4 LSWR, Conformance Environment Σ, Witness Stamping | Phase 9 | Checked |
| §11.5 Meta phase separation | Phase 6 | Checked |
| §11.6 Typed AST API, quote/unquote | Phase 6 | Checked |
| §11.7 Hygiene, resolution contexts | Phase 6 | Checked |
| §11.8 Meta recursion | Phase 6 | Checked |
| §11.9 Type-level computation via meta | Phase 6 | Checked |
| §11.10 Reflection, @derive(RuntimeInfo) | Phase 5, Phase 10 | Checked |
| §12.1 async fun, Task[T], await, spawn | Phase 7, Phase 10 | Checked |
| §12.2 Scoped spawning, async borrow safety | Phase 8 | Checked |
| §12.2.1 Linear anti-leak boundary | Phase 7, Phase 8 | Checked |
| §12.3 Cancellation, CancelShield | Phase 7, Phase 10 | Checked |
| §12.4 Actor interoperability | Phase 7 | Checked |
| §12.5 unsafe_detach, detach boundary | Phase 7, Phase 10 | Checked |
| §12.6 Async borrow interaction formalism | Phase 8 | Checked |
| §12.7 Compiler-runtime ABI contract (executor hooks) | Phase 10 | Checked |
| §13.1 unsafe blocks | Phase 7, Phase 10 | Checked |
| §13.2 Layout annotations (@repr, @inline, @intrinsic, etc.) | Phase 5, Phase 10 | Checked |
| §13.3 Foreign functions | Phase 5, Phase 10 | Checked |
| §14.1 Compilation phases (10-stage model mapped to 11 compiler milestones) | All | Checked |
| §14.2 AMU, incremental builds | Phase 4, Cache, AMU | Checked |
| §14.3 AMU binary format | AMU | Checked |
| §14.4 Determinism and reproducibility | All phases | Checked |
| §14.5 Diagnostics, tooling obligations | Driver | Checked |
| §14.6 Package manifest, Namespace Firewall | Phase 1 | Checked |
| §14.6.5 Manifest creation, hashing, load-time validation | Phase 1 | Checked |
| §14.7 main entry point, OS handoff | Phase 10 | Checked |