# Aster `dev` Review: Concrete Next-Step Task List

## Scope and evidence

- **Source:** the attached conversation log containing the October 30–31, 2026 reviews of `slightlyoutofphase/Aster`.
- **Reviewed revision:** `71df92e2b14d3191c64979b54a38d3a2fb919ab9` on `dev`.
- **Checkout when this list was created:** `main` at `5d921c06a018e1ad44c3804b585283308498248f`, which is an ancestor of the reviewed revision and has materially older AMU and code-generation code. The reviewed `scripts/test-amu-roundtrip.ts` and `scripts/benchmark-borrow.ts` are absent from that `main` checkout.
- **Evidence limit:** the reviews were static and did not independently run the suite. The user-reported locally passing suite is a baseline, not proof that every reviewed finding still applies to a newer revision.
- **Classification used below:** **A** = justified language/format extension to document; **B** = justified compiler-engineering extension to document; **C** = implementation deviation to fix; **D** = test or documentation defect; **I** = investigation needed before classifying.

Check an item only when its stated afterwards condition and verification evidence exist. File references and line-independent findings describe the reviewed `dev` revision unless a task explicitly says otherwise; Task 1 establishes the execution baseline.

## Baseline

### 1. Revalidate the review against the intended execution branch

- [ ] **Current thing to change or fix:** Select the intended `dev` baseline—the reviewed commit or its current successor—check it out, run the full local suite and standalone AMU round-trip utility, and record which findings below are confirmed, already resolved, or not applicable before implementing them.
- **Reason why:** The log reviewed `71df92e`, while this document was created from the older `main` revision `5d921c0`. Implementing directly from the log without rebasing its findings could fix stale code, miss newer regressions, or reference scripts that do not exist on the selected branch.
- **What state should be afterwards:** The baseline commit, commands, and actual test results are recorded; every review finding has current-source evidence and a disposition; subsequent tasks target that named baseline rather than assumed line numbers or stale behavior.

## P0 — Correct portable metadata and fail-closed behavior

### 2. Preserve existential associated-type bounds in AMU metadata (C)

- [ ] **Current thing to change or fix:** Extend `AmuTypeNode.Any` in `src/compiler/amu/AmuFormat.ts` to carry canonicalized associated-type bindings, including associated-type identity, generic arguments, and bound types. Update the AMU writer, reader, remapping logic, and `QueryOrchestrator.amuTypeNodeToTypeRepr`; coordinate one deliberate format-version bump with Task 3 and add round-trip coverage.
- **Reason why:** Source resolution populates `TypeRepr.Any.assocBounds`, but the reviewed AMU schema serialized only interfaces and reconstruction explicitly produced `assocBounds: []`. Those bounds can affect type equality, type checking, object safety, and valid operations on imported values, so a signature hash cannot compensate for losing the constraints themselves.
- **What state should be afterwards:** A bounded existential such as `any Sequence where Element == U8` survives AMU serialization with all constraints intact; source-backed and AMU-only consumers resolve equivalent types and diagnostics; older formats are explicitly accepted with proven semantics or rejected by version rules; the language specification's semantic requirement is not weakened.

### 3. Reconstruct associated-type witness bindings from AMUs (C)

- [ ] **Current thing to change or fix:** Extend conformance/witness metadata and the replay path in `src/compiler/phase5_signature_type/SignatureCheck.ts` so AMU-backed synthetic witnesses retain the selected witness identity, generic substitutions, and resolved associated-type bindings needed for projection. Share the versioned format change with Task 2 and add a multi-package regression containing an interface with an associated type, a concrete conformance, a bounded existential, and a source-free consumer.
- **Reason why:** The reviewed fail-closed path could report `E0902` because an AMU-replay witness carried no source-resolved associated-type bindings. Rejecting an unresolved projection is safer than inventing one, but valid cross-package generic code still requires sufficient portable metadata.
- **What state should be afterwards:** The source-free consumer resolves the same associated types, diagnostics, and runtime behavior as the source-backed build; valid projections do not fail merely because a witness came from an AMU; genuinely missing or malformed metadata still produces a deterministic structured error.

### 4. Reject malformed AMU item kinds and invalid structures (C)

- [ ] **Current thing to change or fix:** Replace every reviewed `itemKind === undefined ? "function"` fallback in `src/compiler/amu/AmuReader.ts` with a structured AMU error. Before trusting an AMU, validate section offsets, record strides, buffer bounds, and permitted enum values, and add malformed-kind, truncation, out-of-range-offset, and invalid-stride tests.
- **Reason why:** An unrecognized item-kind byte is evidence of malformed or incompatible metadata, not evidence that a declaration is a function. Silent substitution can make a corrupt cache look valid and send subsequent compilation down the wrong semantic path.
- **What state should be afterwards:** Unknown enums and structurally invalid records are rejected deterministically before use; no malformed input is silently reinterpreted as a valid declaration; valid current-format AMUs continue to load; regression tests prove each rejection path.

### 5. Remove name-based recovery of nominal AMU identities (C candidate)

- [ ] **Current thing to change or fix:** Audit all current-format producers of nominal references, then remove the name-search fallback through `QueryOrchestrator.remapNominalDefId` and `amuTypeNodeToTypeRepr`. Require partitioned canonical identities and return a deterministic error for missing or malformed identity; add a regression with identical declaration names in different modules or packages.
- **Reason why:** Name repair conflicts with the canonical-only portable identity model and can select the wrong declaration. The review did not prove that normally generated version-11 AMUs were corrupted, so the producer audit must come first rather than assuming an active failure.
- **What state should be afterwards:** Current-format AMUs resolve nominal declarations only through canonical identity; duplicate names cannot cross-resolve; malformed references fail closed; the audit records why every valid producer needs no legacy name fallback.

### 6. Prove that process-local DefIds are not portable identity (I)

- [ ] **Current thing to change or fix:** Trace `amuLocalToSessionDefId`, `sessionDefIdForAmuLocalExport`, and AMU-backed `DefTable.allocDefId` calls in `QueryOrchestrator.ts`. Identify any use of session handles or allocation order as authoritative portable identity, remove only confirmed dependencies, and exercise resolution under separate compiler processes with different allocation orders.
- **Reason why:** Process-local handles may be legitimate adapters for APIs that require `DefId`; their existence alone is not a demonstrated defect. Treating them as portable identity, or allowing allocation order to change resolution, IR, or symbols, would break source-free linkage and reproducibility.
- **What state should be afterwards:** A written identity trace shows that canonical IDs alone determine portable resolution and emitted symbols; session handles are confined to internal adaptation; separate-process source-free tests produce equivalent results regardless of handle allocation order, or every confirmed dependence has been removed.

### 7. Make the standalone AMU round-trip utility read from disk (D)

- [ ] **Current thing to change or fix:** On the reviewed `dev` baseline, change `scripts/test-amu-roundtrip.ts` to construct its second-phase reader from `readFileSync(outPath)` and explicitly compare the persisted bytes with the serialized bytes. Retain the separate in-memory structural self-test and add a corrupted-file negative check; use Task 1 to determine how this utility maps onto the selected branch.
- **Reason why:** The reviewed utility wrote `outPath` but constructed `AmuReader` from the original in-memory buffer, so its claimed on-disk verification could pass without reading the file at all.
- **What state should be afterwards:** The utility genuinely rereads and validates persisted bytes and headers, detects corrupted or truncated files, retains its valid in-memory coverage, and passes through `npm run test:amu-roundtrip` on the selected baseline.

## P1 — Reconcile normative contracts and implementation documentation

### 8. Formalize the versioned 29-byte AMU Section 3 contract (A/D)

- [ ] **Current thing to change or fix:** On the reviewed `dev` baseline, retain the 29-byte version-7+ export record rather than reverting it. Update language specification §14.3.1, master plan §18.2, `AmuFormat.ts` comments/constants, and format tests with the exact `moduleNamespaceStringIndex` offset `0x09`, shifted subsequent offsets, version-compatibility rules, and invalid-data rejection. Document the associated-type additions from Tasks 2–3 in the same versioned contract, and clarify that private entries needed by serialized MIR do not confer source-language import visibility.
- **Reason why:** The extra namespace identity is necessary to reconstruct correctly mangled C references from source-free dependencies, while the reviewed specification, plan, and overview comment still described 25 bytes. The public import interface and the set of identities required by portable MIR are related but not identical.
- **What state should be afterwards:** Normative documents, constants, writer, reader, and tests describe one complete versioned layout; namespace-qualified source-free symbols resolve correctly; visibility tests distinguish serialized identity from importability; no semantic loss is legitimized merely by documenting it.

### 9. Make AMU loading and reproducibility requirements precise and testable (A/D)

- [ ] **Current thing to change or fix:** Clarify specification §14.3.1 so it defines the normative binary layout and lazy-loading behavior without requiring a particular operating-system memory-mapping mechanism for the Node `Buffer`/`DataView` implementation. Clarify §14.4 so byte-for-byte reproducibility defines equivalent build conditions, including host C compiler identity and version, flags, target ABI, and relevant environment inputs.
- **Reason why:** The reviewed Node implementation decodes records from a buffer rather than directly memory-mapping the file, and object files from different native toolchains cannot be assumed byte-identical merely because Aster source is identical. The current wording obscures the actual portable contract.
- **What state should be afterwards:** The specification separates observable guarantees from implementation mechanisms; reproducibility comparisons have explicit valid inputs and boundaries; deterministic AMU requirements remain strong; Tasks 14–15 can test the contract without ambiguous toolchain assumptions.

### 10. Bring the master plan's compiler architecture up to date (B)

- [ ] **Current thing to change or fix:** Update the master plan's module map and relevant phases for `CompilerBuildStamp.ts`, `ArtifactManifest.ts`, `CtfeEvalKey.ts`, `MonomorphizeKey.ts`, `DropElaboration.ts`, `CheckedArith.ts`, `SumInjection.ts`, `CInline.ts`, `CtfeFold.ts`, `MirConstFold.ts`, `MirCleanup.ts`, `TypePositionUnquotes.ts`, and `UsingConformMasks.ts`. Specify cache-generation invalidation, native artifact recording/validation/reuse, parameterized query identity, drop and arithmetic invariants, shared sum injection, metaprogramming integration, and MIR/CTFE optimization safety and semantic-equivalence gates.
- **Reason why:** The review counted 31 compiler files absent from the plan on `dev`. These are largely justified engineering additions; deleting them or treating them as language-semantic changes would be worse than documenting their actual responsibilities.
- **What state should be afterwards:** Every significant implemented component has an accurate planned responsibility and acceptance gate; cache, artifact, lowering, and optimization invariants are explicit; the language specification changes only where observable language or portable-contract semantics actually require it.

### 11. Correct the CLI, toolchain, and test-plan documentation (B/D)

- [ ] **Current thing to change or fix:** Document `--c-opt`, compiler-family argument generation, MSVC support, and platform-specific linking in the master plan. State exactly which C guarantees the required `-fno-strict-aliasing` policy relies on for `MutBypass` without claiming that the flag alone proves absence of undefined behavior. Replace master plan §20.1–20.4's obsolete inventory and interactive `guessing_game` assumption with the actual milestone suites, exact diagnostic-region accounting, native execution, source-free/incremental tests, and link-only treatment of interactive programs.
- **Reason why:** The implementation and test harness had moved substantially beyond the plan, and imprecise aliasing or test-inventory language gives contributors the wrong acceptance criteria.
- **What state should be afterwards:** A contributor can identify the real CLI behavior, toolchain flags, test suites, and acceptance criteria from the plan; the full test orchestration and interactive-program exceptions match the documentation; no optimization flag is described as a broader safety proof than it is.

### 12. Remove obsolete `CDeclLowering` and document the active declaration pipeline (B/D)

- [ ] **Current thing to change or fix:** After Task 1 reconfirms that `src/compiler/phase10_codegen_c/CDeclLowering.ts` has no active imports or calls, delete it rather than reconnecting it. Update the master plan's Phase 10 component list, module diagram, and query/component table, plus stale references in `CCodegen.ts` and `CEmitter.ts`, to describe `CCodegen.emitSharedWorkspaceHeader()`, `emitModuleTranslationUnit()`, `CTypeLayout`, and the specialized statement/expression/async/closure lowerers.
- **Reason why:** The active workspace-wide, resolved-symbol/MIR-based pipeline already handles forward declarations, typedefs, prototypes, globals, FFI declarations, definitions, cross-module linkage, visibility, opaque types, and source-free artifacts. The older AST-driven, per-module, name-searching implementation is obsolete, not a missing feature.
- **What state should be afterwards:** No dead declaration lowerer or stale `CDeclLowering`/`CDeclLowerning` references remain; documentation points to the code that actually emits declarations; native and source-free regression results demonstrate unchanged behavior.

### 13. Add an explicit milestone for the specified LSP server (B/D)

- [ ] **Current thing to change or fix:** Add a future master-plan milestone implementing language specification §14.5.4's Language Server Protocol obligation, using `DiagnosticEngine.ts` structured spans, related traces, and quick-fix records as groundwork. Do not count the Studio UI or JSON diagnostic emitters as an LSP server.
- **Reason why:** The review found no LSP server, so the normative tooling obligation was otherwise at risk of being silently dropped or falsely marked complete.
- **What state should be afterwards:** The plan contains a scoped LSP deliverable with protocol and diagnostic acceptance criteria traced to §14.5.4; existing diagnostic infrastructure is reused where appropriate; the obligation remains visibly incomplete until the actual server is implemented and tested.

## P1 — Prove cross-process, reproducible, and native correctness

### 14. Add independent-process cold/warm/source-free equivalence and invalidation gates

- [ ] **Current thing to change or fix:** Extend `src/compiler/test_runner.ts` with an isolated temporary workspace and separate `asterc` processes. Compile real dependency AMUs, physically remove or deny dependency sources, then compile and execute the consumer; compare resolved types, full diagnostics, exit status, observable output, generated behavior, and query/interception counts. Independently test a dependency signature change that must invalidate affected callers and an implementation-only change that must preserve unaffected signature-query results, including the associated-type scenario from Tasks 2–3.
- **Reason why:** The reviewed source-free tests mostly used fresh orchestrators within one Node.js process and compared success/diagnostic counts rather than complete behavior. The Section 6 test mutated signature bytes in memory and directly invoked invalidation, so neither gate proved the full real-world rebuild sequence or exposed retained process state.
- **What state should be afterwards:** Cold, warm, and source-free invocations are semantically equivalent; dependency sources are verifiably inaccessible; invalidation is precise for both change types; existing source-access interception tests remain in force; artifacts and counters are captured as evidence.

### 15. Add byte-level artifact reproducibility as a release gate

- [ ] **Current thing to change or fix:** Add a test that builds identical inputs in different absolute directories using fresh processes and clean cache directories. Compare complete `.amu` files byte-for-byte, then compare generated C and native objects using the same pinned host C toolchain; also compare cold and cached builds and record the equivalence inputs defined in Task 9.
- **Reason why:** Specification §14.4 requires reproducible artifacts, but deterministic hash tests prove only deterministic hash computation, not that independent builds emit identical bytes.
- **What state should be afterwards:** Equivalent builds produce byte-identical AMUs and pinned-toolchain C/object artifacts across directory, process, and cache-state variations; any difference fails with an actionable diagnostic; the test evidence identifies compiler, flags, target ABI, and environment.

### 16. Run a native compiler/optimization differential matrix and sanitizers

- [ ] **Current thing to change or fix:** In appropriate external or CI environments, execute the existing non-interactive semantic programs with GCC and Clang at unoptimized and production-like `-O2` settings, and with MSVC on Windows when available; within this sandbox, compile C only with Clang as `AGENTS.md` requires. Compare observable Aster results using the production CLI's compiler-selection and platform-flag logic. Then add supported GCC/Clang sanitizer runs for deterministic destruction, partial moves, existential/interface dispatch, closure captures, unwind cleanup, and asynchronous cancellation, retaining `-fno-strict-aliasing` where the compiler contract requires it.
- **Reason why:** The reviewed primary native gate used a fixed GCC invocation without an explicit optimization level, while production supported GCC, Clang, and MSVC and defaulted native executable builds to `-O2`. TypeScript tests and unoptimized C builds cannot reveal all generated-C or optimization-sensitive defects.
- **What state should be afterwards:** Supported compiler/optimization combinations report equivalent Aster semantics; sanitizer findings are fixed or explicitly scoped with evidence; MSVC runs on Windows rather than blocking unrelated hosts; required aliasing flags remain intact.

### 17. Make native test invocation portable and production-like (D)

- [ ] **Current thing to change or fix:** Replace shell-interpolated file-path commands in `runLinkTests` with argument-vector process invocation, using `asterc build --emit bin` through the same compiler-selection and platform-flag path as the real CLI. Keep additional C-warning checks as dedicated steps and add a temporary-path case containing spaces and shell-sensitive characters.
- **Reason why:** The reviewed harness interpolated paths into shell command strings and hardcoded toolchain/static-link choices, so valid directories could be misparsed and the test path could diverge from production behavior.
- **What state should be afterwards:** Native tests run correctly from paths containing spaces or shell metacharacters without shell re-parsing; argument boundaries are preserved; the main gate exercises the production CLI path; dedicated warning checks remain independent and deterministic.

### 18. Configure online automation only after the portable gates are stable

- [ ] **Current thing to change or fix:** Add GitHub Actions with a repeatable Linux native-toolchain environment, fast lint/deterministic tests, and the full suite as the final integration gate. Add Clang and Windows/MSVC jobs on appropriate runners, and handle caches so they never bypass clean-build, source-free, or reproducibility checks.
- **Reason why:** The reviewed `dev` branch had no GitHub Actions workflow. The user's offline/online test-setup limitation was infrastructure debt, not evidence of a compiler defect, and automation should preserve the stronger gates rather than merely reproduce the old harness online.
- **What state should be afterwards:** Every relevant push and pull request receives reproducible CI results; clean and cached jobs have distinct purposes; platform-specific failures are visible on supported runners; developers can reproduce any CI failure locally with documented commands.

## P2 — Close semantic coverage, then improve measurement and maintainability

### 19. Build a requirement-by-requirement specification coverage register

- [ ] **Current thing to change or fix:** Create a coverage register from the master plan's Appendix A that links every normative requirement to its responsible implementation, positive test, relevant negative test, and end-to-end execution test. Prioritize feature interactions such as borrowed values captured by async closures, generic specialization using AMU-only witnesses, CTFE-generated types passing through layout/codegen, and cleanup under normal and exceptional control flow; classify discrepancies using the A/B/C/D/I scheme above.
- **Reason why:** A module existing and the current suite passing do not demonstrate exhaustive semantic coverage, but the absence of one visible test also does not prove a requirement is unimplemented.
- **What state should be afterwards:** Every normative requirement has linked evidence and an explicit status; confirmed gaps become scoped tasks before affected milestones are declared complete; unjustified semantic deviations are fixed in code rather than normalized in documentation.

### 20. Turn the borrow benchmark into a regression measurement tool

- [ ] **Current thing to change or fix:** On the reviewed `dev` baseline, extend `scripts/benchmark-borrow.ts` beyond best-of-two/best-of-three cold builds for two packages. Report median timings, peak memory, AMU sizes, cold-versus-warm performance, and invalidated-query counts for each source-change type, with repeatable runs and recorded toolchain/environment details.
- **Reason why:** The reviewed benchmark was too narrow to show typical performance, memory cost, artifact growth, or whether incremental invalidation remains proportional to a change.
- **What state should be afterwards:** The selected branch has a repeatable performance baseline and regression comparison covering time, memory, artifact size, cache behavior, and invalidation counts; benchmarking follows rather than competes with the correctness gates.

### 21. Decompose oversized modules only after behavior is stable

- [ ] **Current thing to change or fix:** After the correctness and coverage gates pass, extract one coherent responsibility at a time from the largest modules, including `QueryOrchestrator.ts` and `CCodegen.ts`, while preserving query interfaces and compilation behavior. For declaration emission, extract the current `CCodegen` logic into a new coherent component if needed rather than reviving `CDeclLowering.ts`.
- **Reason why:** Very large files hinder review and regression isolation, but file size alone is not a correctness defect and a broad architectural rewrite would put the newly established semantic gates at risk.
- **What state should be afterwards:** Responsibilities are divided into smaller reviewable modules with unchanged public query behavior and passing full regression suites; each extraction is isolated from feature work and justified by improved clarity rather than line count alone.
