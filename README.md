# Aster → C Transpiler (`asterc`)

Demand-driven compiler from Aster source to C (then host `gcc`/`clang`),
implemented against `AsterLanguageSpecificationFinal.md` and
`AsterToCTranspilerImplementationMasterPlan.md`.

The language specification is the source of truth for Aster. The master plan
is the source of truth for the compiler's query architecture, AMU format,
and phase responsibilities.

## Prerequisites

- Node.js (see `package.json` for the toolchain versions in use)
- A C compiler (`gcc` or `clang`) on `PATH` for `--emit obj` and `--emit bin`

## Setup

```bash
npm install
```

## Compiler CLI

Preferred invocations:

```bash
npm run asterc -- build <package-or-file> [flags]
npx tsx src/compiler/main.ts build <package-or-file> [flags]
```

`--emit` modes:

| Mode | Root query | Result |
|---|---|---|
| `c` | `codegen_c` | Generated C translation units |
| `obj` | `emit_object` | Host object compile |
| `bin` | `emit_object` | Object compile plus link |
| `amu` | `update_amu_cache` | Binary metadata units |
| `ast-json` | `emit_ast_json` | Bound AST JSON |
| `ir-json` | `emit_ir_json` | Generic MIR plus specialized MonoIr |

Examples:

```bash
npx tsx src/compiler/main.ts build src/libaster/test/const_fun_quick_test --emit c
npx tsx src/compiler/main.ts build src/libaster/test/const_fun_quick_test --emit bin
npx tsx src/compiler/main.ts build src/libaster/test/const_fun_quick_test --emit ir-json --format json
```

## Scripts

| Script | Purpose |
|---|---|
| `npm run lint` | ESLint plus `tsc --noEmit` |
| `npm run test` | Full gated harness (`src/compiler/test_runner.ts`) |
| `npm run check` | lint, then test |
| `npm run asterc` | Compiler CLI |
| `npm run dev` | Studio UI (not the project focus) |

## Tests

`npm run test` compiles the packages under `src/libaster/test`. Good-code
packages must compile and link. Numbered bad-code packages must emit the
diagnostic titled in each case comment.

`guessing_game` is link-only: it is an interactive program and must not be
executed as a CI binary.

## Layout

- `src/compiler/` — `asterc` (query-driven frontend through C codegen)
- `src/libaster/` — `core`, `std`, and test packages (do not edit core/std
  unless you are deliberately changing the standard library)
- `src/ui/` — Studio inspector (optional; the transpiler is the product)
