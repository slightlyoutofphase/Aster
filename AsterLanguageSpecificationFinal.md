# Aster: a candidate ideal systems language

Below is a from-scratch design for a hypothetical general-purpose systems language called **Aster**.

It is intentionally designed around a few hard rules:

1. **Safe code has no undefined behavior.**
2. **The programmer never writes inline lifetime annotations.**
3. **All recoverable failures are typed and explicit.**
4. **Metaprogramming is typed, hygienic, and compile-time native.**
5. **The syntax is compact, block-oriented, and readable without feeling C-like.**
6. **Low-level control exists, but only behind explicit, local `unsafe` boundaries.**

This is a **core language specification** plus the minimum semantic model needed to make it coherent. Standard library facilities such as collections, I/O, networking, threads, and filesystem APIs are intentionally treated as library, not core syntax.

---

## 1. Design goals

| Goal | Aster choice | Why |
|---|---|---|
| Systems performance | Ownership, borrow inference, deterministic destruction, explicit low-level escape hatches | Lets the compiler optimize aggressively without requiring a GC |
| Safety by default | No UB in safe code, no null, bounds-checked operations, typed errors | Prevents the classic C/C++ failure modes |
| Readability | Verb-oriented syntax, `do/end` blocks, explicit declarations | Keeps code visually structured and easy to scan |
| No lifetime pain | Borrow regions are inferred, boundary contracts use `depends` | Removes one of the biggest ergonomic costs of Rust-like systems languages |
| Powerful compile time | First-class `meta` functions, typed AST APIs, compile-time reflection | Replaces macros/preprocessor with something principled |
| SOTA generics | Type params, const params, higher-kinded params, associated types, Lexically Scoped Witness Resolution (LSWR) | Expressive enough for modern generic libraries without arbitrary global coherence restrictions |
| Predictable builds | AMU (Aster Metadata Unit) architecture, explicit imports, deterministic macro expansion | Avoids header hell, ODR-style problems, and Orphan Rules |
| Concurrency | Structured concurrency, explicit async/await, safe sharing rules | Avoids “goroutine leak” and data race surprises |
| Interop | Stable ABI annotations, `extern` declarations, `unsafe` FFI boundary | Makes low-level integration practical |

---

## 2. Core philosophy

Aster is built on a few non-negotiable semantic rules:

- **No implicit nullability.** Absence is represented with sum types such as `Maybe[T]` or an application-specific enum.
- **No implicit narrowing or lossy casts.** Conversions are explicit.
- **No unspecified evaluation order.** Everything evaluates left-to-right.
- **No hidden allocation requirements in the language core.** Allocation strategy is a library concern unless explicitly requested.
- **No preprocessor.** All compile-time logic is typed and hygienic.
- **No inline lifetime syntax.** The compiler infers internal regions and uses boundary contracts for APIs.
- **No inheritance-based object model.** Interfaces and composition are enough.
- **No silent ambiguity.** If the compiler detects overlap or conflict (such as overlapping interface conformances), it rejects the program instead of guessing, requiring explicit disambiguation.

## 2.1 Standard Library Boundary

To ensure portability, Aster explicitly distinguishes between the core language and the standard library.

- **Core language concepts:** Control flow, pattern matching, fundamental operators (`and`, `or`), arithmetic and comparison operators (which desugar to core interface conformances), primitive type representations.
- **Compiler intrinsics:** Capabilities like `addr`, `size_of`, `align_of`, and `MutBypass[T]` are built-in macros or intrinsics.
- **Library functions:** Examples like `print`, `open`, `close`, `sqrt`, `parse_usize` are entirely illustrative library functions.
- **Library types:** Types like `Heap[T]` and `Counted[T]` for heap allocation and reference counting are purely library-defined (relying on `unsafe` internals), not language primitives.
- **Capabilities impossible without libraries:** I/O, networking, and dynamic heap allocation require standard library capabilities, utilizing the `unsafe` compiler boundary.

---

## 3. Surface syntax

Aster’s syntax is designed to be concise but not terse for its own sake.

### 3.1 Block form

Blocks use `do end`.

```aster
fun abs(x: I64) -> I64 do
    if x < 0 then
        -x
    else
        x
    end
end
```

Single-expression bodies may use `=`:

```aster
fun square(x: I64) -> I64 = x * x
```

### 3.2 Keywords

Reserved words include:

`module`, `use`, `pub`, `static`, `const`, `fun`, `struct`, `enum`, `union`, `interface`, `conform`, `using`, `extend`, `type`, `opaque`, `extern`, `meta`, `view`, `given`, `with`, `is`, `if`, `then`, `else`, `match`, `case`, `when`, `while`, `for`, `in`, `loop`, `break`, `continue`, `return`, `let`, `var`, `ref`, `mut`, `move`, `defer`, `raise`, `raises`, `handle`, `try`, `panic`, `async`, `await`, `spawn`, `unsafe`, `any`, `where`, `depends`, `Self`, `do`, `end`, `as`, `to`, `delegate`, `ptr`, `and`, `or`, `quote`, `true`, `false`

Keywords are fully reserved in all syntactic contexts.

### 3.3 Core Declarations

In Aster, a declaration introduces a new structural entity into a namespace. Declarations are distinct from expressions and are built using core keywords.

**Module & Scope Declarations:**
*   `module`
*   `use`
*   `using conform` (Explicit witness disambiguation)

**Type Declarations:**
*   `struct`
*   `enum`
*   `union`
*   `type` (Type alias)
*   `opaque type` (Representation-hidden type)

**Trait & Extension Declarations:**
*   `interface`
*   `conform`
*   `extend`
*   `delegate` (Method forwarding within conform/extend blocks)

**Value & Logic Declarations:**
*   `fun` (Functions, which may be modified by `async`, `const`, `meta`, or `unsafe`)
*   `const` (Compile-time values)
*   `static` (Global memory allocations)

**Foreign Interface Declarations:**
*   `extern`

*(Note: `pub`, `unsafe`, `async`, `const`, `meta`, and `view` act as declaration modifiers rather than standalone declarations).*

### 3.4 Comments

- `//` line comment
- `/* */` nested block comment

### 3.5 Lexical Encoding and Identifiers

- **Source Encoding:** All Aster source files must be encoded in valid UTF-8. The compiler will natively reject source files containing invalid UTF-8 byte sequences.
- **Identifiers:** Identifiers follow Unicode Standard Annex #31 (UAX #31).
  - An identifier must begin with a character matching the `XID_Start` property, or an underscore (`_`).
  - Subsequent characters must match the `XID_Continue` property.
- **Normalization:** Identifiers are normalized automatically to Normalization Form C (NFC) during tokenization.
- **Security:** The compiler must emit warnings on visually confusable identifiers within the same lexical scope in accordance with Unicode Technical Standard #39 (UTS #39).

### 3.6 Lexical details & Grammar

- **Grammar Structure:** The Aster grammar is formally defined as an LL(k) block-oriented structure.
- **Operator Precedence:** Follows standard mathematics: (multiplication/division > addition/subtraction > comparisons > logical `and` > logical `or`). All operators are strictly left-associative, except assignment bindings which strictly evaluate right-to-left.
- **Statement Terminators:** Newlines act as significant statement boundaries to prevent ambiguity. Whitespace and indentation are otherwise strictly insignificant; block nesting is governed entirely by `do`/`end`. Semicolons are optional as line endings, but they are permitted (and required) when placing multiple distinct statements on a single line.
- **Expression Continuation Across Newlines:** If a line ends with an operator (like `+`, `|>`, `,`), or is inside unclosed brackets/parentheses `(`, `[`, `{`, the newline is treated as insignificant whitespace, allowing long expressions to span multiple lines cleanly.
- **Literals:**
  - *Integers:* Decimal (`123`), hex (`0x7B`), binary (`0b1010`).
  - *Floats:* Standard IEEE 754 representations (`1.0`, `1e4`).
  - *Chars:* Unicode scalar values (`'a'`, `'\n'`, `'\u{1F4A9}'`). The compiler verifies that escape sequences form valid scalar values (excluding surrogate code points).
  - *Strings:* Double quotes (`"text"`). Inherits the guaranteed valid UTF-8 encoding of the source file.
  - *Bytes:* Byte strings (`b"bytes"`).
  - *Numeric suffixes:* Suffixes determine exact types natively (`123_u8`, `1.5_f32`).
- **Tuples vs. Parentheses:** A 1-tuple requires a trailing comma: `(x,)`. Standard parenthesis `(x)` purely group expressions.
- **Generics & Patterns:** Generic parameters are enclosed in brackets: `[T]`. Structural patterns use curly braces: `Point { x, y }`.
- **Attributes:** Attributes use `@attr`. When composing with declaration modifiers, attributes transparently prefix the entire sequence (e.g., `@inline pub unsafe async fun foo()`).

---

## 4. Type system overview

Aster has a static, inference-friendly type system with nominal data types, structural function types, sum types, interfaces, and compile-time parameters.

## 4.1 Primitive and Intrinsic Types (The Implicit Prelude)

To prevent severe ergonomic penalties, Aster fundamentally distinguishes between standard library types and **Compiler Intrinsics**. The base definitions, memory layouts, and behaviors of the types listed below are intrinsically defined, mapped, and exported by the compiler itself.

**The Implicit Prelude:** These types are universally available in the lexical scope of *every* Aster module by default. The programmer never needs to import them. (Specific `extend` and `conform` blocks for these types, however, are implemented in `core.aster` to provide their standard API surface).

- `Void` — no value
- `Never` — uninhabited bottom type, representing divergence (e.g., `return`, `break`, `panic`).
- `Bool`
- signed integers: `I8`, `I16`, `I32`, `I64`, `I128`
- unsigned integers: `U8`, `U16`, `U32`, `U64`, `U128`
- pointer-sized integers: `Isize`, `Usize`
- floating-point: `F32`, `F64`
- `Byte` — A core compiler type alias for `U8` (`type Byte = U8`). It is provided purely for semantic signaling in API signatures (e.g., distinguishing raw memory/string buffers from standard numeric integers), but is structurally and mathematically identical to `U8`.
- `Char` — Unicode scalar value (a 32-bit unsigned integer representing a single Unicode code point).
- `Text` — immutable UTF-8 string view (structurally intrinsically equivalent to `ref Span[Byte]`, with a compiler-enforced invariant of valid UTF-8 encoding).
- `Bytes` — immutable byte sequence view.
- `Span[T]` — a core unsized primitive representing a contiguous block of memory. Its borrowed reference forms, `ref Span[T]` and `mut Span[T]`, compile intrinsically to fat pointers (data pointer + length) and intrinsically bypass standard `Iterable` overhead in loops.
- `Task[T]` — a core primitive representing a dormant asynchronous state machine. Treated intrinsically by the compiler as a Linear Type for Static Drop Analysis.
- `Type[T]` — a first-class compile-time representation of the resolved type `T`. In a meta-function signature, the shorthand parameter syntax `type T` desugars to `T: Type[T]`. Calling `T.info()` returns a resolved `TypeInfo` structure.
- `Nat` — a compile-time natural number type specifically for const generics.
- `MutBypass[T]` — core compiler intrinsic for safe interior mutability (aliasing bypass).
- `Maybe[T]` - core type for safely returning optional values, functionally mapped to an intrinsic enum with parts `none` and `some(T)`.

### Rules regarding Views vs. Ownership
In Aster, `Text` and `Bytes` are inherently **borrowed views** (structurally acting as fat pointers equivalent to `ref Span[Byte]`). They do not own their underlying memory. While both share the same physical representation (a fat pointer containing a start address and a byte length), `Text` carries a static and runtime invariant that its underlying byte sequence must form valid UTF-8.

### `Text` And `Bytes` Rationale from a Compiler Design Perspective

#### 1. Zero-Overhead FFI and I/O
Almost all modern operating system kernels, network protocols, and standard C library interfaces accept UTF-8 strings as contiguous arrays of 8-bit bytes (null-terminated or length-prefixed). If `Text` were structurally mapped to `ref Span[Char]` (which implies 32-bit strides for Unicode Scalar Values), passing a string to FFI (e.g., `fopen`, `puts`) would require a mandatory, heap-allocated transcoding step from UTF-32 to UTF-8. Defining `Text` as `ref Span[Byte]` ensures that FFI string passing remains zero-overhead and simple pointer-based.

#### 2. Explicit and Safe Unicode Semantics
By decoupling the physical storage (which is always 8-bit bytes for UTF-8) from the logical character representation (`Char`), we avoid the performance trap of implicit $O(1)$ indexing.
* **Byte Access:** Accessing or slicing `Text` operates on 8-bit boundaries in $O(1)$ time, which is essential for low-level parsing (as seen in `read_line_from_stdin`).
* **Scalar Access:** Iterating over Unicode code points (`Char`) is delegated to a library-defined decoding iterator (e.g., `fun chars(self: ref Text) -> CharIterator`). This iterator decodes the variable-width UTF-8 byte stream into 32-bit `Char` scalar values on the fly, making the $O(N)$ nature of Unicode scalar traversal explicit to the systems programmer.

#### 3. Simpler Memory Alignment
A `Span[Char]` requires 4-byte (or 32-bit) alignment because `Char` is a 32-bit value. However, UTF-8 strings are naturally 1-byte aligned. Forcing a string view to have a 4-byte alignment restriction would prevent systems programmers from slicing arbitrary sub-strings out of byte buffers (which are often unaligned or 1-byte aligned) without triggering hardware-level alignment faults or requiring costly memory copies. Mapping `Text` to `ref Span[Byte]` preserves 1-byte alignment compatibility.

#### 4.1.1 Mechanics of String Literals and the Standard Library `String`

##### 1. The Typestate and Storage of Literals
Every double-quoted string literal (e.g., `"Hello Aster"`) is evaluated by the compiler as having the primitive type `Text`.
* **Physical Storage:** The bytes of the literal are compiled directly into the read-only data segment (`.rodata` or equivalent) of the resulting binary.
* **Liveness (Region Inference):** Because the read-only data segment persists for the entire execution of the program, the borrow region inferred for a string literal is the **Global Region** (conceptually infinite liveness). It can be passed, returned, and stored globally without ever triggering borrow-checking liveness violations.

##### 2. Strict Non-Allocation Guarantee (No Implicit Coercion)
To uphold the non-negotiable core philosophy of **no hidden allocations** (Section 2), the compiler strictly prohibits implicit coercion from a string literal (`Text`) to an owned, heap-allocated standard library string (typically named `String` or `Buffer`).
* Passing `"Hello"` to a function expecting `String` is a compile-time type mismatch.
* Conversion must always be **explicit**, signaling a potential dynamic heap allocation:
  ```aster
  // Explicit standard library allocation
  let owned_msg = String.from("Hello Aster")
  ```

##### 3. Ergonomic Bridging via Extension Blocks
While the core language defines `Text` and the compiler places literals in `.rodata`, the standard library can seamlessly bridge the ergonomics using `extend` blocks (Section 6.11).

The standard library uses `extend Text` to provide clean conversion hooks:
```aster
// Defined in the standard library
extend Text do
    pub fun to_string(self: ref Text) -> String do
        // Allocation and copy logic using the active allocator context
        String.copy_from_bytes(self.bytes)
    end
end

// Usage in application code
let message: String = "Hello Aster".to_string()
```

### 4.1.2 The Runtime UTF-8 Boundary

Because Aster dictates that safe code has no undefined behavior, `Text` must never contain invalid UTF-8. The compiler and standard library enforce this invariant through three strict boundaries:

**1. Compile-Time Validation:**
For string literals (`"Hello"`), the compiler inherently guarantees validity during the tokenization. Furthermore, any Unicode escape sequences (`\u{...}`) inside strings or chars are evaluated at compile time; if they resolve to invalid scalar values or surrogate halves (`U+D800` to `U+DFFF`), the compiler immediately rejects the program.

**2. Degradation on Slicing:**
Arbitrarily slicing a UTF-8 string (e.g., `text[0..2]`) could split a multi-byte character, resulting in invalid UTF-8. To prevent this with zero runtime overhead, the standard library `Subscript` conformance for `Text` is strictly typed to yield `Span[Byte]`.
```aster
let message: Text = "Hello 🌎"
// Slicing inherently degrades to bytes. No hidden bounds-checking cost.
let bytes: ref Span[Byte] = message[0..6]
```
To safely slice and retain the `Text` type, programmers use standard library methods (e.g., `text.slice_text(0..6)`) which perform $O(1)$ boundary validation and panic if the index falls inside a multi-byte sequence.

**3. Explicit Promotion from Bytes:**
Because high-performance UTF-8 validation is complex, the core language provides no safe intrinsic cast from `ref Span[Byte]` to `Text`. Promotion is delegated to the standard library, exposing both checked and unchecked pathways:

```aster
extend Text do
    // O(N) checked validation. Safe to use.
    pub fun from_bytes(bytes: ref Span[Byte]) -Maybe[Text] do
        if is_valid_utf8(bytes) then
            some(unsafe do bytes as Text end)
        else
            none
        end
    end

    // O(0) unchecked promotion. The caller assumes absolute
    // responsibility for the UTF-8 invariant.
    pub unsafe fun from_bytes_unchecked(bytes: ref Span[Byte]) -Text =
        bytes as Text
end
```

---

### Why This Design is Essential for a Systems Language

1. **Explicit Allocation Tracking:** In microcontrollers, kernels, or real-time systems, heap allocation may be forbidden or restricted. By forcing a strict type boundary between `Text` (stack/rodata view) and `String` (heap-allocated), the developer can guarantee that raw string literals never silently invoke an allocator.
2. **Clear Memory Ownership:** If the compiler implicitly converted `"Hello"` to a `String`, it would imply a hidden allocation and, crucially, a hidden deallocation (`finalize`) at the end of the scope. This would introduce unexpected CPU overhead.
3. **API Simplification:** Functions that only need to read string data should always accept `ref Text` (or simply `Text` since it is a view). Because `String` can define a `view` conversion (Section 8.5) to `ref Text`, a single function signature can accept both literals and owned, heap-allocated strings seamlessly and with zero overhead:
   ```aster
   // Accepts literals (Text) and owned strings (via view conversion)
   fun log_info(message: Text) do
       print_text(message)
   end
   ```

### 4.2 Composite types

- Tuples: `(A, B, C)`
- Arrays: `[T; N]` (can be initialized safely without Copy bounds via comprehensions: `[init_expr for move _ in 0..N]`)
- Slices/views: `Span[T]` (core primitive, mentioned previously)
- Function types: `(A, B) -> R`
- Borrowed references: `ref T`, `mut T`
- Raw pointers: `ptr T`
- Anonymous sum types (union types): `A | B | C`
- Existential interface values: `any Interface`
- Built-in pointer, borrow, and array type constructors (ptr T, ref T, mut T, and [T; N]) may also have extend and conform blocks defined for them using their canonical parameter names T and const N: Nat (e.g., extend ptr T do in core.aster). Structural tuples (A, B, C), function types (A, B) -> R, anonymous sum types A | B, and existential values any Interface cannot have independent extend or conform blocks.

### 4.3 Nominal types

- `struct`
- `enum`
- `union`
- `opaque type`

Nominal types are distinct unless explicitly aliased.

### 4.4 Type equality

Type equality follows these rules:

1. **Type aliases** are expanded before comparison.
2. **Tuples, arrays, function types, borrows, pointers, and union types** compare structurally after normalization.
3. **Nominal types** compare by strict declaration identity.
4. **Anonymous sum types** are normalized by flattening, deduplicating, and sorting their members by canonical type identity.
5. **Generic Types** are alpha-equivalent based on structure and instantiated bounds.
6. `Never` is a subtype-like bottom value in exhaustiveness checking and coercions; Aster does not use general implicit subtyping.

## 4.5 Structural Records (Open and Closed)

To facilitate flexible data passing without the boilerplate of defining dedicated interfaces, tuples without context, or single-use structs, Aster supports structural records in two forms: **closed values** and **open constraints**.

### Closed Structural Records (Values)
You can safely instantiate a structural record if it is completely specified. These function identically to Named Tuples, providing self-documenting ad-hoc data.

```aster
// Multiple named return values
fun parse_header(data: ref Span[Byte]) -> { version: U8, length: U32 } do
    // parsing logic omitted
    let v: U8 = 1
    let l: U32 = 1024
    return { version: v, length: l }
end

// Ergonomic destructuring
let { version, length } = parse_header(bytes)
```

### Open Structural Records (Constraints)
You can accept any struct that has *at least* specific fields by using the `...` open bound.

```aster
// Accepts any struct/record that has at least `width` and `height`.
fun print_area(shape: ref { width: F64, height: F64, ... }) do
    print(shape.width * shape.height)
end

pub struct Window do
    pub title: Text
    pub width: F64
    pub height: F64
end

let w = Window(title: "App", width: 800.0, height: 600.0)
print_area(ref w) // structurally satisfies the open constraint
```

### Rules
- **Syntactic Distinction (`...` vs `..`):** Aster strictly segregates type-level open bounds from value-level destructuring. `...` (three dots) is used exclusively in *type positions* to denote row polymorphism (e.g., `fun move(shape: ref { x: F64, ... })`), and as a terminal marker in `extern "C"` FFI parameter lists for C variadics. `..` (two dots) is used exclusively in *value positions* for ranges and pattern matching to discard remainder fields (e.g., `let Point { x, .. } = p`). This guarantees that both the parser and the reader immediately know whether a syntax represents a constraint/FFI bridge, or the discarding of runtime data.
- **Closed Values:** Instantiable closed records (e.g., `{ a: I8, b: I32 }`) are first-class runtime values with known sizes.
- **Open Constraints:** The `...` syntax denotes row polymorphism. Open records cannot be instantiated; they are exclusively generic constraints for parameter types or `where` clauses.
- **Canonical Type Identity:** To guarantee ABI stability without requiring programmers to care about declaration order, the compiler intrinsically sorts all structural record fields alphabetically by name. Therefore, `{ a: I8, b: I32 }` and `{ b: I32, a: I8 }` are strictly the exact same type.
- **Strict Separation:** A structural record `{ x: F64, y: F64 }` is fundamentally **not** the same type as a nominal `struct Point { x: F64, y: F64 }`. They cannot be implicitly cast to one another. However, both perfectly satisfy the open bound constraint `{ x: F64, ... }`.
- **No Independent Conformances:** Structural records cannot have independent `conform` or `extend` blocks attached to them. They are pure "dumb data" blobs.
- **Monomorphization:** Structural matching is a compile-time construct relying on monomorphization or static offset calculation; it does not incur virtual dispatch overhead.
- **Anonymous Generic Desugaring:** When an open structural constraint is used directly in a function parameter's type position, it acts as syntactic sugar for an anonymous generic parameter.
  The compiler intrinsically lowers:
  `fun print_area(shape: ref { width: F64, height: F64, ... })`
  Directly into:
  `fun print_area[T](shape: ref T) where T: { width: F64, height: F64, ... }`
  This guarantees that the function is monomorphized at compile time for each unique struct passed to it, exactly as the rules require, without introducing a distinct dynamic dispatch ABI.

### Why
Because Aster rejects object-oriented inheritance, passing context objects down a deep call stack can become tedious. Open records provide safe, zero-cost "duck typing" for pure data, while closed records entirely eliminate "Tuple blindness" and single-use boilerplate structs.

### 4.6 Namespaces and Resolution

Aster implements strict and predictable name resolution across segregated namespaces.

### Rules
- **Namespaces:** Aster contains three distinct namespaces:
  1. *Types* (structs, enums, unions, aliases, interfaces).
  2. *Values* (functions, local variables, constants, enum variants, methods).
  3. *Macros/Meta objects* (`meta fun` declarations).
- Because they are in distinct namespaces, a single name can simultaneously exist in multiple contexts. For instance, in `Shape.circle`, `Shape` is a Type, and `circle` acts as both a Type (in the type namespace) and a value-level constructor (in the value namespace).
- **Lookup:** Qualified lookup is universally performed using the dot operator (`.`), except for path disambiguation at the module boundary which may use `::`.
- **Inner Types & Generics:** Type paths must fully instantiate outer generics before accessing inner types (e.g., `Graph[U32]::Edge[F64]`). Inner types implicitly capture the generic parameters of their outer scope, but strictly do not capture runtime instance state.
- **Shadowing:** Inner scopes may freely shadow outer scope bindings in the value namespace.
- **Collisions:** If two imports bring identically named items into the same namespace, it is a hard compile error unless explicitly renamed using `use module.{Name as NewName}`. Disambiguation in expressions is handled via `Module::Name`.

### 4.7 Core Type Theory Rules

- **Subtyping:** Aster contains **no subtyping** hierarchy, meaning generic parameters are strictly invariant by default.
- **Coercions:** Where flexibility is required, Aster relies on a formalized set of single-step implicit coercions. Coercions strictly **cannot chain**.
  The strictly ordered list of permitted coercions is:
  1. Variant injection (e.g., `Shape.circle` to `Shape`).
  2. Borrow adaptation (e.g., converting `mut T` to `ref T` or applying a defined `view`).
  3. Numeric literal fitting (untyped integers becoming `U8`).
- **Coercion Sites:** These coercions are permitted only in specific syntactic positions: argument passing, return positions, `let` bindings, `match` scrutinees, struct field initializers, and array element definitions.
- **Higher-Kinded Types (HKT):** Types taking other types as arguments (`F[_]`) are treated as first-class kinds in the type system, not as mere syntactic sugar for macros.
- **Bidirectional Inference:** Aster utilizes bidirectional type inference. The expected type of an expression (such as a `let` binding or function parameter) is actively pushed down into the expression to resolve return-position generics implicitly (e.g., `let x: U8 = parse("123")`).

---

## 5. Values and binding modes

### 5.1 Local bindings

Aster uses explicit local binding forms:

```aster
let x = expr     // immutable binding
var y = expr     // mutable binding
```

- `let` creates an immutable binding.
- `var` creates a mutable binding.
- Reassignment is only allowed to `var` bindings or mutable places.

### 5.2 Ownership behavior

A binding contains either:

- an owned value,
- a borrowed reference,
- a copied value,
- or a compile-time constant.

Aster uses **move semantics by default** for non-copy types.

- **Move Rules:** Moving a value inherently invalidates the source binding. Any subsequent access to a moved-from binding (read, write, or borrow) is a hard compile error.
- **Partial Moves:** Structs and tuples permit partial moves of their fields. Moving a single field invalidates the whole parent object for full-object usage, but other independent fields remain valid and fully usable. Types that implement a custom `finalize` implementation strictly cannot be partially moved, as this would pass partially uninitialized memory to the destructor.
- **Static Drop Analysis:** Aster enforces static drop analysis for partial and full moves. The compiler natively rejects moves inside conditional branches if the object is dropped or accessed later in a unified control-flow path, unless the move is perfectly symmetric across all branches. There are no hidden stack drop flags injected at runtime; the compiler must be able to statically and unconditionally determine whether a binding needs finalizing at the end of its scope.
- **Copyability:** Types are copyable only if explicitly annotated via `@derive(Copy)` or a `conform ... to Copy` block. However, structural composites (arrays, tuples, closed records) are structurally copyable if all of their containing elements are copyable. Copyable values are implicitly copied when assigned or passed by value.

### 5.3 Borrowing

Borrowing uses verbs, not sigils:

```aster
ref x   // immutable borrow
mut x   // unique mutable borrow
move x  // explicit move
```

These expressions create the corresponding reference or ownership transition.

- **Borrow Types vs Modes:** `ref` and `mut` are genuine type constructors, resulting in `ref T` and `mut T` types, distinct from underlying values and raw pointers (`ptr T`).
- **Internal Nullability:** References (`ref`, `mut`) can *never* be internally null.
- **Pointer size:** Standard references are thin pointers. Spans and existential interfaces (`any Interface`) use fat pointers (pointer + length/vtable).
- **Aliasing:** `mut T` enforces strict, exclusive uniqueness. Violating aliasing rules of a mutable borrow via `unsafe` is instant Undefined Behavior.
- **Borrow Inference:** The compiler formally tracks regions (non-lexical lifetimes) completely implicitly.
- **Reborrowing:** When passing a `mut` reference to a function expecting a `mut` reference, the compiler implicitly reborrows the reference for the duration of the call, preventing accidental moves of the reference itself.
- **Closure Captures:** Closures capture external bindings by minimal inferred borrow region by default. Captures crossing an `async` suspension point must be owned or strictly outlive the spawned task.

### 5.4 Why this design

- `let`/`var` keeps binding mutability separate from object mutability.
- `ref`/`mut` makes the borrowing model visible without lifetime syntax.
- `move` gives explicit control when needed, but most code relies on inference.

### 5.5 Copy, Duplicate, and Destruction

- **Duplicate:** `duplicate` is purely a standard library convention (`interface Duplicate`), not a core language keyword. Duplicating is *never* implicit. Because it is a normal function call, a duplicate operation may allocate memory and, depending on its signature, may be permitted to fail/raise.
- **Finalize/Destruction:** `finalize` is a special interface method on `Finalizer` (`fun finalize(self: mut Self)`).
- **Destructor Ordering:** Values are finalized predictably:
  - Local bindings: reverse declaration order.
  - Temporaries: end of the containing statement.
  - Struct fields: reverse declaration order.
  - Tuple fields: reverse index order.
  - Structural record fields: reverse canonical (alphabetical) order.
  - Array elements: reverse index order.
  - Enum payloads: finalized dynamically based on the active tag.
- **Partial Initialization:** If construction fails or a partial move has occurred safely via static analysis, `finalize` runs exactly and only on the initialized fields.
- **Panic during Finalize:** If a `finalize` implementation triggers a `panic`, the process immediately and fatally aborts.
- **Defer semantics:** `defer` expressions execute *before* destructors in all control-flow edges (normal return, `panic` unwinding, `break`, `continue`). `defer` is allowed within loops and nested blocks, strictly scoping to that specific block or loop iteration.

---

## 6. Declarations

## 6.1 Module

```aster
module math.geometry
```

A module in Aster is a logical namespace, not a physical file. Every Aster source file must explicitly declare which module it belongs to.

### Rules

- **Placement:** The `module` declaration must be the very first substantive declaration in a source file (preceded only by comments or file-level attributes). A file may contain exactly one `module` declaration.
- **Multi-File Aggregation:** A module may span multiple files simply by having multiple files declare the same module path (e.g., both `shapes.aster` and `transforms.aster` begin with `module math.geometry`).
- **Closed Package Boundary:** A module namespace is strictly bound to its parent compiling package as defined in the manifest file. An external package is mathematically prohibited from injecting files into or extending a module namespace defined inside another package. The compiler enforces a Closed Package Boundary: a file claiming to belong to a module namespace must reside within the physical directory structure authorized by the compiling package's manifest, preventing arbitrary namespace intrusion ("Module Hijacking").
- **AST-Level Merging (No Preprocessor):** To avoid the bugs of textual `#include` systems, multi-file modules are not concatenated. The compiler parses every file completely independently into distinct Abstract Syntax Trees (ASTs). Only after successful parsing are the file ASTs logically merged into a single shared module namespace. Therefore, declaration order between files is strictly irrelevant.
- **Shared Module Scope:** All files sharing a module path share a single internal namespace. A private function declared in `shapes.aster` is fully visible to `transforms.aster` without any imports, because they reside in the exact same module scope.
- **Packages & Projects:** A package represents the broader project boundary. Import path resolution follows the strict hierarchy `package::module::submodule`.
- **Visibility:** `pub` makes an item globally visible to other modules. `pub(package)` restricts visibility to the project level. By default, items are private and visible only within the declaring module.
- **Cycles:** Module dependencies must form a Directed Acyclic Graph (DAG). Any circular module dependency is a compile error.
- **Initialization:** Modules explicitly have *no* global initialization code or initialization order. Global state requires lazy evaluation.

### Why

By removing `include` directives entirely and relying on AST-level aggregation based on the `module` declaration, Aster completely eliminates textual dependency bugs and header-file logic. A module is a coherent semantic unit, regardless of how the programmer chooses to split it across files for readability.

---

## 6.2 Imports

```aster
use core.{Text, Bool, Maybe as Optional}
```

Imports bring foreign declarations into the current lexical scope.

### Rules

- **File-Scoped Imports:** Even when a module spans multiple files, **imports are strictly file-scoped**. If `shapes.aster` imports `core.Text`, that type is available only within `shapes.aster`. If `transforms.aster` (which is part of the same `math.geometry` module) also needs `core.Text`, it must import it explicitly. This prevents "spooky action at a distance" where changing imports in one file breaks compiling another.
- **Lexical Placement:** `use` declarations can appear at the top level of a file, or inside blocks (like `fun` bodies). If placed inside a block, the imported name is lexically scoped strictly to that block.
- **Semantic, Not Textual:** `use` does not trigger file loading or textual inclusion; it simply creates an alias in the current namespace to an already-resolved symbol in the compiler's semantic graph.
- **Renaming:** `use` can rename imported symbols with `as` to resolve local naming collisions.
- **Visibility of Imports:** Imports are private by default. They cannot be re-exported automatically unless the `use` declaration is prefixed with `pub` (e.g., `pub use core.Text`), which aliases the foreign type into the current module's public API.
- **Redundant Core Prelude Imports**: Because intrinsic types (like I32, Text, and Bool) are universally available in all scopes, explicitly importing them from the core module is syntactically permitted but semantically ignored. It is treated as a harmless shadowing of identical symbols, though the compiler may optionally emit a "Definitively unused import" warning per Section 14.5.2 of this specification.

### Why

Making imports file-scoped rather than module-scoped guarantees that a single file can be read and understood top-to-bottom without needing to grep through five other files in the same directory to figure out where a symbol came from. It makes dependencies explicit, localized, and trivial for both humans and language servers to resolve.

---

## 6.3 Constants and Statics

```aster
pub const Pi: F64 = 3.141592653589793

pub static MEMORY_MAPPED_REG: ptr U32 = unsafe do 0x4002_0000 as ptr U32 end

static GLOBAL_COUNTER: Mutex[I32] = Mutex.new(0)
```

- `const` values must be compile-time evaluable.
- `const` has no runtime storage unless the compiler chooses to materialize it for ABI reasons. It behaves as if it is inlined at every usage site.
- `const` values may be used in type positions where compile-time values are allowed.
- `static` values declare global state with a fixed, stable memory address for the lifetime of the program.
- `static` initializers must be pure and completely evaluateable at compile-time. There is no **runtime global initialization step** prior to program entry (avoiding the Static Initialization Order Fiasco). For instance, if `Mutex.new` is not a `const fun`, it will fail to compile.
- If a global state requires complex initialization, it cannot be a plain `static`. Aster defers this to the standard library via a `Lazy[T]` pattern, mapping lazy evaluation over an immutable `static` binding to guarantee thread-safe initialization on first use.
- Casting integers to pointers is an `unsafe` operation. Aster permits `unsafe` blocks directly within `const` and `static` initialization expressions to facilitate hardware definitions.
- Mutating a `var static` directly is strictly an `unsafe` operation due to thread-safety and reentrancy hazards. Safe global mutation requires wrapping the inner data in a standard library concurrency primitive (like `Mutex`) mapped over an immutable `static` binding.

### Why

Compile-time constants enable powerful generic programming without a separate macro language. `static` provides the necessary stable addresses for systems programming, hardware access, and executors while restricting unpredictable initialization side effects.

---

## 6.4 Functions

```aster
pub fun add(a: I64, b: I64) -> I64 = a + b
```

or

```aster
pub fun add(a: I64, b: I64) -> I64 do
    a + b
end
```

### Function declaration form

```aster
[pub] [unsafe] [async] [const] [meta] fun name(param: Type = default_val) -> ReturnType [given context] [raises Errors] [where Bounds] = expr
```

or block form:

```aster
[pub] [unsafe] [async] [const] [meta] fun name(param: Type = default_val) -> ReturnType [given context] [raises Errors] [where Bounds] do
    // function body
end
```

### Rules
- Functions support **named default arguments** (e.g., `mode: FileMode = FileMode.Read`). This eliminates the need for arity-based overloading while maintaining completely deterministic type checking.

### 6.4.1 Compile-Time Functions (`const fun`)

Functions annotated with `const` signal to the compiler that they are pure and deterministic enough to be evaluated inside the compiler's Compile-Time Function Execution (CTFE) engine.

```aster
pub const fun compute_hash(data: ref Span[Byte]) -> U64 do
    // Full control flow is permitted
    var hash: U64 = 0xcbf29ce484222325
    for ref byte in data do
        hash = (hash ^ (byte as U64)) * 0x100000001b3
    end
    hash
end
```

**Rules for Const Execution:**
- **Dual Execution:** A `const fun` is not exclusively a compile-time construct. It is perfectly legal to call a `const fun` at runtime with runtime data. The `const` modifier simply guarantees that *if* all inputs are known at compile time, the compiler *can* evaluate it during compilation.
- **Purity and Determinism:** A `const fun` must be strictly deterministic. It cannot read mutable `static` variables, perform arbitrary I/O, access the system clock, or call `extern` (FFI) functions. It cannot generate random numbers natively.
- **Control Flow:** Full structural control flow is permitted, including `while`, `for`, `match`, and recursion. However, to prevent malicious or accidental infinite loops from hanging the compiler, CTFE execution is bounded by a strict, configurable instruction step-limit. Exceeding the step-limit results in a hard compilation error.
- **Compile-Time Memory Model:** `const` evaluation utilizes a sandboxed, deterministic memory interpreter.
  - **Local Allocations:** A `const fun` *may* dynamically allocate memory (e.g., using standard library collections) strictly within the CTFE evaluation context.
  - **The Leak Boundary:** However, before a `const` evaluation completes and yields its final value into the AST, all internally allocated CTFE memory must be deterministically freed. A `const fun` absolutely cannot return a pointer to a dynamically allocated heap block into the compiled runtime binary. Only flat, contiguous, structurally verifiable values (and references to other static/const data) can cross the CTFE-to-runtime boundary.
- **Unsafe Code in CTFE:** `unsafe` blocks are permitted inside `const fun`, but the CTFE engine acts as a strict UB-sanitizer. If the `unsafe` code attempts an operation the CTFE engine cannot symbolically verify (like an arbitrary raw pointer cast to an integer, or an out-of-bounds memory access), the compiler immediately traps and aborts compilation.
- **Integration with Meta:** Meta-expansion queries (`meta fun`) natively relies on `const fun`. A `meta fun` is strictly prohibited from calling any standard `fun` that lacks the `const` modifier, ensuring that metaprogramming remains sandboxed and reproducible.

### Why

- `fun` is clear and concise.
- Return type appears at the end, making signatures easy to scan.
- Effect annotations are explicit.
- Default arguments prevent combinatorial API explosions without the ambiguity of function overloading.

---

## 6.5 Structs

Record struct:

```aster
pub struct Point do
    pub x: F64
    pub y: F64
end
```

Tuple struct:

```aster
pub struct Color(U8, U8, U8)
```

### Rules

- Fields are immutable unless the whole struct is held mutably.
- Construction requires all fields initialized.
- **Default Initialization:** Struct fields can provide inline default initialization values (e.g., `count: U64 = 0`). This eliminates boilerplate when instantiating the struct, as omitted fields fall back to these default values.
- Field order is declaration order.
- Default layout is compiler-optimized and not FFI-stable unless annotated.
- **Structs with Borrows (Region Inference for Types):** If a `struct` contains a `ref` or `mut` field (or a view like `Text`), the struct itself inherently becomes a "borrowed type". It captures the shortest borrow region of its initialized fields. When a borrowed struct is returned from a function, it participates in `depends` exactly like a primitive reference.

### Why

Structs provide data organization without forcing object inheritance or hidden behavior. Formal region inference for structs eliminates the visual noise of lifetime annotations on aggregate types.

---

## 6.6 Enums

Aster enums are tagged unions.

```aster
// this type is actually compiler-provided directly
// as a core primitive, but would look like this is
// written out directly in Aster code
pub enum Maybe[T] do
    none
    some(T)
end
```

Variants can have payloads, which can be named (`circle(radius: F64)`) or purely positional (`some(T)`). In Aster, **variants are not just values/constructors; they are distinct nominal types.**

```aster
pub enum Shape do
    circle(radius: F64)
    rect(width: F64, height: F64)
end

// 'Shape.circle' is a fully qualified nominal type!
fun calculate_roundness(c: ref Shape.circle) -> F64 =
    c.radius * 3.14
```

Because variants are types, they can exist entirely independently of their parent enum, and can be losslessly injected into their parent `enum` context without manual constructor wrapping:

```aster
fun get_shape(is_round: Bool) -> Shape do
    if is_round then
        Shape.circle(radius: 10.0) // implicitly injected into 'Shape'
    else
        Shape.rect(width: 5.0, height: 5.0)
    end
end
```

### Rules

- Enums are sealed by default.
- Pattern matching syntax for variants respects structure: `case Shape.circle(r)` for positional and `case Shape.rect { width, height }` for named payloads.
- Pattern matching on enums is strictly exhaustive unless an `else` fallback is provided. If `when` guards are used on branches, the compiler assumes they might fail, meaning guards do not satisfy exhaustiveness requirements.
- Memory layout heavily utilizes tagged unions and niche optimization (e.g., `Maybe[ptr T]` occupies the exact same memory size as a raw pointer). Empty variants without payloads are strictly zero-sized types (ZSTs) internally.
- Isolated enum variants are strictly tagless in memory (their size perfectly equals their payload size). The runtime tag is only materialized when the variant is injected into the parent `enum` type, guaranteeing zero-overhead when passing variants as standalone types.
- Enums may be defined recursively, but any recursive variant must be wrapped in indirection (e.g. `Heap[Self]`) to ensure the type has a finite, statically computable size.
- A variant `Enum.variant` can be used anywhere a type is expected.
- An instance of a variant type is implicitly and losslessly coerced (injected) into its parent `enum` type when returned, bound via `let`, pattern-matched, passed as an argument, or subjected to overload resolution. This is the *only* implicit type coercion in Aster.

### Why

Tagged unions are a far better fit for recoverable state than nulls or inheritance hierarchies. However, in older systems languages, treating variants as *only* constructors forces programmers to define separate `struct`s for every payload just to write functions that accept specific variants.

Making variants first-class types eliminates this structural boilerplate. Coupling this with implicit injection mathematically represents moving a value from a specific subset into a superset without data loss, removing the friction of manual wrapping while keeping the memory model perfectly safe.

---

## 6.7 Unions

```aster
pub union Word do
    u: U32
    f: F32
end
```

### Rules

- `union` is a representation-oriented type. Reading from a union is **always `unsafe`**, as there is zero runtime tag support to enforce correctness.
- Unlike anonymous sum types (`A | B`), which implicitly contain an inline tag for safe flow-typing, `union` is an explicitly untagged C-style memory overlap.
- The valid active member of a union is strictly defined as the last member explicitly written to.
- Unions must be explicitly initialized using the target field (e.g., `Word { f: 1.0 }`).
- Unions may contain non-copy types. However, finalizing a union containing non-copy types is entirely a manual responsibility, as the compiler does not know which field to destruct.
- Unions may be nested safely within other composite types.
- The memory layout of a union is guaranteed to be stable and predictable *only* if decorated with `@repr(C)`.

### Why

Some interop and bit-level tasks require this, but safe code should normally use `enum` or anonymous sum types.

---

## 6.8 Type aliases and opaque types

```aster
type Meter = F64
opaque type FileHandle
```

- `type` is a synonym.
- `opaque type` is nominally distinct and representation-hidden outside its defining module.

### Why

This gives both convenience and encapsulation.

---

## 6.9 Interfaces

Aster uses interfaces for capabilities and abstraction.

```aster
interface Equatable do
    fun eq(self: ref Self, other: ref Self) -> Bool
end
```

Associated types and constants are supported, along with constraints and Generic Associated Types (GATs):

```aster
interface Sequence do
    // Associated types can have bounds
    type Element where Element: Equatable
    const BUFSIZE: Nat
    fun next(self: mut Self) -> Maybe[Element]
end

interface Allocator do
    // Generic Associated Types (GATs) are supported.
    // The associated type itself takes generic parameters.
    type Ptr[T]
    fun alloc[U](self: mut Self, value: U) -> Ptr[U]
end
```

Generic interfaces are supported too:

```aster
interface Parser[Input] do
    type Output
    fun parse(self: ref Self, input: Input) -> Output
end
```

### Region-Dependent Associated Types
To support advanced borrow patterns like "Streaming Iterators" (where the yielded item borrows from the iterator itself), associated types intrinsically tie into the region `depends` inference model without needing lifetime syntax.

```aster
interface Stream do
    type Element

    // The type system natively understands that the returned Element
    // is region-bound to `self` because of the depends clause.
    fun next(self: mut Self) -> Maybe[Element] where return depends(self)
end
```

### Rules

- Interfaces are not class hierarchies.
- Interfaces declare required operations and associated types/constants.
- A type conforms explicitly using `conform`.
- **Self Keyword:** `Self` is a built-in type alias representing the implementing type. Within existentials (`any Interface`), resolving `Self` is only valid if the interface is object safe.
- **Object Safety:** An interface can only be converted into a runtime existential (`any Interface`) if it is "object safe." An interface is not object safe if it contains methods returning `Self` (other than the receiver), takes `Self` by value (other than the receiver), or contains associated types/constants that are not strictly bound at the existential boundary.
- **Existential associated types:** `any Sequence where Element == U8` allows existentializing an interface with associated types. Region-dependent associated types generally prevent existentialization unless fully instantiated.

### Why

This gives static polymorphism and optional runtime existentials without OO inheritance complexity, while ensuring that complex lifetime dependencies (like streaming iterators) can be expressed natively.

## 6.9.1 Interface Intersection

When a type must provide multiple capabilities, interfaces can be intersected using the `&` operator. This applies to both generic constraints and runtime existential values.

```aster
interface Reader do
    fun read(self: mut Self, buf: mut Span[Byte]) -> Usize
end

interface Writer do
    fun write(self: mut Self, buf: ref Span[Byte]) -> Usize
end

// Existential intersection: a single runtime value bridging two interfaces
fun stream_data(device: mut any (Reader & Writer)) do
    // streaming logic
end
```

### Rules
- `A & B` creates a compound interface requirement.
- A type conforms to `A & B` if and only if it explicitly conforms to both `A` and `B`.
- Intersected existentials (`any (A & B)`) compile to a single pointer accompanied by a unified virtual method table (or a multi-vtable structure, as determined by the compiler ABI).
- Intersection types are explicitly restricted to interfaces; they cannot be used to combine structural open records.
- Method name collisions between intersected interfaces are compile errors unless explicitly disambiguated at the call site.

### Why
Without subtyping or interface inheritance, developers often resort to defining empty "marker" interfaces (`interface ReadWrite`) just to accept objects with multiple capabilities. Intersections solve the "trait explosion" problem cleanly using basic set theory.

## 6.9.2 Trait Object / Existential Borrow Semantics Formalization

Because Aster infers regions rather than exposing them as inline parameters, the semantics of translating a concrete type $\tau$ containing intrinsic borrow Regions into an existential type (`any Interface`) must be formalized to guarantee soundness at the erasure boundary.

Mathematically, when a value of type $\tau$ is coerced to an existential `any Interface`, the compiler synthesizes a packaged type representation:

$$ \exists (\tau : \text{Type}, \bar{O} : \text{OriginSet}). (\tau, \text{VTable}_\tau, \bar{O}) $$

Here, $\bar{O}$ represents the conflated union of all CFG Origins ($O$) actively held within the fields of $\tau$ at the moment of existentialization.

### Formal Rules
1. **Origin Stamping:** The existential value `any Interface` internally inherits the bounds of $\bar{O}$. If $\tau$ contains no borrows, $\bar{O} = \emptyset$, and the existential has no boundary restrictions.
2. **Existential Liveness:** Any function accepting `any Interface` inherently creates a CFG liveness bound against $\bar{O}$. The existential object absolutely cannot outlive the shortest-lived loan mapped into $\bar{O}$.
3. **Mutability Inheritance:** If $\bar{O}$ contains *any* `Unique` (`mut`) loan, the resulting `any Interface` value is intrinsically typed as a mutable borrower in the CFG. Any aliasing or sharing of this specific existential instance is a compiler error.
4. **Method Reborrowing:** When a method `fun foo(self: ref Self) -> ref T` is invoked on `any Interface`, the returned borrow $O_{ret}$ is mathematically guaranteed to be a sub-region (reborrow) of $\bar{O}$ through the existential wrapper. The virtual dispatch layer enforces this at the ABI level by treating the opaque data pointer exactly as it would a struct reborrow.

This formal mechanism ensures that type erasure never implies region erasure, preserving 100% of the memory safety guarantees without requiring the developer to annotate `any Interface + 'a`.

---

## 6.10 Conformance

```aster
conform Point to Equatable do
    fun eq(self: ref Point, other: ref Point) -> Bool do
        self.x == other.x and self.y == other.y
    end
end
```

When conforming a generic type, generic parameters are inherited implicitly rather than redeclared, with exact specializations managed via the `where` clause:

```aster
// Assuming Heap was declared as `pub struct Heap[Element]`
conform Heap to Equatable where Element: Equatable do
    fun eq(self: ref Self, other: ref Self) -> Bool =
        self.value == other.value
end
```

Specifying associated types and constants in `conform` blocks uses standard assignment. This includes instantiating Generic Associated Types:

```aster
conform Buffer to Sequence do
    type Element = U8
    const BUFSIZE: Usize = 1024
    fun next(self: mut Buffer) -> Maybe[U8] = // logic omitted
end

// Instantiating a GAT inside a conform block
conform Arena to Allocator do
    type Ptr[T] = ArenaPtr[T]
    fun alloc[U](self: mut Arena, value: U) -> ArenaPtr[U] = // logic omitted
end
```

### Rules

- Each `(Type, Interface)` pair has at most one active conformance *per lexical scope*.
- **Implicit Generic Inheritance:** When conforming or extending a nominal generic type (or an intrinsic type from Section 4.1 like Span[T]), the developer does not redeclare generic binders (no conform[T]...); the generic parameters defined on the original declaration are implicitly inherited into the lexical scope (e.g., extend Graph do). For built-in prefix and array type constructors that lack a nominal declaration (ptr T, ref T, mut T, [T; N]), the canonical type parameter T (and const N: Nat) is bound directly in the target type expression (e.g., extend ptr T do or conform [T; N] to ...). If an existing nominal type is supplied instead (e.g., conform ref Matrix to ...), it targets that concrete type and inherits its generic parameters, if any. Concrete specialization of a generic parameter is always achieved via equality constraints in the where clause (e.g., where T == U8).
- **No Orphan Rules (Lexical Coherence):** Aster completely eliminates the Orphan Rule through Lexically Scoped Witness Resolution. You can implement any interface for any type anywhere. Conformances are treated as implicit, lexically scoped objects (Witness Tables). If Module C calls a function in Module A that requires a conformance, the compiler silently passes the Witness Table representing the specific conformance active in Module C's lexical scope as a hidden argument.
- **Overlapping Conformances:** Overlaps are perfectly legal. If a lexical scope imports multiple conflicting conformances, the compiler flags an ambiguity *only when the interface is invoked*. The developer must explicitly disambiguate at the conflict site using `using conform`.
- **Structural Conformance Limits**: Conformances and extensions can only be applied to nominal types (struct, enum, opaque type), compiler-intrinsic types (Section 4.1), and built-in pointer, borrow, and array constructors (ptr T, ref T, mut T, [T; N]). Anonymous sum types (A | B), intersection types (A & B), tuples, and structural records ({ ... }) natively reject independent conformances and extensions, avoiding coherence and overlap ambiguity.
- Conformance is explicit; the compiler never invents it.
- **Dispatch Rules & Trait Objects:** Dispatching `any Interface` methods uses a stable vtable ABI structure pointing to the specific conforming implementations. If you use dynamic dispatch, the compiler constructs the vtable at the exact line of code where the concrete type is coerced into the `any` object, using whichever conformance is *currently in lexical scope*.

### Why

This keeps generic behavior coherent while avoiding ad hoc trait ambiguity, hidden conversions, and the immense developer pain of arbitrary "Orphan Rules" or "Lattice Rules" common in strictly globally coherent languages.

---

## 6.11 Extension blocks

Inherent methods:

```aster
extend Point do
    fun len(self: ref Point) -> F64 = sqrt(self.x * self.x + self.y * self.y)
end
```

Nested types and lexical capture utilizing implicitly inherited generic parameters:

```aster
// Assuming Graph was declared as `pub struct Graph[Node]`
extend Graph do
    // Nested types implicitly capture outer generic parameters (e.g., Node)
    pub struct Edge[W] do
        pub weight: W
        pub target: Node // Lexically captures Node from Graph[Node]
    end
end
```

### Rules

- `extend` adds inherent methods, associated functions, or nested type declarations (`struct`, `enum`, `union`, `type`).
- The first parameter named `self` (or `ref self`, `mut self`) enables method-call sugar.
- `extend` is module-scoped and cannot silently overlap with another inherent extension of the same name and signature.
- Overlapping `extend` blocks targeting the exact same inherent method name for the same type, whether in the same or separate modules, trigger a direct compilation error.
- **Generic Type Capture:** A nested type implicitly captures all generic parameters and const generics of its enclosing `extend` block. Inside `extend Graph`, a declared `struct Edge` intrinsically knows what `Node` is.
- **No Instance Capture:** Nested types are purely compile-time namespace and type-scoping constructs. They **never** contain hidden pointers to an instance of the outer type, ensuring memory layout (`size_of` and `align_of`) remains strictly predictable and zero-overhead.
- **Valid Target Types & Generic Binding**: extend follows the exact same target and generic-binding rules as conform (Section 6.10). Nominal and Section 4.1 intrinsic types inherit their declared generic parameters implicitly (extend Graph do), while built-in pointer, borrow, and array constructors bind their canonical parameter T (and const N: Nat) directly in the target type (extend ptr T do). Anonymous sum types, intersection types, tuples, function types, and structural records cannot be extended.

### Why

This gives a clean place for methods without forcing all behavior into interfaces.

---

## 6.12 FFI declarations

```aster
extern "C" do
    fun strlen(s: ptr Byte) -> Usize
end
```

### Rules

- `extern` declarations have no body.
- Foreign calls are `unsafe` by definition.
- Foreign ABI and layout guarantees must be explicit.

### Why

Native interop is essential, but it must be explicit to remain safe and understandable.


## 6.13 Delegation

Aster enforces "composition over inheritance." To prevent the boilerplate of manually forwarding methods to inner fields, Aster provides explicit delegation.

```aster
pub struct SecureStream do
    pub inner: TcpStream
    pub cipher: Cipher
end

// Delegate interface conformance entirely
conform SecureStream to Reader do
    delegate to inner
end

// Delegate specific inherent methods
extend SecureStream do
    delegate duplicate, close to inner
end
```

### Rules
- `delegate to field` inside a `conform` block automatically implements the interface by forwarding all required methods to the specified struct field. Target fields must exactly match the interface requirements.
- `delegate method1, method2 to field` inside an `extend` block forwards specific inherent or interface methods. Delegation strictly forbids implicitly renaming methods.
- Delegation is a compile-time AST expansion. It has zero runtime overhead.
- **Visibility Restrictions:** Delegation strictly respects private visibility bounds. A public type cannot delegate to a private field's methods if those methods are themselves private, nor can delegation be used to leak access to private structures. The delegated interface methods are exposed only if the original type explicitly conforms to the interface publicly.

### Why
The primary ergonomic advantage of OOP inheritance is automatic method forwarding to the "base" class. Delegation provides this exact convenience while keeping the memory layout explicit, avoiding fragile base classes, and ensuring that composition remains the primary architectural tool.

---

## 7. Expressions and control flow

Aster is fundamentally expression-oriented: every block evaluates to a value. If a block is empty, it intrinsically evaluates to `Void`.

---

## 7.1 `if`

```aster
// Standard conditional expression
let val = if x > 0 then
    x
else if x < 0 then
    -x
else
    0
end

// Pattern-binding conditional
if let some(user) = fetch_user() then
    print(user.name)
end
```

### Rules

- **Expression Orientation:** `if` is always an expression. Aster does not possess a distinct "statement" form of `if`.
- **Condition Types:** The condition evaluated by an `if` must be either:
  1. An expression that strictly evaluates to `Bool`. Aster performs zero implicit "truthiness" coercions (e.g., integers, pointers, and optionals cannot be implicitly evaluated as booleans).
  2. A pattern-binding condition using `let` or `var` (e.g., `if let Pattern = expr`). The branch executes if and only if the pattern successfully matches the expression.
- **The Omitted `else` Rule:** If an `if` expression lacks a final `else` branch, the entire expression inherently evaluates to the `Void` type. Consequently, the `then` branch must also evaluate to `Void` (or diverge via `Never`). The compiler will strictly reject the code if the `then` branch yields a value, as Aster refuses to silently discard computed data or implicitly invent a `T | Void` union.
- **Branch Unification:** When an `else` (or `else if`) is provided, all branches are type-checked together to determine the overall type of the `if` expression. Resolution follows strict hierarchy:
  1. **Identity:** If all reachable branches evaluate to the exact same type `T`, the expression evaluates to `T`.
  2. **Divergence:** If any branch diverges (evaluates to `Never` via `return`, `break`, `continue`, or `panic`), it is completely ignored during type unification.
  3. **Sum Type Inference:** If the branches evaluate to differing types (e.g., `T` and `U`), the compiler intrinsically widens the result into an anonymous sum type (`T | U`). If the surrounding context does not expect this sum type, or if the types are mathematically invalid to union (e.g., attempting to union an untagged `union` without an explicit coercion path), it is a compile error.

### Why

By defining exact unification rules, we eliminate the ambiguous "statement vs. expression" parser hacks found in older languages. Forcing an omitted `else` to strictly require `Void` branches prevents accidental data loss (e.g., forgetting to handle the `else` case of a calculation), while automatic sum-type inference makes heterogeneous branching perfectly safe and zero-friction.

### 7.2.1 Flow Typing for Anonymous Sum Types

Aster has anonymous sum types (`A | B`). To make them ergonomic and safe to use without constant destructuring, Aster supports **Flow Typing** via the `is` operator. Unlike untagged `union`s, anonymous sum types intrinsically carry a compiler-generated inline tag. If you check the type of a union, the compiler automatically narrows the type binding within that control flow block.

```aster
fun print_id(id: Text | U32) do
    if id is Text then
        // `id` is natively treated as `Text` here. No unwrapping/casting needed.
        print(id.to_uppercase())
    else
        // `id` is natively `U32` here.
        print(id + 1)
    end
end
```

### Rules
- The `is` operator strictly accepts a union on the left and one of its constituent types on the right.
- Flow typing works transparently with `if`, `when` guards, and early `return` checks.
- Within the truthy branch of an `is` check, the union binding is natively treated as the narrowed type.

---

## 7.2 `match`

```aster
match value do
    case none => 0
    case some(x) => x
end
```

### Rules

- Pattern matching is exhaustive for sealed enums and closed unions. The compiler assesses usefulness and exhaustiveness against all intersections of variant states.
- Structural destructuring via `match` or `let` requires strictly matching all fields, or explicitly ignoring remainders using `..` (e.g., `case Point { x, .. }`).
- `match` evaluating branches of different types will return a union type.
- `case` order matters.
- `else` is allowed as a fallback.
- Guards are allowed, but guards cannot bind variables:
- Pattern matching on open primitive domains (like `I32`, `F64`, or `Text`) strictly requires an `else` branch or mathematically exhaustive range coverage (e.g., `case 0..10 =>`), as the compiler cannot realistically verify billions of discrete cases.

```aster
case some(x) when x > 0 => x
```

### Why

Exhaustive matching is one of the best ways to prevent runtime category errors.

---

Based on the principles established throughout the Aster specification—specifically regarding interface conformances (6.9, 6.10), borrow dependency boundaries (8.1.1), and type-directed behavior (4.2, 5.3)—the `for` loop syntax sits at the intersection of syntactic sugar and core memory semantics.

To make the distinction between zero-cost primitive iteration and standard library interface iteration coherent, **Section 7.3** should be expanded as follows:

---

## 7.3 Loops

```aster
while cond do
    // loop body
end

// Loops require explicit binding modes: move, ref, or mut
for ref Point { x, y } in polygon do
    // loop body
end

// Loops are expressions with completion branches
let result = for move item in items do
    if item.is_target() then
        break item
    end
else
    DefaultItem()
end

'outer loop do
    // loop body
    break 'outer 42
end
```

### Rules

- `while` and `for` are expressions. If no `else` block is provided, they natively evaluate to `Void`.
- **Completion Branch:** An `else` block attached to a `for` or `while` loop executes *only* if the loop runs to natural exhaustion (i.e., the loop completes without hitting a `break` statement). This allows for clean "search and fallback" expressions.
- Loop labels are prefixed with an apostrophe (e.g. `'label`).
- `loop` can return a value via `break value`.
- `continue` skips to the next iteration. Both `break` and `continue` intrinsically evaluate to the `Never` type, as they diverge control flow.

### 7.3.1 Iteration Modes and Interface Desugaring

Iteration in Aster explicitly decouples the *collection* from the *iteration state*. Unlike languages that require distinct `.iter()`, `.iter_mut()`, and `.into_iter()` methods on every collection, Aster leverages its first-class borrow types (`ref T`, `mut T`) and lexically scoped conformances.

The explicit binding mode in the loop (`move`, `ref`, `mut`) dictates exactly how the target expression is borrowed *before* the iterator is constructed. The standard library provides two core interfaces for this:

```aster
interface Iterable do
    type Iter where Iter: Sequence
    fun iterate(self: Self) -> Iter
end

interface Sequence do
    type Element
    fun next(self: mut Self) -> Maybe[Element]
end
```

When you write a `for` loop over a custom collection, it desugars directly based on the binding mode:

```aster
// 1. Source explicitly written by the programmer
for ref item in collection do // loop body end

// 2. Syntactic Desugaring by the compiler
var _iter = (ref collection).iterate() // Looks for `Iterable` on `ref Collection`
while true do
    match _iter.next() do
        case some(item) => // loop body
        case none => break
    end
end
```

By conforming `Collection` to `Iterable`, `ref Collection` to `Iterable`, and `mut Collection` to `Iterable`, the library author perfectly controls value consumption, immutable iteration, and mutable iteration without polluting the inherent method namespace.

### 7.3.2 Primitive Lowering (Arrays, Spans, and Ranges)

To guarantee strict C-level performance even in unoptimized or debug builds, the Aster compiler **intrinsically intercepts** iteration over core primitive contiguous types (`[T; N]`, `Span[T]`, and structural range objects like `0..10` (`Range`) and `0..=10` (`RangeInclusive`)).

For these types, the compiler completely bypasses the `Iterable` and `Sequence` interfaces. It lowers the `for` loop directly into a primitive, bounds-checked pointer or index loop at the AST level:

```aster
let buffer: [U8; 32] = [0 for move _ in 0..32]

// Source code
for mut byte in buffer do
    *byte = 0
end

// Compiler intrinsically lowers this directly to:
var _idx: Usize = 0
let _len: Usize = buffer.len
while _idx < _len do
    // The compiler emits a direct, intrinsically safe memory access
    var byte = unsafe_intrinsic_index_mut(buffer, _idx)
    *byte = 0
    _idx = _idx + 1
end
```
Because the compiler knows the exact structural layout of Spans and Arrays, this bypass avoids the allocation of an iterator state machine entirely and guarantees that the memory access patterns are perfectly transparent to the target IR optimizer for autovectorization (SIMD).

### 7.3.3 Streaming Iterators and Borrow Boundaries

Because Aster relies on formal region inference and API boundary constraints (`depends`) instead of lifetime syntax, `for` loops seamlessly handle **Streaming Iterators**—iterators that yield elements inherently tied to the iterator's own mutable state (like a buffer reading chunks from a file).

If a custom `Sequence` conformance defines its `next` method with a `depends` clause:
```aster
fun next(self: mut Self) -> Maybe[Element] where return depends(self)
```
The compiler's region inference engine intrinsically understands that the yielded `item` in the `for` loop body cannot outlive the current loop iteration. If the programmer attempts to push `item` into an external array or return it from the function, compilation fails immediately with a clear region violation. The `for` loop naturally acts as the strict lexical boundary for the streaming borrow.

### Why

By forcing explicit binding modes (`for ref x`), the reader never has to guess whether a loop consumes a collection or borrows it. By desugaring this mode directly into Aster's borrow types (`ref Collection`), we eliminate redundant API surface area. Finally, intrinsically lowering Spans, Arrays, and Ranges guarantees that basic contiguous iteration has strictly zero abstraction cost, while retaining the expressive power of GAT-based streaming interfaces for custom data structures.

## 7.4 `defer`

```aster
fun read_file(path: Text) -> Text do
    let f = open(path)
    defer f.close()
    // file usage logic
end
```

### Rules

- `defer` runs at scope exit in reverse order of appearance.
- `defer` runs on `return`, `break`, `raise`, and `panic` unwinding.
- Deferred code must be infallible and non-suspending.

### Why

This gives deterministic cleanup without exception-finally boilerplate or hidden GC dependence.

---

## 7.5 Pattern bindings

```aster
let Point { x, y } = p
let (a, b) = pair
let _ = side_effect_function()     // Explicitly discarding a return value
let move Point { x, y } = owned_point
```

### Rules

- Binding by pattern respects the ownership of the source.
- On borrowed sources, patterns bind borrows.
- On owned sources, patterns may move values out.
- Structural destructuring requires strictly matching all fields, or explicitly ignoring remainders using `..` (e.g., `let Point { x, .. } = p`). *Note: Do not confuse this with `...`, which is reserved exclusively for type-level open record constraints.*
- `move` forces move semantics in patterns.
- **The Wildcard _**: The `_` pattern matches any value and explicitly discards it without binding it to a name. Crucially, matching against `_` does not trigger a move, nor does it extend the liveness of the value. It acts as an explicit sink. This is strictly required to discard unused return values from functions, as Aster's expression-oriented rules forbid silently dropping computed data.

### Why

This makes destructuring precise and predictable.

---

## 7.6 `raise`, `handle`, and `try`

Recoverable errors are explicitly typed effects.

```aster
fun parse_nat(s: Text) -> Usize raises ParseError do
    // parsing logic
end
```

Raise:

```aster
raise ParseError.BadDigit
```

Handle:

```aster
handle parse_nat(text) do
    case ParseError.BadDigit => 0
    case ParseError.Empty => 1
end
```

Propagate:

```aster
let n = try parse_nat(text)
```

### Rules

- `raises E1, E2, etc.` takes an explicit list of independent error types; it does not merge them into an implicit row-polymorphic set, but distinct concrete effects.
- If a function signature declares multiple distinct effects (e.g., `raises IOError, ParseError`), the compiler intrinsically compiles its error return channel as a flattened anonymous union type (`IOError | ParseError`) under the hood.
- At runtime, raised errors are represented efficiently—usually as an inline union optimized by the compiler, or a fat pointer for larger existentials.
- `raise` can only appear in a function that declares the corresponding `raises` effect.
- `try expr` strictly desugars to: evaluating the expression, and if it yields an error effect, returning immediately with that error bound to the calling function's matching `raises` signature.
- `handle` is an expression form. It binds intercepted error values strictly via normal `case` pattern mechanics.
- Handlers can partially handle an error space. Any unhandled cases are implicitly re-raised to the caller context.
- Raised errors safely cross `async` suspension boundaries without issue.

### 7.6.1 Panic and Unwinding Semantics
Aster distinguishes between recoverable effects (`raises`) and fatal state corruption (`panic`). By default, `panic` initiates a stack unwinding process. **During unwinding, all `defer` blocks and `finalize` implementations are executed deterministically.** If a `panic` occurs *during* an unwinding `finalize` or `defer`, the process immediately and unconditionally aborts.

For embedded or resource-constrained targets, the compiler provides a configuration flag (e.g., `-panic=abort`) which completely disables unwinding, bypassing all destructors and halting the process instantly. Safe code must never rely on `panic` unwinding for memory safety—it is strictly a mechanism for clean teardown of resources.

During unwinding, all `defer` blocks and `finalize` methods are executed deterministically. If a `panic` occurs *during* an unwinding `finalize` or `defer`, the process immediately and unconditionally aborts.

**Unwinding Exemption for Linear Types:** To prevent double-panic process aborts, `finalize` implementations of linear resources (such as `Task[T]`) must verify if they are being dropped within an active unwinding context (queried via the intrinsic `aster_is_unwinding()`). If executed during unwinding, the destructor must suppress its standard "Linearity Violation" panic. Instead, it must degrade to a safe, emergency cancellation signal and immediately return, allowing the parent thread's active unwinding path to complete without triggering a fatal abort.

### Why

This avoids exceptions as an implicit side channel while staying far less cumbersome than manual error-object plumbing everywhere.

---

## 7.7 Arithmetic and Operators

- **Evaluation order:** All arithmetic is evaluated strictly left-to-right.
- **Compound Assignment:** Aster supports compound assignment operators (`+=`, `-=`, `*=`, etc.) which perform in-place mutation safely and efficiently. These operators directly map to standard library interfaces (e.g., `core.ops.AddAssign`).
- **Overflow behavior:** By default, in safe code, signed and unsigned integer overflow behaves deterministically by panicking (trapping).
- **Explicit Wrapping:** Programmers must use specific wrapping operators (`+%`, `-%`, `*%`) for expected overflow behavior.
- **Shifts & Zero-Division:** Shifting by a count out-of-range or dividing by zero will unconditionally trap in safe code.
- **Floating Point:** Float NaN handling perfectly aligns with IEEE 754 standards (meaning `NaN == NaN` resolves to false).
- **Literals:** Numeric literals are contextually typed up to the point of inference, falling back to `I64` or `F64` if strictly unconstrained. Any compile-time constant arithmetic causing an overflow is evaluated as a strict compiler error.
- **Operator Overloading:** Aster does not support ad-hoc function overloading for operators. Instead, mathematical (`+`, `-`, `*`) and bitwise operators strictly map to generic standard library interfaces (e.g., `core.ops.Add`). Overloading is achieved by conforming types to these interfaces.
- **Operator Borrows:** Callers can explicitly overload operators on borrowed types (e.g., `conform ref Matrix to Add[ref Matrix]`), making `ref a + ref b` valid syntax for non-consuming mathematical operations.
- **Locked Operators:** Structural and control flow operators (`and`, `or`, `=`, `..`, `..=`, `.`) are language primitives. They do not map to interfaces and strictly cannot be overloaded.

---

## 7.8 Array Indexing and Slicing

Indexing (`arr[i]`) and slicing (`arr[a..b]`) are core ergonomic features that desugar to the standard library `Subscript` interface.

```aster
interface Subscript[Index] do
    type Output

    // Because the return types explicitly use `ref` and `mut`, Aster's
    // native borrow inference automatically deduces `where return depends(self)`.
    fun at(self: ref Self, index: Index) -> ref Output
    fun at_mut(self: mut Self, index: Index) -> mut Output
end
```

### Rules
- **Bounds Checking:** Unconditional bounds checking is the default. If an `index` is out of bounds, the program deterministically panics and aborts.
- **Failable Indexing:** To bypass panics safely without verbose method calls, Aster provides failable indexing syntax: `arr[?i]`. This natively evaluates to a `Maybe[ref Output]` (or `Maybe[mut Output]`), representing safe access.
- **Slicing:** The exclusive range operator (`..`) produces a `Range` struct, while the inclusive range operator (`..=`) produces a distinct `RangeInclusive` struct. Passing either range type to the subscript operator of an array or span yields a contiguous span.
- **Output Types:** The `Subscript` conformance for discrete indices uses `type Output = T`, yielding standard thin references (`ref T` and `mut T`). The conformances for both `Range` and `RangeInclusive` slicing use `type Output = Span[T]`, yielding fat pointers (`ref Span[T]` and `mut Span[T]`).
- **Return by Value (No Dangling References):** Because `Span[T]` intrinsically represents a dynamically sized view, returning `ref Span[T]` or `mut Span[T]` does **not** return a dangling thin pointer to a local temporary. The compiler intrinsically compiles `ref Span[T]` and `mut Span[T]` as 2-word fat pointers (data pointer + length) that are safely returned directly by value at the ABI level.
- **Intrinsic Conformances:** Primitive arrays (`[T; N]`) and spans (`Span[T]`) are treated by the compiler as intrinsically conforming to `Subscript[Usize]`, `Subscript[Range]`, and `Subscript[RangeInclusive]` in all scopes. The compiler inherently generates the appropriate bounds-checked method resolution natively without requiring a physical `conform` block to exist in the standard library.

```aster
let buffer: [U8; 32] = [0 for move _ in 0..32]

// Discrete indexing (Desugars to Subscript yielding `ref U8`)
let first: ref U8 = buffer[0]

// Slicing (Desugars to Subscript yielding the fat pointer `ref Span[U8]`)
let sub_span: ref Span[U8] = buffer[10..20]

// Failable access
if let some(val) = sub_span[?15] then
    print(*val)
end

// Mutable slicing requires a mutable array and yields mutable access
var mut_buffer: [U8; 32] = [0 for move _ in 0..32]

// The compiler sees the requested `mut Span[U8]` type, automatically
// invokes `at_mut`, and implicitly borrows `mut_buffer` mutably.
let mut_span: mut Span[U8] = mut_buffer[0..5]
mut_span[0] = 42
```

---

## 7.9 Comparison and Ordering

- **Equality Semantics:** Slices (that is: `ref Span[T]` and `mut Span[T]`), `Text`, and `Bytes` are compared via structural value equality. Pointers and references compare strictly via address equality. Function items are completely un-comparable. Anonymous sum types intrinsically leverage their tag data, while untagged unions are strictly illegal to compare without an explicit external tag or `unsafe` evaluation.
- **Short-circuiting:** Logical operators (`and`, `or`) strictly evaluate and short-circuit from left to right.
- **Language Integration:** General equality (`==`) and ordering (`<`, `>`) are governed entirely by library conformances (`interface Equatable`, `interface Comparable`).

---

## 7.10 Pipeline Operator

To prevent deep nesting of function calls and avoid forcing developers to attach everything to `extend` blocks purely for ergonomics, Aster features a pipeline operator (`|>`).

```aster
// Without pipeline
let result = process(filter(read_file("data.txt"), is_valid))

// With pipeline (Data flows left-to-right)
let result = read_file("data.txt")
          |> filter(is_valid)
          |> process()
```

### Rules
- The `|>` operator transparently passes the evaluated result of the left-hand side as the **first argument** to the right-hand function call.
- It associates strictly left-to-right.
- This allows functional, verb-oriented programming to read cleanly from top to bottom, making data-transformations incredibly ergonomic without requiring object-oriented method chaining.

---

## 8. Functions, calls, closures, and methods

## 8.1 Parameter passing and API Boundaries

Parameters may be:

- owned / by value: `x: T`
- immutable borrow: `x: ref T`
- unique mutable borrow: `x: mut T`
- specified with defaults: `x: T = default_expr`

Example:

```aster
fun len(xs: ref Span[T]) -> Usize = xs.len
```

### Rules

- Borrow insertion is automatic when safe and unambiguous.
- Explicit `ref` and `mut` at call sites are allowed.
- No implicit user-defined conversions.
- Copyable values are copied automatically when passed by value.

### Why

This keeps call sites clean without requiring the programmer to write borrow syntax everywhere.

### 8.1.1 Borrow Dependency Inference (The API Boundary)
Because Aster completely banishes lifetime syntax (like `'a`), it enforces strict rules at the function boundary to preserve **separate compilation**. A caller must definitively know the memory constraints of a returned reference solely by looking at the function signature, without the compiler examining the function body.

**Honesty about the API Boundary:** While Aster rigorously eliminates inline lifetime sigils, the `depends` clause is conceptually a simplified lifetime boundary constraint. The compiler tracks the complex region graph internally, but mathematically requires these explicit output-depends-on-input declarations to guarantee sound separate compilation.

For the most difficult memory patterns: Self-referential structs are explicitly forbidden in safe Aster code (they strictly require standard library indirection like `Heap` or `Counted`). Iterator types yielding internal borrows natively utilize Region-Dependent Associated Types (GATs heavily restricted by `depends` bounds). Callbacks capturing borrows expose those borrow modes structurally within their own anonymous function signatures.

**Elision Rules:**
1. **Single Input Borrow:** If a function takes exactly one borrow and returns a borrow, the compiler automatically infers that the returned borrow depends on the input borrow.
2. **Multiple Input Borrows:** If a function takes multiple borrows and returns a borrow, it is a **hard compile error** unless the programmer specifies the dependency using a structural constraint in the `where` clause.
3. **Borrowed Structs:** Structs containing references inherently capture those borrow regions and are subject to the exact same `depends` boundary rules as primitive references.
4. **Multiple Provenance:** If a returned struct contains multiple borrowed fields originating from different inputs, the `depends` constraint tracks the union of those regions. (e.g., `fun split(a: ref Span, b: ref Span) -> Pair where return depends(a, b)`). Aster trades the ability to return completely independent unlinked references in a single struct for the absolute elimination of lifetime syntax. If a struct containing multiple references is returned, their lifetimes are conflated into the strictest intersection.
5. **Closures and Callbacks:** Closures capturing borrows intrinsically expose those borrow regions in their structural function type. If a function accepts a closure and returns a reference derived from it, it must declare `depends(closure_param)`.
6. **Async Tasks:** Because `async fun` returning a `Task[T]` inherently captures inputs into its state machine, the compiler implicitly attaches `depends` constraints to the returned `Task[T]` for any borrowed inputs, seamlessly bridging async and borrow-checking models without manual annotations.

```aster
// ERROR: Ambiguous return borrow. The compiler refuses to guess.
fun select_best(a: ref Config, b: ref Config) -> ref Config

// SUCCESS: Explicit dependency contract without lifetime syntax.
fun select_best(a: ref Config, b: ref Config) -> ref Config
    where return depends(a, b)
do
    if a.version > b.version then a else b end
end
```

### Rules

- Borrow insertion is automatic when safe and unambiguous.
- Explicit `ref` and `mut` at call sites are allowed.
- No implicit user-defined conversions.
- Copyable values are copied automatically when passed by value.
- `depends(...)` bounds strictly dictate the caller's borrow constraints. If a returned borrow depends on two inputs, the caller must ensure both input bindings outlive the returned reference.

### Why

This solves the single hardest UX problem in modern borrow checking. It keeps call sites clean and removes sigil soup from function signatures, while maintaining ironclad API stability and separate compilation guarantees.

---

## 8.2 Closures

Functions are first-class values:

```aster
let inc = fun(x: I64) -> I64 = x + 1
```

Closures inherently compile into anonymous structs generating a uniquely bounded callable interface.

- **Captures & Mutability:** Closures capture outer bindings by inferred minimal region borrow by default. If a closure mutates a captured variable, the closure instance itself inherently becomes a **uniquely borrowed (`mut`) type**. This logically prevents aliasing or copying of a closure that holds mutable external state. (See formalized mapping in Section 9.7.6).
- **Type Signatures:** When passing closures as types, their required borrow mode must be explicitly specified in the function signature if capturing mutable or referenced context (e.g., `cb: mut (I32) -> I32`).
- **Escapes:** Captured borrows cannot syntactically escape their source scope constraints.
- **Moves:** Appending `move fun(...)` forces the closure to capture all state by value. This modifies the capture mode of the inner struct, but does not alter the external closure type signature.
- **Recursion:** Closures strictly cannot be recursive unless allocated behind an indirection (e.g. `Heap`).
- **Function Items:** Global static function definitions yield unique ZST "function item types" that gracefully coerce into the broader closure object type when passed as values.
- **Closure Returns:** A `return` expression inside a closure explicitly returns from the closure itself, yielding the value to the closure's caller. It does not perform a non-local return from the outer defining function.

### Why

This supports ergonomic higher-order programming without hidden heap capture semantics. Tying closure mutability intrinsically to the borrow rules of its captures eliminates subtle data races.

---

## 8.3 Methods

A method is just a function whose first parameter is named `self`.

```aster
extend Point do
    fun norm(self: ref Point) -> F64 = sqrt(self.x * self.x + self.y * self.y)
end
```

Method call sugar:

```aster
p.norm()
```

desugars to:

```aster
norm(p)
```

with normal borrow adaptation.

### Why

Methods should be syntax sugar over functions, not a separate object system.

---

## 8.4 Overloading

Aster strictly **forbids inherent function overloading**. You cannot define multiple `fun` declarations with the same name in the same scope, even if their parameter types differ.

### Rules
If functions perform different semantic actions or operate on fundamentally different memory models, they must have distinct names (e.g., `write_text` vs `write_bytes`). Named default arguments provide the necessary flexibility for differing arities without introducing ambiguity.

Polymorphism and name reuse in Aster are achieved strictly through three mechanisms:
1. **Generic Type Parameters:** `fun process[T](value: T)`
2. **Interfaces:** Defining a shared method name across multiple types via `conform Type to Interface` (which resolves via lexical scope).
3. **View Conversions:** Adapting owned types to borrowed signatures safely at the call site (see Section 8.5).

If a method call shares a name between an inherent `extend` method and an `interface` method, resolution order is strictly deterministic:
1. Exact inherent method signature match
2. Exact interface method signature match (based on lexically scoped conformances)
3. Generic bounds matching

If a collision occurs where the compiler cannot definitively resolve the intent based on this hierarchy, compilation fails immediately, enforcing manual fully-qualified disambiguation (e.g., `Interface::method(value)`).

### Why

Aster deliberately avoids C++-style overload chaos and silent coercion chains. Allowing arbitrary function overloading creates massive API fragility (where adding a new overload silently redirects downstream calls), drastically slows down type inference, and violates Aster's core rule of verb-oriented readability.


## 8.5 View Conversions

To ease the friction between owned values and structural borrows, Aster allows types to define highly restricted `view` conversions.

```aster
extend Text do
    // Defines how an owned `Text` can be safely viewed as a borrowed byte span.
    view fun as_slice(self: ref Text) -> ref Span[Byte] =
        self.bytes
end

fun parse_data(data: ref Span[Byte]) do // parsing logic end

let message: Text = "Hello Aster"

// The compiler unambiguously applies the view conversion.
parse_data(message)
```

### Rules
- A `view fun` must take `self: ref Self` or `self: mut Self` and return a borrowed type (`ref T` or `mut T`).
- `view` conversions are *only* implicitly invoked at function parameter boundaries when the call would otherwise fail due to a type mismatch, and only if exactly one valid `view` conversion exists.
- They are never applied during standard `let` bindings or mathematical expressions.
- They cannot perform allocations, raise errors, or suspend (`async`).
- **Visibility Inheritance:** View conversions strictly respect visibility boundaries. A `view fun` cannot project a private field or nested implementation detail as a mutable or immutable reference if that field is not lexically visible to the call site. The returned reference from a view conversion intrinsically inherits the most restrictive visibility of the source fields from which it was derived.

### Why
In strictly typed systems languages, the impedance mismatch between "smart" owned types (like `String` or `Vec`) and "dumb" borrowed types (like `&str` or spans) creates massive visual noise at call sites. `view` provides the ergonomics of C++ implicit constructors or Rust's `Deref` coercion, but confines the "magic" strictly to borrow-adaptation at function boundaries, preventing unpredictable overload resolution.

---

## 8.6 Context Parameters (Implicit Capabilities)

To avoid threading common capabilities (like custom allocators, loggers, or environment contexts) through every single function signature in a deep call stack, Aster supports context parameters using the `given` keyword.

```aster
// The `given` keyword specifies a context requirement
fun create_buffer(size: Usize) -> Heap[Span[U8]] given alloc: mut Allocator do
    // `alloc` is implicitly available in this scope
    alloc.allocate_bytes(size)
end

// Usage: The caller injects the dependencies using `with`
let my_allocator = SystemAllocator()
let my_logger = ConsoleLogger()
with my_allocator, my_logger do
    // create_buffer implicitly receives the injected context
    let buf = create_buffer(1024)
end
```

### Rules
- A function may declare `given name: Type` requirements after its return type. The required `Type` must strictly be a nominal type (like a `struct` or `interface`). Tuples or primitive types are forbidden to prevent type-directed implicit resolution conflicts. If a function needs multiple contexts of the same underlying type, they must be distinct nominal wrapper types.
- Callers inject these dependencies locally using a `with expr_list do ... end` block. Multiple bindings can be injected simultaneously without nesting blocks.
- Within the `with` block, any function called that requires that specific capability type implicitly receives it.
- This provides zero-friction dependency injection and custom allocators without sacrificing explicit, statically verified type safety.

---

## 9. Memory model and safety

## 9.1 Safe code guarantees

Safe Aster code mathematically guarantees:

- no use-after-free
- no double free
- no data races
- no uninitialized memory observations
- no invalid dereference
- no out-of-bounds access through unchecked safe operations
- no null dereference because null does not exist as a primitive language value
- no type punning except via safe APIs
- no undefined evaluation order

### Rules

- **Safe/Unsafe boundary:** The fundamental rule of Aster's unsafe boundary is that unsafe code assumes absolute responsibility for upholding all safe code invariants before execution returns to a safe context.
- **FFI:** Data races instantiated by external FFI completely bypass Aster's compiler-enforced guarantees, rendering those race conditions Undefined Behavior.
- **Destruction guarantees:** Safe code can rely entirely on deterministic destructors executing cleanly even during unwinding `panic` drops.
- **Allocations:** Safe code universally guarantees that memory allocation never secretly occurs behind the scenes unless purely invoking an explicit standard library collection or heap primitive.

### Why

These are the classic systems-language failure modes, and Aster refuses to make them normal.

---

## 9.2 Deterministic destruction

Owned values are destroyed deterministically.

- Local bindings are finalized in reverse declaration order.
- Struct fields are finalized in reverse field declaration order.
- `defer` runs before local drop, also in reverse order.
- The `Finalizer` interface method `finalize(self: mut Self)` may be implemented for a type and is called automatically.

```aster
conform File to Finalizer do
    fun finalize(self: mut File) do
        self.close()
    end
end
```

### Why

This gives RAII-like reliability without requiring C++-style incidental complexity.

---

## 9.3 Raw pointers and `unsafe`

Raw pointers are available only for low-level work.

```aster
unsafe do
    let p: ptr U8 = addr(buffer[0])
    *p = 42
end
```

### Rules

- Dereferencing raw pointers requires `unsafe`.
- Pointer arithmetic requires `unsafe`.
- Out-of-bounds, invalid aliasing, and lifetime violations through raw pointers are programmer responsibility.
- Strict provenance rules apply intrinsically to all raw pointer mutations.
- `unsafe` is lexical, block-oriented, and can nest safely. Unsafe blocks can call purely safe functions freely without restriction.
- **Hardware Intrinsics:** Standard pointer dereferencing does not prevent the optimizer from eliding redundant reads or writes. Hardware and memory-mapped I/O access strictly requires explicit compiler intrinsics (`volatile_read`, `volatile_write`) to enforce observable side effects.

### Why

Low-level systems code needs escape hatches, but they must be easy to audit.

---

## 9.4 Storage placement

The compiler may place owned values in registers, stack, arenas, or heap as it sees fit, provided observable semantics are preserved.

### Rules

- Placement is not part of source semantics.
- Escape analysis may promote values.
- Stable addresses require indirection or pinning abstractions from the standard library.

### Why

This avoids allocator plumbing in ordinary code while preserving performance.

---

## 9.5 Borrow inference

The compiler mathematically infers borrow regions (non-lexical lifetimes) completely implicitly within function bodies.

### Rules

- The programmer never writes lifetime parameters.
- The compiler inserts region constraints automatically during control-flow analysis.
- **API Boundaries:** The compiler strictly relies on `depends(...)` bounds at function boundaries (see Section 8.1.1). It will never peek into a function body to determine how it links its inputs to its outputs.
- If inference fails or a borrowing conflict arises, the compiler must explicitly report the exact borrow path. Diagnostics are strictly required to suggest safe interventions like `move`, `duplicate`, `Heap`, `Counted`, or manually narrowing the lexical scope.

### Why

This keeps the safety model airtight but removes the "borrow checker as a manual theorem prover" frustration. Programmers only think about memory relationships when defining public API contracts (`depends`), not while shuffling variables inside local algorithms.

---

## 9.6 Interior Mutability and MutBypass

To allow the Standard Library to safely implement concurrency primitives (like `Mutex[T]`) or shared pointers, the core language provides an intrinsic opaque type called `MutBypass[T]`.

### Rules

- `MutBypass[T]` instructs the compiler's alias-analysis engine that immutable references (`ref MutBypass[T]`) are permitted to undergo internal mutation.
- Interacting with or mutating the contents of an `MutBypass` strictly requires an `unsafe` block.
- This provides the necessary mathematical foundation for safe interior mutability without compromising the strict aliasing rules of standard `ref` and `mut` types.

Safe code uses `MutBypass[T]` alongside standard library types like `Counted[T]` to build complex cyclic data structures (like Doubly Linked Lists or Graphs) safely. Alternatively, arena allocators with integer indices can be used to bypass borrow-graph limitations entirely without requiring internal aliasing hooks.

### Why

A memory model has to account for data structures like Mutexes or doubly linked lists. Without an explicit type-system bypass for safe aliasing, these fundamental tools would inevitably trigger undefined behavior.

## 9.7 The Aster Borrow Checking Formalism (Region Graph Model)

Because Aster completely removes inline lifetime syntax, the compiler must rely on a formalized, mathematically decidable Region Graph Model to track memory provenance. This model evaluates purely on the Intermediate Representation (IR) **during borrow-inference queries.**

The Aster borrow checker does not track "lifetimes" as lexical scopes; it tracks **Loans**, **Origins**, and **Liveness** on a Control Flow Graph (CFG).

### 9.7.1 Loans, Origins, and Places

- **Place:** A memory location, such as `x`, `x.y`, or `*p`.
- **Loan:** A discrete event where a Place is borrowed. A loan is created exactly when a `ref` or `mut` expression is evaluated (as defined in **Section 5.3**). A loan is represented as `L(Place, Mode)`, where `Mode` is either `Shared` (`ref`) or `Unique` (`mut`, enforcing the strict exclusive uniqueness established in 5.3).
- **Origin:** An inferred set of Loans. Every reference type (`ref T`, `mut T`) in the compiler's internal type system carries an Origin $O$. When the programmer writes `ref T`, the compiler internally represents this as `ref(O) T`.

```aster
var x = 10       // Place `x`
let y = ref x        // Creates Loan L0(x, Shared). Origin of `y` is {L0}.
let z = y            // `z` copies the reference. Origin of `z` is also {L0}.
```

### 9.7.2 Liveness and Invalidations

A Loan $L$ is considered **live** at a specific node in the CFG if there is any execution path from that node to a future use of an Origin containing $L$.

The borrow checker strictly enforces safety by preventing Place access if a conflicting Loan is live:

1. **Read Access:** A Place cannot be read or copied if there is a live `Unique` (`mut`) Loan covering that Place or any of its overlaps (parents/children).
2. **Write Access:** A Place cannot be mutated if there is *any* live Loan (`Shared` or `Unique`) covering it or its overlaps.
3. **Move Access:** As established in **Section 5.2**, moving a Place inherently invalidates the source binding. A Place strictly cannot be moved if there is *any* live Loan covering it.

### 9.7.3 Structural Reborrowing (Solving Invariance)

Aster generic parameters are strictly invariant (see Section 4.7), and there is no subtyping hierarchy. This creates a technical challenge: a struct `Span[ref T]` containing a long-lived Origin $O_A$ is mathematically a distinct type from `Span[ref T]` containing a short-lived Origin $O_B$.

To allow passing borrowed structs into functions expecting shorter boundaries without subtyping, Aster intrinsically relies on **Structural Reborrowing Coercions**. This directly extends the primitive `mut` reborrowing behavior established in **Section 5.3** to composite types, ensuring seamless interaction with the ownership and copyability rules of **Section 5.2**.

When a borrowed type (or a struct containing borrows) is passed as an argument, assigned via `let`, or returned, the compiler does not attempt to sub-type it. Instead, it generates a fresh Origin $O_{new}$, creates a new Loan $L_{new}$ dependent on the original reference, and implicitly constructs a shallow copy of the struct utilizing the new Origin.

```aster
fun read_span(s: Span[ref U8]) do // read logic end

let buffer: [U8; 32] = [0 for move _ in 0..32]
let long_span: Span[ref U8] = buffer[0..32]

// `long_span` has Origin {L0}.
// `read_span` intrinsically expects its own local Origin {L1}.
// The compiler implicitly inserts a structural reborrow:
// read_span( Span { ptr: reborrow(long_span.ptr), len: long_span.len } )
read_span(long_span)
```

**Rules for Reborrowing vs. Move/Copy Semantics:**
- **Primitive Reborrowing:** `mut T` explicitly reborrows as `mut T` or degrades safely to `ref T`.
- **Copyable Structs:** If a struct contains `ref T` and explicitly derives `@derive(Copy)` (or structurally implicitly copies, per **Section 5.2**), structural reborrowing simply assigns a new, shorter Origin to the inner `ref T` of the copied instance.
- **Non-Copyable Structs:** If a struct contains a `mut T`, it fundamentally cannot derive `Copy` and defaults to Move semantics. However, to prevent passing such a struct from instantly invalidating the caller's binding, structural reborrowing acts as an **implicit borrow coercion**. It evaluates *before* the Move semantic of **Section 5.2** is triggered. The compiler synthesizes an ephemeral, shallow struct where the inner `mut` fields are temporarily reborrowed, and passes this temporary struct to the function. This logically "freezes" the original struct for the duration of the call instead of moving and destroying it.
- **Layout Constraints:** Structural reborrowing strictly applies only to structs whose fields are publicly accessible or where the compiler can intrinsically prove the layout. It cannot peer through `opaque type`.
- **Liveness Constraints:** Reborrowing creates a CFG constraint: the new Loan $L_{new}$ requires the parent Loan $L_{orig}$ to remain live for the entirety of $L_{new}$'s liveness region.

### 9.7.4 Boundary Unification (`depends`)

Function boundaries represent a strict cutoff for CFG analysis. The compiler absolutely will not analyze a function body to determine how output Origins map to input Origins. It strictly relies on the `depends` clause to generate inter-procedural graph constraints.

When a function defines a constraint `where return depends(A, B)`:
1. The internal CFG of the function ensures that the returned Origin $O_{ret}$ is mathematically validated to be a subset of $O_A \cup O_B$.
2. At the call site, the compiler generates a boundary constraint linking the returned reference's Origin to the actual arguments passed to `A` and `B`.
3. If the returned value is kept live, the Origins of both `A` and `B` are forced to remain live.

If a returned struct aggregates multiple references, the single `depends` clause conflates their liveness into the strictest intersection at the call site.

### 9.7.5 Partial Moves and Drop Liveness

Aster implements precise static drop analysis linked directly to the Region Graph, formalizing the guarantees outlined in **Section 5.2**.

- **Partial Invalidations:** When a struct field is moved (e.g., `let move point.x = val`), the parent Place (`point`) is marked as partially uninitialized in the CFG (per **Section 5.2**).
- A partially uninitialized Place strictly cannot be used as a whole object. It cannot be passed to a function, nor can a `mut point` Loan be taken.
- **Drop Liveness:** If a type implements `finalize(self: mut Self)`, the compiler implicitly inserts a `mut` Loan on the Place at the exact CFG node where the value goes out of scope or is explicitly dropped.
- If a Place is partially uninitialized and has a custom `finalize` implementation, the compiler emits a hard error at the drop site. Because destructors take a `mut Self` loan, they require fully initialized memory to execute safely, fulfilling the static drop rules defined in **Section 5.2**.

**Cyclic Evasion Theorem:** If an Origin $O$ maps to a local stack Place, any Loan $L$ bounded by $O$ intrinsically inherits a **Non-Cyclic Bound**. Any struct holding a Non-Cyclic Bound is statically rejected from being unified with the generic parameter $T$ of `MutBypass[T]`. This guarantees that NLL (Non-Lexical Liveness) CFG analysis can trust that local borrows are immune to infinite dynamic liveness extensions caused by un-droppable reference cycles.

### 9.7.6 Closure Capture and Environment Formalization

To verify that closures cannot violate aliasing or region bounds, Aster formalizes closure compilation as a direct translation into the Region Graph.

When a closure expression `fun(x) => e` is parsed, the compiler computes the set of free variables accessed in $e$. This forms the captured environment $\Gamma_{cap} = \{ v_1, v_2, \dots, v_n \}$.

For each variable $v_i$, the compiler determines its capture mode $M_i \in \{ \text{Copy}, \text{Shared}, \text{Unique}, \text{Move} \}$.
1. If $v_i$ is mutated in $e$, $M_i = \text{Unique}$. The compiler issues a Loan $L_i(v_i, \text{Unique})$ scoped to the closure's existence.
2. If $v_i$ is only read, and not intrinsically copyable, $M_i = \text{Shared}$. The compiler issues $L_i(v_i, \text{Shared})$.
3. If `move fun` is used, all captured variables are evaluated under `Move` semantics, strictly invalidating their parent bindings.

The closure is then compiled into an anonymous struct type:
$$ \tau_{clo} = \{ f_1: \text{Mode}(M_1, \tau_1), \dots, f_n: \text{Mode}(M_n, \tau_n) \} $$

**Closure Mutability Theorem:** The type signature of the generated closure object is mathematically derived from its environment struct. If *any* $M_i = \text{Unique}$ inside $\tau_{clo}$, the closure type intrinsically inherits the `Unique` capability bound. Consequently, calling the closure requires a `mut` Loan on the closure object itself (`self: mut Self`). This transitively prevents any aliasing of the captured unique references, completely resolving the classic "aliased mutable closure" soundness hole.

---

## 9.8 Core Calculus and Soundness Proofs

To mathematically guarantee the absence of Undefined Behavior (Section 9.1), Aster's safety model is backed by a formalized operational semantics subset, **Featherweight Aster** ($\lambda_{Aster}$). This calculus rigorously models borrowing, exclusive mutation, and structured regions.

### Syntax
- **Values:** $v ::= n \mid \text{loc}(l) \mid \text{clo}(\rho, x, e)$
- **Expressions:** $e ::= x \mid v \mid \text{ref } e \mid \text{mut } e \mid *e \mid e_1 = e_2 \mid e_1(e_2) \mid \text{let } x = e_1 \text{ in } e_2$
- **Types:** $\tau ::= \text{Base} \mid \text{ref}(O)\tau \mid \text{mut}(O)\tau \mid \tau_1 \xrightarrow{O} \tau_2$
- **Store:** $\mu$, a mapping from locations $l$ to values $v$.
- **Loan Environment:** $\Sigma_L$, a set of active Loans mapped to Regions ($O$).

### Operational Semantics & Typing Rules (Selection)
The typing judgment $\Sigma_L ; \Gamma \vdash e : \tau$ strictly ensures that no expression violates the active loan environment.

**[T-MutBorrow]**
$$ \frac{\Gamma(x) = \tau \quad \Sigma_L \cup \{ L(x, \text{Unique}) \} \text{ is conflict-free}}{\Sigma_L ; \Gamma \vdash \text{mut } x : \text{mut}(O_x) \tau} $$
*(A mutable borrow is well-typed if and only if acquiring a Unique loan on the place introduces no conflicts in the graph.)*

**[T-Deref]**
$$ \frac{\Sigma_L ; \Gamma \vdash e : \text{mut}(O)\tau \quad O \text{ is live in } \Sigma_L}{\Sigma_L ; \Gamma \vdash *e : \tau} $$
*(Dereferencing is valid only if the reference's bounding Origin $O$ is currently live in the CFG loan environment.)*

### Soundness Theorems
Using standard structural operational semantics, Aster's safe subset conforms to the classic Progress and Preservation theorems.

**Theorem 1 (Preservation):**
If a program state is well-typed under a valid loan environment ($\Sigma_L \vdash e : \tau$) and it takes a step of execution ($e, \mu \to e', \mu'$), there exists a valid, updated loan environment $\Sigma_L'$ such that the new state remains well-typed ($\Sigma_L' \vdash e' : \tau$).
*Proof Strategy:* By structural induction on the evaluation contexts. Mutation steps ($*e_1 = e_2$) are proven safe because [T-MutBorrow] guarantees $e_1$ holds a `Unique` loan, precluding any other aliases in $\Sigma_L$ from reading or writing the same location in $\mu$.

**Theorem 2 (Progress):**
If a program state is well-typed ($\Sigma_L \vdash e : \tau$), then either $e$ is already a fully evaluated value $v$, or there exists a valid next state ($e, \mu \to e', \mu'$), or $e$ evaluates to a well-typed `panic` termination.
*Proof Strategy:* By induction on typing derivations. A well-typed expression cannot become "stuck" (e.g., attempting to dereference a dead location or an integer), because the Region Graph ($\Sigma_L$) rejects programs where $O$ outlives its backing allocation, ensuring $l \in \text{dom}(\mu)$ for all accessible borrows.

### Why

By separating Non-Lexical Liveness (the Region Graph) from the Type System (which remains strictly invariant), Aster achieves the exact memory safety of Rust without the immense cognitive burden of covariant lifetime parameters. Programmers pass data fluidly using implicit structural reborrowing, while the compiler enforces mathematical rigor under the hood and at explicit API boundaries.

---

## 10. Errors and effects

Aster uses a small effect system.

Core effects:

- `raises E...`
- `async`
- `unsafe`

### 10.1 Effect Interactions

Effects are entirely independent constructs conceptually, but they compose seamlessly and coherently without breaking language boundaries:
- **`async` and `raises`**: An `async fun foo() raises Error` returns a `Task[T]`. The `raises` effect is temporarily suspended within the task state machine. When the caller evaluates `await task`, the `Error` effect is yielded at the `await` site, where it must be intercepted via `handle`, mapped via `try`, or propagated naturally.
- **`handle` across `await`**: A `handle` block can transparently encompass `await` expressions. If the awaited task raises an error, the `handle` block intercepts it just like any synchronous error.
- **`unsafe async`**: An `async` function can be explicitly marked `unsafe`. This dictates that *invoking* the function to construct the task state machine requires an `unsafe do` block, thereby asserting that all caller preconditions hold across the entire suspension lifecycle. Awaiting the task later does not require a second `unsafe` block.

### Rules

- Functions may declare the effects they can perform. Effects are entirely independent constructs, not arbitrary rows.
- `try` removes a `raises` effect by propagation.
- `handle` removes a `raises` effect by handling.
- `unsafe` is never implicit.
- `async` changes calling convention and must be explicit in the declaration.

### Why

This is more expressive than plain return codes and more predictable than exceptions.

---

## 11. Generics and compile-time power

## 11.1 Generic parameters

Generic parameters may be:

- type parameters: `T`
- const parameters: `const N: Nat`
- higher-kinded parameters for types: `F[_]`, `F[_, _]`

Examples:

```aster
fun id[T](x: T) -> T = x

fun repeat[T, const N: Nat](x: T) -> [T; N] do
    // logic returning array
end
```

### Rules
- Const parameters strictly permit simple pure arithmetic operations and values, and do not execute unchecked effects.
- **Partial Application (HKTs):** Higher-Kinded Types can be structurally applied using `_` as a hole for partial application (e.g., conforming a two-argument type like `Result[_, Error]` to a single-parameter interface like `Functor`).

### Why

This gives the language the expressive power modern generic libraries need without resorting to template abuse.

---

## 11.2 Constraints

Constraints use `where` and are conjunction-only.

```aster
fun sort[T](xs: mut Span[T]) -> Void where T: Comparable
```

Allowed atomic predicates include:

- `T: Interface`
- `T == U`
- `N == M`
- `size_of(T) <= 64`
- `align_of(T) <= 16`
- associated-type equalities such as `T.Element == U`

### Rules

- `where` clauses are decidable by design.
- No disjunction inside `where`.
- No recursive generic bounds are permitted (preventing infinite compiler loops).
- If you need complex logic, use `meta` code or normal runtime code.

### Why

This keeps overload resolution predictable and compilation tractable.

---

## 11.3 Associated types and constants

Interfaces may define associated types (including generic associated types) and associated constants, and may apply bounds to those types.

```aster
interface Sequence do
    type Element where Element: Equatable
    const BUFSIZE: Nat
    fun next(self: mut Self) -> Maybe[Element]
end
```

### Why

This is essential for modern generic abstraction.

---

## 11.4 Overlaps and Lexically Scoped Witness Resolution (LSWR)

Monomorphization of accepted generics is strictly mandatory in Aster, leaving no dynamic box overhead globally. However, instead of enforcing a mathematically rigid, globally closed-world "Specialization Lattice Rule" (SLR), Aster utilizes **Lexically Scoped Witness Resolution (LSWR)**. Overloads or overlapping generic conformances are explicitly permitted.

To achieve predictable inference in million-line codebases, guarantee stable incremental builds, and eliminate "why did this resolve?" confusion, Aster enforces a rigid mathematical model for LSWR. The compiler does not perform recursive global searches or apply silent "best fit" heuristics. Resolution is a strict mapping of Lexical Environments to uniquely identified Witness Tables.

### 11.4.1 The Conformance Environment ($\Sigma$)
Every lexical block in Aster maintains a computable Conformance Environment, denoted as $\Sigma$. $\Sigma$ is a flat set of visible Witness Tables (conformances) capable of satisfying a `(Type, Interface)` requirement.

$\Sigma$ is populated exclusively by:
1. **Local Definitions:** `conform` blocks physically written in the current file.
2. **Explicit Imports:** Conformances explicitly brought into scope via `use module.{Type}` (which intrinsically imports conformances structurally attached to `Type` in its home module) or wildcard conformance imports.
3. **Explicit Overrides:** Disambiguation directives using `using conform`.

### 11.4.2 The "Zero Confusion" Resolution Calculus
When the compiler encounters a generic function call or interface method requiring `T: Interface`, it queries $\Sigma$ for a Witness $w$. The resolution calculus is universally governed by a **Strict Unambiguous Priority (SUP)** rule:

1. **Query:** The compiler filters $\Sigma$ for all $w$ that satisfy `(T, Interface)`. Let this subset be $W_{match}$.
2. **Single Match:** If $|W_{match}| == 1$, the compiler permanently binds this witness.
3. **Ambiguity (Hard Error):** If $|W_{match}| > 1$, the compiler **immediately halts with a hard error**. It absolutely *will not* attempt to guess based on specificity, order of imports, or structural distance.
4. **Disambiguation Override:** The developer must explicitly inject a `using conform Path::to::Witness` directive at the conflict site. This forcefully masks all other overlapping witnesses in $W_{match}$ for its lexical duration, reducing $|W_{match}|$ to exactly $1$.
5. **No Fallback Chains:** If resolution fails, the compiler does not recursively check parent modules or external packages. If it is not in the file's explicit lexical tree, it does not exist.

```aster
// Library A
conform Box to Display do // logic omitted end // Generic fallback

// Library B
conform Text to Display do // logic omitted end // Specific overlap

// Module C
use LibraryA
use LibraryB

fun main() do
    let s: Text = "Hello"

    // ERROR: Ambiguous conformance for Display on Text.
    // Candidates: LibraryA::Display[T], LibraryB::Display[Text]
    // print(s)

    // FIX: Developer explicitly disambiguates. No global lattice required.
    using conform LibraryB::Text to Display
    print(s) // Works perfectly.
end
```

### 11.4.3 Associated Types Soundness
To avoid the notorious unsoundness pitfalls of generic overlap interacting with associated types, Aster enforces a strict boundary: You cannot define overlapping conformances where associated types differ unless you explicitly disambiguate them at every site they are projected. A base conformance must definitively declare all associated types and constants. This guarantees that type projection (`T::Element`) remains completely verifiable.

### 11.4.4 Package Composability and Witness Stamping
The historical danger of lexically scoped traits without global coherence is the "Hash Map Problem": Module A instantiates a `HashMap[String]` using `HashA`, and passes it to Module B, which mutates it assuming `HashB`, corrupting the memory structure.

Aster natively solves this via **Witness Stamping**. When a generic type is instantiated using a specific conformance, the resulting AST object's canonical type signature is intrinsically stamped with the UUID of the Witness Table.

Mathematically, `HashMap[K]` bounded by `K: Hash` becomes an existential type $T \langle K \mapsto w \rangle$.
- `HashMap[String]` built in Module A is explicitly type `HashMap < String \mapsto HashA >`.
- If Module B expects `HashMap < String \mapsto HashB >`, passing Module A's map results in a standard compile-time type mismatch.

This allows infinite composability. Packages can define whatever overlapping trait implementations they want without breaking downstream packages, because the exact implementation used to construct a data structure permanently travels with the data structure's nominal type identity.

### 11.4.5 AMU Incremental Build Stability
To achieve massive-scale incremental builds, LSWR relies entirely on the Aster Metadata Unit (`.amu`).

- **Witness UUIDs:** Every `conform` block parsed by the compiler is assigned a deterministic UUID derived from a cryptographic hash of its AST, its module path, and its constraints.
- **Dependency Graph:** When a downstream module monomorphizes a generic function from an upstream `.amu`, the compiler records the exact UUID of the injected Witness Table in the downstream module's incremental build cache.
- **Cache Invalidation:** If an upstream library modifies a `conform` block, its UUID changes. The build system simply queries the build cache: *“Which downstream object files relied on Witness UUID X?”* Only those specific files are invalidated and re-monomorphized.
- **Stable Overlaps:** If an upstream library *adds* a new overlapping `conform` block, it does not invalidate downstream code unless the downstream code utilized a wildcard import that suddenly results in an ambiguity ($|W_{match}| > 1$). Because Aster heavily limits wildcarding and requires file-scoped explicit imports, adding new generic implementations to a library is a perfectly stable, non-breaking change.

### 11.4.6 Witness Polymorphism and Carried Witnesses

Because Aster utilizes Witness Stamping (11.4.4) to tie specific trait implementations to generic data structures (e.g., `HashMap <String -> HashA>`), passing these structures across module boundaries creates an apparent type mismatch if the receiving module's lexical scope resolves a different witness (e.g., `HashB`).

To guarantee infinite composability without violating data structure invariants, Aster enforces **Witness Polymorphism** for nominal types.

**Rules for Carried Witnesses:**
1. **Opaque Acceptance:** When a function signature accepts a generic type bounded by an interface (e.g., `fun ingest(m: ref HashMap[String])`), the compiler intrinsically treats the type's Witness Stamp as an opaque existential parameter. Module B can safely accept Module A's `HashMap` regardless of which `Hash` witness was used to construct it.
2. **Instance-Bound Precedence:** When a method is invoked *through* an instance of a stamped type (e.g., `m.insert(key)`), the compiler must strictly utilize the **Carried Witness** embedded in the instance `m`, completely bypassing the local Conformance Environment ($\Sigma$). This guarantees the map is hashed using `HashA`, preserving the memory layout and invariants established at creation.
3. **Free Function Resolution:** If Module B invokes a free interface function not tied to the instance (e.g., calling `Hash::hash(key)` directly), the compiler strictly utilizes the Conformance Environment ($\Sigma$) of Module B (yielding `HashB`).
4. **Witness Extraction:** If a developer explicitly needs to extract and bind a carried witness to the local scope for complex operations, they may use the `using conform` directive against the instance: `using conform from m`. This shadows the local lexical witness for `Hash` with the exact witness carried by `m` for the duration of the block.

### Why

Powerful specialization and ad-hoc polymorphism are useful, but global coherence rules like the Orphan Rule or the Specialization Lattice are incredibly painful for developers. Explicit lexical resolution, backed by mathematical witness stamping, keeps the language predictable and entirely safe without arbitrary global restrictions on where code can be written.

## 11.5 Metaprogramming and Query Isolation

Aster's full compile-time metaprogramming mechanism utilizes `meta fun` declarations. It completely replaces the need for macro preprocessors or textual substitutions by executing a Turing-complete interpreter natively over typed compiler AST structures.

```aster
meta fun make_debug(type T) -> Decl do
    // generation logic
end
```

### Rules

- Compilation is logically partitioned into rigorous capabilities (Parsing, Name Resolution, Typechecking, Meta Expansion, Borrow Inference). However, to prevent circular dependencies between macro expansion and type introspection, conforming compilers must evaluate these capabilities via a Demand-Driven Query Architecture (see Section 14.1) rather than a strictly chronological pipeline.
- meta code executes natively within the compiler's sandboxed VM precisely when demanded by the query engine. Because execution is demand-driven, meta code can seamlessly inspect fully resolved ASTs, type signatures, interfaces, and annotation bounds without requiring arbitrary "multi-pass" compiler hacks.
- String-based token rewriting is entirely forbidden. All generated outputs are structurally typed AST components (`Decl`, `Expr`, `TypeNode`, etc.).
- **Capabilities Sandbox:** Meta code absolutely cannot read files, write disk, read environment variables, access network states, or spawn sub-processes natively. Escaping this sandbox demands specific Build Capabilities granted structurally within the project manifest file.
- Compiler errors triggered by generated AST objects are guaranteed to trace back their span to the precise macro invocation site.

### Why

This gives “near-limitless” compile-time power while avoiding macro-preprocessor chaos.

---

## 11.6 The Typed AST API and Quote Blocks

Aster does not manipulate arbitrary token streams. The standard compiler library (`core.meta.ast`) exposes concrete objects representing the language itself: `Decl`, `Expr`, `TypeNode`, and `Pattern`.

To generate these AST nodes ergonomically, Aster provides `quote do ... end` blocks. Inside a `quote` block, code is parsed into AST objects rather than evaluated. The unquote operator `#{...}` evaluates expressions during meta-expansion queries and injects the resulting AST values into the surrounding template structure.

### Rules

- AST API objects (Decl, Expr, TypeNode, etc.) are treated syntactically as owned, by-value opaque handles. They do not require ref or mut annotations and do not participate in Aster's standard borrow-checking Region Graph, as their memory is intrinsically managed by the compiler's CTFE arena.

---

## 11.7 Hygiene and Resolution Contexts

Aster strictly enforces macro hygiene mechanically via **Resolution Contexts**.

When an identifier is synthesized or emitted within a `meta fun`, it inherently captures the lexical environment of the `meta fun` that created it. If a macro generates `let temp = 1`, that `temp` binding strictly cannot collide with variables in the user’s calling scope.

If a macro must intentionally bind to a user-provided name, interact directly with the caller's scope, or dynamically synthesize a new identifier name from a string, the programmer must explicitly strip the hygienic context using an escape hatch from the AST API (e.g., `ast.Ident::new("My" + name)`), which can then be unquoted `#{...}` into identifier positions.

- **Declaration-Site Visibility Restrictions:** To prevent metaprogramming from acting as an escape hatch for encapsulated state, macros are strictly bound by **Declaration-Site Visibility**. Code generated by a macro defined in Module A, even when expanded inside Module B, cannot access private fields, functions, or types of Module B unless those identifiers are explicitly passed to the macro as public arguments. Conversely, a macro cannot synthesize identifiers that bypass the visibility rules of its own home module, guaranteeing that the boundary of privacy is maintained across compile-time code-generation passes.

---

## 11.8 Meta Recursion and Execution

During Meta Expansion queries, `meta fun` declarations are fully compiled and executed within a sandboxed compiler VM.

- Meta functions can freely call other meta functions, iterate over arrays of fields, and recurse to build complex nested code.
- Meta functions can invoke normal, standard `fun` definitions ONLY if those functions are marked `const fun` (guaranteeing purity without runtime dependencies).

---

## 11.9 Type-Level Computation via `meta`

Aster's `meta fun` construct is powerful enough to evaluate types as standard output values, enabling native type-level computation without recursive interface hacks.

```aster
// A meta function that calculates a type at compile time
meta fun SelectSmallest(const max_val: Usize) -> TypeNode do
    if max_val <= 255 then
        quote do U8 end
    else if max_val <= 65535 then
        quote do U16 end
    else
        quote do U32 end
    end
end

// Usage: Memory-optimized data structures generated automatically
pub struct SmartCounter[const Max: Usize] do
    pub count: #{SelectSmallest(Max)}
end
```

### Rules
- A `meta fun` returning a `TypeNode` can be injected directly into any type-annotation position (e.g., struct fields, function signatures) using unquote `#{...}` syntax.
- This completely replaces the need for complex C++-style template metaprogramming tricks. Developers write normal `if/else` logic at compile time to dynamically generate exact memory layouts and structural types.

---

## 11.10 Reflection and Opt-In Runtime Metadata

The compiler exposes typed reflection data intrinsically available to meta-expansion queries:

- `TypeInfo`
- `Decl`
- `Expr`
- `Pattern`
- symbol metadata
- field/method/variant lists
- layout information such as `size_of`, `align_of`, `offset_of`

While `meta` code primarily utilizes this reflection at compile time, programs often require runtime reflection (e.g., dynamic serialization or robust dependency injection). Aster provides **opt-in runtime metadata**.

If a type is cast to a runtime existential (`any Interface`) or is specifically annotated with `@derive(RuntimeInfo)`, the compiler automatically emits a static `TypeInfo` structural vtable into the final binary representing that type. Developers can then access this metadata securely via `Type::info()` at runtime.

### Rules

- Reflection is compile-time by default.
- Runtime reflection exists only if the program explicitly carries metadata or uses `any` values.
- To ensure zero-overhead for systems programming, if metadata is never explicitly requested or forced via an `any` cast, the compiler completely strips the type's reflection structures from the compiled output.
- **Reflection Safeguards:** Safe code is strictly prohibited from using reflection to mutably project, write to, or destructively bypass private fields of foreign modules. Reflection metadata regarding private fields (such as offsets or direct field accessors) is strictly read-only and restricted to the module where the target type is defined. Any attempt to use reflection-derived field offsets to perform pointer mutation inside an `unsafe` block on a foreign private field is treated as a hard compiler error if the compiler can statically prove provenance, preventing bypasses of structural encapsulation.

### Why

Reflection should be as powerful as needed, but not forced on every program.

---

## 12. Concurrency and async

Aster’s concurrency model is designed to completely eliminate "accidental async complexity." Modern systems languages suffer from fragmented async ecosystems, "fire-and-forget" task leaks (Go), or mathematically painful lifetime bounds on spawned tasks (Rust).

Aster solves this by strictly enforcing **Structured Concurrency** natively in the type system. In Aster, async is statically disciplined, deterministic in its teardown, and mathematically impossible to leak.

### 12.1 Async Functions and the Task Type

```aster
async fun fetch_data(url: Text) -> Bytes raises HttpError do
    // HTTP fetch logic
end
```

- `async fun` completely changes the calling convention of a function, compiling it into an unboxed state-machine ABI rather than a standard call-stack frame.
- Calling an `async fun` does not execute it immediately. It natively returns a `Task[T]`, which is a first-class compiler primitive representing the dormant state machine.
- Aster supports `async do ... end` and `move async do ... end` block expressions. These spawn anonymous, localized state machines without the boilerplate of defining an out-of-line `async fun`. A `move async do` explicitly transfers ownership of captured variables into the state machine, preventing borrow-checker violations when the task needs to be detached.
- `await` explicitly evaluates the `Task[T]`, suspending the current context until the child state machine yields a value.
- `await` is an effect and may only be used inside an `async` context.
- **Linearity:** To prevent "fire-and-forget" goroutine leaks, `Task[T]` is intrinsically treated as a **Linear Type** by the compiler's Static Drop Analysis (see Section 5.2). A `Task[T]` absolutely cannot be implicitly dropped or ignored. It must be explicitly consumed via `await`, explicitly cancelled (`await task.cancel()`), or explicitly handed off to a detached scheduler.

### 12.2 Scoped Spawning and Async Borrow Safety Proofs

In languages like Rust, spawning a background task requires all data passed into it to have a `'static` lifetime, because the compiler cannot prove the child task won't outlive the parent function frame. This forces developers to use `Arc` (atomic reference counting) and cloning extensively.

Because Aster uses strict structured concurrency, the compiler utilizes the Region Graph's **Boundary Unification** (`depends`) to perfectly validate short-lived borrows inside spawned tasks.

```aster
async fun process_records(db: mut Database) do
    // 'db' is borrowed mutably.
    let task1 = spawn db.reindex("users")
    let task2 = spawn db.reindex("orders")

    // We await both tasks.
    let (r1, r2) = (await task1, await task2)
end
```

### Rules
- `spawn` evaluates an `async` expression and begins eagerly executing it concurrently in the background, yielding an owned `Task[T]` join handle.
- **Intrinsic Borrow Capture:** When `spawn` captures a reference (like `mut Database`), the compiler intrinsically attaches a `depends` constraint to the resulting `Task[T]`. Mathematically, `task1` *depends on* the origin region of `db`.
- **Lexical Containment:** Because the `Task` handles depend on local variables, the compiler's Region Graph strictly enforces that the tasks absolutely cannot outlive the lexical scope of those variables.
- **No Synchronous Drop-Blocking Deadlocks:** Other languages attempt to solve this by making the parent function implicitly block and wait for tasks to finish when it returns. This causes hidden deadlocks. Aster's Static Drop Analysis explicitly rejects implicit drops of `Task[T]`. If you forget to `await` or `cancel` the tasks before returning, the compiler instantly throws a hard error: *“Task[T] cannot be implicitly dropped; it must be awaited or cancelled to release its borrowed regions.”*

This guarantees that spawned tasks are incredibly cheap, perfectly scope-bound, capable of borrowing local variables safely without atomic reference counting, and completely immune to accidental leakage.

### 12.2.1 The Linear Anti-Leak Boundary

Because `Task[T]` is intrinsically treated as a Linear Type by the compiler's Static Drop Analysis, safe code is mathematically forced to explicitly consume it via `await` or `cancel()`. This guarantees the underlying state machine halts, which is how Aster prevents Use-After-Free of local variables captured by the task.

However, standard library types like `Counted[T]` (Reference Counting) rely on the `MutBypass` intrinsic to allow dynamic sharing. This creates the possibility of runtime reference cycles. If a `Task[T]` is placed into a reference cycle, it dynamically leaks. Its destructor is never called, evading Static Drop Analysis, meaning its background state machine could outlive the stack frame of its borrowed local variables.

To close this soundness hole, Aster enforces the **Linear Anti-Leak Theorem** at compile time:

**Rules:**
1. **The Leak-Proof Bound:** If a `Task[T]` (or any struct containing a `Task[T]`) carries a `depends(...)` constraint linked to a local borrow region, it is **strictly forbidden** from being moved into any type or passed to any function signature that encapsulates it within a `MutBypass`.
2. **Safe Indirection:** A locally-borrowed `Task[T]` *may* be moved into purely uniquely-owned heap indirection (e.g., `Heap[Task]`), because strict unique ownership cannot form a dynamic cycle. Static Drop Analysis easily traces unique ownership to guarantee eventual destruction.
3. **Escaping the Bound:** If a `spawn` block captures variables purely by value (`spawn move async do`), its resulting `Task[T]` has an empty `depends` list. Because it captures no local references, it is immune to the Anti-Leak boundary. It may be freely placed into `Counted[T]` or reference cycles.
4. **Intrinsic CFG Enforcement:** This boundary is **not** implemented via user-facing macros or Meta Expansion. It is enforced natively by the compiler **during borrow-inference queries**. As formalized in the Cyclic Evasion Theorem (Section 9.7.5), any locally-borrowed `Task[T]` intrinsically inherits a Non-Cyclic Bound from its captured origins. The compiler's type unification engine categorically rejects unifying any type carrying a Non-Cyclic Bound with the inner parameter `T` of `MutBypass[T]`.

**Why:** By statically barring locally-borrowed Tasks from entering `MutBypass`, we mathematically prove the Task cannot participate in a reference cycle. Because it cannot participate in a cycle, it cannot be dynamically leaked. Therefore, the compiler's Static Drop Analysis (which forces the developer to `await` or `cancel` the task before the function returns) is guaranteed to execute, making Use-After-Free mathematically impossible.

### 12.3 Cancellation and Propagation

Cancellation is a first-class, typed effect in Aster, fundamentally replacing the manual, error-prone `CancellationToken` plumbing found in C# and Go.

```aster
async fun download_all(urls: ref Span[Text]) -> Span[Bytes] do
    let task = spawn fetch_file(urls[0])

    if timeout_exceeded() then
        // Explicitly cancel the background task.
        // It asynchronously unwinds, releasing its borrows safely.
        await task.cancel()
    end

    // returning aggregated results
    return [await task]
end
```

### Rules
- **Cooperative Unwinding:** Cancellation is not an OS-level thread kill; it is a safe, cooperative asynchronous unwind.
- **Unwinding signal:** When `await task.cancel()` is invoked, a specific unwinding signal is injected into the child task. The next time the child task hits an `await` yield point (or if it is currently suspended at one), the `await` expression inherently diverges.
- **Deterministic Shutdown:** During cancellation divergence, execution jumps to the child task's `defer` blocks and `finalize` implementation, exactly like a `panic` unwind. This guarantees all file handles, network sockets, and memory are cleaned up cleanly.
- **Propagation:** Because of structured concurrency, tasks inherently form a tree. If a parent task is cancelled, the compiler's generated state machine intrinsically cascades the cancellation signal to all child `Task[T]` handles the parent currently owns.
- **Shielding:** If a critical section of an `async` function must not be interrupted by cancellation, it can be wrapped in a standard library block: `with cancel_shield() do ... end`. This defers the cancellation unwind until the block naturally exits. Under the hood, the compiler's `await` lowering checks the local lexical capability environment; if `CancelShield` is actively injected, the compiler intrinsically omits the cancellation branching logic for that block's suspension points.
- **Synchronous Join-on-Unwind:** When an unconsumed `Task[T]` is dropped due to stack unwinding, its destructor injects a cooperative cancellation signal into the background state machine. If the task carries a `depends(...)` boundary tied to local stack variables, the unwinding thread **synchronously blocks** until the background executor confirms the task's state machine has been fully unwound and destroyed. This guarantees that the parent stack frame strictly outlives the background task, rendering Use-After-Free mathematically impossible. Deadlocking during a panic is treated as a safe degradation compared to memory corruption. Tasks spawned without `depends` (e.g., pure `move` tasks) may detach and unwind asynchronously.

### 12.4 Actor Interoperability and State Isolation

Aster does not require a complex, heavyweight `actor` keyword because its core thread safety rulesets—specifically the compiler-enforced `Send` (thread transferability) and `Share` (concurrent reference sharing) concepts, along with exclusive `mut`—mathematically encompass the actor model. (Crucially, there is no library-level literal `Send` or `Share` interface in Aster; what `Send` and `Share` represent are wholly internal thread safety **CONCEPTS** / **RULESETS** enforced deterministically by the compiler itself.)

An "Actor" is simply an encapsulation of mutable state accessed via an asynchronous message queue. Aster enforces thread safety entirely at compile time via structural isolation.

```aster
// 1. Isolated State (violates thread safety transfer/sharing rulesets; not thread-safe for transfer or concurrent sharing)
struct CounterState do
    count: U64 = 0
end

// 2. The Actor Interface
pub struct CounterActor do
    // The channel sender satisfies internal thread safety transfer and sharing rulesets
    channel: Sender[U64]
end

extend CounterActor do
    // Spawn the actor loop, tying the mutable state to a detached task
    pub fun new() -> CounterActor do
        let (tx, rx) = Channel.new()

        let loop_task = spawn move async do
            // The state is uniquely owned by this specific async task
            var state = CounterState()

            // Wait for messages
            while let some(msg) = await rx.recv() do
                state.count += msg
                print(state.count)
            end
        end

        // Detach the loop from the current stack frame.
        // This is safe because `loop_task` captured rx via move.
        unsafe_detach(loop_task)

        return CounterActor { channel: tx }
    end

    pub async fun add(self: ref CounterActor, amount: U64) do
        await self.channel.send(amount)
    end
end
```

### Rules
- **Thread Safety via Exclusivity:** By defining `CounterState` without interior mutability (`MutBypass`) and passing it by value into the `spawn move async` block, the compiler strictly verifies that the single background task has absolute, exclusive `mut` ownership of the state. Data races are mathematically impossible.
- **`Send` and `Share` Thread Safety Rulesets:** There is no library-level literal `Send` or `Share` interface in Aster. The equivalent of what those represent in other programming languages are rather intended to be literally thread safety **CONCEPTS** / **RULESETS** that are wholly and deterministically enforced by any Aster compiler/transpiler internally. The resulting `CounterActor` contains only a `Sender`, which structurally satisfies the compiler's internal `Send` and `Share` safety rulesets (due to the absence of unshared interior mutability like `MutBypass`). Thus, the `CounterActor` itself can be freely passed between OS threads.
- **No Shared Mutability Hell:** Because Aster forbids implicit shared mutability, developers do not need to wrap everything in `Arc[Mutex[T]]`. The type system naturally drives developers toward message-passing (actors) for shared state, while retaining compile-time validation that no underlying memory bounds are violated.

### 12.5 The Detach Boundary and Schedulers

While structured concurrency strictly enforces a task tree by default, root-level services (like global connection pools or actor loops) must exist independently of a call stack.

- **`unsafe_detach`:** Detaching a task from lexical scope is a highly restricted operation. A task can only be detached if the compiler intrinsically proves it has **zero captured borrows** (a completely empty `depends` list).
- **Ownership-Aware Schedulers:** Schedulers (like thread pools or event loops) are implemented in the standard library. They execute standard `Task[T]` machines. Because the `Task[T]` encapsulates all memory proofs, a scheduler does not need to understand lifetimes—it simply polls the linear state machine until completion or cancellation.

## 12.6 Formalization of Async Borrow Interactions

To prove that the suspension points of a `Task[T]` do not violate the memory safety of the parent execution frame or create data races, the compiler's Region Graph extends its formal calculus to encapsulate State Machine continuations.

A compiled `async` function produces an abstract state machine containing discrete execution states $S_0, S_1, \dots, S_n$. The transition $S_i \to S_{i+1}$ represents an `await` suspension point where execution yields back to the scheduler.

The formal safety of `async` borrows relies on the mapping of the Continuation Environment $K: \text{Env} \times \Sigma_L \to \text{State}$. At any suspension point $S_i$, the State Machine must physically store the current Loan Environment ($\Sigma_L$) into the Heap.

**Async Soundness Proof Strategy:**
1. **Internal Origin Persistence:** If an `async` task internally issues a loan $L(x)$ that is live across the transition $S_i \to S_{i+1}$, $L$ is safely captured in the continuation environment $K$. Because the task maintains singular linear execution, no parallel alias can invalidate $L$ while suspended.
2. **External Origin Linking:** If the task captures a loan $L(P, \text{Shared})$ or $L(P, \text{Unique})$ from its *parent's* stack, the `depends` boundary unifies the parent's CFG liveness constraint with the task's object termination.
3. **The Yield Invalidation Theorem:** If a task holds $L(P, \text{Unique})$, the parent's CFG intrinsically recognizes that $P$ is locked. The parent absolutely cannot transition its own CFG (cannot read, write, or drop $P$) until the `Task[T]` is explicitly destructed (via `await` completion or `cancel`), meaning $P$ is mathematically guaranteed to remain valid across *all* task suspension points $S_0 \dots S_n$.

By lowering `await` into standard CFG boundaries parameterized by the Task's linear ownership, the compiler mathematically preserves the standard Progress and Preservation theorems outlined in **Section 9.8** across asynchronous yield boundaries without requiring independent parallel reasoning.

## 12.7 Compiler-Runtime ABI Contract

To facilitate separate compilation and target portability, any conforming Aster runtime environment must expose a set of stable, FFI-compatible runtime hooks. The compiler's code-generation query emits direct external calls to these symbols using the standard C calling convention (`extern "C"`).

### 12.7.1 Task Lifecycle & Scheduling Hooks

The compiler-generated state machine and task wrappers delegate background scheduling and execution dispatch through the following external functions:

*   `fun aster_register_detached_task(coro_ptr: ptr Void, vtable_ptr: ptr Void) -> Void`
    Invoked by `unsafe_detach` for tasks without borrow dependencies. Transfer of ownership of the raw coroutine frame (`coro_ptr`) and virtual method table (`vtable_ptr`) is permanently yielded to the host executor.
*   `fun aster_spawn_task(coro_ptr: ptr Void, vtable_ptr: ptr Void) -> Void`
    Invoked by the `spawn` operator. Enqueues the coroutine frame for background execution while leaving the frame's lifetime management bound to the parent `Task[T]` join handle.

### 12.7.2 Join Registry & Synchronization Hooks

For tasks enqueued concurrently via `spawn`, the parent `Task[T]` handle coordinates polling, cancellation, and destruction across thread boundaries via a thread-safe, generation-guarded registry:

*   `fun aster_poll_spawned(coro_ptr: ptr Void, waker: Waker) -> I32`
    Queries the completion state of a spawned task. Returns `0` if the task has completed (and flags it as consumed), or `1` if the task is still pending, registering the provided `Waker` for subsequent wakeups.
*   `fun aster_registry_remove(coro_ptr: ptr Void) -> Void`
    Removes a consumed or cancelled task from the registry to prevent memory leaks and dangling pointer lookups.
*   `fun aster_detach_spawned(coro_ptr: ptr Void) -> Void`
    Flags an active spawned task as orphaned/detached, transferring final destruction responsibility of the coroutine frame to the background executor upon completion.
*   `fun aster_cancel_spawned(coro_ptr: ptr Void) -> Void`
    Flags a spawned task's registry entry as cancelled. Conforming executors must check this cancellation state inside the worker thread prior to polling, executing safe unwinding within the worker thread's context rather than the caller's context to prevent concurrent frame mutations.
*   `fun aster_join_unwinding_spawned(coro_ptr: ptr Void) -> Void`
    Synchronously blocks the current unwinding thread (spinning with yield backoff) during a panic drop until the background executor confirms the designated task's state machine has been fully unwound and destroyed.

### 12.7.3 Platform & Threading Helpers

*   `fun aster_thread_yield() -> Void`
    Instructs the host platform's thread scheduler to yield execution of the current thread, mitigating pipeline stalls and cache thrashing during active spin-waits (such as inside lock acquisitions or lazy initializations).

---

## 13. Unsafe and FFI

## 13.1 Unsafe blocks

```aster
unsafe do
    // unsafe operations
end
```

Unsafe blocks are strictly, lexically required for:

- raw pointer dereference
- pointer arithmetic
- unchecked type casts
- foreign FFI calls
- accessing union fields directly without tag verification
- invoking inline assembly macros (treated as stable target extensions)
- other target-specific intrinsics

### Why

Unsafe is necessary, but it must be explicit and narrow.

---

## 13.2 Layout and other annotations

```aster
@repr(C)
pub struct Header do
    pub magic: U32
    pub size: U32
end
```

Annotations include:

- `@repr(C)` — Ensures exact standard C-ABI memory struct ordering and alignment mapping.
- `@repr(transparent)`
- `@packed` — Completely strips compiler padding (making references to contained fields inherently `unsafe` due to alignment hazards).
- `@align(N)` — Strictly dictates custom byte alignments.
- `@inline`
- `@noinline`
- `@nodiscard`
- `@derive(...)`
- `@intrinsic("op")` — Strictly reserved for core and standard library primitives. Instructs the compiler backend to completely bypass standard function emission and instead inline the designated hardware/C instruction (e.g., `+`, `==`, `*`). Functions marked with `@intrinsic` must still provide a valid AST body (usually a diverging panic) to satisfy the frontend type-checker.
- `@borrowstrip` — Used exclusively in conjunction with `@intrinsic`. Instructs the compiler backend to implicitly dereference `ref` or `mut` parameters before applying the hardware operation. This allows primitive interface conformances (like `Equatable` for `I32`) to accept borrows to satisfy the interface, while executing as direct register-value comparisons in the target IR.
- `@implicit_unquote` — Applied to `meta fun` declarations. Instructs the compiler's **name-resolution queries** to expose this macro in the Value namespace as well as the Meta namespace. If a standard function call targets this identifier, the compiler automatically wraps the invocation in an unquote block (`#{...}`) **prior to meta-expansion queries.**

### Rules

- Default layout is fundamentally unspecified structurally and optimized thoroughly by the compiler.
- Calling convention directives explicitly outline ABI behaviors (`extern "C"`, `extern "system"`, `extern "aster"`). Variadic parameters are explicitly forbidden outside of strictly `extern "C"` layouts.
- `Text` and `Bytes` library implementations dictates strict stable ABI fat pointer architectures (pointer + length) inherently exposed safely to the compiler. `Span[T]` mimics this precise fat-pointer architecture globally.
- FFI requires explicit layout annotations where needed.
- Unknown annotations are compile errors unless provided by imported meta packages.

### Why

ABI control should be precise, not accidental.

---

## 13.3 Foreign functions

```aster
extern "C" do
    fun puts(s: ptr Byte) -> I32
end
```

### Rules

- All foreign declarations are treated as unsafe.
- The compiler does not assume foreign code follows Aster safety rules.
- Foreign interfaces should be wrapped in safe Aster APIs whenever possible.
- **Existentials across FFI:** Aster's runtime existentials (`any Interface`) use a fat pointer ABI (data pointer + vtable pointer). Because C does not understand this ABI, crossing an FFI boundary with an `any Interface` is prohibited unless manually unpacked into a `@repr(C)` struct of explicit pointer pairs using `unsafe`.

### Why

FFI is essential, but it must not punch holes in the safety model casually.

---

## 14. Compilation model

## 14.1 The Demand-Driven Query Architecture

A naive chronological compiler pipeline (Parse → Expand Macros → Typecheck) mathematically fails in Aster because `meta` macros require type reflection (`T.info()`) to expand, yet the compiler cannot definitively determine types until macros have expanded.

To solve this Compile-Time Paradox natively, conforming Aster compilers are mandated to implement a **Demand-Driven Query Architecture**. The compiler does not execute in a linear pipeline; rather, it acts as a memoized database of pure mathematical functions (queries).

### Logical Query Stages
While execution is dynamic, queries are strictly categorized into logical stages:
1. **Parse:** Yields raw ASTs.
2. **Resolve:** Binds identifiers to unique, canonical Definition IDs (`DefId`) and builds the lexical Conformance Environment ($\Sigma$).
3. **Signature Typecheck:** Computes exact struct layouts, function boundaries, and interface contracts, completely bypassing function bodies.
4. **Body Typecheck:** Performs bidirectional HM inference on internal statements and expressions.
5. **Meta Expansion / CTFE:** Executes sandboxed MIR bytecode for `meta` and `const` functions.
6. **Borrow Inference:** Lowers typed AST into flat MIR Control Flow Graphs and evaluates the Region Graph liveness constraints.
7. **LSWR & Monomorphize:** Resolves interface queries against $\Sigma$ and specializes generic MIR.
8. **Target Lowering:** Translates MIR to the target backend (e.g., C, LLVM IR, or machine code).

### Resolving the Paradox
When the compiler evaluates a program, it requests a terminal query (e.g., `generate_target_code(main)`). The engine demand-drives the rest of the compilation backwards:
- `generate_target_code` demands `monomorphize(main)`.
- `monomorphize` demands the generic `mir_of(main)`.
- `mir_of` demands `typecheck_body(main)`.
- If `typecheck_body` encounters a `meta fun` invocation, it temporarily suspends and demands `ctfe_eval(MacroDefId)`.
- The engine realizes it needs the macro's executable logic, recursively demanding `mir_of(MacroDefId)`, which in turn demands `typecheck_body(MacroDefId)`.

The macro is compiled *just-in-time* into internal MIR, executed by the compiler VM, and the resulting AST is safely spliced back into the original caller's context to finish typechecking.

### Why
This architecture completely eliminates the need for textual `#include` passes, forward-declaration headers, or multi-pass compiler heuristics. Every query is memoized; if a module has not changed, its downstream queries return instantly from the `.amu` cache.

---

## 14.2 Modules, Incremental Builds, and AMUs

To make Lexically Scoped Witness Resolution zero-cost and safe, the compiler pipeline utilizes **.amu (Aster Metadata Unit)** files. Object files (`.o`) containing erased machine code are insufficient, so Aster outputs rich compiler metadata.

A compiled library outputs:
1. **`.o` (Object File):** Standard machine code for fully resolved functions.
2. **`.amu` (Aster Metadata Unit):** Stores a fully name-resolved, strongly typed IR (akin to Rust's THIR/MIR or Swift's SIL), where all paths are already canonicalized and all macro expansions (meta) are fully resolved.

**Deferred Leaf Monomorphization:**
- **Step 1 (Library Compilation):** When an upstream module writes a generic function, the compiler writes the IR to the `.amu`. It does not generate machine code in `.o` because generic bounds are unknown.
- **Step 2 (Leaf Instantiation):** When a downstream module calls a generic function utilizing a local or foreign conformance (violating traditional orphan rules), the compiler reads the upstream `.amu`, identifies the lexically scoped conformance, and monomorphizes the function right then and there inside the downstream compilation process.
- **Step 3 (Object Generation):** The newly minted machine code is placed into the downstream `.o` file. The linker stitches it together.

**Incremental Builds & The Always-On Cache:**
- The `.amu` file is not merely a secondary output target; it is the **persistent, disk-backed cache of the Query Database itself**.
- When the query engine is asked to resolve an external module's imports or names, it reads **Sections 0, 1, and 2** of the `.amu` to verify cryptographic SRI hashes.
- When resolving type boundaries (`signature_of`), the engine reads **Sections 3 and 4**, acquiring the exact type contracts without touching executable code.
- When macro expansion or monomorphization demands executable logic (`mir_of`), the engine deserializes the specific generic instructions from **Section 5**.
- If a source file is modified, the query engine automatically bypasses the cache, evaluates the fresh queries, and inherently overwrites the `.amu` to serialize the updated Query Database states for subsequent builds.
- **The Taint Barrier:** If a module generates compilation errors (e.g., type mismatches, unresolved names) during its queries, the query engine flags the module as 'Tainted'. Tainted modules (and their dependents) are strictly prohibited from serializing their poisoned in-memory AST/MIR structures to disk, guaranteeing that `.amu` files contain exclusively valid, mathematically sound code.

### Why

This totally eliminates the Orphan Rule and Lattice overlap restrictions safely, avoids the classic C/C++ build nightmare, and makes incremental compilation practical.

---

## 14.3 The AMU Binary Format and Partial Invalidation

To achieve zero-cost loading, bit-for-bit determinism, and massive-scale incremental builds, the Aster Metadata Unit (`.amu`) file format is heavily constrained.

An `.amu` is **not** a serialized JSON file, nor is it a dump of the raw Abstract Syntax Tree (AST). Storing raw AST across module boundaries is strictly prohibited, as monomorphizing raw unhygienic syntax would result in catastrophic identifier shadowing and hygiene collapse in the downstream caller's lexical scope.

Instead, the `.amu` serves as the serialized state of the compiler's memoized Query Engine for a specific module, allowing downstream compiler invocations to resume query resolution instantly across package boundaries without recompiling upstream source code.

### 14.3.1 Binary Layout

The AMU avoids pointer-chasing deserialization overhead entirely. The compiler maps the file directly into memory and traverses it via 32-bit integer offsets. The file is strictly partitioned into distinct, flat array sections. **Unless otherwise specified, all `Offset` values are absolute byte offsets from the start of the file (byte 0).**

#### Section 0: The File Header
A fixed-size 44-byte preamble validating the file and outlining the memory map.
- **Magic Bytes:** `AMU\0` (4 bytes)
- **Format Version:** `U32` (4 bytes)
- **Module Hash:** `U64` (8 bytes) cryptographic hash uniquely identifying the module's path and environment.
- **Section 1 Offset:** `U32` (4 bytes) — Byte offset to the String and Identifier Pool.
- **Section 2 Offset:** `U32` (4 bytes) — Byte offset to the Dependency Manifest.
- **Section 2b Offset:** `U32` (4 bytes) — Byte offset to the Foreign Symbol Table (embedded adjacent to Section 2).
- **Section 3 Offset:** `U32` (4 bytes) — Byte offset to the Export Interface.
- **Section 4 Offset:** `U32` (4 bytes) — Byte offset to the Conformance Manifest.
- **Section 5 Offset:** `U32` (4 bytes) — Byte offset to the Typed IR Blocks.
- **Section 6 Offset:** `U32` (4 bytes) — Byte offset to the Query Dependency Graph.

#### Section 1: The String and Identifier Pool
To guarantee the strict determinism required by Aster's reproducible build rules, strings are never stored inline in the compiler's internal graph.
- This section is a single, contiguous byte array of null-terminated (`\0`) UTF-8 strings.
- **Rule of Determinism:** The strings in this pool must be strictly deduplicated and sorted alphabetically before serialization.
- **Usage:** All other sections reference identifiers via a `StringIndex` (`U32` byte offset relative to the start of Section 1). **During name-resolution queries**, the compiler compares identifiers by comparing these raw memory slices, bypassing garbage-collection overhead and guaranteeing identical ID assignments regardless of the host machine.

#### Section 2: Dependency Manifest
A flat array of the upstream modules this module relied upon during compilation.
- `[Dependency AMU Hash (U64)] [Module Path StringIndex (U32)]`
- **Usage:** During workspace resolution queries, before the compiler loads any exported symbols from this AMU, it must iterate this manifest. If the current build environment's resolved hash for a dependency does not perfectly match the `Dependency AMU Hash` recorded here, the compiler immediately aborts with an Integrity Mismatch error, preventing the ingestion of mutated or out-of-sync type graphs.

#### Section 3: The Export Interface (Signatures)
A flat lookup array of all structs, enums, interfaces, function signatures, and `const`/`static` items accessible outside the module.
- `[Canonical ID (U32)] [Item Kind (U8)] [Name StringIndex (U32)] [Signature Hash (U64)] [Signature Offset (U32)] [IR Block Offset (U32)]`
- **Sentinel Rules:** If an item is fully compiled into the target object (`.o`) file and does not require deferred monomorphization or compile-time execution (i.e., it is an ordinary function), its `IR Block Offset` is strictly written as `0xFFFFFFFF` to indicate the absence of an IR block.
- **Constants and Statics:** The value of every `const` and `static` item is produced by compile-time execution of its initializer, so such an item's `IR Block Offset` always addresses its initializer IR block (Section 5), never the sentinel. A downstream compiler that has no upstream source (including one evaluating a private item referenced from a serialized generic or `@inline` body) obtains the item's value solely from this block.
- **Usage (Incremental Builds):** The build system compares the `Signature Hash` to determine if a downstream module must be recompiled, as detailed in Section 14.3.2.
- **Usage (Signature Queries):** When resolving a function call or type import, the compiler follows the `Signature Offset` to read a lightweight, serialized payload of the item's external contract (parameters, return types, generic bounds). This provides full type-safety without touching executable code.
- **Usage (Monomorphization Queries):** Only when the compiler must inline a value or monomorphize a generic function does it follow the `IR Block Offset` to deserialize the executable logic into memory.

#### Section 4: The Conformance Manifest (LSWR Witness Tables)
This section directly powers Lexically Scoped Witness Resolution (Section 11.4). It maps interfaces to implementations using a flat, packed array of records containing:
`[Target Type ID (U32)] [Interface ID (U32)] [Witness UUID (16 bytes)] [IR Hash (U64)] [Signature Offset (U32)] [IR Block Offset (U32)]`

*(Note: The same `0xFFFFFFFF` sentinel rule applies to `IR Block Offset` here if the conformance methods are fully materialized in the `.o` file).*

When a downstream compiler needs to resolve a generic bound like `T: Sequence`, its interaction with this table is strictly bifurcated:
1. **Zero-Allocation Query:** The compiler performs a binary search directly against the memory-mapped table using the Target Type and Interface IDs.
2. **Signature and LSWR Queries:** Upon finding a match, the compiler follows the `Signature Offset` to read a lightweight metadata payload. This allows it to instantly evaluate bounds and Associated Types (e.g., resolving `T.Element`) without touching executable code.
3. **Monomorphization Queries:** Only when the compiler actively needs to generate machine code for an instantiated function does it follow the `IR Block Offset` to deserialize the executable logic.

#### Section 5: Typed IR Blocks
This section contains the actual executable logic for `const fun`, `meta fun`, generic functions awaiting monomorphization, functions explicitly marked `@inline`, and the initializer of every `const` and `static` item.
- **Block Layout:** This section is a contiguous sequence of IR blocks. To ensure the compiler can safely allocate memory and avoid buffer overruns, every IR block strictly begins with a `U32` length prefix specifying the **exact number of serialized bytes** that follow for this block (excluding the 4-byte prefix itself).
- **Node Structure:** Instructions are stored as flat arrays of fixed-width nodes (e.g., 16-byte SSA quadruples). To accommodate instructions requiring variadic operands (like function calls with multiple arguments), the primary instruction node encodes an overflow count, dictating that it strictly consumes the subsequent $N$ contiguous nodes in the array. All local variable names are entirely stripped and replaced with De Bruijn indices or SSA-style registers.
- **Linkage:** Function calls and type references inside the IR are strictly linked using Canonical IDs (`U32`), never string names. The 32-bit integer space of a Canonical ID is explicitly partitioned via bit-masking to denote origin:
  1. *Intrinsic Space:* Maps directly to hardcoded compiler primitives (e.g., `U32`, `Span`).
  2. *Local Space:* Acts as a direct index into this AMU's Export Interface (Section 3).
  3. *Foreign Space:* Acts as an index into a local Foreign Symbol Table (embedded adjacent to Section 2), which pairs a Dependency Manifest index with the remote AMU's Canonical ID.
- **Usage (Meta-Expansion Queries):** The query engine deserializes meta fun IR blocks into the sandboxed compiler VM to execute compile-time code generation.
- **Usage (CTFE Queries):** The query engine deserializes const fun IR blocks, and the initializer IR block of a `const` or `static` item, to execute the Compile-Time Function Evaluation engine.
- **Usage (Monomorphization Queries):** The query engine deserializes generic IR blocks, substituting type parameters to generate concrete functions for the leaf module.

#### Section 6: The Query Dependency Graph
To preserve fine-grained sub-file invalidation across cold CLI boots, this section stores the exact inter-item query demands recorded during compilation.
- **Edge Records:** A flat, packed array of 8-byte edge records mapping a `Caller Canonical ID` (`U32`) to a `Demanded Canonical ID` (`U32`).
- **Usage (Incremental Builds):** On a cold boot, the cache manager parses this section to reconstruct the reverse-dependency DAG in memory, allowing it to dynamically invalidate only the specific downstream functions that demanded a changed upstream signature.

### 14.3.2 Sub-File Partial Invalidation

Standard C++ and Rust incremental compilation often suffers from cascading invalidations: modifying a single private line of code in a core library forces thousands of downstream files to recompile. Aster solves this natively at the build-system level by splitting the hashes within the AMU layout.

When a developer edits `math.aster` and recompiles it, the compiler emits a new `math.amu`. Before the build system touches any downstream code, it performs a structural diff against the cached version of `math.amu`.

1. **Signature Diffing (Section 3):** The build system compares the Signature Hashes.
   - *Scenario:* The developer added a new parameter to `fun normalize()`. The Signature Hash inherently changes.
   - *Action:* The build system invalidates and recompiles *all* downstream object files that import the math module and call `normalize()`.
2. **Body / IR Diffing (Section 4 & 5):** The build system compares the IR hashes.
   - *Scenario:* The developer optimized the internal loop inside `normalize()`, but the function signature remains completely unchanged.
   - *Action:* Downstream code that merely calls the standard function is **not** invalidated, because the C-ABI boundary is intact and the `IR Block Offset` is `0xFFFFFFFF`. However, if the function is generic and possesses a valid IR block, the build system marks only those specific downstream files that *explicitly monomorphized* `normalize[T]()` or inlined it as dirty, re-monomorphizing them with the new IR block.
3. **Witness Diffing (Section 4):**
   - *Scenario:* The developer modifies a generic `conform` block.
   - *Action:* The Witness UUID changes. Because Aster performs Witness Stamping (Section 11.4.4), the build system simply queries the incremental cache: *"Which downstream object files physically stamped Witness UUID X into their AST?"* Only those precise files are invalidated and re-monomorphized.

### Why

By dictating a highly rigid, memory-mapped relational structure for the `.amu`, the language specification formally eliminates the concept of "parsing headers." Sub-file partial invalidation ensures that the compiler only performs work mathematically necessary to reflect the exact bounds of a developer's change, enabling million-line systems projects to compile and link incrementally in milliseconds.

---

## 14.4 Determinism and Reproducibility

Aster mandates that builds are fundamentally reproducible. Given the same source tree, dependency graph, compiler version, and declared build capabilities, the compiler is mathematically obligated to produce the exact same byte-for-byte Aster Metadata Unit (`.amu`) and Object (`.o`) files.

### Compiler Architectural Constraints
To achieve bit-for-bit determinism, the Aster compiler specification enforces the following constraints on any conforming implementation:

- **No Unstable Hashes:** The compiler's internal symbol tables, type registers, and AMU serialization logic must absolutely never iterate over unstable hash maps. Any iteration over unordered internal collections must be explicitly sorted by canonical identifier strings or deterministic IDs before code generation or AMU emission.
- **Path Canonicalization:** All source file paths embedded in debug information, panic handlers, or AMU metadata must be strictly canonicalized relative to the root package directory. Absolute filesystem paths are prohibited from leaking into the build artifacts to ensure builds match across different CI environments and user machines.
- **Sorted File Ingestion:** When aggregating multi-file modules, the compiler must sort directory reads alphabetically by filename before parsing. The operating system's filesystem traversal order must never influence the AST evaluation order.
- **Time and Environment Isolation:** Core language macros or built-in functions that query the host environment (`__TIME__`, `__DATE__`, or arbitrary `getenv`) do not exist. Any injection of build-time environment variables must be declared explicitly in the Package Manifest, tracked in the dependency graph, and mapped to deterministic compile-time constants before parsing begins.
- **Thread-Agnostic Output:** The compiler is expected to heavily parallelize parsing, type-checking, and AMU generation. However, multi-threading race conditions must never affect the final output order of warnings, errors, or serialized AMU metadata.

### Why
Deterministic builds are not a luxury; they are a supply-chain security requirement. If a compiled artifact cannot be independently reproduced byte-for-byte by a third party, the compiler has failed to provide a verifiable chain of trust.

---

## 14.5 Diagnostics, Tooling, and Compiler Obligations

In Aster, the compiler is not merely a translator; it is an active pair-programmer. The specification enforces strict responsibilities on its user-facing diagnostics and observability architectures.

### 14.5.1 Error Tracing and Explanations
- **Quality of Tracing:** Unsolvable borrow inferences and lifetime collision failures must render meticulously detailed chain-reaction trace paths within the console. The compiler must visually point to the exact source of the borrow, the mutation site, and the conflicting usage.
- **Intervention Suggestions:** Type inferences failing due to pure missing annotations require the compiler to syntactically suggest exact `move`, `duplicate`, `Heap`, `Counted`, or scope truncation logic. If a reference outlives its `depends` contract, the compiler must explain exactly which `depends` boundary was violated.
- **LSWR Transparency:** If Lexically Scoped Witness Resolution encounters an exact overlap resulting in ambiguity, the error message must list the exact module paths of all conflicting conformances and explicitly suggest the correct `using conform` syntax to disambiguate them.

### 14.5.2 Warning Profiles
The compiler enforces rigorous baseline warnings on logical dead-ends. Unless explicitly silenced, the compiler must warn on:
- Visually confusable Unicode identifiers.
- Definitively unused imports, variables, or generic bounds.
- Unreachable logic branches (e.g., matching on an enum variant that is mathematically impossible to reach).
- Logically dead `defer` executions (e.g., deferring a no-op).
- Mathematically useless `move` assignments on inherently copyable structural records.
- Overtly suspicious explicit coercions (like a `view` adaptation that immediately drops).

### 14.5.3 Compile-Time Observability
Because Aster shifts immense power to **compile-time evaluation** via `const fun`, `meta fun`, and generic monomorphization, the compiler must provide native observability into its own execution:
- **CTFE Profiling:** The compiler must provide a flag (e.g., `--profile-meta`) that outputs an exact trace of which `const` and `meta` functions consumed the most compilation time or hit step-limit thresholds.
- **AMU Inspection:** The compiler toolchain must ship with a native inspection tool (e.g., `aster dump <file.amu>`) capable of human-readably printing the unresolved generic IR, the exported type signatures, and the manifest of Interface Conformances (Witness Tables) contained within the `.amu`.

### 14.5.4 Native Tooling Architecture (LSP)
The compiler's internal architecture must be explicitly decoupled into a frontend AST server and a backend code generator. Emitting Language Server Protocol (LSP) responses is a core compiler obligation, not a secondary community project. Every error and warning generated by the compiler must inherently possess machine-readable structural bounds (start line/column, end line/column) and structured quick-fix payloads.

---

## 14.6 The Package Manifest System (`package.manifest`)

To guarantee namespace safety, manage structural dependency graphs, and prevent unauthorized module namespace extensions ("Module Hijacking"), the compiling boundaries of any Aster package are strictly governed by a declarative manifest file called `package.manifest`.

### 14.6.1 Syntax and Structure
The `package.manifest` file uses a declarative, straightforward structural-record-esque layout that is natively evaluated by the compiler's dedicated manifest format parser. It defines the identity, capabilities, allowed namespaces, semantic dependencies, and the compilation target of a package.
To be clear, `package.manifest` files are **NOT** Aster source code and the manifest format parser of a given Aster compiler should **NOT** be related in any way to its Aster source code parser.

```
{
    // name below is for example purposes only, the exact package `core.io` does not actually specifically exist
    name: "core.io",
	hash: "0x7f8c8c7b",
    version: "1.4.2",
    // Explicitly dictates the output of the compilation pipeline.
    // "library" produces an AMU and object files.
    // "executable" instructs the linker to resolve an entry point and produce a binary.
    target: "library",

    // Explicit list of root modules defined by this package.
    // The compiler enforces a Closed Package Boundary against these modules.
	// names below are for example purposes only, none of these exact modules actually specifically exist
    modules: [
        "core.io.file",
        "core.io.net",
        "core.io.buffer"
    ],

    // Third-party packages this package depends upon.
	// name below is for example purposes only, the exact package `core.sys` does not actually specifically exist
    dependencies: {
        "core.sys": { version: "^2.0.0", hash: "0x9f8c7b6a" }
    },

    // Fine-grained security permissions granted to compile-time `meta fun`
    meta_capabilities: {
        // Blocks or permits AST macros from invoking restricted compiler-VM operations
        read_env: false,
        filesystem: false,
        network: false
    }
}
```

### 14.6.2 The Namespace Firewall
The `modules` array inside `package.manifest` acts as a logical security boundary called the **Namespace Firewall**.
- During compilation, the compiler maps the physical directory tree containing the source files to the explicit list of modules declared in `package.manifest`.
- If the compiler encounters a file containing `module core.io.file` inside a directory that is not part of the physical package boundary of `core.io`, it immediately halts compilation with a fatal security violation.
- External modules can depend on `core.io.file` via `use`, but they cannot inject new files or types directly into the `core.io.file` module. This mathematical closure completely prevents rogue libraries from injecting foreign, unsafe definitions into internal, highly privileged namespaces.

### 14.6.3 Compile-Time Capabilities Sandboxing
Section 11.5 establishes that `meta` code runs in a sandbox. The `meta_capabilities` record inside `package.manifest` dictates the boundaries of this sandbox.
- **Permission Enforcement:** If a macro defined in a dependency attempts to read compile-time environments or invoke compiler-VM side effects without explicit authorization inside `package.manifest`, the compiler-VM triggers an immediate instruction trap and aborts compilation.
- **Traceability:** This ensures that simply adding a package dependency can never silently compromise the host building machine during compilation, satisfying Aster's guarantee of predictable, secure, and reproducible software supply chains.

### 14.6.4 Single-File Scripts and Ephemeral Boundaries
While the Namespace Firewall rigorously secures large-scale projects, system programming often requires rapid prototyping or standalone utility scripts. Aster natively supports compiling a single source file without requiring a physical `package.manifest`.

If the compiler is invoked directly on a single `.aster` file (e.g., `aster build script.aster`), the compiler does not fail; instead, it intrinsically synthesizes an **Ephemeral Package Boundary** in memory.
- **Namespace Inference:** The package name and the sole authorized module namespace default to the file's basename (e.g., `module script`). Any attempt by the file to declare a different module path triggers a compilation error.
- **Zero-Trust Capabilities:** The ephemeral manifest defaults all `meta_capabilities` (network, filesystem, environment) to `false`. These can only be overridden via explicit compiler CLI flags (e.g., `--allow-meta-read-env`).
- **Dependency Isolation:** Ephemeral boundaries fundamentally cannot declare external package dependencies. They may only import from the `core` and `std` libraries provided by the compiler toolchain.

### 14.6.5 Manifest Creation, Hashing, and Load-Time Validation

To fulfill the supply-chain security guarantees established in Section 14.4, the compiler must cryptographically verify the integrity of the package graph before parsing any source code. The `hash` fields present in `package.manifest` are not arbitrary metadata; they are strict cryptographic constraints enforced natively by the Aster compiler.

#### 1. The Package Identity Hash (Self-Hash)
The `hash` field at the root of a `package.manifest` represents the **Package Identity Hash**. It is a cryptographic digest (e.g., SHA-256, truncated to a standard length for the AMU layout) representing the exact, reproducible state of the package's source code.

*   **Derivation:** The hash is calculated by the Aster build tool (`aster pkg lock` or during compilation). It is a Merkle tree-style hash of:
    1. The canonicalized, alphabetically sorted filesystem tree of all `.aster` source files enclosed within the declared `modules` boundary.
    2. The byte-for-byte UTF-8 contents of those source files.
    3. The structural contents of the `package.manifest` file itself (explicitly excluding the `hash` field's own value to prevent recursive impossibility).
*   **Creation:** Developers authoring a new package leave the `hash` field empty (or omitted). Before publishing or finalizing a build, the developer runs the toolchain to compute and statically stamp this hash into the `package.manifest` file.

#### 2. The Dependency Hash Validation
When a package declares a dependency in `package.manifest` (e.g., `"core.sys": { version: "^2.0.0", hash: "0x9f8c7b6a" }`), the `hash` acts as a strict, non-negotiable Subresource Integrity (SRI) lock.

During the initial workspace-loading query, the compiler executes the following strict sequence:
1.  **Resolution:** The build system locates the dependency's source tree (via a local cache, vendor directory, or remote fetch).
2.  **Verification:** The compiler independently calculates the Package Identity Hash of the downloaded dependency using the exact derivation rules outlined above.
3.  **Enforcement:** The compiler strictly compares the calculated hash against the `hash` string explicitly written in the parent's `package.manifest` dependency block.
    *   If the hashes perfectly match, the dependency is trusted, and its `.amu` is loaded or compiled.
    *   If the hashes differ by even a single bit, the compiler immediately terminates with a **Fatal Integrity Error**. It will absolutely not attempt to compile the code, preventing compromised or maliciously modified downstream packages from executing `meta` code or altering safe memory boundaries on the host machine.

#### 3. Ephemeral Hashes for Single-File Scripts
For single-file scripts lacking a physical `package.manifest` (Section 14.6.4), the compiler intrinsically synthesizes the Package Identity Hash in memory. This ephemeral hash is calculated directly from the normalized UTF-8 bytes of the single `.aster` file. Because ephemeral scripts cannot declare external dependencies, dependency hash validation is cleanly bypassed.

### Why
Without defining the exact mathematical targets of the package hashes, "reproducible builds" and "namespace firewalls" are merely theoretical. By forcing the compiler to calculate and verify a deterministic Merkle hash of the source tree at load time, Aster guarantees that if a project compiles successfully on one machine, the developer can be absolutely mathematically certain that the exact same bytes were evaluated across the entire dependency graph.

## 14.7 Program Entry and Execution Semantics

When a package manifest designates `target: "executable"`, the compiler mandates the existence of a definitive program entry point and governs the translation between the operating system's C-runtime initialization (`crt0`) and the Aster memory model.

### 14.7.1 The `main` Function
The entry point of an executable must be a function named `main` located within the root module of the package. To guarantee deterministic ABI handoff, `main` is restricted to one of the following exact signatures:

1. `pub fun main() -> Void`
2. `pub fun main() -> I32`
3. `pub fun main(args: ref Span[Text]) -> Void`
4. `pub fun main(args: ref Span[Text]) -> I32`

**Synchronous Enforcement:** `main` strictly cannot be declared `async`. Because Aster explicitly avoids hidden global allocators or implicit runtime engines, there is no automatic, pre-main global executor startup. The entry point `main` is strictly synchronous. If an executable requires asynchronous operations, it must invoke the standard library scheduler or async execution primitives (such as `spawn` or `unsafe_detach`). These primitives interact with the runtime FFI boundary, which may lazy-initialize the underlying executor context upon first invocation, and explicitly block the main thread to poll tasks to completion.
*Ergonomic Note: While the physical entry point must remain synchronous, standard library or application frameworks may provide an `@entry` or `@main` macro wrapper. This macro leverages **meta-expansion queries** to transparently rewrite an `async fun main()` signature into a compliant, synchronous `pub fun main()` block that boots the native executor and invokes `block_on` under the hood.*

### 14.7.2 OS Handoff and Argument Translation
The Aster compiler does not expose raw `argc` and `argv` pointers to safe code. Instead, the compiler automatically generates a hidden `extern "C" main(int argc, char** argv)` wrapper at the target IR level.

This wrapper is responsible for:
1. Translating the null-terminated `argv` pointers into an inherently safe, stack-allocated `Span[Text]`, verifying UTF-8 validity on initialization.
2. Invoking the Aster `main` function.
3. Translating the return value into the OS exit code (yielding `0` if the return type was `Void`).

### 14.7.3 Initialization and Teardown
Because Aster enforces a strict "no pre-main initialization" policy (Section 6.1 and 6.3), program startup is mathematically instantaneous. There is no hidden `.init_array` executing arbitrary code before `main` begins.

If `main` returns naturally, the process terminates. If `main` attempts to propagate an unhandled error (e.g., `raises IOError`), or if an unhandled `panic` unwinds past the `main` frame, the compiler-generated wrapper catches the divergence, deterministically executes all remaining `defer` and `finalize` blocks in the root scope, prints a formatted stack trace to `stderr`, and exits with a non-zero abort code.

---

## 15. Examples

## 15.1 Generic equality

```aster
module demo

interface Equatable do
    fun eq(self: ref Self, other: ref Self) -> Bool
end

pub struct Point do
    pub x: F64
    pub y: F64
end

conform Point to Equatable do
    fun eq(self: ref Point, other: ref Point) -> Bool =
        self.x == other.x and self.y == other.y
end
```

## 15.2 Error handling

```aster
fun parse_count(text: Text) -> Usize raises ParseError do
    let n = try parse_usize(text)
    if n == 0 then
        raise ParseError.Zero
    end
    n
end
```

## 15.3 Compile-time generation

```aster
meta fun derive_debug(type T) -> Decl do
    // Introspect the target type at compile time
    let info = T.info()

    // Generate formatting code for each field
    let field_prints = [
        quote do print(self.#{f.name()}) end
        for move f in info.fields()
    ]

    // Return a synthesized Conformance AST node
    quote do
        conform #{T} to Debug do
            fun debug(self: ref #{T}) do
                #{field_prints}
            end
        end
    end
end
```

---

## 16. What Aster deliberately does not include

Aster intentionally avoids the following in the core language:

- preprocessor macros
- textual include semantics
- implicit null
- unchecked integer overflow as the default
- hidden global allocator requirements
- general implicit conversions
- class inheritance
- unbounded undefined behavior in safe code
- inline lifetime annotations in user syntax
- non-exhaustive pattern matching by default
- silent import or initialization order tricks
- mathematically rigid Orphan Rules or Specialization Lattices

### Why

These are common sources of bugs, surprise, and cognitive load in older languages and even in some newer ones.

---

## 17. Summary rationale

Aster’s central design move is this:

> **Make the compiler understand everything the programmer intends, but ask the programmer to spell out only the parts that affect semantics or performance.**

That leads to a language that is:

- low-level enough for systems work,
- high-level enough for large-scale software,
- safe without being restrictive,
- and powerful at compile time without relying on macros or ambiguity.

---

## 18. Formal Grammar (EBNF)

The following specifies the surface syntax of Aster using Extended Backus-Naur Form (EBNF).

```ebnf
/* Lexical elements */
NEWLINE ::= "\n" | "\r\n"
Terminator ::= (";" | NEWLINE)+

Program ::= (Declaration Terminator?)*

/* Identifiers conform to UAX #31. The regex below is a structural approximation;
   compilers must strictly validate code points >= U+00A0 against XID_Start and XID_Continue. */
Identifier ::= [a-zA-Z_\u00A0-\U0010FFFF] [a-zA-Z0-9_\u00A0-\U0010FFFF]*
/* Introduce a unified escape rule allowing both single-char escapes and Unicode hex sequences */
EscapeSeq ::= "\\" . | "\\u{" [0-9a-fA-F]+ "}"
/* Apply the escape rule to string, byte, and char literals */
StringLiteral ::= '"' ([^"\\] | EscapeSeq)* '"'
ByteLiteral ::= 'b"' ([^"\\] | EscapeSeq)* '"'
CharLiteral ::= "'" ([^'\\] | EscapeSeq) "'"
IntLiteral ::= [0-9] [0-9_]* ("_" Identifier)? | "0x" [0-9a-fA-F_]+ ("_" Identifier)? | "0b" [01_]+ ("_" Identifier)?
FloatLiteral ::= [0-9] [0-9_]* "." [0-9] [0-9_]* (("e" | "E") ("+" | "-")? [0-9_]+)? ("_" Identifier)?
               | [0-9] [0-9_]* ("e" | "E") ("+" | "-")? [0-9_]+ ("_" Identifier)?

/* Meta-Identifier for unquoting into names/fields */
DeclIdent ::= Identifier | UnquoteExpr

/* Attributes and Modifiers */
Attribute ::= "@" Identifier ("(" ExprList ")")?
Visibility ::= "pub" ("(" Identifier ")")?
DeclModifier ::= Visibility | "unsafe" | "async" | "const" | "meta" | "view"

/* Declarations */
Declaration ::= Attribute* DeclModifier* (
    ModuleDecl | ImportDecl | ConstDecl | StaticDecl | FunDecl | StructDecl |
    EnumDecl | UnionDecl | InterfaceDecl | ConformDecl | ExtendDecl |
    TypeAliasDecl | ExternDecl | UsingDecl
) | UnquoteExpr

ModuleDecl ::= "module" Path
ImportDecl ::= "use" Path ("." "{" ImportList "}")? | "use" Path ("as" Identifier)?
ImportList ::= ImportItem ("," ImportItem)*
ImportItem ::= Identifier ("as" Identifier)?

ConstDecl ::= "const" DeclIdent ":" Type "=" Expr
StaticDecl ::= ("var")? "static" DeclIdent ":" Type "=" Expr

FunDecl ::= "fun" DeclIdent GenericParams? "(" ParamList? ")" ("->" Type)?
            ("given" ParamList)? ("raises" TypeList)? ("where" WhereClause)? ("=" Expr | Block)?

ParamList ::= Param ("," Param)* (",")?
/* Variadics MUST ONLY be allowed semantically in the bare function parameter context as arguments for specifically `extern` functions, for C compatibility */
Param ::= ("const")? DeclIdent ":" Type ("=" Expr)?
        | "type" DeclIdent
        | "..."

StructDecl ::= "struct" DeclIdent GenericParams? ("(" TypeList ")" | StructBody)
StructBody ::= "do" (Attribute* Visibility? DeclIdent ":" Type ("=" Expr)? ("," | ";")?)* "end"

EnumDecl ::= "enum" DeclIdent GenericParams? "do" Variant* "end"
Variant ::= Attribute* DeclIdent ("(" VariantPayload ")")?
VariantPayload ::= TypeList | (DeclIdent ":" Type ("," DeclIdent ":" Type)* ","?)

UnionDecl ::= "union" DeclIdent GenericParams? "do" (Attribute* DeclIdent ":" Type ("," | ";")?)* "end"

InterfaceDecl ::= "interface" DeclIdent GenericParams? "do" InterfaceMember* "end"
InterfaceMember ::= Attribute* DeclModifier* (AssociatedTypeDecl | TypeAliasDecl | InterfaceConstDecl | FunDecl) Terminator?

InterfaceConstDecl ::= "const" DeclIdent ":" Type ("=" Expr)?
AssociatedTypeDecl ::= "type" DeclIdent GenericParams? ("where" WhereClause)?

ConformDecl ::= "conform" UnionType "to" UnionType ("where" WhereClause)? "do" ConformMember* "end"
ConformMember ::= Attribute* DeclModifier* (TypeAliasDecl | ConstDecl | FunDecl | DelegateDecl)

UsingDecl ::= "using" "conform" (UnionType "to" UnionType | "from" Expr)

ExtendDecl ::= "extend" UnionType ("where" WhereClause)? "do" ExtendMember* "end"
ExtendMember ::= Attribute* DeclModifier* (FunDecl | DelegateDecl | StructDecl | EnumDecl | UnionDecl | TypeAliasDecl)

DelegateDecl ::= "delegate" (DeclIdent ("," DeclIdent)*)? "to" DeclIdent

TypeAliasDecl ::= "type" DeclIdent GenericParams? "=" Type
                | "opaque" "type" DeclIdent GenericParams?

ExternDecl ::= "extern" StringLiteral "do" Declaration* "end"

/* Types - Strict Precedence Hierarchy */
Type ::= UnionType ("where" WhereClause)?

UnionType ::= IntersectionType ("|" IntersectionType)*
IntersectionType ::= PrefixType ("&" PrefixType)*

PrefixType ::= ("ref" | "mut" | "ptr" | "any") PrefixType
             | PrimaryType

PrimaryType ::= Path
              | "_"
              | "[" Type ";" Expr "]"
              | "(" Type "," TypeList? ")"
              | "(" Type ")"           /* Grouping, distinct from tuple */
              | StructRecordType
              | FnType
              | UnquoteExpr GenericArgs?

StructRecordType ::= "{" (DeclIdent ":" Type ",")* (DeclIdent ":" Type | "...")? "}"

/* Function types require -> or raises to unambiguously separate from grouped tuples */
FnType ::= "(" TypeList? ")" "->" Type ("raises" TypeList)?
         | "(" TypeList? ")" "raises" TypeList

TypeList ::= Type ("," Type)* (",")?

PathSegment ::= (Identifier | "Self") GenericArgs?
Path ::= PathSegment (("::" | ".") PathSegment)*

GenericParams ::= "[" GenericParam ("," GenericParam)* ","? "]"
GenericParam ::= DeclIdent ("[" "_" ("," "_")* "]")? | ("const" DeclIdent ":" Type)

/* GenericArgs cleanly accepts both Types and Const Expressions */
GenericArgs ::= "[" GenericArgList "]"
GenericArgList ::= GenericArg ("," GenericArg)* (",")?
GenericArg ::= Type | Expr

WhereClause ::= WherePredicate ("," WherePredicate)*
WherePredicate ::= Type ":" Type
                 | Type "==" Type
                 | "return" "depends" "(" DeclIdent ("," DeclIdent)* ")"
                 | Expr

/* Statements and Blocks */
/* Explicitly enforces Terminator between sequential statements. */
BlockBody ::= (Statement Terminator)* Statement?
Block ::= "do" BlockBody "end"

Statement ::= Declaration
            | Attribute* (ExprStmt | LetStmt | DeferStmt)

/* Terminators must be supplied by BlockBody */
LetStmt ::= ("let" | "var") "move"? Pattern (":" Type)? "=" Expr
DeferStmt ::= "defer" Expr
ExprStmt ::= Expr

/* Expressions (Precedence Ordered) */
Expr ::= AssignExpr

/* Strictly right-associative assignment chaining */
AssignExpr ::= PipelineExpr (("=" | "+=" | "-=" | "*=" | "/=" | "%=" | "+%=" | "-%=" | "*%=" | "&=" | "|=" | "^=" | "<<=" | ">>=") AssignExpr)?
PipelineExpr ::= RangeExpr ("|>" RangeExpr)*
RangeExpr ::= LogicalOrExpr ((".." | "..=") LogicalOrExpr)?
LogicalOrExpr ::= LogicalAndExpr ("or" LogicalAndExpr)*
LogicalAndExpr ::= ComparisonExpr ("and" ComparisonExpr)*
ComparisonExpr ::= BitwiseExpr (("==" | "!=" | "<" | ">" | "<=" | ">=") BitwiseExpr | "is" Type)*
BitwiseExpr ::= ShiftExpr (("&" | "|" | "^") ShiftExpr)*
ShiftExpr ::= AddExpr (("<<" | ">>") AddExpr)*
AddExpr ::= MulExpr (("+" | "-" | "+%" | "-%") MulExpr)*
MulExpr ::= UnaryExpr (("*" | "/" | "%" | "*%") UnaryExpr)*

UnaryExpr ::= UnaryOp UnaryExpr | CallExpr
UnaryOp ::= "*" | "-" | "!" | "ref" | "mut" | "move" | "try" | "spawn" | "await"

CallExpr ::= PrimaryExpr ("(" ArgList? ")" | ("." | "::") DeclIdent GenericArgs? | "[" "?"? Expr "]" | "as" Type)*
ArgList ::= Arg ("," Arg)* (",")?
Arg ::= (DeclIdent ":")? Expr

PrimaryExpr ::= Path
              | Literal
              | "(" Expr ")"
              | ArrayExpr
              | TupleExpr
              | AnonStructExpr
              | StructExpr
              | ClosureExpr
              | AsyncExpr
              | HandleExpr
              | UnsafeExpr
              | QuoteExpr
              | UnquoteExpr
              | IfExpr
              | MatchExpr
              | WhileExpr
              | ForExpr
              | LoopExpr
              | WithExpr
              | Block
              | ReturnExpr
              | RaiseExpr
              | BreakExpr
              | ContinueExpr
              | PanicExpr

Literal ::= IntLiteral | FloatLiteral | StringLiteral | ByteLiteral | CharLiteral | "true" | "false"

ArrayExpr ::= "[" ExprList "]"
            | "[" Expr "for" IterMode Pattern "in" Expr "]"
TupleExpr ::= "(" Expr "," ExprList? ")"
AnonStructExpr ::= "{" (FieldInit ("," FieldInit)*)? ","? "}"
StructExpr ::= Path "{" (FieldInit ("," FieldInit)*)? ","? "}"
FieldInit ::= DeclIdent ":" Expr | DeclIdent

ClosureExpr ::= "move"? "fun" "(" ParamList? ")" ("->" Type)? ("=" Expr | Block)
AsyncExpr ::= "move"? "async" Block

Condition ::= Expr | ("let" | "var") "move"? Pattern (":" Type)? "=" Expr

IfExpr ::= "if" Condition "then" BlockBody ("else" "if" Condition "then" BlockBody)* ("else" BlockBody)? "end"
MatchExpr ::= "match" Expr "do" MatchCase* ("else" ("=>")? BlockBody)? "end"
MatchCase ::= "case" Pattern ("when" Expr)? "=>" BlockBody

WhileExpr ::= ("'" Identifier)? "while" Condition "do" BlockBody ("else" BlockBody)? "end"
ForExpr ::= ("'" Identifier)? "for" IterMode Pattern "in" Expr "do" BlockBody ("else" BlockBody)? "end"
IterMode ::= "move" | "ref" | "mut"

LoopExpr ::= ("'" Identifier)? "loop" Block
BreakExpr ::= "break" ("'" Identifier)? [no NEWLINE] Expr?
ContinueExpr ::= "continue" ("'" Identifier)?

WithExpr ::= "with" ExprList Block
ReturnExpr ::= "return" [no NEWLINE] Expr?
RaiseExpr ::= "raise" Expr
PanicExpr ::= "panic" Expr?
HandleExpr ::= "handle" Expr "do" MatchCase* "end"
UnsafeExpr ::= "unsafe" Block

QuoteExpr ::= "quote" Block
UnquoteExpr ::= "#{" Expr "}"

ExprList ::= Expr ("," Expr)* (",")?

/* Patterns */
Pattern ::= Identifier
          | Literal
          | Literal (".." | "..=") Literal
          | "_"
          | "ref" Pattern
          | "mut" Pattern
          | "move" Pattern
          | Path ("(" PatList ")")?
          | Path "{" PatStructList "}"
          | "{" PatStructList "}"
          | "(" PatList ")"
          | UnquoteExpr

PatList ::= Pattern ("," Pattern)* (",")?
PatStructList ::= (PatField ("," PatField)*)? (","? "..")?
PatField ::= DeclIdent ":" Pattern | DeclIdent
```
#(Note: While semantic analysis during compilation would logically reject a high-range \u{...} sequence inside a ByteLiteral since bytes max out at 255/0xFF, at the syntactical parsing level, applying EscapeSeq uniformly ensures the EBNF parser correctly consumes the tokens without throwing a fatal grammar error, leaving range-checking to the compiler's typechecking queries).