# Stave language reference for agents (v0.7; grammar: contracts/grammar.ebnf)

Stave = Rust-family syntax + borrow checker, **no lifetimes, no macros, no implicit anything**, SIMD in type system.
Read whole file before writing Stave. Assume Rust **only** where this file is silent. Compiler is truth; error codes are in contracts/diagnostic-codes.md. Vector code: x86-64, AArch64, wasm32 (§4 Status). Items marked *planned* and §4 describe design.

## 1. Differences from Rust (most common agent mistakes first)

| Rust | Stave | Note | Why |
|---|---|---|---|
| `x` tail expr returns | `return x;` | Blocks are statements, never values (E0021); a bare `{ .. }` is a statement with its own scope. Non-unit fn: a path without `return` = E0207; unit fns may fall off the end | one way to return |
| `let v = if c { a } else { b };` | `let v = if c then a else b;` | Value-if: `then`/`else`, no braces. Chains: `if a then 1 else if b then 2 else 3`. As an operand (also `match`) it needs parens: `1 + (if c then a else b)` (E0004) | blocks are not values |
| `match` as value | `match x { P => e, P2 => e2 }` | Value arms: expressions, comma-separated | blocks are not values |
| `match` as statement | `match x { P => { ... } P2 => { ... } }` | Statement arms: blocks, **no commas** | one spelling per construct |
| `Some(x)`, `None`, `Ok(v)` | `Option.Some(x)`, `Option.None`, `Result.Ok(v)`, `Result.Err(e)` | Variants **always qualified** (E0103), in patterns too | a bare pattern name is always a binding |
| `a::b::C`, `use a::b;` | `a.b.C`, `import a.b;` / `import a.b as c;` | Sole path separator (`a::b` = E0023). `import a.b;` binds `b`; `as c` binds `c`. `::` only before generic args: `f::<T>()`, `v.m::<4>()` (on a built-in that takes none: E0201). First segment: own package, else a dependency, else a module of this package; dependency and module both named `x` = E0107 (write `import mypkg.x;`); a module path starting with a built-in package name (`src/std/x.stv` is `std.x`) = E0107, never that package's | one separator; parse with no symbol table |
| `pub use`, `geo::shapes` via `use geo` | none | No re-exports: `import geo;` gives `geo`'s items only, not `geo.shapes`: `import geo.shapes;` | one path per item |
| prelude `Vec`, `String`, `drop` | `import std.vec;` → `vec.Vec::<u8>.new()`; `import std.string;` → `string.String` | Prelude = `pub` items of `std.core` (`Option Result Copy Send Sync Flat Frozen Drop Display Write`, operator traits) + built-in type names | small, explicit prelude |
| `mod`, `use {..}`, `crate::` | none | Module = file. `src/a/b.stv` is `a.b` (a dot in a file or directory name = E0107); `src/a.stv` and `src/a/` may coexist. Imports acyclic (E0102) | file tree is the module tree |
| `use Trait;` to call its methods | no import needed | `x.m()`: inherent and built-in methods at any deref level first (E0912 warns), then trait impls of this package, `std`, direct dependencies, or the receiver type's package. Two traits with `m`, or two impls of one trait (`Tr<u32>`, `Tr<u64>`) = E0908: call `Trait.m(x)` / `Tr::<u32>.m(x)`. An inherent impl belongs in the package of its struct or enum, a trait impl in that of the trait or of the self type's head (built-in types: `std`); elsewhere: E0420 | method lookup needs no import state |
| `let k = 7;` | `let k: i32 = 7;` or `7i32` | Literals have **no default type** (E0202). Type comes from annotation, param, field, variant payload, tuple element, other operand, or return type; an index is `usize`; a generic arg position takes the type inferred from the non-literal args, else a suffix | no inference across uses |
| `S { a: 1, b: 2 }` | `S.{ a: 1, b: 2 }` | Struct literals and patterns use `.{`: `Shape.Rect.{ w, h }`. `S { … }` = E0014. `Cell::<u32>.{ v: 1u32 }`; variant args may sit on the variant (`G.U::<u8>(1)` = `G::<u8>.U(1)`; both = E0201). `Self.{ .. }` in impls | `{` opens a block: LL(1) |
| `S { a, b }` (shorthand) | `S.{ a: a, b: b }` | No field-init shorthand in literals. Pattern shorthand `S.{ a, b: p }` is allowed. Declarations keep plain `{`: `struct S { a: i32 }` | one spelling per construct |
| `x as usize < y` | `(x as usize) < y` | E0011. Also `a < b < c` is E0012 | `<` after a cast type is always generic args |
| `x as u8` (truncates) | `as` lossless only | Lossy `as` = E0204. Other casts: below table | every lossy conversion is named |
| `i32 + i64` | `a as i64 + b` | No implicit numeric conversion (E0201) | conversions are always visible |
| `+` wraps in release | `+ - *` **trap** on overflow, every build | Wrapping/saturating forms: below table. `/` by 0, `MIN / -1`, `MIN % -1` trap. On constants that trap is E0203: `255u8 + 1`, `x / 0` | debug = release; no silent wrap |
| `x << 40` on u32 | traps (const amount: E0205) | Amount has the left operand's type (`x << 3`: `3` is u32). `<<%` `>>%` mask amount by bits-1. `>>` `>>%` arithmetic if signed, logical if unsigned | CPUs disagree on big shifts; trap is portable |
| `!x` on int | `~x` | `~` = bitwise NOT. `!` = bool NOT | `!` is bool-only: no truthiness |
| `'a` lifetimes | none (E0024) | References are second-class (§3) | borrow check per function, no lifetime solver |
| `static mut X: T` | `static X: T = e;`, `const X: T = e;` | A `static` is one immutable global shared by all threads: reads and `&X` are safe, assignment, `&mut X`, and `&mut self` calls are E0503; it is never moved from: a by-value use of a non-Copy static or part is E0504. T must be `Sync` (E0417): plain data, `atomic.U64`, `sync.Mutex<T, R>`, `sync.Once<T, R>` (changed through `&self` methods). `e` is a const-expr; no ref/view types (E0413) except static `&str`, `embed_bytes` `&[u8]`, and aggregates whose only ref/view leaves are those. `static mut` = E0809 (std/runtime only). A `const` is copied at each use: its type has no drop glue (E0413) | shared globals must be Sync |
| `-> !`, `loop {}` as a value | `-> never` | `never` only after `->` (E0209). A call to a `-> never` fn ends the path (no `return` after it, E0207); a `-> never` fn must end every path in such a call or a `loop` without `break` | `!` stays bool-only |
| `impl Drop`, `drop(x)`, `x.drop()` | `impl Drop for S { fn drop(&mut self) { .. } }`; `mem.drop(x)` (`import std.mem;`) | Runs at scope end (reverse declaration order) and when an initialized place is overwritten (`x = v`, `*p = v`). S is a struct or enum of the impl's package (E0419). `x.drop()`, `S.drop` as a fn value = E0909. An `impl Drop` whose head overlaps an `impl Copy` head (some type is an instance of both, bounds not counted) = E0416 | destruction is never written by hand |
| `ptr::read(p)`, `ptr::write(p, v)` | `p.read()`, `p.write(v)` (unsafe) | `*p = v` drops the old pointee; `p.write(v)` does not (uninitialized slot); `p.read()` copies `*p` if Copy, else moves it (slot uninitialized). `*p` by value only for Copy | the drop is visible at the call |
| `std::mem::size_of::<T>()`, `needs_drop` | `size_of::<T>()`, `align_of::<T>()`, `needs_drop::<T>()`, `embed_bytes("rel/path")` | Built-in, no import; `size_of` / `align_of` const-evaluable. `needs_drop` (dropping a T runs code): `bool` fixed per instance, no const-expr; an `if` on it compiles one arm. Unsized concrete type = E0911. `embed_bytes("rel/path")` returns static `&[u8]` (E1004 on bad/escaping/missing/over-64 MiB file) | built-ins without a module |
| `-> &T` | `-> &T from x` | Returning a borrow of a param must name it (E0510); no `from` = borrows nothing (literals, statics, fn items) | names the origin without lifetime params |
| `unsafe { }` | `unsafe("why this is sound") { }` | Obligation string mandatory (E0013). Also before an expr, `fn`, `trait`, `impl`, `dispatch`: `unsafe("..") fn` | every obligation is written and inventoried |
| `where T: X` | `<T: X + Y>` | Bounds inline only (E0022) | one spelling per construct |
| closure syntax | `fn(x: i32) -> i32 { return x + 1; }` | Closures: explicit param types, captures by ref only (`&` only if every use is a read, through any `*`/auto-deref: else `&mut`; contracts/lang-details.md). Type is the fn type `fn(i32) -> i32`, a view (§3) | no inference; non-escaping needs no heap |
| `println!`, `vec!`, `format!`, `assert!` | none | No macros, no attributes. Output: `io.print(f"n = {n}\n")` | no hidden code; linear compile time |
| `#[derive(Clone, Copy, Eq, Ord, Hash)]` | `impl Copy for S {}`, `impl cmp.Eq for S {}` | Empty impls, closed list. `Copy`: fields Copy (E0415; `&mut T` never). `Eq Ord Hash Clone`: in the type's module (E0906); E0222 for missing trait, cycle, or `Clone` on view/`Drop` (contracts/lang-details.md) | no attributes; one spelling |
| `format!("{}", a + b)` | `f"{name}"`, `f"{p.x}"` | f-string holes: **names or field paths only** (E0006, Notes); value, through any `&`, must impl `Display`: ints, floats, `str`, `String`, `bool` (`true`/`false`), `char`. An f-string is an owned `String`, borrowed automatically where `&str` is expected (`&String` → `&str`). Keep it: `let s = f"..";`, pass `&s` | lexer stays regular (parallel lexing) |
| `/* */` | `//` only | No block comments (E0029; write `a / *p`, not `a/*p`) | no nesting state: regular, parallel lexer |
| `0..`, `..n`, `..` | `a..b`, `a..=b` | Both ends required, same type; `xs[a..]` only as a sub-slice (E0031) | only two range types |
| `'label: loop`, `break v` | `loop { }`, `break;`, `continue;` | No labels, no break-with-value | blocks are statements; simpler CFG |
| default trait methods | none | Trait bodies hold signatures only: `fn f(&self) -> T;` | per-function checking |
| overloading, truthiness, null | none | `if n != 0`, not `if n` | one meaning per name; explicit tests |
| `mut self` param | `self`, `&self`, `&mut self` only | Rebind: `let mut s = self;` | params are immutable bindings |
| `x @ P`, `..` rest | not in grammar | Bind the value by name to reuse it. A struct pattern names every field, also through `&` (E0208; not beside the private-field E0106): `f: _` ignores one (a moving pattern drops it where it binds, §3) | not admitted yet (simplicity) |
| `v.pop();` (value ignored) | `let _ = v.pop();` | A non-`()`, non-`never` expression statement is E0210 | an ignored `Result` is always visible |

Casts and overflow operators (outside the table: they contain `|`):
- `as` lossless only: int to int of same sign and >= bits, or unsigned to wider signed (`usize`/`isize` = `u64`/`i64`). `as%` wraps/truncates, `as|` saturates (NaN → 0), `as?` → `Option`, `as~` rounds to nearest even (int→float, f64→f32, f32→f16). Bit copy to same type: scalars, vectors, masks, refs, raw ptrs (else E0204). Fieldless enum `as` int holding its last index (from 0) reads without moving; no cast back.
- `+% -% *% <<% >>%` wrap. `+| -| *|` saturate. Compound forms: `+%= -%= *%= <<%= >>%= +|= -|= *|=`. Int methods `popcount clz ctz mul_hi mul_wide rotl(n) rotr(n) bswap reverse_bits min max abs clamp div_ceil checked_add/sub/mul` (`None` where `+ - *` trap; rotate `n: u32` mod the width), `clmul(b) clmul_hi(b)` (unsigned fixed width: low / high half of the carry-less product; one instruction with `pclmul` / `pmull`); `abs` (signed), `div_ceil` trap as `-x`, `/`; `clamp(lo, hi)` asserts `lo <= hi`.

**Not in Stave** (write the right column):

| Rust form | Stave |
|---|---|
| `if let`, `while let` (E0019) | `match` (statement or value form); `let P = e else { .. };` (`else` diverges, E0207; `P` refutable, E0301) |
| `let x;` (no type) | `let [mut] x: T;` (explicit type & single name only, E0220; initialize before use, E0502) |
| `ref x`, `&x` patterns, slice patterns `[a, b]` | bind by value, then borrow; index the slice |
| tuple structs `S(i32)`, unit structs `S;` (E0026) | `struct S { v: i32 }`, `struct S {}` |
| `mut x: T` params (E0025) | `x: T` then `let mut y = x;` |
| supertraits `trait A: B`, associated types/consts | separate bounds `<T: A + B>`; generic params; top-level `const` |
| nested `fn` items | top-level `fn` |
| `!` (never type, E0027), `impl Trait for !` | `-> never` |
| `dyn Trait`, `impl Trait` (E0028) | generics `<T: Trait>`, or fn types |
| `pub(crate)`, struct update `..base`, `A = 1` discriminants | `pub`; write every field; `e as u8` is declaration position |
| `r".."` | `"…"` or `b".."` with `\` escapes |
| `i128`, `u128` (no such types) | multi-word math on `a.mul_wide(b) -> (hi, lo)` (i32/i64/u32/u64), `a.mul_hi(b)` (high half; any fixed-width int) |

Notes:
- `unsafe("..") expr` is for value positions only. At statement start `unsafe` always opens a block: `unsafe("..") { *p = 1; }`, not `unsafe("..") *p = 1;`.
- An `unsafe("..") fn` states the **caller's** obligation (calls need `unsafe`). Its body is not unsafe: unsafe ops inside need their own `unsafe("..")` (E0803). Methods too: `pub unsafe("..") fn` inside `impl`.
- `&mut (*p).f[i] as *mut T`, cast at once, only computes an address: safe (`i` is still tested).
- `c.select(a, b)` on a `bool` (built in, no import): `a` if `c`, else `b`. `a` and `b` have one type, any type (E0201). Both are always evaluated, left to right, so `(i < n).select(xs[i], 0)` traps for `i >= len`; then one is picked without a branch (constant time); the other is dropped at the end of the statement. The mask form `m.select(a, b)` is lane-wise (§4); `if`/`match` evaluate one arm.
- Or-patterns, at the top of a `match` arm only (not nested, not in `let`/`for`): `Tok.Plus | Tok.Minus => 1u8,`. Every alternative binds the same names with the same types and modes (E0302). The first alternative that matches binds them; the guard then runs once (false: next arm). An alternative that never matches is E0301.
- A `match` (or `let`) on a `&E` binds fields as `&T`: `Shape.Circle(r) => *r * *r`; `match *e` binds by value, Copy fields only (else E0504).
- A pattern binds a name once and names a field once: `(a, a)`, `P.{ x, y: x }`, `P.{ x, x: _ }` are E0105.
- f-string holes: a name, `self`, or a field path (`{n}`, `{self.n}`, `{p.x}`); bind a tuple step or expression to a local first (`let a = t.0;`). A literal `{` is `\{` (`{{` = E0006).

Same as Rust: `fn`, `let`/`let mut` (with `= e`, `= e else { .. };` whose `else` block has no `P` bindings and diverges on every path else E0207, or typed `let [mut] x: T;`), `struct`, `enum` (tagged), `impl T`, `impl Trait for T`, `trait`, `pub` (else private to the module, E0106; none on trait impl methods, E0907; a private struct field named by `.`, a literal, or any pattern of its struct outside the module is E0106, a pattern once at the type name; enum variant fields have no privacy), method auto-ref (`x.m()` with `&self`/`&mut self`), auto-deref on `.` through `&`/`&mut` chains, implicit reborrow of `&mut` args, `&T`/`&mut T` (shared xor exclusive), moves, `?`, `[T; N]`, `[T]`, tuples (`t.0`: the index is one to nine decimal digits, leading zeros allowed; a suffix, radix prefix, or `_` is E0208), `[e; n]` (`e` Copy unless `n` is the constant 1, E0418), `while`, `for x in a..b` (ints), `match` exhaustive (E0300), guards `P if c =>`, `*const T`/`*mut T` (deref unsafe; casts `&x as *const T`, `&mut x as *mut T` safe), `type A = B;`, `const X: T = e;`, `Self`.
- Type aliases (`type A = B;`, generic `type R<T> = Result<T, E>;`, cross-module `pub type` facades) whose target is a struct or enum construct and destructure through the alias: `A.{ … }`, `G::<T>.{ … }`, and `m.A.{ … }` struct literals and patterns (`A.{ … }`, `G.{ … }`, `m.A.{ … }` omit `::<…>` in patterns), and enum variants `A.Unit`, `A.Tuple(x)`, `A.Rec.{ … }` (`G::<T>.V`, `m.A.V`; turbofish on the variant segment itself is E0201). Bounds and the underlying struct's field privacy (E0106) are checked identically; non-enum/non-struct aliases keep E0208 on `.Name` and E0201 on `.{}` or non-variant steps.
- Fieldless enums (no variant has fields, generic included) support built-in `==` and `!=` (including in `const`) without `Copy` or moving operands and `as` to an integer type (E0204 on a payload enum); `<`/`<=`/`>`/`>=` and `==`/`!=` on payload enums are E0206.
- `?` passes a matching error on; for another error type it calls `std.convert.FromErr<Low>.from_err` (with its effects; missing: E0201 `try-error`; ref/view error: E0201 `try-view`; no chaining, none for `Option`).
- Unsized `str` and `[T]` by value are E0221 (E0911 in an instance): write `&str`, `&[T]`. A method whose impl bound fails is E0901 (`Flat`: E1407, `Frozen`: E1410). A module named like a built-in type warns E0224 (still names the module).

## 2. Lexical, keywords, items

- No raw newline inside `"…"`, `f"…"`, `'…'` (E0015). Escapes: `\n \t \r \0 \\ \' \" \{ \}`, `\x00`-`\x7F` (`str` is UTF-8), `\u{1F600}` (not in `f"…"`); else E0203. `b'a'` is `u8`, `b".."` static `&[u8]` (ASCII, `\x00`-`\xFF`, also in patterns).
- Identifiers are ASCII: `[A-Za-z_][A-Za-z0-9_]*`. Non-ASCII only inside literals and comments; `@ $ \ #`, backtick, control bytes elsewhere = E0018.
- `#!` at file start is a shebang comment (`#!/usr/bin/env -S stave run`); else E0018.
- Float text (`Display`, f-strings): shortest round-trip digits: `6.0`, `1e-6`, `1e21`, `-inf`, `NaN`, `-0.0` (std/README.md Floats).
- Ints: `1_000`, `0xff`, `0b1010`, `0o17`, suffix `5u8`; bit patterns in hex. Floats: a digit after `.` (`1.0`, not `1.`), suffix `1.0f32`. `-128i8` legal (minus folded), `128i8` = E0203.
- Statements end with `;`. `if`/`while`/`for`/`loop`/`match` statements take no `;` after the block.
- Syntax errors: a file with unbalanced brackets gets one E0016 and nothing else. Otherwise each item shows only its **first** syntax error and is dropped.
- Reserved (never use as names): `fn let mut const static struct enum trait impl for in while loop if then else match return break continue pub import as from needs dispatch unsafe extern self Self true false tail masked scalar exact align copy type view scope spawn strict emulate test allocator kernel requires ensures rec without invariant decreases ghost pure spec forall exists derive async await yield effect` (the last twelve have no meaning yet; `result` is not: Contracts bullet).
- Integer types: `i8..i64 u8..u64 isize usize`. Also `f32 f64 bool char str`, and `never` (return type only). Built-in names, not keywords: a local of the same name shadows them. `usize`/`isize` are 64-bit on every target; `&[T]`, `&mut [T]`, `&str` are two words (pointer, length).
- `test fn name() { }` runs under `stave test`, not in builds. With params it runs once per generated input: `test fn t(xs: &[u32], k: u32) requires(xs.len() <= 17 && k < 8) { .. }`. Param types: ints, `bool`, `char`, `f32`, `f64`, and arrays, tuples, visible structs, `&[T]` (with `requires(p.len() <= N)`) of those; with params it returns `()` (else E0214). `requires` clauses bound and filter the inputs (generation, failures, reruns: contracts/cli.md `stave test`).
- Fn types: `fn(i32, &T) -> &T needs(avx2)`. Closures and fn items coerce to fn types. No `from` in fn types: a call through a fn value borrows from **all** its ref/view args and from the fn value itself (a closure may return a borrow of a capture held by `&`; of one held by `&mut`, even through a dereference: E0512). `needs` / `without` after a fn type belong to it; after `->` parenthesize (else E0030): `fn f() -> (fn() needs(x))`, the returned fn needs x; `-> (fn()) needs(x)`, f does. A `fn(..) needs(F)` value is usable as `fn(..) needs(G)` only if F ⊆ G ∪ the enclosing fn's needs ∪ the target baseline (E0707).
- C FFI: `unsafe("sigs from zlib.h 1.3") extern "C" { fn crc32(c: u64, p: *const u8, n: u32) -> u64 without(alloc, io, lock, block); fn printf(f: *const u8, ...) -> i32; }`. The obligation is required, the ABI string is `"C"` (E0811); calls are unsafe unless its `without` lists `unsafe` (then the block promises that every argument of its type is right); an import has every effect except those its `without` lists (a claim of the obligation). C signature types: ints, `f32 f64 bool`, raw pointers (not to `[T]`/`str`), `()`/`never` returns (else E0804: pass structs by pointer). Variadic args: `i32 u32 i64 u64 isize usize f64` or such pointers (E0813: write `x as f64`). Export: `extern "C" fn add(a: i32, b: i32) -> i32 { return a + b; }`, also with `unsafe("..")`, `without`, `requires`, `ensures`; callable from Stave, not a fn value (E0807). Symbol = the fn name, unmangled, once per program (E0812). A `kind = "lib"` package for x86-64 Linux builds an object with these exports for C hosts (contracts/native-lib.md: panics, hooks, `[lib]`): no threads, processes, or GPU behind an export (E0814), none returns `never` (E0815), and a panic ends the call, not the process. On x86-64 and AArch64 Linux, a binary that calls an import links dynamically against `libc.so.6` and each reached import's library, resolves imports with `dlsym` before `main`, and exits through libc (missing libraries or functions exit 127); `[target.<name>.link]` in `stave.toml` names each module's C library (default `libc.so.6`, `/usr/lib/libSystem.B.dylib` on `aarch64-macos`, which links via `.tbd` stubs and `ld64.lld`; `kernel32.dll` on `x86_64-windows` and `aarch64-windows`, linked by `lld-link`, where C `long` is `i32`), and variadic C functions must be declared with `...` (contracts/cli.md). On `wasm32` the host supplies an import (module `env`).
- Struct layout: fields in declaration order with C alignment and padding, the same on every target. Enums and tuples have no fixed layout.
- `allocator my.alloc;` replaces the global allocator (`runtime.alloc.{try_alloc, try_realloc, free}`) with `my.alloc` (at most one per binary; all three required with exact signatures: E0104). Allocation failure panics `OutOfMemory`; the `try_` methods of `Vec`, `String`, `std.arena` return `Result.Err(vec.AllocError)` instead (`Vec.try_push(x)`: `Result.Err(x)`).
- Fn clauses, after `-> R` in this order: `needs`, `without`, `requires`, `ensures`. No clause, no promise: a fn's effects are inferred (per instance) and its callers' clauses are checked against them, but it promises only what it writes.

| | static, by name | run time, by predicate |
|---|---|---|
| demand: each caller establishes it | `needs(avx2)`: by its own `needs`, the baseline, or a `dispatch` arm | `requires(p)`: proved, else checked at entry |
| promise: the fn guarantees it | `without(alloc)`: checked on all it can reach | `ensures(q)`: proved, else checked at each return |

- Recursion marker: `rec fn walk(n: &Node) -> u32 { .. }`, also on methods, `test rec fn`, `unsafe("..") rec fn`; not on trait signatures, closures, `dispatch`, `kernel`, `extern` fns. Every fn of a call cycle must carry it (E1402 names the cycle); calls through fn values count, `dispatch` counts as its arms, each instance is checked. A cycle through a closure literal is E1409: make the recursive part a `rec fn`. Dropping a recursive value (`struct N { kids: vec.Vec<N> }`) needs no marker; a user `Drop` impl on a cycle (it drops a value of its type: one it makes, or a child it pops) is a `rec fn drop`, and only the user fns of such a cycle need the marker. Stacks are sized from what they can call; one that reaches a call cycle (recursion or a drop cycle) gets `[run] stack` and traps `StackOverflow` past it (contracts/cli.md; limits: known-limits.md §1). A `rec fn` on no cycle is warning E1411.
- Deny clause: `fn f(xs: &[u32]) -> u32 without(alloc, trap, lock) { .. }`. Effects: `alloc trap rec lock unsafe io block park` (else E1404); neither the fn nor anything it can call may have a denied one (E1401 names the call chain). `trap`: an op that can still trap after the proven bounds checks are removed (the same in every build), or a call cycle; `rec`: a call cycle; `unsafe`: an `unsafe(..)` outside std and runtime; `io`: a system call, except the allocator's, a lock's, or a thread's; `block`: may wait for something outside the fn: a child task, a file, a completion queue, a device (std's: contracts/lang-details.md); `park`: a wait on a completion queue, a part of `block` (denied with it; contracts/lang-details.md). A generic fn is checked per instance (not when never instantiated). Fn types carry it: `fn(..) without(D1)` is usable as `fn(..) without(D2)` only if D2 ⊆ D1, a closure or fn item only if it has no effect in D2 (E1403); a call through it has none of D2. Not on trait methods.
- Contracts, on fn items and inherent methods (also `unsafe(..) fn`): `fn push(v: &mut vec.Vec<u32>, x: u32) requires(x < 1000) ensures(v.len() == old(v.len()) + 1) { .. }`. Checked in every build: `requires` clauses in order at entry, `ensures` clauses in order at each `return`, `?` error return, and the end of a unit body. A false clause panics `Contract`, located at the call for `requires`, at the `return` for `ensures`. Inside `ensures`, `result` is the returned value and `old(e)` the value of `e` at entry (after `requires`); `e` must be Copy (E0213). Both are contextual names inside clauses only (a param named `result` / `old` in a fn with `ensures`: E0212 / E0213). Operands (E0211): calls only of safe fns whose params are `&` or Copy; no `unsafe`, closures, f-strings, `?`, `&mut` borrows, statics, intrinsics; a `&mut` param may be read (never written or passed as `&mut`); an `ensures` reads params only of `&`, `&mut`, or Copy type (`ensures` at a converting `?` reads the converted error; more: contracts/lang-details.md). A fn called in a clause must not have `io`, `lock`, or `block` (E0211 `impure-call`; `alloc`, `trap` are fine). What a clause touches must be `Frozen` (§3; E0211 `frozen`, `static`), and it is borrow-checked where it runs (contracts/lang-details.md). A check proved true is removed (a redundant `requires`: warning E0216); one that always fails is an error (E0215 `requires`, E0217 `ensures`, E0218 a call); any other stays a runtime check that may trap (contracts/lang-details.md). Not on trait methods or trait impl methods; a `requires` on a parameterized `test fn` never panics (it selects inputs, above).
- const-expr (`const`, `static` init, array len): literals, consts, math, compare, `as`-family, `size_of`/`align_of`, `embed_bytes("rel/path")` (≤64 MiB: E1004), `if then else`, aggregates, `atomic.{U64,U32,Usize,Bool}.new`, `cell.UnsafeCell.new`, `sync.Mutex.new`, `sync.Once.new`. Calls to your own module fns (no marker, not `impl`) run with ints, `bool`, `char`, arrays, loops, `if`; other forms, traps, limits = E0904 (contracts/lang-details.md).
- Generics are monomorphized and checked at the definition (E0901). Unbounded instantiation (`f::<[T; 1]>(..)` inside `f<T>`) is E0902; so are declarations whose types create more than 1,048,576 distinct types by substitution (`types`, contracts/lang-details.md). An impl param that does not occur in the self type (`impl<T> A`, or `T` only in the trait's args): E0421. A type nests at most 1,000 levels, a struct one above its fields (E0005); holding itself by value, even unused, is E0423 (hold a pointer or `vec.Vec`). Const generics: `<const N: usize>`, of an unsigned integer type (else E0201). Generic args: types, int literals, `{const-expr}`, `[i0, i1, ..]`. A const arg has its param's type, also a const param passed on (`inner::<M>()` with `M: usize` for `N: u8`, or an array length `[T; M]` with `M: u32`: E0201). Operator traits, one per mode: `Add` `+`, `WrapAdd` `+%`, `SatAdd` `+|`, same for Sub/Mul/shifts, `Div Rem BitAnd BitOr BitXor`: `fn add(self, rhs: Self) -> Self`; `Neg` `-`, `Not` `~`: `fn neg(self) -> Self`; Self must be Copy (E0422; else a method: `a.add(&b)`). An operator copies its operands: each is Copy where it is used, so a generic one needs `T: Add + Copy`; `T: Add` alone is E0422.

## 3. Ownership, references, views

- Single owner. Assignment and pass-by-value move unless the type is Copy (E0502 use after move). Operands (receiver, arguments, literal fields and elements, operator sides) are evaluated left to right and a by-value one moves when evaluated: a later operand of the same expression using that place or a part of it is E0502 (`f(s, s.n)`; contracts/lang-details.md). A non-Copy value moves whole: taking a non-Copy part by value (`let x = s.f;`, `f(t.0)`, `mk().a`), or moving out of `*r`, `v[i]`, or a closure capture, is E0504: borrow it, `mem.replace(&mut s.f, v)`, or take the whole value apart with a pattern (`let S.{ f, g: _ } = s;`). A pattern that binds a non-Copy part by value moves the whole value where it binds (a guarded arm: once the guard passes) and drops the non-Copy parts it ignores there; any other pattern only reads (contracts/lang-details.md). Copy is judged on the definition: `T` without a `Copy` bound is not. A value whose type has `impl Drop` is never taken apart (E0504). A guard (`P if c =>`) runs after P's names are bound: in `c` they are read-only (moving one = E0504, writing or `&mut` = E0503) and the scrutinee is borrowed (`&mut` or writing it = E0501). A guarded arm binds by value only Copy or `Frozen` types; the guard and closures in it have no by-value use of a non-Copy value, assignment, `&mut` borrow, or `?` (E0505; contracts/lang-details.md); other changes through `&` (cells, atomics, locks) and calls of fn values made outside are not covered. Assigning into a part of a moved value (`s.f = v` after `let t = s;`) = E0502; assigning the whole value re-initializes it. A target is rooted in a local, `static`, or `*r`: `mk().a = 1`, `C.a = 1` (const) = E0503.
- Definite initialization (`let [mut] x: T;`, E0220 without `: T` or non-ident pattern): uninitialized until a whole-local assignment `x = v;`. Reading, moving, borrowing, capturing, or partially writing `x` while possibly uninitialized is E0502. Non-`mut` `let x: T;` allows at most one assignment (reassignment after initialization, move, or loop re-entry is E0503). Conditionally initialized `Drop` locals run drop glue only along initialized paths.
- `&T` xor `&mut T` (E0501). Checked per fn, from signatures only. Every temporary (`&f()`, the receiver in `f().m()`) ends with its statement (a condition, a guard, an arm too): a borrow of it used after that is E0501 (`let r = &f();`: bind `f()` first; contracts/lang-details.md). An assignment ends the value it replaces, so the new value may not borrow it (`x = V.{ r: &x.f };` = E0501). A place's later index or right side may not change a reference, Soa, or Vec its path read first (`v[0] = grow(&mut v)` = E0501).
- References may appear **only** in locals, params, returns, and fields of `view` types. Exception: string literals are static `&str`, byte strings and `embed_bytes("rel/path")` static `&[u8]` (program data, never a loan); `const` and `static` bindings (not `static mut`) may hold those slices directly or inside aggregates (arrays, tuples, `Option`, `view struct`, `view enum`, `if then else`, `[v; N]`) built solely from static-data leaves and such `const`s (no `fn` values, `&mut`, or non-static `&T`), and each satisfies any `from` clause.
- `view struct` / `view enum` may hold references. It is non-escapable: never a field of a non-view type (E0410), never an argument of a std generic without the `view` bound (`sync.Mutex`, `cell.Cell`: E0414), never passed to `forget` (E0412), never `const` or `static` (E0413). A tuple or Option that contains a ref or view is a view too, and so is **every fn value** (closure or fn item used as `fn(..)`): only a local, a param, or a view field. Writing a borrow through `&mut V` (V a view) makes the local view it points to hold that borrow from there on, like `v.f = &x` does: `*q = Option.Some(&x);` then `x` dying or being written while the view is used = E0501; a pointer that may point to several views (`q = if c then &mut a else &mut b`) makes each of them hold it. A pointer held in a by-value view param or a captured view takes only values that borrow nothing (E0513); so does assigning a captured ref or view inside a closure (`r = &z;` with `z` the closure's local = E0513). For the view behind a `&mut` param see the parameter `from` rule below.
- Return a ref or view with `from`:

| param `x` | `-> R from x` | `-> R from copy x` |
|---|---|---|
| `&T` / `&mut T` (T not view) | borrows `*x`; caller's loan lives while result lives | E0521 |
| view `V` by value | inherits x's origins | E0521 |
| `&V` / `&mut V` (V view) | reborrows the view object | inherits V's origins and may outlive the borrow (iterator `next`; a getter of a ref field: `fn src(&self) -> &str from copy self`) |
| owned non-view by value | E0520 | E0521 |

  Multiple origins: `from a + b`. Returning an uncovered origin = E0510. A borrow through a `&mut` field of the view (`&mut *x.buf`, `&x.buf[k]`) is not a copy: `from x`. Borrowing a local = E0512.
- A `&mut` view param declares what the fn stores into the view: `fn reset(&mut self from s, s: &str) { self.src = s; }`, `fn set(dst: &mut V from a + copy b, a: &u32, b: &V)` (origins as in the table; a later param may be named; `copy b` is what `*b` holds after the call's own stores, and so is a `-> R from copy dst` result). Callee: without a clause the view takes only what it already reaches (`h.r = h.other;`); a store the clause lacks = E0513, and the fix names the clause. A borrow made through a `&` param (`&xs[a..b]`, `&other.f`) counts as that param; a `&mut` param is stored by the plain move `l.to = q;` (in a struct literal, in `Option.Some(q)`, or passed on to another storing call it is a reborrow: E0513). The declared origins may also go into a view reached from `*dst` through `&mut` fields (`self.out.take(x)`), and through any other param the clause names without `copy` (`fn f(k: &mut K from q + x, q: &mut V, x: &u32) { q.best = x; }`); otherwise an inner view never takes what the outer one holds (E0513). Only on `&mut V` params, V any type that may hold a borrow (`[V]`, `Option<&T>`, a tuple, `T: view`), of fn items and methods (E0514; not closure, `extern`, `kernel` params), never naming the param itself (E0515); a trait impl repeats the trait method's clauses, also when its `Self` holds no borrow (E0905). A fn with a clause is not a fn value (E0807): a call through a fn value stores nothing, so a closure stores nothing new into a view.
- Caller of such a fn: every view the target reaches through `&mut`, and every view a `&mut`, by-value view, or fn-value source reaches, holds all the clause's sources from the call on, while it or a pointer to it is used: after `p.take(&x);`, `x` going out of scope or being written while `p` is used = E0501. A view that holds a borrow of another part of itself keeps that part borrowed (`o.inner.take(&o.n);` then `o.n = 2;` = E0501); a borrow made through a pointer to the view (`q.cur = &q.n;`) leaves the whole view borrowed for as long as it is used, and so does a storing call for a view it reaches by a `&mut` borrow that is among what it stores (cases: contracts/lang-details.md).
- Unsafe code: a `*mut V` field of a view counts as a `&mut V` field. A `&mut V` made from a raw pointer that belongs to no view param or local the checker can see (also the result of an unsafe fn `from` a `&` anchor) takes only what that view already holds (E0513). The anchor of such a fn must come from a `&mut` borrow of the view it stands for: a store through the result reaches only the views its origins borrow mutably.
- `vec.Vec`, `Option`, `Result`, the `std.iter` adapters, `mem.replace` / `mem.swap` take `T: view`; an instance over a view is a view (`vec.Vec<&u32>` in a local or a view field; a user type needs its own `T: view`). Storing methods declare it: `fn push(&mut self from x, x: T)`, `pop(&mut self) -> Option<T> from copy self`, `swap(a: &mut T from copy b, b: &mut T from copy a)`. A borrow pushed into a container lives as long as the container; a write to `v[i]` stores too; dropping the container is a use, so declare the data first. A `MutexGuard` in a `vec.Vec` counts as held (E1405).
- Generic params reject views unless bound `T: view` (E0414).
- Must-consume: `gpu.Launch` and every type with `impl MustConsume for T {}` is consumed only by a `self` method of T or moved out (a pattern takes one apart only in such a method); an implicit drop on any path, `?` included, is an error (E1104).
- Threads borrow stack data only through structured forms: `scope { spawn { .. } spawn { .. } }` (spawns join at `}` and wherever the scope is left: `return`, `break`, `continue`, `?`; a spawn in a loop runs alongside the earlier iterations' threads; `spawn` outside `scope` = E0801, in a closure inside `scope` = E0808; a target may run spawned work on one thread, at the join, where a spawner that waits for its child first never ends) and `import std.thread;`:
  - `thread.join<A: Send, B: Send>(a: fn() -> A, b: fn() -> B) -> (A, B)`: runs both concurrently.
  - `thread.par_for(lo: usize, hi: usize, body: fn(usize))`: `body(i)` for `i` in `lo..hi`, concurrently, any order.
  - `thread.par_for_mut<T: Send>(xs: &mut [T], body: fn(usize, &mut T))`: `body(i, &mut xs[i])`, concurrently.
  - `spawn` and `join` args: captured `&T` needs `T: Sync`, captured `&mut T` or copied `T` needs `Send` (E0802). A `par_for`/`par_for_mut` body runs on many threads at once: captures need `Sync`, no `&mut` captures (E0802). The argument itself must be a closure literal or fn item: not a fn-typed param, a local, or an `if`/`match` choosing one (E0806). `thread.join`, `par_for`, `par_for_mut` are never fn values (E0807).
  - Locks are ranked: `sync.Mutex<T, R>`, `sync.Once<T, R>`, R a `u32` const-expr: a literal, a named `u32` const, or `{..}` (no default; a const arg has its param's type). While a guard of rank r may be held (until moved or dropped, also by `mem.drop(guard)`; a `try_lock` guard too), every lock taken must rank above r: `m.lock()`, `o.get_or_init(f)` (which runs `f` holding R), through any call, fn value, or drop (E1405), and every lock the threads joined at a `scope` end, `thread.join`, or `par_*` may take (E1406). Two of one rank only together: `let (a, b) = sync.lock_pair(&m1, &m2);` (address order). `try_lock` takes no rank: it never waits, so it is no edge of a wait cycle (its guard is held as above; on a mutex already held, this thread's too, it returns `None`). Not covered: a loop that retries `try_lock` or reads an atomic until another thread acts can spin forever (livelock), and file and completion waits (`block`). No guard may be held across a `park` call (unchecked: no fn has `park` yet).
  - Send/Sync are structural (an ADT is Send/Sync if its fields are) unless it has an `unsafe("..") impl` of the trait: then only its impls count. An impl of Send, Sync, or any `unsafe("..") trait` must be an `unsafe("..") impl` (E0810). A trait goal cycle holds only if all are Send/Sync/Flat/Frozen (contracts/lang-details.md).
- `Flat` (prelude) = no pointer inside, so a value may be copied bytewise to a thread, the GPU, or a file. Derived per type (per instance for generics), never implemented: any `impl Flat` is E1408. A type is Flat iff no field, enum payload, array / tuple element, or type argument, at any depth, is a reference, view, raw pointer, fn value, `UnsafeCell` (so no `Cell`, atomics, `Mutex`), type with `Drop` (`vec.Vec`), or must-consume type; `str` and slices are not Flat, a generic param only through `T: Flat`. Demand it by `<T: Flat>`: E1407 names the first non-flat component and its path (`a.p`, `[_]`, `Some.0`).
- `Frozen` (prelude) = nothing reachable from a value changes while it is only shared. Derived like Flat (`impl Frozen` = E1408): no `UnsafeCell` and no fn value (captures are not in its type) through fields, payloads, elements, type arguments, or the pointee of a reference or raw pointer. `&u32`, `&[T]` of Frozen T, views, `vec.Vec<u32>` are Frozen; `Cell`, atomics, `Mutex`, `&atomic.U64` are not. Flat implies Frozen. `<T: Frozen>` (or `T: Flat`): E1410 names the first such component (`*` = pointee). Contracts ask for it.
- Slice methods of `std.slice` (no import) are SIMD inside: `xs.sum()` (ints trap `Overflow` where a sequential loop would; floats: 32 (f32) / 16 (f64) logical lanes, §4 Float semantics), on floats `xs.dot(ys)` (same rule; lengths differ: `Assert`), `min max` (→ `Option`), `find(x)`, `eq(ys)` (floats: `==`), `fill(x)`, `copy_from(src)`, on `[u8]` `find_byte find_any_byte(set)`, on any Copy T (a view too) `count any all` (pred `fn(T) -> bool`, called on any elements, in any order, any number of times). Planned: `map_into(dst, f)`, `sort`, `par_sum par_map_into par_sort`.
- Aliasing: while a fn runs, the bytes a `&` param points at (not those they point to) are not written outside `UnsafeCell`, those of a `&mut` param are used only through it, and both stay allocated; a pointer made from a `&` never writes outside `UnsafeCell` (Cell/Mutex wrap it; no run-time-checked borrow type: share mutable structure by index, `Mutex`, or `unsafe` + UnsafeCell). Check removal uses the `&` part, and `--release` also keeps loaded values because of it. A type writing through `&T` or a raw pointer reached from it, outside `UnsafeCell`, is wrongly `Frozen`.
- Debug and release remove the same bounds checks, each with a separately checked proof, so both trap at the same places: `for i in 0..xs.len()`, chunk loops, lengths proven equal earlier on every path (`if a.len() != b.len() { return ..; }` or a `debug.assert` of it, then `b[i]` in `for i in 0..a.len()`), and constant offsets from the bound (`xs[i - 1]` in `for i in 1..xs.len()`, `xs[i + 1]` in `for i in 0..xs.len() - 1` or `while i + 1 < xs.len()`, `f32x8.load(xs, i)` and `xs[i + 7]` in `while i + 8 <= xs.len()`), and an int field behind a `&` param read twice, directly or by a one-load getter (not behind `&mut` or in a `Cell`): so every column of a `&soa.Soa` param has its `len()` (`ps.x[i]`, `ps.y[i]` in `for i in 0..ps.len()`). Facts come from `<`/`<=`/`==`/`!=` tests on unsigned values, sub-slices (`&xs[0..n]` has length `n` and proves `n <= xs.len()`; `&xs[a..a + 64]` has length 64), and `+`/`-` of constants (they trap on overflow: `xs.len() - 1` of an empty slice traps `Overflow`); `+%`, casts, and signed values prove nothing, and a slice assigned after the test is a new slice.
- Sub-slice: `&xs[a..b]`, `&mut xs[a..=b]` (range written in the brackets, `usize` ends; `xs[a..]` is `xs[a..xs.len()]`, `xs` evaluated once) on an array or slice is `&[T]` / `&mut [T]` of elements `a` up to `b` (exclusive / inclusive); `xs[a..b]` alone is a `[T]` place (`xs[1..4][0]`, `.len()`), never a value (E0504). Traps `Bounds` unless `a <= b <= len` (`a..=b`: `b < len` and `a <= b + 1`). It borrows the whole operand, like `&xs[i]`: even disjoint sub-slices of one array conflict. `vec.Vec` indexes as its `[T]` (`v[i]`, `&v[a..b]`); `String`, `str` take no index. `&[T; N]` coerces to `&[T]` (`&mut` too) where one is expected (`f(&a)`; `as` is E0204). Arrays, slices, `str` have `.len()`.
- Slice index out of range traps at runtime. Never UB. E0225: a constant (a literal, a const or static by name) index or range past an array's known length, or range that starts past its end (`xs[3..1]`). E0226: in the root package, outside generic fns, a proof that an index or range fails whenever reached (limits: known-limits.md §3). Each index step tests its index (`Bounds`) as soon as the index is evaluated, before the next step and any later operand, for every array, slice, and `vec.Vec`: `g[f()][h()]` runs `f`, its test, `h`, its test; `g[f()] = k()` and `g[f()] += k()` trap before `k` runs; a place left unused is still tested (`let _ = g[i];`, `match g[i] { _ => .. }`, `g[i].len()`). A trap (panic) prints `panic: <Kind> at <file>:<line>:<col> in <fn> (thread <n>)` (`<file>` of a std site: `std/vec.stv`) to the target's diagnostic channel (stderr on Linux) and exits with code 101 on every target (limits: known-limits.md §1); a trap never returns (no unwinding; in a C library the failed call returns zero to its host). Kinds: `Bounds Overflow DivByZero Assert OutOfMemory StackOverflow Unwrap UnsupportedCpu Deadlock Contract Poisoned` (`UnsupportedCpu` at start: the CPU lacks a `--target` baseline feature; `Deadlock`: a wait that can never end: `get_or_init` re-entered from its own `f` (only unsafe code gets past the rank check), `lock_pair` given one mutex twice; `Contract`: a false `requires`/`ensures` clause; `Poisoned`, C libraries only: a lock whose holder panicked).
- Error trace: `Result.unwrap` / `Result.expect(msg: &str)` on `Err` print the task's latest error trace under the panic line (`expect` puts `msg` first): the `Result.Err(..)` that made it, then a via per `?` that passed it on (format, restarts, tasks: contracts/lang-details.md). Out of band (no effect), the same in debug and release. `std.debug.err_trace()` copies it; `r.map_err(f)` and a converting `?` keep it and add a via. `Option.expect(msg: &str)`, `Result.unwrap_err()`, and `Result.expect_err(msg: &str)` panic `Unwrap` on the unexpected variant (`expect`/`expect_err` print `msg` on the next line).
- Assertions: `std.debug.assert(cond: bool, msg: &str)` panics with `Assert` when `cond` is false (`msg` on the next stderr line).
- Safe code has no undefined behaviour (UB). Every op gives a value, a trap above, or, in `unsafe` code only, a UB of this closed list: a use of memory the borrow model forbids (contracts/borrow-model.md: accesses are judged by pointer tag), chiefly: breaking the aliasing rule; using a reference, or a raw pointer made from it, after a foreign write outside `UnsafeCell`; writing through a `&mut` a foreign read froze (loaded as `&mut` through a `&`, a `&mut` is a `&`; read as a raw pointer it keeps its tag); a pointer used outside its live allocation or unaligned; reading a slot a non-Copy `p.read()` moved out of; a data race through raw pointers or `UnsafeCell`; a call through a fn value whose words were not made as a value of a fn type with its params and return type (a cast from another fn type).
- Unspecified results, a closed list: the sign and payload of a NaN result (also its quiet bit from `min_x86`/`max_x86`, §4); the order and number of calls of a `std.slice` predicate; the order of `par_for`/`par_for_mut` bodies; the interleaving of effects across threads (`spawn` and `thread.join` work, lock acquisition order, atomic ops). Targets, build modes, CPU and GPU agree modulo NaN sign and payload.

## 4. SIMD

**Status.** Vector machine code: x86-64 (`x86_64-linux`: up to 128 bits, SSE4.2; `-v3`: 256, AVX2; `-v4`: 512, AVX-512), no f16/bf16 lanes; `wasm32`, `wasm32+simd128`: f16/bf16 lanes only move, select, and convert between float lane types (scalar `f16`/`bf16` values are refused at `build`). `aarch64-linux`: up to 128 bits, NEON, no f16/bf16 arithmetic; `+sve`, `+sve2`: `check` only (`build`, `run`: exit 2). `f16`/`bf16` literals are check-only (refused at `build` with exit 2 on all targets). Planned (not enforced): E0700/E0701 on `gpu-sm86`. Reserved: `TxN.load_first_fault` (E0208). E0601-E0604, E0607, E0704 are checked in part.

**Types.** `TxN`: T ∈ `i8..i64 u8..u64 f32 f64 f16 bf16`, N a power of two from 2 to 64. Total width ≤ 512 bits on CPU targets (above 512 bits, or above 128 on `gpu-sm86`: E0702). Vectors wider than the target register (128 bits on v2/NEON/SVE, 256 on v3, 512 on v4) are split into register-sized parts (cross-lane ops and boundary conversions cost more; contracts/simd-ops.md). Masks `maskWxN` are typed by lane **width** and count: `i32x8`, `u32x8` and `f32x8` compares all give `mask32x8`. `vec<T, N>` / `mask<W, N>` are E0609: write `f32x8` (a generic lane type is planned); lane counts and mask widths are literals, never a const param.

**Strictness.**
- Only identical vector types combine (E0603). Scalar with vector = E0602: write `f32x4.splat(1.0)`.
- Int vectors: plain `+ - *` = E0604. Use `+%`, `+|`, or `a.checked_add(b) -> Option`.
- Floats: plain `+ - * /`. `+%` on float = E0206.
- Wrong mask width or count = E0605: use `m.rewiden::<64>()`.
- Int vector division: `a.div_const(k)` or `a.div_lanes(b)`. `k` is a nonzero const-expr of the lane type, as the literal of `v << 3` (`a.div_const(-3)`; run-time or 0: E0607); both truncate like `/`, and `MIN / -1` traps `Overflow`.

**Ops** (method form unless shown):
- arithmetic: `sqrt abs copysign(s) floor ceil round trunc fma(b, c) min max min_num max_num min_x86 max_x86` (floats; `round` ties to even), `div_lanes(b) div_const(k)` (ints), `mul_hi(b)` (ints: high half of the double-width product, signed iff the lanes are), `abs_wrap` (signed ints), `min max` (both)
  - `min`/`max` propagate NaN. `min_num`/`max_num` treat any NaN (quiet or signaling) as missing; two NaNs give a quiet NaN. `min_x86`/`max_x86` use x86 semantics (`a < b ? a : b`, `a > b ? a : b`); a NaN result has unspecified quiet bit and payload.
- bitwise: `& | ^ ~ andnot(b)` (`a & ~b`), shifts `<< >> <<% >>%` by a vector or a literal (`v << 3`: a lane value)
- lane counting: `popcount clz`; bits: `rotl(n) rotr(n)` (per-lane counts mod the width), `bswap reverse_bits` (ints)
- compare `a < b` → mask. Masks: `& | ^ ~`, `m.select(a, b)` (a where set), `m.to_bits()` → smallest uint, `m.to_vec::<i32>()`, `m.rewiden::<16>()`; constructors `maskWxN.first_n(k)`, `maskWxN.all()`, `maskWxN.none()`. A mask lane is all zeros or all ones; one read from memory (`*p`, `p.read()`, in a loaded aggregate) is set iff any of its bits is
- reductions (fixed tree): `reduce_add` (floats), `reduce_add_wrap` (ints), `reduce_min reduce_max reduce_and reduce_or`, `reduce_add_ordered(init)` (floats; sequential, init + v[0] + ..)
- `scan_add` (floats), `scan_add_wrap` (ints)
- shape: `TxN.splat(x)`, `TxN.of(a, ..)` (N lanes; literals are data), `TxN.iota()`, `v.bitcast::<UxM>()`, `v.split()`, `TxN.join(a, b)`, `a.{zip_lo,zip_hi,unzip_even,unzip_odd}(b)` (whole vector; `zip_lo` class M, `unzip_even` class M <128b), `widen_{lo,hi}`, `mul_wide_{lo,hi}(b)` / `add_pairs()` (8/16/32b int, N≥4: exact widening), `dot_pairs_wrap(b)` (`i16xN`, N≥4 → `i32x(N/2)`), `narrow_{wrap,sat}(w)`, `narrow_sat_unsigned(w)` (signed→unsigned), `permute::<[i0, ..]>()`, `tbl.lookup(idx)` (oob → 0), `tbl.lookup16(idx)` (bytes, `pshufb` per 16B block), `v.extract::<K>()` (K uint lit), `compress(m) expand(m)`
- convert: `v as f64x4` (exact), `v as~ f32x4` (rounding), `v as| i32x4`, `v as? i32x4`
- memory: `TxN.load(s, i)`, `v.store(s, i)` (trap if `i+N > len`), `TxN.load_masked(s, i, m)`, `v.store_masked(s, i, m)`, `TxN.gather(s, idx)`, `v.scatter(s, idx)` (`idx`: unsigned lanes of any width, same lane count, zero-extended to `usize`: `u32x4` for `f64x4`; sizeless `Txn` takes `uWxn` of its own width; else E0201; bounds-checked; duplicate index → highest lane wins). `unsafe` `TxN.load_ptr(p: *const T)`, `v.store_ptr(p: *mut T)`: unchecked, `p` aligned to T. Masked forms touch active lanes only: inactive lanes read 0 and are never written or bounds-checked; an out-of-range active lane traps before any lane is written
- aligned: `TxN.load_aligned(s, i)`, `v.store_aligned(s, i)` need `s: &[T align A]`, A a power of two in [vector bytes, 2^20] (E0606), and trap unless `i % N == 0`. Get one with `s.align_to::<32>() -> Option<&[T align 32]>` (`Some` iff the address is 32-aligned); it coerces to `&[T]`.
- memory hints (no effect on results, safe unless noted): `s.prefetch_{read,write}_{l1,l2,l3,nta}(i)` on a slice (never faults, no check, any `i`) or raw pointer; streaming stores `v.store_stream(s, i)` (`s: &mut [T align A]`, traps like `store_aligned`), scalar `x.store_stream(s, i)`, unsafe `p.write_stream(v)`, fenced by the compiler (contracts/simd-ops.md; unsafe `fence_stream()` fences earlier).

**Chunk loops** (annotation written as a vector or a ref to one, never a generic `T`). A tail clause is required (E0601), except over an array whose length is a multiple of N; no other loop has one. Syntax (`..` elided; examples in §5):
```text
for v: f32x8 in xs { .. } tail masked (v, m) { .. }   // inactive lanes read 0; &mut binding writes active lanes only
for v: u8x16 in xs { .. } tail scalar (x) { .. }      // remaining elements one by one
for v: f32x4 in xs { .. } tail exact;                 // traps if len % N != 0
for v: &mut f32x4 in xs { *v = *v * k; } tail ..      // in-place
```
The tail runs after the full chunks and only when elements remain (`masked`: once, `scalar`: per element). `break`/`continue` inside a tail belong to the enclosing loop. A `&mut` binding is written back wherever its block is left. A `&`/`&mut` binding borrows a block-local copy of the chunk (E0512/E0501 if it leaves).

**`for` sources**, read once at the head and held to the end, tail too (a reference keeps its referent borrowed even if the body reassigns it): a range, a reference (`&a`, `&mut a`, a `&[T]` value, `&v` of a `Vec`: binds `&T` / `&mut T`), an iterator (moved in and dropped after the loop; `&mut it` advances `it`; `&it` is E0219), or an array value (a temporary: each element is its iteration's, the ones not reached are dropped when the loop is left); nothing else (a reference to a reference, a scalar: E0219); an array or `[T]` place (`arr`, `*r`, `ps.x`) is E0219: write `for x in &arr` (binds `&T`) or `&mut arr` (binds `&mut T`). A `&mut` chunk binding needs a `&mut` source (E0503; E0219 over a temporary). Places: contracts/lang-details.md.

**Hot loops over one field**: store records as columns, `import std.soa;` → `soa.Soa::<P>.new()`, P a `Flat` struct (else E0910 / E1407). Methods as on `vec.Vec` plus `get(i) -> P` (P: Copy), `set(i, p)` (list: std/README.md). Each field of P is a column of the same name: `ps.x` is a `[F]` place of `len` values (`ps.x[i]`, `ps.x.len()`, `&mut ps.x`, `for v: f32x8 in &ps.x { .. } tail ..`). Columns borrow disjointly like fields (`&mut ps.x` with `&ps.y`); `push`, `clear` conflict with a live column borrow. A private field gives a column private to P's module (E0106); a name P lacks is E0208. A `struct` is the logical record; the collection picks the layout: `vec.Vec<P>` rows, `soa.Soa<P>` columns, a struct-typed field of P one column (a hot/cold split). Records refer to each other by typed index `idx.Id<P>` (a `u32`; Flat only if P is: std/README.md), not by pointer. `Soa<P>` is not Flat; Send / Sync when P is.

**Features.** Form: `fn f(..) -> R needs(avx2, fma) { }`. Each target owns its feature names; a fn needing another target's is not built. A callee's needs ⊆ the caller's ∪ the baseline (E0704). A closure has its fn's needs; generic instances inherit no feature from split vectors ≤ 512 bits (contracts/lang-details.md). A vector in a signature with explicit `needs` (fn, fn type, closure) needs features or baseline covering its width where arch features widen registers (x86-64: E0703). `main`, `test fn`s, extern exports, trait methods: no `needs` (E0709; entry points: contracts/lang-details.md).
- x86-64: `sse42 ⊂ avx ⊂ avx2`, `fma bmi2 f16c`, `avx512f ⊂ avx512bw/vl/dq/cd`, extras `avx512vbmi/vbmi2/vpopcntdq/bitalg/fp16/bf16`, `pclmul` (in no group); `v3` = avx2+fma+bmi2+f16c and `v4` = v3+avx512f/bw/vl/dq/cd (the `-v3` / `-v4` baselines) name their features in `needs` and arms, not in `--features` or `STAVE_CPU`.
- AArch64: `neon` (baseline), `fp16 dotprod bf16 pmull`, `sve ⊂ sve2` (SVE instructions for `TxN`; no scalable types).

**Dispatch** (runtime CPU pick, arms tried top-down, `_` required last; full example in §5):
```text
dispatch fn sum(xs: &[f32]) -> f32 { v4 => sum_v4, avx2 => sum_v3, sve => sum_sve, _ => sum_base, }
```
- An arm may name several features: `avx2 + fma => sum_fma,`. The dispatch fn may have its own `needs(..)`. An arm whose features (implied ones counted) include an earlier arm's is never picked (E0718): `avx2 => a, avx512f => b`.
- Each arm target is a fn with a body (not a `dispatch`, a fn that cannot be a fn value, or a fn the compiler knows by path) of the dispatch's signature, `unsafe` included (an `unsafe("..") dispatch fn` has `unsafe` arms), needs = dispatch needs + the arm's features (else E0705). The `_` target needs ⊆ dispatch needs ∪ the target baseline (E0706).
- CPU features are read once at start; an arm the `--target` baseline (plus the dispatch's needs) covers ends the chain at compile time. At run time `STAVE_CPU=-avx2,-fma` hides features above the baseline; `STAVE_DISPATCH_TRACE=1` traces picks to stderr (contracts/intrinsics.md).
- Arms of another arch are dropped. A `cuda` arm picks a GPU path when a usable NVIDIA device exists (§7).

**Lowering gates.** Some ops are unavailable (class U) for some features (`fma` on v2 or with `needs(avx2)` alone, scatter below v4; all: `stave lowering`, contracts/simd-ops.md). Using one is E0700, unless inside `emulate { }` (scalar loop, the only opt-in; in the build summary). `strict { }` also rejects multi-instruction, unlisted, and split-vector ops (E0701). Both blocks are lexical (a closure inside counts) and check the fn's `needs` plus the target baseline; `gpu-sm86` is not gated (E0702 only, at 128 bits).

**Float semantics.** IEEE, round-nearest-even, no FTZ, no auto-FMA. NaN results are quiet (sign and payload unspecified, §3). A float cast to its own type is a bit copy (a signaling NaN stays signaling). Lane op = scalar op per lane.
- Scalar `f32` / `f64` built-in methods (no import; not on `f16` / `bf16` or gated by `emulate` / `strict`): `abs sqrt floor ceil round trunc copysign(s) fma(b, c) min(b) max(b) min_num(b) max_num(b) clamp(lo, hi) is_nan is_finite`, with the same IEEE/NaN semantics as lane ops (`round` ties to even; `min`/`max` propagate NaN with `-0.0 < +0.0`; `min_num`/`max_num` prefer numbers over quiet or signaling NaN; `clamp(lo, hi)` traps `Assert` unless `lo <= hi`, else evaluates as `x.max(lo).min(hi)`; `fma` uses native FMA when `+fma` is active and software FMA otherwise).
- Float sums follow the logical-lane rule: with L logical lanes (a power of two), element i adds into lane i % L, each lane in index order from `-0.0`, then the L lanes reduce by the `reduce_add` tree; the bits depend only on L and the input, never on the vector width or a thread split along the tree (contracts/simd-ops.md Semantics). Pad a tail with `-0.0`, never `0.0` (inactive lanes of a masked load read `0.0`: select `-0.0` into them). Std `sum` and `dot` (each product rounded, never fused) fix L = 32 (f32) / 16 (f64) on every target, dispatch arm, and the GPU, and go two-level past 4096 elements (blocks, then a block tree). An empty sum is `-0.0`; a NaN result has the same class everywhere (§3).

## 5. Examples

Every code block tagged `stave` is a complete source file: it passes `stave check`; blocks with `main` also run. SIMD blocks are check-only.

```stave
import std.io;

enum Shape { Circle(f64), Rect { w: f64, h: f64 } }

trait Area { fn area(self) -> f64; }

impl Area for Shape {
    fn area(self) -> f64 {                  // by value: consumes the shape
        return match self {
            Shape.Circle(r) => 3.14159 * r * r,
            Shape.Rect.{ w, h } => w * h,
        };
    }
}

struct Counter { pub n: u32 }

impl Counter {
    pub fn bump(&mut self) { self.n = self.n +| 1; }
}

enum ParseErr { Empty, Bad(u8) }

fn digit(c: u8) -> Result<u32, ParseErr> {
    if c < 48 || c > 57 { return Result.Err(ParseErr.Bad(c)); }
    return Result.Ok((c - 48) as u32);
}

fn parse(s: &[u8]) -> Result<u32, ParseErr> {
    if s.len() == 0 { return Result.Err(ParseErr.Empty); }
    let mut acc: u32 = 0;
    for i in 0..s.len() {
        acc = acc * 10 + digit(s[i])?;
    }
    return Result.Ok(acc);
}

fn report(s: &[u8]) -> i32 {
    match parse(s) {
        Result.Ok(v) => { io.print(f"v = {v}\n"); }
        Result.Err(_) => { return 1; }
    }
    return 0;
}

fn main() -> i32 {
    let s = Shape.Rect.{ w: 2.0, h: 3.0 };
    let a = s.area();
    io.print(f"area = {a}\n");
    let mut c = Counter.{ n: 0 };
    c.bump();
    let big: i64 = 300;
    let b: u8 = big as| u8;                 // 255
    let t: Option<u8> = big as? u8;         // Option.None
    return 0;
}
```

```stave
// views: borrowed data without lifetimes
view struct Lexer { src: &str, pos: usize }

fn lexer(src: &str) -> Lexer from src { return Lexer.{ src: src, pos: 0 }; }

fn first<T>(xs: &[T]) -> Option<&T> from xs {
    return if xs.len() == 0 then Option.None else Option.Some(&xs[0]);
}

unsafe("p is valid for reads") fn read_raw(p: *const u8) -> u8 {
    return unsafe("the caller guarantees p is valid") *p;
}
```

```stave
// globals, never, Drop
import std.atomic;
import std.io;
import std.mem;

static LIMIT: u32 = 100;
static CALLS: atomic.U64 = atomic.U64.new(0);

fn count() -> u64 {
    return CALLS.fetch_add(1) + 1;      // fetch_add returns the previous value
}

fn halt() -> never {
    loop { }
}

fn checked(x: u32) -> u32 {
    if x <= LIMIT { return x; }
    halt();
}

struct Guard { pub id: u32 }

impl Drop for Guard {
    fn drop(&mut self) { io.print(f"drop {self.id}\n"); }
}

fn guards() {
    let a = Guard.{ id: 1 };
    let b = Guard.{ id: 2 };
    mem.drop(a);                        // "drop 1" now
}                                       // "drop 2" at scope end
```

```stave
// portable 128-bit kernels: no needs, run on every target
fn sum_base(xs: &[f32]) -> f32 {            // L = 8 in two f32x4: the bits of sum_v3
    let z = f32x4.splat(-0.0);
    let mut a = z;
    let mut b = z;
    let mut i: usize = 0;
    while i + 8 <= xs.len() {
        a = a + f32x4.load(xs, i);
        b = b + f32x4.load(xs, i + 4);
        i = i + 8;
    }
    let r = xs.len() - i;
    let ma = mask32x4.first_n((r < 4).select(r, 4));
    let mb = mask32x4.first_n(r -| 4);
    a = a + ma.select(f32x4.load_masked(xs, i, ma), z);
    b = b + mb.select(f32x4.load_masked(xs, i + 4, mb), z);
    return (a + b).reduce_add();
}

fn count_eq(xs: &[u8], b: u8) -> usize {
    let mut n: usize = 0;
    let key = u8x16.splat(b);
    for v: u8x16 in xs {
        n = n + ((v == key).to_bits().popcount() as usize);
    } tail scalar (x) {
        if x == b { n = n + 1; }
    }
    return n;
}

fn add_wrap(a: &mut [i32], k: i32) {
    let kk = i32x4.splat(k);
    for v: &mut i32x4 in a {
        *v = *v +% kk;
    } tail masked (v, m) {
        *v = *v +% kk;
    }
}

// x86 256-bit variant + dispatch
fn sum_v3(xs: &[f32]) -> f32 needs(avx2) {
    let z = f32x8.splat(-0.0);
    let mut acc = z;
    for v: f32x8 in xs { acc = acc + v; } tail masked (v, m) { acc = acc + m.select(v, z); }
    return acc.reduce_add();
}

dispatch fn sum(xs: &[f32]) -> f32 { avx2 => sum_v3, _ => sum_base, }
```

```stave
// threads: closures passed as fn values
import std.thread;

fn total(xs: &[u64]) -> u64 {
    let mut s: u64 = 0;
    for i in 0..xs.len() { s = s + xs[i]; }
    return s;
}

fn sum_halves(a: &[u64], b: &[u64]) -> u64 {
    let (x, y) = thread.join(fn() -> u64 { return total(a); }, fn() -> u64 { return total(b); });
    return x + y;
}

fn double_all(xs: &mut [u64]) {
    thread.par_for_mut(xs, fn(i: usize, x: &mut u64) { *x = *x * 2; });   // each element borrowed by one call
}
```

## 6. Tooling

- Package: `stave.toml` (`name` required, `kind = "bin" | "lib"`, `version`, path-only `[dependencies]`, per-target `[target.<name>.dependencies]` merged over them, no `cfg`; contracts/cli.md) plus `src/main.stv` or `src/lib.stv`. Bad manifest, or a package or dependency named like a built-in package (`std`), = E1002.
- `stave check` (fast, no codegen), `stave build [--release] [--target x86_64-linux-v3|wasm32+simd128|aarch64-none] [--no-fp]`, `stave run`, `stave test [--filter S [--exact]] [--runner CMD] [--input N]`, `stave effects`, `stave fmt [--check]` (the one layout), `stave explain E0601`, `stave fix [--dry-run]` (applies `exact` fixes, re-checks). Bare-metal `aarch64-none`, `--no-fp`, and `[target.aarch64-none]` options: contracts/bare-metal.md. Planned commands: contracts/cli.md.
- `--diagnostics json` emits one JSON diagnostic per line, each with a fix, its `applicability` (`exact`, `maybe`, `placeholder`), and, when stated, `preserves` (the runs it keeps: `all`, `non-trapping`, `none`). `stave check --suggest[=SEL]` adds suggestions (severity `suggestion`, E15xx): edits a proved fact allows (contracts/suggestions.md); `stave fix --suggest` applies the exact ones. Exit codes: 0 ok, 1 diagnostics, 2 usage or a refused construct, 3 compiler bug.
- The default target is the baseline (v2 / neon), never auto-upgraded.
- No warnings in v1 for unused imports, variables, `mut`, or private fns. Lint: E1411 (§2 `rec`). An `unsafe(..)` that holds no unsafe operation: warning E0816.

## 7. GPU

NVIDIA GPUs through PTX (sm_86) from x86-64 hosts. No new syntax beyond `kernel fn`; the rest is calls on `std.gpu` (`import std.gpu;`). Rules: contracts/gpu-lang.md, gpu-ops.md; codes E11xx: contracts/gpu-diagnostics.md.

Kernels (device side):
- `kernel fn k(t: gpu.Thread1, ..)` runs once per thread. First param: the thread witness `gpu.Thread1` or `gpu.Thread2` (missing: E1108). Others: `gpu.In<T>` (read: `x[i]`, `x.len()`), `gpu.Out<T>` (write), `gpu.AtomicOut<T>` (`atomic_add/min/max(i, v)`), or a `Flat` value (E1407). Returns `()`; no generics, `needs` (E1108).
- The witness is a compiler-made view, never copied, stored, returned, or captured (E1107): pass `&t`. `t.global()` (`usize`; `Thread2`: `(gx, gy)`), `t.local()`, `t.block()`.
- Kernel subset, on every target: a kernel and every fn it reaches have no heap, I/O, threads, `extern`, `dispatch`, f-strings (E1101, chain shown), recursion, or fn-value calls (E1102). Such fns stay callable on the CPU.
- Writes: `gpu.Out` only through `y.at(t) -> Option<&mut T>` (consumes `t`; one element per thread; `None` past the end) or atomics (else E1103). Memory spaces are distinct types (E1106).
- Collectives (`gpu.block_reduce_add(&t, v)`, `block_scan_add`, `warp_reduce_add`, `warp_shuffle`, `warp_ballot`, `tile_load`) run in block-uniform control flow: no branch, loop, `return`, or `break` on a value from `t.global()`, `t.local()`, a load, or a lane around them (E1105). A `gpu.Tile` dies at the next collective (E1111). Float reductions have a fixed order: the same bits every run.
- `gpu.WarpMask` (from `warp_ballot`): 32 lane bits, `& | ^ ~`, `all() none() to_bits() select(&t, a, b)`; not a SIMD mask.
- `unsafe("..")` only: `gpu.Shared`, `gpu.barrier()`, `x.get_unchecked(i)`, `gpu.shfl_sync(mask, ..)`.
- Semantics as on the CPU: IEEE, nearest-even, no FTZ, no auto-FMA, ints trap alike; approximations only as `gpu.fast_exp` etc. A failed check stops its thread, not the device: `wait` returns `gpu.Error.KernelError` (kernel, site, kind, lowest failing block and thread).

Host side:
- `gpu.Device.open(0)`, `dev.stream()`, `dev.alloc::<T>(n)` (zeroed), `dev.alloc_copy(&xs)` give a `gpu.Buf<T: Flat>`; `buf.to_host(&mut xs)`. All return `Result<_, gpu.Error>`; with no usable device: `NoDriver`, `NoDevice`, ...
- `k.launch(&s, grid, args..)`: the kernel's params minus the witness, `In` as `&gpu.Buf`, `Out`/`AtomicOut` as `&mut gpu.Buf`. It returns a `gpu.Launch` that borrows those buffers (a conflicting use: E0501) and must end by `l.wait()` (E1104). Grid limits: `Err` before launch; constant ones E1109.
- A `cuda` dispatch arm is picked when the lazy, cached probe finds a usable device. `needs(cuda)` code is reached only through such an arm (E0704; `main`: E0709).
- Build: PTX text in the executable, compiled by the driver at first load (cached per machine); building needs no GPU or CUDA tool. A program that reaches `std.gpu` or a `cuda` arm is a dynamic ELF (`libc.so.6` only; `libcuda.so.1` opened at run time); others stay static.

```text
kernel fn saxpy(t: gpu.Thread1, a: f32, x: gpu.In<f32>, y: gpu.Out<f32>) {
    let i = t.global();
    match y.at(t) {
        Option.Some(yi) => { *yi = a * x[i] + *yi; }
        Option.None => {}
    }
}

fn run_gpu(hx: &[f32], hy: &mut [f32]) -> Result<(), gpu.Error> needs(cuda) {
    let dev = gpu.Device.open(0)?;
    let s = dev.stream()?;
    let dx = dev.alloc_copy(hx)?;
    let mut dy = dev.alloc_copy(hy)?;
    saxpy.launch(&s, gpu.Grid1.cover(hx.len(), 256), 2.0, &dx, &mut dy)?.wait()?;
    return dy.to_host(hy);
}

fn run_cpu(hx: &[f32], hy: &mut [f32]) -> Result<(), gpu.Error> {
    for i in 0..hx.len() { hy[i] = 2.0 * hx[i] + hy[i]; }
    return Result.Ok(());
}

dispatch fn run(hx: &[f32], hy: &mut [f32]) -> Result<(), gpu.Error> { cuda => run_gpu, _ => run_cpu, }
```

Whole programs: `--target gpu-sm86` runs the program on the GPU (outside kernels: heap, recursion, fn values, I/O). `extern "C"` is not allowed (E1201). Panics exit 101, as on the CPU; 125 = the program cannot start. Recursion and fn-value calls in `par_for` bodies are slow there (lint warning): prefer loops and `match`.

## 8. Not yet specified: don't guess, check `std/` or ask

Every std module and signature: std/README.md; items are module-qualified (`import std.sync;` → `sync.Mutex`). Stdlib API beyond `io.print`, `vec.Vec` (`push`, `get_ref`, `zeroed(n)` for `T: mem.Zeroable`: ints, floats, bool, char, arrays and tuples of these, or an `unsafe(..) impl`), `String.as_str`, `.len()`, `.unwrap()`, `.expect(msg)`, `Result.unwrap_err()` / `expect_err(msg)`, `mul_wide`, `mul_hi`, `std.thread` (§3), `std.debug.assert`, `std.debug.err_trace() -> ErrTrace` (`origin() -> Option<Site>`, `len`, `skipped`, `via(i) -> Site`, `Display`; `Site`: `file line col func`), `Result.map_err`, `std.mem` (`drop forget replace swap`), `std.soa` (§4); `std.atomic` (`U32 U64 Usize Bool`: `new load store swap fetch_add compare_exchange`, sequentially consistent; `Bool` has no `fetch_add`), `std.sync` (`Mutex<T, R>`: `new lock try_lock with_lock(f)`; a guard `g = m.lock()` is no reference (`*g` = E0206): read `*g.get()`, write `let r = g.get_mut(); *r = v;`; `lock_pair`; `Once<T, R>`: `new`, `get_or_init(f: fn() -> T) -> &T`, `f` runs once), `std.cpu` (`features() -> u64`, test with a mask: `cpu.features() & cpu.AVX2 != 0`; one `u64` mask per §4 feature name, upper case); `std.arena` (`Arena.new(bytes)`, fixed capacity, Copy values: `alloc(&self, v) -> &mut T from self`, `try_alloc`, `alloc_slice(&self, n, v) -> &mut [T] from self`, `try_alloc_slice`, `alloc_copy(&self, xs) -> &mut [T] from self`, `try_alloc_copy`, `reset(&mut self)`); `std.idx` (`Id<T>`; planned: `IdVec`). Full trait/impl conformance rules (signature matching, missing or extra methods). How static C libraries and C objects are linked. Closure copy or move captures (none in v1: closures capture by reference only, no copy-capture syntax). Enum↔int casts and explicit discriminants. Format specs.
