# Contract: `stave` command line (stage0)

One binary named `stave`. Every subcommand exits with **0** on success, **1** on a user error (the
program has diagnostics), **2** on a usage error (bad flags), and **3** on an internal compiler
error. An exit code of 3 is always a bug. Environment errors that are diagnostics,
such as E1302 (`--compiler gpu` with no usable GPU), exit 1. These codes are the compiler's own; a
built program's exit codes are in LANG.md §3 (101 on a panic).

| Command | Purpose |
|---|---|
| `stave build [PKG_DIR] [--release] [--target T] [--features F,...] [-o OUT]` | Build an executable or static library |
| `stave run [PKG_DIR [ARGS...]] [--release] [--target T] [-- ARGS...]` | Build, then exec. `--target` only the host's targets (the triples of the host's arch, at any level the host CPU supports) or `gpu-sm86`; otherwise E1001 |
| `stave run --interp [PKG_DIR [ARGS...]] [--release] [--target T] [--diagnostics human\|json] [-- ARGS...]` | Run in the reference interpreter with memory checks and borrow tracking, which report undefined behaviour of `unsafe` code that they see. Any CPU target, on any host |
| `stave check [PKG_DIR]` | Parse, resolve, type check, borrow check, and check deny clauses (`without(..)`). No codegen |
| `stave test [PKG_DIR] [--release] [--target T] [--filter S [--exact]] [--runner CMD] [--input N] [--timeout S]` | Build and run `test fn`s and the conformance files. `--filter S` selects those whose name contains `S`; with `--exact`, the one named `S` (`main.sums`; `--exact` without `--filter`: exit 2). `--input N` runs only input N of the selected `test fn`: a selection of no `test fn`, of several, or of one without parameters is exit 2, and so is a PKG_DIR without `stave.toml`. `--runner` wraps execution (e.g. `sde64 -icx --`, `qemu-aarch64 -cpu max,...`). `--timeout S` limits the run time of each test process (default 60 s). A target the host cannot run without a runner is E1001: reported as not run, never as passed |
| `stave unsafe-report [PKG_DIR] [--json]` | List the unsafe inventory |
| `stave effects [PKG_DIR] [--json]` | List the effect set of each fn of the program's own packages |
| `stave loops [PKG_DIR] [--json] [--all]` | List the loops of the root package with their form and class |
| `stave dup [PKG_DIR] [--target T] [--all] [--min-size N] [--json \| --baseline FILE \| --write-baseline FILE]` | List the classes of fns with the same code and the re-declared consts; with `--baseline`, fail on a new class |
| `stave caps-report [PKG_DIR] [--json]` | Planned: per package, the OS capability classes its code can reach |
| `stave bounds-report [PKG_DIR] [--target T] [--json]` | Planned: every bounds check kept in release code, with the reason |
| `stave branch-report [PKG_DIR] [--target T] [--json]` | Planned: branches in loops whose condition depends on loaded data, with a suggested fix |
| `stave fix [PKG_DIR] [--dry-run] [--target T] [--diagnostics human\|json]` | Apply the `exact` fixes of the diagnostics, re-check, repeat |
| `stave fmt [PKG_DIR \| FILE...] [--check]` | Rewrite sources in the one canonical layout |
| `stave ir check\|fmt\|opt\|run\|build FILE ...`, `stave ir emit [PKG_DIR] ...` | Load, check, reprint, optimize, interpret, or build IR text ([checked-ir.md](checked-ir.md)); print a program's IR text with its stack section |
| `stave grammar [--format ebnf\|lark\|gbnf]` | Planned: print the grammar for constrained decoding |
| `stave lowering --target T [--op OP]` | Print the lowering-class table |
| `stave explain EXXXX [--json]` | Print the registry entry of a diagnostic code: its rule, holes, and the templates of each case (registry: `diagnostic-codes.md` ∪ `gpu-diagnostics.md` ∪ `gpu-program-diagnostics.md`) |
| `stave build --watch` | Resident incremental mode (build-time targets are measured warm) |
| `stave daemon status\|stop\|evict [PKG_DIR]` | Show or stop the resident stage1 daemon, or drop its sessions for one package root ([resident-protocol.md](resident-protocol.md) `Evict`). With no daemon running, `status` and `stop` print `daemon: not running` and exit 0 |

Outputs and statuses of the code-generating commands:

- `stave build`: the static executable (ELF `ET_EXEC`, no `PT_INTERP`/`PT_DYNAMIC`) goes to `-o OUT`,
  default `./<package name>` (a single `.stv` file: `./<file stem>`). The default name must be one
  plain path component: a package `name` that is empty, `.` or `..`, contains `/`, `\`, or NUL,
  or starts with `-` is E1002 `bad-name` (exit 1, in every command, `stave check` included); such a
  file stem is refused (exit 2, nothing written) unless `-o` is given. Nothing is written when the
  build has error diagnostics (exit 1); a program without `fn main` is E0108 (exit 1). A valid
  program the compiler cannot build yet (a construct its back end does not support, `kind = "lib"`
  until the static-library output exists) exits 2 with the reason, like any unimplemented command.
- `stave run`: builds the executable in memory and writes no file (`stave build -o OUT` is the
  way to get one). The program is named as the `stave build` default (refused the same way), runs
  with `ARGS` and the inherited stdio, and `stave run` exits with the program's status (`128 + n`
  when killed by signal `n`). A target the host cannot run is E1001 (exit 1) before anything is
  built. `ARGS` are the words after `PKG_DIR` that are not flags, then everything after `--` (an
  argument starting with `-` must come after `--`).
- `stave run --interp`: checks and lowers the program (always stage0, no code generation, no file
  written), then runs its `main` in the stave-ir reference interpreter ("Interpreter" below) with
  the checking mode and borrow tracking both on, whatever `STAVE_INTERP_CHECK` says. `ARGS` as
  for `stave run`. `--target` takes every CPU target on every host; `gpu-sm86` is E1001 (exit 1).
  `--release` lowers what a release build lowers; no release pass runs. Besides `--interp` it
  takes `--release`, `--target`, and `--diagnostics`: any other flag is a usage error (exit 2).
  Diagnostics and their exit codes are those of `stave build` (a program without `fn main` is
  E0108); `kind = "lib"` is exit 2. No summary, `stack:`, or `emulated:` line is printed. A
  program that ends exits with its status (101 on a panic). A run that ends in a report of either
  mode, that does what the interpreter cannot run (an `extern "C"` call), or that exceeds
  20,000,000,000 interpreted instructions prints `stave: interp: ...` as the last text on stderr
  (plain text in either `--diagnostics` format) and exits 1. The program's output is buffered:
  it is written when the run ends, stdout, then stderr, then the report. A run without a report
  says nothing about other inputs or interleavings, nor about the undefined behaviour no mode
  finds ([known-limits.md](known-limits.md) section 2).
- Scripts: `PKG_DIR` may be one `.stv` file, a program without a manifest, in every command. Its
  first line may be a shebang line (LANG.md §2), so an executable file starting with
  `#!/usr/bin/env -S stave run` runs directly: `./hello.stv a b` is `stave run ./hello.stv a b`.
- `stave test [DIR]`: the conformance runner over DIR (contracts/conformance-annotations.md);
  `--target T` applies to tests without a `TARGET` annotation, `--runner CMD` (split at
  whitespace, the binary and its arguments appended) runs every binary. When DIR is a package,
  its `test fn`s run too, each as its own executable from the package directory, passing iff it
  exits 0 within the time limit (below); their summary line is `test fns: P passed, F failed, N
  not run`. A `test fn` with parameters runs over its inputs (below).
  A directory below DIR with its own `stave.toml` is another package (a path dependency): its
  `test fn`s and its directives (a library's `CHECK-ONLY`) belong to `stave test` of that
  package, which also reads them; `stave test DIR` runs and reads only DIR's own.
- **Time limit.** `--timeout S` bounds each test process, of a run test and of a `test fn` alike,
  to S seconds (default 60; 0: no limit). A `test fn` with parameters is one process, so the limit
  covers all its inputs together. A process that has not exited and closed its captured stdout and
  stderr after S seconds is killed (with `--runner`: the runner; processes that one started are
  not), and its test fails: a run test with `timed out: killed after S s` under its `FAILED`
  line, a `test fn` with `TIMEOUT   test T after S s`, counted as failed. Builds are not bounded.
- **Failed `test fn` reports.** `FAILED    test T (exit E)`, then the last 20 lines of its stdout
  (at most 4096 bytes, markers removed), each as `    stdout: <line>`, then its stderr lines,
  indented by four spaces. A `TIMEOUT` report has the same form, with only the end of stderr
  (the same two bounds).
- **Test fn inputs.** A `test fn` with parameters is a harness: one process calls it once per
  input, in input order, and passes iff it exits 0. The runner is the caller: it passes only
  inputs within the ranges below, and the test fn evaluates all its `requires` clauses at entry,
  in order; a false one skips the input (it never panics `Contract`).
  - Parameter types (else E0214): `i8 i16 i32 i64 isize u8 u16 u32 u64 usize bool char f32 f64`,
    `[T; N]`, tuples, and non-view structs of those (nested), and, as a parameter's own type,
    `&[T]` of those (no `align`). Every struct inside, and each of its fields, must be visible from
    the test's module (`pub`, or declared there; else E0214 case `private`, or, for a struct of
    another package, case `field` naming the field that holds it and its type): so no enums,
    refs, views, `vec.Vec`, or `string.String`. A slice needs a length upper bound; a value holds at
    most 4096 scalars (a slice: bound × the element's); the return type is `()`.
  - Domain: one generator per parameter: an int's range starts as its type's, a slice's length
    range as `0..`. Each `requires` clause is split at `&&` (also inside parentheses); a conjunct
    `S op K` or `K op S` (`op` one of `< <= > >= ==`; `S` an int parameter, an int field `p.f.g`
    of a struct parameter (fields only, no index or tuple step), or `p.len()` of a slice
    parameter; `K` an int literal, a negated or parenthesized `K`, or an int `const`) intersects
    `S`'s range with the values satisfying it. Every other conjunct only filters. The domain is
    the product of the generators (finite, so it can be enumerated).
  - Edges. `int_edges(lo, hi)`: of `lo`, `lo+1`, `hi-1`, `hi`, `0`, `1`, `-1`, and for `k` in
    1..=64 `2^k-1`, `2^k`, `2^k+1`, `-2^k-1`, `-2^k`, `-2^k+1`, those in `lo..=hi`, ascending and
    distinct. `bool`: `false true`. `char`: `0 0x7F 0x80 0x7FF 0x800 0xD7FF 0xE000 0xFFFF 0x10000
    0x10FFFF`. `f32` bits: `0x00000000 0x80000000 0x3F800000 0xBF800000 0x00000001 0x00800000
    0x7F7FFFFF 0xFF7FFFFF 0x7F800000 0xFF800000 0x7FC00000` (±0, ±1, least subnormal, least
    normal, ±max, ±inf, NaN); `f64` the same eleven values. The period of a generator: an int's
    edge count, 2, 10, 11, 11; `[T; N]`: T's (1 if N = 0); a tuple or struct: the largest of its
    fields' (1 if none); a slice: the larger of its length range's edge count and T's. Edge `k`
    (cyclic): a scalar's edge `k mod period`; element `j` of an array or slice is T's edge `k + j`;
    field `i` of a tuple or struct its edge `k`; a slice's length is `int_edges(length range)[k
    mod count]`.
  - Positions: the parameters in order, a struct parameter replaced by its fields in order (a
    struct field again by its fields); a struct inside an array, tuple, or slice is not split.
  - Inputs, in order, with `n` the largest period of the positions: the diagonal (`k` = 0 to n-1:
    every position its edge `k`); with two or more positions the anti-diagonal (`k` = 0 to n-1:
    position `i` its edge `k` if `i` is even, else edge `period - 1 - (k mod period)`); then
    256 samples from SplitMix64 with state 0 (`next`: `state += 0x9E3779B97F4A7C15`; `z = state;
    z = (z ^ z >> 30) * 0xBF58476D1CE4E5B9; z = (z ^ z >> 27) * 0x94D049BB133111EB; return
    z ^ z >> 31`, all mod 2^64), parameters in order: an int `lo + next mod (hi - lo + 1)`, `bool`
    `next & 1`, `char` `r = next mod 0x10F800` plus 0x800 if `r >= 0xD800`, `f32` the low 32 bits
    of `next`, `f64` `next`, arrays, tuples, and structs their parts in order, a slice its length (as an int
    of its length range) then its elements. An input equal to an earlier one (floats by bits) is
    dropped. Input `N` is the N-th of this list, from 0; it depends only on the parameter types and
    ranges, never on the target, the build mode, or the run.
  - Markers: the test fn writes `\x01stave-test input\n` to stdout as each input starts and
    `\x01stave-test skip\n` when a clause skips it (`runtime.panic.test_input` / `test_skip`);
    the harness counts them and never shows them.
  - Report lines: `ok        test T: R inputs run, S skipped` (`1 input run`), then `    note:
    ...` when fewer than one input in ten ran; `FAILED    test T (exit E) at input N (K of M
    started)` (or `TIMEOUT   test T after S s at input N (K of M started)`), the stdout and
    stderr lines (above), `    input N: p = <literal>, ...` (Stave literals: suffixed ints
    and floats, a float with no literal as `mem.f32_from_bits(0x..)` / `mem.f64_from_bits(0x..)`,
    `'c'` with `\u{..}` escapes, `[..]`, `(..)`, `&[..]`, `S.{ f: .. }` with `S` as the test's
    module names it: `S` if declared there, else through the import binding its module
    (`geo.Point`), else its full module path, generic arguments as `S::<u32>`), and `    replay: stave test DIR
    --filter T --exact --input N --target TRIPLE` (plus `--release`, `--runner CMD` when given,
    and `--timeout S` when the limit is not the default).
    `FAILED    test T: ...` with no exit status: no input ran (an empty range; `requires` skipped
    all; `--input N` past the last input), or the process exited with status 0 before its last
    input (then the stdout lines follow).
- In-memory execution (`stave run`, `stave test`, on x86-64 and AArch64 Linux): the ELF image is
  held in an anonymous memory file (`memfd_create`, close-on-exec) and a child process starts it
  as `/proc/self/fd/N`; `argv[0]` is the program's name. With `--runner CMD` the child runs
  `CMD /dev/fd/N`, and only that child keeps descriptor `N` across its exec. Stdio, working
  directory, environment, and exit status are those of a run from a file. If the kernel lacks
  `memfd_create` (ENOSYS, no other error) or the system has no `/proc/self/fd`, the programs of
  that `stave` process run from files in a fresh private temporary directory instead, and one
  line on stderr says so.

- `stave unsafe-report [PKG_DIR] [--json]`: checks the program
  through type checking; with error diagnostics they go to stderr (`--json`: as JSON lines),
  nothing to stdout, exit 1. Otherwise stdout lists every site of every package of the program
  (root, dependencies, `std`, `runtime`), one per line, in canonical (file F, offset) order, then
  kind order: `block` (`unsafe("..") { }`), `expr` (`unsafe("..") e`), `fn` (unsafe fn, method, or
  trait method signature; also an `unsafe("..")` export), `trait`, `impl`, `extern` (an
  `unsafe("..") extern "C" { }` import block), `extern-call` (each use of an `extern "C"` import,
  with the innermost enclosing block/expr obligation). Human: `<file>:<line>:<col>: <kind> in <fn>:
  "<obligation>"`; `--json`: one object per line,
  `{"file":"src/main.stv","line":21,"col":17,"fn":"main.read_raw","kind":"expr","obligation":"..."}`.
  `file` is the diagnostics path inside the root package's directory, else
  `<package>/<path in package>` (`runtime/alloc.stv`, never an install path); `line`/`col` (1-based,
  col in bytes) locate the `unsafe` keyword (an `extern-call`: the callee name); `fn` is the
  checked-IR path of the enclosing fn (`trait`/`impl`: the trait's path / the impl's self-type
  head; `extern`: the module's path); strings are JSON-escaped in both forms. The package set follows `--target` selection of
  dependencies (the host baseline: no `--target` flag).

- `stave effects [PKG_DIR] [--json]`: checks the program as `stave check` does (`stave effects`
  runs stage0 whatever `--compiler` says; `stage1 effects` is stage1's own run of it, host
  baseline, [cli-stage1.md](cli-stage1.md)), computing `trap` from the checked IR of every fn (LANG.md §2, deny clause).
  With error diagnostics before the effect pass they go to stderr (`--json`: as JSON lines),
  nothing to stdout, exit 1. Otherwise stdout has one line per fn and closure of the root package
  and its dependencies outside `std` and `runtime` (a generic fn once per instance the program
  makes), in canonical (file F, offset) order, then by name. Human: `<file>:<line>:<col>: <fn>:
  <effects>`, the effects space-separated in the order `alloc trap rec lock unsafe io
  block park`, or `none`; `--json`: one object per line,
  `{"file":"src/main.stv","line":9,"col":4,"fn":"main.add","effects":["trap"]}`. `file`, `line`,
  `col` as in `unsafe-report`, at the fn's name (a closure: its `fn` token); `fn` is the
  checked-IR path, with the type args of an instance (`main.id<u32>`), a closure `<fn>.<k>`.
  Deny-clause violations (E1401, E1403) are printed on stderr after the report, exit 1.

- `stave loops [PKG_DIR] [--json] [--all]`: lists loops; it changes no acceptance and no build.
  Checks the program as `stave check` does (always stage0, host baseline); with error diagnostics
  they go to stderr (`--json`: as JSON lines), nothing to stdout, exit 1. Otherwise stdout has one
  line per loop statement of the root package (`--all`: of every package, dependencies, `std`, and
  `runtime` included), in canonical (file F, offset) order, then a summary line. A generic fn's
  loops are listed once, whatever its instances; a fn the target does not build has none. Human:
  `<file>:<line>:<col> <fn> <form> <class>[ <reason>][ <detail>]`; `--json`: one object per line,
  `{"file":"src/a.stv","line":12,"col":5,"fn":"a.norm","form":"range","class":"ready","reason":"","detail":"","sources":["xs","ys","&mut out"],"folds":["s"]}`.
  `file` as in `unsafe-report`; `line`, `col` locate the `for`, `while`, or `loop` keyword; `fn`
  is the checked-IR path of the enclosing fn (a closure's loops: of the fn that holds it).

  | Field | Values |
  |---|---|
  | `form` | `chunk` (a chunk loop); `range` (a `for` over a range); `element` (over an array or `[T]`); `iter` (over an iterator); `while`; `loop` |
  | `class` | `chunk`; for a `range` loop the lane check's verdict (below): `ready` (it passes), `blocked` (it would pass but for `reason`), `sequential` (not lane-shaped); an `element` loop is `sequential`; `unread`: `while`, `loop`, `iter` (not analysed) |
  | `reason` | `blocked`: `source`, `call`, `match`, `loop`, `return`, `borrow`, `type`, `block`, `index-write`, `not-fold`, `twice`, `read`, `binding`, `neighbor`, `push`; `sequential`: `carried`, `element-type`, `not-indexed`; else empty |
  | `detail` | `blocked call`: the callee's checked-IR path (a built-in method or fn: its name); else empty |
  | `sources` | `ready` and `blocked`: the places of the loop (below), `&mut ` before a written one; else empty |
  | `folds` | `ready` and `blocked`: the fold locals (below), in order of their first fold statement; else empty |

  An array, slice, or column place is a **source** of a `range` loop over `i` when it does not
  change in the loop and every use of it in the body is `place[i]`. The place starts at a local or
  param bound outside the body, a const, or a `static` that is not `mut`, and goes through fields,
  columns, indices with one value through the loop (an int literal, an immutable local bound
  outside the body, such a const or `static`), and `vec.Vec`'s `as_slice()` and `as_mut_slice()`
  (one place: the vector's elements). Any other use of the place, of a part of it, or of
  something that holds it makes it no source: any other method, the whole value, another index
  (two indices are not told apart), an f-string hole whose path starts at the place's first name
  (`{s.n}` for `s.xs`). A use of another field outside f-strings does not. It is written when a
  `place[i]` use assigns the element or a part of it, borrows it `&mut`, or calls a `&mut self`
  method on it. `sources` spells a place as its first use does, a written one as its first writing
  use; the read sources come first, then the written ones, each group in order of first element
  use. A `mut` loop variable gives no source; other uses of `i` change nothing.

  **Lane check** of a `range` loop over `i`. No element of an array or `[T]` read or written at
  exactly `i`: `sequential not-indexed`. Otherwise every `place[i]` of a source stands for its
  element, and the body is checked; of the reasons found, a `sequential` one wins, then the
  first in source order. The loop is `ready` when none is found.
  - Head: the range written `a..b` (else `source`: `a..=b`, a range value).
  - Statements: `let` of a name (`mut` or not) of a lane element type (ints, `isize`, `usize`,
    `f32`, `f64`, `bool`), `if` / `else if` / `else`, a block, `break`, `continue`, assignments
    below. `while`, `loop`, `for`: `loop`; `match`: `match`; `return`: `return`; `unsafe`,
    `strict`, `emulate`, `scope`, `spawn`: `block`.
  - Expressions, each of a lane element type (else `type`; a closure too): literals, body locals,
    `i`, source elements, outer locals, params, and consts (read only), unary `-` `!` `~`, every
    binary operator, casts, value `if`, `c.select(a, b)` on a `bool`, the built-in scalar methods
    `popcount` `clz` `ctz` `mul_hi`, an indexed read of an outer array, `[T]`, or column place
    (through fields and indices, no method) at any `usize` index except `i + c`, `i - c`, `c + i`
    (`c` a literal or an outer name: `neighbor`), and `len()` of such a place. A field read of an
    outer value that is not indexed is `type`; `&`, `&mut`: `borrow`; `?`: `return`; `unsafe(..) e`:
    `block`; a `vec.Vec` `push`: `push`; any other call, method (a vector view outside a source's
    place included), or user index operator: `call`. A source element that is no lane element type,
    or one with a field, index, or method other than a built-in scalar one: `element-type`.
  - Writes: to a source element at `i`, a body local: allowed. Through an index of an outer
    place: `index-write`; to `i`, through a field or `*` of an outer place: `binding`.
  - A `static` read in the body is `type`, also as an index inside a source's place; the root
    of a source's place may be one.
  - An outer local `a` written in an exit block (a block whose last statement is `break;`) takes
    `a = e;` only (else `not-fold`). A block inside an exit block that does not end in `break;`
    itself takes no write of an outer local (`not-fold`). Outside every exit block a write is a fold
    when it has one of the forms `a += e;`, `a = a + e;` (ints, `f32`, `f64`), `a -= e;`,
    `a = a - e;` (floats), `a +%= e;`, `a = a +% e;` (ints), `&=`, `|=`, `^=`, `a = a & e;`,
    `a = a | e;`, `a = a ^ e;` (ints, `bool`), `a = a.min(e);`, `a = a.max(e);` (ints, floats, with
    a built-in scalar `min` / `max`). A second write of a fold's local: `twice`; a fold's local read
    anywhere else in the body: `read`. Any other write is `carried` when the local is read in
    another statement, not counting the conditions of the `if`s on the path to the write, else
    `not-fold` (`m = if x > m then x else m;`, `if x > m { m = x; }`).

  The last line: `loops: <n> chunk, <n> ready, <n> blocked, <n> sequential, <n> unread`; `--json`:
  `{"summary":true,"chunk":1,"ready":5,"blocked":8,"sequential":9,"unread":3}`.

- `stave dup [PKG_DIR] [--target T] [--all] [--min-size N] [--json]`: checks the program as
  `stave check` does (always stage0; `--target` selects the arch packages and the fns built,
  default the host baseline); with error diagnostics they go to stderr (`--json`: as JSON lines),
  nothing to stdout, exit 1. Otherwise it lowers every fn instance of the call graph with a
  checked body at level `lowered` (before the removal of proven checks and any optimization) and
  compares their duplicate forms (`stave_ir::form`): the canonical IR text of the fn with its
  closures, without its own name, instance id, type args, link symbol, and site rows (`!row`, and a
  site row passed as an argument is `site`); the fn itself is `@self`, its closure `k` `@self.k`;
  every other fn is spelled by the first fn of its class of equal code (the least fixpoint: calls
  of fns with the same code are the same code), every type by its module type id. A **class** is
  a set of instances with equal forms from at least two source fns; a generic fn takes part per
  instance, and two generic fns whose instances differ at a type args tuple both are built with
  are never in one class. `self` classes compare methods up to `Self`: the `Self` type of each
  (the receiver, else a return type that is the impl's self type) and each type containing it are
  spelled by their structure with `Self`, a call of a method of the same `Self` type by
  `@Self.<trait path or ->.<name>` and its own type args; such a class needs two `Self` types.
  Not compared: fns whose size (instructions plus blocks, closures included) is below `N` (default
  5), `test fn`s, drop glue, fns the target does not build. A class is listed when a member is
  outside the built-in packages, or with `--all`. Human: per class, by saving (size times members
  minus one) descending, then form (`exact` first), then members: `class <i>: exact|up to Self,
  size <s>, <n> fns, saves <v>`, then one line per source fn sorted by path,
  `  <file>:<line>: <path>` (a generic fn: its instances `<path><args>`, comma-separated), then
  ` (<marks>)` from `pub`, `trait-impl`, `export`, `known` (the last three must exist where they
  are). Then each `const` name, type, and value declared in more than one module (most modules
  first, then name): `const <name>: <type> = <value>: <n> modules` and a line per const; then each
  const that other consts are declared as (`const X: T = m.Y;`, an `as`-family cast allowed),
  most aliases first: `alias of <path>: <n>` and a line per alias; then the summary line
  `dup: <c> classes (<e> exact, <s> up to Self) over <f> fns of size >= <N>; <g> const groups,
  <a> aliases`. `file` and `line` as in `unsafe-report`, at the name. `--json`: one object per
  class (`{"kind":"class","form":"exact","size":13,"saving":13,"members":[{"fn":"util.sum_mix",
  "instances":[],"file":"src/util.stv","line":7,"marks":["pub"]}]}`), const group
  (`{"kind":"const","name":..,"type":..,"value":..,"members":[{"const":..,"file":..,"line":..}]}`),
  and alias group (`{"kind":"alias","of":..,"members":[..]}`), in the human order, no summary.
  The output is the same for every `STAVE_THREADS`.
  - `--write-baseline FILE`: writes the classes to FILE instead, a `#` header line, then one line
    per class, `<form> <path> <path>...` (`exact` or `self`, the source fns' paths sorted), the
    lines sorted: no lines, sizes, or instances, so an edit elsewhere does not change it.
  - `--baseline FILE` (**the `dup-gate` check**): a class passes when one baseline line of its
    form holds all its paths. Each fn of a class that does not pass and is not on that line gets
    one stdout line, `<file>:<line>: new duplicate (<form>, size <s>): `<fn>` is the same code
    [up to `Self`] as `<existing>` (<file>:<line>): call it instead` (a `self` class: `write it
    once, generic over a trait the types implement`), `<existing>` being a member the baseline
    had, a callable one first (`pub`, no other mark); then `dup: <n> new duplicates not in the
    baseline`, exit 1. Baseline lines that share no two fns with a class are allowed (one
    stderr line counts them): removing a class is always allowed, adding one takes
    `--write-baseline` and review. An unreadable or malformed FILE is exit 2.

  The CI step `tools/ci-step/run.sh dup-gate` (part of `check`) runs `stave dup stage1 --all
  --target x86_64-linux --baseline tools/ci-step/dup-baseline.txt` (stage1 with `ir`, `prims`, `std`,
  `runtime`), then the same for `stage1/betool` (with `be`, `obj`, `x64`) and
  `tools/ci-step/dup-baseline-be.txt`; `STAVE_BLESS=1` writes the baselines instead.

- `stave fix [PKG_DIR] [--dry-run]`: runs `stave check` (always stage0), applies every fix whose
  `applicability` is `exact` to the source files of the root package (never `std`, `runtime`, or
  another dependency, inside the root directory or not), in canonical diagnostic order, skipping a
  fix with an edit that overlaps one already applied in the round (sharing a byte, an insertion
  inside a replaced range, or two insertions at one offset); then re-checks and repeats, at most 8
  rounds or until a round applies nothing. Prints one line per applied fix on stdout,
  `<file>:<line>:<col>: <code> fixed` (the diagnostic's location in the round that reported it),
  then the remaining diagnostics on stderr (`--diagnostics` format). Exit 0 if no error remains,
  1 otherwise. The files are written once, after the last round. `--dry-run` writes nothing and
  prints, in place of the `fixed` lines, the edits as a unified diff (`--- a/<file>`,
  `+++ b/<file>`, three context lines); the remaining diagnostics and the exit status are those
  of the run without it.
- `stave explain EXXXX [--json]`: prints the entry of a code from the registry the diagnostics
  are built from ([diagnostics.toml](diagnostics.toml)); it reads no package and needs no library.
  stdout: `<code>: <severity> (<area>)`, `rule: <rule>`, `location: none` for a location-less
  code, one `hole <name>: <kind>` line per hole (a `text-literal` hole: `, one of "a", "b"`),
  then per shape a blank line, `base shape` or `case <name>`, and indented `message:`,
  `label at <role>:`, `fix (<applicability>):`, `edit at <role>:` (the replacement quoted), and
  `help:` lines. In these templates a hole is written `<name>` and braces are literal. A retired
  code prints `<code>: retired` and its rule. `--json`: one object,
  `{"code","retired","rule","severity","area","located","holes":[{"name","kind","choices"}],
  "shapes":[{"case","message","labels":[{"at","text"}],"fix":{"description","applicability",
  "edits":[{"at","replacement"}]},"help"}]}` on one line, templates as the registry writes them
  (`{name}` a hole, `{{` and `}}` literal braces), `fix` and `help` absent for a shape without
  one, and a retired code only `code`, `retired`, `rule`. An unregistered code is exit 2.
- `stave fmt [PKG_DIR | FILE...] [--check]`: rewrites each source file in the canonical
  layout printed by `stave-syntax`'s round-trip printer. There are no options: the rules are the
  module documentation of `crates/stave-syntax/src/print.rs`, fixed by the golden tests in
  `crates/stave-syntax/tests/fmt.rs`. Only whitespace changes: tokens and comments are kept in
  order, so the result parses to the same AST, and formatting it again changes nothing. An
  argument is a file, or a directory standing for every `.stv` file below it (hidden directories
  and symbolic links are skipped); no argument means the current directory. A file with any
  lexical or syntax error is left unchanged and its diagnostics go to stderr (exit 1); the other
  files are still formatted. `--check` writes nothing, prints the path of each file that would
  change on stdout, one per line, and exits 1 if there is one. A path that cannot be read or
  written is exit 2.
- `stave ir VERB FILE`: works on IR text ([checked-ir.md](checked-ir.md), syntax
  [ir-text.ebnf](ir-text.ebnf)). The target, mode, and level come from the file's header, so
  these verbs take no `--target`, `--release`, or `--features`. Every verb first loads FILE
  (checked-ir.md "Loading": lines, structure, verification, at level `lowered` the removal of
  proven checks, at levels `lowered` and `checked` the bounds audit). An error prints
  `FILE:LINE:COL: error: MSG` (lines and structure, at most 100) or `FILE:LINE: verify: MSG`
  (verification, removal, audit) on stderr and exits 1: the text is input, so a rejected file
  is never exit 3. The one exit 3 is a witness the witness checker refuses at level `lowered`
  (a compiler bug). A FILE that cannot be read is exit 2. No verb prints a summary line, a stack
  line, or an `emulated:` line, and every verb runs stage0.
  - `check`: loads, prints nothing, exits 0.
  - `fmt`: prints the canonical text of the loaded module on stdout, at the file's level (a
    file a compiler printed comes back unchanged).
  - `opt`: runs stage0's release passes (opt-passes.md, the base passes: rule P3) on the loaded
    module, then the IR verifier on their output, and prints the module at level `opt` on
    stdout in the file's form. For an emit-form file the stack section printed is that of the
    module the passes read: for `checked` input the file's section unchanged; for `lowered`
    input the file's section plus the `nodes` rows of the unchecked entries (`@<N>.u`) that the
    removal of proven checks adds. The header must say `release` and a level other than `opt`
    (exit 1 otherwise). The full
    pipeline, inlining included, is stage1's `stage1 ir opt` (cli-stage1.md).
  - `run [-- ARGS...]`: runs the loaded module's `main` in the stave-ir interpreter
    ("Interpreter" below) with `ARGS`, writes the program's buffered output, and exits with the
    program's status. A run without a status prints only `stave: interp: ...` and exits 1. A file
    without a `main` line is exit 1. `STAVE_INTERP_CHECK` works as below, except that borrow
    tracking is never on: the text has no borrow side table (`stave run --interp` tracks the
    borrows of a program).
  - `build [-o OUT]`: builds the static executable for the header's target, as `stave build`
    does from the loaded module: a `release` file at level `lowered` or `checked` goes through
    the release passes and their IR verifier; at level `opt` it skips the passes and still runs
    the verifier. The stack table comes from the stack section; without one it is empty (every
    stack gets the `[run] stack` default). Default OUT: `./<file stem>`, refused as for
    `stave build`. A file without a `main` line is exit 1.
- `stave ir emit [PKG_DIR] [--release] [--target T] [-o FILE]`: compiles the
  program as `stave build` does, through the removal of proven checks, and prints its IR text at
  level `checked` in the emit form (the gate form plus the stack-section lines) to FILE, default
  stdout. Diagnostics, their exit codes, and the summary line are those of `stave build`.

Planned commands (exit codes as above):

- `stave grammar [--format ebnf|lark|gbnf]`: prints the grammar generated by
  `tools/ll1gen` from `contracts/grammar.ebnf` (default `ebnf`: the contract text with comments
  removed). `lark` (llguidance, Lark) and `gbnf` (llama.cpp, XGrammar) include the lexical rules,
  whitespace, and `//` comments. The exported grammar accepts every file stage0 parses without a
  syntax error; it may accept more (the three greedy overrides become plain alternatives, keywords
  are not excluded from identifiers in `gbnf`).
- `stave caps-report [PKG_DIR] [--json]`: checks through type checking (errors as for
  `unsafe-report`), then prints one line per package of the program, in package order: `<package>:
  <classes>`, the capability classes reachable from that package's own fns through the call graph
  (calls through fn values: every fn item coerced to a fn value in the program), space-separated in
  this order, or `none`: `fs` (read write pread64 pwrite64 openat close fstat lseek fsync fdatasync
  ftruncate fcntl flock getdents64 unlinkat mkdirat renameat2 readlinkat fchmod memfd_create pipe2 dup3 chdir ppoll), `mem` (mmap munmap mremap mprotect
  madvise), `thread` (clone3 clone futex sched_getaffinity sched_yield), `proc` (exit_group exit
  getpid kill wait4), `exec` (execve), `time` (clock_gettime), `random` (getrandom), `signal` (rt_sigaction
  rt_sigprocmask sigaltstack), `net` (none in v1; planned with `gpu-sm86` server ops). The classes are the
  `runtime/syscalls.list` entries a `runtime.os` fn issues; an `extern "C"` call adds `ffi`.
  `--json`: `{"package":"app","caps":["fs","time"]}` per line.
- `stave bounds-report [PKG_DIR] [--target T] [--json]`: builds in release mode and
  prints one line per bounds check kept in release code, in canonical (file, offset) order:
  `<file>:<line>:<col> <fn> kept <reason>`, reason one of `no-fact index-from-memory len-unknown
  call-arg step-limit`. Paths as in `unsafe-report`.

- `stave branch-report [PKG_DIR] [--target T] [--json]`: builds in release mode and
  prints one line per conditional branch that remains inside a loop and whose condition depends
  (through the SSA graph) on a value loaded from memory, in canonical (file, offset) order:
  `<file>:<line>:<col> <fn> branch-on-load <fix>`, fix one of `select` (both arms cheap and
  trap free), `partition` (sort or partition the data first), `mask` (a SIMD mask over the loop).
  `--target gpu-sm86` instead lists thread-varying branches in kernels.

Common flags come after the subcommand (`stave build --release`, not `stave --release build`):

- `--target T`: `x86_64-linux[-v2|-v3|-v4]` or `aarch64-linux[+sve|+sve2]`, or `gpu-sm86` (whole
  program on the GPU, [gpu-program.md](gpu-program.md); never a default). Default: host
  baseline (`-v2` or plain NEON). It is never auto-upgraded to the host's best level (no silent
  choice).
- `--features F,...`: adds features to the baseline. It may repeat; the lists accumulate. Unknown
  names are usage errors. Planned: stage0 validates the names, then refuses features beyond the
  baseline as not implemented (exit 2).
- `--alloc-check`: device allocator checks for `gpu-sm86` builds
  ([gpu-program.md](gpu-program.md) "Allocation checker"); with any other target it is a usage
  error (exit 2).
- `--compiler auto|cpu|gpu`: which compiler runs. `auto` (default): stage1 on GPU if a usable
  GPU and a matching stage1 image exist, otherwise stage1 on CPU. `cpu`: stage1 on CPU. `gpu`:
  stage1 on GPU, or E1302 (no usable GPU) / E1303 (target not supported by stage1). Probe order
  (`auto` and `gpu`), stopping at the first failing step, whose reason is reported:

  | Step | Check | Reason on failure | `gpu` reports |
  |---|---|---|---|
  | 1 | target supported by stage1 (code-generating commands; not AArch64 in v1) | `target <T> not supported by stage1` | E1303 |
  | 1a | the package links no C objects, judged from its declared C-link inputs before stage1 starts | `C linking not supported by stage1` | E1304 |
  | 2 | stage1 image present: `<stave install>/lib/stave/stage1-<build id>.img`, where `<stave install>` is the parent of the directory holding the `stave` binary and `<build id>` is this binary's build id (16 hex digits) | `stage1 image missing` | E1302 |
  | 3 | NVIDIA driver loads (`libcuda.so.1`) and reports a device | `no NVIDIA driver`, `no device` | E1302 |
  | 4 | device compute capability ≥ 8.6 | `compute capability <M>.<m> < 8.6` | E1302 |
  | 5 | stage1 daemon reachable, or startable (resident-protocol.md) | `daemon not reachable` | E1302 |

  Because the probe stops at the first failure, at most one of E1302, E1303, E1304 appears: when
  several would apply, E1303 (step 1) comes before E1304 (step 1a), and both before E1302. The
  memory estimate (cli-stage1.md, E1301) runs after a passing probe.
- `--dump=STAGE[,STAGE...] --dump-dir DIR`: writes `DIR/STAGE.txt` per stage (`tokens items ast
  strings names sigs kinds types mir flow borrow lir ir opt diags stats`). `--dump` without `--dump-dir`,
  or `--dump-dir` without `--dump`, is a usage error (exit 2), and so is `--dump=opt` without
  `--release`. Formats and order: [stage-gates.md](stage-gates.md); `lir`, `ir`, and `opt` are the
  IR text at the levels `lowered`, `checked`, and `opt` of [checked-ir.md](checked-ir.md). stage0
  implements every stage.
- `--diagnostics human|json`: JSON emits one object per line, following
  `diagnostics.schema.json`. A diagnostic may add one advisory line (human `help:`, JSON key
  `help`), which no dump holds. E0201 shows the declaration of the fn or
  method whose call made the mismatched value, takes the mismatched or miscounted arguments, or
  made the value a pattern takes apart. E0208 shows it for a member of a call's result and for a
  method that takes no receiver; for `max` / `min` on a scalar it writes the comparison. Built-in
  methods, variant constructors, and calls through fn values have no declaration to show, and a
  result bound to a local first is not traced back.
- `--timings`: per-stage wall time and throughput on stderr, in execution order, by the
  schema stage names; stage0 reports `read lex items parse intern resolve typeck` and, for builds,
  `lower` (mono and lowering fused), `codegen`, `link` (DWARF line tables fused). It also names the compiler
  (`compiler: cpu (stage0)`, `compiler: cpu (stage1)`, or `compiler: gpu (stage1, <device>)`) and, per stage, `rounds` and
  `fallbacks` where a stage has them ([cli-stage1.md](cli-stage1.md)). With `--diagnostics json` they appear as a
  `{"kind":"timings",...}` line.
- Scalar emulation of `unavailable` operations has no flag. The only opt-in is an `emulate { }`
  block in the source, and every class U operation inside one is listed in the build summary:
  one line `emulated: <file>:<line>:<col>: <op> on <type> (<target>)` each, on stderr before the
  summary line, in source order.
- The stack bound of a CPU executable is listed in the build summary of `build` and `run`, after
  the `emulated:` lines: `stack: main: <n> bytes`, then one line per function a thread can
  start with, `stack: spawn at <file>:<line>:<col>: <n> bytes` (a `spawn` body) or
  ``stack: thread `<fn>`: <n> bytes`` (a closure `std.thread` starts, e.g.
  `` `std.thread.join<u64, u64>.0` ``). `<n>` is the computed bound; the runtime maps it plus a
  4 KiB margin, rounded up to the page size. A stack without a bound reads
  ``unbounded (<why>), [run] stack <n> + <m> bytes``, `<why>` one of ``reaches rec fn `<fn>` `` (a call cycle through that `rec fn`),
  ``reaches a call cycle through `<fn>` `` (a drop cycle of a recursive type), where `<m>` is
  the bound with each cycle taken as one frame (intrinsics.md "stack table") and the runtime
  maps `<n>` plus `<m>` plus the margin; or ``unbounded (<why>), [run] stack <n> bytes`` with
  `<why>` one of ``calls a fn value with unknown targets in `<fn>` ``, ``calls C code in `<fn>` ``,
  `the call graph is incomplete`, and the runtime maps `<n>`. The bound depends
  on the build mode and target (frame sizes); it never fails a build.
- `--cache DIR`: incremental cache location. Default: `PKG_DIR/.stave-cache`. Planned: stage0 has
  no cache and refuses the flag as not implemented (exit 2).

**Summary line**: every compiling command prints one line on stderr naming the compiler used
([cli-stage1.md](cli-stage1.md)), e.g.
`compiled on GPU (stage1, NVIDIA RTX A6000) in 412 ms`, `compiled on CPU (stage1) in 412 ms` (the stage1 binary run directly), `compiled on CPU (--compiler cpu)`, or
`compiled on CPU (no usable GPU: <reason>)`; for steps 1 and 1a the reason stands alone,
`compiled on CPU (target aarch64-linux not supported by stage1)`. It is never part of a compared
dump. `stave run` of a file whose first line is a shebang line prints no summary line: the stderr
of a script holds only diagnostics and what the program writes. `stave run --interp` prints none
either. With `--diagnostics json` the summary, the `emulated:` lines, and the stack lines are left out:
stderr holds only the JSON objects.

**Shipped library**: the built-in packages `std` and `runtime` are read from a *library
directory* `D` (`D/std/`, holding `core.stv`, and `D/runtime/`). The compiler uses the first of:
(1) `$STAVE_STD_DIR` when set and not empty; it must be a library directory, otherwise usage error
(exit 2), with no fallback; (2) `<stave install>/lib/stave/` (`<stave install>` as in the probe table:
the parent of the directory holding the `stave` binary); (3) for development, the nearest ancestor
of the binary's directory that holds a `Cargo.toml` and is a library directory (the repository
root, for `target/<profile>/stave`). None found: usage error (exit 2) naming the places tried.
Every dump covers the whole program, `std` and `runtime` included.

**Interpreter**: of the `stave` commands `stave run --interp` and `stave ir run` run the
stave-ir reference interpreter; the test harness does too (`stave_driver::interp::run`: the
interpreter legs of the run, SIMD, dispatch, and differential suites). The host it gives a
program from either command: the arguments, an empty environment, an empty standard input,
standard output and error collected in memory, no file to open, anonymous memory maps, one thread
(a spawned body runs at its join), no CPU feature detected (a `dispatch` the target baseline does
not decide takes its `_` arm), and `ENOSYS` from other system calls (`stave_ir::BufferHost`). It
does not read `[run] stack` ([known-limits.md](known-limits.md) section 2).

**Interpreter checking mode**: `stave run --interp` turns it on; `STAVE_INTERP_CHECK=1` in the
environment of the process turns it on for every run that takes the default limits
(`Limits::check` in code). A memory error then ends the run as a failure whose text starts
`interp: memory error [<class>]`, class one of `use-after-free double-free uninit-read
out-of-bounds invalid-free free-size-mismatch copy-overlap` (a `copy_bytes` whose ranges share a
byte, intrinsics.md "Untyped copy"), then the access, the allocation (id, kind `heap stack host`,
size, state), and the access, allocation, and free traces (fn, instruction index,
`file:line:col`, `near` for an instruction without a site of its own). Off, the interpreter
behaves as without the switch.

**Borrow tracking** (`borrow-model.md`) is a further mode of the same interpreter, on top of the
checking mode: `Limits::borrow` in code, on a module lowered with the borrow side table ("Side
table" there). `stave run --interp` turns it on. `STAVE_INTERP_CHECK=borrow` turns on both
modes for every run that takes the default limits; the pipeline then lowers each program a second
time, with the side table, for the interpreter legs (`Options::tracked`, `Output::for_interp`).
Dumps, goldens, and the backends get the canonical module in every case. A violation ends the run
as a failure
whose text starts `interp: borrow violation [<class>] <rule>`, class one of `write-under-shared
two-exclusive use-after-referent second-owner`, rule `M1`..`M4`, `M9`, `M10`, or `M23`; then the
event, its bytes, the allocation, the permission and kind of the failing tag; then three lines:
`at` (the trace of the violating event), `cause` (the event that made the tag `Frozen` or `Dead`;
for `M23` the call that protects the tag; for `M9` the move that emptied the place), `tag made
at`. A `from` clause that a call did not keep (`M24`) is no violation and does not end the run: a
run that ends without a violation and has such reports is a failure whose text starts `interp:
borrow signature [signature] M24`, then what holds the reference (the result of a fn, or a param
by its index; a closure body is `the closure at <file>:<line>:<col> in <fn>`), then two lines: `at` (the trace of the return), `tag made at`; a last line counts
the further reports.

The `check` CI step runs every positive run test of `tests/conformance/` and every program of
`tests/borrowcheck/` with borrow tracking (`crates/stave-driver/tests/interp_gate.rs`). A report
on a program whose own packages have no site in the unsafe inventory (`stave unsafe-report`
without `std`, `runtime`) fails it; a program with such sites runs clean or ends with the report
it declares (`INTERP-REPORT`, [conformance-annotations.md](conformance-annotations.md)). A
program the interpreter does not run as written fails it too, unless the gate names it with the
reason; the number of such programs has a ceiling. The fuzzer `tools/fuzz-classes` runs its
interpreter leg in the mode of `STAVE_INTERP_CHECK`, `borrow` when unset: a report on an
accepted program is an `oracle` finding.

**Build model**: a package is distributed as source, and a program is compiled whole. Every build
reads the root package, its path dependencies, `std` and `runtime`, and stage0 keeps no cache
between builds. There is no separate compilation: no interface files, no binary packages, and no
stable Stave ABI (calling convention, symbol names). The binary interface with other code is C's:
`extern "C"` and the struct layout rule (LANG.md §2). `extern "C"` imports check but cannot be
linked yet. The planned `kind = "lib"` output is for C hosts, not for other Stave programs.

Package layout: `stave.toml` plus `src/main.stv` (`kind = "bin"`) or
`src/lib.stv` (`kind = "lib"`: a static `.a` plus a C header for `extern "C"` exports). Module path
= file path (`src/a/b.stv` is `a.b`).

```toml
name = "app"
kind = "bin"
version = "0.1.0"

[dependencies]
prims = { path = "prims/cpu" }          # path-only in v1

[run]
stack = "8MiB"                          # stacks without a computed bound (gpu-program.md)

[target.gpu-sm86.dependencies]          # per target
prims = { path = "prims/gpu" }
```

For `--target T`, the dependencies are `[dependencies]` merged with `[target.T.dependencies]`,
matched by exact canonical target name (`x86_64-linux-v2|-v3|-v4`, `aarch64-linux`,
`aarch64-linux+sve`, `aarch64-linux+sve2`, `gpu-sm86`; `--target x86_64-linux` is
`x86_64-linux-v2`; `--features` does not change the name), except that
`[target.x86_64-linux.dependencies]` applies to every x86-64 level (v2/v3/v4) and
`[target.aarch64-linux.dependencies]` to every AArch64 target (`+sve`, `+sve2` too); a
level-specific table (`[target.x86_64-linux-v3.dependencies]`,
`[target."aarch64-linux+sve".dependencies]`) is merged after it. A name in both takes the target
entry (the specific one over the arch table). Built-in packages (`std`, `runtime`) may have a
`stave.toml` too, read the same way (the runtime selects its syscall layer this way). No `cfg` expressions. Invalid manifests (unknown key or table, wrong value type,
non-path dependency, unknown target name, TOML syntax error, duplicate key, bad `kind`, missing
`name`, missing root file, missing dependency directory, unreadable manifest) are E1002, located
in `stave.toml`; an unreadable source file is E1003. `[run] stack` (default
`"8MiB"`, at least `"4KiB"`, size grammar of gpu-program.md "Manifest keys"; another value is
E1203) is the stack size of `main` and of every runtime thread whose calls can reach a call
cycle (recursion, or a drop cycle of a recursive type; a `rec fn` on no cycle does not count), on every target; on the CPU such a stack gets it
plus the bound of what it can call outside the cycles, every other stack gets the
computed bound of what it can call (intrinsics.md "stack table"), and each stack has a guard page
below it.

**Reserved: C link inputs.** The per-target table `[target.<T>.link]` is reserved for the files a
program links when it calls C. Its keys are fixed now; stage0 links no C object, so it reads none of
them: a manifest with such a table is invalid (E1002, unknown key `link`, at the key in
`stave.toml`).

```toml
[target.x86_64-linux.link]              # reserved, not read yet
objects  = ["c/x86/fast.o"]             # object files, paths relative to the package
archives = ["c/x86/libz.a"]             # static archives, paths relative to the package
libs     = ["m"]                        # names searched in the sysroot only
libc     = false                        # true: link the C runtime start-up (default false)
```

Link inputs are per target (objects are per architecture) and live in no other table. Tables merge
as `[target.T.dependencies]` do (the arch table, then the level table) and lists concatenate. A
link table on `gpu-sm86`, an unknown key, or a missing file will be E1002. The sysroot and the C
driver come from the build machine (`stave build` options or the environment), never from the
manifest.
