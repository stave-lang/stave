# Contract: `stave` command line

One binary named `stave`. Every subcommand exits with **0** on success, **1** on a user error (the
program has diagnostics), **2** on a usage error / I/O error / compiler refusal, and **3** on an
internal compiler error (`exit status 3`). An exit code of 3 is always a bug. Environment errors that
are diagnostics, such as E1302 (`--compiler gpu` with no usable GPU), exit 1. These codes are the
compiler's own; a built program's exit codes are in LANG.md §3 (101 on a panic).

| Command | Purpose |
|---|---|
| `stave build [PATH] [--release] [--target T] [--alloc-check] [--names] [--all-fns] [-o OUT] [--dump=STAGE,... --dump-dir DIR] [--diagnostics human\|json] [--timings]` | Build a static executable, or the C library object of a `kind = "lib"` package ([native-lib.md](native-lib.md)) (`PATH` defaults to `.`) |
| `stave check [PATH] [--release] [--target T] [--suggest[=SEL]] [--dump=STAGE,... --dump-dir DIR] [--diagnostics human\|json] [--timings]` | Parse, resolve, type check, borrow check, check deny clauses (`without(..)`), and find the bounds checks that always fail (E0226). No codegen. `--suggest`: also the suggestions ([suggestions.md](suggestions.md)) |
| `stave run [PATH [ARGS...]] [--release] [--target T] [--alloc-check] [--diagnostics human\|json] [-- ARGS...]` | Build in memory, then exec. `--target` only a target this CPU can run or `gpu-sm86`: an x86-64 or `aarch64-linux` target it cannot run is E1001 (exit 1), any other target is refused at `codegen` (exit 2) |
| `stave test [PATH] [--release] [--target T] [--filter S [--exact]] [--runner CMD] [--input N] [--timeout S] [-j N] [--shard K/N]` | Build and run `test fn`s and the conformance files (`--release` builds each of them in release mode, whatever its `ARGS`; `--case NAME`: internal single-test child mode). `--filter S` selects those whose name contains `S`; with `--exact`, the one named `S` (`main.sums`; `--exact` without `--filter`: exit 2). `--input N` runs only input N of the selected `test fn`: a selection of no `test fn`, of several, or of one without parameters is exit 2, and so is a PKG_DIR without `stave.toml`. `--runner CMD` (needs `--target T`, exit 2 without) runs each program built for the arch of `T` as `CMD FILE` (a wasm32 target needs it; `--target aarch64-linux --runner qemu-aarch64` tests AArch64 programs on an x86-64 CPU). `--timeout S` limits the run time of each test process (default 60 s; 0: no limit). `-j N` (`--jobs N`, `-jN`, `-j=N`; 1 to 4096; default `STAVE_JOBS` when it is such a count, else the CPU count; never more than the CPU count, which honours the affinity mask and cgroup v2 `cpu.max` quotas) runs at most N `test fn` processes at once: the x86-64 and AArch64 `test fn`s without parameters, which share one linked executable, run first, then the others one at a time. The report does not depend on N: a `test fn` that timed out while another test process ran runs again alone, that run counts, and a stderr line names it with both times. `--shard K/N` (a package only, not with `--input`; 1 ≤ K ≤ N ≤ 4096) runs only the selected `test fn`s whose selection index i (the position in the report of an unsharded run) has i mod N = K − 1, and the summary counts those; the conformance case of the package runs in every shard. `STAVE_TEST_TIMES=1` adds a stderr line per `test fn` with the wall time of its process; `STAVE_TEST_VERIFY_LINK=1` also links each shared executable on its own, compares the two, and prints `stave: test fns: N shared executables equal their own links` (a difference is an internal error, exit 3). A target the CPU cannot run reports `not run` (E1001), never `ok`; `--target gpu-sm86` is exit 2 (below) |
| `stave effects [PKG_DIR] [--json]` | List the effect set of each fn of the program's own packages |
| `stave loops [PKG_DIR] [--target T] [--json] [--all]` | List the loops of the root package with their form and class |
| `stave dup [PKG_DIR] [--target T] [--all] [--min-size N] [--near] [--json \| --baseline FILE \| --write-baseline FILE]` | List the classes of fns with the same code and the re-declared consts; with `--baseline`, fail on a new class; with `--near`, list near copies instead |
| `stave bounds-report [PKG_DIR] [--target T] [--json] [--all] [--unknown]` | List the bounds checks of the root package that the prover left, with the reason and the missing fact |
| `stave trap-report [PKG_DIR] [--target T] [--json] [--all] [--unknown] [--kind K]` | List every place of the root package that can still trap, with its kind, and count what the report does not look at |
| `stave fmt [PKG_DIR \| FILE...] [--check]` | Rewrite sources in the one canonical layout |
| `stave ir check\|fmt\|elide\|opt\|build FILE ...`, `stave ir emit [ROOT] ...` | Load, check, reprint, elide, optimize, or build IR text ([checked-ir.md](checked-ir.md)); print a program's IR text with its stack section |
| `stave fix [PKG_DIR] [--dry-run] [--suggest[=SEL]] [--class CODES] [--target T] [--diagnostics human\|json]` | Apply the `exact` fixes of the diagnostics (and, with `--suggest`, of the suggestions) and format the files they change |
| `stave unsafe-report [--json] [--std] [--table FILE] [PATH..]` | List every `unsafe` marker with its text, the safe fns that trust their caller, and with `--table` the sums per primitive of [tables/unsafe-core.toml](tables/unsafe-core.toml) |
| `stave explain EXXXX [--json]` | Print the registry entry of a diagnostic code: its rule, holes, and the templates of each case (registry: `diagnostic-codes.md` ∪ `gpu-diagnostics.md` ∪ `gpu-program-diagnostics.md`) |
| `-V` / `--version` | Only as the first argument (anywhere else it is an unknown/unsupported flag, exit 2); arguments after it are ignored, though a non-UTF-8 argument is still exit 2. Prints `stave <version>\n` on stdout, exit 0, nothing on stderr (`<version>` comes from `compiler/src/generated/version.stv`, written by `gen` from root `Cargo.toml`) |
| `stave caps-report [PKG_DIR] [--json]` | Planned: per package, the OS capability classes its code can reach |
| `stave lowering --target T [--op OP]` | Planned: print the lowering-class table |
| `stave grammar [--format ebnf\|lark\|gbnf]` | Planned: print the grammar for constrained decoding |
| `stave build --watch`, `stave daemon status\|stop\|evict [PKG_DIR]` | Planned: resident GPU compiler daemon ([resident-protocol.md](resident-protocol.md)) |

Usage errors print `stave: <msg>\nrun \`stave --help\` for usage\n` on stderr and exit 2. Usage
messages for unimplemented flags (`--features`, `--cache`, `--alloc-check` outside `build` and `run`, `--watch`,
`--dump`, `--dump-dir`, `--timings`, `--runner`, `--diagnostics` per subcommand rules; `--compiler` on every
command but `explain`, `effects`, and `dup`, which accept it and ignore it, below)
are exit 2 (`\`stave <cmd>\` does not take <flag>`), and any other flag is an unknown flag. Internal
errors print `stave: internal compiler error: ...` and exit 3.

Help: `-h` or `--help` after a command prints that command's usage line on stdout and exits 0;
`stave --help` prints the list of commands and the usage of `build` and `check`; `stave` with no
argument prints the `build`/`check` usage on stderr and exits 2. `stave ir check|fmt|elide|opt`
take no `-h`: it is read as a file name (exit 2), while `ir build` and `ir emit` print their usage.

`--compiler auto|cpu|gpu` is accepted by `explain`, `effects`, and `dup` and changes nothing there;
`effects` and `dup` also refuse a missing or other value and a second `--compiler` (`given twice`).
Every other command refuses it (`\`stave loops\` does not take --compiler`).

A program construct the compiler does not implement yet is **refused** with exit 2 and last stderr
line ``stave: `<stage>` is not implemented yet for this program: <reason>``, where `<stage>` is one
of the closed rank list `resolve`, `sigs`, `typeck`, `recursion`, `inherited`, `callgraph`,
`borrowck`, `mir`, `effects`, `lower`, `codegen`, `link` (`--case` conformance runner uses this
line to classify `needs <stage>`; the refusal of a library its target cannot build, below, is
`needs codegen`).

Outputs and statuses of the code-generating commands:

- `stave build`: runs package/source discovery (reading `$STAVE_STD_DIR` or adjacent `std/` and
  `runtime/`), lexing, item cutting, parsing, name resolution, signatures, kinds, type checking,
  MIR building, borrow checking, call graph + recursion checks, `E0108` (`build` roots with no prior
  errors: no `fn main`, or a library without exports), effects + lock-rank checks, lowering (`lw.lower_mode`,
  omitting unreachable `own` roots under `--release` without `--all-fns`), verified `lowered` IR promotion via
  proven-check removal (`bfindings.remove_proven_checks` with `whole = true`, updating `fn_nodes`
  for `@<inst>.u` clones and canonical order), verified `checked` IR, full `--release` passes +
  post-opt bounds audit (`ir_cmd.full_pass` + `baudit`), removal of the fns nothing reaches any more
  (`--release` programs, `be.reached`), stack bounds (`lw_stack` + `be.stack`), and
  static ELF64 linking (`x64.module` or `a64.module` + `obj.elf.link`, written atomically with mode
  `0755` via `io.write_file_atomic`, ignoring umask) to `-o OUT`, default `./<pkg.name>` (package) or
  `./<file stem>` (single `.stv` file), with `.exe` behind it for a Windows target.
  A package `name` that is empty, `.` or `..`, contains `/`, `\`, or a control character, or starts with
  `-` is E1002 `bad-name` (exit 1, in every command, `stave check` included); such a file stem is refused
  (exit 2, nothing written) unless `-o` is given. Nothing is written when the build has error
  diagnostics (exit 1); a program without `fn main` is E0108 (exit 1).
  On x86-64 and AArch64 Linux (including `+sve` and `+sve2`), a non-library binary that reaches an
  `extern "C"` import links dynamically against `libc.so.6` and the libraries of its reached imports
  (`[target.<T>.link]`), binds each import with `dlsym` before `main` into a read-only slot page
  (exiting 127 with a message per missing function or loader error for a missing library), and starts
  through `__libc_start_main` so libc flushes stdio and runs destructors on normal exit. A panic
  still ends the process with 101 via `exit_group`. `build` refuses `kind = "lib"` packages that
  reach an import, non-C targets that reach an import (such as `aarch64-none` and `wasm32`),
  and targets without a code generator (`aarch64-linux+sve`, `aarch64-linux+sve2`), after
  dumps/IR passes (exit 2). On `aarch64-macos`, `build` emits an arm64 Mach-O object, synthesizes
  one text `.tbd` stub per reached library (default `/usr/lib/libSystem.B.dylib`), and invokes
  `ld64.lld` (`STAVE_LLD` or `PATH`, exiting 2 if missing or failing) with
  `-platform_version macos 14.4 14.4 -fixup_chains -adhoc_codesign`. On `x86_64-windows` and
  `aarch64-windows`, `build` emits a COFF object and one import library with an entry for each C function
  that the program calls, and invokes `lld-link` (`STAVE_LLD` or `PATH`, exiting 2 if missing or
  failing; no Windows SDK is read) with `/lldignoreenv /subsystem:console /nodefaultlib /dynamicbase /highentropyva
  /nxcompat /Brepro` and `/stack:N,N`: N is the stack bound of `main`, else `[run] stack`, plus 256 KiB, rounded up to
  1 MiB. The program has no export table. There `--object`, `--dump=map`, and a program with GPU kernels are refused
  (exit 2). `check` skips
  codegen, allows every target and libraries, and rejects `-o` (exit 2); `check` dumping no stage past `lir` stops at canonical `lowered`
  IR. Accepts a trailing bare `--` (while `-- ARGS` is exit 2).
- `stave build` of a `kind = "lib"` package for x86-64 writes the object of a C library
  ([native-lib.md](native-lib.md)), mode `0644`: `./<pkg.name>.o`, or `-o OUT`, which is an archive
  when `OUT` ends in `.a`. `check` applies the rules of that build (E0814, E0815, E0812 `library` and
  `linker`, the implied E1401), and `build` and `check` read `[lib]`. An export whose stack bound does not fit the
  stack of a call (`[lib] stack`) is refused (exit 2). For an AArch64 or `gpu-sm86` target a library is
  refused with ``building a library for `T` is not implemented yet`` (exit 2, after the errors), and
  `stave run` of one with ``a library (`kind = "lib"`) has no `fn main` to run``.
- `stave run`: builds `PATH` as `stave build` does (refused the same way, writing no file), then
  executes the ELF image from memory (`std.process.run_image`: an anonymous memory file, `execve` of
  `/proc/self/fd/N`) with argv `NAME ARGS...`, this environment, working directory, inherited stdio,
  and no time limit, exiting with the program's status (`128 + n` when killed by signal `n`). `ARGS`
  are the words after `PATH` that are not flags, plus everything after `--`. Targets other than `gpu-sm86`
  are checked for `codegen` first: a wasm32 or SVE target is refused there (exit 2), whatever the CPU. An
  x86-64 or `aarch64-linux` target this CPU cannot run, and every macOS and Windows target, is E1001 (exit 1) before anything is built (`gpu-sm86` too: its
  executable is x86-64). `gpu-sm86`
  builds and runs the shim-linked dynamic ELF (below). No summary, `stack:`, or `emulated:` line
  is printed; launch failure is
  `stave: cannot run the program: <OS error>` (exit 2).
- Scripts: `PKG_DIR` may be one `.stv` file, a program without a manifest, in every command. Its
  first line may be a shebang line (LANG.md §2), so an executable file starting with
  `#!/usr/bin/env -S stave run` runs directly: `./hello.stv a b` is `stave run ./hello.stv a b`.
- `stave test [PATH]`: runs the conformance suite over `PATH`
  ([conformance-annotations.md](conformance-annotations.md), building each test debug unless
  `ARGS --release`, under `CHECK-ONLY` or for a library package (`kind = "lib"`, or `src/lib.stv`
  without `src/main.stv`) without a `[lib]` table or run expectations via `check`, under `PARSE-ONLY` lex/parse only;
  symlinks below
  the root are ignored, non-UTF-8 test paths are `not run` under lossy names, non-package directories
  run each case in a child `/proc/self/exe` with `stave test PATH --case NAME ...`). When `PATH` is a
  package, its `test fn`s are lowered once (`tests` mode, `--release` passes if `--release`),
  filtered, linked into separate executables (parameters via generated caller), and run from memory
  in the package directory (stdin `/dev/null`), printing `test fns: P passed, F failed, N not run`.
  The exit status is the max rank `3 > 1 > 2 > 0` across conformance and `test fn` parts.
  A directory below `PATH` with its own `stave.toml` is a path dependency, not scanned as a root's
  own `test fn`s or directives.
- **Time limit.** `--timeout S` bounds each test process, of a run test and of a `test fn` alike,
  to S seconds (default 60; 0: no limit). A `test fn` with parameters is one process, so the limit
  covers all its inputs together. A process that has not exited and closed its captured stdout and
  stderr after S seconds is killed (SIGTERM/SIGKILL), and its test fails: a run test with
  `timed out: killed after S s` under its `FAILED` line, a `test fn` with `TIMEOUT   test T after S s`,
  counted as failed. Builds are not bounded. Under `--runner CMD` only the process of `CMD` is killed:
  a wrapper script starts its program with `exec`, else the program runs on.
- **Failed `test fn` reports.** `FAILED    test T (exit E)`, then the last 20 lines of its stdout
  (at most 4096 bytes, markers removed), each as `    stdout: <line>`, then its stderr lines,
  indented by four spaces. A `TIMEOUT` report has the same form, with only the end of stderr
  (the same two bounds). A run test whose exit status is not the expected one shows the end of its
  stderr too, each line as `    stderr: <line>`.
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
  as `/proc/self/fd/N`; `argv[0]` is the program's name. With `--runner CMD` the program is a file
  of mode 0700 in `$TMPDIR`, removed after its run (it stays when `stave test` itself is killed), and
  the child runs `CMD FILE` with the absolute path of the file, which ends in `.exe` for a Windows target and in `.wasm` for wasm32: `CMD` is split at white space, and its
  first word is looked up in `PATH`. Stdio, working
  directory, environment, and exit status are those of a run from a file. Without `--runner` there is
  no fallback to a file: if the kernel lacks `memfd_create` or the system has no `/proc/self/fd`, `stave run`
  prints ``stave: cannot run the program: <OS error>`` and exits 2, and `stave test` reports each
  case that would run as `FAILED` with ``harness: cannot run <name>: <OS error>``.

- `stave effects [PKG_DIR] [--json]`: checks the program as `stave check` does for the host's
  baseline target (`x86_64-linux` or `aarch64-linux`), computing `trap` from the checked IR of
  every fn (LANG.md §2, deny clause). With error diagnostics before the effect pass they go to
  stderr (`--json`: as JSON lines), nothing to stdout, exit 1. Otherwise stdout has one line per fn
  and closure of the root package and its dependencies outside `std` and `runtime` (a generic fn
  once per instance the program makes; a fn specialized on fn values once), in canonical
  (file F, offset) order, then by name. Human: `<file>:<line>:<col>: <fn>: <effects>`, the effects
  space-separated in the order `alloc trap rec lock unsafe io block park`, or `none`; `--json`: one
  object per line,
  `{"file":"src/main.stv","line":9,"col":4,"fn":"main.add","effects":["trap"]}`. `file`, `line`,
  `col` at the fn's name (a closure: its `fn` token); `fn` is the checked-IR path, with the type
  args of an instance (`main.id<u32>`), a closure `<fn>.<k>`. Deny-clause violations (E1401, E1403)
  follow the report on stderr, exit 1. Refused runs print no report on stdout (exit 2).

- `stave loops [PKG_DIR] [--target T] [--json] [--all]`: lists loops; it changes no acceptance and
  no build. Checks the program as `stave check` does (`--target` defaults to the host's baseline target, selects
  the target's package tables, `needs(...)` availability, and baseline SIMD widths); with error
  diagnostics they go to stderr (`--json`: as JSON lines), nothing to stdout, exit 1, and a check
  that refuses the program prints no list (exit 2); warnings are printed only next to an error.
  Otherwise stdout has one line per loop statement of the root package (`--all`: of every package, dependencies, `std`,
  and `runtime` included), in canonical (file F, offset) order, then a summary line. A generic fn's
  loops are listed once, whatever its instances; a fn the target does not build has none. Human:
  `<file>:<line>:<col> <fn> <form> <class>[ <reason>][ <detail>]`; `--json`: one object per line,
  `{"file":"src/a.stv","line":12,"col":5,"fn":"a.norm","form":"range","class":"ready","reason":"","detail":"","sources":["xs","ys","&mut out"],"folds":["s"]}`.
  `line`, `col` locate the `for`, `while`, or `loop` keyword; `fn` is the checked-IR path of the
  enclosing fn (a closure's loops: of the fn that holds it).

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

- `stave dup [PKG_DIR] [--target T] [--all] [--min-size N] [--near] [--json]`: checks the program as
  `stave check` does (`--target` selects the arch packages and the fns built, default the host
  baseline); with error diagnostics they go to stderr (`--json`: as JSON lines), nothing to stdout,
  exit 1, and a check that refuses the program prints no report (exit 2); warnings are printed only
  next to an error. Otherwise it lowers every fn instance of the call graph with a checked body at level
  `lowered` (before the removal of proven checks and any optimization) and compares their duplicate
  forms (`compiler/ir` `form`): the canonical IR text of the fn with its closures, without its own
  name, instance id, type args, link symbol, and site rows (`!row`, and a site row passed as an
  argument is `site`); the fn itself is `@self`, its closure `k` `@self.k`; every other fn is
  spelled by the first fn of its class of equal code (the least fixpoint: calls of fns with the same
  code are the same code), every type by its module type id. A **class** is a set of instances with
  equal forms from at least two source fns; a generic fn takes part per instance, and two generic fns
  whose instances differ at a type args tuple both are built with are never in one class. `self`
  classes compare methods up to `Self`: the `Self` type of each (the receiver, else a return type
  that is the impl's self type) and each type containing it are spelled by an id of their structure
  with `Self`, a call of a method of the same `Self` type by `@Self.<trait path or ->.<name>` and its
  own type args; such a class needs two `Self` types. A `forward` class is a fn and the private,
  non-generic fns whose whole body calls it (or calls another fn of the class) with their own
  parameters in order and returns its result; it has no lower size.
  Not compared: fns whose size (instructions plus blocks, closures included) is below `N` (default
  5), `test fn`s, drop glue, fns the target does not build. The comparison is of the IR before any
  inlining, with its types, so these are in no class although their machine code can be equal: a
  `pub`, `trait-impl`, `export`, `known`, or generic fn that only calls another one, a one-line
  fn that does more than pass its parameters on, and fns that differ in a type (`u32` and `u64`,
  two enums with as many variants); `--near` lists the last ones when one type parameter would do.
  A class is listed when a member is
  outside the built-in packages, or with `--all`. Human: per class, by saving (size times members
  minus one) descending, then form (`exact`, `self`, `forward`), then members: `class <i>:
  exact|up to Self|forwards, size <s>, <n> fns, saves <v>`, then one line per source fn sorted by
  path (`forwards`: the fn they call first),
  `  <file>:<line>: <path>` (a generic fn: its instances `<path><args>`, comma-separated), then
  ` (<marks>)` from `pub`, `trait-impl`, `export`, `known` (the last three must exist where they
  are). Then each `const` name, type, and value declared in more than one module (most modules
  first, then name): `const <name>: <type> = <value>: <n> modules` and a line per const; then each
  const that other consts are declared as (`const X: T = m.Y;`, an `as`-family cast allowed),
  most aliases first: `alias of <path>: <n>` and a line per alias; then the summary line
  `dup: <c> classes (<e> exact, <s> up to Self, <w> forwards) over <f> fns of size >= <N>; <g>
  const groups, <a> aliases`. `--json`: one object per class (`{"kind":"class","form":"exact","size":13,"saving":13,"members":[{"fn":"util.sum_mix","instances":[],"file":"src/util.stv","line":7,"marks":["pub"]}]}`),
  const group (`{"kind":"const","name":..,"type":..,"value":..,"members":[{"const":..,"file":..,"line":..}]}`),
  and alias group (`{"kind":"alias","of":..,"members":[..]}`), in the human order, no summary.
  The output is the same for every `STAVE_THREADS`.
  - `--write-baseline FILE`: writes the classes to FILE instead, a `#` header line, then one line
    per class, `<form> <path> <path>...` (`exact`, `self`, or `forward`, the source fns' paths sorted), the
    lines sorted: no lines, sizes, or instances, so an edit elsewhere does not change it.
  - `--baseline FILE` (**the `dup-gate` check**): a class passes when one baseline line of its
    form holds all its paths. Each fn of a class that does not pass and is not on that line gets
    one stdout line, `<file>:<line>: new duplicate (<form>, size <s>): \`<fn>\` is the same code
    [up to \`Self\`] as \`<existing>\` (<file>:<line>): call it instead` (a `self` class: `write it
    once, generic over a trait the types implement`; a `forward` class: `only passes its parameters
    to` in place of `is the same code as`), `<existing>` being a member the baseline
    had, a callable one first (`pub`, no other mark; `forward`: the fn they call); then `dup: <n> new duplicates not in the
    baseline`, exit 1. Baseline lines that share no two fns with a class are allowed (one
    stderr line counts them): removing a class is always allowed, adding one takes
    `--write-baseline` and review. An unreadable or malformed FILE is exit 2.

  - `--near`: lists near copies instead: fns whose forms are equal once each constant, type, and
    callee is a hole, at most 3 holes that differ. It is a report only (with a baseline option:
    exit 2; no gate): two fns may be alike on purpose. Occurrences whose values are the same in every
    member are no hole, and those with the same value per
    member and the same type are one hole. What it becomes:
    `constant [<type>] -> parameter` (int, float, string, or the address of a `static`; floats of
    two widths with one value are equal), `constant -> const parameter` (an array length or const
    argument), `constant -> size_of the type parameter`, `type -> type parameter` (the smallest
    differing part: `u32 | u64` for `&[u32] | &[u64]`), `callee -> fn parameter`, and
    `callee -> trait method` (methods of one name of the types of another hole). Not a hole, so the
    fns are no near copies: instructions and their order, operands and their order, a check or trap
    kind, a callee that never returns or that the compiler knows by path, `switch` case values, field and variant numbers, the struct,
    enum, or tuple whose field is used, `&` against `&mut`, vector and mask types, lane numbers,
    immediates of intrinsics, `needs`. Compared: fns of size at least `N` (default 12); a class of
    size `s` has at most `s / 8` holes. Classes grow from the pair with the fewest holes; a fn
    without type parameters is in at most one, a generic fn takes part with one instance per form (so a copy
    of another instance may be missed or get a type hole),
    and fns that one class of the exact report holds are left out. Human: by saving descending, then fewer holes, then members:
    `near class <i>: size <s>, <n> fns, <h> holes, saves <v>`, the lines of the members, then
    `  hole <k>: <what> -> <becomes>: <value> | <value>...`, one value per member in their order;
    last `dup: <c> near classes over <f> fns of size >= <N>, at most 3 holes`. `--json`: one object
    per class (`{"kind":"near","size":13,"saving":13,"members":[..],"holes":[{"hole":"constant","becomes":"parameter","type":"u32","values":["31","33"]}]}`,
    `members` as above). A string over 60 bytes is cut to a part with the first difference; callees of one
    name are followed by ` (<file>:<line>)`.

  The CI step `tools/ci-step/run.sh dup-gate` (part of `check`) runs `stave dup compiler --all
  --target x86_64-linux --baseline tools/ci-step/dup-baseline.txt` (compiler with `ir`, `prims`,
  `std`, `runtime`), then the same for `compiler/betool` (with `be`, `obj`, `x64`, `ptx`, `a64`) and
  `tools/ci-step/dup-baseline-be.txt`; `STAVE_BLESS=1` writes the baselines instead.

- `stave bounds-report [PKG_DIR] [--target T] [--json] [--all] [--unknown]`: lists the bounds checks
  the prover left; it changes no acceptance and no build. Checks the program as `stave check` does
  (`--target` as for `stave dup`); with error diagnostics they go to stderr (`--json`: as JSON lines),
  nothing to stdout, exit 1; warnings are printed only next to an error. Otherwise it lowers every fn
  of the root package that is not generic, called or not (`--all`: of every package), and the
  instances they call, without the kernels, and asks the prover about each bounds check a run may
  reach. A program that is
  refused, here or by the check, has no report: exit 2. A release build may remove more checks than
  the report counts as proved.

  A row is one place of the source and one form, whatever the number of instances of its fn: it has
  the first class of the table that one of them has. Rows are in the order of the classes, a
  `last-turn` that fails in every run first, then canonical (file, line, column) order.

  | `form` | The check |
  |---|---|
  | `index` | `xs[i]` of a slice, a `vec.Vec`, or an array in memory (behind a reference, in a field, in a `let mut`), and the last lane of a vector load or store |
  | `slice` | `xs[a..b]`: the end is at most the length, the start at most the end |
  | `array` | `t[i]` of an array that is a value and not in memory, as a param by value; one with a constant `i` may be of form `index` |
  | `lanes` | every active lane of a masked load or store, a gather, or a scatter |
  | `alignment` | the index of an aligned load or store is a multiple of the lanes |
  | `tail` | `tail exact`: no element is left |

  | `why` | Meaning |
  |---|---|
  | `always` | every run that reaches the check fails it |
  | `last-turn` | a loop reaches the check with an index past the end: in its last turn (`only_last`) or from some turn on. `every_run`: every run that enters the loop does so, unless the program ends or traps before; else a condition, a `break`, or a `return` may come first |
  | `weak` | the known bound ends past the length: the index may be `slack` + 1 past the last element, an end or a start `slack` + 1 past its limit |
  | `not-equal` | a `!=` test puts the index in bounds, which the prover has no use for |
  | `type-range` | only the type of the index bounds it, and the type is too wide; `slack` as for `weak` |
  | `no-chain` | the index is bounded, but by nothing connected to this length |
  | `operand` | the index is the result of the instruction `op`, which gives no fact |
  | `no-fact` | the prover knows no bound of the index |
  | `overflow` | the constants added to the index are too many or too large for the prover |
  | `steps` | the prover stopped at its step limit |
  | `not-looked-at` | the prover does not look at checks of this form (`lanes`, `alignment`, `tail`) |

  A row states what the prover could not show, and none says that a run comes to the place. Where one
  does, `always` and a `last-turn` with `every_run` say that it fails; a right program can have such a
  row at a place no run reaches ([known-limits.md](known-limits.md) §4), and a `weak` row anywhere.
  The first three classes are printed, the others with `--unknown`.
  Human: `<file>:<line>:<col>: <fn>: <form> <why>: <the reason in words>[; needs <fact>][; in <hits>
  of <copies> instances]`, then `bounds-report: always <n>, last-turn <n>, ..., not-looked-at <n>,
  unreached <n>, proved <n>`: the places of every class, printed or not; `unreached` counts the
  places no run reaches. `--json`: one object per line,
  `{"report":"bounds-report","file":"src/a.stv","line":12,"col":18,"package":"app","fn":"main.pairs","form":"index","why":"last-turn","op":null,"slack":null,"only_last":true,"every_run":true,"needs":"i + 1 < xs.len()","copies":1,"hits":1}`.
  A value that is not known, or that the class does not have, is `null`. `needs` is the missing fact
  in the words of the source line, `copies` the instances that have the check, `hits` those of them
  with this `why`. The last line is `{"report":"bounds-report","summary":true,"rows":2,"always":0,...,"proved":37}`,
  `rows` being the rows printed; with `--all` a key `built_in` after it counts those of the built-in
  packages. The output is the same for every `STAVE_THREADS`.

  Not listed: a check of a `vec.Vec` method in `std` that traps by a call (`get_ref`), and the
  checks of kernels.

- `stave trap-report [PKG_DIR] [--target T] [--json] [--all] [--unknown] [--kind K]`: lists every place
  where the code of the root package (`--all`: of every package) can still trap. It refuses no program
  and changes no build. Target, errors, warnings, and exit codes are as for `stave bounds-report`, but
  a place of E0226 is a row with class `always` here and no error; an unknown K is exit 2. The rows
  come from the pass that decides `without(trap)`: a fn has a row, itself or through its callees, if
  and only if `without(trap)` refuses it. Arithmetic that the witness checker accepts as never failing
  is no place; its check stays in the code.

  There are three sorts of rows:

  - **A place of its own**: an instruction that can trap. `x / y` is a place of kind `div-by-zero` and,
    signed, a second one of kind `overflow`. A `requires` that some call does not prove is a place with
    `entry`: the fn itself does not trap by it, its callers do.
  - **A call** with a trap out of the package behind it: of a fn, a fn value, or a `dispatch fn`, a drop,
    or a `spawn`. A trap of the package's own fns is not told again where they are called. Also a call
    whose `requires` is not proved, and a fn on a call cycle. `at_call` has the kinds whose panic message
    names this place, `inside` the kinds whose message names a place behind the call. Drops of one type
    in one fn are one row, at the first of them. So are the ends of its `scope`s, which call
    `runtime.thread.scope_join`: it traps when a thread cannot be joined.
  - **A fn** (`--unknown` only): the kinds it can trap with, itself (`own`) and in all (`reach`); if it
    has none, why the report does not look at it.

  A row of the first two sorts is one place of the source, one form, and one kind, whatever the number of
  instances of its fn: it has the first class of the table that one of them has. `copies` counts the
  instances that can still trap there, without those whose check the prover removed.

  | Kind | The trap |
  |---|---|
  | `bounds`, `overflow`, `div-by-zero`, `unwrap`, `contract` | the panics of LANG.md of these names |
  | `assert` | `debug.assert`, `clamp` with `lo > hi`, and the runtime's own tests ("cannot create thread") |
  | `poisoned` | a lock whose holder trapped |
  | `out-of-memory`, `stack-overflow`, `unsupported-cpu`, `deadlock` | depend on the machine and not only on the program: counted apart |
  | `foreign` | an `extern` import, which may do anything its `without` does not exclude |
  | `other` | a fn of the runtime whose code the call graph does not show |

  Forms of a place: those of `stave bounds-report`, `add`, `sub`, `mul`, `neg`, `shl`, `shr`, `div`,
  `rem`, `clamp`, `requires`, `ensures`, and `trap` (the runtime's own `panic.trap`). A range with
  `..=`, or with a constant start above 0, has a place of form `slice` and kind `overflow` too. Forms of a call: `requires`, `call`,
  `value`, `drop`, `spawn`, `dispatch`, `cycle`, `trap`.

  | `why` | Meaning, besides those of `stave bounds-report` |
  |---|---|
  | `always` | every run that reaches the place fails there |
  | `weak` | the known bound is too wide: the right side of `-` may be `slack` + 1 above the left one, the amount of a shift `slack` + 1 past the last bit |
  | `tested` | a fact about an operand is known, but it does not decide this |
  | `counter` | the result goes back to the loop variable it was made from |
  | `no-fact` | nothing is known about the operands |
  | `unproven` | a clause the prover did not show |
  | `stated` | the source asks for it: `debug.assert`, `unwrap`, `expect` |
  | `unclassed` | the check was changed after it had a class |
  | `not-looked-at` | nothing asked whether it can fail: all calls but the stated ones, vector operations with an amount or divisor that is no constant, and the forms the prover does not look at |
  | `guarded` | the facts here show that it can not fail, but the check stays. Not audited |
  | `by-type` | as `guarded`, by the types and constants of the operands alone |
  | `unreached` | the facts here show that no run comes to it |

  `always`, `last-turn`, and `weak` places are printed, those that fail in every run first; `--unknown`
  prints all rows. `--kind K` leaves out the rows without kind K, so `--unknown --kind K` prints all of
  one kind. No flag changes a count.

  Human: `<file>:<line>:<col>: <fn>: <kind> <form> <why>: <the reason in words>[; needs <fact>][; left to
  the callers][; a run prints the place of the caller][; in <hits> of <copies> instances]` for a place,
  `<file>:<line>:<col>: <fn>: <form> <why>: traps at this place: <kinds>; traps inside: <kinds>; by <fn>
  -> <fn>[; one row for all drops of the type in this fn][; in <copies> instances]` for a call, with
  `traps at this call or at the last one before it` where the place may differ; the chain leads to the
  fn that traps with the first kind. Lines `trap-report: ...` follow: per kind the places, the
  calls, the fns, and the places of every class, per operator the same; calls by form; the fns that can
  trap, and how many `without(trap)` would refuse if the traps of the machine were allowed, then also the
  `guarded` and `by-type` places proved, then also the stated traps and contracts allowed; one line
  `not looked at` for each thing the report leaves out, zeros too; the checks of the report on itself;
  last the number of rows not printed.

  `--json`: one object per line. A place or a call has the keys of `stave bounds-report`, then
  `"kind":"bounds","entry":false,"place":"here","at_call":[],"inside":[],"to":{},"chain":[]`; `kind` is
  `null` for a call. `place` says where the message points: `here`, `caller` (a test in a fn that reports
  the place of its caller, a call in a built-in package), `may-differ` (this call or the last one before it: a value, a drop, a spawn,
  the end of a `scope`, a `dispatch fn`, a clause, a call that comes back to the program), `null` (only
  `inside`). `to` names for each kind the fn that traps with it, `chain` the fns from the call to the first of them
  (`drop_glue T`: the drop of a value of type T). A fn is
  `{"report":"trap-report","fn_row":true,...,"fn":"main.f","can_trap":true,"own":["bounds"],"reach":["bounds","unwrap"]}`,
  or `"can_trap":null,"not_looked_at":"no-instance"` (`kernel`, `other-target`, `import`,
  `import-without-trap`, `no-checked-body`). With `--unknown`, arithmetic that the witness checker accepts is
  `{"report":"trap-report","proved_row":true,...,"fn":"main.f","form":"sub","kind":"overflow"}`, once for each place and
  kind: no place of the report, in no count, and a run that traps there is a fault of the compiler. The last line has
  `"summary":true` and every count.

  `checks` in the summary must be 0 in every program; another number is a fault of the compiler:
  `unexplained` (the pass says trap, no row does), `extra` (the reverse), kinds a fn reaches without a row,
  traps and classes without a row, rows without a fn or a place.

  Not looked at, with a count: generic fns without an instance; kernels; fns of other targets; `extern`
  imports; `unsafe` marks, where a bad access is no trap; code the call graph does not show; closures
  without code of their own; the arm of a condition the compiler decides; the depth of the stack of a fn
  on no cycle. Without one: the start of the program and of a thread, the line a `dispatch fn` writes when
  it is traced, faults that arrive as a signal, and on `wasm32` a copy of 4 GiB or more. `runtime_fns`
  names the fns of the runtime that can trap though `without(trap)` takes them, `unseen_calls` the calls
  it does not see.

  In a program for Linux these are the allocator's `try_alloc`, `try_realloc`, and `free`. Their code has
  checks the prover does not remove (the index of a size class), and none of them fails unless a caller
  broke the obligation of an `unsafe` (a block given back twice, or with another size or alignment) or
  overwrote the heap's own tables: safe code can do neither. `free` is let through for good: counted as a
  trap it would make `without(trap)` refuse every fn that drops a `vec.Vec`. What can fail in a right
  program is told: `alloc` counts as a trap, `try_alloc` and `try_realloc` give null, also for an
  alignment that is no power of two, and a start or a join of a thread counts as a trap. With
  `allocator m;` the code of `m` runs in place of the three, and a trap in it is not told.

- `stave unsafe-report [--json] [--std] [--table FILE] [PATH..]`: lists the `unsafe` markers of
  source files. It reads text with the compiler's lexer and checks nothing: no package, no types,
  no imports. A `PATH` is a file or a folder (default `.`), searched for `.stv` files; hidden names
  and symbolic links are skipped. `--std` adds `std/` and the runtimes of the library, named from
  its root (`std/vec.stv`). Files are in path order, markers in source order, and a file counts
  once.

  Each marker is one line: `<file>:<line>:<col>: <kind> in <fn> [<primitive>]: "<text>"`, the text
  as the source writes it. `<kind>` is `block`, `expr`, `fn`, `impl`, `trait`, or `extern`; a marker
  on an item names the item (`fn S.m`, `impl for S`), and `[..]` needs `--table`. Then the safe fns
  that trust their caller, `<file>:<line>: <fn>: <how>, line <n>`, one line per parameter:
  - `text`: the text of a marker in the body names the caller, or `this fn's obligation`;
  - `pointer <param>`: a parameter whose type holds a raw pointer, and a marker in the body;
  - `number <param>`: an int parameter that becomes an address: it is the first term of a sum or a
    product cast to a raw pointer inside a marker, in this fn, in a fn it is given to, or in a method
    that reads it from a field;
  - `index <param>`: an int parameter that is an offset or a length of `mem.add`, `mem.at`,
    `mem.slice`, `mem.str_from` and their kin, or a later term of such a cast, inside a marker, in
    this fn or in a fn it is given to, and nothing before it tests the number: no comparison, no
    `requires`, no slice index, no `-` that traps;
  - `<struct>.<name>: field`: no fn but a `pub` field with a raw pointer in a struct that is no view,
    which any code can set.

  This is a search in the text, not a proof: no line means that nothing was found. It resolves a
  `type` only in its own file, takes any comparison for the right one, and does not follow a number
  through a tuple, an enum, a slice, an int field that is an index, the result of most calls, or a
  fn of a file without `unsafe`.
  The last line counts the markers, the different texts, the lines (a block counts its lines, every
  other marker one), and the files.

  `--table FILE` sorts each marker into a primitive of a table like
  [tables/unsafe-core.toml](tables/unsafe-core.toml): the one whose name and a colon start the text,
  else the one that lists the file (a name ending in `/` lists a folder, and the longest name wins),
  else, when several do, the one whose `default` names the file or `<file>:<kind>`. A marker with no
  primitive shows `[? <reason>]`. A name before a colon that is no primitive is such a reason,
  unless `words` of the table lists it. One row per primitive follows: its markers, its number in
  the table, different texts, lines, the lines of code of its `core` files, and its side.

  `--json`: one object, `{"markers":[{"file","line","col","kind","fn","lines","primitive",
  "problem","text"}],"trusting":[{"file","line","fn","how","param","at"}],"primitives":[{"name",
  "sites","limit","texts","lines","core","outside"}],"total":{"sites","texts","lines","core",
  "files"}}`, one array element per line; `primitive`, `problem`, and `param` only when there is one.
  Exit 0; 1 when a file has a lexical error (named on stderr; its markers may be wrong); 2 for a bad
  flag, a file that cannot be read, or a table that cannot be read.

- `stave explain EXXXX [--json]`: prints the entry of a code from the registry tables
  (`compiler/src/generated/diag_templates.stv`, built from [diagnostics.toml](diagnostics.toml)); it
  reads no package and needs no library. stdout: `<code>: <severity> (<area>)`, `rule: <rule>`,
  `location: none` for a location-less code, one `hole <name>: <kind>` line per hole (a
  `text-literal` hole: `, one of "a", "b"`), then per shape a blank line, `base shape` or
  `case <name>`, and indented `message:`, `label at <role>:`, `fix (<applicability>):` (`fix
  (<applicability>, preserves <p>):` when the shape states `preserves`),
  `edit at <role>:` (the replacement quoted), and `help:` lines. In these templates a hole is written
  `<name>` and braces are literal. A retired code prints `<code>: retired` and `rule:` with its rule less the `retired: ` lead. `--json`:
  one object,
  `{"code","retired","rule","severity","area","located","holes":[{"name","kind","choices"}],
  "shapes":[{"case","message","labels":[{"at","text"}],"fix":{"description","applicability",
  "preserves","edits":[{"at","replacement"}]},"help"}]}` on one line (`preserves` only when the
  shape states it), templates as the registry writes them
  (`{name}` a hole, `{{` and `}}` literal braces), `fix` and `help` absent for a shape without
  one, and a retired code only `code`, `retired`, `rule`. `--compiler auto|cpu|gpu` is accepted
  (changes nothing); `-h`/`--help` prints the line `usage: stave explain EXXXX [--json] [--compiler auto|cpu|gpu]` and
  exits 0; an unregistered or malformed code is a usage error (exit 2, nothing on stdout, also
  with `--json`): ``stave: `E9999` is not a registered diagnostic code`` and the usage hint line.

- `stave check --suggest[=SEL]`: after a check with no error, the suggestion classes of `SEL` run
  and print their suggestions (severity `suggestion`, [suggestions.md](suggestions.md)) after the
  other diagnostics; with an error, none is printed. `SEL` is a comma list of `promises`, `all`,
  and suggestion codes (`E15xx`); a bare `--suggest` selects every suggestion but the promises
  (edits to what a fn promises its callers: E1508), which come only by name, with `promises`, or
  with `all`. Suggestions never change the exit status, and a selection without a class (a bare
  `--suggest` today) costs nothing. The value is given inline only
  (`--suggest=promises`); another word is a usage error, as is `--suggest` on `build`. A
  suggestion's facts come from the `stave effects` route: a program that route refuses, or with
  a recursion it reports, gets none, and is checked as without `--suggest`.

- `stave fix [PKG_DIR] [--dry-run] [--suggest[=SEL]] [--class CODES] [--target T]
  [--diagnostics human|json]`: checks the program as `stave check` does (with `--suggest[=SEL]`,
  with those suggestions) and applies the fixes whose applicability is `exact` and whose
  `preserves` is unsaid or `all`, in rounds, in memory. A round takes the diagnostics in their
  printed order and applies each one's edits together, unless one of them is outside the root
  package's files or overlaps an edit taken before it in the round, its own fix's included (same
  start, or intersecting ranges): those wait for a later round. A round whose check has an
  error takes only the fixes of errors: a warning's or a suggestion's rests on facts of the whole
  program, which a later stage decides without the bodies that have errors. The program is
  checked again after each round, and its errors (code, file, span, the spans moved by the
  round's edits, and the stage that reports each) must be among those before it, unless they come
  from a stage after the earliest error of the check before the round (that stage skipped the
  bodies with errors), or from the parse or later and start in text that check's parser did not
  read (after the token an item's syntax error stopped it at, to the item's end; an item it did
  not parse after its first token): a round that adds another one (any stage, after a check
  without errors) is an internal error that names the new errors; the others are uncovered, not
  made. `--class CODES` (comma-separated registered codes, each with an exact fix; another is a
  usage error) applies only the fixes of those codes; a suggestion code in it turns its
  suggestions on. When the last check has errors and fixes of warnings or suggestions (of those
  codes) wait for a check without them, stderr says so (human): `stave: not applied while the
  program has errors: E1411 (2 fixes), ...`. The rounds stop at a check with no fix left to apply; one still left after 8
  rounds without shrinking the text skipped after a syntax error is an internal error (a fix that
  does not remove its diagnostic). Then each changed
  file whose text was in the `stave fmt` layout before is formatted again (another keeps its
  layout and line endings), and the program is checked once more if that changed a file (unless
  the fixes uncovered errors: then the files keep the rounds' text). Before anything is written,
  each changed file (a symlink's target, the link left as it is) is checked: one that is
  read-only, has other hard links, another user owns, or another loaded path also names (a
  symlink to it: its text in that module was not checked) is refused, exit 2, naming it, and no
  file is written. The changed files are written each to a temporary file beside it, with its
  mode, and renamed over it only when all are written and each has the group of the file it
  replaces (else exit 2, no file changed): a write that fails changes no file, and a rename that
  fails names the files already replaced. Messages name files by their paths in diagnostics. With `--dry-run` nothing is written and stdout gets a unified
  diff per changed file (`--- a/<path>`, `+++ b/<path>`, hunks with three lines of context; paths
  as in diagnostics). stderr: the diagnostics of the files on disk, so of the last check when the
  fixes are written and of the first one otherwise (`--dry-run`, an internal error), as `stave
  check` prints them, then (human) `stave: applied <n> fixes to <m> files in <k> rounds for
  <target>` (`would apply` with `--dry-run`): the facts the fixes rest on are those of that
  target; then, when the fixes uncovered errors, `stave: the fixes uncovered errors an earlier
  error kept from being checked: E0000 at path:line:col, ...` (with `--dry-run`, positions in
  the fixed text). Exit status: that of the check whose diagnostics are printed (0 or 1); 2 for a usage
  or I/O error; 3 for a printer self-check failure, no convergence, or a round that adds an error
  (nothing is written then).

- `stave fmt [PKG_DIR | FILE...] [--check]`: rewrites each source file in the canonical layout
  (`compiler/src/pretty.stv`). Only `--check` and `-h`/`--help` are accepted. Only whitespace
  changes: tokens and comments are kept in order, so the result parses to the same AST, and
  formatting it again changes nothing. An argument is a file, or a directory standing for every
  `.stv` file below it (hidden directories and symbolic links are skipped, files in `paths.cmp`
  order, duplicates visited once); no argument means the current directory. A file with any lexical
  or syntax error is left unchanged and its diagnostics go to stderr (exit 1); the other files are
  still formatted. `--check` writes nothing, prints the path of each file that would change on
  stdout, one per line, and exits 1 if there is one. A path that cannot be read or written is
  exit 2; a printer self-check failure is exit 3.

- `stave ir VERB ...`: works on IR text ([checked-ir.md](checked-ir.md), syntax
  [ir-text.ebnf](ir-text.ebnf)). The target, mode, and level come from the file's header. Input
  loading follows checked-ir.md "Loading" steps 1–5 (`FILE:LINE:COL: error: MSG` and
  `FILE:LINE: verify: MSG` on stderr, at most 100 in steps 1–3 and step 5, exit 1). An unreadable
  FILE or invalid flags exits 2; a refused witness or post-removal / phase verifier/audit failure is
  exit 3.
  - `check FILE`: loads (including bounds audit below level `opt` and proven-check removal on
    `lowered` input), prints nothing, exits 0.
  - `fmt FILE`: prints the canonical text of the loaded module on stdout, at FILE's level.
  - `elide FILE`: requires a `lowered` FILE (non-`lowered`: exit 2) and prints the canonical
    `checked` text on stdout (`claim` lines and `@<inst>.u` entries included).
  - `opt [--passes=base|full] [--dump=inline] [--dump-phase=PHASE] [--verify-phases] [--off LIST] [--limit NAME=N]... FILE`:
    runs the release passes of [opt-passes.md](opt-passes.md), `full` (default, rule P1) or `base`
    (rule P3), on a `release checked` FILE, canonicalized before the first round, and prints the
    module at level `opt` on stdout in the file's form (preserving the stack section). `--dump=inline`
    prints decision tables (`--passes=base`: usage error); `--dump-phase=PHASE` prints after that phase:
    `inline`, a stop inside the last clean-up (`tidy load slot mem scalar unroll unswitch hoist loops
    load2 slot2 mem2 scalar2 site`, opt-passes.md H7), `clean`, `inlineR` or `cleanR` for round `R` (a round that is not run:
    usage error), `base`, `proved`, or `late` (all but `base`, `proved`, and `late` require `--passes=full`; `proved`
    prints the module with the proofs of the audit applied, `late` the one behind the whole late step; the bounds audit
    reads neither);
    `--off LIST` reads the file LIST and switches the phases of the merged body off for its fns: one `@ID` per
    line in the order of the module, as `--dump=off` writes it (another line: exit 2; `--passes=base`: usage
    error); `--verify-phases` verifies every phase of every
    round (`FILE: internal error: <phase>: @<inst>: MSG`, exit 3 on failure); `--limit NAME=N`
    overrides `[limits]` (`opt.toml`) subject to opt-passes.md K3 (`rounds=0`: usage error).
  - `build FILE [-o OUT]`: loads FILE (promoting `lowered` with `whole = true`), requires `main`,
    refuses `gpu-sm86` and the SVE targets (exit 2), runs `base` passes when `release checked`,
    builds `be.stack` bounds if present, lowers via `x64.module` / `a64.module` / wasm, and links atomically to
    `OUT` (default `./<file stem>`, with `.exe` for a Windows target).
  - `emit [ROOT] [--release] [--target T] [-o FILE]`: compiles `ROOT` as `stave build` does through
    removal of proven checks (for target T, `--release` mode; no ELF generated) and prints level
    `checked` IR in emit form (with `stack` section) to FILE or stdout; prints nothing on non-0 exit.

Post-opt bounds audit (level `opt` of checked-ir.md "Loading" step 5, where inlining may have removed
call summaries and `&` param fields): accepts from the body alone a `get`/`set` constant index at or
past array length (traps `Bounds`, opt-passes.md P4); a loop bound (`cbr` condition unwrapping
`not` to `k < n`, `n > k`, or `k <= m < n` / `k < m <= n` / `k < m == n`) whose index is `u64`
constant `k` or proved below `m` and `n` is a slice length; a reload index from the same field path
(through no `UnsafeCell`) from a `slot` or `&T` param with a dominating earlier `load` and no
potentially writing op on a path from that `load` to the reload that does not pass it again; and a
block-param + constant index when length is fixed above and every incoming edge proves
`arg + const < len`. An access needs no guard when it never runs: a trapping int op (`add`,
`sub`, `mul`, `div`, `rem`, `shl`, `shr`, `neg`) that traps on every run precedes it in its block
(its operands are int constants, or its second one is a constant 0 of `div` / `rem` or a constant
shift amount that is too large); or no path from the entry reaches its block without passing such
an op or along an edge of a `cbr` whose condition never takes it (a compare of two int operands that
fold to constants, or `lt`, `le`, `gt`, `ge` with one such operand that no value of the other's
type meets, or that every value meets); or the facts that hold at the access contradict each other
(`i + 1 <= 0`).

Planned commands (exit codes as above):

- `stave grammar [--format ebnf|lark|gbnf]`: print grammar generated by `tools/ll1gen` from
  `contracts/grammar.ebnf`.
- `stave caps-report [PKG_DIR] [--json]`: reachable OS capability classes per package (`fs mem
  thread proc exec time random signal net`, `ffi`).
- `stave lowering --target T [--op OP]`: print lowering-class table.

Common flags come after the subcommand (`stave build --release`, not `stave --release build`):

- `--target T`: `x86_64-linux[-v2|-v3|-v4]`, `aarch64-linux[+sve|+sve2]`, `aarch64-none`,
  `aarch64-macos`, `x86_64-windows`, `aarch64-windows`, `wasm32` / `wasm32+simd128`, or `gpu-sm86` ([gpu-program.md](gpu-program.md); never a default). Default: host
  baseline (`-v2` or plain NEON).
- `--features F,...` (planned): add CPU features beyond baseline.
- `--all-fns` (`build`): the roots of a `--release` build and of a `kind = "lib"` build are those of
  a debug program build ([checked-ir.md](checked-ir.md) "Instance root set"): every non-generic fn
  of the package and its dependencies, whether or not anything calls it, stays in the output, also
  when all its calls are inlined. No unreachable fn is removed from the module or the object. Code
  that only an unused fn has is compiled, so it can stop a build that succeeds without the flag (a
  fn a library cannot hold, say). Without `--release` a program build is unchanged by it. Exports
  stay the `extern "C"` fns. With a value or twice, exit 2; `stave check` refuses it (exit 2).
- `--alloc-check` (`build`, `run`): device allocator checks ([gpu-program.md](gpu-program.md)); without
  `--target gpu-sm86` exit 2 `--alloc-check needs --target gpu-sm86`; with a value or twice, exit 2.
  Not built yet: with `gpu-sm86` the build is refused at `codegen` (exit 2).
- `--names` (`build`): keep function names in a `--release` image. On `wasm32` they are the
  standard `name` custom section, after the data section: subsection 1 only (function names, no
  local names), one entry per function index in increasing order. A Stave fn is named by its
  checked-IR path ([checked-ir.md](checked-ir.md); generic instances and closures share their fn's
  path); imports by their path too; generated adapters append `#import` (the wrapper of an
  import), `#export` (an `extern "C"` export trampoline), or `#thunk` (an indirect-call thunk) to
  it; the helpers are `__stave_fmod32`, `__stave_fmod64`, `__stave_fma32`, `__stave_fma64`, and
  `_start`. A debug wasm32 image (no `--release`; `build`, `test`, `ir build`) always carries
  the section; a `--release` one only with `--names`, and without it is byte-identical to a build
  that has no such flag. On native targets the flag is accepted and does nothing yet (ELF symbols are
  planned under it). With a value or twice, exit 2; `stave check` refuses it (exit 2).
- `gpu-sm86` link: the device image goes into the host shim `gpu-shim-<version>`, taken from
  `$STAVE_SHIM_DIR` when set (no fallback), else `<prefix>/lib/stave/` beside the compiler, else built
  (release, for `x86_64-linux` on any build host) from the library directory's `runtime-gpu/shim`.
  A built shim is cached in `$XDG_CACHE_HOME/stave/gpu-shim/` (else `$HOME/.cache/stave/gpu-shim/`;
  each must be absolute; `STAVE_SHIM_CACHE=0` turns the cache off), one file
  `gpu-shim-<version>-<32 hex digits>` per key: the compiler executable (device, inode, size,
  modification and change times; its bytes when it runs from a memory or deleted file; a file system with
  no real change time (sshfs, vfat) or a restored snapshot can give a stale hit, a shim built by another
  compiler, which `STAVE_SHIM_CACHE=0` avoids), the shim target, and the absolute path and text of every source
  and manifest of the shim build (std, runtime, `runtime-gpu/shim`). The cache is not consulted
  when `$STAVE_SHIM_DIR` is set or an installed shim is found. An entry holds the shim and a
  checksum of its name and bytes; it is used only if the directory is a directory and the entry a
  regular file (neither a symlink), both owned by the user and writable by no one else, and the
  checksum matches; else it is a miss. Only the final directory is checked, not its parents: a parent
  owned by another user can swap the directory after the check, which lets it serve only entries of this
  user that pass the checks above (never another program's shim; nothing runs from the cache) and
  place or delete `gpu-shim-` files in the directory it names. A miss, or a cache that cannot be read or
  written, costs a rebuild, with no message; except that a directory that exists but is a symlink, is
  not owned by the user, or that group or others can write, disables the cache with one warning on
  stderr per process (`stave: warning: GPU shim cache <dir> is disabled: <why> (<fix>, or set
  STAVE_SHIM_CACHE=0)`, `<fix>` being `replace it with a directory` for a symlink, else `fix its owner
  or mode`; none under `--diagnostics json`, whether the build succeeds or fails). An entry is written to a fresh temporary file,
  `fsync`ed, and renamed into place; a hit refreshes its modification time (a failure is ignored); each
  store keeps the 8 most recently used entries (stored or hit, by modification time) and removes the
  cache's temporary files older than one hour. A missing, unreadable, or invalid shim is exit 2 (`stave:
  missing GPU host shim: <path> (…)`, `stave: cannot read GPU host shim <path>: <OS error>`, `stave:
  invalid GPU host shim <path>: <why>`); exit 3 only when embedding into a valid shim fails.
  `--timings` shows `shim` (finding or building it, in bytes) before `link`. `stave test` and
  `stave ir build` link no `gpu-sm86` executable (exit 2; `ir build` refuses at its target check:
  ``stave: target gpu-sm86: only `stave build` and `stave run` link a gpu-sm86 executable``; `test
  --target gpu-sm86` refuses before building: ``stave: target gpu-sm86: `stave test` links no gpu-sm86
  executable, so it cannot run tests on it; run a device program with `stave run --target gpu-sm86`,
  or run the device conformance cases with `stave test` and no `--target`).
- `--compiler auto|cpu|gpu` (planned for GPU daemon): select CPU vs resident GPU compiler. Probe
  failures report E1302/E1303/E1304, memory estimates report E1301.
- `--dump=STAGE[,STAGE...] --dump-dir DIR`: writes `DIR/STAGE.txt` per stage (`tokens items ast
  strings names sigs kinds types mir flow borrow lir ir opt off late diags stats map`). `--dump` without `--dump-dir`,
  or `--dump-dir` without `--dump`, is a usage error (exit 2), and so is `--dump=opt`, `off`, or `late` without
  `--release`. `off` lists the fns whose phases the last run of the optimizer had switched off (opt-passes.md H5), one `@ID` per line
  in the order of the module, none when it ran once. `late` is the canonical text of the module the backend gets, behind the late step
  (H6); where that step does not run it equals `opt`. `map` requires `stave build` on an AArch64 or x86-64 target other than Windows, without `--lib` (exit 2 otherwise;
  with `--lib`: `stave: --dump=map is not supported with --lib`) and writes
  `DIR/map.txt` in `stave.map 1` format ([a64-map.md](a64-map.md)). Formats and order: [stage-gates.md](stage-gates.md); `lir`, `ir`, and `opt` are the
  IR text at levels `lowered`, `checked`, and `opt` of [checked-ir.md](checked-ir.md). Missing/unrun
  requested dump stages fail with exit 2.
- `--diagnostics human|json`: JSON emits one object per line following `diagnostics.schema.json`.
- `--timings`: per-stage wall time and throughput on stderr, in execution order, naming the
  compiler (`compiler: cpu` or `compiler: gpu (<device>)`), `total`, and under `--diagnostics json`
  one `{"kind":"timings",...}` line. The counts are of what the run did: a check or a build leaves
  out the library bodies its program can not reach, while a `--dump` run takes every body.
- Scalar emulation of `unavailable` operations uses `emulate { }`; every class U op prints
  `emulated: <file>:<line>:<col>: <op> on <type> (<target>)` before the summary line.
- Stack bounds of a CPU executable print after `emulated:`: `stack: main: <n> bytes`, plus per
  thread entry `stack: spawn at <file>:<line>:<col>: <n> bytes` / ``stack: thread `<fn>`: <n> bytes``,
  or `unbounded (<why>), [run] stack <n>[ + <m>] bytes`. A library prints one line per export, in source order:
  ``stack: export `<name>`: <n> bytes``.
- `--cache DIR` (planned): incremental build cache.

**Summary line** (printed by `build` and `check` when they exit 0 or 1, except under `--diagnostics
json` or shebang scripts; a build that stops with exit 2 or above (a refusal, a usage error, a failed
`gpu-sm86` shim link, an output that cannot be written, an internal error) prints no summary line
and no `emulated:` or `stack:` lines; `--timings` still prints):
- `compiled on CPU in <n> ms`
- `compiled on GPU (<device>) in <n> ms` (planned)

**`[compiler]` config and daemon** (planned, [resident-protocol.md](resident-protocol.md)):
`$XDG_CONFIG_HOME/stave/config.toml` `[compiler]` keys `gpu_mem` (default `"50%"`) and `idle_exit`
(default `"30m"`), overridden per project in `stave.toml`. `stave daemon status|stop|evict [PKG_DIR]`.
GPU diagnostics range E13xx (`E1301` device memory estimate vs `heap_max`, `E1302` no usable GPU,
`E1303` unsupported target with `--compiler gpu`, `E1304` C-link inputs with `--compiler gpu`).

**Shipped library**: built-in `std` and `runtime` (or `runtime-wasm` for wasm32) are read from the
first of: (1) `$STAVE_STD_DIR` when non-empty (must hold `std/core.stv` and `runtime/`, else exit 2);
(2) `<stave install>/lib/stave/` (parent of the directory holding the `stave` binary); (3) the nearest
ancestor of the binary's directory holding `Cargo.toml` and `std/core.stv` (repo root).

**Environment**: the variables the compiler and the programs it builds read. A variable not listed
here is not read.

| Variable | Read by | Effect |
|---|---|---|
| `STAVE_STD_DIR` | every command that loads `std` | The library directory (above) |
| `STAVE_JOBS` | `stave test` | Default of `-j` when it is a count from 1 to 4096; the width of the conformance runner is the smaller of it and the CPU count |
| `STAVE_TEST_TIMES`, `STAVE_TEST_VERIFY_LINK` | `stave test` | `1` turns on the extra output of `stave test` above |
| `STAVE_THREADS` | `effects`, `loops`, `fix` | Validated only: a count from 1 to 4096 (or blank) is accepted and has no other effect; any other value is exit 2 |
| `STAVE_GPU_RUN` | `stave test` (conformance cases under `gpu/run/`) | `1` runs those cases on the device unless `CUDA_VISIBLE_DEVICES` is set and empty; every case of the conformance run then runs one at a time. Otherwise each is reported `not run` |
| `CUDA_VISIBLE_DEVICES` | `stave test`; every built `gpu-sm86` program | Set and empty: `STAVE_GPU_RUN` is off, and a program finds no device. `gpu/run-nodev/` cases run with it empty |
| `STAVE_SHIM_DIR`, `STAVE_SHIM_CACHE` | `build`, `run`, `test` for `gpu-sm86` | The host shim directory and the shim cache switch (below) |
| `XDG_CACHE_HOME`, `HOME` | `build`, `run`, `test` for `gpu-sm86` | The shim cache directory (below); an unset or relative value is skipped |
| `TMPDIR` | `test` with `--runner`; a build for macOS or Windows | The directory of the temporary program file handed to the runner, and of the linker's input and output (default `/tmp`) |
| `STAVE_LLD` | a build for macOS or Windows | The linker, `ld64.lld` or `lld-link`, or the folder that holds it; not set: `PATH` |
| `STAVE_CPU`, `STAVE_DISPATCH_TRACE` | every built program except wasm32, at start | Remove CPU features from the dispatch decision; trace each dispatch pick ([intrinsics.md](intrinsics.md) "CPU feature detection") |
| `STAVE_GPU_HEAP_MAX`, `STAVE_GPU_TIMINGS` | every built `gpu-sm86` program, at start | The heap cap of one run; run-time timings at exit ([gpu-program.md](gpu-program.md) "Environment") |
| `STAVE_SHIM_TEST_HW_STACK` | every built `gpu-sm86` program, at start | Test hook: a decimal count of bytes (up to 2^32 - 1) replaces the per-thread hardware stack bound; any other value is ignored |

**Build model**: packages are distributed as source and compiled whole (`stave.toml` + `src/main.stv`
or `src/lib.stv`, module path = file path). Dependencies `[dependencies]` and `[target.T.dependencies]`
merge by exact triple and arch table (`x86_64-linux` / `aarch64-linux`), level-specific taking
precedence. `[run] stack` (default `"8MiB"`, min `"4KiB"`, E1203 otherwise) sets stack size for
unbounded/cyclic call stacks; a build that writes a C library refuses `[run]` in its root package
(E1002 `lib-run`). `[lib]` (`host`, `panic`,
`stderr`, `stack`) describes the C library of a `kind = "lib"` package ([native-lib.md](native-lib.md)).

**C libraries**: `[target.<T>.link]` gives a module of the package the shared library its
`extern "C"` imports come from: `zlib = "libz.so.1"` for `src/zlib.stv`, `"db.sqlite" = ".."` for
`src/db/sqlite.stv`. The key is the module path without the package name, quoted when it has a dot;
the value is the name the system's loader gets, unchanged. One module takes C functions from one
library. A module without an entry takes them from the system library, `libc.so.6` on Linux,
`/usr/lib/libSystem.B.dylib` on `aarch64-macos`, or `kernel32.dll` on the Windows targets; so does a program without a manifest.
The tables merge as `[target.T.dependencies]` do, and each package has its own. Only the Linux,
`aarch64-macos`, and Windows targets have C libraries. On a Windows target the value is the file name of a DLL with its ending and
without a folder (`"user32.dll"`), and capital letters in it count as small ones; `kernel32.dll` has no function of the C
library: `strlen` is in `ucrtbase.dll`. The system checks the names when the program starts, not the build. Invalid entries are E1002 `link-*`, and one symbol
from two libraries is E0812 `two-libraries`.

## Bootstrap and pinned seed

Every build of `compiler/` starts from a pinned `x86_64-linux` `release` binary named by
`tools/seed/SEED` (never a binary checked into git), managed through `tools/ci-step/run.sh seed`
(`tools/ci-step/seed.sh`):

- **`tools/seed/SEED` format**: plain text `KEY VALUE` lines (`format 1`, `target x86_64-linux`,
  `mode release`, `sha256`, `bytes`, `xz-sha256`, `url`, `source HEX40` of `compiler/` + `std/` +
  `runtime/`, `parent HEX64|none`, `ddc HEX40|none`, `ddc-seed HEX64|none`).
- **`seed fetch`**: prints verified seed path on stdout (`$STAVE_SEED` or cached under
  `$XDG_CACHE_HOME/stave/seed/<sha256>` / `$HOME/.cache/stave/seed/<sha256>`), verifying
  `xz-sha256`, `sha256`, and `bytes`.
- **`seed verify [release] [debug]`**: runs `seed -> A -> B -> C` in `PATH=/bin:/usr/bin` and
  requires `B == C` byte-for-byte.
- **`seed make --tag TAG [--from FILE] [--ddc]`**: builds fixed point `start -> A -> B -> C`
  (`B == C`) from clean `compiler/`, `std/`, `runtime/`, writes `.xz` asset to `target/seed/make/`,
  and updates `tools/seed/SEED`.
- **`seed verify-rotation`**: validates parent chain and `old_seed -> A -> B == new_seed` against
  `$STAVE_SEED_BASE` (default `origin/main`).
