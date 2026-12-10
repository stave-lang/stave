# Contract: CLI additions for stage1 (extends [cli.md](cli.md))

| Flag / command | Meaning |
|---|---|
| `--compiler auto\|cpu\|gpu` | `auto` (default): stage1 if a usable GPU and a matching stage1 image exist, otherwise stage0. `gpu` without a usable GPU → E1302, exit 1. `cpu` always runs stage0 |
| `--dump=STAGE,...` `--dump-dir DIR` | Stage dumps ([stage-gates.md](stage-gates.md)), implemented identically by both compilers |
| `stave daemon status\|stop\|evict [PKG_DIR]` | Show or stop the resident stage1 daemon, or drop its sessions for one package root ([resident-protocol.md](resident-protocol.md)). Run `stave daemon stop` before GPU benchmarks: an idle daemon still holds device memory |
| `-V` / `--version` | Only as the first argument, as for stage0 (anywhere else it is an unknown flag, exit 2); the arguments after it are ignored, and an argument that is not UTF-8 is still exit 2. Prints `stave <version> (stage1)` and a newline on stdout, exit 0, nothing on stderr: stage0's line with its own name in the parentheses. `<version>` is the workspace version, the same number stage0 prints; stage1 takes it from `stage1/src/generated/version.stv`, which the `gen` step writes from `[workspace.package] version` in the root `Cargo.toml` |
| `--timings` | Adds `compiler: gpu (stage1, <device>)`, `compiler: cpu (stage0)`, or `compiler: cpu (stage1)` (the stage1 binary run directly), and per stage `ms`, `items`, `rounds`, `fallbacks`. Fallbacks are the number of times a stage left its parallel path for a slower one, always on the device (dense lexer rerun, chunk-local error re-parse, forward-backward SCC, warp worklist, match-task split) |

**`stage1 ir check|fmt|elide FILE`** (the stage1 binary's IR text verbs, run directly; `stave ir`
stays stage0's): load FILE as `stave ir` does ([checked-ir.md](checked-ir.md) "Loading" steps 1–5:
lines, structure, verification, bounds audit below level `opt`, canonical numbering, and at level
`lowered` the removal of proven checks via isolated witness validation, non-generic refuted
`E0215`/`E0217`/`E0218` contract/call errors, and post-removal verification + audit) with stage1's
IR library (`stage1/ir`). `fmt` prints the canonical module's text at FILE's original level
(`lowered` stays `lowered`) on stdout. `elide` requires a `lowered` FILE (refusing non-`lowered`
input with exit 2) and prints the resulting canonical `checked` IR text on stdout (`claim` lines
and `@<inst>.u` entries included). Input faults print as for `stave ir`
(`FILE:LINE:COL: error: MSG`, `FILE:LINE: verify: MSG`, at most 100 in steps 1–3 and step 5) and
exit 1; an unreadable FILE, a bad command line, or a non-`lowered` FILE given to `ir elide` exits
2; a refused witness or post-removal verifier/audit failure is an internal compiler error and exits
3. The stage1 IR gate (`tools/ci-step/run.sh stage1-ir-gate`) holds `fmt` to stage0's printed text
byte for byte, `elide` on every dumped `lir.txt` to stage0's `ir.txt` byte for byte, and `check` to
stage0's verdict (including the bounds audit) on mutated text; a stage0 run behind those texts that
ends in an internal compiler error or a crash fails it.

**`stage1 fmt [PKG_DIR | FILE...] [--check]`** (the stage1 binary's source formatter, run
directly; `stave fmt` stays stage0's): [cli.md](cli.md) `stave fmt`, byte for byte. The same
layout (the rules of `crates/stave-syntax/src/print.rs`, carried by `stage1/src/pretty.stv`), the
same files in the same order (an argument is a file, or a directory standing for every `.stv`
file below it, hidden directories and symbolic links below it skipped; none means `.`; files in
Rust's `Path` order, a path given twice once), the same stdout (`--check`: each file that would
change, one per line), the same diagnostics on stderr for a file with a lexical or syntax error
(left unchanged, the others still formatted), and the same exit codes: 0 done, 1 a file refused
or (`--check`) listed, 2 a bad command line or a path that cannot be read or written (the run
stops there), 3 a result that fails the printer's self-check (it parses without diagnostics to the
same tokens, AST, and comments; the run stops there). The command line is stage0's for `fmt`:
`--check` is the only flag (given twice, or as `--check=V`: exit 2), `-h`/`--help` prints a
usage line, an unknown flag or `--` is exit 2. Messages are stage0's with `stage1:` for its
`stave:` (stage0's usage hint line included); OS errors print as Rust's `io::Error` does
(`No such file or directory (os error 2)`). An argument that is not UTF-8 is exit 2 (`argument N
is not valid UTF-8`, N its position); a directory entry whose name is not UTF-8 is skipped.
The stage1 fmt gate (`tools/ci-step/run.sh stage1-fmt-gate`) holds both runs, `--check` and
writing, to stage0's stdout, stderr, exit status, and written bytes over every `.stv` file of
`std`, `runtime`, `stage1`, `tests`, and `bench`, and the written trees to a fixed point.

**`stage1 loops [PKG_DIR] [--target T] [--json] [--all]`** (the stage1 binary's loop-classification
report, run directly; `stave loops` stays stage0's): [cli.md](cli.md) `stave loops` over stage1's
front end, with `--target T` (default `x86_64-linux`) selecting the target's package tables,
`needs(...)` availability, and baseline SIMD widths (an unsupported target exits 2). Prints one row
per loop of the root package (`--all`: of every package) in canonical `(file, offset)` order, then
the `loops:` summary line (`--json`: `{"summary":true,...}`), with the same forms (`chunk`, `range`,
`element`, `iter`, `while`, `loop`), classes (`chunk`, `ready`, `blocked`, `sequential`, `unread`),
lane-check reasons, `call` details, indexed `sources`, and `folds`. `-h`/`--help` prints a usage
line and exits 0; messages start `stage1:` where stage0's start `stave:`; error diagnostics go to
stderr (in `--json` or human form) with nothing on stdout and exit 1; bad arguments, missing or
invalid root/library paths exit 2, and an unsupported signature const form is refused (the
`sigs` refusal of `stage1 build`, exit 2); internal errors exit 3.

**`stage1 effects [PKG_DIR] [--json]`** (the stage1 binary's effect report, run directly; `stave
effects` stays stage0's): [cli.md](cli.md) `stave effects`, byte for byte. The program is checked
as `stage1 check` does for the host's baseline target (`x86_64-linux` or `aarch64-linux`, as
stage0), with `trap` read from the checked IR of every node, and the report is
printed from the effect sets the pass stored: the same rows (one per fn and closure of the root
package and its dependencies outside `std` and `runtime`, a generic fn once per instance, a fn the
call graph specializes on fn values once), order, text, and JSON form. `--compiler auto|cpu|gpu`
is read as for stage0 and changes nothing. With error diagnostics before the effect pass they go
to stderr and stdout stays empty (exit 1); deny-clause violations (E1401, E1403) and later errors
follow the report on stderr (exit 1). A report stage1 cannot give (a call graph that is not whole:
a user generic type, impl, or method, ...) is refused: nothing on stdout, `` stage1: `effects` is not implemented yet
for this program: REASON `` on stderr after any error diagnostics, exit 2 with or without errors. A run whose
diagnostics may be short of stage0's (a call cycle stage0 may reject that the recursion checks do
not word, a call whose callee it does not resolve, a graph cut, ...) or that `stage1 check`
refuses (a body error without its diagnostic, a body MIR building cannot judge, a module the IR
verifier rejects) is refused as `stage1 build|check` refuses it: the same line after any error
diagnostics, exit 2 with or without errors. A possibly missing warning (E1411) is such a reason only next to an error: like
stage0's, `effects` prints warnings only then. A refused run (exit 2 or 3) prints no report on
stdout, whatever the reason. Bad arguments, a missing or invalid root or library path,
and a program stage1 cannot check yet exit 2; messages start `stage1:` where stage0's start
`stave:`; internal errors exit 3. `-h`/`--help` prints a usage line and exits 0.

**`stage1 dup [PKG_DIR] [--target T] [--all] [--min-size N] [--json] [--baseline FILE |
--write-baseline FILE]`** (the stage1 binary's duplicate detector, run directly; `stave dup` stays
stage0's): [cli.md](cli.md) `stave dup`, byte for byte. Checks the program as `stave check` does,
lowers every fn instance with a checked body to canonical `lowered` IR, groups fns by exact and
up-to-`Self` duplicate forms (`stage1/ir` `form`: `same_code` callee fixpoint, closures included,
conflicting generic fns and `test fn`s excluded, default `--min-size 5`, `--all` keeping built-in
classes), and collects re-declared `const`s and `const` aliases (`stage1/src/dup.stv`). `--json`,
`--baseline FILE`, and `--write-baseline FILE` exclude each other; `-h`/`--help` prints a usage
line; messages use the `stage1:` prefix as `stage1 fmt` does; exit codes are 0 ok / baseline
written, 1 compile diagnostics or new duplicates not in `FILE`, 2 bad command line / I/O /
unsupported target, 2 a refusal (an unsupported signature const form or a program the lowering
does not take: one refusal line, as `stage1 build` names the stage), 3 internal compiler error.

**`stage1 explain EXXXX [--json]`** (the stage1 binary's registry lookup, run directly; `stave
explain` stays stage0's): [cli.md](cli.md) `stave explain`, byte for byte, for every code of the
registry (live and retired), in both forms. It reads no package and needs no library; the text is
built from the tables of `generated/diag_templates` (the rule and area of each code included). The
command line is stage0's for `explain`: `--json` and `--compiler auto|cpu|gpu` (read, changes
nothing) are the only flags, `-h`/`--help` prints stage0's usage text on stdout and exits 0, a
missing, malformed (not `E` and four digits, so also lower case), or extra code, an unknown or
other flag, a repeated flag, and `--` are exit 2 with stage0's message. A well-formed code the
registry does not hold is exit 2, `stage1: `EXXXX` is not a registered diagnostic code` on stderr.
Messages start `stage1:` where stage0's start `stave:`; an argument that is not UTF-8 is exit 2
(`argument N is not valid UTF-8`, N its position). The explain gate (`tools/ci-step/run.sh
stage1-explain-gate`) holds stdout, stderr (`stage1:` read as `stave:`), and exit status to
stage0's over every code of the registry in both forms, and over the negative command lines.

**`stage1 ir opt [--passes=base|full] [--dump=inline] [--dump-phase=inline|clean|base]
[--verify-phases] [--limit NAME=N]... FILE`** (the stage1 binary's optimizer, run directly; `stave ir opt` stays
stage0's base passes): loads FILE with stage1's IR library (checked-ir.md "Loading" steps 1–3 and step 5, the bounds audit below level `opt`);
the header must say `release` and level `checked` (exit 1 otherwise). FILE's module is made
canonical (checked-ir.md "Canonical module") before the first round. It runs the release passes
of [opt-passes.md](opt-passes.md), `full` (the default: rule P1) or `base` (rule P3), and prints
the module at level `opt` on stdout in the file's form: the stack section of an emit-form file is
printed unchanged, so `stave ir emit --release`, `stage1 ir opt`, `stave ir build` builds with
the front end's stack bounds.

- `--dump=inline`: prints the decision tables (opt-passes.md "The `inline` dump") on stdout
  instead of the module. With `--passes=base` (no decision runs) it is a usage error.
- `--dump-phase=P`: prints, instead of the output, the canonical module after phase P of the
  last round, at level `opt` and in the file's form: `inline` after the expansion, `clean` after
  the clean-up, `base` after the base passes (the output itself). A phase that `--passes` does not
  run is a usage error.
- `--verify-phases`: stage1's IR verifier also runs on the canonical module after every phase of
  every round, not only on the module printed (the output, or the `--dump-phase` module).
- `--limit NAME=N`: for this run, the `[limits]` entry `NAME` of `opt.toml` (`threshold`, `cap`,
  `call_saved`, `slot_callee`, `slot_caller`, `rounds`) is the decimal `N` (opt-passes.md K1);
  for goldens and tuning sweeps. A value that breaks opt-passes.md K3, or `rounds=0`, is a usage
  error.

Faults in FILE print as for `stave ir` and exit 1; an unreadable FILE or a bad command line
(an unknown flag or value, `--dump` with `--dump-phase`) exits 2. A verifier fault in a phase's
output is a compiler bug: `FILE: internal error: <phase>: @<inst>: MSG` on stderr (`<phase>` one
of `inline clean base`; `@<inst>: ` names the fn the fault is in, and is absent for a fault outside
every fn), nothing on stdout, exit 3.

**`stage1 ir build FILE [-o OUT]`** (the stage1 binary's IR build verb, run directly): loads FILE
with stage1's IR library (`checked-ir.md` "Loading" steps 1–5: at level `lowered`, canonicalizes,
removes proven checks with `whole = true` promoting the module to level `checked`, reports
non-generic refuted `E0215`/`E0217`/`E0218` contract/call checks with exit 1, and runs post-removal
verification + audit with exit 3 on failure), checks that FILE names `main` (checked before target,
exit 1 if missing), refuses non-x86-64 targets (exit 2), runs the base release passes (`base`:
`opt.base`, `canon`, and the stage1 verifier; exit 3 on verifier fault) when the module is
`release checked` (either loaded as `release checked` or promoted from `release lowered`), builds
`be.stack` bounds when a stack section is present (with `fn_nodes` extended for `@<inst>.u` entries
and permuted into canonical order), lowers via `x64.module`, links a static x86-64 ELF64 executable
(`obj.elf.link`), and writes it atomically with mode `0755` (via `io.write_file_atomic`, ignoring
the process umask) to `OUT`, default `./<file stem>` (refused unless one plain path component not
starting with `-`). Exit codes: 0 built and written; 1 IR text / verification / bounds-audit /
refuted-contract fault or missing `main`; 2 bad command line, unreadable FILE, unwritable or
invalid `OUT`, unsupported target, or unlowerable program construct; 3 internal compiler error
(refused witness, post-removal or `base` verifier/audit fault, missing lowering, backend/link
failure). The gate `tools/ci-step/run.sh stage1-be-gate irbuild` holds `stage1 ir build` to `stave
ir build`'s exit status and ELF bytes byte for byte across `lowered`, `checked`, and `opt` inputs,
and `tools/ci-step/run.sh stage1-opt-gate` builds `stage1-fast` with it.

**`stage1 ir emit [ROOT] [--release] [--target T] [-o FILE]`** (the stage1 binary's emit verb, run
directly; `stave ir emit` stays stage0's): [cli.md](cli.md) `stave ir emit` over stage1's
pipeline. ROOT (default `.`) is compiled as `stage1 build` compiles it, with its diagnostics,
refusals, and exit codes (`E0108` without `main`, exit 2 for a library root or a program stage1
does not lower yet), through the removal of proven checks; no release pass runs (`--release` sets
the mode). The module, the one `build` goes on to compile, is printed at level `checked` in the
emit form ([checked-ir.md](checked-ir.md) "Levels and forms"), its stack section the one `build`
attaches (`lw_stack`), to FILE (created or truncated) or stdout. A run that does not exit 0
prints no text and writes no FILE. The command line is stage0's for `ir emit`: `--release`,
`--target T`, `-o FILE`, each at most once; another flag of stage0's is `` `stave ir` does not take
FLAG ``, any other `unknown flag`, a second ROOT `unexpected argument`, all exit 2, messages
prefixed `stage1:`. The targets are those of `stage1 build`; an `aarch64-*` target is lowered as
`stage1 check` lowers it (no code is generated). The gate `tools/ci-step/run.sh stage1-be-gate
stack` compares the text with `stave ir emit`'s per corpus root and target in debug, and in release
for every fourth root in the corpus order (paths in byte order, whatever the locale): byte for
byte, and apart the gate form and the stack section. It fails on a gate-form difference; on a stack
section whose `node` lines are not numbered 0, 1, .. or whose `edge` ends or `nodes` row entries
name no node; on a `runstack` / `truncated` line or a sequence of `nodes` keys (in fn order) unlike
stage0's; and on a stack section from which `stave ir build` does not build the bytes it builds
from stage0's text. Each of the last two admits a capped list of known jobs, and a listed job that
became equal or is not compared fails. A program stage0 compiles that stage1 refuses because the
IR verifier rejects its lowered module fails, and the count of other exit-2 jobs is exact. The gate
also runs the roots stage0 rejects that stage1 accepts or does not lower
(`be-gate/emit-rejects.txt`, capped) and fails when a root's set of statuses other than 1 changes.

**`stage1 build|check [PATH] [--release] [-o OUT] [--target T] [--dump=STAGE,... --dump-dir DIR] [--diagnostics human|json] [--timings]`**
(the stage1 binary's package and single-file compiler drivers, run directly; `PATH` defaults to
`.`): runs package/source discovery (reading `$STAVE_STD_DIR` or adjacent `std/` and `runtime/`),
lexing, item cutting, parsing, name resolution, signatures, kinds, type checking, MIR building,
borrow checking, call graph + recursion checks, `E0108` (`no_main` for non-library `build` roots
with no prior errors, checked before unchecked body refusals), selective
effects lowering + checks (`diag_effects`; a call graph with a call whose callee it does not
resolve gives no answer for them nor for the recursion checks: exit 2, a `typeck` refusal; a graph
cut at stage0's instantiation limits, a `typeck` refusal, at stage1's own node budget, a `callgraph`
refusal). The recursion checks decide once whether stage0 may report E1402 / E1409 that they
do not word: a call cycle with an unmarked fn, closure, or `spawn` body they give no diagnostic
for. Where stage0 surely reports one (a decided cycle, or one holding a closure, a `spawn` body,
or a user fn not marked `rec fn`) no effect or contract code is reported and the rank check does
not run; either way, without errors, the program is refused, never accepted (exit 2,
`` stage1: `recursion` is not implemented yet for this program: a call cycle stage0 may reject,
without its diagnostic ``). Where E1411 (a `rec fn`, generic or not, on no call cycle) may be due
and the recursion checks do not word it, the program is refused too (exit 2, `` stage1:
`recursion` is not implemented yet for this program: a `rec fn` stage0 may warn is on no call
cycle, without its warning ``). On x86 targets, where the inherited-feature check (E0704 cases
`inherited` and `drops`) refuses a caller (stage0 may reject it by a code stage1 does not word
there), the run's diagnostics may be short of stage0's: the program is refused whatever else was
printed, exit 2 on every command, the diagnostics stage1 has, then one refusal line, for the
reason naming the earliest stage (below; a tie to the first found) (a contract clause whose E0211 answer is not decided, `` stage1: `typeck` is not
implemented yet for this program: a contract clause stage0 may reject, without its diagnostic ``;
a recursion message not worded, an effects pass with no answer, a lock-rank
note at a site not known, an unresolved call, a cut graph, this check: `` stage1: `inherited`
is not implemented yet for this program: a call whose instance's features stage0 may reject,
without its diagnostic ``, then the E1411 warning not worded). Lock-rank checks (`ranks`) run
before full lowering
(`lw.lower_mode`, omitting unreachable `own` roots under `--release`) so semantic errors always win
over unsupported lowering refusals. Any body ending in `mir.S_INTERNAL` exits 3 unconditionally.
Without error diagnostics other than E0108 (which stage0 says only after a complete check), on
`check` and `build` alike, `mir.S_UNSUPPORTED` (`borrowck`), `mir.S_UNKNOWN` (`mir`; `typeck` for
a body the checker did not check or left a type or kind unknown in: it may hold a type-check
code), unevaluable
signature const-eval (`!sigs_ok`, `sigs`), and a body the type checker marked bad without a
diagnostic (a code stage1 does not report yet, `typeck`; not lowered: `lir`, `ir`, `opt`
suppressed) exit 2; with other errors the command line exits 1 on them (a body stage0 leaves silent,
a user of an item dropped for a syntax error, looks the same). A lowering refusal names the stage
of its reason: a body or layout marked bad (`error ...`) `typeck`, a body without MIR (`mir ...`)
`mir`, any other `lower`. A refusal line is always exit 2, also after errors. `--dump` writes requested stages
(`tokens`, `items`, `ast`, `strings`, `names`, `sigs`, `kinds`, `types`, `mir`, `flow`, `borrow`,
`lir`, `ir`, `opt` with `--release`, `diags`) after emitting rendered diagnostics; `ir` and `opt`
omit the `stack` section, unavailable/suppressed files are removed, and an unsuppressed unrun stage
reports exit 2. `check` dumping no stage past `lir` stops at canonical `lowered` IR. For
`build` (and `check` dumping `ir` or `opt`): verifies `lowered` IR (a module the verifier
rejects is refused, not built: exit 2, `` stage1: `typeck` is not implemented yet
for this program: IR verifier: MSG ``), promotes via proven-check removal
(`bfindings.remove_proven_checks` with `whole = true`, updating `fn_nodes` for `@<inst>.u` clones
and canonical order), verifies `checked` IR, runs full `--release` passes + post-opt bounds audit
(`ir_cmd.full_pass` + `baudit`), refuses `aarch64-*` codegen targets after dumps/IR passes
(exit 2), attaches stack bounds (`lw_stack`), and emits + links a static x86-64 ELF64 binary
(`be.stack` + `x64.module` + `obj.elf.link`), written atomically with mode `0755`
(`io.write_file_atomic`) to `OUT`, default `./<pkg.name>` (package) or `./<file stem>` (single
`.stv` file). `build` refuses `kind = "lib"` packages, C-linking / called `extern "C"` imports, and
invalid default output names without `-o` (exit 2); `check` skips codegen and allows `aarch64-*`
targets and libraries, rejecting `-o` (exit 2). stage0's other `build` flags (`--features`,
`--compiler`, `--cache`, `--alloc-check`, and `--watch` for `build`) are a usage
error naming `stave build` / `stave check` (exit 2); any other flag is an `unknown or unsupported
flag`. CLI accepts a trailing bare `--` (while `-- ARGS`
remains exit 2), prints `run \`stage1 --help\` for usage` on usage errors, and uses exit codes:
0 ok, 1 diagnostic errors, 2 CLI usage / I/O / refusal, 3 internal compiler error (`d.bad`,
borrowck convergence failure, `mir.S_INTERNAL`, lowering fault, post-removal verifier/audit or
backend/link failure). The self-host gate `tools/ci-step/run.sh stage1-selfhost-gate` builds
`stage1_0` -> `stage1_1` -> `stage1_2` in both debug and `--release` modes (`timeout 1800`) and
requires byte identity `cmp -s stage1_1 stage1_2`, matching stage0 dumps and runtime output plus
matching `--release` `opt.txt` against `stage1 ir opt 0/ir.txt`.

The post-opt bounds audit is the audit of checked-ir.md "Loading" step 5 on the module at level
`opt`, which the full passes reach by inlining calls and substituting arguments for params: the
call summaries and `&` param fields its facts read may be gone there. At level `opt` only it also
accepts, each from the body alone: a `get` / `set` index constant at or past the array length (it
traps `Bounds` where it stands, opt-passes.md P4); a loop bound (`cbr` whose taken or untaken
condition unwraps `not` to `k < n` or `n > k`, or `k <= m < n` / `k < m <= n` / `k < m == n`)
whose index is a `u64` constant `k` (or non-negative value proved below `m`) and `n` a slice's
length; an index that is an int `load` read again, when an
earlier `load` of the same address dominates it and no op on any path between may write memory
(the address a field path, through no `UnsafeCell`, from a `slot` or a `&T` param; like the field
facts of a `&T` param, this assumes no other thread writes there meanwhile: such a write, which
only `unsafe` code can make, is a data race and outside the proof); and an index that is a block param plus
a constant, when the length is fixed above the block and every edge into it passes an argument
that plus that constant the facts prove below the length at the end of the edge's source.

`build` and `check` print stage0's summary on stderr after the diagnostics, in stage0's order, also
when the run found errors: with `--timings` the timings text (`compiler: cpu (stage1)`, one line
per stage that ran, `total`; with `--diagnostics json` one `{"kind":"timings",...}` line instead,
with `"compiler":"cpu (stage1)"`), then the `emulated:` lines, the `stack:` lines of a build that
produced an executable, and `compiled on CPU (stage1) in <n> ms`; with `--diagnostics json` only
the JSON timings line. The `emulated:` and `stack:` lines are stage0's for the same program and
target. The stages are stage0's, in this order: `read lex items parse intern resolve typeck
borrowck`, and for a build or a `check` that lowers (`--dump=lir|ir|opt`) `lower`; for a build
`codegen link`. A stage is printed only if it ran: `lower` times the lowering, `codegen` the
emission, `link` the stack tables and the link; `borrowck` has the bodies the type checker found
no error in, or, where a body's error state is not decided, the bodies the checker visits. `rounds`
and `fallbacks` are left out (this binary has no parallel rounds).

**`stage1 run [PATH [ARGS...]] [--release] [--target T] [--diagnostics human|json] [-- ARGS...]`**
(the stage1 binary's build-and-run, run directly; `stave run` stays stage0's): builds PATH as
`stage1 build` does (same diagnostics, refusals, and exit codes 1, 2, 3; the executable is named
as `build` names it and refused the same way, but no file is written), then runs the image from
memory (`std.process.run_image`: an anonymous memory file, `execve` of `/proc/self/fd/N`) with
argv `NAME ARGS...`, this process's environment, working directory, stdin, stdout, and stderr,
and no time limit, and exits with the program's status (`128 + n` when signal `n` ended it).
`ARGS` are stage0's: the words after PATH that are not flags, then everything after `--`. A
target this CPU cannot run is E1001 (exit 1) before anything is built; an `aarch64-*` target is
refused with exit 2 as `build` refuses it. stage0's other `run` flags (`--interp`, `--features`,
`--compiler`, `--dump`, `--dump-dir`, `--timings`, `--cache`, `--alloc-check`, `--runner`) are a
usage error naming `stave run` (exit 2). No `compiled on`, `stack:`, or `emulated:` line is
printed; a program that cannot be started is `stage1: cannot run the program: <OS error>`, exit 2.

**`stage1 test [PATH] [--release] [--target T] [--filter S [--exact]] [--input N] [--timeout S]`**
(the stage1 binary's test runner for a directory of tests, one package, or one `.stv` file, run
directly; `stave test` stays stage0's): stdout, the conformance and `test fn` reports, and exit
codes are [cli.md](cli.md) `stave test`'s, byte for byte, wherever stage1 compiles a test as stage0
does. First the conformance runner over PATH
([conformance-annotations.md](conformance-annotations.md), every annotation and `expected.*`
file): stage0's discovery (a symbolic link below the root is no test; a test whose path is not
UTF-8, which stage1 cannot open, is `not run` under its lossy name, counted neither negative nor
positive), malformed rules and messages, pass rules, and report lines, with
stage1 building each test (`stage1 build`, `stage1 check` under `CHECK-ONLY`, lexing and parsing
alone under `PARSE-ONLY`), debug unless `ARGS --release`, for its `TARGET`s or else `--target` or
the host baseline, and running a run test's binary from memory in the test's base directory.
`ARGS` takes `--release` and `--compiler cpu|auto` (selecting no compiler: the runner is the
compiler); any other flag fails the test (`harness: ARGS ...`). `RESOURCE-LIMIT` and
`INTERP-REPORT` have no effect, as in `stave test`. A test is `ok` only when stage1 has checked
everything stage0's verdict rests on, and `not run` only for a gap of stage1 itself. The runner's
`check` (`CHECK-ONLY`) refuses where `build` does: a body the type checker marked bad without its
diagnostic (`typeck`) or one MIR building cannot judge (`mir`, or `typeck` where the checker left
it unjudged). A body marked bad with no error
diagnostic in its source is a `typeck` gap whatever other errors the run has (a body stage0
leaves silent for using an item dropped for a syntax error or a failed import looks the same to
stage1, and counts too). So is a `const` or `static` marked bad that reaches, through the names
its item and the items it reaches use, another declaration that failed (marked bad, or a const,
static, type alias, or field whose type has an error): its mark may stand for that one's error,
which no diagnostic in its own source words. Every refusal reason is checked before the errors exit:
the runner's build or check refuses even with errors (its diagnostics still observed), where the
command line exits 1 on errors other than E0108 unless the run's diagnostics may be short of
stage0's (refused on every command, above); of several reasons every command says the one naming
the earliest stage; on a tie a `typeck`, `sigs`, `borrowck`, or `mir`
reason of a body or signature before the reasons of the run's diagnostics being short (above),
those before a `lower` refusal of the run, each list in the order found. An `inherited` reason said beside a body the
borrow checker did not judge (a `mir` or `borrowck` gap, also where the command line with errors
does not say its line) is said as `typeck`, its reason kept. A lock-rank graph cut names `typeck`
at stage0's instantiation limits, `callgraph` at its own node budget. The stages a refusal names
are a closed list, in rank order: `resolve`; `sigs`, `typeck`, `recursion`, `inherited`,
`callgraph` (rank of `typeck`); `borrowck`, `mir` (rank of `borrowck`); `effects`, `lower`,
`codegen`, `link` (rank of `lower`). A line of the refusal form naming any other stage is no
refusal: it is judged as every other exit 2. A build stage1
refuses, whose last line is `` stage1: `<stage>` is not implemented yet for this program: ... ``
(exit 2: a stage stage1 lacks for this program, where stage0 goes on), stopped before that stage,
and fails only where the failure is certain, with the line `` (stopped before `<stage>`, not
implemented yet) ``, which adds stage0's `; these codes are final` when a final code is missing: a
diagnostic stage1 printed that the test does not expect is `unexpected:` at any stage (stage1
prints none stage0 does not, and the refused stage only adds codes); an expected one stage1 did
not print is `missing:` only for a code of a stage before it (stage0's code-to-stage table, at
most through `borrowck`: final, as in stage0's rule for its own refused builds; under
`inherited`, which runs after borrowck, borrowck's codes are final too). Otherwise the test is
`not run ...: needs <stage> (not implemented yet)`, never passed, even a negative test whose
every annotated code is final. Either result then has one indented `missing, not final:
<severity> <code> at <file>:<line>` line per expected diagnostic not final that stage1 did not
print (in key order), and last the refusal's reason, `compiler: <message>`. Every other exit 2 is
a failure, judged
as stage0 judges a compiler exit 2 (`compiler: <message>`, `compiler exit 2, expected N`); a
library root has no `fn main` there, as in stage0's test pipeline. For a target stage1 builds no
code for, all that stage1 can run runs first: an AArch64 `TARGET` test is checked and built as any
other, so only one that needs code is `needs codegen`; a `gpu-sm86` test, for which stage1 has no
front end, is lexed and parsed (a `PARSE-ONLY` test is judged in full) and judged as a build
refused before `resolve`, never passed: a code that differs fails it, else it is `needs resolve`. A directory that is no package runs each of its tests in a child
process, sequentially in name order: the stage1 executable itself (`/proc/self/exe`, started with
this argv[0], environment, and working directory) as `stage1 test PATH --case NAME [--target T]
[--timeout S]`, which runs PATH (a package or a `.stv` file) as the one test NAME, with no `test
fn`s and no filter, and prints its result lines and `conformance:` line; a child that ends without
that line fails its test (`harness: stage1 exited with status N without a report`). Builds are not
time-limited. Then, for a package, its `test fn`s: the package is lowered once with every `test
fn` a root (the debug or `--release` root set, with the release passes under `--release`); each
`test fn` of the root package that `--filter` selects, in canonical decl order, is linked as its
own executable (with parameters: through its input caller, one process for its inputs, `--input
N` alone) and run from memory with the package directory as working directory, stdin `/dev/null`,
and its output captured, killed after `--timeout` seconds (default 60, `0`: no limit). Result
lines (`ok`, `FAILED ... (exit E)`, `TIMEOUT`, the stdout and stderr tails, `input N:` and
`replay:` lines, `note:`), the `test fns:` summary, and the `--input` selection errors are
stage0's; the exit status is the worse of the two parts (3 > 1 > 2 > 0). Diagnostics of the `test
fn` build are reported only through the conformance line (exit 1). Refused with exit 2 (stage0
runs them): an `aarch64-*` `--target`, `--` and stage0's flags `--runner`, `--features`,
`--compiler`, `--dump`, `--dump-dir`, `--diagnostics`, `--timings`, `--cache`, `--alloc-check`. A
target this CPU cannot run builds every test and reports it `not run` (E1001). Messages use the
`stage1:` prefix; no `compiled on` line is printed. The gate `tools/ci-step/run.sh
stage1-run-test-gate` holds `stage1 test` to `stave test`'s stdout and exit status on
`stage1/prims/seq`, `stage1/obj`, `stage1/x64`, the gate's own packages, a corpus of its own that
uses every annotation and `expected.*` file, and conformance directories, and `stage1 run` to
`stave run`'s stdout and exit status on conformance run programs; `tools/ci-step/run.sh
stage1-corpus-diff` compares the two on every directory of `tests/conformance` by test: a test
whose whole result (its result line and every detail line) differs from stage0's, and a directory
whose summary line or exit status differs, must be listed, with stage1's, in
`tools/ci-step/stage1-corpus-known.txt`, and every listed one must still differ; the list only
shrinks (`STAVE_BLESS=1` rewrites it, never past its `cap`, which it must have).

**Commands that stage1 does not provide**: `stave unsafe-report`, `stave lowering`, and `stave daemon`
always run in stage0, whatever `--compiler` says. They compile no program and print no summary line.
`stave fix` checks in stage0 too (its rounds check edits that are not written yet); it takes no
`--compiler` and prints no summary line. So does `stave run --interp` (the interpreter runs a
module with the borrow side table, which stage0 lowers).

**Summary line** (always printed by a compiling command, except under `--diagnostics json`):
- `compiled on GPU (stage1, NVIDIA RTX A6000) in 412 ms`
- `compiled on CPU (stage1) in 412 ms`: the stage1 binary run directly (`stage1 build`, `stage1 check`)
- `compiled on CPU (no usable GPU: <reason>)`, where `<reason>` is one of `stage1 image missing`,
  `no NVIDIA driver`, `no device`, `compute capability 7.5 < 8.6`, `daemon not reachable`, or
  `out of device memory`
- `compiled on CPU (--compiler cpu)`
- `compiled on CPU (target <T> not supported by stage1)`, e.g. `target aarch64-linux`
- `compiled on CPU (C linking not supported by stage1)`

**Selection under `auto`** (client side, before any `Build` is sent):
1. Probe in the order of [cli.md](cli.md) (authoritative): target supported by stage1
   (code-generating commands `build`, `run`, `test`; not AArch64 in v1) → the package links no C
   objects (its declared C-link inputs) → stage1 image present with this build id →
   NVIDIA driver loads and reports a device → compute capability ≥ 8.6 → daemon reachable or
   startable. The first failing step is the reason, and no stage1 work starts. Under `--compiler
   gpu` the same steps report E1303, E1304, and E1302, so E1303 comes before E1302.
2. Memory (after a passing probe): estimate = the E1301 formula applied to the package's total
   source bytes (the `size` fields of `Build.files`). If estimate > `heap_max` (from `HelloOk`; with
   no daemon running, the value a new daemon would get: `[compiler] gpu_mem` resolved against free
   memory) → stage0 with reason `out of device memory`. Under `--compiler gpu` no such probe runs:
   the build goes to stage1, which reports E1301 after lexing with the exact estimate.

Once a `Build` is sent, every failure is a diagnostic or exit 3, never a stage0 run.

**`[compiler]` config**: `$XDG_CONFIG_HOME/stave/config.toml` (default `~/.config/stave/config.toml`),
table `[compiler]`, keys `gpu_mem` (bytes such as `"24GiB"`, or a percentage of free device memory
such as `"50%"`; default `"50%"`) and `idle_exit` (duration such as `"30m"`; default `"30m"`). A
`[compiler]` table in the project's `stave.toml` overrides the user file key by key. The values take
effect when a daemon starts. A running daemon keeps its values (`stave daemon status` shows them);
`stave daemon stop` applies a change at the next build.

**`stave daemon status`**: exit 0. Not running: one line `daemon: not running`. Running: these lines,
in this order (`key: value`, one space after the colon):

```text
daemon: running
build id: 3f2a9c0d17e4b852
pid: 41733
device: NVIDIA RTX A6000 (cc 8.6)
heap_max: 25769803776 bytes
heap_used: 1073741824 bytes
sessions: 2
idle: 12 s
gpu_mem: 50%
idle_exit: 30m
socket: /run/user/1000/stave/stage1-3f2a9c0d17e4b852.sock
log: /run/user/1000/stave/stage1-3f2a9c0d17e4b852.log
```

`pid` comes from `SO_PEERCRED` on the socket; the other values from `StatusOk`.

**`stave daemon evict [PKG_DIR]`**: drops every session of that package root (default: the current
package). The next build of it is a clean build in a warm daemon (how compile times are
measured). Exit 0, also when no daemon or session exists.

**Diagnostics (new range E13xx, GPU compiler)**: registered in the shared registry,
[diagnostic-codes.md](diagnostic-codes.md). Each is a diagnostic, so the exit code is 1. "No
location" means the diagnostic has no `primary` span and sorts first ([diagnostics.schema.json](diagnostics.schema.json)).

| Code | Location | Rule | Fix |
|---|---|---|---|
| E1301 | none | project needs more device memory than the daemon may use (estimate after lexing: needed vs the daemon's `heap_max`, bounded by free memory from `mem_info`, [host-channel.md](host-channel.md)). Shows needed and available bytes | "use `--compiler cpu`, raise `[compiler] gpu_mem`, or free GPU memory (`stave daemon stop` frees the daemon's own)" |
| E1302 | none | `--compiler gpu` but no usable GPU (the reason as in the summary line) | "use `--compiler auto` or `--compiler cpu`; or make the GPU usable (<reason>): install the NVIDIA driver, check the device, or reinstall Stave with the GPU compiler image"; for compute capability below 8.6, "use `--compiler auto` or `--compiler cpu`: stage1 needs compute capability 8.6 or higher" |
| E1303 | none | `--compiler gpu` with a code-generating command (`build`, `run`, `test`) for a target stage1 does not support (AArch64 in v1). `stave check` is not affected: it runs the target-independent stages in stage1 for any target | "use `--compiler auto` or `--compiler cpu`: stage0 builds this target" |
| E1304 | the package's first C-link input in `stave.toml` (or the first `extern "C"` import block if none is declared) | `--compiler gpu` and the package links C objects (through mold/lld), which stage1 v1 does not support. `stave check` is not affected. Under `auto` such packages go to stage0 before stage1 starts, judged from the declared C-link inputs (summary reason `C linking not supported by stage1`); the C-link mechanism itself is still open (LANG.md §8) | "use `--compiler auto` or `--compiler cpu`: stage0 links C objects" |

A device-side panic of the compiler is exit code 3 with the device panic report, and no artifact is
written ([resident-protocol.md](resident-protocol.md) "Errors").

## Bootstrap and pinned seed

Once stage0 is absent, every build of `stage1` starts from a pinned `x86_64-linux` `release`
binary named by `tools/seed/SEED` (never a binary checked into git), managed through
`tools/ci-step/run.sh seed` (`tools/ci-step/seed.sh`):

- **`tools/seed/SEED` format**: plain text `KEY VALUE` lines (`#` comments and other lines ignored),
  with required keys:
  - `format 1`
  - `target x86_64-linux`
  - `mode release`
  - `sha256 HEX64`, `bytes N`: SHA-256 and byte length of the uncompressed ELF binary
  - `xz-sha256 HEX64`, `url URL`: SHA-256 and `https:` or `file:` URL of the `.xz`-compressed asset
  - `source HEX40`: commit whose `stage1/`, `std/`, and `runtime/` the binary was built from
  - `parent HEX64|none`: SHA-256 of the seed that built this seed (`none` when built from stage0)
  - `ddc HEX40|none`, `ddc-seed HEX64|none`: stage0 commit of a matching diverse double-compile
    cross-check (`stage0 -> D0 -> D1 -> D2`, `D1 == D2 == B`) and the seed SHA-256 it verified
- **`seed fetch`**: prints the verified seed path on stdout (all other output on stderr). Reads
  `$STAVE_SEED` when set, else caches under `$XDG_CACHE_HOME/stave/seed/<sha256>` (fallback
  `$HOME/.cache/stave/seed/<sha256>`), checking `xz-sha256` on download and `sha256` and `bytes`
  on the executable ELF.
- **`seed verify [release] [debug]`**: runs `seed -> A -> B -> C` in a bare `PATH=/bin:/usr/bin`
  environment for each named mode (default: both) and requires `B` and `C` to be byte-equal.
- **`seed make --tag TAG [--from stage0|FILE] [--ddc]`**: requires `stage1/`, `std/`, and
  `runtime/` to be clean in git, builds `start -> A -> B -> C` in `release` mode (`B == C`),
  optionally verifies `--ddc` against stage0 (otherwise inherits `ddc` and `ddc-seed` from the
  previous pin), writes `target/seed/make/stave-seed-x86_64-linux-<sha8>.xz` (URL under
  `STAVE_SEED_REPO`, default `stave-lang/stave`), and writes `tools/seed/SEED`.
- **`seed verify-rotation`**: compares `tools/seed/SEED` against `$STAVE_SEED_BASE` (default
  `origin/main`). If unchanged, exits 0; if no pin exists at the base, requires `parent none`;
  otherwise requires `parent` to equal the base pin's `sha256`, `stage1/`, `std/`, and `runtime/`
  to match `source`, and `old_seed -> A -> B` to produce `B` byte-equal to the new seed.

Exit codes for `seed`: `0` ok, `1` verification or build failure, `2` bad command line.
