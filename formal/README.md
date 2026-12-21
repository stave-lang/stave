# Stave Core in Lean 4

A Lean 4 model of a first-order core of Stave, with type safety and other theorems about it.
Core Lean only: no Mathlib, no other dependencies.

## The core

Ten integer types (`usize`/`isize` distinct from `u64`/`i64`), `bool`, unit, fixed arrays
`[T; n]`; `let`/`let mut`, assignment to locals and nested elements, statement and value `if`,
`while`, `loop`, `break`/`continue`, `return`, calls, `requires`; checked, wrapping and
saturating `+ - *`, `/ %`, bit operations, `<< >> <<%`, unary `- ~ !`, comparisons,
short-circuit `&& ||`, `as`/`as%`/`as|`, array literals and repeats, bounds-checked indexing,
`.len()`.

Evaluation is a fuel-indexed interpreter. Every result is a value, one of four traps
(`overflow`, `divByZero`, `bounds`, `contract`), `stuck` (no meaning; typing rules it out) or
`timeout` (fuel ran out). Operands run left to right. An index chain `g[i][j]` is read and
written as a place, root outwards: each index is evaluated and checked before the next one runs,
and an assignment evaluates its right-hand side once every index has passed.

| Module | Content |
|---|---|
| `Syntax` | types, expressions, statements, fns, programs |
| `Ops` | integer operations over `BitVec`, traps |
| `Typing` | typing relation, every-path-returns check, well-typed programs |
| `Semantics` | values, environments, the interpreter, observable result `run` |
| `ValTyping` | run-time typing of values and environments |
| `Safety` | type safety |
| `IntOps` | integer operations and where each trap comes from |
| `Exact` | checked arithmetic is exact or traps |
| `Contract` | `requires` |
| `Fuel` | more fuel never changes a finished result |
| `Order` | evaluation order of places: which trap comes first |
| `Examples` | Stave programs as ASTs, with the result the compiled program shows |
| `Examples.Reject` | programs the core typing rejects |
| `Print` | printer to Stave tokens, parser back, round trip |

Two libraries build on the core:

| Library | Content |
|---|---|
| `Oracle` | a decidable typing checker, a seeded generator of core programs biased to edge cases, a coverage tracer, trap sites; exe `oracle` (`gen`, `selftest`) |
| `Checked` | the check-removal witness checker (`compiler/ir/src/wcheck.stv`) over a fragment of the checked IR: a mirror of its acceptance rules, a small-step semantics with traps, soundness of removing checks |

## Theorems

Safety:

- `run_safe`: a well-typed program never ends `stuck`, at any fuel.
- `eval_safe`, `evalArgs_safe`, `checkReqs_safe`, `callFn_safe`, `execS_safe`, `exec_safe`:
  the same for each interpreter function, with results of their static types and environments
  that keep their typing.
- `execS_dv`, `exec_dvs`: code the every-path-returns check accepts never finishes `normal`.
- `execS_not_brk`, `exec_not_brk`: code with no `break` for the current loop never yields one.

Fuel:

- `mono_all` and `eval_mono` .. `exec_mono`: a result that is not `timeout` stays the same at
  any larger fuel.
- `run_mono`, `run_det`, `run_stable`: two runs that do not time out agree, so a program has
  one meaning.

Integer operations (`IntOps`):

- `toZ_inRange`, `toZ_ofZ`, `ofZ_toZ`, `toZ_ofZ_emod`: the two's-complement encoding.
- `arithW_eq_ofZ`, `arithW_toNat`, `arithW_toInt`: wrapping arithmetic is the exact result
  modulo `2^bits`.
- `chk_overflow_iff`, `chk_ok`: checked arithmetic traps exactly when the exact result is out of
  range, and otherwise returns it.
- `sat_toZ`: saturating arithmetic clamps the exact result.
- `div_divByZero_iff`, `div_overflow_iff`, `rem_divByZero_iff`, `rem_overflow_iff`, `div_ok`,
  `rem_ok`, `tdivZ_tmodZ`: `/` and `%` truncate, trap on zero and on `MIN / -1`, `MIN % -1`.
- `neg_overflow_iff`, `neg_ok`: `-` traps only on `MIN`.
- `shl_overflow_iff`, `shr_overflow_iff`, `shl_ok_toNat`, `shr_ok`: shifts trap when the amount
  is outside `0..bits`; `<<` drops high bits, `>>` rounds toward negative infinity.
- `cast_exact_lossless`, `cast_wrap_emod`, `cast_sat_clamp`: `as` keeps the value, `as%` wraps,
  `as|` clamps.
- `binOp_error`, `negOp_error`, `evalUn_trap`, `evalBin_trap`, `evalCmp_no_trap`,
  `evalCast_no_trap`, `lenVal_no_trap`, `indexVal_trap`, `readAt_trap`, `writeAt_trap`: which
  operation can raise which trap.

Evaluation order (`Order`):

- `evalPath_bounds`: the first index of a place that is out of range traps `bounds`, and the
  indices after it are not evaluated.
- `eval_index_bounds_first`: `g[i][h]` with `i` out of range traps `bounds`, whatever `h`
  would do, a trap included.
- `execS_assign_bounds_first`: `x[i]..[..] = e` with `i` out of range traps `bounds`, whatever
  the later indices and `e` would do.
- `eval_index_bounds`, `eval_len_index_bounds`, `execS_discard_index_bounds`: `g[i]`,
  `g[i].len()` and `let _ = g[i];` with `i` out of range trap `bounds`.

Exactness:

- `exact_int`, `exact_cmp`: when a well-typed checked integer expression (or a comparison of
  two) evaluates to a value, that value is its result over unbounded integers.

Contracts:

- `checkReqs_true_step`, `checkReqs_false_step`: one clause holds and the check moves on, or it
  fails and traps `contract`.
- `checkReqs_ok`, `checkReqs_trap`: all clauses held, or the first failing clause is false or
  trapped itself, and all clauses before it held.
- `callFn_entry`, `callFn_contract`: a call that returns passed its clauses; a `contract` trap
  comes from a clause or from the body.
- `callFn_reqs_ok`: when every clause holds, the call is exactly its body, so dropping checks
  proved true preserves behaviour.

Programs:

- `p01_run` .. `p42_run`: each program's result, checked in the kernel by `decide`; it equals
  what the compiled program does.
- `p01_ty` .. `p42_ty`: each is well typed, so `run_safe` applies to it.
- `nNN_not_ty` for n01-n05, n07, n08, n12, n13, n14: the core typing rejects these programs,
  as the compiler does, except `n14` (`<` on `bool`), which the compiler accepts.

Printer:

- `parseExpr_printExpr`, `parseStmts_printStmts`, `parseProg_printProg`: parsing the printed
  tokens gives back the AST.
- `printExpr_injective`, `printStmts_injective`, `printProg_injective`: distinct ASTs print to
  distinct tokens.

Oracle:

- `checkProg_sound`, `checkProg_complete`, `checkProg_iff`: `checkProg` decides `ProgTy`, so
  well-typedness is decidable.
- `checkProg_run_safe`: a program `checkProg` accepts never ends `stuck`.

Witness checker (`Checked`), for a well-formed body (`WF`: not empty, no edge into block 0,
unique definitions that dominate their uses) and any behaviour of the callees:

- `checkFunc_sound`: a check the checker removes never fires; a check it refutes always fails
  when it is reached.
- `checkFunc_entry_sound`: entry rows never fire, given the pre rows.
- `checkFunc_delete`: replacing the removed checks by `nop` keeps every reachable state.
- `checkFunc_retarget`: so does rewriting each proved contract's `cbr` to `br`, when every `cbr`
  condition is a `bool` (the verifier's typing).
- `Checked/Examples`: accepted and rejected witnesses by `decide`, and runs that reach each
  removed check. `wR_accepted`, `wR_run`, `wR_unsound`, `wR_not_wf`: on a body with an edge
  into block 0, which fails only `WF`, the checker alone accepts a post row that the run from
  argument 5 breaks. The IR verifier rejects such bodies; the GPU kernel path runs the checker
  without it.

## Trusted

- The Lean kernel.
- The definitions in `Syntax`, `Ops`, `Typing`, `Semantics`, `ValTyping` and every theorem
  statement. Proofs are checked; statements must be read.
- That these definitions describe Stave and its compiler. This correspondence is written by
  hand and is not proved. It is tested: the corpus programs are run by the Lean interpreter and
  as compiled binaries, debug and release, and the results compared.
- The printer theorems are over the model's own tokens, and each operator or literal token
  carries its AST payload. The step from tokens to text (`render`) and Stave's own lexer and
  parser are not covered; `scripts/syntax` compiles 12 rendered samples and compares their
  results with the model.
- Oracle: the expected results come from `run`. The generator and the tracer are not trusted:
  every program is re-checked by `checkProg`, and the tracer is compared with `run`. A program's
  text is `render` of its AST under a fixed `import std.env;` header, with `main`'s `0u64`
  argument replaced by `((env.count() as% u64) -% 1u64)`, which is `0` when the binary runs
  without arguments and which the optimizer cannot fold. The map from trap sites to lines
  (`Oracle/Site`) is tested against the printer's tokens, not proved.
- `Checked`: the mirror follows `wcheck.stv` one function per function, by hand; this
  correspondence is not proved or differentially tested. Its sort is trusted to be a
  permutation.

## Checking

With Lean 4.37.1 (`lean-toolchain`):

```
lake build
```

builds every module, which checks every proof, including the kernel evaluation of the corpus
programs. `#print axioms` on any theorem lists at most `propext`, `Quot.sound` and
`Classical.choice`. No `sorry`, `admit`, new `axiom`, `native_decide`, `bv_decide`,
`implemented_by`, `extern` or `unsafe`.

`scripts/syntax/check.sh` (after `lake env lean --run scripts/syntax/samples.lean`) needs a
built `stave` compiler; it writes into `target/`.

```
lake exe oracle selftest
lake exe oracle gen --seed S --n N --out DIR
```

checks `checkProg` on the corpus, then writes `N` programs, each with the model's result.
`scripts/oracle/check.sh STAVE STD_DIR DIR [JOBS]` (Linux) builds each one in debug and release
and compares exit code, output and trap site with the model; it fails on any difference and
when nothing was checked. Run several seeds: rare shapes are thin in one batch.

The `formal` job in `.github/workflows/check.yml` runs `lake build` and `lake exe oracle selftest`
on non-docs-only changes, and when `seed` builds `stage1-bin`, also `scripts/syntax/samples.lean`
with `scripts/syntax/check.sh` and `lake exe oracle gen` with `scripts/oracle/check.sh` (seeds 1, 2
and 3, 50 programs each) against that compiler.

## Not covered

- The compiler itself: front end, lowering, optimizer, backends, the machine.
- Stack overflow: a compiled program may trap `StackOverflow` at any call; the model has no
  stack.
- Removed checks: the compiler drops bounds and contract checks it proves never fail. The
  model keeps every check; `callFn_reqs_ok` covers dropping `requires` checks that hold, and
  `Checked` proves the witness checker's removals sound on its IR fragment. Outside it: the
  ASSERT, GETTER, ENSURES and ARG sources, safe and post rows, call rows and summaries across
  calls, `check_module`, the compiler's block dropping and renumbering, and the `wremove` pass.
- Compiler divergences the oracle finds; `oracle gen` leaves them out unless `--keep-known`:
  `requires(!(v0 == 1u8))` stops the compiler with an internal error; an index known at
  compile time to be out of range traps before the rest of its place runs; `let _ = a[i];`
  does not check `i`.
- Programs the compiler rejects although they are well typed here: a literal shift amount
  outside the width, a `requires` that provably fails, a call cycle without `rec` marks
  (E1402). Such programs run in the model.
- `ensures`, compound assignment, references, structs, enums, `match`, slices, generics,
  `for`, floats, SIMD, threads, GPU.
