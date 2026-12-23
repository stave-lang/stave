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

Two libraries build on the core, and eight more are about removed checks and about what `unsafe`
code owes:

| Library | Content |
|---|---|
| `Oracle` | a decidable typing checker, a seeded generator of core programs biased to edge cases, a coverage tracer, trap sites; exe `oracle` (`gen`, `selftest`) |
| `Checked` | the check-removal witness checker (`compiler/ir/src/wcheck.stv`) over a fragment of the checked IR: a mirror of its acceptance rules, a small-step semantics with traps, soundness of removing checks |
| `Model` | what the libraries below share: memory with borrow tags (`Mem`), small programs over it with an adversary who picks what the outside does (`Act`), whole programs as a stack of frames over the IR of `Checked` (`Machine`), and what a plan of removed checks has to establish (`Plan`) |
| `Calls` | checks removed because a caller has done them: a checked and an unchecked copy of each fn, certificates, a search for conditions, an audit of the result |
| `Linear` | a certificate checker for rows with several variables, loop invariants, products and overflow tests |
| `Invariants` | when a second read of a place gives the same value, and invariants of a type |
| `Buffers` | growable arrays, slices, arenas and columns, with drops that may touch other memory |
| `Boundary` | system calls, imports, devices and hosts: which test makes an outside answer safe |
| `Threads` | chunks, parallel loops, locks, scopes, joins |
| `Joined` | a program and its imports in one machine, over one heap: where the libraries above meet |
| `Axioms` | no theorems; its build fails if a theorem of any library rests on an axiom outside the three below or on an opaque definition |

"Certificate" below means data that the search for a proof leaves behind and a small checker reads.
"In step" means: at each step both programs are at the same place with the same values, one can move
exactly when the other can, with the same outside call and answer, and they end in the same way.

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

Checks a caller has done (`Calls`), for a closed module and imports that keep their promises:

- `removal_lockstep`: a justified plan (`PlanOk`) leaves the program in step with the original,
  calls through fn values included.
- `accepted_lockstep`, `accepted_with_lockstep`: accepted certificates give such a plan; the
  second checker also uses what called fns ensure, test and assert, in call cycles too.
- `dropChecks_lockstep`: an executable pass that finds conditions, passes them up the calls and
  rewrites the module, for every module.
- `no_failing_check_is_lost`: where the original can fail a check, the rewritten program is at
  the same place and can only stop with the same trap.
- `every_unchecked_entry_is_proved`: whenever an unchecked copy runs, its conditions held at the
  call.
- `audited_access_stays_in_bounds`: if the audit accepts the final module, every element access
  through a slice has an index in `0..len`.
- `equal_results_can_hide_a_lost_check`: why equal sets of results are not enough.
- `in_place_removal_breaks_the_checked_caller`, `an_untested_promise_loses_a_trap`: two shortcuts
  that lose a check that fails.

Rows with several variables (`Linear`), for a body and a certificate the checker accepts:

- `prove_sound`, `proveFixed_exact`: a proved row follows from the facts; the 128-bit version
  accepts only what the unbounded one accepts.
- `invariants_hold`, `checks_quiet`, `jumps_taken`, `branches_refuted`, `fits_quiet`: loop rows
  hold, and listed checks, branches and overflow tests never fire.
- `strip_keeps_runs`: removing them from the body keeps every reachable state.
- `calls_meet`, `post_holds`: the callee's condition holds at a listed call, and the promised
  rows at each return.
- `accept_cost`: the work is linear in body plus certificate.
- `pack_accepted`, `find_accepted`, `part_accepted`, `evens_accepted`: a compacting `for` loop, a
  binary search with `/ 2`, an index into a sub-slice, and `xs[2 * i + 1]`.
- `pack_needs_words`, `find_needs_words`: with unknown wrapping operations no certificate does
  it.

Second reads and type invariants (`Invariants`):

- `reload_same`, `reload_shared`: two reads agree if no write in between came through the holder;
  behind `&` no such condition is needed.
- `repeated_load_of_param`, `repeated_load_of_local`: the same for a whole body the checker
  accepts.
- `steps_hands`, `checked_callee_is_a_call`: what a callee promises about its parameters, and
  that the proofs of caller and callee fit together.
- `client_keeps`, `seen_object_keeps`: a client of a type whose methods keep the invariant sees
  it in every object, in a callback and in an endless run too.
- `rows_kept`, `vec_ok`: an executable check for such methods, and `0 <= len <= cap` with it.
- `whole_store_refused`, `number_refused`, `walk_refused`, `cell_refused`: programs that change
  the value between the reads are refused for every certificate.

Data in memory (`Buffers`), for every allocation failure and every drop that ends the process:

- `step_exact`, `script_ok`, `life_ok`, `life_ends`: `push`, `pop`, `truncate`, `reserve`, read,
  assign, `swap`, `swap_remove` do what a list does, drop each element once, and free their
  blocks.
- `step_keeps_others`: only drop code changes another allocation.
- `split_ok`, `split_exact`, `splitMany_ok`: parts of a slice may be used in any order, and which
  parts come back; `overlap_always_fails` for any two that overlap.
- `tidy_split`, `script_then_slice`: the halves may be passed on and split again, also after any
  script.
- `fromFn_ok`, `fromFnAny_ok`, `permute_ok`, `extend_ok`, `slabLife_ok`, `columns_ok`: filling
  from a closure in any order, permuting, appending, arenas, columns.

The outside (`Boundary`):

- `tested_script_ok`, `stored_script_ok`: with the reported count tested, reading into a buffer
  is safe; a stored length stays right after a trap too.
- `untested_count_fails`, `count_test_alone_is_not_enough_outside`,
  `count_test_alone_is_not_enough_unfilled`: what goes wrong without the test, and what the test
  can not replace.
- `lend_across_calls_ok`, `callback_ok`, `copy_waited_ok`, `send_waited_ok`: slices held across
  calls, callbacks, and buffers a device writes or reads until a wait.
- `walk_ok`, `wide_walk_ok`: the walk over directory records stays inside the count.
- `guarded_result`: an import wrapped with comparisons returns only answers that pass them.
- `poisoned_host_ok`, `callbacks_refused`, `opened_calls_restore`: a flag that refuses calls
  after a trap.

Threads (`Threads`), under one common order of steps:

- `chunks_cover`, `claimed_once`, `claimed_all`: each index is in one chunk and each chunk runs
  once.
- `split_never_races`, `split_never_fails`, `split_same_result`: threads with parts that are
  apart.
- `par_for_never_races`, `par_for_is_the_loop`, `parts_are_the_loop`, `scatter_result`: the
  parallel loop gives what the plain loop gives, over several arrays, cut tables and index tables
  too.
- `locked_never_races`, `invariant_when_free`, `futex_refines`, `futex_never_stuck`: one lock,
  and the lock word with its three values.
- `scope_never_races`, `scope_never_fails`, `scope_is_serial`: lend, start, join, free.
- `ranked_never_stuck`, `rising_never_stuck`: lock order, with joins.
- `endless_never_races`: plain threads that never end.

All together (`Joined`):

- `program_keeps_bounds_and_memory`: take a closed module with a justified plan, proved needs for
  every call of an import, and imports that are operations on one heap of growable arrays and
  slices: any step of an array, an outside write with a tested count, a raw load or store, a
  parallel loop. The original and the stripped program run in step, no run has undefined
  behaviour, the heap stays well-formed until the process ends, and every raw load and store that
  is asked for has its index inside.
- `stripped_program_runs_the_same`, `stripped_program_keeps_bounds_and_memory`: the same for
  removing checks, overflow tests and never taken branches in place; the runs are equal, not only
  in step.
- `certified_lockstep`, `strip_runs`: accepted certificates of `Linear` do this for a whole
  module.
- `book_vetted`, `carried_vetted`: what an import needs is proved at each call, from certificates
  or because a handle and its slice are passed on together.
- `joint_access_stays_in_bounds`: the audit of `Calls` holds in the joint machine.
- `full_is_ready`, `each_result`: the slices of `Buffers` are the regions of `Threads`, and a
  parallel loop over one gives `f i x` in each slot.
- `feed_is_safe`, `raw_load_is_reached`: an example with a tested read, a raw load and a growing
  array, and a run that reaches the raw load in the copy without the check.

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
- `Model` and the libraries over it: that memory, borrows, the IR steps, the array and arena
  code, the lock word and the chunk formulas are those of `std`, `runtime` and the compiler. It
  was matched by reading; nothing in this tree tests it. The checkers in `Calls`, `Linear` and
  `Invariants` are not the compiler's; most of what they accept is not in the compiler yet.
- What the outside does: it writes only inside the buffer it was given (`Boundary.Tidy`), fills
  what it reports unless the buffer was filled before, keeps no pointer, and a device stops after
  a successful wait. A count can be tested; these can not.
- An integer field behind a `&` parameter does not change during the call, no step makes a fn
  value of an unchecked copy, and an answer has its declared type. The machine has no step for
  the other cases.
- An allocation is a new block that overlaps nothing; the allocator itself is not modelled.
- Threads take turns in one common order. That race-free programs may be read this way is
  assumed.

## Checking

With Lean 4.37.1 (`lean-toolchain`):

```
lake build
```

builds every module, which checks every proof, including the kernel evaluation of the corpus
programs. `#print axioms` on any theorem lists at most `propext`, `Quot.sound` and
`Classical.choice`. No `sorry`, `admit`, new `axiom`, `native_decide`, `bv_decide`,
`implemented_by`, `extern` or `unsafe`. The library `Axioms` follows every theorem of the other
libraries down to its axioms during the build and prints how many it read.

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
on non-docs-only changes after `scope` succeeds (even if `seed` fails or is skipped), and when
`seed` builds `stage1-bin`, also `scripts/syntax/samples.lean` with `scripts/syntax/check.sh` and
`lake exe oracle gen` with `scripts/oracle/check.sh` (seeds 1, 2 and 3, 50 programs each) against
that compiler. The required `check` job does not wait on `formal`.

## Not covered

- The compiler itself: front end, lowering, optimizer, backends, the machine.
- Stack overflow: a compiled program may trap `StackOverflow` at any call; the model has no
  stack.
- Removed checks: the compiler drops bounds and contract checks it proves never fail. The model
  keeps every check; `callFn_reqs_ok` covers dropping `requires` checks that hold, and `Checked`
  proves the witness checker's removals sound on its IR fragment. Outside it: the ASSERT, GETTER,
  ENSURES and ARG sources, safe and post rows, call rows and summaries across calls,
  `check_module`, the compiler's block dropping and renumbering, and the `wremove` pass. `Calls`
  and `Linear` prove rules for most of these on their own models, not for the compiler's code.
- In `Joined`: threads of the program (a parallel loop runs a pure fn on each element), imports
  that call back, drops that touch other memory, slices of an array that still grows, slices that
  change their length, loads and stores as IR operations (raw access is an import), bytes,
  alignment. A module with calls through fn values needs its `Vetted` from elsewhere:
  `book_vetted` and `carried_vetted` refuse it. After a trap nothing is said about the heap.
- Facts of `Invariants` in whole programs: they enter `Calls` only as an assumption about one fn.
- Copies of bytes, byte views, UTF-8, cells next to plain fields, hash maps, the allocator, the
  memory of a GPU.
- Weak memory, threads that start threads or allocate, more than one lock with data, and that a
  program ends.
- Compiler divergences the oracle finds; `oracle gen` leaves them out unless `--keep-known`:
  `requires(!(v0 == 1u8))` stops the compiler with an internal error.
- Programs the compiler rejects although they are well typed here: a literal shift amount
  outside the width, a `requires` that provably fails, a call cycle without `rec` marks
  (E1402). Such programs run in the model.
- In the core language: `ensures`, compound assignment, references, structs, enums, `match`,
  slices, generics, `for`, floats, SIMD, threads, GPU.
