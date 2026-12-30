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

Two libraries build on the core, and nine more are about removed checks and about what `unsafe`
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
| `Ir` | the meaning of the compiler's checked IR text for one thread: values, memory in bytes, steps, "means the same" (`Refines`) and the shared shape of its proofs |
| `IrText` | reader and printer of that text; exe `irtext` |
| `IrRun` | runs a program by that meaning, with exact floats and vectors and a tested rule for Linux; exe `irrun` |
| `IrKit` | a checker for one function before and after a pass: search, certificate, verifier, and the theorem about the verifier; exe `irkit` |
| `IrWf` | a test that an IR module is well formed: typed, each name defined before it is read, layouts that can be; exe `irwf`. `Pair` joins it with a checker for two texts, and `Tool` is the program around it that the checkers share |
| `IrElide`, `IrCalls`, `IrArms`, `IrBase` | the checkers of four steps, one library each: removed checks, expanded calls, clean-up, slices and repeated work; exes `irelide`, `ircalls`, `irarms`, `irbase` |
| `IrMem` | the checkers of loads that are used again (`Opt.Load`) and of slots that go away (`Opt.Slot`), and what the checkers of the optimizer's own steps share: places in memory, values known at a meeting of two bodies, `RefinesIn` for a step that takes a slot away. `IrMem.Goals` states what each of these steps has to show, `load_goal` and `slot_goal` show it for the two. `Opt.Word` is the checker of the call-site step |
| `IrScalar`, `IrLoops`, `IrLate` | the checkers of three more steps, one library each: tests that are joined or known on a path, loops that are run one round ahead, copied, joined, or taken over by a loop of 16-byte block copies, late checks that are gone and sums that wrap; `scalar_goal`, `loops_goal`, `Late.closed`; exes `irscalar`, `irloops`, `irlate` |
| `IrDrop` | a checker for the step that leaves unreachable functions out of a release program, which has no text of its own: it reads the last text and the rows of the map; exe `irdrop` |
| `IrCode` | functions of `wcheck.stv`, taken from the IR the compiler makes of them, and that they compute what `Checked` says, plus compositional IR execution rules (`IrCode.Rules`) and fuel-indexed evaluator (`Ir.Eval`); exes `ircode`, `irlean` |
| `IrGate` | runs the checkers one after the other over all texts of one program, and the theorem about that run; exe `irproof` |
| `SrcOps` | compares the checked operations of the source with those of the first IR text: a table from the front end's dumps, a checker, and what it means for a run; exe `srcops` |
| `StaveOwn` | a fragment with owned values: syntax, executable semantics, a theorem that a run which ends normally drops each value with an `impl Drop` exactly once, a generator, printer and shrinker of random programs whose drops print; exe `ownoracle` (`gen`, `shrink`, `selftest`, `power`) |
| `StaveExtracted`, `StaveSpecs`, `StaveProofs` | 22 extracted `std` and `compiler/ir` functions under `Ir.Code.staveStdIr` (`ircode --module staveStdIr`), their specifications, and 45 Lean 4 specification and `Gives` theorems checked by `scripts/extracted/check.sh` |
| `A64Leaf` | translation-validation checker and soundness proofs for AArch64 leaf functions against `Ir` and `A64`; exe `a64leaf` |
| `X64Leaf` | the same for x86-64 leaf functions against `Ir` and `X64`; exe `x64leaf` |
| `Leaf` | what both share: the IR step for arithmetic that traps, and the contract of a function that is called, with a closing theorem for functions that call each other |
| `Wasm` | WebAssembly as the compiler writes it for `wasm32`: reader and writer of the binary format, types, one step, the `v128` instructions, and the instruction sequence of each vector operation of the IR; exe `wasmtest` |
| `WasmLeaf` | compares the last IR text of a release program with its `wasm32` module, functions with calls included, up to a theorem about the run from `_start`; exe `wasmleaf` |
| `X64` | pure Lean decoder, state and one-step semantics for the integer, stack, branch and small `xmm` move subset of x86-64 that the compiler emits in leaf functions; unknown encodings and undefined flags are not executable. Compared with a CPU by exe `x64test` |
| `A64Run` | lifts the words of an AArch64 function to a Lean model of its result, with a checker and the theorem that the old bytes return what the model says; exes `a64lift` and `a64fpmem` |
| `A64Stave` | prints the model as Stave, checks the IR of that text against the model, and joins both proofs: old bytes and IR give the same result; exes `a64print`, `a64join`, `a64refine`, `a64check`, `a64mutate` |
| `A64Safe` | certificates that a lifted model always gives a result and that no hidden trap is reached, and a search for inputs that show the opposite; exe `a64safe`. For functions that read and write buffers of the caller or call unknown code: exe `a64outside` |
| `Core` | the few types of `std` and `runtime` that own raw memory: lent slots, nodes of the ordered map, free lists, a heap, a value computed once; each with the wrong uses that break it |
| `A64` | pure Lean decoder, state, direct step semantics for the integer, branch, load/store, pair, exception-generating, and `NZCV` subset of AArch64, and `OutsideQ`/`OutsideA` query/resumption semantics (`applyOutside`, `localOutside`, `stepWith`) for atomics, barriers, hints, PAC/BTI, cache/TLB maintenance, `eret`, and general system registers (FP/NEON/SVE excluded); exe `a64test` |
| `Arm64` | 248-constructor AArch64 subset (including selected `SimdFp` operations; unmodeled encodings such as `fsqrt`, `fmsub`, `fcvt`, `movi`, `ld1`, `prfm`, and vector FP decode as `none` and trap as `Undefined`), canonical encode/decode round-trip proofs, `EL0..EL3` / VMSAv8-64 MMU / TLB / GICv3 / SMMUv3 system model (not validated against hardware, unused by the compiler), and `A64Bridge` state/encoding/event and spot-step correspondence lemmas from `A64`; exes `arm64oracle` and `a64fp` |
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
- `checkFit_no_trap`: an integer `add`, `sub`, `rem`, or `shr` with an accepted row never traps where a run
  reaches it. The model has no `mul`, `div`, `shl`, or `neg`: for these `checkFit_sound` proves that the exact
  result is in the type, the divisor at least 1, or the shift below the width.
- `checkFunc_retarget`: so does rewriting each proved contract's `cbr` to `br`, when every `cbr`
  condition is a `bool` (the verifier's typing).
- `Checked/Examples`: accepted and rejected witnesses by `decide`, and runs that reach each
  removed check. `wR_accepted`, `wR_run`, `wR_unsound`, `wR_not_wf`: on a body with an edge
  into block 0, which fails only `WF`, the checker alone accepts a post row that the run from
  argument 5 breaks. The IR verifier rejects such bodies, and the compiler runs it on every module,
  that of a GPU kernel included, right before the checker removes checks.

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

The owning types (`Core`). Each file is a model written by hand next to the Stave code; the
theorems speak about the model. `*Misuse` files hold the wrong uses, each as a statement that is
refuted or as a run that ends badly.

| File | What it models | Theorems | What it leaves out |
|---|---|---|---|
| `Address` | the address of a place (`&(*p).f as *const T`), a step without an event, against the borrow in its place | `address_keeps_defined`: a sequence of reads and writes that is defined after a borrow of the place is defined after the address, and `address_read_same`: a read gives the same value; `address_frozen_stays`; refuted: `two_borrows_break`, where `two_addresses_work`; `borrow_of_dead_breaks`, `read_through_it_breaks`, `address_from_shared_never_writes` | a further borrow, `free`, `alloc` and moves after the address |
| `Slots` | the empty tail of a block, lent as a counted part: `put`, `append`, `repeat`, `fill` | `put_ok`, `append_ok`, `again_ok`, `fill_ok`: after each step the first `len` slots hold the list, nothing else moved | elements of size zero, drop code, the text of the copy loops. `append_with` lends the part as `&mut`: that the closure can not put another one in its place is a rule of the borrow checker (E0513), not proved here |
| `Pool` | parts split, joined, and given back to the vector that lent them; `one` and `zero` | `slots_ok`: any script over parts of several blocks does what it does to lists, or traps; `parts_of_a_split_join`: the two parts of a split, the first filled, join and do not trap; `appendBy_ok`: the vector gets exactly the new elements, or a trap; `lender_same`: a trap leaves it as it was; `one_ok`, `zero_ok` | the same; a block's empty tail is assumed to hold nothing |
| `SlotsMisuse` | joining and giving back without a test | `join_by_address_breaks`, `join_without_giving_back_leaves_the_block`, `comparing_first_refuses_an_empty_part`, `adopting_more_than_was_lent_passes_the_end`, `adopting_another_part_counts_empty_slots` | |
| `Cut` | a call of the module that ends before any step, and is made again; the busy word; the page stock, its `take` and its `put` | `no_entry_on_a_half_written_heap`, `returned_heap_is_whole`, `length_first_keeps`, `length_first_is_take`: it is the `Rest.take` of `Blocks`, `a_region_put_over_a_shorter_rest_keeps`: the allocator puts a chunk only when the rest is shorter than one slab; refuted: `start_first_breaks_when_cut`, `a_region_put_over_a_longer_rest_breaks_when_cut`, `a_second_call_gives_held_memory`, `without_the_word_a_call_starts_on_a_half_written_heap` | which steps the engine can cut; the order the compiler gives the stores; signals |
| `Node` | a node as three arrays with one count: `put`, `cut`, `setVal`, `pull`, `splitKid`, `rollUp`, `rollDown`, `merge`, `raise`, `sink` | `put_ok` .. `sink_ok`: the first `len` entries are filled, the first `len + 1` children if it is no leaf, the lists are the expected ones, and a call outside the tests traps before it touches a slot. `own` is false for the one empty node all empty maps share: a write to it is undefined, and no call makes one | layout, blocks, the walk of `pull` down to the leaf, drop code. A first child that is the shared empty node is an empty slot here; the empty root leaf, whose block goes |
| `NodeMisuse` | an opened slot, a missing test, a count not taken back | `open_alone_breaks`, `an_opened_node_counts_an_empty_slot`, `put_without_the_test_passes_the_end`, `without_the_test_the_shared_empty_node_is_written`, `without_the_test_raise_writes_over_a_child`, `without_the_test_split_writes_over_a_child`, `merge_must_forget_the_right_node` | |
| `Insert` | the two ways to insert into full nodes: from the leaf up with a carried entry, and from the top down with a roll | `topDown_is_bottomUp`: the same tree, with the same blocks in the same places, for every path whose last nodes are full | the search for the path; that a failed allocation leaves the tree alone |
| `Order` | the entries of a tree from left to right | `insert_keeps_the_order`: the new entry stands where the path ends, between what `sides` puts left and right of it; `flat_split`, `flat_roll`, `flat_rollDown`, `flat_merge`, `flat_raise`, `flat_sink`, `pull_flat` | the loop of `remove` that picks the steps |
| `InsertMisuse` | | `without_the_roll_other_nodes`, `one_cut_for_all_gives_other_nodes`, `blocks_in_the_order_they_came_give_other_nodes` | |
| `Layers` | one node of `Node` and the tree of `Insert` | `put_shows`, `split_shows`, `roll_shows`: the step on arrays is the step on the tree | a whole run on arrays |
| `Blocks` | the free lists of the allocator, the cutting of a region, the page stock | `never_twice`, `taken_is_new`, `cut_writes_inside`, `takes_inside`, `takes_apart` | sizes of classes, alignment, lists of several threads |
| `BlocksMisuse` | a promise of the caller of `free` that is not kept | `a_second_free_breaks`, `freed_twice_is_given_for_ever`, `a_free_with_a_bigger_class_breaks`, `a_region_given_twice_breaks` | |
| `Once` | the state word 0, 1, 2, 3 and the mark after a panic; a thread may call again after a value and after a trap | `slot_never_races`, `written_at_most_once`, `read_only_when_ready`, `all_get_the_one_value`, `the_value_stays`, `the_caller_that_runs_finds_itself`, `no_other_caller_traps`, `a_panic_leaves_no_value`, `poison_stays` | that a sleeping caller is woken; weak memory; what the computing fn does, a call of the same cell in it too |
| `OnceMisuse` | | `reading_before_the_last_state_races`, `the_last_state_before_the_write_races`, `a_load_and_a_store_let_two_callers_in`, `without_the_mark_the_others_wait_for_ever` | |
| `Handles` | the record of a thread, the right to it as a token that moves (`Idle`, `Handle`, its number, a handle hung on another record), the thread, the caller that waits, and the kernel, in any order of steps; a fn kept for the join where no thread can start, which only `runtime-gpu/thread.stv` does. Matched by reading with `Idle`, `Handle`, `begin`, `join`, `scope_spawn`, `scope_join` and `entry` of `runtime/thread.stv`. Assumed: the kernel sets the word to 0 only after the thread has left its record (`Kernel`), and it writes the id of the thread into the word before the thread runs and before `clone` returns (the step `begin` does both at once) | `no_step_touches_a_record_after_its_free`, `a_record_is_freed_at_most_once`, `a_freed_record_is_over`: its thread has ended, or its kept fn has run, or nothing was ever started on it; `a_fn_runs_at_most_once`, `a_thread_is_over_when_its_wait_returns`, `a_record_has_one_owner`; `join_frees_the_record_once`: and the fn has run once, `scope_join_frees_each_record_once`, `scope_join_has_every_token`, `scope_spawn_adds_to_the_chain`; `a_wait_sleeps_only_for_a_thread_that_is_there`, `every_wait_can_end`, `a_join_can_end`, `a_scope_join_can_end`: a chain that `scope_spawn` built can be joined to its end, if every fn ends | weak memory, the wake of a sleeping caller, and that the kernel does this wake after it has set the word to 0, when the record may be free or used again (it writes nothing, and every wait looks at its word again), how long the captures of the fn live, the pages behind the record, the join through the C library (its answer stands in the place of the word), what the fn does |
| `HandlesMisuse` | one condition of the contract dropped at a time | `a_second_join_reads_a_record_that_is_gone`, `two_handles_of_one_number_run_the_fn_twice`, `two_handles_of_one_number_free_the_record_twice`, `a_free_before_the_word_is_0_takes_the_record_from_its_thread`, `a_kernel_that_clears_early_takes_the_record_from_its_thread`, `a_join_before_the_id_is_there_takes_the_record_from_its_thread` | |
| `Heap`, `HeapRuns` | a heap of tiles with a size word at the start, a flag for the tile below, and a size word at the end of a free tile | `give_ok`, `carve_ok`, `raise_ok`; `live_blocks_apart`, `live_blocks_inside`, `a_live_block_can_be_given`, `a_block_that_is_got_is_new`: it was not live and lies apart from every live one, `the_heap_keeps_what_live_blocks_hold`: a step of the heap changes no word of a live block, `write_good`: a write of the user changes one word of his block | that words less than 8 apart overlap (an address holds a whole cell), the lists of free tiles (a step takes any free tile; `HeapLinks` has them), resizing in place (`HeapResize`), bits of the size word, `memory.grow` |
| `HeapMisuse` | | `a_cut_carve_breaks`, `a_cut_carve_gives_a_live_block_away`, `given_twice_makes_a_free_block_inside_a_free_block`, `without_the_flag_the_bytes_of_the_user_are_a_size` | |
| `HeapLinks` | the tiles of `Heap` with the 64 lists of free blocks in the same memory: heads below the heap, a back and a next word in each free block, one end node, and the hole a call works on. Matched by reading with `start`, `Link.node`, `Hole`, `take`, `give` and `bin` of `runtime-wasm/heap.stv`; the gap that aligns a block is any number that is 0 or at least 32, as `aligned_leaves_room` shows of `gap_at` | `unlink_ok`, `link_ok`: the lists stay whole when a block goes or comes, the first and the last one too; `give_ok`, `take_found_ok`, `take_top_ok`: a whole call leaves tiles and lists whole; `each_free_block_is_in_one_list`, `the_back_word_names_the_link`, `a_link_names_a_free_block_or_the_end`, `every_walk_ends`, `the_back_word_of_the_end_may_hold_anything`: no call needs it, `after_a_full_search_the_top_is_free_to_rise`, `start_ok`; `a_back_word_left_alone_loses_a_block`, `a_block_unlinked_twice_takes_another_with_it` | the bitmap of lists that are not empty, so that a search looks at every list it needs, the sum of bytes in use, `memory.grow`, sizes near the end of the address space, that sizes are multiples of 16 (by which two different words never overlap), the busy word (`Cut`) |
| `HeapResize` | a block that changes its size in place, on the heap of `HeapLinks`, and runs of all the calls (`take` from a list or at the top, `give`, `resize`, a write of the user into his block). Matched by reading with `resize`, `own`, `rise` and `fill_held` | `resize_ok`; `a_live_block_can_change_its_size`: the call never stops half way, the block keeps its start and the words it held, as many as fit, no other live block moves or changes, and a refused call leaves the memory as it was; `a_block_from_a_list_is_new`, `a_block_from_the_top_is_new`: it lies apart from every live one, and no live block changes; `a_live_block_can_go`, `blocks_apart`, `a_block_is_live_or_in_one_list`: after any run, tiles without a gap, each live or in one list; `a_life_of_two_blocks`: a run that is computed | what `HeapLinks` leaves out; a refusal of `memory.grow` is a choice of the outside here |
| `HeapResizeMisuse` | resize with one condition dropped, computed | `a_resize_of_a_block_that_was_given_back_keeps_it_in_its_list`: the next search gives it out again, `without_the_test_of_the_block_above_two_live_blocks_overlap`, `without_the_test_of_the_top_a_block_rises_over_a_live_one` | |
| `Hash`, `HashCut` | the table of the hash map: `mask + 1` slots, each a hash (0: empty) and maybe an entry, linear probing, the gap closed after a remove. Matched by reading with `new`, `capacity`, `try_reserve`, `try_rehash`, `find_empty`, `lookup_with_ptr`, `probe`, `insert`, `try_insert`, `get`, `remove` and `clear` of `std/map.stv`. A read of an entry that is not there, a write over one that is, a write through the empty map, and a loop that does not end are faults of the model | for any hash and any answer of `eq`: `any_run_is_defined_and_ends`: each probe, search and gap closing within `mask + 1` steps, `probe_ends`, `a_slot_holds_an_entry_exactly_when_its_hash_is_not_0`, `a_slot_is_empty`, `no_empty_slot_between_home_and_entry`, `close_ok`: after a remove too, also over the end of the table, `the_empty_map_is_never_written`: such a write is a fault, and no run has one, `a_map_without_a_table_shows_nothing`, `rehash_ok`: the old table keeps no entry, `clear_ok`: each entry goes out once, `a_map_can_be_used_after_a_drop_that_ends_its_clear`: any calls after it are defined and end, though the count may be too high (`Loose`), `a_clear_that_leaves_plain_entries_behind_is_whole`: entries without drop code are not read, `a_cut_before_the_hash_leaves_a_good_table`, `a_cut_before_the_count_leaves_every_probe_an_end`; for a hash that is a fn of the key and an `eq` that is equality: `the_table_is_the_map`: every reply is that of a finite map, `get_after_insert`, `get_after_remove`, `get_after_rehash`; `slot_is_mod`, `next_slot_is_mod`, `gap_is_dist`: the masks on 64 bits are the remainders of the model | the layout of the block and that its hashes and entries do not overlap, `for_each`, the sizes at which `table_layout` gives up (here any growth may be refused), what a hash that is not the same twice for equal keys returns (it is safe, by the first group), drop code that ends the process |
| `HashMisuse` | each rule dropped; `a_sound_table_can_be_filled`: an empty slot alone is too little, the count has to bound the entries | `the_probe_of_a_full_table_never_ends`, `without_the_test_of_the_load_the_table_fills`, `a_remove_that_only_clears_loses_a_key`, `a_gap_closed_without_the_test_loses_a_key`, `a_test_that_forgets_the_wrap_loses_a_key`, `a_cut_after_the_hash_leaves_a_slot_without_an_entry`, `hash_first_is_not_sound`, `a_cut_between_the_read_and_the_zero_moves_an_entry_out_twice`, `without_the_test_the_empty_map_is_written`, `another_empty_map_then_shows_an_entry_that_is_not_there`, `a_second_entry_over_the_first_is_refused` | |
| `Stream` | the record of a stream with its count, its lock word and its state, the handles and the guards on it, and any run of `clone`, `drop`, `read`, `lock`, `unlock` and a change of the state under a guard. A touch of a freed record and a second free are faults of the model. A handle can not go while a guard borrows it, a guard is dropped once, and `unlock` clears the word without a look at its owner. Apart from the runs: the launch history and the poison list, with the oldest entry that covers a launch taken first and `swap_remove`. Matched by reading with `StreamBox`, `StreamLock`, `StreamGuard` and `StreamState` of `std/gpu.stv` and with `lock_word` and `unlock_word` of `runtime/atomic.stv` | over any run: `no_run_uses_a_freed_record`, `no_run_frees_a_record_twice`, `a_record_is_freed_at_most_once`, `a_live_handle_reads_a_live_record`, `a_record_is_freed_with_its_last_handle`, `one_guard_at_a_time`, `no_guard_lives_when_the_record_goes`; one call: `retain_live`, `release_live`, `act_good`; one step on the two lists, while the ranges of the entries lie apart: `retire_keeps_the_counts`: `remaining` stays the number of active launches in the range, `an_entry_goes_with_its_last_launch`, `a_launch_gets_the_entry_of_its_range`, `a_launch_keeps_the_counts`, `a_new_entry_keeps_the_counts` | threads: a run is one order of whole calls, so that the lock holds another thread back and that no access of the state races is not proved here (`Threads` has a lock in general), and the count and the free after it are one step; weak memory; the calls `launch` and `wait` as a whole, the drop of a launch, the error record, `prune_hist_before`, the reset of both lists when the launch number wraps; ranges that overlap; a count past 64 bits; layout and allocator; that the CUDA calls may come from several threads, and all else the driver does |
| `StreamMisuse` | one rule of the count, the lock or the lists dropped at a time, each as a run that is computed | `a_clone_without_the_count_leaves_a_handle_to_a_freed_record`, `a_drop_without_the_count_leaves_a_handle_to_a_freed_record`, `two_drops_without_the_count_free_twice`, `a_handle_dropped_twice_takes_the_record_from_the_other`, `a_read_after_the_last_drop_reads_a_freed_record`, `a_launch_retired_after_the_last_drop_locks_a_freed_record`, `a_guard_dropped_twice_lets_two_guards_live`, `two_launches_that_read_first_take_one_number`, `two_ranges_that_overlap_leave_an_entry_behind`; the right use beside them: `two_handles_free_the_record_once`, `a_taken_lock_lets_no_second_guard_in`, `two_launches_in_turn_take_two_numbers` | a race of two threads: the two launches are steps of one order |

A buffer that an outside call fills is in `Boundary/Counts`: `read_some_ok` with the count
tested, `untested_count_fails` without.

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

The IR text (`Ir`, `IrText`, `IrKit`). `Refines W I O` says that whatever the output module `O` does, the
input module `I` can do too, in the world `W`, or `I` had gone wrong before:

- `Refines.refl`, `Refines.trans`, `Refines.boot`: it composes, and it covers a start from memory that
  holds the statics and strings.
- `Refines.of_walk`: comparing the two programs from cut to cut is enough, endless runs included.
- `act_less`, `act_live`, `act_ok`, `step_has_choice`: about every instruction and every state.
- `no_start`, `Module.starts_of_flaw`: an output that can not start does not refine an input that can;
  in a module without a flaw each function starts wherever its slots fit.
- `texts_flawless`, `texts_print`: what the reader accepts has no flaw and prints back to the same bytes.
- `Kit.sound`: when the verifier accepts every changed function, the output refines the input. It assumes
  `Fine` of both modules: each name that is read holds a value of its declared type.
- `Wf.fine`: a module that `Wf.check` accepts is `Fine`. `Wf.never_stuck`: it never stops for want of a
  meaning. That is about types and names only; an enum read as another variant, or a `char` out of range,
  is still a wrong step.
- `no_return`: `wasm_unreachable` does not return. The meaning has it as a question to the outside; in a
  module that `Wf.check` accepts nothing follows it, so whatever the outside answers, the next step goes
  wrong.
- `Pair.sound`: two texts that are read, that `Wf.check` accepts, and whose functions all are the same or
  accepted by the checker: the second refines the first. This is what `irelide`, `ircalls`, `irarms` and
  `irbase` compute without `--wide` and `--exact`.
- `Sole.proved` (`IrGate/SoleGate.lean`): the promise of a whole run for some of its functions only. A set of functions that calls
  nothing outside itself, was refused in no step and rests on no assumption keeps the promise of the first text in every world, whatever
  happened to the rest of the program. `irproof` does not compute such a set yet, so it prints nothing about it. `IrGate/SoleTried.lean` has a small
  program for which the test says yes for two of its sets and no for three.
- `Bound.fitting_spec` (`IrArms/Bound.lean`): arithmetic that the range rule lets through never traps. The
  rule reads the types of the names, the known branches and the operations in front; the search has no
  part in it. A wide mask that goes away (`maskRule`) rests on the same ranges.
- `Load.boolSame_spec`, `Load.rends_good`: a boolean that was read from memory is the constant that the
  branch behind it says, and a known composite value may be taken apart into its fields at a store.
- `RefinesFrom Z W I O`: the same for the starts in `Z` only, each a function with its arguments and a
  memory. `RefinesFrom.session`: calls one after another, each in the memory that the last one left, as a host
  enters a library or a wasm program. Every call in it returns; `RefinesFrom.next` is one more call after them, which may
  trap or run for ever. The result is not joined with what the host does in between: the memory
  between two calls is the one the text left.
- `row_refines`, `moved_refines`, `find_closed`, `list_closed`, `Arms.closed`, `set_proved`, `pair_proved`:
  functions of the compiler and of test programs before and after a step, evaluated by the kernel,
  without a condition.

### Functions of the compiler (`IrCode`)

Nineteen functions of `compiler/ir/src/wcheck.stv` have a theorem in `IrCode.Final`: the arithmetic on 128
bits, the ranges of the integer types, the nodes, the texts of the reasons, the two sides of a goal
(`le_goal_code`), and the list of stated inequalities (`push_code`, `push_eq_k_code`, `push_pair_eq_code`,
`has_code`). Each says that the function always ends, with the result that `Checked` computes or by an
overflow of the stack, and which memory it changes: none, the list it was given, or the error trace of the
thread when it refuses. They are about the checked release IR for `x86_64-linux-v2`: not about another
target, a debug build, the steps after that IR, or the callers `check_func` and `check_module`, of which
these functions are parts.

`Extract` takes the functions out of the compiler's text and `Wf.check` has to accept what it takes.
`scripts/ircode/verdicts.py` compares all of `check_func` with `Checked.checkFunc` by running both.

### Checked operations of the source (`SrcOps`)

`srcops check TREE MAIN DUMPDIR` reads the dumps `tokens`, `ast`, `types`, `items`, `strings`, `sigs`, `names` and `lir` of one
compile and the source files. For each function of the text it makes a table from the source: `+ - * / % << >>`, unary `-` and
their compound forms, the int methods that trap, each index, each sub-slice, and vector `load` and `store`, each with its place
and, for arithmetic, the type of the operands in this instance. It accepts a function when each row has its instruction at that
place, with that type, as often as the source tests there, and no other instruction traps with overflow, division by zero or bounds.

- `none_missing`, `enough`: each row of an accepted function has its instruction, and as many as rows are alike.
- `trap_kept`, `index_kept`: a run that stands at the instruction of a row, with operands on which the operation of `StaveCore` (or the index
  test) traps, ends with that trap at that place and has no other step. `arith_step` also gives the result when it does not trap.
- `none_extra`: a run that ends with one of these traps in an accepted function ends at a row, at a vector instruction, or at a
  `get` or `set` with a constant index.
- `Small.swapped_accepted` shows what is not seen.

It does not say that the program reaches the instruction when the source reaches the operation, that the operands are the
right ones, or anything about comparisons, stores, operators without a check, the length of a sub-slice, returned values and drops. The table
(`Dump.lean`), the parser and the types of the front end are trusted; the table has to be read by a person. Not decided: tests between
constants, which the compiler leaves out, and methods whose receiver has no type in the dumps. A function is refused with a reason when part of
it was removed: an arm of a constant `if`, or the code after an index past a constant end.

`python3 scripts/srcops/check.py STAVE SRCOPS TREE` does it for `tests/conformance/std` and 100 programs of `run` and prints the refusals by reason,
`--plant N` plants every n-th fault instead. `scripts/srcops/planted.py STAVE SRCOPS TREE` plants 25 faults in the text of
`gate/source/planted.stv` and wants each refused at its place; the job `formal` runs it. `check.py --gate gate/source` reads the programs of
`roots.txt` and reports what differs from `refused.txt`; `--write` makes that list again. The job `proof-gate` runs it and it blocks nothing.

### Programs with owned values (`StaveOwn`)

Structs, enums, `Option`, arrays and references, where some types have an `impl Drop` that prints the kind and the number of the value.
`run fuel P` gives the lines a program prints and how it ends: normally, or by a trap with its kind and line. The rules of the drops are
those of `LANG.md` and `contracts/lang-details.md` and not what the compiler does.

Here a value is one whose own type has an `impl Drop`; one that only holds such parts is not counted, its parts are.

- `once_of_exit`, `dropped_perm`: a run that ends normally drops each value it made exactly once.
- `dropped_nodup`, `dropped_made`: any run, also one that traps, drops no value twice and only values it made.
- `Small.lean`: 35 cases of the text, evaluated by the kernel.

The theorems hold for every program and are about the model. They say nothing about the order of the drops or when they happen, and nothing about
a run that is `stuck` (the program has no meaning here) or out of fuel. The comparison with the compiler tests the order. Locals are dropped in
reverse order of declaration, then the parameters in the same way: a parameter is a local of the callee (`contracts/borrow-model.md`, M13 and M15).
The model takes each name of a pattern as a declaration of its own.

### A checked program (`IrGate`)

The compiler prints a program as text after each step, from the lowered text to the one after the last phase of the
optimizer. `irproof all` reads the 23 texts of one program and gives each function of each of the 22 steps to the checker of
that step (the first round has two, `calls1` and `clean1`, and the second round all the others); `irproof steps` prints the steps in order, each with the text it ends in. `Gate.sound` is about `Gate.full`,
whose report is `Gate.run`. The program itself runs `Gate.summit`, which judges the same rounds faster: a later round looks only
at the functions that changed since the one before (`Kin`, `Near`). The theorems about its result, so about what
`irproof` prints, are `told_whole`, `told_loaded` (a loaded program), `told_booted` (a start and then `main`) and `told_session` (calls one after
another). For both:

- If the run gives a report, the texts were read as modules `I, M1, ..`, and `Refines W I (r.last I Ms)`
  holds: whatever `r.last` does, the lowered program can do too. It ends with the same result, or
  the same trap at the same place, with the same calls to the outside in the same order.
- `r.last` is the optimized program in which each refused function has the body of the last step that
  was still accepted. With no refused function it is the optimized text itself (`Gate.whole`).
- Each step is settled by itself. A refused function gets its old body in the output of that step, and
  the step is checked again until nothing is refused. The proof is about the last of these rounds.
- The theorem holds for every list of stages. A `Stage` is a checker with the proof that what it
  accepts means the same, so a checker without a proof cannot be put into the list. `irproof_sound` and
  `irproof_whole` are the theorem for the plain checkers of all steps and `Wf.check`. They assume nothing.
- `irproof` runs this list first. Only where it refuses a function does it try the wide form of the step
  (`wide` in `IrGate.Stages`), and only the steps in which that helps change to it. The wide forms of the removed
  checks and of the clean-up, load, scalar and late steps rest on an assumption for some functions, and a stage has to name
  it for a pair of texts and a function (`given`). `irproof` prints those names and no others.
- `irproof_mixed` and `irproof_mixed_whole` are the theorem for such a run: for every set of starts for which the
  named assumptions hold, the last text refines the first one from those starts. The assumptions speak about the texts in
  which refused functions have their old bodies back. `irproof_loaded` is the case of a loaded program: it asks for the
  assumptions only for runs from the one start it speaks about, and `irproof` names that start. `irproof_booted` is
  the case of a wasm32 program: the start, and then `main` in the memory that the start left. `irproof_session` is the
  case of calls one after another.
- `Small.apart_sound` is the theorem of a small stage with an assumption, and `Small.put_back` a case in which the
  assumption holds of the text with the old body and not of the text as it was given.

There are seven assumptions. None is proved for a program of the corpus.

| Name | What it says | Which functions | What tests it |
|---|---|---|---|
| `Held` | in a run from a start of the program, an integer field behind a parameter `&T` that is read twice during one call has the same value both times | a check was removed because the field was tested before, in the first step or in the late phase | `irrun --held` on the programs of `gate/runs.txt` and on random ones |
| `Aimed` | in such a run no indirect call enters a function whose address the text never takes | the function's own `requires` test was removed because every caller proves it | `irrun --aimed` on the same programs |
| `Exact` | an operation on floats whose result is not a NaN gives the result that IEEE 754 fixes, as `Soft` computes it | the clean-up step or the scalar step computed a float operation on constants | `scripts/irrun/floats.py`: each such operation on edge values and random pairs, compared with the machine |
| `Present` | a parameter `&T` or `&mut T` points to a live region of its size as long as its function runs; only for parameters that `guarded` accepts | the load step reads through such a parameter earlier than the text before did | `irrun --housed` on the texts `ir`, `tidy`, `load`, `loops`, `load2` and `opt` of the programs of `gate/runs.txt` |
| `Unseen` | nothing but its own name reaches a slot whose address never leaves the function (`privates`), and the outside leaves its bytes alone; for each step, all such slots of the frames below and those of the own frame that the instruction does not name | the load step keeps a value of such a slot over a call or a store, or the slot step takes a slot away | the same |
| `Spared` | what the outside answers in a memory with extra empty regions of whole pages, it can answer without them | the slot step takes a slot away | the same run asks of each answer that every range it reads, writes or takes away lies in live regions that are no private slots (for `munmap` in whole pages of them). It sees the one answer that was given; that the answer would be the same without the regions is not tested |
| `Word` | the word of the call-site store lies where the store of the text puts it, in a live region. An instruction that `strong` does not name neither reads nor writes it, and what the outside answers does not depend on it and leaves it alone in both texts. An indirect call enters only a function whose address the text takes | the step `site` took a call-site store away, moved it, or put a constant in place of a read of it | `irrun --worded` on the text before that step (`scalar2`) of the same programs |

`Held` and `Aimed` speak about runs from a start of the program. For a start in any memory `Held` is false even
for right programs: `Trial.unwritten_breaks` shows it for a small made-up program that reads a static twice, with a memory in
which the static was never written, and `Trial.loaded_holds` shows it true of that one program once it is loaded. For a real program
it matters where the run begins too. On Linux `main` is called by the entry, which sets the thread word first; a run that begins at
`main` with another thread word can write to a field in between, so nothing is promised for such a run.
`Exact` holds in the machine of `irrun` (`Exact.running`).

A step that takes a slot away (`slot`, `slot2`) is judged twice: by a plain stage, which counts for `whole`, and with a spare
region for each slot that is gone. The second verdict is the line `rooms`: `whole under a spare region` or `in parts under a spare region`. It
never makes a program `whole`. `told_roomed_loaded` is its theorem. It speaks of a start whose memory has the spare regions, and of runs whose
calls nest no deeper than those regions allow; for a deeper run (`Deep`; `Deep.shallow` says when there is none) it says nothing. There is no
such theorem for a start followed by `main`, or for calls one after another.

The step `site` changes what the call-site word holds at a call that does not read it, so its last text does not refine the one before
it. When the plain stage refuses such a pair, `Opt.Word.worded` looks for a plan for the whole program and `Plan.check` judges it: the word is equal
in both texts wherever a function reads it. The texts before and after that step are then judged on their own. `told_worded` is the theorem:
every run of the last text follows a run of the first one, with the same calls to the outside, results and traps, and with memories that differ at most
in that word (`FollowsOff`). A stack overflow may come where the first text has a call that is not yet made. `told_worded_roomed` is the same behind steps that
take slots away. A function the plan does not cover keeps its old body; the steps after `site` judge it from there, or it is refused. The plan
knows a constant that the word holds in either text and keeps it over a call of a function that writes the word in neither text, so it follows a store that is gone because the
output has the value already. It also knows the names whose address is a known distance from the thread block (`Plan.spots`): a load at the word's
place that was expanded into the function may become the constant that the word holds, and the instructions that only computed its address may go.
That these names have those addresses is proved for every reachable state (`trace_runs`), not assumed. `Plan.owned` refuses a plan that
places a load, store, copy or fill on the word in this way and does not have it in `strong`. An empty block that only leads to the old
target may stand between a branch and that target. A block parameter may go when every jump to its block passes the same name (`Plan.echoes`): the two names are
equal wherever the parameter is used, which `echo_runs` proves for every reachable state.

`strong` names an access by the way its address was made (`stepMark`): from the thread block, or from a reference to its type, through casts, fields, and `add.wrap` or `sub.wrap` with a
constant on the right, modulo 2^64, also over a call into a parameter, which gets the address that the first call found passes, and back through a result. It does not see an address that goes
through a block parameter, a slice, a slot or other memory, one with an offset known only at run time, or one from other arithmetic. That such an access leaves the
word alone is what `Word` assumes; the checker does not refuse it, and only `irrun --worded` would report it.

The search for a proof is not trusted and has a budget, counted in work and not in seconds so that a verdict does not depend on the machine: it
tries fewer orders for a large function and stops after a number of steps that grows with the function. The refusal says
how many orders were tried. The checkers of the load, slot and late steps also count what a step costs: a function with too many
slots, or with too many reasons to look for, is refused, mostly before the search starts. No function of the compiler reaches these bounds. The first step has
none: a made-up function with 1,280 loops takes it about 20 s.

A step that takes a slot away has a weaker theorem (`RefinesIn`): the output starts with a free region of whole pages that the input
does not have, and calls may not nest deeper than that region allows. `Gate.roomy_sound` is about a run with such steps. The theorems
`irproof_sound`, `irproof_whole` and their mixed forms are about runs without them.

One function under `Held` takes the promise about their own entry from almost all functions of that program: only its starts
keep one, and the other functions are covered as the start calls them, on the first thread. What a new thread enters
(`runtime.thread.entry`) is covered by no theorem in such a program, and the meaning has no second thread in any program:
`thread_clone` is a question to the outside. The compiler is such a program (`parse.ret_fn_clause` rests on `Held`), and it
runs parts of its optimizer and its back ends on worker threads.

A program has one of three states: `whole`, `whole under NAMES`, `in parts`. For each function that rests on an
assumption `irproof` prints a line `under`, and for each step a line `rests` with the names, the number of such functions,
the number of functions without a promise about their own entry, and the starts that have one.

What `whole` means depends on how the text is entered. A Linux program has one start, `runtime.start.entry`. A
wasm32 program has two: the host calls `_start`, which is `runtime.start.entry_wasm` and then `main` in the memory the first
one left. Each is promised, and `irproof_booted` joins them. A library is entered by its host any number of
times. A built release program for wasm32 does not carry the table of source places that its text has, so its report of a
trap says `<unknown>`; the theorem is about the text, where the place stands.

A refusal is not a fault: the checker did not understand the change, and nothing is said about that
step of that function. The steps after it are still checked on the real texts, so a fault there shows,
but no theorem joins them to the steps before. `irproof` prints the function, the step, a class, and a
fingerprint of the two bodies. For a removed check the bodies of the functions around it count too,
because the reason may lie there. A text with a line or an operation that the reader does not know is an
error: `irproof` prints `stopped` with the line, ends with 2, and `proof-gate.sh` reports the program as broken. A text for a target
that the reader does not know gets one line for all of its functions, with the fingerprint `none`: nothing is checked there.

The texts are those of x86-64, AArch64 (with SVE too), wasm32 (with and without `simd128`) and `gpu-sm86`: programs, and libraries
for the CPUs. For the GPU they are the texts of whole programs, not those of kernels, which the compiler does not print. Twelve
numbers of a thread (`tid`, `ntid`, `ctaid`, `nctaid`, three axes each) are constants of a run. The other 61 device operations are
questions to the outside: atomics, loads and stores with an order, fences, barriers, shuffles, votes, clocks, shared memory,
`thread_exit`. The theorem is about one thread. Other threads change its memory only while it asks, so it says nothing about a
plain load or store that races with another thread, and nothing about the order that an operation gives. `scripts/irproof/gpu.sh`
compares the names with the contract (`names`), runs the planted faults (`faults`) and judges the programs of
`tests/conformance/gpu` (`programs`).

The operations of a wasm program (`wasm_heap_base`, `wasm_memory_grow`, `wasm_memory_size`,
`wasm_unreachable`) and of a library (`lib_abort`, `lib_region`, `lib_relocated`, `lib_resume`,
`call_on_host`) are questions to the outside, like a system call: a step has to keep them, their order and
their operands. `contracts/intrinsics.md` says that `lib_abort` and
`lib_resume` do not return and that `lib_region` always gives the same number; the meaning does not, so a step
that used it would be refused. `thread_block` reads the first word of the block on x86-64; a library
computes the address from the stack pointer, and `runtime.ctx.init` puts the same address into that word.

The report puts the classes `differs`, `noReason` and `text` first: a text that is not the one the step makes, a check that is gone without a
reason, a text that cannot be read. Only the step `late` has shown them so far, `differs` where the last phase joins byte loads and `noReason` where
it needs a fact that the checker does not have; there they stand with the other refusals. The other classes do not mean that all is
well: most planted faults in the later steps end as `search`, as does a change the search has no rule
for. The search of the clean-up step tries up to 25 orders and the one of the load step ten, each on a whole function, so a
large function can be refused although each part of it would be accepted. So a new refusal has to be read by a person before it is taken for a gap of the checker.

The theorem does not say that the compiler is right. It says nothing about the steps before the
lowered text (parser, types, borrow check, lowering, drops) and after the one of the last phase (machine code),
about a program that nobody checked, about work the program did after it went wrong, or about speed.

## Trusted

- `IrGate`: the script that calls `irproof`, and that the texts are the ones the compiler goes on
  with. `formal/gate/text-is-program.sh` tests the last one for the programs of `gate/runs.txt` and the compiler: a program built from its
  printed text is the same file, for each of its targets, release and debug. In a release build it builds from the optimized text and from the one after
  the last phase, which is the last text that a checker sees. After that the compiler still splits wide vectors, and a library drops
  functions; the test covers the first and not the second. CPU features are a condition of the checker
  for expanded calls, and no theorem speaks of them.
- `IrCode`: the theorems are about Lean definitions made from the compiler's text by the reader,
  `Extract` and `Write`, which have no theorem. `ircode --compare` tests that the text of today gives the
  same definitions, and `scripts/ircode/same.py`, which shares no code with them, compares the
  definitions with the text once more. Calls of `runtime.errtrace` are cut to their sites in both.
- `Ir`: that it describes the compiled programs. `irrun` compares it with them; it is not proved. The
  result of a float or vector operation is a fixed function of the bits of its operands, also for the
  sign and payload of a NaN, where a CPU may choose. A byte copy is one step, where the back end may
  call a copy function of `std`.
- `IrText`: nothing but the reader says what a text means. It is tested by printing back, by planted
  errors, and against the grammar and the compiler's own layouts.
- `IrRun`: `Soft` (floats, vectors), `Host` and `Linear` (the host of a wasm program), the table of system call numbers in `Numbers`, and
  the four watches (`--held`, `--aimed`, `--housed`, `--worded`), which only observe a run. Each answer of `Host` is tested against the rule in `Linux`.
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
- `Checked`: the mirror follows `wcheck.stv` one function per function, by hand. For the functions in
  `IrCode.Final` the correspondence is proved; for the rest `scripts/ircode/verdicts.py` tests it. Its
  sort is trusted to be a permutation. The mirror has no `RJ_ENTRY`, no ASSERT, GETTER, ENSURES and ARG
  sources and no facts of a shifted constant: there the script expects a refusal of the mirror and
  counts it as `beyond the model`.
- `Core`: that its models are the types of `std` and `runtime` they are named after. They were
  matched by reading. The heap is `runtime-wasm/heap.stv`; of the allocator of `runtime` only
  the free lists, the cutting of a region and the page stock have a model (`Blocks`).
- `Model` and the libraries over it: that memory, borrows, the IR steps, the array and arena
  code, the lock word and the chunk formulas are those of `std`, `runtime` and the compiler. It
  was matched by reading; nothing in this tree tests it. The checkers in `Calls`, `Linear` and
  `Invariants` are not the compiler's; most of what they accept is not in the compiler yet.
- What the outside does: it writes only inside the buffer it was given (`Boundary.Tidy`), fills
  what it reports unless the buffer was filled before, keeps no pointer, and a device stops after
  a successful wait. A count can be tested; these can not.
- In `Checked`, not in `IrElide`: an integer field behind a `&` parameter does not change during the call, no step makes a fn
  value of an unchecked copy, and an answer has its declared type. The machine of `Checked` has no step for
  the other cases.
- An allocation is a new block that overlaps nothing. `Core.Blocks` and `Core.HeapRuns` prove
  this for their models of an allocator; the other libraries assume it.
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
`implemented_by`, `extern` or `unsafe`, except in the commands of `A64Run` and `A64Stave` that read a definition to
write a proof term, which the kernel then checks. The library `Axioms` follows every theorem of the other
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

```
lake exe ownoracle gen --seed S --n N --out DIR
python3 scripts/oracle/own.py check STAVE STD_DIR DIR
python3 scripts/oracle/own.py search STAVE STD_DIR .lake/build/bin/ownoracle --seed S --n N --out DIR
python3 scripts/oracle/own_planted.py STAVE STD_DIR DIR
```

do the same for programs with owned values, and compare each printed line: the drops with kind and number, and values of integers and `bool`, among them
negative ones and those of 2^31 and more. `search` makes the programs, deletes what passes and shrinks what differs or is refused; `shrink --index I`
does it for one program. The small program can show another difference than the one it came from. A difference is a wrong model, a wrong program
or a wrong compiler: the text of the language decides. The job `formal` runs `ownoracle selftest` and `search` for the seeds 1, 2 and 3 with 50 programs each,
and one refused program fails it: a change of the language that refuses a form has to change `StaveOwn/Gen.lean` too.
`own_planted.py` plants 13 kinds of faults in the first IR text (a drop left out, done twice, too early or in another order, a
swapped branch, a lost store, ..), builds it with `stave ir build` and says which of them the output shows and why not the others.
`ownoracle selftest` fails when a form of the fragment is in fewer than 2 % of the programs, `ownoracle power` plants changes in the source and asks only the model.

Two forms are left out unless a switch asks for them:

- `--cond-temps`: temporaries with a drop in the condition of a value `if`. The compiler drops them at the end of the whole statement, the model
  before the branch runs, and the text can be read both ways.
- `--lost-proofs`: programs in which the optimizer can lose the proof of a bounds check it removed. A release build then ends with exit 3 and
  `bounds audit: .. Elem access without a bounds check or proof`. The check was removed because of a test such as `i < n` or an unsigned `x % n`, and then
  a call was expanded with a constant 0 for `n` (a number, or the length of an empty slice). Without the switch no unsigned `%` has a divisor
  that constants can make 0, no unsigned number is tested with `< 0` or `>= 0`, and no sub-slice is empty by constants alone. That does not cover the
  whole class: a number that becomes 0 only when a call is expanded, tested against a length, can still meet it.

What the programs never hold: integers other than `u32`, `i64` and `usize`, floats, `Vec`, tuples, closures, methods, `?`, threads, views, `rec fn`, `match` as a value, guards, or-patterns, `else if`, `c.select`,
`[e; n]`, `for` over `&a`, arrays of length 0, a name declared twice, the fields of a literal or pattern in another order than declared, a struct pattern
for a struct without fields (the grammar has none), and two live `&mut` to different fields of one value except in `mem.swap` or as names of one pattern.
A program that traps before its 15th line of output is replaced by another one, at most four times.

```
lake exe irtext check TEXT..
lake exe irtext plant STEP TEXT..
lake exe irrun [--types] [--held] [--aimed] [--housed] [--worded] TEXT
lake exe irkit pair [--open] INPUT OUTPUT
lake exe irkit plant [--open] STEP INPUT OUTPUT
```

read IR texts of one program and print them back; plant errors in the text and count what the reader lets
through; run a program by the meaning; check one pass over a whole program (`--open` where it expands
calls, `--part K N` for a share of the functions); plant faults in the output of a pass. `scripts/irtext/check.sh` does the first for a directory
of programs. `scripts/irrun/compare.py --compiler STAVE --irrun IRRUN ROOT..` (Linux) compiles programs,
runs them both ways and exits with 1 when one differs or goes wrong, with 3 when too few give a result on both sides. With `--target` it runs AArch64
programs in `qemu-aarch64` and wasm32 programs in `node`. `irrun` knows only the system calls of x86-64: the host
translates the number of each call that an AArch64 program makes. A wasm32 program has no output and its host does not see what `main` returns, so it tells its
result by a trap; one whose `main` returns another value than 0 counts as `unseen` and not as equal.
The meaning has no end of the stack, so a program that uses its stack up differs. The bits of a NaN are open in the language: a program
that tests them can differ too. On AArch64 `irrun` tells a program of no CPU feature, so one that asks for the features stops with `UnsupportedCpu`.

`irrun --held` watches the assumption about integers behind a `&` parameter: from the entry of each function
with a parameter `&T` (`T` not `UnsafeCell`, no slice, no `str`) until it returns, two reads of the same
integer of that `T` outside an `UnsafeCell`, by whatever pointer and in whatever function, have to give the same bytes. It
prints each pair that differs and how many reads it compared. It sees only the runs it is given, one
thread, and only reads. `scripts/irrun/shared.py` writes random programs with many such reads, and
`gate/planted-runs/held.ir` has three writes that it must report and three that it must not.

`irrun --aimed` watches the other assumption: no call through a fn value enters a function that the text gives no
address of. `gate/planted-runs/aimed.ir` computes such an address from another one. Functions that rest on an assumption and that
no watched run reaches are untested.

`irrun --housed` watches `Present`, `Unseen` and `Spared`: a reference that enters a function points to a live region of its size, no name but
its own touches a private slot, and the outside neither gets a place in one, nor changes one, nor goes past the live regions. On wasm32 the outside
has no ranges to look at. `gate/planted-runs/housed.ir` has five functions that it must report and two that it must not.

`irrun --worded` watches `Word` on the text before the step `site`. A first run finds the word: where the store of the text puts it when a function that
stores or reads it runs for the first time. A second run asks at every state:

- in such a function, whether the word still lies there, in a live region that can be written;
- whether an instruction that `strong` does not name reads or writes one of its four bytes, or a `ret` takes them away. A load of a neighbour that overlaps counts;
- at a question to the outside that `strong` does not name, whether an argument points into the word, and whether any answer that the rules of `Linux`
  allow could read or change it, not only the one that was given;
- whether a call through a fn value or `call_on_stack` enters a function whose address the text never takes. It asks with the list of the plan, so it also reports the few functions
  that `--aimed` leaves out.

`Worded.Look.sound` proves that each clause of `Word` holds at a state where nothing is reported, for the system calls as `Linux` states them, and `Worded.Clean.sound` says it of
all states of a run. The names come from the text alone; the plan of `irproof` may free more functions, and then it asks for less (`Worded.Wider.watched`). One
run cannot see the states that another input, another answer, other places of the slots or other bytes of fresh memory lead to, nor a second thread: a program ends at `thread_clone`. And whether the
real system keeps to the rules of `Linux` is not tested. On wasm32 the store has another form, `site` changes nothing, and nothing is watched. The last line says so for each text in which no such function ran, with
the reason. The gate prints the name of each such text and fails when the reason is that there is no plan for the store, except on wasm32.
`gate/planted-runs/worded.ir` has ten functions that it must report and four that it must not.

The compiler itself is too large to be run by the
meaning, so its functions that rest on one are untested: those under `Word`, `parse.ret_fn_clause` under `Held`, and `cast_core`,
`convert_int_const`, `float_to_int` and `float_to_int_exact` of `a64.cast` under `Exact`. Under `Word` these are a large part of the functions of the compiler. The cards of `bench/cards` are not run with the watch either. The rows `rests` in the result of the gate have the number for each program.

```
lake exe irproof steps
lake exe irproof all LIR IR INLINE ... LATE
lake exe irproof planted gate/planted
lake exe irproof spoil STEP STAGE INPUT OUTPUT
```

check all steps of one program; run the planted faults; change one operand, constant, place, target or
instruction after the other in the output of a step and run each change that is still accepted
against the input. `tools/ci-step/proof-gate.sh K/N` (Linux) does this for all test programs, 60
random ones and the compiler, and `--faults` runs only the tests of the checkers and of the
script itself. Every program is checked for the target its header names, debug and release; a tenth of them
also for `wasm32+simd128` and a tenth for `aarch64-linux`, chosen by the name, and `--all` takes all of them. A chain of
texts is named by program, target and build.

The script reports and does not judge the compiler: what is refused, what rests on an assumption, what was counted and what
differs goes to `target/proof-report/K-of-N.txt`, and nobody edits a list when the optimizer changes. It fails only
when it is broken itself:

- a checker is killed, ends without a verdict or runs into its time limit,
- a text is missing, empty, unreadable or of another step; `late` and the list of functions that are switched off have to come from the build itself,
- the run with a spare region ends without a verdict,
- far fewer programs or chains are found than `gate/least.txt` says (a shard owes its part of the chains; where that part is below 20 it is not counted),
- a planted fault is accepted, or a changed text is accepted that runs in another way,
- fewer than nine of ten runs give a result by the meaning and as a built file. A text that `irrun` cannot start or cannot answer has
  no result, so a change of the runtime that it does not know shows here.

It reads these files in `formal/gate`:

| File | Content |
|---|---|
| `planted/` | pairs of small texts for each step, one with a fault and one without, written before the checkers; `list.txt` says what is wrong and with which arguments it shows; `open.txt` names the pairs without a fault that are still refused |
| `near/` | `checks.stv`: index tests that each stop one step short of a rule for removing checks, so that a compiler that oversteps the rule loses a check here. `shared.stv` rests on `Held`, `callers.stv` on `Aimed` too. `variant.stv` matches on an enum with one variant |
| `behind/` | programs that are also run for x86-64, AArch64 and wasm32, debug and release, each with something that only a back end can get wrong: a signed `match` with nine cases, a shift by the width, a product that is subtracted, a remainder by infinity. `memory_grows.stv` has a block across the first end of a wasm memory |
| `least.txt` | how many programs, and how many chains for a target, a run finds at least; the third column is for a run without `--all`. Far below today's numbers, so it need not follow them |
| `printed/` | texts that the compiler's printer has to give back as they are, beside those in `tests/ir/print_golden` that its loader takes. No program reaches a constant of type `bf16`, so one stands here |
| `planted-runs/` | texts that `irrun` runs, with something in them that a watch must report, and a text for the small stage with an assumption |
| `source/` | for `SrcOps`: the program of the selftest, the programs of the report with the least it has to find, and the known refusals |
| `runs.txt` | the programs that also run by the meaning of the IR and as built files |
| `targets.txt` | program, target, and `tenth` or `all` where not every run takes it. `*` is every program that has no line of its own; `none` is a program without a text |
| `removable.txt` | golden texts that a checker could replace. State `copy`: the text beside it has the same lines; `scripts/irproof/copies.py` shows it and that the compiler makes that text with the other first line. `waits`: every function is accepted and every fault that shows is refused. `alone`: no text of the step before is there, so it also guards lowering. `choice`: it guards where something is put, which no checker sees. `refused`: a function in it is refused. `scripts/irproof/candidates.py --write` measures the numbers and the refusals again; the other states are a judgement |

```
scripts/irproof/report.py [--strict] [--lists DIR] BASE HEAD
scripts/irproof/report.py --whole DIR
```

The first says in markdown how the results in `HEAD` differ from those in `BASE`: new refusals by function and reason, new functions
under an assumption, programs that lost a text, changed instruction counts, and new differences (a file that is not the
one its text gives, a run that differs, a function of the compiler that no longer is the one with a theorem). A refusal is
the same one when program, target, build, function, step and class are; the fingerprint is not part of it, because a change of the library
changes it. The report says which known refusals are about another body than before, as a second fault in such a function
would not show. Refusals that only the run with a spare region tells have rows of their own (`roomed`). `--lists` writes `refused.txt`, `rests.txt`, `notext.txt`, `counts.txt` and `found.txt`. The second form
exits 0 when `DIR` has every shard and each passed.

Each run also prints its time: for each step, for the steps after a refusal, for the run with a spare region, and by name each check of one function
that took longer than 10 s. The report lists those too. A slow check is no difference and fails nothing.

`--strict` makes the report fail when a refusal or a difference is new, when there is nothing to compare with, or when a shard is
missing or failed. It is off. Once a
test or a golden text is removed because the checkers replace it, it has to be on: set `PROOF_STRICT` in the job `proof-report` and
make the job `check` wait for that job.

The jobs `proof-gate` and `proof-report` in `.github/workflows/check.yml` do this. A pull request is checked in four shards, with a tenth of
the programs for wasm32 and AArch64; a push to main in eight shards with `--all`. The report compares with main's last
run, which each whole push to main leaves in the cache, and stands in the job summary. The required `check` job waits for neither.

The `formal` job in `.github/workflows/check.yml` runs `lake build` and `lake exe oracle selftest`
on non-docs-only changes after `scope` succeeds (even if `seed` fails or is skipped), and when
`seed` builds `stage1-bin`, also `scripts/syntax/samples.lean` with `scripts/syntax/check.sh` and
`lake exe oracle gen` with `scripts/oracle/check.sh` (seeds 1, 2 and 3, 50 programs each) against
that compiler. It also runs the planted faults of `a64leaf` and `x64leaf`, the recorded answers of a CPU for `x64test`
(`scripts/x64/check.sh`), requires that `a64leaf` and `x64leaf` accept the functions named in `scripts/a64leaf/accepted.txt`
and `scripts/x64leaf/accepted.txt`, and runs `scripts/irdrop/check.py` on `scripts/irdrop/roots.stv`, `far.stv` and `loader.stv`.

The required `check` job fails when `formal` failed, was cancelled or was skipped. Only for a docs-only change `formal` is
skipped and `check` passes. So a change of the compiler alone can fail `check` here: when the machine code of a listed function has a new form that
the checker does not know. Read the new code first. If it is right, teach `A64Leaf/Check.lean` or `X64Leaf/Check.lean` the form, or take the
name out of the list and say so in the pull request.

```
irwf check TEXT..
irelide pair [--wide] LIR IR
irelide rest LIR IR
ircalls pair IR INLINE
irarms pair [--exact] INLINE CLEAN
irbase pair CLEAN OPT
```

test that texts are well formed; check one step of a program and print a line for each refused
function. `dirs DIR..` does it for directories with the texts of a program, `plant STEP A B` plants faults
in the second text, `--only FN` and `--part K N` take a part of the functions. `irelide wf TEXT` asks only
for the dominance tables, `irarms why --only FN INLINE CLEAN` prints where the search stops. `--wide` and
`--exact` take the wide form and print `under NAMES: FN` for each function that rests on an assumption. `irelide rest` prints for each
such function whether it rests on fields (`Held`) or on its callers (`Held` and `Aimed`). Exit 0: nothing refused.
Exit 1: refusals. Exit 2: a text that can not be read, is of another level or is not well formed, or a
wrong command line. `irproof` exits 3 when the texts have an instruction that the reader does not know.

```
irdrop map [--table BYTES] [--stack BYTES] [--quiet] OPT_TXT MAP_TXT
irdrop texts [--quiet] BEFORE AFTER
irdrop plant [--step N] [--table BYTES] [--stack BYTES] OPT_TXT MAP_TXT
python3 scripts/irdrop/check.py --stave STAVE --irdrop .lake/build/bin/irdrop --plant 1 scripts/irdrop/roots.stv scripts/irdrop/far.stv scripts/irdrop/loader.stv
```

`map` takes the functions with a record in the map as the ones that are kept. It accepts when each record names a function of the
text, no kept function refers to one that is gone, and every root is kept: `main`, exports, the program entry, `runtime.panic.trap` and `begin`, the
signal handler, the thread entry. On Linux a program whose text calls C has to keep one of the functions that do: its runtime was built for the C library.
A Linux program that calls no C and holds `intrinsic.dl_open` has to keep one function that does: its runtime was built for a dynamic image. A Linux program
with `main` whose text has no program entry or no `runtime.panic.trap` is refused; a text without a signal handler or a thread entry is not, since a program can do without them. A reference is a call, a function as a value, and an operation whose machine code calls a runtime
function (`hidden` in `IrDrop/Cut.lean`); it also refuses when the machine code of a function uses a function that its text does not name.
`--table` compares the bytes of `__stave_pc_table` as well, `--stack` those of `__stave_stack_table`. `plant` changes a kept
function, takes out functions that are called, whose address is taken, that only machine code reaches, that are roots, that call C, or that open a library, and shifts the
rows and the table: each fault has to be refused. `check.py` builds the programs and cuts the tables out of the ELF file;
`--sweep JOBS` does it for many programs, skips those that do not build, and prints one line of totals. `--tight` also refuses a program that still has a function that
no root reaches. Exit 0: accepted.
Exit 1: refused, or a planted fault accepted. Exit 2: a file that can not be read.

- `Cut.runs_same`: a kept function starts in the same state before and after the step, and from there every run has the same steps.
  It assumes `Placed`: no code address belongs to a function that is gone. `Cut.placed` gives that when code addresses belong only
  to roots and to functions whose address the kept code takes.
- `Cut.alike_from`: the same without `Placed`, for a start from which no run of the program before the step calls a function that is gone.
  `Cut.strays`: such a call can only go through a function value or `call_on_stack`.
- `rows_sound`: both directions of "means the same" for what `irdrop map` accepts. `trace_right`: with `--table`, the entry the table
  gives for an address inside a kept function is the site of that function. `calls_named`: a function that the relocations of a kept
  function name is one that its text refers to, or a root.
- `flaw_cut`: what is accepted is a `Cut`, whose `hosted` and `loaded` say that the image stays as dynamic as the runtime was built. The theorems above
  use one `World` for both programs, so these two rules, not the theorems, stand for the choice between a static and a dynamic image.
  An `intrinsic.dl_open` counts in every block, also in one that nothing reaches.
- Not covered: there is no text after the step, so `map` takes the kept functions as they stand in the last text; `texts` compares two texts. That
  the machine code of a kept function is right is left to `a64leaf` and `x64leaf`, which do it for some. What the x86-64 build changes
  between the last text and the step (contracts/opt-late.md) is not looked at. wasm32 and the Windows targets have no map.
  For `aarch64-macos` the handler of signals, `runtime.start.macos_signal`, is not among the roots, because only `__stave_signal`, code of the compiler without IR, calls it: a step
  that lost it would be accepted, and it and what only it calls count as kept but not reachable.

```
ircode --compare IR IrCode/Wcheck.lean
python3 scripts/ircode/same.py IR IrCode/Wcheck.lean
python3 scripts/ircode/verdicts.py --compiler STAVE --tree .. --ircode .lake/build/bin/ircode --out DIR
```

compare the functions with a theorem with the text of `stave check compiler --release --dump=ir`, and
`check_func` with its model. When the first one reports a difference, `wcheck.stv` or the optimizer
changed what the theorems are about: `ircode IR > IrCode/Wcheck.lean`, read the difference, and run `lake build`.
For another program, `ircode --module NAME IR FN..` writes the functions under `Ir.Code.NAME`, so files with
different names can be imported together, next to `IrCode.Eval` and `IrCode.Wcheck`.
If a proof breaks, the function computes something else or in another way, and the proof has to follow.
The last one replays the witnesses of `compiler/ir/src/test_wcheck.stv`, asks for every single edge over
the texts in `scripts/ircode/modules.txt`, and changes rows of real witnesses; it fails on a difference or
when a reason to refuse never occurs. Given `lir` texts of programs, it changes their witnesses and texts too. `--faults scripts/ircode/faults.txt` plants faults in `wcheck.stv` and
fails if one is not found. These three run in `proof-gate.sh`, the faults do not.

## Not covered

- More than one round of call expansion. With `--limit rounds=2` the text of the phase `inline` already holds clean-up from
  between the rounds, and the checker of that step knows only expansion: it refuses a quarter of the functions. `limits.rounds`
  is 1 today. To raise it the compiler has to print a text for each round.
- A release program of the optimizer's own phases as a whole. On x86-64 and AArch64 every one is still `in parts`, also with spare
  regions. `runtime.start.boot_init` is refused in all of them: the input loads an array once, the output loads one element of it several
  times, and bytes that were never written may read differently each time.
- Values that are kept over a call of the call-site store (`runtime.panic.set_user_site`, which writes one word of the thread's
  block). The load checker forgets what it knows at such a call; nothing says that a pointer of the function cannot lead to that word. In
  the compiler this is by far the most frequent refusal.
- Values that are read through a parameter `&T` or `&mut T` and kept over a store to a slot of the function or over a call. The checker does not
  use that the borrow check keeps the two apart. Besides `boot_init` this refuses the load step
  of `runtime.cpu.lookup` in most programs, and of `std.fmt.format_dec` where a program prints a number.
- Traps that a loop moves over a call-site store, slots that are written through `addr.elem`, tests on a bool that is not a
  compare and is lost where paths meet, and byte loads that the last phase joins to one. Such functions are refused.
- Loops that clear memory with 16-byte stores of a `vec.splat`. The model leaves the value of `vec.splat` open, so the step `loops` refuses every
  function with such a loop. The rule is proved for a world where each lane has the value (`Fixed.Splat`, `fill_good` in `IrLoops/Wide.lean`) and
  switched off (`fills`), because no assumption says it.
- A length in a nested field behind a `&` parameter that is read twice. `Held` speaks of direct fields only, so the step `late` finds no reason for a
  check that is gone because the first read was compared. With the memory phase off, the compiler has many of these.
- The compiler's own release build as it is shipped, in a run of `proof-gate.sh`. `irproof` ends on it, but needs about eight minutes
  on 14 threads and 9 GB of memory, so the script checks it with the memory and the scalar phase off, and the report names that run `with
  mem=0,scalar=0`. `PROOF_OWN_LIMITS=` (empty) checks the shipped one.
- The audit of the removed bounds checks (`compiler/ir/src/baudit.stv`). The checkers compare texts; that a text has no access
  without a proof is what the audit says, and only its own tests and `stage1-irmut.sh` test it.
- What a `requires` clause, lowering, drops, or a decision about which calls to expand should be: the first text is taken as the meaning of the program,
  and each right text is accepted, also a slow one. `SrcOps` checks one part of lowering, the checked operations. Random programs
  with owned values (`StaveOwn`) test the drops, and only for the forms of that fragment.
- The compiler itself: front end, lowering, optimizer, backends, the machine. `IrGate` checks what the
  optimizer made of a program, `IrCode` has theorems about nineteen functions of one file.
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
- Copies of bytes, byte views, UTF-8, cells next to plain fields, the memory of a GPU,
  and of the allocator what the table of `Core` leaves out.
- Of the owning types: views of one type as another, the layout of slices, entry points, signals,
  calls of C, tables the compiler writes. These rest on assumptions.
- Weak memory, threads that start threads or allocate, more than one lock with data, and that a
  program ends.
- Compiler divergences the oracle finds; `oracle gen` leaves them out unless `--keep-known`:
  `requires(!(v0 == 1u8))` stops the compiler with an internal error.
- Programs the compiler rejects although they are well typed here: a literal shift amount
  outside the width, a `requires` that provably fails, a call cycle without `rec` marks
  (E1402). Such programs run in the model.
- In the core language: `ensures`, compound assignment, references, structs, enums, `match`,
  slices, generics, `for`, floats, SIMD, threads, GPU.

## `A64Leaf`

`A64Leaf` checks the AArch64 machine code of one leaf function against its IR, and proves that the check is right.
The checker `checkLeaf` runs both sides symbolically, block by block, with the IR semantics `Ir` and the machine model
`A64` (`A64.decode`, `A64.step`). The hint that `checkLeaf` takes from the map `stave.map 1` is not trusted: the theorems hold for every hint,
so a wrong hint can make the checker refuse and never makes it accept wrong code. The trap environment `TrapEnv` is trusted: the
address of the trap handler, and the table that gives the kind and place of a trap instruction.

`checkLeaf` first adds to each block the values that live into it as parameters (`closeFn` in `Leaf/Live.lean`), and the theorems speak about the function
as it was. A block may carry conditions on its parameters, which every jump to it has to imply. It may also take a register as a constant,
which has to be in the register on every path to it. A jump may lead through blocks that have no machine code of
their own, also through a compare with a `cbr`, and to a `panic` block. Two blocks that both have a cut may not start at one address.
`a64leaf` runs `checkBoth`. It refuses a map that leaves out a block other than the first, or gives two blocks with code the same address. Then it checks twice: first with the blocks of the map, then with the blocks without code left out. By `both_ok` an accepted function is one that
`checkLeaf` accepts for the same code and the same frame.

### What is proved

The theorems of the first five rows share these premises: `checkLeaf` accepted, the layout has the frame mode of the hint, and `EntryRel`
holds for the machine state at the call. The rows name what they need besides. `EntryRel` says that the code is in memory, `pc` and `sp` are where the layout
puts them, the arguments are in their registers extended to 64 bits, `tpidr_el0` (`x28` for `aarch64-macos`) is the address that the IR memory names as the block of the thread
(`Ir.Mem.thread`), the stack frame is mapped, the memory of the IR and of
the machine agree, and code, frame and IR memory lie apart. Loops, traps, frames with spills and frames that save registers of `x19` to `x28` are
included: at a block that is not the first, each saved register has to be in the slot the map names. Only the axioms `propext`,
`Classical.choice` and `Quot.sound` are used; `Axioms.lean` checks it.

| Theorem | Says |
|---|---|
| `checkLeaf_sound` | an IR run that ends, and whose loads read only written bytes, is matched by a machine run. For a return (`ExitRel`): at the return address, same value, same memory, `sp` and the registers `x19` to `x30` as at the call. For a trap (`TrapRel`): at a `brk` or `udf` for which `TrapEnv` gives the same kind and place, or at the first instruction of the trap handler with them in `w0` and `w1`; same memory |
| `checkLeaf_sound_ret_footprint`, `checkLeaf_sound_trap_footprint` | the same, and every mapped byte outside the live regions of the IR and the function's own frame keeps its value |
| `leaf_forever` | an IR run that never ends, and whose loads read only written bytes, is matched by a machine run that never reaches the return address or a trap |
| `leaf_machine_run` | the other direction, also when the IR reads bytes nobody wrote: the IR can go wrong, or the machine reaches an end the IR can reach, or both run forever |
| `leaf_every_run`, `leaf_forever_iff` | when no IR run reads an unwritten byte (`ReadsInit`): every IR run is wrong or is the one the machine does; and if the IR can not go wrong, it runs forever exactly when the machine does |
| `Source.source_sound` | from the IR before the optimizer: `IrGate` ran on the texts of all stages with the report `r`, `checkLeaf` accepts the code against `r.last`, and `Source.Entry` holds, which is `EntryRel` said of the first IR. Then the first IR has a run that goes wrong or that the machine matches (return, trap or forever). `r.last` is the last text, except that a function a stage was refused for keeps its version from before that stage |
| `Source.source_sound_mixed` | the same for `IrGate` with stages that rest on assumptions |
| `Source.source_promise` | when every run of the first IR is right, ends without a trap and returns only what `P` allows, the machine code returns such a value and memory |
| `checkLeaf_entry_exists` | `EntryRel` can be met for every accepted function, given an aligned code base, room for the frame and a return address outside the code. The state has zero arguments and an empty IR memory, so a function that reads or writes memory goes wrong from it; `WitnessMem` has a state with memory |

`Witness`, `WitnessMem` and `Forever.Spin` apply the theorems to concrete code: a loop, a frame with spills and
a store, an overflow trap, and an endless loop. `Source.Pick` has a function of four IR blocks and its machine code for a one-block form of it.
The one-block form and the certificate for the step between them are written by hand, so `Pick` uses `Source.matched`, on which `source_sound` rests. No
example in the kernel goes through `source_sound` itself. `Planted` proves in the kernel that single faults are refused, each beside an accepted twin.

### `aarch64-macos`

The target in the head of the IR text decides the rules. The theorems are the same ones; two things differ, and `A64Leaf.inX28` is the only place that asks for the target.

- The block of the thread is in `x28` and not in `tpidr_el0` (`Homed`, `homeOf`). `x28` keeps its value through a function, and the checker refuses a map that saves it.
- `Mac.fits` reads every word of the function, also the words of a constant between the code. It refuses a word that names `x18`, that writes `x28`, that names `tpidr_el0`, or that
  is `svc`. `closed_tame` says that no word of a function in the closed set that the model decodes does one of these; `a64leaf` has the same guard (`Mac.guarded`). Which registers an
  instruction names and writes stands in a table, `Mac.regs`, and no theorem ties it to `A64.step`. A word that the model does not decode passes the scan; the checker refuses it on every
  path it follows, so it can only stand where no path of an accepted function comes. The kernel may change `x18` and
  `tpidr_el0` between any two instructions. The model `A64` has no such step, and no theorem has one. For an accepted function it would change nothing that the function reads.
  For a given function it is part of what is assumed, see `CloseSetMain.lean`.
- `a64leaf` and `closeset` take `--stubs FILE`, the stubs that the linker made for the functions of libSystem: `stave.stubs 1`, then for each stub, by address, `stub 0xADDR NAME
  LIBRARY`. For each branch of the map both programs compare the name in the map with the name of the stub it leads to. A branch out of the text that leads to no stub, or that the
  map does not name, is refused, and so is a branch into the text that the map gives the name of a C function. Words that a literal load of the function reads count as no branch.
  For each function the stubs that its code calls have to be the C functions that its IR calls. `a64leaf --stubs` needs `--linked`. A stub inside the text is an error, and so are two stubs of one name, a stub from another library than the IR names, and a table of stubs for
  another target.
- A function that calls a C function itself is refused, with the names of the C functions, whether its variadic arguments are in the right place or not. A map for Linux beside an
  IR text for macOS is an error, and so is the reverse.

### What is not proved

- Only what the checker accepts: leaf functions whose parameters are integers, `bool`, `char`, pointers, slices or strings in at most eight registers. The
  result may also be a struct or a tuple of these. A second pass takes structs, tuples and enums of up to 512 bytes, see `Leaf/Lower.lean`. A function that makes its stack slots at its head is accepted. So is one with calls when its values are scalars and it has no slot. Floats, SIMD
  other than copies, and atomics are refused. So are frames over 4,096 bytes, unless the prologue goes down one page at a
  time and writes to each page, without a loop. Weak memory is not modelled.
- The checker refuses much correct code. In a release build of the compiler for `aarch64-linux` it accepts only a small part of the functions, most of them short;
  `scripts/a64leaf/corpus.py compiler` counts them.
  Among them is code in which the compiler left out a check because an earlier branch already excludes the trap, such as `n - 1` on a `u8` after `n == 0`
  (`call_known` in `scripts/call/call_suite.stv`). `x64leaf` refuses it too.
- The ARM model itself is trusted. So are the semantics of the IR, the way from Stave source to the first IR text, the ELF file and the loader.
- The trap environment is trusted. For `udf` the kind and the place come from the trap table alone, for `brk` the place does. For a call
  of the trap handler the statement ends at the handler's first instruction, and what the handler does is not covered.
- `EntryRel` is an assumption about the caller. Nothing proves that compiled callers meet it. A C caller does not have to extend narrow arguments.
- Nothing is said about the machine when the IR can go wrong. For a run that never ends nothing is said about memory: only that
  every step succeeds and that neither the return address nor a trap is reached.
- `x18` and the vector registers are not mentioned in `ExitRel`. Stack overflow is outside: the frame is assumed to be mapped, and
  no theorem speaks of a guard page (`Layout.guardSpan` may be empty).
- In the model a mapped byte can be read and written, and a plain load or store needs no alignment. A write to a read-only page and the
  alignment fault of a machine with its MMU off are outside.
- Signals and interrupts are not modelled. The checker refuses an access to the own frame below the current `sp`, where a handler on the same
  stack may write (`symFrameAddrCheck_not_below_sp`), but no theorem has a handler in it.
- The footprint is proved for `checkLeaf_sound`, and is not part of `leaf_machine_run` or the `Source` theorems.
- No program runs the whole chain of `source_sound`. `a64leaf` reads the last IR text alone and `irproof` reads all texts
  together, so an accepted run of both does not yet give the premises of the theorem.
- The program `a64leaf` around `checkLeaf` is not proved: reading the files and finding the bytes of a function by the map. `--base` has to be
  the address the code is loaded at, and `--linked` or the trap table has to name the real trap handler. `corpus.py` takes the handler from the
  symbol table of the image and compares name, address and size of every function in the map with it.

### Files

- `A64Leaf/Map.lean`: parser for `stave.map 1` and refusal diagnostics.
- `A64Leaf/Spec.lean`: leaf subset predicates, stopped execution relations
  (`A64StepsUntil`, `A64ReachStop`, `A64ForeverStop`), and trap-stub decoding/execution
  (`brk`, `udf`, and `callHandler` via `movz`/`movn`/`movk`/`orr` + `bl`).
- `A64Leaf/Mac.lean`: the scan of a function for `aarch64-macos`, and the table of stubs. The scan is proved, the comparison of the stubs with the map is not.
- `A64Leaf/Rel.lean`: `Layout`, `FrameMode` (`frameless` and `leafFrame locals`),
  `DisjointMem`, `CodeLoaded`, `CodeMatchesText`, `FrameMapped`, `MemAgree`, `ValRep`,
  `ValRepAt`, `CutRel`, `EntryRel`, `ExitRel`, `TrapRel`, and initialized-load IR execution
  (`IrEndsInit`).
- `A64Leaf/Sym.lean`: symbolic expressions, flags, conditions, normalization, entailment, and
  unsatisfiability with soundness proofs.
- `A64Leaf/Check.lean`: the symbolic run of the IR and of the machine code, the cuts from the map, and the matching of one pair of paths.
- `A64Leaf/{Pair,Block,Leaf}.lean`: `checkPair`, `follow`, `checkBlock`, and the checker `checkLeaf`.
- `A64Leaf/Lane.lean`, `X64Leaf/Lane.lean`: places in `checkLeaf` and `checkLeafX64` where a check for aggregates, system calls, stack slots or calls can be
  put in. All four refuse; the checks for these run beside `checkLeaf` and not in it. One that accepts needs its case in `accepted_closed` or `accepted_parts`.
- `A64Leaf/Facts.lean`: guesses the conditions at the start of a block. `X64Leaf` uses it too.
- `A64Leaf/Held.lean`: guesses the registers that hold a constant at the start of a block.
- `A64Leaf/{A64Sound,SymA64*}.lean`: soundness of the symbolic machine run.
- `A64Leaf/Quad.lean`: a load of one or two `q` registers and the store of the same registers right after it, as one step that copies 16 or 32 bytes.
  Any other use of a `q` register is refused, and nothing is known about the registers afterwards. `A64Leaf/QuadRun.lean` runs it on two copies made by the
  compiler, on two loops with post-index written like its long copy, and on planted faults. `scripts/a64run/quad_cpu.sh` compares the loads and stores of the model (`A64/Quad.lean`) with the CPU of an AArch64 machine.
- `A64Leaf/{IrSound,SymIr*}.lean`: soundness of the symbolic IR run.
- `A64Leaf/{PrologueSound,Sound,FrameSound}.lean`: code fetch, trap stubs, prologues, frames, and matching of block ends.
- `A64Leaf/{BlockSound,PairSound,PathSound,CloseSound,EntrySound,WholeDefs,WholeSound}.lean`: one block, then the whole function
  (`checkClosed_blocks`, `checkLeaf_sound`).
- `A64Leaf/{Forever,Footprint,EntryExists,Source}.lean`: the other theorems of the table. `Source.lean` needs `IrGate`, so
  `A64Leaf.lean` does not import it; `lake build A64Leaf` builds it all the same.
- `A64Leaf/{Witness,WitnessMem,Planted}.lean`: concrete code, accepted and refused.
- `A64LeafMain.lean`: CLI executable `lake exe a64leaf`. `--linked ADDR` is for the code of a linked image: the relocations of
  the map count as applied, the trap handler is at `ADDR`, and a frameless function is checked from its first instruction. A map
  with a function that the IR does not have or calls otherwise is an error. A function the map does not name is not checked, and one
  whose range or address in the map does not fit the file is refused. `--stubs FILE` is the table of stubs for `aarch64-macos`.
  `--names FILE` checks the functions named in the file only, `x64leaf` takes it too.
- `scripts/a64leaf/leaf_suite.stv`: 39 leaf functions for exercising the checker, and a `main` that keeps them in the image.
- `scripts/a64leaf/planted.py`: planted faults in code, IR and map that `a64leaf` must refuse, and the unchanged functions it must accept.
- `scripts/a64leaf/corpus.py`: builds a program with `--release` for `aarch64-linux`, or for `aarch64-macos` with `--target`, runs `a64leaf --records --linked`
  on the optimized IR, the code and the map, and counts the functions accepted and refused, with the first reason of the
  checker and every known obstacle of each function.
- `scripts/a64leaf/macho.py`: reads the program that `ld64.lld` wrote and compares it with the map: functions, relocations, stubs and what the loader binds behind them. A difference is an
  error. It gives `a64leaf` the bytes of the finished file, the map with its addresses, and the table of stubs. Code without IR is listed, not checked. The linker writes no symbol for
  a name that begins with `l` or `L`, so less is checked for these: such a function has to be among the function starts, and all uses of such a constant have to give one address in the data. That it is the
  right constant is not checked. The script prints these names. Nothing of it is proved.
- `scripts/a64leaf/macho_planted.py`: planted faults in the finished file, the map and the IR text of `macho_suite` that `macho.py` must refuse, with `--a64leaf` also changed words that the
  checker must refuse. In no CI job.
- `scripts/a64leaf/accepted.txt`: functions that must stay accepted (`corpus.py --require`; job `formal`). The names above the first `source` line are functions of the
  leaf suite, which is built with `--all-fns`. The names below a line `source PATH` are functions of that program: the slot suite and the two suites with calls.
  With `by=leaf` or `by=calls` behind a name the function must be accepted in that way, so that it keeps its contract. The list of `x64leaf` has the same form.
  `corpus.py --target aarch64-macos --require` takes the same list; in no CI job.

## `X64Leaf`

`X64Leaf` checks the x86-64 machine code of one leaf function against its IR, and proves that the check is right. It is
built like `A64Leaf` and uses its symbolic expressions, its symbolic run of the IR and its map parser. The machine side is
`X64` (`X64.decode`, `X64.step`). The prologue and the epilogue are run like all other code. The map and the frame data in it are only
hints: the theorems hold for every hint.

`checkLeafX64` first adds to each block the values that live into it as parameters (`closeFn`). The theorems speak about the
function as it was; that the step changes no run is proved in `Leaf/Live.lean`.

A block may carry conditions on its parameters (`CutSpec.facts`), such as `4096 <= x` after a branch on it. With them the checker sees that an
overflow check which the compiler left out can not fail. `A64Leaf/Facts.lean` guesses the conditions, and nothing is trusted in the guess: each jump to
the block has to imply them, and `X64Leaf/Range.lean` has the proved interval reasoning for it. `x64leaf` runs `checkBoth`: first without conditions, then
with them. By `both_ok` an accepted function is one that `checkLeafX64` accepts for the same code and the same frame.

A jump may lead through empty blocks to a return or to a `panic` block, and several blocks may start at one address. A block without machine code of its own
is accepted when the block it falls into has a larger number.

### What is proved

The theorems of the first five rows share these premises: `checkLeafX64` accepted, the layout has the frame of the hint, and `EntryRelX64`
holds for the machine state at the call. The rows name what they need besides. `EntryRelX64` says:

- the code is in memory at an address that 16 divides, and `rip` is its first byte;
- `rsp` is where the layout puts it, `rsp` mod 16 is 8, and the return address at `[rsp]` points outside the code;
- the arguments are in `rdi`, `rsi`, `rdx`, `rcx`, `r8`, `r9`, each extended to 64 bits, by its sign when the type is signed;
- the frame, from `24 + locals` bytes below `rsp` to 8 above it, is mapped;
- the IR memory is well formed (`Ir.Mem.Ok`), and the memory of the machine agrees with it;
- the base of `fs` is the address that the IR memory names as the block of the thread (`Ir.Mem.thread`); its first word holds what the IR reads there;
- code, frame, IR memory and the guard span of the layout lie apart (text in the IR memory may be the code itself), and none of the spans wraps around. The
  guard span may be empty.

Only the axioms `propext`, `Classical.choice` and `Quot.sound` are used; `Axioms.lean` checks it.

| Theorem | Says |
|---|---|
| `checkLeafX64_sound` | an IR run that ends, and whose loads read only written bytes, is matched by a machine run. For a return (`ExitRelX64`): at the return address, same value in `rax`, same memory, `rsp` 8 above its value at the call, `rbx`, `rbp`, `r12` to `r15` as at the call. For a trap (`TrapRelX64`): same kind and place, same memory. For an IR run that goes wrong it says nothing |
| `checkLeafX64_ret_footprint`, `checkLeafX64_trap_footprint` | the same, and every mapped byte outside the live regions of the IR and the function's own frame keeps its value |
| `leaf_forever` | an IR run that never ends, and whose loads read only written bytes, is matched by a machine run that never reaches the return address or a trap |
| `leaf_machine_run` | the other direction, also when the IR reads bytes nobody wrote: the IR can go wrong, or the machine reaches an end the IR can reach, or both run forever |
| `leaf_every_run`, `leaf_forever_iff` | when no IR run reads an unwritten byte (`ReadsInit`): every IR run is wrong or is the one the machine does; and if the IR can not go wrong, it runs forever exactly when the machine does |
| `Source.source_sound` | from the IR before the optimizer: `IrGate` ran on the texts of all stages with the report `r`, `checkLeafX64` accepts the code against `r.last`, and `Sim.Entry` holds, which is `EntryRelX64` said of the first IR. Then the first IR has a run that goes wrong or that the machine matches (return, trap or forever). `r.last` is the last text, except that a function a stage was refused for keeps its version from before that stage |
| `Source.source_sound_mixed` | the same for `IrGate` with stages that rest on assumptions |
| `Source.source_promise` | when every run of the first IR is right, ends without a trap and returns only what `P` allows, the machine code returns such a value and memory |
| `checkLeafX64_entry_exists` | `EntryRelX64` can be met for every accepted function, given a stack pointer that is 8 mod 16 with room for the frame apart from the code, and a return address outside the code. The state has zero arguments and an empty IR memory, so a function that reads or writes memory goes wrong from it; `SumBytes` has a state with memory |

`SumBytes` applies `checkLeafX64_sound` to 65 bytes the compiler made: a loop that adds up the bytes of a buffer, with two saved registers. The kernel
runs the checker on it, `SumBytes.returns` gives the result 6 for the bytes 1, 2, 3, and two changed bytes (a signed for an unsigned
compare, a register restored from the wrong slot) are refused.
`Thread` applies it to code that returns the address of the thread's block, and has a function with a probed page beside one that leaps over it, which is
refused. `Ends.Spin` applies `leaf_forever` to an endless loop, and `Ends.Overflow` applies `checkLeafX64_trap_footprint` to an addition that traps through the
handler. `Source.Pick` has a function of four IR blocks and machine code for a one-block form of it. The one-block form and the certificate for the
step between them are written by hand, so `Pick` uses `Sim.matched`, on which `source_sound` rests. The machine code of the three is written by hand too, each
beside a changed byte that is refused. No example in the kernel goes through the other theorems of the table.

### What is not proved

- Only what the checker accepts: leaf functions for `x86_64-linux` whose parameters are integers, `bool`, `char`, pointers, slices or strings in at most six
  registers. The result may also be a struct or a tuple of these. A second pass takes structs, tuples and enums of up to 512 bytes, see `Leaf/Lower.lean`. A function that makes its stack
  slots at its head is accepted. So is one with calls or with scalar arguments on the stack, when its values are scalars and it has no slot. Floats, vector arithmetic and atomics are refused. So are frames of 4,096 bytes and more, unless the prologue goes down one page at a time and writes to each page, without a loop.
  The thread's block is read as `fs:0`; the form with `fs:-8`, in programs that link C code, is refused. So are IR operations that are common in Stave: division by a negative constant, `mulWide` unless the next operation takes one half of it, narrow `not`, `rotl`,
  and `switch` on `bool`. Weak memory is not modelled.
- The checker refuses much correct code. In a release build of the compiler for `x86_64-linux` it accepts only a small part of the functions, most of them short;
  `scripts/x64leaf/corpus.py compiler` counts them. Loops that it accepts are, for example, in `SumBytes`, `Ends.Spin`, `planted.py` and `main.sum_to_u64` of the
  leaf suite.
- The x86-64 model itself is trusted, as are the semantics of the IR, the way from Stave source to the first IR text, the ELF file and the loader.
  The model knows a segment only as the base of `fs`, for the load of eight bytes at `fs` plus a constant. It has no check for non-canonical addresses, and checks alignment only for `movdqa`, `movaps` and `pxor` with an operand in
  memory. A mapped byte can be read and written: a write to a read-only page is outside. `tzcnt`, `lzcnt` and the BMI instructions are taken as present.
- The trap environment is trusted. For a lone `ud2` the kind and the place come from the trap table alone. For a call of the trap handler the
  statement ends at the handler's first instruction, and what the handler does is not covered. The checker does not look at the `ud2` that the compiler puts
  after the call: that the handler does not return is trusted.
- Signals and interrupts are not modelled. The checker refuses an access to the own frame more than 128 bytes below the current `rsp`
  (`symLoad_not_below_red_zone`, `symStore_not_below_red_zone`), and lowering `rsp` again over slots that were released, where a handler on the same stack
  may have written. No theorem has a handler in it, and code that runs without the 128 bytes of the System V ABI, such as a kernel, is not covered.
- `EntryRelX64` is an assumption about the caller. Nothing proves that compiled callers meet it. A C caller does not have to extend narrow arguments.
  The compiler extends them at the entry of an `extern "C"` function. Any other accepted function, called that way, can do something else than the
  IR: a `u32` divisor that is 0 with a dirty upper half passes the check for zero, and the CPU faults at the `div`.
- Nothing is said about the machine when the IR can go wrong. For a run that never ends nothing is said about memory. The flags and the `xmm`
  registers are not mentioned in `ExitRelX64`. Stack overflow is outside: the frame is assumed to be mapped.
- The footprint is not part of `leaf_machine_run` or the `Source` theorems.
- No program runs the whole chain of `source_sound`. The program `x64leaf` around `checkLeafX64` is not proved: reading the files and finding the
  bytes of a function by the map. `--base` has to be the address the code is loaded at, and `--linked` or the trap table has to name the real trap
  handler. `corpus.py` takes the handler from the symbol table of the image and compares name, address and size of every function in the map with it.

### What is only tested

- `X64` against a CPU: `scripts/x64/run.sh` runs single instructions on the host and compares registers, flags, memory and faults with `X64.step`. Generated
  cases of all families and every distinct instruction of a built compiler that `X64` knows gave no difference, on one Intel CPU. What the manual leaves undefined
  is not compared, and the model must not give a value for it: `bsf` and `bsr` of 0 write the next value of `State.junk`, a stream that every theorem
  leaves open, and `x64test` answers `unmodeled` when the result depends on it. Nor is a case compared for which the model answers `unmodeled`. `scripts/x64/check.sh`
  repeats 1312 recorded cases without that CPU: 896 are compared and 416 are `unmodeled`, nearly all of them odd encodings made on purpose. For a large
  binary `run.sh` takes only every n-th distinct instruction, unless `X64_ELF_CASES` is at least their number.
- `X64.decode` against `objdump`: `scripts/x64/decode_objdump.sh` compares length, operands and constants for every distinct instruction of a program and
  for a sweep over the opcode maps. What `X64.decode` accepts agrees; the rest is refused. What is proved about the decoder is only that a decoded length is
  1 to 15 and that the bytes after it change nothing (`X64/DecodeTheorems.lean`).
- `x64leaf`: `scripts/x64leaf/planted.py` changes code of the forms that the compiler writes, and each changed form must be refused.
- The map that `stave build --dump=map` writes: `tools/verify-x64-map.py` compares it with `objdump`. No theorem depends on it.

### Files

- `X64Leaf/Spec.lean`, `X64Leaf/Rel.lean`: frame, trap stubs, stopped execution relations, and the relations between IR state and machine state.
- `X64Leaf/Prologue.lean`: `Frame.entered`, the prologue takes the locals that the map names.
- `X64Leaf/Sym/`: the symbolic machine. `X64Leaf/{Pair,Cut}.lean`: the matching of path pairs, and the cuts from the map.
- `X64Leaf/Close.lean`: `closeFn` of `Leaf/Live.lean` with the refusals of this checker. `X64Leaf/Check.lean`: `checkLeafX64`.
- `X64Leaf/Sim/Goal.lean`: one statement per part of the proof; the other files in `X64Leaf/Sim/` prove them, `Top.lean` and `Source.lean` put them together.
- `X64Leaf/{Sound,Footprint,EveryRun,Source}.lean`: the theorems of the table. `Source.lean` needs `IrGate`, so `X64Leaf.lean` does not import it.
  `accept_goal` in `Sound.lean` lists common instructions that the checker accepts.
- `X64Leaf/{Witness,SumBytes,Ends,Thread,Pick}.lean`, `X64Leaf/Sim/SumRun.lean`: concrete code. `Pick.lean` needs `IrGate` too.
- `X64LeafMain.lean`: CLI executable `lake exe x64leaf`, with the options of `a64leaf`. Without `--linked` a function with relocations in the map is
  refused. A map with a function that the IR does not have or calls otherwise is an error.
- `scripts/x64leaf/planted.py`: planted faults that `x64leaf` must refuse, and the unchanged functions it must accept; with `--built DIR` also faults in
  the accepted functions of a program that `corpus.py --out DIR` built.
- `scripts/x64leaf/corpus.py`: as `scripts/a64leaf/corpus.py`, for `x86_64-linux`. `accepted.txt` names functions of the leaf suite of
  `A64Leaf`, of the slot suite and of `scripts/call/call_suite.stv` that must stay accepted (`corpus.py --require`; job `formal`).
- `scripts/arith/`: `arith_suite.stv`, small functions for every width and operation of integer arithmetic, and `planted.py`, which changes the machine
  code of the accepted ones and prints how many changes it leaves out because they keep the meaning. In no CI job.
- `X64TestMain.lean`, `scripts/x64/`: the comparison of `X64` with a CPU and with `objdump`.

## `Leaf`

`Leaf/Arith*.lean` is the IR step for arithmetic that traps, narrow integers, saturating operations and counts of zero bits. `a64leaf` and `x64leaf` both use it.
`Leaf/Live.lean` has `closeFn`, which adds to each block the values that live into it as parameters, and the proof that no run changes. Both use it too.

`Leaf/Agg.lean` has `splitFn`: a function with slices, strings, structs, tuples and small arrays becomes one whose values fit into one register each, and a load of
`bool` becomes a load of the byte and a compare with zero. `a64leaf` and `x64leaf` check the split function (`checkAgg` in `A64Leaf/Agg.lean` and `X64Leaf/Agg.lean`)
once for each word of the result, after the check of the whole function has refused. A result that does not fit into two registers is checked by `checkOut`:
`splitOut` gives the function one more argument, the address of the result, and it stores each scalar of the result there before it returns.
The split function is tried with the cuts of the map and with cuts at loop heads alone. Above 256 paths between two loop heads (`pathLimit`) only the first is tried.

- `Leaf/Agg{Value,Step,Inst,Sound,Run}.lean`: the split function ends and runs forever as the whole one does (`split_ends`, `split_forever`).
- `Leaf/AggHeld.lean`: the words of the arguments and of the result in the registers.
- `Leaf/AggWords.lean`: the words of a struct, a tuple and an enum in memory order (`words_make`, `words_get`, `words_set`, `words_enum`), and `loadBool`.
- `Leaf/AggLeaves.lean`, `Leaf/AggStore.lean`: the bytes of a value are the bytes of its scalars (`leaf_cells`), and the stores put them into memory.
- `Leaf/AggGrow.lean`, `Leaf/AggRoom.lean`: a run goes the same way in a memory with more live regions, and leaves the added bytes as they are.
- `{A64Leaf,X64Leaf}/AggSound.lean`: `checkAgg_sound` and `checkAgg_forever`. `AggEntry` says where the arguments are, by the list `abiOf`.
- `{A64Leaf,X64Leaf}/AggOut.lean`: `checkOut_sound` and `checkOut_forever`. `OutEntry` adds the place for the result (`Space`): mapped, and apart from the frame,
  the code and all live regions.
- `{A64Leaf,X64Leaf}/AggFoot.lean`: all other bytes stay as they are, at a return and at a trap.
- `{A64Leaf,X64Leaf}/AggWays.lean`: a run of the IR ends, or runs forever, or comes to a load of a byte that was never written; in the first two cases the machine does the same
  (`checkAgg_run`, `checkOut_run`).

An argument has to be a scalar, a slice or a string, and a stored result a tree of structs and tuples of them. The rest goes to a second pass, after all of the above
has refused.

`Leaf/Lower.lean` has `lowerFn`: each value that does not fit into one scalar becomes the 64-bit words of its bytes in memory order. A field, a tag and a payload are taken
out of a word by shifts and put into it by shifts and `or`, and a load or store of a whole value becomes one load or store for each word. Bytes between the fields have no value in the IR,
and nothing is said about them. `a64leaf` and `x64leaf` check the function made in this way (`checkLow` in `{A64Leaf,X64Leaf}/Low.lean`) once for each word of the result, or once with the address of
the result as one more argument. `lowerRef` is for AArch64, where a struct or an enum is passed by its address: the words of such a parameter are loaded at the start of the
function (`checkRef` in `A64Leaf/LowRef.lean`).

- `Leaf/Lower{Calc,Words,Field,Mem,Inst}.lean`: the instructions that a value or an operation becomes give the words of the result. `Leaf/Lower{Step,Run,Made}.lean`: the function made
  ends and runs forever as the whole one does (`sim_ends`, `sim_forever`). `Leaf/LowerRef.lean`: the same with parameters that are loaded.
- `Leaf/LowerKeep.lean`: a run goes the same way in a memory with more live regions, for the operations of this pass. `Leaf/LowerWay.lean`: guesses the cuts at loop heads,
  for AArch64, when no more than 128 paths lie between two of them (`roundLimit`).
- `{A64Leaf,X64Leaf}/LowSound.lean`: `lowWords_sound`, `lowWords_forever`, `lowOut_sound` and `lowOut_forever`, with the entries `AggEntry` and `OutEntry` of the first pass.
- `A64Leaf/Area.lean`, `A64Leaf/LowRefSound.lean`: the same four for parameters passed by address. `RefEntry` says that the bytes of each such parameter are mapped, apart from the frame, the code, all
  live regions and each other, and hold the value. A caller that passes one address twice, or the address of a live region, is not covered. What these bytes are at the end is not said.
- `A64Leaf/Parts.lean`: a load from the own frame put together from the bytes of several stores.

A trap without a place, a type with a `bool` in it that is loaded from memory, an array, and an operation on two registers such as `mulWide` are refused. The footprint is not proved for this pass.

The other files are about calls.

- `Leaf/Close.lean`: the contract `Contract`, the statement `Meets` for one function, and `close`: when each function of a set keeps its contract under the
  assumption that its callees keep theirs with less free stack, all of them keep it. Recursion and runs that never end are covered.
- `Leaf/CloseOutside.lean`: the same next to a kernel, and above functions that are taken as given. Nothing is proved about a given function.
- `Leaf/{Stack,Value}.lean`: the stack with its guard area, and values that lie in several registers or stack words.
- `Leaf/{CallX64,CallStep,CallTurn}.lean`, `Leaf/CallA64.lean`: the contract and one call step for x86-64 and for AArch64, for a callee that returns in registers.
  `Block` says that the register of the thread, `fs` on x86-64, `tpidr_el0` on AArch64 and `x28` on `aarch64-macos`, is the block of the thread in the IR memory; it holds at the call,
  and a callee gives both back unchanged. On `aarch64-macos` nothing is said about `tpidr_el0`.
- `Leaf/Probed.lean`: `Probed` says that with too little room for a function's own stack the machine stops in the guard, or that all that is missing lies in
  the guard. `accepted_probed` in `Leaf/CallLeaf.lean` proves it for every function `checkLeafX64` accepts, for a guard of 4,120 bytes or more.
- `Leaf/Reserve.lean`: `Probed` for any function from the instructions of its prologue: pages one by one or in a loop, and the probe of the reserve, which
  goes down in strides. `Prologue` has the bytes of two prologues of the compiler.
- `Leaf/Heeds.lean`: `Heeds` says that a kernel answers only where `X64.step` does not know the instruction and it is `syscall` or begins with a `lock` prefix, and
  that the question is a system call, a locked add or a locked compare and names what the registers hold there: the number and the arguments of a system call, the address and
  the operands of the other two. With it the closed contract next to that kernel is deterministic (`Heeds.sole`), and no run of the machine leaves another kind of
  question (`Heeds.trace`). An atomic load or exchange of the IR is such a question, and its code on x86-64 is a plain `mov` or `xchg`, which `X64.step` runs without asking.
  So the machine has no run for an IR run that comes to one.
- `Leaf/ProbedA64.lean`: on AArch64, a prologue that goes down one page at a time and writes to each, one by one or in a loop, reaches its frame or stops
  in the guard, and what is missing of the frame lies in the guard (`frame_probed`). `accepted_probed` says it for every function `checkLeaf` accepts, for a
  guard of 8,256 bytes or more. `Prologue` has the bytes of two prologues of the compiler.
- `Leaf/HeedsA64.lean`: `Heeds` says that a kernel answers only where `A64.step` stops at `svc` or at an atomic access, and that the question names what the
  registers hold there. The questions are system calls and atomic loads, exchanges, adds and compares (`Heeds.trace`). With it the closed contract next to that kernel is
  deterministic (`Heeds.sole`). An exchange, an add and a compare are loops of `ldaxr` and `stlxr` in the code and one question in the IR. The kernel has to answer the
  whole loop at the `ldaxr` and go on behind it; one that answers at the `stlxr` too does not meet `Heeds`.
- `Leaf/{PartX64,CallLeaf}.lean`: x86-64 leaf functions that `checkLeafX64` accepts keep the contract. `Leaf/{PartA64,CallLeafA64}.lean` say
  the same for `checkLeaf` on AArch64, for a guard of 8,256 bytes or more, and `Leaf/ReserveA64.lean` for a function with the probe of the reserve.
- `Leaf/CallCheckA64.lean`: `checkCallsA64` for AArch64 functions with calls (`a64leaf --calls`). The function is cut at its calls, each part is checked as a function
  without calls, and `siteCheck` looks at each `bl`: the callee, the places of the arguments, the return address, and which values may live over the call. It
  answers with the callees, the bytes of stack down to the entry of a callee (`size`) and the bytes of its own frame (`own`), all from the frame that it checked.
  Arguments and results are scalars. A call may pass arguments after the eighth on the stack, but then the callee has to begin with its frame record. A function that
  takes such arguments, and a function with a slot, is refused.
- `Leaf/{CallSetA,CallSetAMove}.lean`: `bl` writes nothing to the stack, so a call may come back while a part of the frame lies in the guard. `FnWay` is `FnSim` with the
  run of the callee in the hands of the caller, and `fn_goal_way` closes over it.
- `Leaf/{CallKeptA64,CallSegA64,CallFirstA64,CallSimA64,CallCloseA64}.lean`: `calls_goal`, a function that `checkCallsA64` accepts keeps the contract when its callees do,
  and `set_meets`, the same for a set of such functions above functions that are taken as given.
- `Leaf/CallAggA64.lean`: `all_meets`, a function that `checkAll` accepts as a whole keeps the contract. When it is not a function on scalars, the module has to pass
  `Ir.Wf.check` and the function has to read and write whole scalars (`wholeFn`).
- `Leaf/CallOutA64.lean`: `turn_out`, a call whose result goes to memory that the caller names. No checker answers for such a call yet.
- `Leaf/CloseDuoA64.lean`: two AArch64 functions, one that calls itself with a saved register in use and one that calls it twice with slots that live over the calls.
  The kernel runs `checkCallsA64` on their bytes, `duo_meets` closes the set, and `begin_enter` gives a start state from which this says something.
- `Leaf/CloseDuo*.lean`: two x86-64 functions that call each other, written by hand, and the theorem that they return the right number.
- `Leaf/{Slot,SlotCopy,SlotWord,SlotX64,SlotA64}.lean`: a caller with stack slots of its own. `SlotFrame` says that they lie in its frame, apart from the saved words; a call
  keeps them, also when it got the address of one, a write or a copy of bytes changes only the bytes it names, and at the return they are closed.
- `Leaf/{SlotOnce,SlotOnceRun,SlotBump,SlotBumpRun,SlotStart}.lean`: `slot_once` and `bump` of `scripts/slot/slot_suite.stv` as the compiler made them for
  x86-64. The first keeps a number in a slot and gives the address of the slot to the second, which writes through it and calls itself. Both keep their contracts, and
  there is a start state from which this says something. `Leaf/{StepA64,SlotOnceA64,SlotBumpA64,SlotStartA64}.lean` prove the same for the AArch64 code of the two.
- `Leaf/Blockers.lean`: the operations and types that no checker takes, for the lists of `corpus.py`. Nothing is proved about it.
- For an accepted function both programs print `ok NAME calls=A,B size=N own=N by=WAY`: the callees or `-`, the bytes of stack down to the entry of a callee, the bytes of
  the own frame, and the check that accepted. For `by=calls` there is `set_meets`. Its premises that the program does not test: address and size of a callee, which it takes
  from the map, and on x86-64 no more than a page of stack arguments. For `by=leaf` there is `all_meets`; a function with structs or slices has to meet its
  premises `Ir.Wf.check` and `wholeFn`, which the program does not test. `closeset` tests all of these. For `by=words`, the second pass and slots, the theorems say that the machine code does what the IR does,
  but not that the function keeps the contract of a callee.
- `Leaf/{SlotFn,SlotSeat}.lean`, `{A64Leaf,X64Leaf}/{SlotCheck,SlotSound}.lean`: leaf functions with slots of their own, in both checkers. `slotFn` makes a parameter of each
  slot at the head of the first block, and the checker gives that parameter the address of the slot in the frame. The bytes of the slots are holes of the frame: what the
  function does there is compared as memory of the program, and nothing that the compiler keeps in the frame may lie there. `checkSlots_sound` says that the machine code
  does what the IR does with the slots at these addresses, and that they are closed at the return. A slot that is made after another operation, a jump to the first
  block, a result through a hidden pointer, and an operation that asks the outside, a table or the stack are refused.
- `scripts/slot/planted.py`: planted faults in slots, frames and `q` copies, for the functions of `slot_suite.stv` that a checker accepts. It fails when there is none, and it
  decides from the machine code which changes keep the meaning and prints how many it leaves out. In no CI job.
- `Leaf/{CallSetRun,CallSetSplit,CallSetAgg}.lean`: a function is cut at its calls into functions without calls, and what the runs of those say about the whole.
  `CallSetAgg` follows a run on an IR memory with undefined bytes and says that a returned value has its type. They do not name a machine.
- `Leaf/CallCheckX64.lean`: `checkCallsX64` for x86-64 functions with calls. Arguments and results are scalars, arguments after the sixth lie on the stack. It answers
  with the callees, the bytes of stack down to the entry of a callee (`size`) and the bytes of its own frame (`own`). A function with a slot is refused.
- `Leaf/{CallKeptX64,CallSegX64,CallPassX64,CallSimX64,CallAbiX64}.lean`: `calls_goal`, a function that `checkCallsX64` accepts keeps the contract when its callees do,
  and `set_meets`, the same for a set of such functions above functions that are taken as given.
- `Leaf/CallSlotX64.lean`: `KeptSlots`, what such a function keeps for its caller while slots of its own are live, and `turn_kept`, a call from there. No checker
  answers for a function with a slot yet.
- `Leaf/CallAggX64.lean`: `all_meets`, a function that `checkAll` accepts as a whole keeps the contract. When it is not a function on scalars, the module has to pass
  `Ir.Wf.check` and the function has to read and write whole scalars (`wholeFn`).
- `Leaf/CallOutX64.lean`: `turn_out`, a call whose result goes to memory that the caller names.
- `Leaf/{CloseSet,CloseSteady,CloseLoud,CloseSetX64,CloseSetA64}.lean`: `set_sound`, for each machine. From all functions that a checker accepts with a contract, `closed` takes
  the largest set whose callees lie in the set or in a list of given functions. When the given functions that the set reaches keep the contract, all functions of the set
  do. `size` and `own` in the contract are the numbers of the checker. On x86-64 both programs compare the frame of the map with the prologue (`X64Leaf/Prologue.lean`) and refuse
  a function whose map names more locals than it takes; no theorem depends on that. `size` and `own` of a given function that the checker refuses are read from the map; they are part of what is assumed.
  `set_alone` is the case with no given function, and assumes nothing about code.
- The list of given functions is `Leaf.CloseSet.runtime`: `runtime.alloc.{alloc,free,try_alloc,try_realloc}`, `runtime.cpu.features`,
  `runtime.os.{chdir,dup3,execve,exit_group,openat,read,write}`, `runtime.panic.{trap,trap_err,trap_msg}` and `runtime.thread.cpu_count`. Nothing is proved about them. A given function is assumed right only where `Z` is not reached: `Z` names the states in which a premise of a given
  function does not hold (`Unfit`), and `set_sound` speaks of runs that never come to such a state. `runtime.panic.trap*` need one: the words of the
  thread block that name an alternate stack have to be readable, and a stack that they name has to be mapped and apart from the memory of the program. With `Z` empty the assumption about them is false and the theorem says nothing about their
  callers. That this premise is enough for them is not proved.
- On x86-64 `Z` also has to hold every state at the `mov` or `xchg` of an atomic load or exchange, for all four given functions that the set reaches. The allocator comes to one
  when it gives back a shared lock or waits for one and when it reads the page size, `runtime.panic.trap` when the write of its message would block. With a smaller `Z` the assumption
  about such a function is false as soon as one of its runs comes to such a place, and with this `Z` `set_sound` says nothing about these runs. Every function of the compiler that is closed only
  above the list stands above such a function. `closeset` looks for the places along the direct calls of each given
  function and prints them. On AArch64 it finds none, because an `ldar` or a loop from `ldaxr` is a place where a kernel may answer.
- On AArch64 a given function has to begin with its frame record or must have no `ret` in its IR. Another one could ask the outside while a part of the frame of its caller
  lies in the guard.
- In a release build of the compiler most of the closed set needs nothing given, on both machines. Of the list the closed set reaches `runtime.panic.trap` and `runtime.alloc.{free,try_alloc,try_realloc}`, on both machines. No function of the set calls one of the other twelve.
  No CI job counts again. CI checks that the functions of `accepted.txt` are still accepted in the way that the list names.
- `Leaf/CloseStart.lean`: `start_enter` gives a start state for a function without parameters in any program: the code, a stack of zeros, the memory of the IR, and a return
  address outside the code. `start_runs` is `set_sound` from there.
- `Leaf/DoorsA64.lean`: C functions behind stubs, for `aarch64-macos`. `Doors` gives the address of a stub and the types of the named parameters for the IR function that names the
  C function. The code of libSystem is not in the model: a state at a stub has no byte there, and the outside answers `extern f` in that state (`AtDoor`), as a kernel answers at
  `svc`. `Handed` says where the arguments are: the named ones in `x0` to `x7`, those under 32 bits extended to 32 bits, as the caller has to do on macOS (`Say.narrow_refused`), and the arguments
  of a variadic function after them on the stack, eight bytes each. `Say.in_a_register_refused`: for one such call, a state with this argument in a register and another number in its stack word is no question. The IR value of such an argument has no type here: when
  it fits into 32 bits, only the low word is compared. `HeedsAt` is `Heeds` with these states. `set_sound_at` and `start_runs_at` are the theorems with it, and `set_sound` and
  `start_runs` are the case without a stub. More than eight named parameters and floats have no answer. What a C function does to memory and registers is part of what is assumed
  about the given function that calls it. So is that the stack below that function has room for the code of libSystem: the outside answers in one step, and `size` and `own` count only the frames of
  Stave functions. On Linux this question does not come up, because the kernel uses no stack of the program.
- `Leaf/CloseSetDuo.lean`: the two functions of `CloseDuoA64` as a `Linked` program. The closed set is both with nothing given, and `duo_meets` follows from `set_alone`. The
  caller alone is accepted and stays outside the set, and it is in the set when its callee is given.
- `CloseSetMain.lean`: `lake exe closeset x64|a64`, with the inputs of `x64leaf`. It counts the functions that are accepted alone, closed with nothing given, and closed above the
  list, names each given function that the set reaches, and says for each `--ask NAME` how many functions that name would add; without `--ask`, for each function of `std.slice` and
  each function that sets the thread block that an accepted function calls and no checker takes. `scripts/call/closed.py` prepares the inputs and takes the names from
  `records.tsv`. For `aarch64-macos` it also names each C function that the given functions reach, with its stub, its library, and the number of its named parameters. Those that a
  given function may reach are in the list `Leaf.CloseSet.libSystem`. Another one counts as a missing premise of the given function and is printed as such; `--also NAME` adds a
  name, and `--bare` leaves out both lists. For this target it also reads every word of the given functions and of all functions that they call directly or through others: one that names `x18` or
  `tpidr_el0`, writes `x28` or is `svc` counts as a missing premise too. Code without IR, such as `__stave_fmod`, is not read. In a linked image every trap calls the handler, so the trap table there is the handler alone and has no entries. The reading of the
  files is not proved. `scripts/call/closed_planted.py`: planted faults in the inputs of `closeset`, with `--macos` those of a program for `aarch64-macos`; in no CI job.
- `Leaf/{CallDuo,CallDuoRun,CallDuoStart}.lean`: `pair_low` and `pair_high` of `scripts/call/pair_suite.stv` as the compiler made them. They call each other, with a slot
  that lives over the call, a saved register and an argument on the stack. Both keep their contracts, and there is a start state from which this says something.
- `scripts/call/planted.py`: planted faults in calls, for the functions of `call_suite.stv` that `x64leaf` accepts. It fails when there is none. In no CI job. For AArch64 the
  faults in calls are in `scripts/a64leaf/planted.py`.

An overflow of the stack counts only when the machine faults in the guard area and the frames of the calls do not fit into the free stack. The sizes of the frames are
given with the program, and the contract demands only that they are large enough. `checkCallsX64` computes them from the frame that it checked. An IR run may stop with
`stackOverflow` at any call, so a trap of that kind without a site is no answer of the machine.

## `Wasm` and `WasmLeaf`

### The module and one step (`Wasm/`)

`Module.load` takes the bytes of a module only if they are exactly what `Module.write` gives for the result, so the writer defines what a file means and the reader is
not trusted (`load_ok`, `load_only`). `Module.valid` is the validation algorithm of the specification. `Module.safe` proves that a valid module without imports never gets
stuck and returns values of the declared types, for each permitted answer from outside (`memory.grow`, the bits of a NaN).

Not proved: that `step` is the step of the specification. It was written from the text of WebAssembly 3.0. `wasmtest` compares it with `node`: one instruction at a time,
the types, and whole programs from `_start`.

```
lake build wasmtest
sh scripts/wasmtest/run.sh [FOLDER NAME...]
.lake/build/bin/wasmtest read FILE.wasm...
sh scripts/wasmtest/start.sh STEPS FILE.wasm...
```

`Wasm/Vec*.lean` gives the meaning of the `v128` instructions that the compiler writes (`Vec.exec`) and, for the vector operations of the IR, the instruction sequence
that stands for each, with a theorem that both give the same bytes: `_plain` for `wasm32` (lanes one by one in the frame), `_sound` for `wasm32+simd128`. Results that are a
NaN are equal up to its bits. `wasmleaf` does not use these theorems yet. Missing: `vec.fma`, and `cast.try` with floats.

### A module against its IR (`WasmLeaf/`)

```
stave build P --release --target wasm32 --names --dump=opt --dump-dir D -o X.wasm
lake build wasmleaf
.lake/build/bin/wasmleaf [--records | --summary] [--fn PATH] D/opt.txt X.wasm
STAVE=<compiler> sh scripts/wasmleaf/corpus.sh FOLDER
python3 scripts/wasmleaf/count.py .lake/build/bin/wasmleaf FOLDER
python3 scripts/wasmleaf/planted.py .lake/build/bin/wasmleaf FOLDER PROGRAM...
```

`wasmleaf` pairs functions by the names in the module. A name is a hint: a wrong one can only refuse. It checks that the data segment holds the strings and statics of the
IR, that the stack is 1 MiB or more and ends where the data begins, that each slot of the table leads to its function, and that the helpers for `_start`, exports and thunks
only call their function. The module must export the memory, `_start` for `main` and each function with a symbol, under its name and to the helper that calls it, and nothing else.
Each function is run with symbols in place of values, in the IR and in the module, from one cut point to the next: entry, joins, loop heads. The search for the cut points and for
the sites of the traps is not trusted; its result is checked. A function is *accepted* when that check says yes, and *closed* when each function that it calls is closed as
well; an indirect call counts each function whose address is taken. The exit code is 0 only when something was accepted and nothing refused.

- `joined_goal`: an accepted function does in the module what the IR says, provided that the functions it calls do: same result, same memory, or a trap of the same kind.
- `found_function`: for a closed function this proviso is gone. Recursion and runs that never end are covered.
- `found_program`: what `program accepted` says. For `_start` and each other export, as the first call in a fresh instance: the module starts with the memory of the IR, and
  the run ends as the function of the IR does, never ends as it never ends, or has used up its stack or its calls. The trap handler, `main` and the exported functions are
  closed. The theorem also gives a world with the addresses of this module, so it is not empty.
- `found_full`: what "used up its stack" means. At the start of some function less is left than its frame needs. The limits come from the IR and not from the module: the
  lowest 1 KiB of the stack is for the trap handler, and a frame is no larger than `frameMost` of the function. A module with a larger frame or another floor is refused.

The rest is the model of the module, the meaning of the IR text, and that the engine follows the specification. What "accepted" does not say:

- Nothing is said about the module when the IR goes wrong (undefined behavior): `found_program` then only says that the module reaches some state.
- At a trap the statement ends at the `unreachable` or at the call of the trap handler with the right kind. The handler is accepted and closed as a function of its own, so its
  calls do what the IR says, but no theorem joins the two into one run. The line `closed` of another function does not count the handler; `program accepted` needs it.
- An export that the host calls after another call, for example the text of the last panic after a trap, is covered as a function, not as a part of the same run.
- "Its calls" is one number for the whole run: the engine gives up when that many calls are open. An engine whose limit depends on the size of the frames is not covered.
- A release module passes -1 instead of a place at each trap. The checker says which trap of the IR it is; the module tells only the kind.
- The theorem is for an engine that answers with the positive canonical NaN (`nanOf`). No accepted function has a float operation, so no other choice can occur in one.
- That slices are shorter than 4 GiB is assumed by the compiler. Functions that need it are refused, because nothing shows it at a call yet.

Refused: `memory.grow` and the start of the heap (so each program that allocates stays open), `copy_bytes`, structs and enums that go through memory at a call,
floats, vectors, and some forms of saturating arithmetic.

`planted.py` changes one thing at a time in a module, only in code that can run. Many such changes have no effect, for example the loss of a trap whose condition is never
true. So each change that `wasmleaf` accepts is run in `node` (`same.mjs`) beside the function as it was, with the same arguments and memory. Another result, another trap,
other bytes above the stack, or no end within 20 times the time of the function as it was (2 seconds at least) is a failure. Arguments for which the function as it was does not
end in 2 seconds are left out and counted. A change at a place that no run reached is listed as `never reached`: there only the theorem speaks, not the test.

## `Ptx`, `PtxLeaf` and `PtxThreads`

### The text and one thread (`Ptx/`)

`Ptx.read` reads the text that the compiler prints for `gpu-sm86`; an unknown line is an error with its number. `Ptx.print` writes it
back, and `read_print` proves that a printed module reads back as itself. `Ptx.step` runs one statement of one thread. Where the
PTX manual leaves a result open (division by zero, rounding of signed division, the bits of a NaN), the step has no value. Barriers, atomics,
shuffles and calls are questions (`ask`) to the one who runs the thread; `Ptx.deep` answers the calls. Float operations are the
exact functions of `IrRun/Soft.lean`.

```
lake build ptxtest
.lake/build/bin/ptxtest same ../tests/ptx/*/output.ptx
.lake/build/bin/ptxtest forms scripts/ptxtest/forms.txt
sh scripts/ptxtest/run.sh [PREFIX...]
```

The last one needs a CUDA card: it runs small kernels on the card and in the model and compares every byte of the results. "Open"
counts the runs for which the model has no value. The model is a reading of the manual; the comparison is a test, not a proof.

### PTX functions against their IR (`PtxLeaf/`)

`ptxleaf` reads the IR text and the PTX text of a `gpu-sm86` program and compares them function by function. For each block it runs
the PTX with symbols in place of values and compares registers, checks, memory accesses and jumps with the IR. `check_sound` and
`checkFunc_sound` say what "accepted" means, for one thread that runs alone. An IR run that returns has a PTX run with the same memory
and result. An IR run that traps has a PTX run that ends in the error record (kernel) or in the call of the trap function (`.func`)
with the same kind and site. An IR run with undefined behavior promises nothing.

```
lake build ptxleaf
.lake/build/bin/ptxleaf [--present] INPUT.ir OUTPUT.ptx [...]
python3 scripts/ptxleaf/planted.py .lake/build/bin/ptxleaf
```

It prints `accepted NAME` or `refused NAME: reason` for each function and ends with 0 only when it accepted something and refused
nothing. An IR function without a PTX function counts as refused; `--present` leaves such functions out. `planted.py` makes one
change at a time in small cases, in an instruction or in a declaration; each change must be refused.

Declarations are compared too. The parameters and the result need the size and the alignment of their IR types, and the word that a
block shares after a failure needs its one form. `refused data` names a static or a string that has another size, alignment or
content in the PTX; `data_sound` proves that otherwise each static that the program names has the bytes of the IR. Not compared
are the table of source places and the entry `__stave_rt`, for which the IR has no function, nor the forward declarations and the
`.reg` lines: `ptxas` refuses a text in which these do not fit the function.

Refused: calls inside a function, stack slots, atomics, fences and barriers of the program, function values and used aggregates as
parameters, values built with `make`. Hypotheses of the theorems, so not checked by the tool: loads and stores are aligned; no float
result is a NaN; a signed quotient is exact or both operands have the same sign; the pointers that a `.func` gets are global; the start
is the one that `Start` or `Called` describes (parameters lie as declared, the memory holds the bytes of the IR, the shared word has
its place, thread numbers and addresses of statics are those of the IR). For a kernel, the IR has one kind for an overflow and for a
shift that is too wide. The tool demands the right one of the two codes in the record; the theorem does not say which one it is.

### Many threads (`PtxThreads/`)

`PtxThreads` puts the threads of a launch together: each runs `Ptx.step`, they share global memory and the shared memory of their
block, and they wait for each other at `bar.sync`, `shfl.sync` and `vote.sync`. The order of the steps is free. `Core.same_memory`
proves: if one complete order has no race (two threads at one byte, one writing, no common barrier between), every complete order
ends in the same memory. `Layout.launch_total` proves that every order ends, and in one memory, under these conditions: each thread
alone reaches its end, all threads of a block pass the same list of barriers and wait only at `bar.sync`, no thread writes a place
that another one reads or writes. `Reduce.Setup.block_reduce` proves the block reduce of `contracts/gpu-ops.md` equal to the fold in
its fixed order; it is about the algorithm, because the compiler prints no text for it yet.

`Launch.go` runs a printed kernel once and looks for races; `Launch.go_same` proves that the answer "every schedule the same" is right,
for this number of threads and these inputs. `ById` is a kernel, written by hand, that is proved for every number of threads.

```
lake build PtxThreads ptxthreads
.lake/build/bin/ptxthreads PtxThreads/probes/reduce.ptx 1 64 free 600
sh PtxThreads/probes/run.sh model
sh PtxThreads/probes/run.sh card
```

The model lets whole steps of the threads alternate. The memory of a GPU is weaker; that a program without races cannot see this is
an argument from the manual, not a proof here. Atomics on one byte count as a race.

`Layout.launch_ir` joins this with `PtxLeaf`: take a kernel that `ptxleaf` accepts and threads that write separate places and read no
place of another one. Then, after every complete order, each live byte that no other thread owns holds what the IR run of a thread
alone leaves there, if that run returns. That a real launch gives a thread the start that `check_sound` assumes is a hypothesis.

## `A64Run`, `A64Stave` and `A64Safe`

These libraries take functions of an old AArch64 object file to Stave, with a proof that nothing changed on the way. The words are lifted to a
model, a Lean function on 32 and 64 bit words. The model is printed as Stave, the compiler makes IR of the text, and two checkers with a
theorem each join the old bytes to the model and the model to that IR.

```
cd formal; lake build A64Stave A64Safe a64print a64join a64safe a64outside a64var a64need a64pass a64ub
python3 A64Stave/chain.py OLD.o f g --sigs functions.json --out DIR --stave STAVE --std STD_DIR
```

writes `DIR/port/src/ops.stv` (Stave), `DIR/port.ir`, `DIR/port.lean` (the theorems, checked by Lean) and `DIR/port.tsv`: one row for each function, with the
reason when it is refused. The lifter names the instruction, the IR checker the block of the old code and the value in the Stave text where it stopped.
A refused function stays in `ops.stv` below a line `// not proved: ..`. With `--vm NAME` the compiler runs in that `lima` machine. More than 500 functions
are split over several Lean files (`--split`). `functions.json` names the C types: `u8` to `u64`, `i8` to `i64`, `f64`, at most eight arguments. Without it the types come from the debug
information of the object, and `DIR/port.sigs.json` lists what was read there; `--sigs` wins. A type without a rule (`pointer to u32`, `struct pair`, `f32`) is named as the reason. A function that
the compiler made from another one (`f.isra.0`, `f.part.0`) gets the result type of that one, and its arguments are the registers that its code reads. More options:

- `--typed` adds an entry `NAME_typed` with the signed and narrow C types, which casts and calls the function on register words. When such an entry cannot be made, the note says why, and the exit code is not 0.
- `--safety` writes `port.safety.tsv` and `port.safety.lean`: one row for each place that can stop the model (access outside the function's own frame area,
  read of a byte nobody wrote, loop without end) or that hides what Stave traps (divisor 0, `MIN / -1`, shift amount not below the width, `brk`),
  with a proof for all inputs, an input that shows it, or `unknown`. Two more rows speak about the borders between local arrays, which are not in the binary and are guessed from the bytes that
  each index can reach and from the base registers. `crosses`: the index goes past a place where one array may end and the next begin. It is `proved` (the index stays in the bytes that the row
  names) or `unknown`, with arguments that go past the border when some were found; never `input`, because right code can have the same instructions.
  With debug information the borders are the places of the variables, and a row says `border:debug`. The variable of an access is the one that its address starts from, not the one where it lands: `A64Stave/border.py` follows each address of the own
  frame through registers and saved pointers, and `A64Stave/source.py` reads the source lines that the line table names. In a function with a local array, or with a variable whose address is taken, each access of the own frame needs such a start; a constant index past
  the array, a place past the variable, a line that is not understood, a source file that is missing or newer than the object, or a start that is not known gives `crosses unknown`, or `border:base` in the row, and the function does not count as covered. An access that leaves its variable is `input`.
  A row says `border:source` when only the C text confirms the variable, and `border:debug` when the debug information alone does. When the text is not in the folder that the object records, `--source-root DIR` names the folder that takes its place: the text must have the digest
  that the object holds; for an object without a digest it is an assumption that this is its text, checked only by the names and lines of the function and its variables. Rows that rest on a text found that way say `source:given`.
  Whether an address is taken is read from the C text. The text is read only when the debug information says that the unit is C, and `extern "C" {` and its `}` below `#ifdef __cplusplus` are left out then. When the text is missing or not understood (an unknown macro, a line of another file, `alloca`, an object without a name), every variable in the frame counts as one whose address is taken, and without a text an access is accepted
  only when no second variable can lie in the frame. When each address goes only to a called function that returns nothing or a number of at most 4 bytes, the place at the call is checked and the other accesses go to the variables by their names. A function that hands out an own address, or loads through one that is not known,
  gets `border:base` unless the row `whole` is proved. A function that uses no frame beyond the saved registers needs none of this.
  An array inside a struct or union that comes by value counts as an array. When two variables share one place, an access belongs to the variable that the statement of the access names. In optimised code the line table can give a load the line of the statement that uses the value, and two arrays can share
  one base register, so an access that lands in a variable is accepted only when it is the only variable that an index or an address can leave, when the statement names exactly these bytes, or when each access of the text whose index can leave another array is found in the machine code, inside that array and under its own line, and each other access of the statement lands in the variable that its column names.
  A right function is lost when the compiler dropped such an access, for example the second load of `t[i] = x; u[i] = t[i];`.
  The reader follows which local arrays a pointer variable can point into (`A64Stave/aims.py`), when the function never takes the address of the pointer, and it understands `memcpy`, `memmove` and `memset` of a constant length inside one array. A fixed place outside
  every variable belongs to the compiler when the statement names no array with a free index; in code without optimization an access without a source line counts so only when every access to that place has the same position and size, and a fixed place of a variable counts only when the statement names this variable with a fixed place that covers the bytes. Not read there, so `crosses unknown`: a comparison, `&&`, `||`, `!` or `?:` in an index, an index that has the same value for all arguments (`(k & 1) & 2`), a constant or a step of it outside of 0 to 2^31-1, `6[a]`, a place counted from the address of another variable (`(&x)[1]`). Not read in any code: a macro that is defined twice, below `#if`, after its use or taken back by `#undef`, an enum name with two values in the object, a statement with a directive inside it, a struct read or written through a cast of an address, a part of a value without a name (`f(k).v[2]`). The debug information alone confirms an access only when no other variable of the frame lies in memory. A text with `optimize` in it does not count as code without optimization. An unrolled loop that cannot run, and one line of an inlined function that serves two arrays, stay `crosses unknown`. `beside`: the index reaches a place that
  other instructions use with a constant offset or begin at, or a store goes one element past what is ever read there, with the verdict `if_one_array`: for all inputs it stays in the bytes that the row names, and that is no error only if those bytes are one array. A row `end`
  that is `unknown` with arguments means that no end was found in 20,000 rounds and no state was seen twice; the loop may only be long. A row `callee` with an address of another function says whether a call from here reaches that listed
  place: `proved` for the arguments that are passed here, `input`, or `unknown`. Rows `hint` (`wrap`, `arrays`, `weak`, `fdiv`, `to_int`) are no verdict: the last two say what a float division by zero
  and a float to integer conversion out of range give. Neither traps.
- `port.cover.tsv` has exactly one row for each function name of the objects, also for one that nothing could read: `verdict` (`proved`, `input`, `if_one_array`, `refused`, `unknown`), `covered` (`yes` or `no`), the names of all
  assumptions, the places that are still open and the cause. `covered` is `yes` only when all places are proved for all inputs, or when an input has a theorem, and when each assumption is in the closed list of `A64Stave/verdict.py`.
  A function whose rows are still open gets a second try: `a64outside DIR safe` looks for one plan for the whole function, and Lean checks the theorem `NAME.safe` (`A64Safe.Safe`): the run ends and returns (`A64Safe.SafeOr`: or the machine reaches the call of a function whose contract says that it never returns, with everything that this contract asks; the row names that function, and the theorem says nothing about what happens inside it), no access outside
  the buffers, the own frame is read only where it was written, no divisor 0, no `MIN / -1`, no shift amount past the width. A Lean file that is late is cut into one file for each block. Where the place of the variable is known from which an index into the own frame starts, `NAME.safe` also states `A64Safe.All.Kept`: the index stays in the bytes of that variable,
  and a row `crosses` names them; without a known place, and for a variable that holds an array inside a structure or inside another array, the row stays `beside`. When no plan is found or Lean refuses it, `a64outside DIR safe firm` searches once more, without bounds that are only the largest value of the runs. The column `silent` names open kinds that have no part in `covered`.
- `--given FILE` reads contracts of functions that no object holds. An entry has a name, `args` and `ret` as in `--sigs`, and `contract`, sentences with `;` between them. The search reads only these: `never returns`, `any value`,
  `touches nothing`, `reads n bytes`, `reads the text`, `reads the text, and one text for each %s`, `result r in -1 .. n`, `for r > 0 the first r bytes are written, nothing else`. A contract with another sentence, without types, or with a
  pointer whose use nobody states is not taken, and the function stays an unknown callee, as without the file. `form` gives the record directly, as after `!NAME|`; its registers have to be those of `args`, and the row shows it. A record that no
  function can meet (a result that does not fit its register, a place inside a buffer that may be empty) is not taken either: `Deal.can`, and `can_met` in `A64Run/KnowMeet.lean` proves that some answer meets each record that passes and frees nothing. The contracts of the C library and the atomics are never read from the file.
  A theorem that uses such a contract has it as a hypothesis with the name `given:NAME`, and each row, also the one of a caller, names it and says its text. That the function keeps its contract is not proved; that each call
  meets it is, and a call that does not is a row `contract`. The summary counts the functions that are covered with and without these contracts.
  The entry `"*"` is a list of contracts for pointers to functions, by their type, and an entry `NAME` or `NAME*` with `holds` says that each word of a global object is null or a function with this contract.
  A call through a register gets it only when the register holds exactly the argument, or a whole word loaded from the object by a function that writes no memory of others. The name is `pointer:TYPE` or `pointer:NAME`, and a function that rests on
  it is a class of its own and not covered.
- The search for an input counts its work in loop rounds, not in seconds, so the same request gives the same table on each machine. When the limit was reached, each `unknown` row says so.
- `--all` takes the symbols that are marked as functions. A global label in a code section without that mark, as in hand-written assembly without `.type`, gets a row that refuses it.
- A folder in place of `OLD.o` with `--all` means every function of every `.o` file in it. More than 500 functions are worked on in blocks (`--block`, 60 functions with their callees),
  `--jobs` of them side by side. A block that fails or is late does not stop the others, and a run that was stopped goes on where it was when it is started again: a result counts
  as long as the words, the callees, the tools and the options are the same. `--only-safety` makes the table of `--safety` alone and needs no compiler.
- Functions with a pointer argument, or with a callee that is not in the given objects, have no Stave text and are counted as refused. When `a64outside` is built, `--safety` adds rows for them:
  `access` for each load and store through a pointer, and `outside`, `proved` only when Lean accepts a theorem that names what the caller has to keep. For that the length of a buffer
  is needed, which debug information does not have: write `{"ptr": "u32", "len": 1}` (argument 1 counts the elements) or `{"ptr": "u32", "count": 10}` into a copy of `port.sigs.json` and
  give it with `--sigs`. `outside` alone says nothing about divisions, shifts or the end of the run. The row `whole` does (`NAME.settled`): the run ends and returns, nothing of that kind happens on the way, and the own frame is
  read only where it was written. When Lean accepts neither `whole` nor `NAME.safe`, the row `model` stays and the function counts as refused in `port.summary.tsv`. A function that `a64safe`
  refuses for another reason goes to `a64outside` too; when both refuse, the row `model` has the reason of the second.
- Two more programs work on what is still open. `a64need` looks at a function with a pointer whose length nobody gives. Its row `need` speaks about accesses only and never makes a function covered. The text of the need names each variable of the object that the function uses, with the size that the proof takes for it.
  `a64pass` looks at a function that calls own functions, together with all of them: when Lean accepts `NAME.own`, the rows `outside` and `whole` of this theorem take the place of the open ones. A proved caller counts as `unknown`
  as long as a function below it has an open place that the theorem does not settle, for example the border between two local arrays. When the function stays open, the reason of `a64pass` is the cause in `port.cover.tsv`, behind `own:`.
  A `void` function whose x0 is only half known at the return is asked again for the low half: C gives its caller no result, so the weaker statement loses nothing.
- A proved function that asks `malloc` or `realloc` for memory is also given to `a64ub` (`A64Stave/fresh.py`). It counts only when Lean accepts the theorem `heap_unwritten` for it, and its row takes the names of that theorem. A block of another function that hands out new memory has no such theorem and never counts.
- `port.summary.tsv` counts the functions (joined; for `--safety` all proved, proved if an area is one array, an input, unknown, refused) and every reason, with the smallest function that has it. A time limit is a reason
  of its own (`no answer in N s`), never an answer. `A64Stave/leanrun.py` starts each Lean in a session of its own and ends that session when the memory in it passes `--lean-memory`; this counts as late. The exit code is 0 when everything is proved, 1 when not, 2 when a step failed. With `--safety` that counts every row of every
  function, callees too; with `--no-lean` nothing is proved and the code is not 0.
- The last column `source` of both tables is the file and line of `.debug_line`. It is empty for a stripped object, and nothing depends on it.
- `A64Stave/refine.py` is for clean Stave written by hand: it states that its IR gives the result of the model `old_f`, and joins that to the old bytes. The proof is
  yours; `Refine*.lean` has the rules and tactics, `Test/RefineCorpus.lean` and `Test/RefineOwn.lean` 21 examples.
- `A64Run/lift.py` stops at the model and its theorem `f.correct`. It writes no Stave text.

### What is proved

| Theorem | Says |
|---|---|
| `A64Run.meets_ok` (per function `f.meets`, `f.correct`) | `Fn.check` accepted the words and the model. If the model gives `r`, the old bytes, loaded at an aligned address, with the stack frame mapped and apart from the code, run to the return address with `r` in `x0` or `d0`. `sp`, `x19` to `x30`, the low halves of `v8` to `v15`, the other registers in the list `keep` (every `x` and `v` register that neither the function nor a callee writes, of `v` the low half) and all memory outside the frame are as at the call. If the function has no local array (`exact`) and the model gives nothing, the machine runs for ever |
| `A64Stave.same_of`, `joined_of` (`old_f.joined`) | in addition `A64Stave.check` accepted the IR. If the model gives `r`, the IR returns `r` for every memory and leaves it as it is, or stops with a stack overflow at a call. If an exact model gives nothing, the IR never ends either |
| `A64Stave.bytes_ir_of` (`old_f.bytes_ir`) | the same for an exact function, without the model in the statement |
| `A64Stave.entry_of`, with floats `entry_F` (`old_f.typed`) | the same for the entry with the C types, for registers that hold the extended arguments; an `f64` result is equal in the sense of `Near64` |
| `A64Stave.refined_joined`, `refined_bytes` (`old_f.port_joined`, `old_f.port_bytes`) | the same for clean Stave whose IR was proved to follow the model |
| `A64Safe.total_of` (`old_f.never_none`, `old_f.returns`) | a certificate was accepted: the model gives a result for every input, so the old bytes always return |
| `A64Safe.strict_ok`, `quiet`, `finishes` (`old_f.strict`, `old_f.guarded`, `old_f.ends`) | every run of the model with marks ends, or stops only at a listed place |
| `Strict`, `Guarded`, `Ends` with the lists `cross` and `near` | the same, and at each instruction in a list the access stays inside the area `[a, b)` that stands beside its number, or the place is listed. The areas are a guess of the program: that one of them is an array is not in the bytes. A row whose area holds a place that may belong to another array says `if_one_array` and never `proved` |
| `A64Safe.raised_iter` (inside `certified`) | code without optimization keeps each variable in a stack cell. A certificate can name cells for each loop head; the checker then works on a copy of the model in which those cells are parameters of the head. If the copy ends or stops at a listed place, the model does the same. A store through an index has to stay in the byte range that the certificate gives it (`room`), away from the cells, or the cells are forgotten there |
| `A64Safe.within_of`, `ends_within_of` (`old_f.within_g`) | for arguments of `g` that meet the statement (a range for each one, and facts such as "the low 22 bits are 0"), `g` stops at none of the places that are not listed. The certificate of the caller shows that its call passes such arguments (list `needs` in `old_f.strict`) |
| `A64Safe.shows_of` (`old_f.shift_64` and so on) | on this input the run stops at this address for this reason. For `crosses` and `beside` the reason is only that the access leaves the area named in the theorem |
| `A64Run.calls_plain`, `calls_out` | `OFn.check` accepted the words and a model that has the memory of the caller as a value. If the model gives a result and a new memory, the old bytes return with this result, the lent memory holds the new bytes, and `sp`, `x19` to `x30`, the low halves of `v8` to `v15`, the code and the set of mapped addresses are as at the call. When the model is out of rounds after `k` of them, the machine has made `k` steps without a stop. With unknown callees, `calls_out` has the hypothesis `Strange`: there is a list of answers that the callees really gave in this run, one after the other (`Heard`), it does not run out, and with it the model gives what the machine does |
| `A64Safe.fine_plain`, `fine_ask` (`f.outside`) | in addition no run of the model, however long, leaves the buffers that the signature gives |
| `Arm64.simd_only`, `reg_only`, `A64Run.effOf_ok` | an instruction for which the lifter has no rule, but which `effOf` knows, does not stop, reads and writes no memory, and changes only the register or the flags that `effOf` names |
| `A64Safe.fine_free` (`f.outside`) | the same as `fine_plain` for a function with such an instruction: the certificate holds for every value that it can leave behind |
| `A64Safe.Region.stays_of`, `starts`, `enters` (`f.regions`, `f.settled`) | one certificate for a buffer whose length is an expression over the arguments: every access of the model stays inside, from every state that the certificate describes, and the entry is one of them |
| `A64Safe.Lent.Stride.within_ok` | an access to a place below the end, at a distance of whole elements from the start, takes a whole element: so a loop that ends at `p != end` or `p < end` stays inside |
| `A64Safe.Veil.unread` (`f.unread`) | the run is the same when every load outside the listed buffers fails, so no load needs a buffer that is not in the list |
| `A64Safe.Ends.ended_of`, `whole_plain`, `whole_ask` (`f.ended`, `f.settled`) | the certificate of the texts was accepted: a measure falls in each round while the relations of the loop heads hold, so every run of the model ends. This needs the text to be lent for its whole length with a zero as its last byte, and `f.settled` names both |
| `A64Safe.Excl.settles`, `whole_ask` (`f.tried`, `f.settled`) | the certificate `f.certified` was accepted twice: with the way back after a failed exclusive store cut out a measure falls in each round, and with that way the relations of the loop heads still hold. So the run ends when only finitely many exclusive stores of it fail (`A64Run.ExclEnds`), and `f.settled` has this as its hypothesis `hx` |
| `A64Safe.Fine.ends` | when the machine stops, the model has given the result of the machine, or has read a byte of the function's own frame that nobody wrote |
| `A64Safe.Fine.whole` (`f.whole`) | no block of the model reads or writes the own frame through a computed address, so that second case cannot happen. Without `f.whole` the row says so |
| `A64Safe.stops_run` (`f.leaves`) | from this start state the machine stops at this load or store, whatever `Unsaid` says: the address is not mapped |

The heads, the printed text, the certificates and the inputs are found by programs that nobody has to trust: a wrong one is refused.

Functions with `f64`, in their own code or in a callee, get `old_f.joined` and `old_f.bytes_ir` with one hypothesis more, `FloatsOk` (`A64Stave/FloatVal.lean`). It has a line for each
`f64` operation of the IR, and a theorem assumes all of them, also those that the function does not use: `+ - * /` and `fma` give the result of the ARM model, or some quiet NaN where that is a
NaN; compares, conversions from and to integers, negation, `abs` and the copy of the bits between `f64` and `u64` give exactly the result of the ARM model.
The results of the function are then equal bits, or both a quiet NaN (`Near64`). No theorem says which NaN comes back.

### Buffers of the caller and unknown callees

`a64outside DIR` reads one line for each function, `fn NAME RESULT COUNT ARGUMENTS.. cc CALLEES.. WORDS..`, and writes `DIR/rows.tsv` and `DIR/NAME.lean`. An argument is `w`, `x`, `d`, a pointer
to elements counted by another argument (`p4@1`: 4-byte elements, argument 1 counts them), to a fixed number (`p4*10`), or without a length (`p4`). `+8:p4*10` after a pointer: at byte 8 of its buffer stands a pointer to ten elements of 4 bytes. A callee is `!NAME`: unknown code; the name of a call or a jump to a PLT stub
comes from the relocation of its GOT cell.

`a64var DIR` reads `var NAME WORDS..` for an own function `(u32, ...)`: the count comes before the list, and the words are `u32`. It looks for a relation between the count, the address of the next word and the rounds of the one loop, and Lean checks `NAME.walk` (`A64Safe.Var.checkV`).
`NAME.outside` says that every access of the run lies in the own frame or in the 4 bytes that the caller passes for a word whose number is not above the count, and that nothing is read that nobody has set: no byte of the own frame before it is written, no argument register of a word above the count, and only the lower 4 bytes of a word.
A store of a register that holds no word is allowed, since the head of such a function saves all seven, but the bytes that it leaves count as not set. `NAME.whole` says that the run comes back and changes nothing else.
The words after the seventh lie on the stack of the caller; that they are mapped, and that the count is right, is assumed under the name `buffers`, and the own frame of `N` bytes under `stack:N`.
`late_word` and `high_half` (`A64Safe/VarWalk.lean`) say what the caller does not pass: no byte of an argument register above the count, and no upper half of a word.
A function that reads `K` words of the list and does not look at the count (`checkF`) gets the theorem "if the first `K` words are passed". Its row names that premise as `words:NAME`, its own name, and it counts only when every call of it is known: a local symbol of an object file, its address used for calls alone, and at each call the first `K` words set. A global function of this kind does not count.
A variadic function with a variable that is an array, a structure or a pointer (other than the `va_list`), or whose C text takes an address, follows one, calls something or is not there, gets the row `outside unknown`: the theorem has one own frame and no border between two variables. The rows of the others name the text (`border:source`, `source:given`).
For a caller of a variadic function `variadic.py` looks at each call: the count is a constant of at most seven, or the callee says how many words it takes, and on every path an instruction has set each of these registers for this call alone: no other instruction and no other call uses that value.
The paths go through the tables of a `switch`. Reasons against the caller are also a call to which no path is found and a call through a pointer. A copy of a variadic function that the compiler has made (`f.constprop.0`) is held to the same rule: the words are the argument registers that it reads, and it may not read more than the lower 4 bytes of one.
A register that the caller itself was given, or that holds a value left from other work, does not do, so a right caller that passes its own argument on without a move is refused too. This is a filter without a theorem, and the row of the caller names it: `words:F`.

Data of the program outside the function is lent memory with unknown content: `$SIZE` or `*BYTES` for an object, `#K:OBJECT:OFFSET` or `@K:OBJECT:OFFSET` for the address `K` that an instruction names. Rows call it `g0`, `g1`. `&!K:SECTION` says that object `K` lies in a section that the program may not write. The theorem about accesses does not tell a store from a load, so a store that may reach such an object or a constant table gets the row `table_write unknown`, and the function does not count as covered.
The size is the size of the symbol that the relocation names. In a mergeable section it is the size of the element at the address, for a text up to its own zero. In a section that one symbol fills it is the size of that symbol.
Any other relocation against a section, and every address in a linked program, does not say which variable is meant: compilers reach several variables from one address, so the end of one variable and the start of the next look the same.
For these `^OBJECT:SECTION:OFFSET:SIZE:GUESS` gives the place in the section with `GUESS` 1, the size is the one of the symbol at the address or the way to the next symbol, and every row of the function names `globals:section`, which does not count.
When a run leaves such an object and stays in its section, the whole section is taken as one buffer, and the row says that an index from one variable into the next is not seen.
In an object file with debug information the C text can say which variable is meant (`A64Stave/statics.py`). When the text of the function names exactly one variable of the section, every address of the function in this section means that variable: the place has its size, an address before or behind it is outside,
and the rows name `border:debug`, `border:source` and, for a text from `--source-root`, `source:given`. The text of the function includes every function of the same text that it calls or that was put into it, every macro it uses, and every function whose address one of its variables holds.
The debug information has to give the place and the size of every variable of the section, without a gap or an overlap, and every name in the text has to be known. `globals:section` stays when two variables of the section are named, and when the text is missing or is not read: a condition for the preprocessor, a header that is not of the C library,
a macro with two definitions, machine text, an alias, a variable whose place is not known or that can hold an address of the section, a function that only this text can call and that takes a pointer, an address from outside in a text that compares addresses. This is a check of the tool, not a part of the theorem.
`^=SECTION:BYTES` gives the content of a read-only section of at most 4096 bytes for that case; a run that reads invented content of a constant table gives no `input`. Two places of one section that overlap are one object.
`&?NAME` says that the function rests on `NAME`; every row about it that is proved or that shows an input repeats the name. No byte is lent memory and a known constant at once.
A variable of a thread is such an object too: `%tls:1:RD:RN:K` and `%tls:0:RD:RN:K` are the two `add` that put the high and the low part of its offset on the thread pointer (`tpidr_el0`).
`TlsAt` is a hypothesis of the printed theorem: the thread pointer at the entry plus the two parts is the address `K`. `checkG` refuses these words, only `checkT` takes them, so no theorem without `TlsAt` speaks about them.
Such a row ends with `[assume tls:block]`: the linker and the loader put the variable there, and no other thread has the address.

- Row `access`: one for each load and store through a pointer argument, with the compares before it, and for each compare whether other places are reached when its branch is changed.
  That is a test on sample inputs, never a verdict: the row is a `hint`.
- Row `outside`: `open` when `NAME.lean` holds the theorem `NAME.outside`. With `check=SECONDS` as second argument, under `lake env`, the program gives the files to Lean and writes `proved`
  when Lean accepts the theorem with the three axioms, `unknown` when it refuses or does not answer in that time; `NAME.more`, when it exists, is a second try with more relations.
  The row names what the theorem assumes. `input` when an input leaves the buffer: the theorem is `NAME.leaves`, or the row says that there is none. `unknown` in all other cases, with the reason.
  `A64Stave/outside.py` has a third try, `NAME.last`, for functions with objects, blocks or buffers behind pointers: all relations and the measure. When Lean refuses only relations there, the request goes to the program again with `drop:HEAD:NUMBER` for
  each refused one, and the text comes without them and without those that trials then break, at most twice. A text without a relation is a full proof or none: nothing is assumed in its place.
- The relations of these functions are guessed from runs and kept only when no trial breaks them. The trials put the largest, the smallest and the signed border values, 0, 1 and constants of the code into loaded words, take word arguments at and near the count, lay
  buffers over each other, and go through branches that no run took. What a trial does not break can still be false; then Lean refuses it.
- Two loads of one address in one block without a store or a call between them give one value (`A64Safe/HeapOnce.lean`): the proof speaks of the blocks after `Chk.onces`, the theorem of the lifted ones.
- The theorem says nothing about a run that leaves the function's own frame area, or that reads there a byte which nobody wrote. So a function that uses a local array (loads and stores that are no
  fixed stack cells) has at best `unknown` with the name of the accepted theorem: the buffers are proved, the own frame is not. An input whose run leaves the own frame area gives
  a row `outside` with `input` and `NAME.leaves`, a read of an unwritten byte a row `unwritten` with `input` and no theorem.

Hypotheses of `NAME.outside`, all in the statement: the frame is mapped and apart from the code (`Pre`); the lent memory is mapped, apart from the frame and from the code (`Lends`), and contains the
buffers (`Covers`), the objects of the program among them (`GMapOk` ties their addresses to the instructions); no buffer goes past the end of the address space; a pointer named in a field is there at the start (`dwordAt`) and, when the function
stores, its buffer is apart from its slot. Buffers may overlap each other. For each unknown callee `Strange` says that it returns, keeps `x19` to `x30`, `sp`, the low halves of
`v8` to `v15`, the bytes of the caller's frame, the code and what is mapped (so a use after `free` does not show). It may change all other memory and registers. The row of such a function names the callee and this assumption. A function
that gives a callee an address of its own frame is refused.

Library functions have a record in `A64Run/KnowTable.lean` (what they read and write, what must lie apart, what they give back, whether they return); `!NAME|SPEC` gives a record for another callee, `&PC|SPEC` for the
call through a register at word `PC`, and `&aI|NAME|SPEC` and `&gJ|NAME|SPEC` for each call through argument `I` or through a word of object `J`. `keep=1.2.9` in a SPEC names registers beside `x19` to `x29` and `v8` to `v15` (as 72 to 79) that the callee leaves as they were; no record of a library function has it. For these `Strange` asks the good behaviour only in states that meet the need of the record, and the theorem holds only when the function meets it at each call. A call that does not is a row `contract`.

- `snprintf`, and a function of `--given` with one text for each `%s`, gets its record from the text of the format. `A64Stave/formats.py` follows the register of the format through the code and takes only texts whose bytes stand in a read-only section,
  one or a few of them at each call; those of one call have to ask for the same. A format from an argument, from a table with an index or from memory, and one with a sign that ISO C does not define (`%1$s`, `%'u`), with `%n`, `%.*s`, `%ls` or `%lc`, leaves the function an
  unknown callee. The buffer has to lie apart from the format and from each text of a `%s`; `%.4s` reads up to four bytes. The result lies between the lengths of the shortest and the longest text that the format can give
  (`ret=between.w.LO.HI`), and the bytes up to the shortest one count as written. A run that looks for an `input` takes the text that the call gives with these arguments (`A64Run/KnowPrint.lean`: `%d`, `%u`, `%o`, `%x`, `%c` and `%s` with their flags, width and
  precision). For a floating point number, a pointer or a `*` the answer stays open, and what a run shows after such a call is `unknown` and no `input`. Both readers are code without a proof.
- `memcpy`, `memmove`, `memset`, `memcmp` and `strncpy` with length 0 accept any pointer, also null. ISO C (C17 7.24.1) forbids that, the usual libraries allow it, and no row shows such a call.
- The end of a run in `abort` or `exit` is an end. `__stack_chk_fail` has a need that cannot be met: it must be proved that no run comes there.
- `Strange` speaks of a record `own` that the allocator keeps in memory: which blocks live, with their sizes. A step that changes only the frame, the lent memory and living blocks leaves the record as it is. `malloc` and `calloc` give null or a block apart from
  the lent memory, the living blocks, the frame and the code, and the block joins the record. `free` takes a living block out of it. A later `malloc` may give the same place again, and a freed block may be unmapped: only the frame, the lent memory
  and the living blocks stay mapped. Use after `free`, a second `free` and an access without a test for null have no proof.
- `=J:NAME,NAME:SECTION` says that object `J` holds the addresses of these functions: a pointer from it is not null (`table:fixed:SECTION`). `lift.py` writes it only for a section that the object file itself marks as
  read-only (no write flag, or `.data.rel.ro`), and the row names that section. Without a section the entry is ignored.
- `cell=I.OFF.W` in a record is a value of width `W` that the callee reads at byte `OFF` behind argument `I`. It counts as a further
  argument, so a span may start at it. The place must be inside a buffer, and a pointer from it is known when a field names it. A cell
  behind an address of the own frame has no proof.
- `?J:0` says that object `J` is the word that a stack check compares, `?J:1` that object `J` holds the address of that word (GOT).
  Two loads give the same word, no store of the function may reach it, and the theorem takes as hypothesis that nothing writes it
  while the function runs, or in any later state of the machine (`guard:fixed`).
- `strncpy` reads its source up to the first zero byte, at most `n` bytes (flag `u` of a span). A source with fewer than `n` bytes needs a zero byte inside its buffer.
- A `br` through a register that belongs to no recognised table is a tail call: the frame is given back, `x19` to `x30` hold their first values again, the pointer is not null, and the run
  ends with the return of the callee. The row names `callee:pointer`, or the functions when the pointer comes from a constant table (`=J:NAME,NAME:SECTION`).
- When no relation is found, a function without calls is tried again with the bytes of its constant tables (at most 512 bytes each, `*BYTES` in the request): the theorem then has the hypothesis `ConstsHold`,
  and the row names `table:fixed:SECTION` as well, or `table:fixed` when the request does not say the section.
- A line that begins with `region ` has pointers whose length is not one number or one argument. `e4@1`: elements of 4 bytes up to where argument 1 points. `c4@1:0-0*2,1-9*5,..`: the number of elements is a table over argument 1,
  and the ranges must fill all its values. The rows are `NAME.regions` (no access outside) and `NAME.settled` (the run ends without a hidden trap). For `e` the statement asks that the end lies at or behind the start, at a distance of whole
  elements below 2^63 bytes (`len:ptrdiff`). For `c` there is one certificate for each range of the table. `A64Safe/{Stride,Region}.lean` hold the theorems, `RegionRow.lean` the search and the printing, `RegionTest.lean` right and wrong lines.
- A line that begins with `veil ` belongs to a function with an `out` pointer, whose memory has no defined content at the start; `o` is such an argument. `NAME.unread` says that a run whose loads see only the other buffers (`Veil.outerV`) is
  the same run, so no load reads what the entry does not define; when the function loads from another buffer, the two must not overlap (`objects:apart`). A function that reads back what it wrote there stays `unknown`. The theorem
  says nothing about what is in the buffer at the end.
- `%gotlo:RT:RN:G:K` is the load of the address of object `K` from the table of addresses at `G`: `Placed` says that the image holds it there. The object must be defined in the same file with a known size.
  `[assume got:fixed]`: the linked program keeps this definition and this load, and nothing writes the table.
- A finding that rests on an invented answer of unknown code is `unknown`, never `input`.
- An `input` of a function with a local symbol that code of the same object calls is `unknown` in the table of covered functions, unless the debug information says that the code is not optimised: the compiler may have dropped a test that none of these calls needs.
- A function that uses a register which nothing has set is `unknown` (`A64Stave/results.py`): the C text forgot to set a variable or a result. Not set are the registers that hold no argument at the entry, also the ones a function has to save, and all registers that a call may change, up to those of its result. The rule reads the machine code, no theorem does. It follows such a value through copies and arithmetic, and it counts as a use to return it, to hand it to a call, to store it, to branch on it or to form an address with it. Saving a whole register to the own frame is no use. The rule accepts a register that the code of a callee in the same object never writes, as gcc keeps values over such calls, and it knows calls that never return. A value that a branch excludes still counts, so some right functions stay `unknown`.
- A jump without a relocation to the first byte behind a function is no tail call. Unoptimised code of clang ends an unreachable branch that way, and it then runs into the next function. A real tail call to the function that stands directly behind is refused with it.

- Nothing says that such a function ends. The model has a number of rounds, and the theorem holds for each number.
  The row `whole` says it. When the end of a loop rests on the zero at the end of a text, `NAME.lean` holds one theorem more, `NAME.ended`. Its certificate (`A64Safe.Ends.ok`) has relations between the variables
  of a loop head, for example "the index is below the length". Each jump to the head has to show them again, and a loaded byte that is not zero shows that the place was not the last one of the text.
  A loop that goes back because an exclusive store failed has no measure of its own, since the model lets such a store fail at any time (`spare`, a part of `State.unsaid`). The theorem then has the hypothesis `ExclEnds`, and the row names it:
  `excl_ends`. A loop that goes back for another reason still needs its measure: one that waits for a value, or one that goes back before its store, is refused.
  A caller of such a function has the same hypothesis (`NAME.tries`, `A64Safe.Pass.Tries`), at any depth of calls. In a group of functions that call each other such a loop is refused.
- No Stave text is made for these functions, and callees with a known body count as unknown.
- `unknown`: an access through a pointer that was loaded from memory and that no field describes.
- `unknown`: the kind `all` of a function whose own frame area is above 1 MB. The search keeps marks for each byte of the frame, and one such function must not use up the memory of the run.
- Refused or `unknown`: flags that a second branch reads when a store stands between the two branches, stores of a stack address, relations that are not linear.
- An instruction without a rule (vectors, `f32`, `crc32`, `cls`, conversions, rounding, hints) writes an unknown value into the register or the flags that `effOf` (`A64Run/Any.lean`) names. When a later instruction reads this register, the model
  has the move `.free`: a variable that stands for the real content. The model has no value for it, so the theorem holds for every value, and an input that needs a certain value is found only by a run of the machine:
  the row is `input` when Lean accepts `NAME.leaves`, else `unknown`. An index such as `a[popcount(x)]` stays `unknown`, because nothing says that the unknown value is small. An instruction that uses an address of the own frame
  as a number is refused.
- `A64Run/{Out,OutStep,OutRule,OutLift,OutSound}.lean`: model, checker and theorem. `A64Safe/{OutVc,OutVcOk,OutEnd}.lean`: the conditions for each block and the theorem. `A64Safe/OutHit.lean`: the machine run
  of an input. `A64Run/OutPlan.lean` and `A64Safe/{OutInv,OutPick,OutText,OutGuard,OutRow,OutMain}.lean`: search and printing; not trusted. `A64Safe/OutTest.lean`: examples and planted faults.
- `A64Safe/{OutArith,Lead,Band}.lean`: what masks, sign bits, remainders, `clz` and `rbit` say as inequalities, and the closing tactic that uses it. `A64Safe/Mask.lean`: the same for masks in the certificates. `A64Safe/LentPart.lean`: a certificate
  is checked block by block, and facts that no block needs are left out. `A64Safe/OutArithTest.lean`: examples and planted faults.
- The row `unset` is `unknown`: a register that holds nothing defined at the entry is read on a path where nothing wrote it. The model lets such a register hold any value, so a theorem about the function does not speak of this fault, and no proof settles the row. Every request gets it, also one with regions, blocks or shapes.
- `Arm64/Effect.lean`: what an instruction of `Arm64` writes. `A64Run/{WideM,AnyM,Any,AnyOk}.lean`: the machine step for words that `A64` does not decode, the table `effOf`, the theorem. `A64Safe/AnyTest.lean`: examples and planted faults.

### What a function needs from its pointer parameters

`a64need DIR check=SECONDS jobs=N sig=FILE` reads the same lines, all functions of one object in one run, and writes `DIR/needs.tsv` and `DIR/NAME.need.lean`. It runs the lifted blocks on random memory,
guesses for each pointer parameter, and each pointer that a parameter leads to, the bytes read and written as a term over the arguments, and prints a proof. Lean decides: `NAME.need` says that no access is outside
when the need holds, and what holds of the result; `NAME.tight` is one input per pointer for which one byte less is too little, it does not say that the need is the least one for all inputs.
A need above 0 bytes includes that the pointer is not null. `NAME.rooted` is the same theorem with the lengths of the signature (`FILE`) instead of the need. Only this one gives a row `proved`, and the row names the
assumption `need:NAME`. `A64Stave/needsig.py` writes one line of `FILE` per function: the length of each pointer, given by the types or the only integer that can be its count, and behind `@` the functions that call it.
With two integers to choose from there is no length. A function that others call, whose address is taken or whose callers are not known gets no such row: each caller must prove the need.
Functions that call other code, chains of list and tree nodes, and lengths that are products of two loop counters stay `unknown`.
The rows speak about accesses only, not about division, shifts or endless loops.

### Errors that the CPU does not report

`a64ub DIR` reads the request lines that `A64Stave/silent.py` makes from objects and their signatures, and writes one theorem per function and kind into `DIR/NAME.ub.lean`. The kinds are: a run past the last instruction (`falls`), the depth of the stack
(`stack`), addresses that are no multiple of the size of the access (`align`), writes to constants (`const_write`), conversions of floating point numbers (`float_int`), addresses of a frame that is gone (`dangling`), bytes of a new heap block that are read
before they are written (`heap_unwritten`), and the arguments that a format string asks for (`format`). `silent.py OBJECTS --out DIR` runs all of it and counts a theorem only when Lean accepts it with the three usual axioms.
A variable that another object defines counts as a constant, because this object does not say whether it may be written.

- The statements speak about every state that `Goes` reaches: `next1` inside the words of the function, and after a call any state that keeps `sp`, `x19` to `x30`, the code and the own frame.
- The certificate is a list of abstract states (base, interval, remainder) for the loop heads. The kernel evaluates `check`; the program that finds the states is not trusted. When one certificate is not enough, a proof splits on the range of an argument
  (`checkS`), on the remainder of an address and an index modulo 8 (`checkC`), or unrolls the loops.
- A conversion to an integer is proved from the compares, constants, products, quotients and differences before it (`floats_fit`): the number is in the range of the integer type on every path. A float that lies in a stack slot is not followed.
  A compiler may convert first and test afterwards. Then the theorem says `misfit t = false ∨ Unread t` (`floats_used`): when the number does not fit, the state after a few more steps is the same for every value that stands in place of the result, except for a scratch register at the return.
- For `heap_unwritten`, `memcpy`, `memmove` and `memset` write their whole length (`contract:memcpy`), and a proof can have one theorem for each value of a small length (`heap_split`, file `NAME.heap.ub.lean`).
- A function that calls itself, or a group that calls each other, gets a bound on the nested calls when one integer argument falls (`nestAll`, `nest_stack`).
- An `unknown` is no finding. The program never claims that an input reaches an error: machine code of a byte copy and of a misaligned access can be the same, and a conversion may stand before its test.
- The theorems `dangling`, `heap_unwritten` and `format` print a list of origins: an argument, an object, the frame of the function or the number 0, each with the smallest and the largest distance from it. `dangling` says that each address that is used,
  stored outside the frame or returned lies in one of them that is not the frame, or at an instruction of a printed list (`loaded_alive`), or not below the stack pointer. `heap_unwritten` says that a read of bytes that nobody wrote starts from an origin that is no new block.
  `format` says that the argument of `%s` is made from an origin that is no number. Two names stand for a distance that may leave the object: `in_bounds` for an address that is used, which the theorem of `a64outside` shows, and `made_in_bounds` for an address that is only stored, returned or
  given to `%s`, which nothing here shows: C forbids to make an address outside the object. A number that is not constant is named `stack:high`: the stack lies above the first 4 GB.
- Only the row `align` assumes that pointer arguments and loaded addresses are aligned (theorems `F_NAME_aligned.align`); the other kinds do without it.
- Each row names what it assumes, among them `stores_outside_frame` (the theorem of `a64outside` about the same function), `loaded_alive` and `loaded_writable` (addresses that are read from memory), the contracts of `malloc`, `memcpy` and `printf`, and `effects:table` (an instruction of which only the written registers are known).
- `A64Safe/UbTest.lean` holds small word lists with a right certificate and wrong ones that the kernel must refuse.

### Calls of own functions

`a64pass DIR` reads the same request lines, all functions of one object in one run, and writes `DIR/NAME.lean` and `DIR/pass.tsv`. It takes the functions from the leaves up. A callee with its own theorem gets a contract (`made_of`), `NAME.gets` proves that the callee keeps it,
and `own_obeys` turns this into the hypothesis that the theorem of the caller needs. So `NAME.own` holds without a hypothesis about own callees: every run ends, no trap, accesses inside, the own frame read only where it was written.

- The code of each own callee must stand at the target of the call, its stack lies below the frame of the caller and is mapped (`stack:N`), and the last byte of the address space is not mapped (`top_byte`).
  An own callee asks for mapped buffers, so a null pointer with a length above 0 breaks its need without a word about null.
- The row of a caller names every assumption that the row of a callee names, after the words `by its own callees` those that its own theorem does not name. Left out are `need:F`, `not_null:aI` and `ends:aI`: they speak about the arguments of the callee. `stack:N` of the caller holds the deepest callee.
- `NAME.own` speaks about the caller. That a callee divides by no 0 and stays inside its own frame is the theorem `CALLEE.settled` of the same file, and `own.py` refuses the row when one of them is missing.
- The first contract of a callee leaves its result open. When the caller has no theorem with it, the callee gets contracts that say what the result is (`told`): a place inside the buffer of an argument, with or without null, or a number with a bound.
  Runs of the callee propose the bound, `NAME.tells` proves it at each return, and `told_gives` hands it to the caller. No assumption is added. A result inside a global, a fresh block, or a node of a list has no such contract yet.
  `A64Safe/GiveTest.lean` holds a bound that is one entry too wide, a claim that leaves out null, and a caller that does not ask for null, all refused.
- A function that calls itself, or a ring of functions, gets a proof when a number falls with each call: an integer argument, a constant minus it, the smaller one of it and a constant, or the difference of two arguments (`gets_next`, `safe_next`).
  An argument that is at least halved, or at least doubled up to a constant, bounds the depth by a logarithm (`pows_next`, `tops_next`). When such a number has a largest value, the row names the stack of all levels as a number.
  The ring may call functions of `--given` that write nothing; their contracts are premises for each level.
- A function with a callee that hands out or takes a block (`malloc`, `free`) and an own callee stays `unknown`: nothing says that the block lies apart from the stack of the own callee.
- The hypothesis about a callee asks for the first return only when the callee hands out a block. `A64Safe/PassTest.lean` holds wrong contracts that are refused.
- A caller may give an own callee the address of a place in its own frame: an array, a struct, one word. `OutAll` asks at the call that the place lies inside the frame and that every byte the callee reads there is written (`A64Safe/OutLend.lean`).
  The bytes that the contract asks for must also lie in the variable that the address starts from. This is a check of the tool, not a part of the theorem, as for an access with a fixed place. `A64Stave/border.py` names the variable for each argument register at the call
  (`&@CALL:ARGUMENT:PLACE:SIZE`): the C text of the argument has to begin at that variable (`t`, `&x`, `s.a`, `&t[2]`, or a pointer that can point into this array only), and for an array inside a struct the border is that array. A call without a readable
  text needs a variable that is the only one in the frame, or an array that the statement confirms. `A64Safe/OutAllFind.lean` (`lends`) compares this place with the contract. A need that is larger, a place or a length that is not fixed, a callee with a
  floating-point argument or an object without debug information gives `crosses unknown` at the call, and the caller does not count, also when it has no local array. `A64Safe/PlaceTest.lean` and `scripts/a64run/places.json` hold the refused cases.
  After the call each byte that the callee may write has some value when it was written before, or when the callee surely writes it; all other bytes keep theirs.
- "Surely writes" is `NAME.fillsK` (`A64Safe.Fill.Fills`): in every run of the callee's model that returns, each byte of the part at argument K was written, and no byte of it is read before that. `NAME.sureK` is the contract with this claim,
  and `NAME.vouchedK` (`Vouched`) ties the claim to the code at the address of the callee: its checked block model, `NAME.fillsK` for each such part, and the same for its own callees. `NAME.own` of a caller states this for each call (`Backed img [..] callee`), so it cannot be proved without `NAME.fillsK`.
  The list in `Backed` names the foreign functions whose stated contract says that they write bytes, and the row holds `contract:F` for each. `own.py` refuses the row when a proof is missing, when the statement does not hold `Backed`, or when such a name is not in the row; the row names each `NAME.fillsK`. When the callee reads other buffers, the contract asks that they lie apart from the filled part. A callee that fills the part on some paths only, or that fills as many elements as a run-time count says, keeps the weaker contract.
- `A64Safe/LendTest.lean` holds refused cases: one byte past the place, a read of bytes that nobody wrote, a callee that leaves a gap, stops early, or reads the part before it writes it, and a call of an unknown function that gets the address.

### Runs of the machine model that the kernel checks

`A64Safe/Mach*.lean` run the machine model on packed states. `reaches_of` proves that a start state reaches an error at an instruction (`Reaches`), `never_of` that a run never ends (`Never`), and `unsure_of` that a result depends on bytes that nothing wrote. They hold for every `Unsaid`.
A step without a rule, among them atomic instructions and interleaved vector loads and stores, stops the run: then there is no theorem. `A64Safe/MachTest.lean` holds a right case and wrong ones.

### A checked build of the C source

Some errors of C leave no trace in the machine code: signed overflow, an index past an inner array, a `bool` with another value, a missing return value. `A64Stave/checked.py COMMANDS --out DIR` takes the
compile commands of the program (`compile_commands.json`, or one command in each line), builds each file once more with the undefined behaviour sanitizer in trap mode, and gives one row for each `brk`:

```sh
cd formal; lake build A64Safe.ChkOnce A64Safe.OutHit a64checked
python3 A64Stave/checked.py compile_commands.json --sigs functions.json --out DIR
```

- `proved`: Lean accepted `NAME.checked`, `Chk.Proved` in `A64Safe/ChkRun.lean`: for all arguments, all memory and all answers of callees that meet the conditions in the statement, no run of the machine words ends at that `brk`.
  A run of the model also ends at an access outside of the buffers, so the row says "unless it did another error before" and counts only beside a proved row `outside`. `unknown`: no proof was found, or Lean refused it. It never means that an error was found.
- `chain.py` on such an object joins both proofs. The accesses are proved for blocks in which each `brk` returns (`hush`), the table of ranges shows that no `brk` is reached (`Quiet`), and `calm_*` in `A64Safe/ChkCalm.lean` give one theorem about the machine words: no access outside of the buffers and no failed check.
  The rows `whole` and `outside` then name `addresses`: each pointer argument is not null and aligned for its type, and each address that is read or written lies below 2 ^ 52. A function that calls the allocator gets it with `outside_ask_calm_h` in `A64Safe/HeapCalm.lean`: the result of `malloc` and `calloc` is taken as aligned for every type, as their contract says, and a run in which it is not is left out by the condition `Heeds` in the statement. A null pointer or a pointer that is not aligned lets the check fail, so a proof without this name does not exist for such code.
- `assumes` names each condition: `sanitizer` (the compiler puts the checks where C forbids something), `buffers`, `addresses`, `globals`, `contract:NAME` (a known library function), `callee:F` (code that is not looked at: it returns and keeps the saved registers and the frame), `returns:F` (the result of `F` keeps its signature, which no row proves). Of a pointer that is read from memory nothing is assumed, so the check of such a pointer stays `unknown`.
- `--safety` takes the tables that `chain.py --only-safety` wrote for the same objects and shows their inputs that reach a `brk`.
- The rows speak about the source and the kinds that the compiler checks. They say nothing about a binary whose source is not at hand, about data races, strict aliasing, signal handlers or `longjmp`.
  The check for pointer arithmetic sees only an address that wraps around, not a pointer that leaves its object. Unsequenced changes are a warning of the compiler, no proof.

### Generated functions with known errors

`scripts/a64cov` makes C functions in pairs, a right one and one with a planted error, builds them with two compilers at several levels, and finds out by runs of the ARM code, with every access watched, which of the built functions really go wrong and where: `ub_truth.py` on an ARM CPU, `truth.py` and `ptr_truth.py` in the emulator `qemu-aarch64`.
Then it compares this with the answers of `chain.py`:

- `gen.py`, `ptr_gen.py` and `ub_gen.py` write the sources, the signatures and the list of planted errors: ordinary functions, functions that hand pointers to each other, and one family for each kind of undefined behaviour. `truth.py`, `ptr_truth.py` and `ub_truth.py` make the runs.
- `truth.py` also compares a returned pointer with what the signature says of it (`in`, `count`, `len`, `null`, `zero`, `heap`). A function that gives back a wrong pointer is a wrong function, also when only its caller goes wrong. What the runs cannot decide is "no truth": a planted error that shows only in another function, or
  nowhere, and an access that the C text puts outside of its array on a line where the machine code still reads or writes something else. Such functions stand in no number and are listed.
- `cover.py CORPUS --out DIR` prints how many correct functions are proved, and lists each wrong function that was proved safe and each right one that got an input. Any of these two makes the exit code 1, also when the input was seen only in a run of the model. Under the number of the correct functions stand its parts: the right twins alone, functions of a wrong twin whose text is that
  of the right one, and wrong twins whose error the compiler removed, which are listed by name: the C text goes wrong, or the same function in another build of the same sort, and this machine code does not. An error that only a checked build can show never counts as removed. Beside this it counts wrong functions that got an input of the right kind, and functions that are proved although they have an error of a kind about which "proved" says nothing, for example a misaligned access or a wrong result.
- `ub_cover.py` also runs `silent.py` and `checked.py` and counts each kind of undefined behaviour by itself (`ub_table.py`). A step that is missing or stops leaves no rows of an earlier run and makes the exit code 1. In a checked build a function of a kind that the compiler does not check is in no number, and a function of which only the checks are proved is counted apart.
- `cover.py --join` makes one table of several parts. It names each part that is not whole, refuses a part that comes twice, and shows a false proof also when it lies in an object that is outside of the numbers. Answers are kept from run to run only while the tools and the built Lean library stay the same.
- A row counts only when each name in its column `assumes` is in the closed list of `cover_rules.py`, which is the list of `A64Stave/verdict.py` and, for the rows of `silent.py` and `checked.py`, the names in the second table below. `stack:N` counts up to the usual limit of the stack of a process, never when `N`
  depends on an argument. `table:fixed:SECTION` counts only for a read-only section. `contract:F` counts only when `F` is a function of the C library or an outline atomic, `given:F` when a file of `--given` states the contract of `F`; the summary has the number without these too, and `pointer:F` never counts. `objects:apart` (the proof uses that two buffers do not overlap), `not_null:aI` (argument `I` is not null) and `ends:aI` (argument `I` is a text
  with a zero byte) do not count when the signature allows the opposite.
- An input counts only when it keeps the signature: one that gives a `bool` argument a value other than 0 and 1 is `unknown`. An input that the reader cannot compare with the signature, because the row does not show the contents of a buffer or the target of a pointer, does not count and has a number of its own.
- The table gives the correct functions proved twice, the second time without all that rests on a name about the system (`stack:N`, `stack:8M`, `top_byte`, `guard:fixed`, `got:fixed`, `table:fixed:SECTION`, `tls:block`), on the stated contract of a foreign function (`given:F`), on the text of the source (`border:source`, `source:given`) or on the filter `words:F`.
- `addresses` counts only for a checked build and only when the signature does not allow null; `ub_table.py` decides that and leaves these functions out of the second number too. `ub_cover.py` hands `--given` on to `chain.py`. `silent.py --given FILE` names `given:F` in place of `callee:F` when the file states the contract of `F` and the object does not define it; its rows about the stack keep `callee:F`, because no contract speaks about that.
- `cover_test.py`, `ub_table_test.py`, `variadic_test.py`, `backed_test.py` and `scripts/a64run/cover.py` test these readers with programs that only print rows; the job `formal` runs them.

### Names of assumptions

Each row names what its theorem takes as given and nothing here proves. A caller names what its callees name. A row with a name outside this table does not count as covered.

| Name | Taken as given |
|---|---|
| `types:sigs`, `types:debug`, `types:clone` | the argument and result types: from the file of `--sigs`, from the debug information, or, for a part that the compiler split off a function, from that function. A local function whose arguments the compiler may have changed gets them from the registers that the code reads and from the places that the debug information gives |
| `len:sigs`, `len:debug` | the length of each buffer, from the same places |
| `buffers` | each buffer that the signature gives is mapped with its whole length and does not go past the end of the address space |
| `globals` | each object of the program that the code reads or writes is mapped with its size, which a symbol or the text gives, or beside `border:debug` the debug information, and lies where the linker put it |
| `globals:section` | beside `globals`: the object file does not say how far one of these objects goes, so an access from one variable into the next is not seen. Such a row does not count |
| `fields`, `links` | a pointer inside a struct holds a buffer of the stated length; following the links of a list or a tree ends, and no node is reached twice |
| `objects:apart`, `not_null:aI`, `ends:aI` | the buffers do not overlap; argument `I` is not null; argument `I` is a text with a zero byte. Refused when the signature allows the opposite |
| `len:ptrdiff` | no buffer has 2^63 bytes or more |
| `need:F` | the signature of `F` gives no length, so its buffers are those that `a64need` found; the row falls when a caller in the given objects is not proved |
| `contract:F` | `F` of the C library, or an outline atomic, does what its standard says, and its code runs in this model from the call to the return (`Obeys`). Code that the model does not run, such as a system call in `malloc` or `dc zva` in `memset`, does not meet the hypothesis: of a program with such code the theorem says nothing, and the row holds only as far as the contract stands for the code |
| `given:F` | a function that no object holds does what the file of `--given` says, in the same sense as `contract:F` |
| `words:F` | a caller of the variadic function `F` sets every word that `F` reads; in the row of `F` itself: each caller passes the words that `F` reads without a look at the count. A filter over the machine code checks it, no theorem does |
| `stack:N`, `top_byte` | `N` bytes below the entry are mapped, for the own frame and the frames of the own functions that it calls; the last byte of the address space is not mapped |
| `guard:fixed` | nothing writes the word of the stack protector, from the entry of the function on |
| `got:fixed` | the linked program keeps this definition and this load, and nothing writes the table of addresses |
| `table:fixed:SECTION` | nothing writes this section, which the object marks as read-only; the row uses its bytes: a constant, a jump table, a table of functions or the zero byte of a text |
| `tls:block` | the linker and the loader put the variables of the thread where the code looks for them, and no other thread has their address |
| `one_thread`, `aligned:atomic` | no other thread writes the same memory during the run; a pointer that the caller hands over is aligned for its type. That the address of each atomic access is then a multiple of its size is checked by a filter over the machine code (`A64Stave/atomics.py`), no theorem does |
| `excl_ends` | an exclusive store succeeds at some time: only finitely many of a run fail |
| `isa:wide` | the machine definition of some vector instructions, which was compared with a processor |
| `no_pac` | the processor does not sign return addresses |
| `fpcr0`, `floats_ok` | the control word of the floating point unit is 0, for each function that uses, or whose callees use, a scalar or vector instruction on floating point numbers; the assumption `FloatsOk` below |
| `border:debug`, `border:source` | the border of a local array, or of a variable whose address is taken, comes from the debug information, or from the C text of the line that the line table names; both together also for the border of a variable of the program that no symbol names |
| `source:given` | the text that `--source-root` names is the text of the object |
| `addresses` | only for a checked build: a pointer argument is not null and aligned, and each address that is read or written lies below 2^52 |

The hypotheses behind `guard:fixed`, `table:fixed`, `excl_ends` and `top_byte` speak about every state that the machine reaches from the entry, also after the return.

Rows of `silent.py` and `checked.py` have names of their own. Each counts only for the kind of row that is named here:

| Name | Row | Taken as given |
|---|---|---|
| `stores_outside_frame`, `in_bounds` | any row of `silent.py` | proved by the row `outside` of the same function; counts only beside it |
| `stack:8M` | `stack` | a process has 8 MiB of stack |
| `aligned:args`, `aligned:loaded`, `aligned:heap` | `align` | a pointer argument, an address that is read from memory, and a new block of the heap are aligned for their type |
| `quad_elems` | `align` | an access of 16 bytes needs only the alignment of its elements |
| `args_writable`, `loaded_writable` | `const_write` | a pointer argument, and an address that is read from memory, leads to memory that may be written |
| `loaded_alive` | `dangling` | an address that is read from memory leads to a living object |
| `sanitizer` | a check of `checked.py` | the compiler puts its checks where C forbids something |

Names that appear in rows and never count, among them: `aligned:offset` (nothing shows that the address of an atomic access, here or in a callee, is a multiple of its size), `heap:written` (nothing shows that each byte that is read from a new block of `malloc`, `realloc`, `aligned_alloc`, `reallocarray` or a function of `--given` was written before), `callee:F` (code that nobody looked at returns and keeps the saved registers), `pointer:F` and `callee:pointer` (a call through a pointer), `weak:F` (another object can replace `F`, which the function or one of its callees uses), `globals:section` (the code reads a whole section, or an object whose size no symbol gives), `effects:table` (of an instruction only the written registers are known),
`border:base` (nothing shows from which variable an access starts; also when the object has no debug information about the variables and the function uses its own frame for more than the saved registers), `blocks` (a pointer argument is the start of a living block of the heap), `stack:N` above the usual limit, with an `N` that depends on an argument, or `stack:?` when the size was not found.

### What is not proved

- The ARM model is trusted: `A64`, and in addition `A64Run/VecM.lean` (vector constants, their stores and loads, `fneg`, `addp`, `mvn`, `dup`, `cmeq` and `umaxp` in one shape each, `ucvtf` with a scale, and `fcmge` and `fcmgt` of two doubles) and `A64Run/FloatM.lean` (scalar
  floats, by `Arm64.execSimdFp`, and loads and stores of `d` registers). `scripts/a64run/sign_cpu.sh`, `scripts/a64forms/run.sh`, `scripts/a64fp/check.sh`
  and `scripts/a64fp/memory.sh` compare model and rules with the CPU of an AArch64 Linux machine; `scripts/a64fp/plant.sh` plants faults that the comparison must find.
- `A64.Unsaid` holds what the model leaves open: whether an exclusive store fails, and the results of the words whose effect alone is known. It is a part of the start state that no step changes, so a theorem about every start state holds for every such answer, and nothing in the libraries is `opaque` for it.
  An answer is a function of the visible state, so in the model a store that fails and is tried again from the very same state fails again. A processor may answer differently the second time. Such a run reaches only states that a run without the round before reaches, so no access is missed; this is an argument in words, no theorem.
- `A64Run/AnyM.lean` adds to the machine step the vector instructions of `Arm64`, `A64Run/WideM.lean` exact forms that `Arm64` does not decode (`movi`, `uxtl`, `uaddw`, `umull`, `ushl`, `fcvt`, `frintx`, `fsqrt`, `fmla` and others), and `tabDst`
  a table of words of which the model says only what they write: there the result is `anyVal`, a value that the start state brings along (`State.unsaid`). For such a word the effect is a definition and no theorem: a row with one ends with `[assume effects:table]`. `scripts/a64run/any_cpu.sh` runs random
  words on the CPU of an AArch64 Linux machine, compares the registers that must stay and the results of the exact forms, and finds the faults it plants. The step assumes that the CPU has the extension of an instruction that it runs. The comparison leaves out words that its CPU does not have.
- A shift of a vector by a register (`ushl`, `sshl`) gives a row `shift` with `unknown`: nothing says that each amount is below the width. This row stays open beside a proof of the whole function, and the function does not count as covered, also when each amount is masked.
- `FPCR` is 0 for the whole run; that is part of the machine definition and does not stand in the statements. The exception flags in `FPSR` are not described. The model `Arm64`
  lets a program write the bits 0 to 2 of `FPCR` (`FEAT_AFP`) and gives them no effect.
- `next1` steps the hints of pointer authentication (`paciasp`, `autiasp`, `pacibsp`, `xpaclri` and so on, `pacHint` in `A64Run/AnyM.lean`) as if they did nothing, modelling a CPU without pointer authentication. Nothing is claimed about a CPU that signs or authenticates return addresses. The forms that are no hints (`pacia x0, x1`, `retaa`) are refused. A row of `--safety` says so when the function, or for `a64safe` a function it calls, has such a hint; the table of
  joined functions does not repeat it.
- `FloatsOk` is an assumption about the compiler, taken from the rules of the language; `floats_possible` only shows that it can be met. The theorems hold for the IR text made for
  `aarch64-linux`. Nothing is claimed for x86-64: `a64join` refuses a function with floats when the IR is made for another target. A caller that runs with another rounding mode is outside.
- A function whose result or branch depends on the bits of a NaN from an operation is refused. A NaN from an operation may lie in the stack area when every access to that area has 8 bytes at a
  multiple of 8 (`Area8`); in another stack area a stored value must have fixed bits, or the function is marked `not proved`.
- The upper halves of the vector registers are not mentioned. A register that the function or a callee writes, beside the result and the saved ones, is not mentioned either.
- For a function with a local array the theorems speak only of inputs for which the model gives a result, unless `--safety` proved `never_none`.
  `never_none` and `bytes_ir` stand in two files.
- Old bytes do not contain the lengths of local arrays. In the model, in the printed Stave and in the theorems all arrays of a function are one area of the frame, so an index
  that leaves its array and stays inside that area is no error there: it reads or writes the neighbour as the old code does. `never_none` and `returns` do not exclude it.
  `--safety` lists it where the index can reach another place that the code uses. `crosses` is written when another index ends or begins at the border and the shape does not look like one
  array that is walked with a shift (`a[i - 1]`, `a[i]`); this is a rule of thumb. It can be wrong both ways: one array worked on in two halves can get a row `unknown`, and an index that only
  reaches padding by more than one element, or a compiler that writes each access with its own constant offset, leaves nothing to be seen. `beside` has at best `if_one_array`, because the other place may be an
  element of the same array.
- The area begins above the saved registers, or lies in a gap between them. When the function keeps the address of an array, or an integer beside an array of doubles, in a slot below the lowest array, the area
  begins at that array: the slots below are values of the model and no bytes, and the model gives no result for an index that would reach them.
- `--safety` speaks about the machine words, not about the C source. What the compiler folded or removed is not in the table: `a / b == 0` becomes a compare, `a << 32` a
  constant, `a / -1` a negation, a variable that was never set disappears. Not every wrap of `+ - *` has a hint.
  The other way round, a row can be no fault of the C program: `a << (n & 31)` and `n < 32 ? a >> n : 0` compile to a shift without the mask or before the compare, because the machine cuts the amount itself.
  Such a row `shift` has an input, and the C program is right. So the number of functions with an input is not a number of bugs.
- `--safety` runs a callee for at most 4,000 rounds of its loops while it looks for an input of the caller. When that is not enough, the row `callee` is `unknown` and says so.
- A theorem about a function that calls another one of the given objects assumes that the body from there is in the program. When that callee is a weak symbol, another object can replace it at link time, and when the call goes through the address table of a shared library, at load time;
  the row `weak` (a `hint`) and the note of the joined function name it. A definition that is not weak comes before a weak one when the given objects have both.
- `--safety` computes a float operation only on constants. Of any other float result it knows the width, and of a compare that it is one of four values, so a shift
  amount or an index that comes from a float often stays `unknown`.
- `--safety`: the mark at each instruction that hides a trap comes from the list `sites` in `A64Safe/Quest.lean`; that the list is complete is not a theorem.
  The lifter refuses `brk`; the tool reads it as a jump to itself, so those rows speak of changed words. Rows `end` and `brk` with an input are answers of the program.
- The types of a function, from `--sigs`, from the debug information or from the registers that the code reads: a theorem speaks about the registers that they name. A wrong type gives a
  theorem about other registers than the C function uses, or a refusal, never a wrong theorem. Lines and files of `source` are not checked.
- The way from Stave source to IR and from IR to machine code, the reader and printer of the IR, the ELF reader in `lift.py` and `objects.py`.
- Constants outside the function: `adrp` with `ldr d` of an 8-byte or `ldr q` of a 16-byte constant is lifted. The constant is in `f.data`, and `f.Loaded` says that memory holds it at an
  address that these two words name. `lift.py` and `objects.py` take the bytes from the object file. They refuse a constant in a writable section, one that the linker
  writes (relocation) and one that another file can replace. That the program does not write to these bytes later is in `Pre`: they are there at each call. A linker that rewrites the
  two words (`--fix-cortex-a53-843419` can) makes a program for which `f.Loaded` does not hold.
- Other read-only data (tables, strings, small constants) has no Stave text. `a64lift` and `a64safe` take it as `f.blobs`: a load at a fixed place gives its bytes, and `BlobAt` and `RMapOk` say that memory holds them. `a64safe` refuses a load
  at a computed place; `a64outside` reads it as lent memory.
  `lift_ok_ro` and `run_ok_ro` (`A64Run/{SoundRo,LoopRo}.lean`) carry a value of the model with `f.blobs` over to the machine, `ro_returns` (`A64Safe/RoEnd.lean`) does it for a theorem `f.strict`.
- `A64Safe/ConstVc.lean`: conditions for accesses whose bounds come from the bytes of a constant table. A load from the table lies between its smallest and its largest entry, a store must lie outside the table,
  and `ConstsHold` says that memory holds the bytes at the start. It has no rule for a function with calls. `A64Safe/ConstTest.lean`: a table of indexes that is right, and one with an entry that is too large.
- `clz`, `rbit`, `rev16`, `rev32`, `rev64` and a rotation by a register are lifted for `--safety`. They have no Stave text.
- Jump tables of GCC and clang (`br` behind a load from a read-only table) are lifted for `--safety`. The table belongs to the code: `Placed` says that memory holds its entries at the place that the two address words name (`TableAt`), and
  `objects.py` reads the entries from the object. In the model the load of an entry is a row of comparisons of the index; an index behind the last entry is an access `outside`, so a table that was read too short gives no wrong theorem.
  A `br` whose table is not recognised (among them a tail call through a register, and tables whose address a linker folded into one `adr`) is refused. These functions have no Stave text.
- `A64Run/Rec.lean` has the induction over a falling measure and the stack that it needs. Functions of integers that call themselves are refused.
- Refused, with the reason: writable data outside the function, calls to code without a symbol, a jump to a function that keeps less, uses more frame or returns another type, recursion, structs and pointers as
  parameters, arguments on the stack, `f16`, loads and stores of `f32`, a result or a branch of the exact model that depends on an instruction without a rule, byte and halfword stores, byte and halfword loads beside the low end of a spilled value, vectors beyond a constant that is stored to the own frame or folded, and a compare of four equal lanes with a constant whose pairs differ.
- The commands `lift_check`, `stave_check` and the tests with planted faults read definitions with `evalConst`, which is `unsafe`. It only chooses the
  terms; the kernel checks them. Some functions of the planner, the printers and the
  commands are `partial`. No theorem speaks about an `unsafe` or a `partial` definition.

### Files

- `A64Run/Spec.lean`: the machine run, start and end states, `Returns`, `Forever`, `Meets`. `A64Run/Expr.lean`: the language of the models.
- `A64Run/Lift.lean`: the symbolic run and `Fn.check`. Rules in files of their own: `Sign.lean` (bit fields, signed products), `FloatE.lean` (scalar floats).
- `A64Run/{ValI,Forms,SignSound,FloatSound}.lean`: value rules. `A64Run/Fix.lean`: a conversion with a scale is the conversion times a power of two. `A64Run/{MemI,PtrI,VecI,FloatMem}.lean`: the own stack frame. `A64Run/{Block,Sound,Loop}.lean`: blocks, calls, the whole function.
- `A64Run/Slots.lean`: the text form of a word whose immediate the linker fills in: `%page:RD:K`, `%ldrd:RT:RN:K`, `%ldrq:RT:RN:K`, `%tail:K` and the constants `=HEX`. `scripts/a64run/constants.py` tests the reader.
- `A64Run/TableSound.lean`: jump tables. `A64Run/tables.py` finds them in the words and relocations of an object. `A64Safe/TableTest.lean`: a table that is right, and planted ones with a wrong entry, a missing entry or an index that is not bounded.
- `orr` as an addition to a place in the own frame: compilers write it when the low bits of the place are 0 and the value fits below them. The rule needs both. The first follows from the frame, which starts at a multiple
  of 16, and from the scale of an index that is already there. The second is read off the value, or the model tests it: on the other way of the test it stops, and a proof has to show that no run goes there.
  `scripts/a64jump/{make,flow}.py` write `sw.c` and `flow.c` with their signatures: tables, tail calls, shared ends, loops with several entries and exits, recursion, and planted errors.
- `A64Run/{Plan,Print,Emit,Why}.lean`: finds heads and frame, prints the model, names the reason of a refusal; not trusted. `A64Run/Check.lean`: the command `lift_check`.
- `A64Stave/{Check,Sound,Statement,Join}.lean`: the checker of the IR and its theorem. `A64Stave/{Find,Print,Loose}.lean`: certificate and Stave text; not trusted. `A64Stave/Typed.lean`: the typed entry.
- `A64Stave/Test/`: functions from bytes to IR, and planted faults in words, heads, IR and model that must be refused.
- `A64Stave/chain.py` runs the steps. `safety.py`: the step `--safety` in blocks, its store and the summary. `outside.py`: the rows of functions with pointers or unknown callees. `objects.py`, `dwarf.py`, `reads.py`: functions, types and lines of the objects.
  `scripts/a64run/{blocks,debug,constants}.py` test these with made objects and stand-ins for the programs; they need neither Lean nor a compiler.
- `A64Safe/{Quest,Lin,Dom,Learn,Go,Run,Final}.lean`: the model with marks, the certificate checker and its proof. `A64Safe/{Find,Hunt,Reach}.lean`: search,
  `Reach` for the places that a call can reach; not trusted. `A64Safe/Trim.lean`: takes the facts out of a certificate that its proof does not need.

## `Ir.Eval`, `IrCode.Rules`, and `irlean`

- `Ir/Eval.lean`: fuel-indexed evaluator `Ir.eval` with soundness, completeness, and monotonicity theorems against `Ir.Runs`.
- `IrCode/Rules.lean`: compositional execution rules for memory equivalence, steps, calls, loops, and `Gives` specifications.
- `IrLeanMain.lean`: CLI executable `lake exe irlean` exporting standalone Lean packages from IR text (`scripts/irlean/check.sh` checks `tests/lean-package/StdNum.lean` and builds `tests/lean-package`).

## Proofs in a package of its own

- `IrCode/Scalar.lean`: values, ranges and rules for `u8` to `u64` and `i8` to `i64`, and the tactics `ir_scalar` and `ir_scalar_fits`.
- `IrCode/Link.lean`: a theorem about one module holds for another module that contains the same functions. `Embed.reach S roots` lists the functions
  the roots call, directly or not; `Embed.check S T em fs` compares those functions and nothing else of `S`, under the renaming `em` of functions, types,
  strings and statics, and refuses a list that leaves out a callee. `Embed.spec`, `Embed.gives` and `Embed.callee` move the theorem. Vector, float,
  indirect-call and system operations are refused. `tests/lean-package/PkgKitTest.lean` moves two theorems of `StaveProofs` into a package this way.
- `IrAudit/Axioms.lean`: the command `#stave_check_axioms`, which `Axioms.lean` here uses too.
- `iraudit axioms LIB...`: the three allowed axioms and no opaque definition. The exit status is 1 if it finds another.
- `iraudit links MODULE...`: which Lean function a theorem says a Stave function computes, one line `se-link` each.
- `iraudit claims MODULE...`: one line `pdd-claim` for each `Gives` or `Spec` a theorem states, `pdd-lift` for a theorem about lifted machine code, and
  `pdd-unread` for a theorem that mentions `Gives` or `Spec` in a form it cannot judge. The exit status is 0 whatever the verdicts are: read them.
  - A verdict other than `ok` names the first fault found: an axiom outside the three, an assumption about a run, assumptions that contradict each other,
    a claim for some or for fixed arguments only, a result about which nothing is said.
  - An assumption counts as one about a run if its definition reaches `Ir.step`, `A64.step` or `A64Run.step`, however many definitions lie between.
  - Definitions and structures of the audited package are unfolded before the search for a contradiction. The search is `contradiction`, `omega` and
    `simp_all`: it can miss one, so `ok` does not mean that the assumptions can be met.
  - Only an assumption of the form `x = constant` counts as fixing an argument.
- `scripts/fresh/audit_check.sh`: sound theorems that must pass and planted faults, each with the verdict it must get.

## `StaveExtracted`, `StaveSpecs`, and `StaveProofs`

- `StaveExtracted/StaveStdIr.lean`: 22 functions from `std` and `compiler/ir` generated by `ircode --module staveStdIr`.
- `StaveSpecs/{StdNumSpec,StdBytesSpec,IrTypesSpec,IrFormSpec}.lean` and `StaveProofs/{StdNumProof,StdBytesProof,IrTypesProof,IrFormProof}.lean`: 45 specification and `Gives` theorems checked by `Axioms`.
- `StaveSpecs/StdCmpSpec.lean`: algebra of `abs_diff`, the ASCII tests, clamping and window checks. `StaveProofs/StdCallProof.lean`: what a call of each of the 11 `std` functions does.
- `scripts/extracted/check.sh`: regenerates `StaveExtracted/StaveStdIr.lean` from a fixed-depth probe directory and fails on drift.
- `scripts/fresh/check.sh`: builds a new package that requires this one and has libraries `Extracted`, `Specs`, `Proofs` and `Axioms` of its own. No library here may take
  one of the first three names: Lake looks up a module by the first library of that name, in whatever package.
