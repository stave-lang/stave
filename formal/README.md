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
| `Core` | the few types of `std` and `runtime` that own raw memory: lent slots, nodes of the ordered map, free lists, a heap, a value computed once; each with the wrong uses that break it |
| `A64` | pure Lean decoder, state, step semantics, and core theorems for the integer, branch, load/store, pair, atomic, barrier, hint, PAC/BTI, exception, and system-register subset of AArch64 (FP/NEON/SVE excluded); exe `a64test` |
| `Arm64` | full 246-constructor AArch64 ISA (including `SimdFp`), canonical encode/decode round-trip proofs, `EL0..EL3` / VMSAv8-64 MMU / TLB / GICv3 / SMMUv3 system architecture, and `A64Bridge` state/encoding/event and spot-step correspondence lemmas from `A64`; exe `arm64oracle` |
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
- An integer field behind a `&` parameter does not change during the call, no step makes a fn
  value of an unchecked copy, and an answer has its declared type. The machine has no step for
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
