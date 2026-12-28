# Loops and the call-site word (`loops`, `site`)

The rules of the phases `loops` and `site` of [opt-passes.md](opt-passes.md) section 12, which holds
their order, the growth budget, and what makes them deterministic. Limits in `code` are keys of
`contracts/tables/opt.toml`; plain numbers are part of the rule.

## 1. Words

- A **loop** is a natural loop of the reached blocks: an edge to a block that dominates its source is
  a **latch**, the block it goes to the **head**. A region with a second entry is no loop.
- The **preheader** is the one block outside that goes to the head, and it goes nowhere else. Every
  loop gets one before the phase reads it; `C*` takes back what stays empty.
- An **exit** is an edge from a block of the loop to one outside it.
- A value is **invariant** in a loop when no operand it rests on, through any number of removable
  instructions, is a param or the result of an instruction that stays in the loop.
- A loop is **closed** when no instruction outside reads a value made in it. A block outside whose
  immediate dominator is in the loop is a **door**. To close a loop, each outside use of such a value
  reads a param of the last door that dominates it; an edge into a door gives the value itself when it
  comes from the loop, else the param of the door its source lies behind. When more than 24 uses or 24
  params are needed, a door has more than 64 ways in, or it is more than 100 dominators away from the
  use, the loop is left as it is.

Loops keep their test at the top. The back end lays a loop out with its test at the bottom, and the
bounds audit reads the facts of a test from the block behind it.

## 2. Order

    fill ; C* ; unroll ; C* ; unswitch ; C* ; hoist

`C*` runs only when the step in front of it changed the body, and the loops are found anew after it.
Each step reads the loops once and collects its edits. `fill` is section 7. Unrolling and unswitching
go through the loops in the order of their heads, hoisting from the innermost loop out.

## 3. Unrolling

A loop goes when all of this holds:

- it has no loop inside, one latch, and a head that ends in a `cbr` with one target outside;
- the test compares a param of the head with an int constant;
- the param starts as an int constant, and its next value is `add`, `add.wrap`, `sub`, or `sub.wrap`
  of itself and an int constant;
- computed in the type of the param, the test first fails after `T` trips, `T` at most `unroll_trip`,
  and no step before that traps;
- `T` times the weight of the loop is at most `unroll_weight + 2 T`, and `T` copies fit the budget.

The loop becomes `T` copies in a row whose tests are gone, and the head once more with the values
after the last trip. Exits from the middle stay; then the loop is closed first. `T = 0` leaves the head
alone. A counter that wraps is counted as it wraps, and a loop whose test never fails within
`unroll_trip` trips stays.

## 4. Unswitching

A `cbr` inside a loop on an invariant value moves in front of it when the loop weighs at most
`unswitch`, fits the budget, and can be closed: the preheader tests the value and goes to the loop or
to a copy, and in each of them the block goes one way. The first such block in the loop is taken. A
loop inside or around a loop that was split is not split.

## 5. Hoisting

**Values.** A removable instruction whose operands are invariant moves to the preheader of the
outermost loop in which they are. Compares, addresses, extracts, and casts between ints stay unless
something that moves reads them: the machine folds them, or they cost a register for the whole loop.
Bit operations and wrapping sums move only while the loop holds at most 9 values besides its own
temporaries. `static_addr` counts as removable. A load never moves.

**Checks.** `add sub mul neg abs shl shr div rem` that trap and `check.bounds` move to the preheader when
they are invariant and run in the first trip before anything else could be seen. To show that, the
first trip is followed from the head: params hold the values of the entry edge, what then has constant
operands is computed, `x + 0` is `x`, and a branch is followed when its test is known, or when a block
that dominates the preheader is entered only behind a branch on the same compare or, for `0 < n` on
unsigned ints, on `i < n`. The walk passes removable instructions, loads, stores of the call-site word,
and checks that are known to hold or that move themselves. It ends at any other instruction, at a
branch it does not know, at a block with two ways in, and after 64 instructions. A loop gives at most
6 checks.

**The guard.** When the walk had to assume that the first test holds, or met a check in the head that
stays, the preheader gets a copy of the head for the first trip and goes to a new block in front of the
loop or to the exit; the checks move to that block. So a loop that makes no trip does nothing new, and a
check in the head still reports first. A guard needs a head with at most 6 instructions and 12 params
that ends in a `cbr` with one target outside, a budget for the copy, and a closed loop.

A check that moved reports what it reported before: it is the same instruction with the same row of the
site table, nothing with an effect ran before it in either place, and it runs if and only if the first
trip reached it.

## 6. The call-site word

`runtime.panic.set_user_site` writes one word of the thread's block; `runtime.panic.user_site` and the
runtime's own reports read it. The phase `site` moves and drops the writes; a report names the same
place as with `site=0`.

**What a call does.** From the whole module as `X` reads it, once: which fns may read the word their
caller left, which may write it, and after which fns it may still be read when they return. A fn
without a body, a call through a fn value, and an intrinsic that runs Stave code do all of it. A fn
whose address is taken, an exported fn, `main`, a known fn, and one that no fn calls return to a reader.
When the address of the word goes anywhere but into a load or a store, the phase is off.

**Events of a block**, in order: a store with a constant; any other store of the word; a load of it; a
call that may read, may write, or both. A plain trap is no reader: it reports its own row. Neither is a
signal handler: it reports the address of the fault.

1. Forward, one value per block: the constant the word holds on every way in. A load of a known word is
   the constant, and a store of the value the word holds already goes. When a load went, `C*` runs again.
2. Backward, two bits per block: some way on reads the word before it is written; every way does.
3. A store that no way reads goes. A store that every way reads stays where it is. A store that only
   some ways read waits. It goes on into a block when it waits, with one value, on every way into that
   block, none of them the back edge of a loop, and when every other block behind the same end that
   may read the word can take it too. It is written in front of the first reader or the first call that
   may write, at the start of a block from which every way reads it, or at the end of the last block it
   waits in.

A store never moves over a call that may write and never into a loop. On no way through the fn are there
more stores than before.

## 7. Fills

A loop that fills a slot goes when every element it writes is written again before anything reads it:
its head then branches to its exit. The loop has this form:

- a head with one param that starts at 0 and one instruction, `lt` of the param against a constant `n`,
  and one more block, which stores one value to element `i` of the slot, adds 1 to the param, and holds
  removable instructions besides;
- the slot is of an array type with at least `n` elements, `n` at most 4096, and has not escaped;
- nothing outside the loop reads the param or the test.

To show that the elements are written again, the code behind the exit is walked along the one way that
runs. Params and results hold their int where all operands are known ints; every other value is unknown.
The loop goes when the walk has met a store to each whole element below `n`. It stays when, before that,
the walk meets

- a load of an element not yet written, of the whole array, or at an index that is not known or not
  below the length, or any use of an address of the slot but a step to a part, a load, and the address
  of a store;
- a branch on an unknown value, a `switch`, a `return`, or the head of the loop itself;
- a call other than the store of the call-site word, a fence, or an intrinsic other than those that only
  give an address or a table;
- an instruction that may trap, unless the module has a `main` and the target is not `aarch64-none`, or
  its operands are known and it does not trap (O7);
- the end of its work: 32768 instructions for all loops of a body.

The facts are LC and O7 of [soundness.md](soundness.md) "Memory facts", use 2. Tests:
`compiler/opt/src/test_fill.stv` (the form of the loop, each reason to stay, a text per way an address
gets out of the slot) and `compiler/opt/src/test_w13_zero.stv`; `tests/conformance/run/release_fill_*.stv`,
programs that alias on purpose; `tests/mutants/fill.txt`, a list of faults put into the pass and into the
facts it reads, each caught by a unit test (`tools/ci-step/run.sh opt-mutants`).
