# Contract: the phase `mem`

The memory phase of [opt-passes.md](opt-passes.md) section 12, on the merged and cleaned body of one
fn. It takes loads away: a private slot becomes values, a load whose bytes are known takes the known
value, a load moves to the edges or the preheader where that saves it, a load of a whole aggregate
that is only taken apart becomes loads of its parts. It never adds, moves, or delays a store. It
removes one only together with the slot it writes, when nothing reads that slot.

Switch `mem` of `contracts/tables/opt.toml`: 0 off, 1 on, 2 also uses O2 ("Level 2"). Code:
`compiler/opt/src/{summary,memfacts,reuse,slots,mem}.stv`.

## What it may assume

O1, O3, O5, and O6 of [borrow-model.md](borrow-model.md) "What a pass may assume", through the
lemmas of [soundness.md](soundness.md) "Memory facts", and that two different fields of one base do
not overlap. Not O7: a library whose panics return goes on after a trap and reads its buffers
([native-lib.md](native-lib.md) "Panics"). O2 only at level 2.

| rule below | facts |
|---|---|
| M1 private slots | O5 (LC) |
| M2 known loads, one base and two fields | addresses only |
| M2 behind a `&` param | O1 (LB) |
| M2 across a call that got a slot | O5 and the summary `keeps` |
| M2 across a call that got a `&` | O1 for the call of the callee |
| M2 between two threads | O6 (LR), O1, LC |
| M3 a load on an edge that runs anyway | none more than M2 |
| M3 a load in front of a loop, `present` | O3, or O5 for a slot |
| M4 one element of a loaded aggregate | as M2 |

## Protected params

Param `i` of `f` is protected when its type is `&T` (shared) or `&mut T` (exclusive), `f` has a
body, and none of these holds:

1. `f` is the target of a `fn.make` with an environment, or its path ends in a number (a closure
   body) and the param points at a tuple; and `i` is the last param: the environment is not
   protected (M23).
2. The path of `f` is `drop_glue`: the value ends during the call.
3. The type of param `i` is itself one of the type arguments of `f`: the source type is `T`, not a
   reference.
4. `f` belongs to `runtime.alloc`.

A param of a compiler-made fn is judged by the same rule: `dispatch` fns have the signature the
source gives them, a `test fn` and `main` have none, drop glue is rule 2.

## Summaries

Computed once from the module that expansion reads, before any body changes, as least fixpoints over
the direct calls, with a worklist. A call through a value, a fn without a body, and an intrinsic
other than `static_addr`, `thread_block`, `site_table`, `pc_table`, `stack_table` count as
everything.

- `keeps(g, j)`: param `j` may be stored, returned, given to unknown code, or given to a param that
  is kept. A param past the 64th and an argument whose param is no pointer are kept.
- `writes(g)`: a call of `g` may write memory other than the slots of `g` and of what `g` calls.
- `writes_site(g)`: it may write the call-site word (H3 of section 12).
- `fences(g)`: a call of `g` may run `compiler_fence`. A call through a value and a fn without a body
  are not counted.
- `shared(g, j)`, `exclusive(g, j)`: the protected params.

## Places

A place is a root and a path of steps.

- **Roots**: a `slot`; a protected param; a static (one per index); the thread block (one); every
  other pointer or slice value, one root per value.
- **Exact steps**: `addr.field` with a constant on a pointer to that record; `addr.elem` on a
  pointer to an array or on a slice value, with a constant (below the length of an array) or with a
  value; a `cast` between pointers to one type is no step. A `get` of a loaded aggregate names the
  part of the place it was loaded from.
- **Everything else ends the path**: `slice.make`, `slice.ptr`, `addr.elem` on a pointer to one
  element, `addr.enum_field`, a cast to another pointee. The place is then somewhere below the root,
  named by the address value; exact steps may follow and are exact among places below the same
  value. So `xs[2..6][1]` and `xs[3]` may be one place.
- **Escape.** A slot escapes when its address, or an address made from it, is an operand of anything
  but the address steps, pointer casts, compares, `check.bounds`, `slice.len`, a load or the address
  operand of a store, or an argument the callee does not keep. A cast to an integer, a block
  argument, `select`, `make`, and a stored address are escapes. The answer holds for the whole body.

Overlap within one root: one place with itself; a place with every place its path runs through and
every place below it; an element at a value index with all elements beside it; an ended path with
everything below the root but the places below the same address value. Two exact paths that part at
two different fields or two different constant indexes do not overlap. Between two roots:

| store through | may write places below |
|---|---|
| a slot that has not escaped | no other root |
| a slot that has escaped | roots that are other values |
| a protected param, a static | every root but slots; exact places behind a shared param are never written |
| any other value, the thread block | every root but slots without escape, with the same exception |

**No place** is made for a type of unknown size or of size 0, for a type that holds an `UnsafeCell`
at any depth, enum payloads included, and for anything below an `UnsafeCell` or below an ended path
that starts in such a type. Volatile and atomic accesses are intrinsics: they are never reused and
write every place that is not private. A body has at most 512 places, in the order of the text; a
later one is unknown: it is loaded each time and its stores still write what they may.

- **`fixed(x)`**: an exact place below a protected shared param. No instruction of the fn writes it.
  It allows two loads the program makes to give one value, never a load the program does not make.
- **`present(x)`**: a load the program does not make is allowed. Only fields and constant indexes
  below an array's length, from a protected param of thin type or from a slot without escape. A
  slice element, a value index, and an ended path are never present.

**What writes** a place, besides stores: a call when `writes(g)`, all places that are not private
and those below the slots among its arguments, but not the exact places below an argument for a
shared param; a call that only sets the call-site word, the places below the thread block, and in
fns of `runtime.*` all that are not private; `call.ind`, `mem.fence_stream`, any other intrinsic,
and an instruction without a result that this contract does not name, all that are not private;
`vec.store*`, `vec.scatter`, and `mem.store_stream`, everything below the root of their address.

Per place two sets of 512 bits are computed once: the places below it and the places a store to it
may write. One set per instruction is applied in each walk. No walk asks about a pair of an
instruction and a place.

## Rules

One walk finds, for each block, the places whose value is known at its entry; a second, backward,
those somebody still asks for. Block params go to the joins (iterated dominance frontiers of the
definitions) where a place is known, asked for, and has more than one definition. This is the
construction of Cytron et al., "Efficiently Computing Static Single Assignment Form and the Control
Dependence Graph", with the second walk as its liveness; a param whose arguments are all one value
is left to `C*`. Braun et al., "Simple and Efficient Construction of Static Single Assignment Form",
place the same params on reducible control flow without the walks, by a recursive lookup; the walks
stay, since M2 and M3 need the known places per block anyway. Blocks are taken in reverse postorder,
places in the order of the text.

**M1, M2. Known loads.** A place is known after a load of it and after a store to it, until an
instruction that may write it. A store of a `make` makes its fields known, a store of another value
to a private slot makes the fields known that the body loads one by one (as `get`s of the value). A
load of a known place is replaced by the value and goes. A load before any store stays as it is.

- A place gets a block param only when its type has a register class or at most 16 bytes. A larger
  one is forwarded along one path only.
- A pointer from which `addr.elem` steps on (a raw element pointer) gets no block param and is not
  taken from a store: the bounds audit accepts it as a loaded value only.

**M3. Loads on edges.** At a join where a place is known on some edges, the load moves to the end of
the other source blocks when each of them has one successor and either the load runs in the join
before any instruction that is not removable (so before any trap, call, or store other than the
call-site word), or the place is present. At the head of a loop with a preheader (`flow.ready` makes
the missing ones) a present place that the loop asks for is loaded in the preheader when it is known
at every back edge and its address is not made in the loop. The address is made again from its root,
from pointer types the module has; where one is missing, the load stays. A place that is not present
and does not run anyway is not moved.

**M4. Parts.** When every use of a loaded aggregate is a `get` that names a place, a `get` whose
aggregate is still what the memory holds becomes a load of the part. With a value index,
`check.bounds` against the array length stands before it, at the site of the `get`; a `get` with a
value index and without a site stays. A `get` of a value that came from a store or over an edge
stays too, unless the part is known. The whole load goes when no use is left.

**M5. Unread slots.** A slot that has not escaped and that no load, no vector access, no call, and
no compare names goes with its stores. A reached `compiler_fence`, or a call of a `g` with `fences(g)`,
reads every slot of the body: then none goes. It writes nothing, so what is known stays known.

**M6. Parts of loop values.** A `get` with a constant index whose result is an aggregate of more
than 16 bytes, of a param of a block other than `b0`, in a loop that does not hold that block, moves
to the end of the immediate dominator of the head of the outermost such loop. Equal ones become one.
At most 64 per body. (Such a result is a copy of its bytes; nothing else is moved out of loops
here.)

## Level 2

`mem = 2` adds O2: a store through an address that is not below an exclusive param, and a call that
does not get one, do not write the places behind it, as long as no address made from the param was
stored, returned, or given to a callee that keeps it. It is off: opt-passes.md A8 asks for a
measured gain first.

## Limits and cost

512 places; 64 lifted parts; four rounds of placing block params, after which no aggregate over 16
bytes crosses a block. The number of visits is counted (`Work.steps`); a unit test holds it below 60
per instruction on a body of 100,000 instructions.

## Not done

- Stores are not delayed to the exits of a loop: that needs O7.
- A store that is overwritten before it is read stays when its slot is read elsewhere. Only a loop that
  fills an array goes in that case: opt-loops.md section 7.
- Loads of an immutable static are reused only between writes: the IR does not say which static is
  mutable (checked-ir.md "Protection rows").
- Loads through a pointer that was itself loaded are reused only between writes.

## Tests

`compiler/opt/src/test_memfacts.stv`: a text per row D1 to D10 of soundness.md "Memory facts", per
exception of the protected params, per kind of cell, for elements and sub-slices.
`compiler/opt/src/test_mem.stv`: one or more per rule, the limits, the step count.
`tests/conformance/run/release_mem_*.stv`: programs that alias on purpose; each prints the same with
`STAVE_OPT_LIMITS=mem=0`, `mem=1`, and `mem=2`.
