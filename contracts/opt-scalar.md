# Contract: the scalar phase

The scalar phase of [opt-passes.md](opt-passes.md) section 12 (`compiler/opt/src/scalars.stv`,
`walk.stv`, `thread.stv`): what is known about a value because of the branch that leads to a block,
and jumps that skip a test whose answer the source of the jump fixes. Terms are those of
opt-passes.md section 0. An *int word* is a value of an int type, `bool`, or `char`.

**V1. Order.** The phase takes at most `TURNS` = 3 turns on a body. A turn is

    V2 ; V3 to V6 ; V7 ; C*

V3 to V6 run in the first turn and in a turn behind one in which they made a rule of `C*` applicable,
and only when two compares of the body read one pair of operands, two terminators test one value, an
`and`, `or`, `xor`, `not`, or `select` reads a value a terminator tests, or the body holds both a
`make` or `enum.make` and a `get`, `enum.tag`, or `enum.get` (filters of 512 bits answer: they may say
yes too often, never no wrongly). In another turn behind one with V7 only the last sentence of V5
applies, to every block in stored order. A turn in which V2, V4, V5, and V7 changed nothing and V6 made
no two operands of an instruction equal is the last, and its `C*` is left out. [N: a fixed sequential
procedure on one body.]

**V2. Two tests of one pair.** Block `H` ends `cbr c1 A(..) B(..)`. Block `Y` is `A` or `B`, not `b0`
or `H`, has one incoming edge, no params, and one live instruction, a compare `c2`; it ends
`cbr c2 ..`. One target of `Y` equals the other target of `H`, block and arguments: `X`; the
other target of `Y` is `Z`. `c1` is a compare among the last four instructions of `H`. Both compare
int words, at least one of them a value, and read the same two operands, in the same or in swapped
order. Of the three outcomes less, equal, greater let `R` be those in which `H` goes to `Y` and `Y`
to `Z`. When `R` is not empty, `H` takes `c2` and a new compare of `c1`'s operands that is true
exactly for `R`, and ends `cbr` on it with `Z` and `X`; `Y` is deleted. Every set of one or two
outcomes has such a compare: `lt eq le gt ne ge`. The rule repeats at `H`, at most 8 times. A float
compare is never touched: with a NaN none of the three outcomes holds.

**V3. The walk** visits the dominator tree from `b0`. At a block with one incoming edge from `cbr c`
it learns that `c` is true or false; of a true `and`, a false `or`, and a `not` it learns the operands, at
most 32 values per edge. A compare of two int words, at least one a value, whose truth is learned
leaves of its pair of operands the outcomes that fit; what several branches leave is the
intersection. At a block with one incoming edge that is a case of a `switch` it learns the value of
the scrutinee. What was learned at a block is forgotten when the walk leaves its subtree.

**V4. Decided compares.** A compare of int words whose pair, in either order, is left with outcomes that
all make it true becomes 1; that all make it false, 0. The pair of a value with itself has the outcome
equal alone, so its compare is decided without a branch. `lt` true decides `lt le ne` true and `eq gt
ge` false; `le` true decides `gt` false; and so on by the outcomes alone: no arithmetic, no constant
is compared with another. A pair left with no outcome decides nothing (the block never runs). The
operands are compared by identity, constants by value: two values that a branch found equal stay
two values (a pointer has provenance, opt-rules.txt; a float has two zeros).

**V5. Known conditions.** A `bool` known to be true or false is replaced by the constant where an `and`,
`or`, `xor`, `not`, or `select` reads it, where a `cbr` tests it, where a `ret` returns it, and where an
edge passes it. An `and` or `or` whose two operands V6 made one value is that value. A
`switch` on a value whose case is known tests the constant. `enum.tag` of an `enum.make` is its
variant, `enum.get` of an `enum.make` of the same variant its field, `get` with a constant index of a
`make` its element.

**V6. Repeated values.** An instruction whose key (op, type, operands: B4) an instruction that dominates it
has is deleted, its result replaced. The ops are those of B4 with every result type, and `get`,
`enum.tag`, `enum.get`, `cast`, `slice.make`, `check.bounds`. The first of the two computed the same or
trapped, so the second never traps. `addr.field` is not among them: the x86-64 back end folds a
field address into the access, and one address held in a register over blocks costs more than it saves
(measured: 0.5 % more code in the compiler).

**V7. Jump threading.** A *test* is a block other than `b0`, no loop head, with two or more incoming
edges, that ends `cbr` or `switch` on its own param or on the result of one of its instructions, has
at most 16 instructions that weigh (K1) at most `THREAD_WEIGHT`, all removable (K2) and none an
intrinsic. So it holds no check, no trap, no call, no load, and no store. A *passage* is such a block with
params and without instructions that ends `br`. For an edge `t` that reaches a test `T`, directly or
through at most 8 passages, the params stand for the arguments `t` passes (a condition its source
branches on, passed as an argument, stands for its value on `t`), and the instructions of `T` are
evaluated on them by V5 and C2. When the tested operand is then a constant, `t` goes to the target `U`
that constant selects:

- The instructions of `T` that the arguments of the edge `T -> U` read, or that blocks below `U` read, are
  copied into a new block on `t`; they are taken from the growth budget (H2), and an edge whose copy no
  longer fits stays.
- A param of `T` or a result of `T` that blocks below `U` read becomes a param of `U`; the edge
  `T -> U` gets a block of its own that passes it. `T` is not a test when a value of it is read in a
  block that a target with more than one incoming edge dominates or that no target dominates, or when
  such a value is a raw pointer or the result of `slice.make`, `slice.ptr`, `slice.len`, `addr.field`,
  `addr.elem`, or `addr.enum_field`: the bounds audit does not look for these behind a param.
- The new edge is looked at again, at most 8 times.

A body with an edge that closes a cycle and whose head does not dominate it is left alone. Tests are
read in reverse postorder, their edges in stored order. Afterwards a param-less block without live
instructions that ends `br` to a param-less block other than a loop head is skipped by the edges into it.

The bounds audit asks which facts hold at an access from the blocks that dominate it and, for a param, at
the end of every edge into its block. So the rule never gives a block a second way in when only the
condition of a branch before `T`, and no param of `T`, answers the test.

**V8. Work.** Each turn costs a bounded number of steps per instruction, operand row, and block: V7 stops
at 4 steps for each of them, with the edges threaded so far. `test_scalar.stv` counts the steps on a body of
100,000 instructions and on a `switch` of 4,000 cases behind 4,000 edges.
