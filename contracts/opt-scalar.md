# Contract: the scalar phase

The scalar phase of [opt-passes.md](opt-passes.md) section 12 (`compiler/opt/src/scalars.stv`,
`walk.stv`, `thread.stv`, `forms.stv`, `params.stv`): what is known about a value because of the branch that leads to a block,
and jumps that skip a test whose answer the source of the jump fixes. Terms are those of
opt-passes.md section 0. An *int word* is a value of an int type, `bool`, or `char`.

**V1. Order.** The phase takes at most `TURNS` = 3 turns on a body. A turn is

    V2 ; V3 to V6 ; V7 ; C*

V3 to V6 run in the first turn and in a turn behind one in which they made a rule of `C*` applicable.
Nothing else decides it: V6 can change any body, so a look at the body beforehand that can say yes by
accident would make the output depend on the numbers of values and constants, which H1 of
opt-passes.md forbids. In another turn behind one with V7 only the last sentence of V5
applies, to every block in stored order. A turn in which V2, V4, V5, and V7 changed nothing and V6 made
no two operands of an instruction equal is the last, and its `C*` is left out. The rules from V9 on
say themselves where they run; a turn in which one of them changed something is not the last. [N: a fixed sequential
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

**V7. Jump threading.** A *test* is a block other than `b0`, no loop head (but see below), with two or more incoming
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

*A loop head* is a test too when the state it reads is known on an edge that closes its cycle: a constant, or a
`select` between two constants that send the edge to different targets. One head a turn, the first in the order the
search meets the cycles, and none that is a target of its own test. Its values that blocks below a target read
become params of the target first, when its turn comes in reverse postorder; its edges are read last, after those of all
other tests, and each goes to one test only. An edge with such a `select` is split into a `cbr` on the condition of the
`select`. Then all edges that are answered go, or none does: the head stays when a copy does not fit the budget, or
when after the change an edge would close a cycle whose head does not dominate it. A head whose state only an edge from
outside answers stays: the first trip is not peeled.

*An earlier branch* answers a test as well, in a turn in which nothing else was threaded. The test is then the
`cbr` of a block as above, and its operand may also come from a block that dominates it. For an edge `t` the
branches are read whose target has only that one way in, from the source of `t` up through at most 8 dominators: a
branch on the operand itself, or on a compare of the same two integers, `bool`, or `char` values in either order
(what several of them leave is the intersection, V3 and V4). Such an answer is taken only when no target that has
the edge `T -> U` as its one way in gets, or keeps, two; if one would, the test stays as it is.

The bounds audit asks which facts hold at an access from the blocks that dominate it and, for a param, at
the end of every edge into its block. So the rule never gives a block a second way in when only the
condition of a branch before `T`, and no param of `T`, answers the test: the one new way in comes through the branch
that gave the answer, and it holds every fact that held before.

**V8. Work.** Each turn costs a bounded number of steps per live instruction, operand row, and block:
dead rows are stripped from test blocks before their incoming edges are walked, and V7 stops at 4 steps
for each live item plus the edges threaded so far. `test_scalar.stv` counts the steps on a body of
100,000 instructions and on a `switch` of 4,000 cases behind 4,000 edges.

**V9. Word forms.** In every turn, behind V2 and before the rules V3 to V7 of the turn, one pass over the
instructions in stored order applies the rules below. A *reader* of a value is an operand row of a live
instruction, a terminator, or an edge.

- *Inverted compare.* `select t c 0 1` with `t` an int type and `c` the result of a compare of two int
  words that has no other reader: the compare is inverted where it stands and the `select` becomes
  `cast t c`. A float compare is never inverted: with a NaN it and its inverse are both false.

- *Amounts.* `shl` or `shr` whose amount is, through at most 4 casts between int types, an `and` with a
  constant below the width of the result type becomes `shl.wrap` or `shr.wrap`: the check cannot fail.
  The amount of a `shl.wrap`, `shr.wrap`, `rotl`, or `rotr` loses an `and` with a constant whose low bits,
  as many as an amount has, are all ones, also below casts that have no other reader: these ops take the
  amount modulo the width.

- *Bits a mask removes.* For `and x k` with a constant `k`, and for `cast.wrap` to a narrower type, the
  bits of `x` that the result does not have are not needed. Below `x`, through `and`, `or`, `xor`, shifts
  by a constant below the width (`shr` of an unsigned type only), and widening casts of an unsigned type
  (what lies below a value with several readers is not touched), an operand of an `or` or `xor` whose needed bits are all known to be zero goes,
  and so does an `and` with a constant that has all needed bits the other operand may have. When all bits
  that `k` lacks are known to be zero in `x`, the `and` goes itself. Bits known to be zero come from
  constants, `and`, `or`, `xor`, shifts, and widening casts, at most 4 deep; at most 16 operands are looked
  at per mask. A shift that goes has a constant amount below its width, so it cannot trap.

- *Rotation.* `or` or `xor` of an unsigned type, one operand `x` shifted left by a constant `l`, the other
  the same `x` shifted right by a constant `r`, `l` and `r` above 0 and `l + r` the width: it becomes
  `rotr x r`. A signed right shift copies the sign, so a signed type is left alone.

- *Top bit of lanes.* `mask.select` on a compare of int lanes with a splat that reads the top bit alone
  (`vec.ge` with the top bit of an unsigned lane or `vec.lt` with 0 of a signed one, or the other half
  with the choices swapped), where the choices are a splat of the top bit and a splat of 0, becomes
  `vec.and` of the lanes with the first splat.

- *Ends of a type.* An ordered compare of an int word with the least or the greatest value of its type
  that holds for every value, or for none, becomes 1 or 0.

Then, in reverse stored order, an instruction that nothing reads goes when it is removable (K2) or is a
shift by a constant below its width. [N: one pass; every rule looks at a bounded number of operands.]

**V10. A compare of a param of constants.** Behind V2. The one reader of a param `p` of a block other than
`b0` is a compare with an int constant, and every edge into the block passes for `p` an int constant or a
`select c k1 k2` of two int constants that has no other reader. Then `p` becomes a param of the compare's
result type and takes the place of its result. An edge that passed a constant passes the answer for it;
one that passed a `select` passes the answer when both choices have the same, else `c`, else the inverted
`c` (as in V9), else the `select` of the two answers. [N: one pass over the instructions; it removes a
compare.]
