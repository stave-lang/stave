# Contract: the release passes (level `checked` -> level `opt`)

The release passes turn the canonical `checked` module of a `release` build into the module of
level `opt` ([checked-ir.md](checked-ir.md) "Levels and forms"). This file is their whole
specification: two implementations that follow it print byte-equal `opt` text from the same input.
The full pipeline (`stave ir opt`, [cli.md](cli.md)) transforms level `checked` to level `opt`; `--passes=base` runs rule P3 only.

Every number below that is not a rule of the IR comes from the table
`contracts/tables/opt.toml` ("Constants"), the inlined known items from the `inline` column
of `contracts/tables/known.toml`; `tools/gen-tables` generates both into `compiler/ir/src/generated/`.

## 0. Terms and kinds

- **Module, body, block, instruction, operand, value, terminator, target, site**: as in
  checked-ir.md. A *target* is `b<N>(<args>)` in a terminator; an *edge* into block X is one target
  naming X, counted with multiplicity (`cbr c X() X()` is two edges into X; a `switch` case and its
  default to one block are two).
- **Print order** of a body: blocks in stored order, a block's instructions in order, then its
  terminator. *Input numbering* of a phase: the canonical numbering (checked-ir.md "Canonical
  module") of the module the phase reads: `b<N>`, and `<k>` = the 0-based index of an instruction
  in its block.
- **Same operand**: the same value; or two constants of the same kind with the same bits
  (checked-ir.md "Canonical module"); or the same `s<S>`; or the same `@<inst>`; or the same
  `t<T>`.
- **Int constant**: an operand that is a decimal int constant. Its value is a mathematical
  integer (the operand position gives its type; `bool` is 0 or 1, `char` its code point).
- **Weight**: `w(i)` of an instruction is the `weight` of its op's row in the table; `w(t)` of a
  terminator is its `[term]` weight. The weight of a body is the sum over its instructions and
  terminators.
- **Reachable**: from `b0` over edges.

Every rule below is one of three deterministic kinds, named after the rule:

- **[N]** the normal form of a terminating, confluent rewrite system (a pointwise definition is
  the case where no rewrite enables another);
- **[F]** the least fixpoint of a monotone function on a finite lattice whose join is
  associative, commutative, and idempotent;
- **[A]** a minimum, or a prefix of a sorted list, under a total order.

The result of each is a function of its input alone. Rules apply to fns independently except
where a rule reads another fn's result (only the decision and the expansion, rules D5 and X1,
which read callees at lower levels), so neither evaluation order nor a thread schedule that keeps
the level order can change the output.

## 1. Pipeline

**P1.** `opt(M) = canon(B(R^n(M)))`: `n = ROUNDS` rounds `R(M') = canon(C*(X(D(M'))))`, then
the base passes on the canonical result. `M` is the loaded `checked` module of a `release` file,
canonical. `D` decides (section 3), `X` expands (section 4), `C*` cleans up (section 5), `B` is
the base passes (section 6), `canon` is checked-ir.md "Canonical module". In the last round `C*`
also runs the phases on the merged body and, on every target, writes the call-site stores
(section 12); a round before the last does neither, and there an accepted row of the call-site store stays a call (H3).
Each phase reads only the module the previous one wrote. With `n` rounds, `--dump-phase=inline` and
`--dump-phase=clean` print the canonical module after `X` and after `C*` of round `n`, `--dump-phase=inlineR` and
`--dump-phase=cleanR` those of round `R`, `1 <= R <= n`; H7 has the texts between them. [N: a
composition of functions.]

A second round decides on cleaned bodies. It takes a callee that `C*` of the first round made small, and it sees the loop
a copy was put into: a call that stands in no loop of its own fn, but whose fn was copied into a loop, is a row in that loop.

**P2.** Every phase keeps every fn, its instance id, header, and `claim` lines, and the site,
string, static, `main`, and `cell` lines and the stack section. Only bodies change, and with them
the type table and decls that `canon` derives from the bodies.

**P3.** With `--passes=base` the pipeline is `canon(B(M))`.

**P4.** After each phase, and always on the output, the module satisfies the IR verifier and the
invariants of section 7. A violation is a compiler bug. `stave ir opt` checks it on the module it
prints (the output, or the module of `--dump-phase`) and, with `--verify-phases`, on the canonical
module after every phase of every round (cli.md). It also runs the bounds audit on the output it
prints: a fn the audit refuses is exit 3. A `switch` whose scrutinee is an int
constant is legal at level `opt` (checked-ir.md "Loading" step 3): X writes one when it
substitutes a constant argument for a param a callee switches on, and C1 when it substitutes a
constant for a param. C3 of the same clean-up round turns every such `switch` into a `br`, and
nothing after C3 (C4-C6, `B`, `canon`) puts a constant into a scrutinee, so the module after `C*`
and the output never hold one; only the module after `X` (`--dump-phase=inline`) may. An array
index of `get` or `set` that is an int constant at or past the length is legal at level `opt`
too: X, C1, and C2 write one when they substitute a constant for an index value. No pass removes
or rewrites it: it traps `Bounds` where it stands when it runs (K2: it is not removable), so any
phase module and the output may hold one.

## 2. Constants

**K1.** The table `contracts/tables/opt.toml`, and one column of `known.toml`:

| Name | Table key | Value | Meaning |
|---|---|---|---|
| `T` | `limits.threshold` | 32 | largest closed size `S` of an inlined callee |
| `LOOP_SCALE` | `limits.loop_scale` | 2 | a row whose block is in a loop (F10) takes `S(g) <= T_LOOP = T * LOOP_SCALE` |
| `CAP` | `limits.cap` | 2000 | the closed size up to which a caller still grows |
| `W_CALL` | `limits.call_saved` | 3 | the weight an inlined call removes |
| `SLOT_CALLEE` | `limits.slot_callee` | 64 | largest closed slot bytes `SB` of an inlined callee |
| `SLOT_CALLER` | `limits.slot_caller` | 1024 | most slot bytes one caller gains in a round |
| `ROUNDS` | `limits.rounds` | 2 | rounds of rule P1 (`stave ir opt --limit NAME=N` overrides a limit for one run) |
| `IF_ARM` | `limits.if_arm` | 3 | the most weight of moved instructions of an arm that accumulates (C3b) |
| `IF_PLAIN` | `limits.if_plain` | 0 | the most weight of moved instructions of an arm that does not (C3b) |
| `IF_SELECT` | `limits.if_select` | 1 | the most plain selects of one if-conversion (C3b) |
| `CHEAP` | `limits.cheap` | 3 | a candidate with `SB(g) = 0` and `S(g) <= W_CALL + CHEAP` is accepted whatever the budget (D4) |
| `w(term)` | `term.*` | `cbr` 1, `switch` 2, `br` `ret` `unreachable` 0 | terminator weights |
| `w(op)`, `removable`, `fold` | `[[op]]` | per op | instruction weight; rules C2, C6, B5 |
| `mem` | `limits.mem` | 1 | the memory phase runs (section 12); 2: stores may also pass a `&mut` param |
| `scalar` | `limits.scalar` | 1 | the scalar phase runs |
| `loops` | `limits.loops` | 1 | the loop phase runs |
| `site` | `limits.site` | 1 | the call-site phase runs |
| `late` | `limits.late` | 1 | the late step runs |
| `strict` | `limits.strict` | 0 | 1: a fn the bounds audit refuses is an error (section 12, H5) |
| `UNROLL_TRIP` | `limits.unroll_trip` | 8 | the most trips of a loop that is unrolled whole |
| `UNROLL_WEIGHT` | `limits.unroll_weight` | 64 | the most weight of all its copies |
| `UNSWITCH` | `limits.unswitch` | 40 | the most weight of a loop copied for an invariant test |
| `THREAD_WEIGHT` | `limits.thread_weight` | 6 | the most weight of a block copied to thread a jump through it |
| `SLOT_DISCOUNT` | `limits.slot_discount` | 0 | what an argument that is the address of a slot takes off `S(g)` in the size test (F12) |
| `CONST_DISCOUNT` | `limits.const_discount` | 2 | what a constant argument takes off `S(g)` in the size test (F12) |
| inlined known items | `inline` column of `known.toml` | `AtomicLockWord`, `AtomicUnlockWord` (`runtime.atomic.lock_word`, `unlock_word`) | rule F8 |

Op weights: `slot` 0; `call`, `call.ind` 3; `intrinsic.*` 2; every other op 1. The weights,
`T`, `LOOP_SCALE`, `CAP`, `CHEAP`, and the slot limits are tunable data: changing them changes no
rule, within K3. With the table's `W_CALL` = 3, `W_CALL + CHEAP` = 6 is the weight of a getter
that builds a slice from two fields of its param (two `addr.field`, two `load`, a pointer `cast`,
`slice.make`), so such a getter is cheap in every caller. `T_LOOP` (saturating product) is never
below `T`, and `T = 0` inlines nothing in a loop either.

`DEPTH` = 8 is not a table key: the post-opt bounds audit (cli.md) keys a reloaded address by its
root and the constant `addr.field` steps up to it, at most `DEPTH - 1` = 7 of them; an address
with more has no reload.

A limit override `NAME=N` (`stave ir opt --limit`, a golden's `limits` file, `STAVE_OPT_LIMITS`)
names a key of `[limits]` other than `if_arm`, `if_plain`, `if_select`, and `cheap`, which only the
table sets, and gives a decimal integer `N` without sign. The ranges: `threshold`, `cap`,
`slot_callee`, `slot_caller`, `unroll_trip`, `unroll_weight`, `unswitch`, `thread_weight`,
`slot_discount`, `const_discount` `N >= 0`; `call_saved` `0 <= N <= w(call)` (K3); `loop_scale`,
`rounds` `N >= 1`; `mem` `0 <= N <= 2`; `scalar`, `loops`, `site`, `late`, `strict` 0 or 1. An
unknown `NAME` or an `N` outside its range is an error, never replaced by the table's value.

The environment variable `STAVE_OPT_LIMITS` holds overrides for one run of the compiler, separated
by commas without spaces: `STAVE_OPT_LIMITS=mem=0,loops=0,strict=1`. `stave build`, `stave test`,
and `stave ir build` read it where they optimize; an empty value is no override, a wrong one is a
usage error (exit 2). It is a tool for work on the optimizer, not a build option of a package. A
cache of build results takes its value into the key.

**K2.** An op row's `removable`: `yes`; `no`; `float` (yes iff the result type is a float type);
`const-index` (yes iff operand 1 is an int constant that fixes the element: any field index of a
tuple or ADT, an array index below the length; an array index constant at or past it traps, P4);
`lanes` (yes iff the `vec.*` or `mask.*`
op is not marked † in checked-ir.md "Vector and mask ops" and is none of the memory ops
`vec.load`, `vec.store`, `vec.load_aligned`, `vec.store_aligned`, `vec.store_stream`,
`vec.load_masked`, `vec.store_masked`, `vec.gather`, `vec.scatter`). A row whose name ends in `*`
covers every op name with that prefix that no other row names; of two `*` rows whose prefixes
an op name has, the longer covers it. Every op has exactly one row.

**K3.** The table satisfies `W_CALL <= w(call)` and `w(br) = w(ret)`. `tools/gen-tables` refuses
a table that does not, and `stave ir opt --limit` refuses an override that does not. The first
keeps every `S` non-negative (D1); the second keeps `S` exact (D1), since X turns each copied
`ret` into a `br`.

## 3. Decision `D`

Input: the canonical module `M'` of the round. All facts are tables over `M'` in its input
numbering.

**F1. Site table.** One row `(f, b, k, g)` per instruction `call` of fn `f` in block `b` at
index `k` whose operand 0 is `@g`. `call.ind` is never a site. [N: a filter.]

**F2. `size0(f)`**: the weight of `f`'s body. [N: a sum; addition is associative and
commutative.]

**F3. `slot0(f)`**: the sum, over `f`'s `slot` instructions, of the layout size on the header's
target of the slot's pointee type (`slot t<ref mut T>`: the size of T). [N: a sum.]

**F4. `ret(f, b)`**: block `b` of `f` reaches, in zero or more edges, a block that ends in `ret`.
[F: backward reachability over the edges; the lattice is the set of blocks, the join is union.]

**F5. Graph `G`**: an edge `f -> g` per distinct pair of a site row. [N: a set.]

**F6. `cyc(g)`**: the strongly connected component of `g` in `G` has two or more fns, or `g -> g`
is an edge. [N: a property of `G`, not of the algorithm that finds the components.]

**F7. `level(f)`**: on the condensation of `G` (one node per component), 0 when `f`'s component
has no edge to another component, else 1 + the largest level of a component that `f`'s component
has an edge to; all members of a component have its level. Fns without a body have level 0. [F:
longest path in a finite DAG, a least fixpoint of `level(c) = max(0, 1 + level(c'))` over the
edges, join = max.]

**F8. Callee tests**, each a predicate of `g` alone, in this order (the verdict names in bold):

1. **`nobody`**: `g` has no body.
2. **`noret`**: no block of `g` ends in `ret`, or `g` has the `unbuilt` mark.
3. **`cyclic`**: `cyc(g)`.
4. **`symbol`**: `g` has a `symbol`.
5. **`known`**: `g` has the `known` mark and its known item is not marked `inline` (K1; an
   item with an ABI signature, or a panic report entry, is never marked). The call-site store
   `SetUserSite` is exempt from this test: H3 of section 12 says what becomes of its rows.
6. **`indirect`**: `g`'s body holds a `call.ind` whose operand 0 is a value.
7. **`gpu`**: `g`'s body holds an `intrinsic.<name>` whose row has arch `ptx`. No body holds one
   today (the verifier refuses such a name on a CPU target); the test becomes reachable when a
   PTX target reaches the IR.

A callee with the `altstack` mark needs no test of its own: the verifier allows the mark only on
a panic report entry, which is never marked `inline`, so it fails `noret` or `known`.
[N: pointwise.]

**F9. Caller tests** of a row `(f, b, k, g)`, in this order:

- **`altstack`** (between `cyclic` and `symbol` of F8): `f` has the `altstack` mark: its frame
  must stay on the report stack.
- **`features`**: the features of `g`'s `needs` are not all in the closure, under the
  implications of simd-ops.md "Features", of the target baseline of the header and `f`'s
  `needs`.
- **`cold`**: not `ret(f, b)`.

[N: pointwise.]

**F10. `loop(f, b)`**: block `b` of `f` has loop depth (B7) at least 1. Only rows whose callee
has `T < S(g, r) <= T_LOOP` (F12), and the rows of D2 in a round after the first, read it. [F: as B7.]

**F11. `kept(g)`, `RS(g, i)`, `writes(g)`**: for a fn `g` with `S(g) <= T_LOOP`, or `S(g) <= T_LOOP + T`
where F12 can take something off, whether every
access of its body keeps a guard under the post-opt bounds audit (cli.md) when the body is read
as a copy in a caller, its rows `A(g)` expanded (D4). Each param stands for an argument, so no
field of a `&` param is one value (fact O1 of borrow-model.md holds only while `g`'s own call
runs). A call of a row in `A(g)` whose callee is a getter on a plain address is the load the
getter's body makes; a call of any other row stays a call. A call of a row in `A(g)` whose callee
`h` has `writes(h)` false writes nothing; any other call may write. `writes(g)`: some op of `g`'s
body may write memory, under that rule for its calls; a fn without F11 counts as writing.
`RS(g, i)` is the most field steps of the address of a load that a guard of `F(g)` reads as a
reload, rooted at param `i` of `g`'s entry block: in `g`'s body, or through an accepted row's
argument rooted at param `i` (D4). The audit decides all three, on the body of `M'` and the
verdicts of `g`'s rows. [F: one audit of the body per fn, in level order, after D4 of `g`.]

**F12. `R(r)`**: what the arguments of row `r` say a copy would lose: `CONST_DISCOUNT` for each argument
that is a constant, and `SLOT_DISCOUNT` for each that the bounds audit roots at a `slot`, in sum at most
`T`. It is 0 on a target or in a mode where the phases of section 12 do not run: a constant argument
pays when they take apart what it decides. `S(g, r) = max(S(g) - R(r), 0)`. Only the size test of D2
and D6 reads it: order, budget, and the closed sizes of callers use `S(g)`. [N: a sum over one row.]

**D1. Closed size and slots.** For a fn `f` with a body, with `A(f)` its accepted rows (D4):

    S(f)  = size0(f) + sum over (f, b, k, g) in A(f) of (S(g) - W_CALL)
    SB(f) = slot0(f) + sum over (f, b, k, g) in A(f) of SB(g)

`SB(f)` is the slot bytes of the expanded body `F(f)` of rule X1. `S(f)` is its weight when
`W_CALL` equals `w(call)` (with K3's `w(br) = w(ret)`); under K3 it is never negative. Both are
defined by recursion on `level`: an accepted callee lies in a lower level (D5). [N: sums over a
well-founded recursion.]

**D2. Candidates** of `f`: its rows `r` that pass F8 and F9 and whose callee has `S(g, r) <= T`, or
`S(g, r) <= T_LOOP` with `loop(f, b)`, and `SB(g) <= SLOT_CALLEE`, and that pass `audit`: `kept(g)`,
and for every param `i` with `RS(g, i)` the row's argument `a_i` is rooted, as the audit roots a
reload address, at a `slot`, a cast of one, or a shared `&` param of `f` whose pointee is not an
`UnsafeCell` (never a `&mut` param), in `s` field steps with `RS(g, i) + s <= DEPTH - 1`. A call in a loop runs once per iteration, and the registers it
clobbers hold no value live across it. A copy of a callee that fails `audit` would leave an access
the audit refuses: its call stays. In a round after the first (the module has level `opt`) a callee whose own body has a
loop is a candidate only with `loop(f, b)`: its loop costs more than one call, and a caller that takes it has fewer
registers for it.

**D3. Order.** Candidates sort by the key `(S(g), b, k)` ascending. The key is total: `(b, k)`
names one instruction of `f`. [A.]

**D4. Budget cut.** A candidate is *cheap* when `SB(g) = 0` and `S(g) <= W_CALL + CHEAP`: it is
accepted, and counts in no sum below. A call costs about `W_CALL` whatever the caller's size, so
a cheap copy adds at most `CHEAP` to it. For the j-th of the other candidates in that order let
`a_j = max(S(g_j) - W_CALL, 0)` and `z_j = SB(g_j)`. Candidate j is accepted iff `a_1 + .. + a_j
<= max(CAP - size0(f), 0)` and `z_1 + .. + z_j <= SLOT_CALLER`. Both sums grow with j, so the
accepted ones are a prefix of that list: every candidate after the first one not accepted is not
accepted, whatever its own `a_j` and `z_j`. [A: the cheap ones and a prefix of a sorted list.]

**D5. Schedule.** Fns decide by level, ascending; all fns of one level may decide at once. A
callee that passes F8 is not `cyclic`, so it lies in another component and, `G` having an edge
to it, in a lower level: its `S` and `SB` are final before any reader needs them. Members of a
cyclic component decide like other callers; their callees inside the component fail
`cyclic`. [F over levels; within a level, A per fn.]

**D6. Verdict** of a row: the name of the first test it fails, in the order `nobody`, `noret`,
`cyclic`, `altstack` (caller), `symbol`, `known`, `indirect`, `gpu`, `features`, `cold`, then
**`size`** (`S(g, r) > T`, unless `S(g, r) <= T_LOOP` and `loop(f, b)`, or the last rule of D2), **`slots`**
(`SB(g) > SLOT_CALLEE`), **`audit`** (D2), **`budget`** (a candidate D4 does not accept); else
**`inline`**, or **`site`** when the callee is the call-site store and H3 keeps its call. [N: the
first failing test of a fixed list.]

**D7. Decisions read the input only.** No fact is read from an expanded or cleaned body: `S` is
arithmetic on the tables of `M'`.

## 4. Expansion `X`

**X1. Expanded bodies.** `F(f)` is `f`'s body with every accepted row of `f` expanded by X2-X7,
each callee copied from `F(g)` (the callee expanded, not cleaned up). An accepted row with the
verdict `site` is not expanded here: its call is copied like any other instruction (H3). Fns by level, ascending;
fns of one level are independent. [N: each `F(f)` is a function of `f` and of `F(g)` for its
accepted callees.]

**X2. One site.** For an accepted row whose instruction is `[%r = ]call t @g a1..an[ !s]` at index
`k` of block `B` of `f`, with `F(g)` = blocks `c0..cm`, `c0`'s params `p1..pn`, `c0`'s leading
`slot` instructions `q1..qj`, the substitution `σ` maps `pi -> ai` (an argument is any operand:
value, constant, `s<S>`, `@<inst>`), every other value of `F(g)` (the slots included) to a fresh
value of `f` of the same type, and every block `ci` (i >= 1) to a fresh block. `c0` is never a
target, so each param has one binding.

**X3. Head.** `B` keeps its label and params. Its instructions are those before index `k`, then
`c0`'s instructions after its slots, under `σ`; its terminator is `c0`'s under `σ`.

**X4. Callee blocks.** `c1..cm` under `σ`, in `F(g)`'s stored order, directly after the head.

**X5. Continuation `K`.** A new block directly after them. Its params are `(%r: t)` when the call
has a result, else none; its instructions are those of `B` after index `k`; its terminator is
`B`'s. In the copied blocks (the head included) `ret v` becomes `br K(σ(v))`, `ret` becomes
`br K()`. `%r` keeps its identity as `K`'s param, so no use of it changes.

**X6. Several rows of one block** are expanded left to right: the continuation of one is the
block the next is split from. The call's own `!s` is deleted with the call. Every copied instruction
keeps its `!<row>`; types, strings, sites, statics, intrinsic names, and fns are module-wide and
copied by id; constants are copied by kind and bits into `f`'s pool (`canon` merges equal ones).

**X7. Slots.** `σ(q1)..σ(qj)` of all accepted rows of `f` go to `f`'s `b0` directly after `f`'s
own leading slots: rows in `(b, k)` order of the input, each callee's slots in their order in
`F(g)`. So the slots of `F(f)` are again a prefix of `b0`, as X2 assumes for `F(g)`.

X2-X7 fix every block's place and every instruction's place; the numbering of `F(f)` is then
`canon`'s.

## 5. Clean-up `C*`

`C*` runs on every body, whether or not it received inlined code. Each phase is a function of one
body; fns are independent. Every block of the body is reachable at the start of a round (X keeps
reachability, C4 restores it).

**C0. Rounds.** One clean-up round is C1, C1b, C2, C3, C3b, C4, C5, C6 in this order, each run to
its own normal form or fixpoint, C3b once. Rounds repeat until a round changes nothing. Every
change lowers, in lexicographic order, `(cbr and switch terminators, edges + blocks + instructions
+ block params, selects, cbr terminators whose condition is a not's result, C2 candidates)` and
none raises it, so the loop ends: C3b removes a `cbr` and adds no terminator. The C2 candidates
are the `mul mul.wrap mul.sat` with an int constant operand, the `vec.mul.wrap`, and the
`vec.sub.wrap vec.sub.sat` of one operand twice; each form C2 makes in place removes one, and a
change that makes one lowers an earlier component (C3b moves an arm's op). [N: iterating a
function to its fixpoint is a function.]

**C1. Single-edge params.** Every block other than `b0` with exactly one incoming edge loses its
params: each is replaced everywhere by that edge's argument at its position, and the edge's
arguments are dropped. All such blocks at once; when an argument is itself a replaced param, the
replacement is followed to its end (no chain is a cycle: a cycle of single-edge blocks is not
reachable). [N: one simultaneous substitution.]

**C1b. Params with one argument.** Then, until no param qualifies: a param `p` of a block `X`
other than `b0` with two or more incoming edges, whose arguments at `p`'s position on all of them
(followed through the replacements so far), those that are `p` itself left out, are one operand
`a`, is replaced everywhere by `a`, and deleted with the argument at its position on every edge
into `X`; the other params keep their order. `a` dominates `X`: every edge into `X` from a block
that `X` does not dominate passes `a`, and an edge from a block that `X` dominates passes `a` or
`p`, so every path from `b0` to `X` passes `a`'s definition, and `p` is `a` on every execution.
In the loop `b1(%1: t0, %2: t0)` entered by `br b1(0, 5)` and continued by `br b1(%7, %2)`, `%2`
is replaced by 5 and `b1` keeps `(%1: t0)`; C2 then folds `add.wrap t0 %2 8993` and the compare
that reads it, and C3, C4 delete the loop body when the compare was its test (section 10.12).
[N: replacing a param only makes two operands one, so a param that qualifies keeps qualifying
until it is replaced, and the set of replaced params and their operands is the same in every
order.]

**C2. Constant folding.** An instruction whose op's `fold` is `int`, whose operands are all int
constants, and whose result below is defined, is deleted, and every use of its result reads the
result constant. A `select` (`fold` `cond`) whose operand 0 is an int constant is deleted, and its
result is replaced by operand 1 when the constant is 1, by operand 2 when it is 0. A `get` whose
operand 0 is the result of a `make` and whose index is an int constant `k` below the `make`'s
operand count is deleted, and its result is replaced by operand `k` of the `make` (an array `make`
has one operand per element, so `k` is in range and nothing traps). Repeat until no
instruction qualifies. Results, with `x`, `y` the operand values and the result type R (an int
type, `bool`, or `char`; `bits` is R's width, 64 for `int s|u size` on every current target):

- `add sub mul`: `x + y`, `x - y`, `x * y`; undefined (stays) when outside R's range.
- `div rem`: truncating quotient and remainder (the remainder has the sign of `x`); undefined
  when `y = 0`, or when R is signed, `x` is R's minimum, and `y = -1`.
- `neg`: `-x`; undefined when outside R's range.
- `add.wrap sub.wrap mul.wrap`: the exact result reduced into R's range modulo 2^bits.
  `add.sat sub.sat mul.sat`: the exact result clamped to R's range.
- `shl shr`: undefined when `y < 0` or `y >= bits`; `shl` is `x * 2^y` reduced modulo 2^bits into
  R's range; `shr` is `floor(x / 2^y)`.
  `shl.wrap` / `shr.wrap`: `shl` / `shr` by `y mod bits` (the amount's two's-complement bits masked by `bits - 1`).
- `and or xor not`: on `bool` the logical operation; on ints the bitwise operation on the
  two's-complement `bits`-wide representations, read back in R.
- `popcount clz ctz`: the count over the `bits`-wide representation of `x` (`clz` and `ctz` of 0
  are `bits`).
- `rotl rotr`: the `bits`-wide representation of `x` rotated by `y mod bits` (the amount's
  two's-complement bits masked by `bits - 1`), read back in R. `bswap reverse_bits`: its bytes
  (`bits` 8: `x`) or its bits in reverse order, read back in R.
- `eq ne lt le gt ge`: the comparison of the two mathematical values; the result is 1 or 0. Two
  int constants compare as integers: no position gives them a type, and none is needed.
- `cast` with R an int type, `bool`, or `char`: `x`. `cast.wrap`, `cast.sat` with R an int type: `x`
  reduced modulo 2^bits into R's range; `x` clamped to R's range. Other casts (and these with
  another R) do not fold. The int constant `x` of a cast is its mathematical value (no position
  gives it a type); the verifier admits one only in -2^63 ..= 2^64 - 1, and for `cast` only one
  that R holds.

This is checked-ir.md "Ops" applied to constants; `compiler/ir/src/arith.stv` computes the same.

*Floats.* An instruction whose op's `fold` is `num` also folds when its operands are `f32` or
`f64` constants (by their IEEE bits) as below, and every use of its result reads the result
constant. Each result is the IEEE one, rounded to nearest even in the operands' format (an `f32`
op is computed in `f32`, never in `f64` and then narrowed), and is never folded when it is a NaN:
the NaN bits a target makes are not fixed (checked-ir.md "Ops"), so a NaN stays an instruction.

- `add sub mul div` of two constants of the result's format; `neg` (the sign bit flipped) and
  `abs` (cleared) of one; `min max` of two, -0.0 below +0.0, none of them a NaN.
- `eq ne lt le gt ge` of two constants of one format, result `bool`: IEEE, -0.0 equal to +0.0,
  with a NaN operand only `ne` true.
- `cast` of an `f32` constant to `f64` (exact); `cast.round` of an `f64` constant to `f32`
  (nearest even), of an `f32` constant to `f64`, or of a constant to its own format (its bits);
  `cast` and `cast.round` of an int constant to `f32` or `f64` (the nearest float, ties to even;
  `cast` takes only one that converts exactly, so it never rounds).
- `cast.sat` of an `f32` or `f64` constant to an int type: NaN is 0, any other value truncated
  toward zero and clamped to the type's range (checked-ir.md "Casts").

A float op never traps, so I1 holds. Vectors, masks, aggregates, `f16` and `bf16`, `rem` of
floats, `mul.wide`, `cast.try`, and `check.bounds` never fold to a constant.

*Identities.* An instruction with two operands, one of them an int constant `k` and the other
any operand `x`, whose result type R is an int type or `bool`, is deleted when a row below names
its op and the pair, and every use of its result reads `x` (column *x*) or `k` (column *k*).
`ones` is R's all-ones value: -1 when R is signed, 2^bits - 1 when it is unsigned, 1 for `bool`.

| Op | *x* | *k* |
|---|---|---|
| `add add.wrap add.sat xor` | `x 0`, `0 x` | |
| `or` | `x 0`, `0 x` | `x ones`, `ones x` |
| `sub sub.wrap sub.sat shl shr shl.wrap shr.wrap rotl rotr` | `x 0` | |
| `mul mul.wrap mul.sat` | `x 1`, `1 x` | `x 0`, `0 x` |
| `div` | `x 1` | |
| `and` | `x ones`, `ones x` | `x 0`, `0 x` |

None of them traps: `x + 0`, `x - 0`, `x * 1`, `x * 0`, `x / 1`, and a shift by 0 are in R's
range for every `x`, so I1 holds. A `select c x y` whose `x` and `y` are the same operand is
deleted and its result reads `x`; a `select c 1 0` of result type `bool` reads `c`. In place, a
`select c 1 0` of an int result type R becomes `cast R c`, and a `select c 0 1` of result type
`bool` becomes `not c`. `slice.ptr` and `slice.len` of a `slice.make` are not
forwarded here: the post-opt bounds audit ties a guard to a slice through its `slice.len`. The
late step forwards them behind the audit.
[N: a fold never turns a constant back into a value, a forwarded `get` reads an operand of a
`make` that C2 never deletes, and an identity
reads an operand of its own instruction, whose value is the instruction's on every input, so the
set of folded instructions is the least set closed under "every operand is a constant or a
folded result, or a row above names the op and its operands"; the order of folds cannot change
it, and an instruction that several rules fold gets one value.]

*Same operands, powers of two.* `sub sub.wrap sub.sat` of an int result type whose two operands
are the same operand is deleted and its uses read 0 (no form traps); never a float one, where
`x - x` of a NaN or an infinity is a NaN. In place, with `k` an int constant either operand of a
product: `vec.sub.wrap vec.sub.sat` of int lanes on one operand twice become `vec.splat 0`;
`mul.wrap x k` whose `k` is 2^s modulo 2^bits, s ≥ 1 (R's minimum included when R is signed),
becomes `shl.wrap x s`, equal modulo 2^bits; `vec.mul.wrap x y`, `y` the result of a `vec.splat`
of such a lane constant, becomes `vec.shl.wrap x s`; `mul x k` and `mul.sat x k` with `k = 2^s ≥
2` become `shl.wrap x s` only when `x`'s definition bounds it to `-(b + 1) ..= b` with `b ≤
max(R) >> s`, so the product neither traps nor saturates: a `cast` of a narrower int (its
range), of a `bool` (b = 1) or a `char` (0x10FFFF); an `and` with a constant `c ≥ 0` (b = c);
on unsigned R, `shr` by a constant `t` below the width (`max(R) >> t`), `div` by a constant
`d ≥ 1` (`max(R) / d`), `rem` by one (`d - 1`). Any other `mul` and `mul.sat` stays.
[N: a replacement only makes two operands one, so a `sub` that qualifies keeps qualifying and
the closure above, with "or a `sub` of one operand twice" added, is still order-free; each form
in place has the instruction's value on every input. A product that qualifies keeps qualifying:
no form in place rewrites a definition that bounds `x`, and a fold or identity that deletes one
leaves a constant, which folds the product, or a bound of `max(R)`, which bounds none; so the set
of forms in place is the least fixpoint, whatever the order.]

*Negated compares.* Then, on the body the folds left: a `not x` whose `x` is the result of a
compare `eq ne lt le gt ge` that no other operand reads (an instruction's, a terminator's, or an
edge argument's, counted over the live blocks) is deleted, the compare's op becomes its inverse,
and every use of the `not`'s result reads `x`. The inverse of `eq` is `ne` and of `ne` is `eq` on
any operands; of `lt` `ge`, `ge` `lt`, `le` `gt`, `gt` `le` when neither operand is a float (a
float constant, or a value of a float type): with a NaN operand `lt` and `ge` are both false, so
`not (a < b)` is not `a >= b`, and the IR has no unordered compare. [N: pointwise; each compare
has one reader.]

**C3. Branch folding.** `cbr k T F` with an int constant `k` becomes `br T` when `k = 1`, `br F`
when `k = 0`. `switch k ..` with an int constant `k` becomes `br` of the first case whose value is
`k`, else of the default. `cbr c X(a1..) X(b1..)` whose two targets name one block with the same
operands, position by position, becomes `br X(a1..)`. Targets keep their arguments. Before
those, a `cbr c T F` whose `c` is the result of a `not x` becomes `cbr x F T`, again while its
condition is a `not`'s result. [N: pointwise; a `br` is not rewritten again, and a chain of
`not`s ends at a value no `not` defines.]

**C3b. If-conversion.** Then, per block `H` in stored order whose terminator is `cbr c T(..)
F(..)` with `c` a value: an *arm* is a target block other than `b0` and `H` with one incoming
edge (that one), no params, and a `br` terminator. `H` converts when the edge it takes when `c`
is 1 reaches a block `J` directly or through an arm, and the other edge reaches the same `J`
directly or through an arm, `J` other than `b0` and `H` (a diamond: two arms; a triangle: one; no
arm: `cbr c J(a..) J(b..)`), and:

- every instruction of an arm is *accumulating*, `r = op x y` with `op` one of `add add.wrap
  add.sat or xor mul mul.wrap mul.sat` (`x` either operand) or `sub sub.wrap sub.sat` (`x`
  operand 0), an int result type, and `r` read by nothing but the argument at one position `j`
  of the arm's `br`, where the other edge passes `x` (the same operand), the first such of the
  arm for `j`; or else *moved*: removable by K2, no intrinsic, and none of `addr.elem get set
  slice.ptr slice.len`, the accesses the post-opt bounds audit ties to their guards;
- the moved instructions of an arm weigh (K1) at most `IF_ARM` when the arm holds an
  accumulating op, else at most `IF_PLAIN`;
- per position `j` of `J`'s params, with `a` the argument on `T`'s side and `b` on `F`'s: `a` and
  `b` are the same operand, or one is an accumulating `r` as above, or else *plain*; some
  position is not the first kind or there is an arm, at most `IF_SELECT` are plain, and the params at the positions
  of the last two kinds have an int, `bool`, `char`, or thin pointer type;
- no param at a position of the last two kinds is an *index source*: a value a live `addr.elem`,
  `get`, or `set` reads, or one a live `cast add sub add.wrap sub.wrap` reads whose result is an
  index source, or an argument an edge passes to a block param that is an index source. [N: the
  post-opt bounds audit proves an index that is a join's param from each edge into the join; a
  select has no edges.]

Then `H` keeps its instructions, takes the moved instructions of `T`'s arm and then of `F`'s in
their order, and then, per position `j` not of the first kind, in order: when plain, `%s = select
t c a b` (`t` the param's type, no site); or, when `a` is an accumulating `r` of `T`'s arm, the
next of that arm's accumulating ops in the arm's order, `r' = op x y` with `x` what `F`'s edge
passes at `r'`'s position (the one at `j` when the arm's order and the positions' agree), as
`%s = select t c y e` followed by the op itself on `(x, %s)` in its operand order (its result,
type, and site kept); when `b` is `F`'s, likewise with `%s = select t c e y`. So each arm's
accumulating ops keep their order. `e` is the int constant with `x op e = x`: 1 for the three
`mul`s, else 0. `H` ends `br J(..)` with, per position, the operand both edges passed, the
select's result, or the accumulating `r`. The arms are deleted.

Nothing moved traps or touches memory, so it may run on either path. The accumulating ops of an
arm not taken compute `x op e`, which never traps and is `x`; the taken arm's run in its order
after the moved instructions: the first to trap is the first that trapped, at its site. A `select`
is never turned back into a branch (opt-rules.txt "If-conversion"). [A: a fixed sequential
procedure in stored order; a conversion deletes arms and removes a `cbr`, and a later block of
the order reads the edge counts and uses of the round's start, which only ever overcount, so
it converts less, never wrongly. The limits follow the x86-64 lowering: a `select` there is a
`cmov` after its condition is set, which pays for itself where the branch is hard to predict,
as in a loop that counts or sums under a data-dependent test; moving instructions out of an
arm that does not accumulate makes every path run them.]

**C4. Unreachable blocks.** Blocks not reachable from `b0` are deleted with their instructions and
edges; the others keep their order. A reachable block uses no value of a deleted one: a
definition dominates its uses, and a path to the use that avoids the deleted block would have
existed before. [F: reachability.]

**C5. Block merge.** For a block `X` other than `b0` whose one incoming edge comes from a block
`P != X` that ends in `br X()`: `X`'s instructions are appended to `P`'s, `P` takes `X`'s
terminator, and `X` is deleted. The merged block stands where `P` stood. Maximal chains merge
into their first block. [N: merging `P, X` keeps the condition of every other mergeable pair, and
a cycle of such pairs is unreachable, so the normal form is unique.]

**C6. Dead code and dead params.** The live values are the least set that holds: every operand of
an instruction that is not removable (K2); the `cbr` condition, the `switch` scrutinee, and the
`ret` operand of every terminator; every operand of an instruction whose result is live; the
argument at position i of every edge into a block whose param i is live. An instruction is
deleted when it is removable and its result is not live. A param of a block other than `b0` that
is not live is deleted, with the argument at its position on every edge into the block; the other
params keep their order. [F: a least fixpoint over sets of values.]

## 6. Base passes `B`

The base passes run on every body, in this order, on a canonical module (P1) read in its input
numbering. `compiler/opt` implements them (`base.stv`); the `--passes=base` goldens (section 9) pin them.

**B1. Slice lengths.** The *parts* are the instructions `%v = slice.len t s` whose operand is a
value `s`. Parts with equal `(s, t)` form a group. A group *moves* when it has two or more parts,
or one of its parts is in a block of greater loop depth (B7) than the block that defines `s`.
Moving: the group's first part in print order is taken out of its block and inserted at the
*place* of `s`: directly after `s`'s defining instruction; or, when `s` is a param of block `x`,
directly before the first instruction of `x` that is not a `slot` (in `b0` after its slots,
elsewhere at the block's start). It keeps its result, type, operand, and site; every other part of
the group is deleted and its result replaced by the first part's. Groups that one step inserts at
one place go in ascending `(s, t, k)` order: `s` by value number in B's input (so the params of
one block in param order), `t` by type id in B's input with a type B2 added after every other,
`k` the group's constant (B3). An insertion goes directly at its place, before the instructions
an earlier step inserted there. A place after an instruction that moves or is deleted in the same
step is that instruction's old position.
[A: the survivor of a group is its minimum in print order; groups are disjoint.]

**B2. Element addresses.** Every `addr.elem s i`, `vec.load s i`, and `vec.store s i v` (exactly
those operand counts) whose operand 0 is a value `s` of type `ref` or `ptr` (`mut` or `const`)
`slice T` (with or without `align`), with `T` neither an array nor a slice, gets
`%p = slice.ptr t<P> s` directly before it, with the access's site, and reads `%p` as
operand 0: P is `ptr mut T` when `s` is mutable (`ref mut`, `ptr mut`), else `ptr const T` (the
verifier's "Mutability", checked-ir.md). The types `ptr const T` and `ptr mut T` are added to the
type table when the module lacks them. [N: pointwise.]

**B2'.** Only when B2 changed the body: B1 with `slice.ptr` in place of `slice.len`.

**B3. Chunk bounds.** B1 with the parts `%v = sub.sat t n k`, `n` a value and `k` an int constant,
grouped by `(n, t, k)`.

**B4. Repeated values.** A *candidate* is an instruction whose op is one of `add sub mul div rem neg
add.wrap sub.wrap mul.wrap shl.wrap shr.wrap add.sat sub.sat mul.sat shl shr and or xor eq ne lt le gt
ge`, whose result type is an int type or `bool`, and which has at most two operands, or a
`check.bounds`. Its *key* is `(op, result type, operands)`, an int constant compared by value, a
value by identity (as in B4's input), any other operand as the same operand (section 0); the key of
a `check.bounds` holds no type. B1 has made the lengths of one slice one value, so two checks of one
index of one slice have one key. The walk visits the dominator tree of the body in preorder from
`b0`, a block's children in ascending block number, and keeps a
scope: the keys added by the blocks on the current path. At each candidate `i` of the visited
block `x`, in order: if its key is in scope with result `p`, `i` is deleted and its result, if it
has one, replaced by `p`; else it enters the scope with `i`'s result. The instruction that added `p`
dominates `i` and ran on the same operands; it computed the same result, or trapped first, so
`i` never traps. [A: among equal keys in scope the survivor is the first in dominator preorder
and instruction order; a fixed sequential procedure on one body.]

**B5. Dead instructions.** The live values are the least set that holds: every operand of an
instruction that is not removable (K2); every operand of every terminator (condition, scrutinee,
returned value, every edge argument); every operand of an instruction whose result is live. A
removable instruction whose result is not live is deleted. Params are not removed. [F.]

**B6.** Then `canon` (P1).

**B7. Loop depth** of a block `x`: the number of back edges `l -> h` (with multiplicity, section 0)
whose loop holds `x` (`h`, and every block that reaches `l` without passing through `h`), at most
255. The back edges are those of a depth-first search from `b0` that takes each block's edges in
terminator order: an edge into a block still on the search's path. On a reducible body (the
bodies here: lowering builds structured control flow, expansion substitutes reducible bodies for
an instruction, clean-up only deletes edges and merges single-edge pairs) they are exactly the
edges whose head dominates their tail; on an irreducible body the search's edges are the ones
counted. [F.]

## 7. Order and invariants of level `opt`

**O1. Block order** is the stored order the rules give: input blocks keep their relative order
(X3); an expanded call puts, directly after the block holding the code before it, the callee's
blocks other than its entry in their order, then the block holding the code after it (X4, X5);
calls of one block are expanded left to right (X6); a deleted block leaves the others in order
(C4); a merged block stands where its first part stood and holds the first part's instructions,
then the second's (C5). B adds, moves, and deletes instructions only (B1-B5). `canon` keeps the
stored block order and numbers values and pools.

**O2. Instruction order** inside a block: X3, X5, X7, C5, B1-B3. Every `slot` of a body is in
`b0` before every other instruction: first the fn's own in their order, then those of expanded
calls, rows in `(b, k)` order of the round's input, each callee's slots in their order.

**I1. Invariants** of every module a phase writes: verifier-clean; canonical after `canon`; every
block reachable; no fn added or removed; site table, strings, statics, `claim` lines equal to the
input's; slots a prefix of `b0`; no `call.ind` through a value in a fn whose `checked` body has
none. No pass removes a trap an execution would reach: a check (`check.bounds`, a trapping op, a
`requires` or `ensures` test) goes only with a block no longer reachable (C4), or when an equal
instruction that dominates it already ran on the same operands (B4); C2 never folds an op that
would trap.

## 8. The `inline` dump

`stave ir opt --dump=inline` prints the decision tables instead of the module text, per round:
a line `round <r>` (`r` from 1), then per fn with a body, by instance id, its line and then one
line per site row of the fn in `(b, k)` order:

```
round <r>
fn @<inst> size <size0> closed <S> slots <SB> level <level>[ cyclic]
site @<inst> b<b> <k> @<callee> <S(callee)> <verdict>
```

`<S(callee)>` is `-` for a callee without a body; `b<b>` and `<k>` are in the round's input
numbering; `cyclic` is printed when `cyc(f)`. A round's lines are printed after every level of
that round has decided, so `<S(callee)>` is the callee's final `S`, also for a callee of the
caller's own level. A row with the verdict `site` is accepted: the sums `closed` and `slots` count
it as they count an `inline` row. Each line ends with one `\n`; nothing else is printed.

## 9. Gates

- **Goldens**: hand-written `checked` texts with their `inline` dump, their text after `X`
  (`--dump-phase=inline`), after `C*` (`--dump-phase=clean`), and the output, byte-equal; the
  expected texts are derived from this file, not from an implementation. The cases include the
  examples of section 10 and at least: a single-block callee; several `ret`s; a callee with a
  loop; slots; nesting three deep; self and mutual recursion; `features` both ways; a cold site;
  a budget cut and its tie-break; constant, string, and `@fn` arguments; a unit call and an unused
  result; a site in `b0`; two sites in one block; an `@n.u` callee; every reachable verdict; an
  array index constant past the length, its result read and unread; more than one round. A case
  run under limits other than the table's keeps them beside its texts in a file `limits`, one
  `NAME=N` per line (K1), each passed as `--limit NAME=N` to every run of the case (10.10:
  `cap=20`, `rounds=1`). A case about one round has `rounds=1`. A case is a directory holding `input.ir` and, of the texts it checks,
  `inline.txt` (the `inline` dump), `inline.ir` (after `X`), `clean.ir` (after `C*`, omitted
  when equal to `output.ir`), `output.ir`; and `limits` when it has one. A case run with
  `--passes=base` holds a file `passes` with the one line `base`, and only `input.ir` and
  `output.ir` besides it.
- **Base**: a golden case with a `passes` file runs `--passes=base`, and its output is
  `output.ir` (`stage1-ir-gate`).
- **Verifiers**: the verifier after every phase (`--verify-phases`) on every golden case without a
  `passes` file (those with one run `--passes=base` and are compared to `output.ir` only), and on
  the module after `C*` and on the full `opt` output of every `release` `checked` text of the IR
  corpus, under the table's limits and under `rounds=3 threshold=100 cap=20000`: no fault
  (`stage1-ir-gate`). A fault put into one phase module of a round before the last is reported
  for that phase (exit 3; unit tests of `compiler/src/test_ir_cmd.stv`).
- **Behaviour**: the conformance run suite on binaries built by `stave ir emit --release`,
  `stave ir opt`, `stave ir build`, for each target a program names that the gate can run: its
  expected stdout, and the exit status and stderr of the plain release build (`stage1-opt-gate`).
  Only the x86-64 baseline and `-v2` / `-v3` targets run: `aarch64-linux`, `-v4`, and SVE targets
  are skipped.
- **Determinism**: `opt(fmt(t)) = opt(t)` and `fmt(opt(t)) = opt(t)`; the same for the `inline`
  dump (the golden runs on `input.ir` and on its `ir fmt` text, and the round trip of the printed
  texts: `stage1-ir-gate`).
- **Folding**: every `fold` op on every int type against a reference evaluator, exhaustive on 8
  bits, boundary and seeded values wider, traps included
  (`every_int_op_matches_the_reference` in `compiler/ir/src/test_arith.stv`).
- **Mutants**: a fixed list of seeded faults in the optimizer (a swapped argument in `σ`, a
  dropped slot move, a missing `K` param, an off-by-one block place, a skipped tie-break, a wrong
  prefix cut, a fold with the wrong signedness, ...), each built and run through the goldens, the
  verifiers, and the behaviour gate: every mutant is killed. Built for two passes, the fills and the
  blocks of opt-loops.md sections 7 and 8: `tests/mutants/fill.txt`, run against the unit tests alone
  (`opt-mutants`). No other pass has a list (`stage1-irmut` mutates IR texts for the reader and the
  verifier, not the optimizer).

## 10. Worked examples

Target `x86_64-linux-v2` (baseline `sse42`), the constants of K1, one round (`rounds=1`). Each input is a complete
`release checked` text; each output repeats the input's lines except the header (`release opt`)
and the bodies shown. `canon` keeps every type in 10.1-10.6 and 10.9-10.10, so type ids do not
change there; 10.7 and 10.8 show their whole output.

### 10.1 A getter in a loop, nested three deep (F, D, X, C1, C5)

Input:

```
stave.ir 4 "x86_64-linux-v2" release checked
type t0 int u 64
type t1 int s 32
type t2 bool
type t3 ref mut t0
type t4 ref mut t5
type t5 tuple t0 t0
site 0 "src/main.stv" 1 4 main.len
site 1 "src/main.stv" 3 4 main.count
site 2 "src/main.stv" 5 15 main.count
site 3 "src/main.stv" 6 13 main.count
site 4 "src/main.stv" 11 4 main.main
site 5 "src/main.stv" 13 12 main.main
main @2
fn @0 main.len(t4) -> t0 site 0 {
b0(%0: t4):
  %1 = addr.field t3 %0 1
  %2 = load t0 %1
  ret %2
}
fn @1 main.count(t4) -> t0 site 1 {
b0(%0: t4):
  br b1(0, 0)
b1(%1: t0, %2: t0):
  %3 = call t0 @0 %0 !2
  %4 = lt t2 %1 %3
  cbr %4 b2() b3()
b2():
  %5 = add t0 %2 %1 !3
  %6 = add.wrap t0 %1 1
  br b1(%6, %5)
b3():
  ret %2
}
fn @2 main.main() -> t1 site 4 {
b0():
  %0 = slot t4
  %1 = make t5 7 4
  store () %0 %1
  %2 = call t0 @1 %0 !5
  %3 = cast.wrap t1 %2
  ret %3
}
```

Decision (`size0`: `len` 1 + 1; `count` 3 + 1 + 1 + 1 + 1; `main` 1 + 1 + 3 + 1; `slot0(main)` =
16; `S(count)` = 7 + (2 - 3); `S(main)` = 6 + (6 - 3)):

```
round 1
fn @0 size 2 closed 2 slots 0 level 0
fn @1 size 7 closed 6 slots 0 level 1
site @1 b1 0 @0 2 inline
fn @2 size 6 closed 9 slots 16 level 2
site @2 b0 3 @1 6 inline
```

After `X` (`--dump-phase=inline`; `len` unchanged):

```
fn @1 main.count(t4) -> t0 site 1 {
b0(%0: t4):
  br b1(0, 0)
b1(%1: t0, %2: t0):
  %3 = addr.field t3 %0 1
  %4 = load t0 %3
  br b2(%4)
b2(%5: t0):
  %6 = lt t2 %1 %5
  cbr %6 b3() b4()
b3():
  %7 = add t0 %2 %1 !3
  %8 = add.wrap t0 %1 1
  br b1(%8, %7)
b4():
  ret %2
}
fn @2 main.main() -> t1 site 4 {
b0():
  %0 = slot t4
  %1 = make t5 7 4
  store () %0 %1
  br b1(0, 0)
b1(%2: t0, %3: t0):
  %4 = addr.field t3 %0 1
  %5 = load t0 %4
  br b2(%5)
b2(%6: t0):
  %7 = lt t2 %2 %6
  cbr %7 b3() b4()
b3():
  %8 = add t0 %3 %2 !3
  %9 = add.wrap t0 %2 1
  br b1(%9, %8)
b4():
  br b5(%3)
b5(%10: t0):
  %11 = cast.wrap t1 %10
  ret %11
}
```

The weights of these bodies are 6 and 9: `S(count)` and `S(main)` (D1). `main` copies
`F(count)`, which already holds `len`. Clean-up, round 1: C1 substitutes `count`'s `b2` param
(one edge, from `b1`) and `main`'s `b2` and `b5` params; C5 merges `b2` into `b1` in both, and
`b5` into `b4` in `main`; C2, C3, C4, C6 change nothing. Round 2 changes nothing. `B` changes
nothing (no slice, no repeated key, nothing dead). Output:

```
fn @1 main.count(t4) -> t0 site 1 {
b0(%0: t4):
  br b1(0, 0)
b1(%1: t0, %2: t0):
  %3 = addr.field t3 %0 1
  %4 = load t0 %3
  %5 = lt t2 %1 %4
  cbr %5 b2() b3()
b2():
  %6 = add t0 %2 %1 !3
  %7 = add.wrap t0 %1 1
  br b1(%7, %6)
b3():
  ret %2
}
fn @2 main.main() -> t1 site 4 {
b0():
  %0 = slot t4
  %1 = make t5 7 4
  store () %0 %1
  br b1(0, 0)
b1(%2: t0, %3: t0):
  %4 = addr.field t3 %0 1
  %5 = load t0 %4
  %6 = lt t2 %2 %5
  cbr %6 b2() b3()
b2():
  %7 = add t0 %3 %2 !3
  %8 = add.wrap t0 %2 1
  br b1(%8, %7)
b3():
  %9 = cast.wrap t1 %3
  ret %9
}
```

### 10.2 Constant arguments, two sites in one block, an unused result (C1-C6)

Input:

```
stave.ir 4 "x86_64-linux-v2" release checked
type t0 int u 64
type t1 int s 32
type t2 bool
site 0 "src/main.stv" 1 4 main.pick
site 1 "src/main.stv" 2 26 main.pick
site 2 "src/main.stv" 2 41 main.pick
site 3 "src/main.stv" 5 4 main.main
site 4 "src/main.stv" 6 13 main.main
site 5 "src/main.stv" 7 13 main.main
site 6 "src/main.stv" 8 5 main.main
main @1
fn @0 main.pick(t2, t0) -> t0 site 0 {
b0(%0: t2, %1: t0):
  cbr %0 b1() b2()
b1():
  %2 = mul t0 %1 3 !1
  ret %2
b2():
  %3 = add t0 %1 1 !2
  ret %3
}
fn @1 main.main() -> t1 site 3 {
b0():
  %0 = call t0 @0 1 5 !4
  %1 = call t0 @0 0 %0 !5
  %2 = call t0 @0 0 7 !6
  %3 = cast.wrap t1 %1
  ret %3
}
```

Decision: the three rows have the key `(3, 0, k)`, `a_j = 0`; all are accepted, `S(main)` = 10.

```
round 1
fn @0 size 3 closed 3 slots 0 level 0
fn @1 size 10 closed 10 slots 0 level 1
site @1 b0 0 @0 3 inline
site @1 b0 1 @0 3 inline
site @1 b0 2 @0 3 inline
```

After `X` (`pick` unchanged):

```
fn @1 main.main() -> t1 site 3 {
b0():
  cbr 1 b1() b2()
b1():
  %0 = mul t0 5 3 !1
  br b3(%0)
b2():
  %1 = add t0 5 1 !2
  br b3(%1)
b3(%2: t0):
  cbr 0 b4() b5()
b4():
  %3 = mul t0 %2 3 !1
  br b6(%3)
b5():
  %4 = add t0 %2 1 !2
  br b6(%4)
b6(%5: t0):
  cbr 0 b7() b8()
b7():
  %6 = mul t0 7 3 !1
  br b9(%6)
b8():
  %7 = add t0 7 1 !2
  br b9(%7)
b9(%8: t0):
  %9 = cast.wrap t1 %5
  ret %9
}
```

Clean-up of `main`, round 1: C1 nothing (`b3`, `b6`, `b9` have two edges), C1b nothing (each
edge pair passes two operands); C2 folds `mul 5 3` =
15, `add 5 1` = 6, `mul 7 3` = 21, `add 7 1` = 8; C3 makes `b0` `br b1()`, `b3` `br b5()`, `b6`
`br b8()`; C4 deletes `b2`, `b4`, `b7`; C5 merges `b1` into `b0`, `b5` into `b3`, `b8` into `b6`,
leaving `b0: br b3(15)`, `b3(%2): %4 = add t0 %2 1 !2; br b6(%4)`, `b6(%5): br b9(8)`,
`b9(%8): %9 = cast.wrap t1 %5; ret %9`; C6 deletes `b9`'s param `%8` (unused) and its argument.
Round 2: C1 substitutes 15 for `%2` and `%4` for `%5`; C2 folds `add 15 1` = 16, then
`cast.wrap t1 16` = 16; C5 merges the chain into `b0`. Round 3 changes nothing. `B` changes
nothing. Output (`pick` unchanged):

```
fn @1 main.main() -> t1 site 3 {
b0():
  ret 16
}
```

### 10.3 Slots, nested callees, two sites in one block (X7)

Input:

```
stave.ir 4 "x86_64-linux-v2" release checked
type t0 int u 64
type t1 int s 32
type t2 ref mut t0
type t3 ref mut t4
type t4 tuple t0 t0
site 0 "src/main.stv" 1 4 main.h
site 1 "src/main.stv" 6 4 main.g
site 2 "src/main.stv" 8 12 main.g
site 3 "src/main.stv" 11 4 main.main
site 4 "src/main.stv" 13 13 main.main
site 5 "src/main.stv" 14 13 main.main
main @2
fn @0 main.h(t0) -> t0 site 0 {
b0(%0: t0):
  %1 = slot t2
  store () %1 %0
  %2 = load t0 %1
  %3 = add.wrap t0 %2 1
  ret %3
}
fn @1 main.g(t0) -> t0 site 1 {
b0(%0: t0):
  %1 = slot t3
  %2 = make t4 %0 %0
  store () %1 %2
  %3 = addr.field t2 %1 0
  %4 = load t0 %3
  %5 = call t0 @0 %4 !2
  ret %5
}
fn @2 main.main() -> t1 site 3 {
b0():
  %0 = slot t2
  store () %0 3
  %1 = load t0 %0
  %2 = call t0 @1 %1 !4
  %3 = call t0 @0 %2 !5
  %4 = cast.wrap t1 %3
  ret %4
}
```

Decision: `main`'s candidates sort `h` (key `(3, 0, 4)`) before `g` (key `(7, 0, 3)`); slot sums
8 and 32. The `site` lines stay in `(b, k)` order:

```
round 1
fn @0 size 3 closed 3 slots 8 level 0
fn @1 size 7 closed 7 slots 24 level 1
site @1 b0 5 @0 3 inline
fn @2 size 9 closed 13 slots 40 level 2
site @2 b0 3 @1 7 inline
site @2 b0 4 @0 3 inline
```

After `X` (`h` unchanged). In `main`'s `b0`: its own slot, then `F(g)`'s slots in their order (`g`'s
own, then the one `g` took from `h`), then `h`'s for the second row:

```
fn @1 main.g(t0) -> t0 site 1 {
b0(%0: t0):
  %1 = slot t3
  %2 = slot t2
  %3 = make t4 %0 %0
  store () %1 %3
  %4 = addr.field t2 %1 0
  %5 = load t0 %4
  store () %2 %5
  %6 = load t0 %2
  %7 = add.wrap t0 %6 1
  br b1(%7)
b1(%8: t0):
  ret %8
}
fn @2 main.main() -> t1 site 3 {
b0():
  %0 = slot t2
  %1 = slot t3
  %2 = slot t2
  %3 = slot t2
  store () %0 3
  %4 = load t0 %0
  %5 = make t4 %4 %4
  store () %1 %5
  %6 = addr.field t2 %1 0
  %7 = load t0 %6
  store () %2 %7
  %8 = load t0 %2
  %9 = add.wrap t0 %8 1
  br b1(%9)
b1(%10: t0):
  br b2(%10)
b2(%11: t0):
  store () %3 %11
  %12 = load t0 %3
  %13 = add.wrap t0 %12 1
  br b3(%13)
b3(%14: t0):
  %15 = cast.wrap t1 %14
  ret %15
}
```

`main`'s `b1` is `F(g)`'s `b1` (the continuation of `g`'s own call), `b2` the continuation of the
first row and head of the second, `b3` the continuation of the second. Clean-up: C1 substitutes
every single-edge param (`%10`, `%11` by `%9`, `%14` by `%13`, `g`'s `%8` by `%7`), C5 merges each
body into `b0`; `B` changes nothing. Output (`h` unchanged):

```
fn @1 main.g(t0) -> t0 site 1 {
b0(%0: t0):
  %1 = slot t3
  %2 = slot t2
  %3 = make t4 %0 %0
  store () %1 %3
  %4 = addr.field t2 %1 0
  %5 = load t0 %4
  store () %2 %5
  %6 = load t0 %2
  %7 = add.wrap t0 %6 1
  ret %7
}
fn @2 main.main() -> t1 site 3 {
b0():
  %0 = slot t2
  %1 = slot t3
  %2 = slot t2
  %3 = slot t2
  store () %0 3
  %4 = load t0 %0
  %5 = make t4 %4 %4
  store () %1 %5
  %6 = addr.field t2 %1 0
  %7 = load t0 %6
  store () %2 %7
  %8 = load t0 %2
  %9 = add.wrap t0 %8 1
  store () %3 %9
  %10 = load t0 %3
  %11 = add.wrap t0 %10 1
  %12 = cast.wrap t1 %11
  ret %12
}
```

### 10.4 Every callee verdict but `gpu` (decision only)

Input:

```
stave.ir 4 "x86_64-linux-v2" release checked
type t0 int u 32
type t1 int u 64
type t2 int s 32
type t3 bool
type t4 ref mut t5
type t5 array t1 9
type t6 fntype t1 -> t1
main @13
fn @0 main.leaf(t1) -> t1 {
b0(%0: t1):
  %1 = add.wrap t1 %0 1
  ret %1
}
fn @1 main.rec(t1) -> t1 {
b0(%0: t1):
  %1 = call t1 @1 %0
  ret %1
}
fn @2 main.ping(t1) -> t1 {
b0(%0: t1):
  %1 = call t1 @3 %0
  ret %1
}
fn @3 main.pong(t1) -> t1 {
b0(%0: t1):
  %1 = call t1 @2 %0
  ret %1
}
fn @4 main.stop(t1) -> t1 {
b0(%0: t1):
  panic.assert ()
  unreachable
}
fn @5 main.ext(t1) -> t1 symbol "ext"
fn @6 main.exp(t1) -> t1 symbol "exp" {
b0(%0: t1):
  ret %0
}
fn @7 runtime.panic.set_user_site(t0) known {
b0(%0: t0):
  ret
}
fn @8 runtime.panic.test_skip() -> t0 known {
b0():
  ret 0
}
fn @9 main.ind(t6) -> t1 {
b0(%0: t6):
  %1 = call.ind t1 %0 5
  ret %1
}
fn @10 main.wide(t1) -> t1 needs(avx2) {
b0(%0: t1):
  %1 = add.wrap t1 %0 2
  ret %1
}
fn @11 main.big(t1) -> t1 {
b0(%0: t1):
  %1 = call.ind t1 @0 %0
  %2 = call.ind t1 @0 %1
  %3 = call.ind t1 @0 %2
  %4 = call.ind t1 @0 %3
  %5 = call.ind t1 @0 %4
  %6 = call.ind t1 @0 %5
  %7 = call.ind t1 @0 %6
  %8 = call.ind t1 @0 %7
  %9 = call.ind t1 @0 %8
  %10 = call.ind t1 @0 %9
  %11 = call.ind t1 @0 %10
  ret %11
}
fn @12 main.fat(t1) -> t1 {
b0(%0: t1):
  %1 = slot t4
  ret %0
}
fn @13 main.main() -> t2 {
b0():
  call () @7 3
  %0 = call t1 @0 1
  %1 = call t1 @1 %0
  %2 = call t1 @2 %1
  %3 = call t1 @5 %2
  %4 = call t1 @6 %3
  %5 = call t0 @8
  %6 = call t1 @9 @0
  %7 = call t1 @10 %4
  %8 = call t1 @11 %7
  %9 = call t1 @12 %8
  %10 = call t1 @14
  %11 = eq t3 %9 0
  cbr %11 b1() b2()
b1():
  %12 = call t1 @4 %9
  %13 = call t1 @0 %12
  panic.assert ()
  unreachable
b2():
  %14 = cast.wrap t2 %9
  ret %14
}
fn @14 main.vec() -> t1 needs(avx2) {
b0():
  %0 = call t1 @10 7
  ret %0
}
```

`big`'s `call.ind` operand is the constant `@0`, so it passes `indirect` and fails `size` (11 x
3 = 33); `fat`'s slot holds 72 bytes; `vec` may take `wide` (its `needs` covers `avx2`), `main`
may not; `b1` of `main` reaches no `ret`. `main`: `size0` = 12 x 3 + 1 + 1 (b0) + 2 x 3 + 1 (b1)
+ 1 (b2) = 46; accepted `set_user_site` (key `(0, 0, 0)`) and `leaf` (`(1, 0, 1)`); `S` = 46 +
(0 - 3) + (1 - 3) = 41. `vec`: `S` = 3 + (1 - 3) = 1.

```
round 1
fn @0 size 1 closed 1 slots 0 level 0
fn @1 size 3 closed 3 slots 0 level 0 cyclic
site @1 b0 0 @1 3 cyclic
fn @2 size 3 closed 3 slots 0 level 0 cyclic
site @2 b0 0 @3 3 cyclic
fn @3 size 3 closed 3 slots 0 level 0 cyclic
site @3 b0 0 @2 3 cyclic
fn @4 size 1 closed 1 slots 0 level 0
fn @6 size 0 closed 0 slots 0 level 0
fn @7 size 0 closed 0 slots 0 level 0
fn @8 size 0 closed 0 slots 0 level 0
fn @9 size 3 closed 3 slots 0 level 0
fn @10 size 1 closed 1 slots 0 level 0
fn @11 size 33 closed 33 slots 0 level 0
fn @12 size 0 closed 0 slots 72 level 0
fn @13 size 46 closed 41 slots 0 level 2
site @13 b0 0 @7 0 site
site @13 b0 1 @0 1 inline
site @13 b0 2 @1 3 cyclic
site @13 b0 3 @2 3 cyclic
site @13 b0 4 @5 - nobody
site @13 b0 5 @6 0 symbol
site @13 b0 6 @8 0 known
site @13 b0 7 @9 3 indirect
site @13 b0 8 @10 1 features
site @13 b0 9 @11 33 size
site @13 b0 10 @12 0 slots
site @13 b0 11 @14 1 features
site @13 b1 0 @4 1 noret
site @13 b1 1 @0 1 cold
fn @14 size 3 closed 1 slots 0 level 1
site @14 b0 0 @10 1 inline
```

### 10.5 The budget cut on slots and its order (decision only)

Input:

```
stave.ir 4 "x86_64-linux-v2" release checked
type t0 int u 64
type t1 int s 32
type t2 ref mut t3
type t3 array t0 8
main @2
fn @0 main.a(t0) -> t0 {
b0(%0: t0):
  %1 = slot t2
  ret %0
}
fn @1 main.b(t0) -> t0 {
b0(%0: t0):
  %1 = slot t2
  %2 = add.wrap t0 %0 1
  ret %2
}
fn @2 main.main() -> t1 {
b0():
  %0 = call t0 @1 1
  %1 = call t0 @1 %0
  %2 = call t0 @1 %1
  %3 = call t0 @1 %2
  %4 = call t0 @1 %3
  %5 = call t0 @1 %4
  %6 = call t0 @1 %5
  %7 = call t0 @1 %6
  %8 = call t0 @0 %7
  %9 = call t0 @0 %8
  %10 = call t0 @0 %9
  %11 = call t0 @0 %10
  %12 = call t0 @0 %11
  %13 = call t0 @0 %12
  %14 = call t0 @0 %13
  %15 = call t0 @0 %14
  %16 = call t0 @0 %15
  %17 = cast.wrap t1 %16
  ret %17
}
```

Each callee holds 64 slot bytes, so 16 of the 17 rows fit `SLOT_CALLER`. The order (D3) puts the
nine calls of `a` (`S` = 0) first, then the eight of `b` (`S` = 1), each group by `k`; the
seventeenth is `b`'s last call, `k` = 7, not the last call of the block. `S(main)` = 52 + 9 x (0 -
3) + 7 x (1 - 3) = 11:

```
round 1
fn @0 size 0 closed 0 slots 64 level 0
fn @1 size 1 closed 1 slots 64 level 0
fn @2 size 52 closed 11 slots 1024 level 1
site @2 b0 0 @1 1 inline
site @2 b0 1 @1 1 inline
site @2 b0 2 @1 1 inline
site @2 b0 3 @1 1 inline
site @2 b0 4 @1 1 inline
site @2 b0 5 @1 1 inline
site @2 b0 6 @1 1 inline
site @2 b0 7 @1 1 budget
site @2 b0 8 @0 0 inline
site @2 b0 9 @0 0 inline
site @2 b0 10 @0 0 inline
site @2 b0 11 @0 0 inline
site @2 b0 12 @0 0 inline
site @2 b0 13 @0 0 inline
site @2 b0 14 @0 0 inline
site @2 b0 15 @0 0 inline
site @2 b0 16 @0 0 inline
```

### 10.6 A caller with `altstack` (decision only)

The verifier allows `altstack` only on a panic report entry, here `runtime.panic.abort`. Its call
of `leaf` fails `altstack` (the caller test comes before `cold`, which it would also fail):

```
stave.ir 4 "x86_64-linux-v2" release checked
type t0 int u 8
type t1 int u 64
type t2 int s 32
type t3 ref t4
type t4 slice t0
fn @0 main.leaf(t1) -> t1 {
b0(%0: t1):
  %1 = add.wrap t1 %0 1
  ret %1
}
fn @1 main.main() -> t2 {
b0():
  %0 = call t1 @0 1
  %1 = cast.wrap t2 %0
  ret %1
}
fn @2 runtime.panic.abort(t3) known altstack {
b0(%0: t3):
  %1 = call t1 @0 7
  panic.assert ()
  unreachable
}
```

```
round 1
fn @0 size 1 closed 1 slots 0 level 0
fn @1 size 4 closed 2 slots 0 level 1
site @1 b0 0 @0 1 inline
fn @2 size 4 closed 4 slots 0 level 1
site @2 b0 0 @0 1 altstack
```

### 10.7 `switch` on a constant, `select`, equal targets, a fold that would trap, dead code

Input:

```
stave.ir 4 "x86_64-linux-v2" release checked
type t0 int u 8
type t1 int u 64
type t2 int u size
type t3 int s 32
type t4 bool
type t5 str
type t6 ref t5
str s0 "hi"
fn @0 main.sel(t1) -> t1 {
b0(%0: t1):
  switch %0 0:b1() 1:b2() _:b3()
b1():
  ret 10
b2():
  ret 20
b3():
  ret 30
}
fn @1 main.note(t6) {
b0(%0: t6):
  %1 = slice.len t2 %0
  ret
}
fn @2 main.ovf(t0) -> t0 {
b0(%0: t0):
  %1 = add t0 %0 9
  ret %1
}
fn @3 main.main() -> t3 {
b0():
  %0 = call t1 @0 1
  call () @1 s0
  %1 = call t0 @2 250
  %2 = eq t4 %1 0
  %3 = select t1 1 %0 7
  cbr %2 b1(%3) b1(%3)
b1(%4: t1):
  %5 = cast.wrap t3 %4
  ret %5
}
```

Decision: `size0`: `sel` 2 (`switch`), `note` 1, `ovf` 1, `main` 3 x 3 + 1 + 1 + 1 + 1 = 13.
The candidates sort `note` `(1, 0, 1)`, `ovf` `(1, 0, 2)`, `sel` `(2, 0, 0)`, every `a_j` = 0;
`S(main)` = 13 + (2 - 3) + (1 - 3) + (1 - 3) = 8.

```
round 1
fn @0 size 2 closed 2 slots 0 level 0
fn @1 size 1 closed 1 slots 0 level 0
fn @2 size 1 closed 1 slots 0 level 0
fn @3 size 13 closed 8 slots 0 level 1
site @3 b0 0 @0 2 inline
site @3 b0 1 @1 1 inline
site @3 b0 2 @2 1 inline
```

After `X` (other fns unchanged). The string argument and the constants reach the callee code;
`switch 1` is legal here only because the level is `opt` (P4); the call of `note` has no result,
so its continuation `b5` has no param:

```
fn @3 main.main() -> t3 {
b0():
  switch 1 0:b1() 1:b2() _:b3()
b1():
  br b4(10)
b2():
  br b4(20)
b3():
  br b4(30)
b4(%0: t1):
  %1 = slice.len t2 s0
  br b5()
b5():
  %2 = add t0 250 9
  br b6(%2)
b6(%3: t0):
  %4 = eq t4 %3 0
  %5 = select t1 1 %0 7
  cbr %4 b7(%5) b7(%5)
b7(%6: t1):
  %7 = cast.wrap t3 %6
  ret %7
}
```

Clean-up of `main`, round 1: C1 replaces `%3` by `%2` (`b6` has one edge); C2 leaves `add t0 250 9`
(259 is outside `u8`: it would trap) and replaces the `select` by `%0`; C3 makes `b0` `br b2()`
(case 1) and the `cbr` with two equal targets `br b7(%0)`; C4 deletes `b1` and `b3`; C5 merges
`b2` into `b0` and `b5`, `b6` into `b4`; C6 deletes `slice.len` and `eq` (removable, unused) and
keeps the `add` (not removable). Round 2: C1 replaces `%0` and `%6` by 20, C2 folds
`cast.wrap t3 20` to 20, C5 merges every block into `b0`. Round 3 changes nothing. `note`'s
`slice.len` goes by C6 too, so `usize` and `bool` lose their last use and `canon` drops them.
`B` changes nothing. Output (`--dump-phase=clean` prints the same text):

```
stave.ir 4 "x86_64-linux-v2" release opt
type t0 int u 8
type t1 int u 64
type t2 int s 32
type t3 str
type t4 ref t3
str s0 "hi"
fn @0 main.sel(t1) -> t1 {
b0(%0: t1):
  switch %0 0:b1() 1:b2() _:b3()
b1():
  ret 10
b2():
  ret 20
b3():
  ret 30
}
fn @1 main.note(t4) {
b0(%0: t4):
  ret
}
fn @2 main.ovf(t0) -> t0 {
b0(%0: t0):
  %1 = add t0 %0 9
  ret %1
}
fn @3 main.main() -> t2 {
b0():
  %0 = add t0 250 9
  ret 20
}
```

### 10.8 The base passes B1-B7 (`--passes=base`)

Input:

```
stave.ir 4 "x86_64-linux-v2" release checked
type t0 int u 64
type t1 int u size
type t2 bool
type t3 ref t0
type t4 ref t6
type t5 ref mut t0
type t6 slice t0
fn @0 main.sum(t4, t4) -> t0 {
b0(%0: t4, %1: t4):
  %2 = slot t5
  %3 = slice.len t1 %1
  %4 = slice.len t1 %0
  %5 = sub.sat t1 %4 3
  %6 = sub.sat t1 %4 3
  store () %2 0
  br b1(0)
b1(%7: t1):
  %8 = lt t2 %7 %4
  cbr %8 b2() b3()
b2():
  %9 = slice.len t1 %0
  %10 = addr.elem t3 %0 %7
  %11 = load t0 %10
  %12 = load t0 %2
  %13 = add.wrap t0 %12 %11
  store () %2 %13
  %14 = add.wrap t1 %7 1
  %15 = lt t2 %14 %9
  %16 = add.wrap t1 %7 1
  br b1(%16)
b3():
  %17 = add.wrap t1 %5 %6
  %18 = cast.wrap t0 %17
  %19 = load t0 %2
  %20 = add.wrap t0 %19 %18
  ret %20
}
```

Loop depth (B7): the edge `b2 -> b1` is a back edge, so `b1` and `b2` have depth 1. B1: group `%0`
has two parts (`%4`, `%9`) and moves: `%4` goes before the first non-slot instruction of `b0`,
`%9` is deleted and reads `%4`; group `%1` has one part at depth 0 and stays. B2: `%10`'s slice
operand gets `slice.ptr` of the new type `ptr const t0` (`%0` is a shared slice) before it. B2':
its one part is at depth 1, so it moves to the same place as `%4` and goes before it (an earlier
step's insertion). B3: `%5`,
`%6` form one group and move to directly after `%4`; `%6` reads `%5`. B4: in `b2`, `%16` has the
key of `%14`, which dominates it: it reads `%14`. B5 deletes `%15` and `%3`. Output, whole:

```
stave.ir 4 "x86_64-linux-v2" release opt
type t0 int u 64
type t1 int u size
type t2 bool
type t3 ref t0
type t4 ref t7
type t5 ref mut t0
type t6 ptr const t0
type t7 slice t0
fn @0 main.sum(t4, t4) -> t0 {
b0(%0: t4, %1: t4):
  %2 = slot t5
  %3 = slice.ptr t6 %0
  %4 = slice.len t1 %0
  %5 = sub.sat t1 %4 3
  store () %2 0
  br b1(0)
b1(%6: t1):
  %7 = lt t2 %6 %4
  cbr %7 b2() b3()
b2():
  %8 = addr.elem t3 %3 %6
  %9 = load t0 %8
  %10 = load t0 %2
  %11 = add.wrap t0 %10 %9
  store () %2 %11
  %12 = add.wrap t1 %6 1
  br b1(%12)
b3():
  %13 = add.wrap t1 %5 %5
  %14 = cast.wrap t0 %13
  %15 = load t0 %2
  %16 = add.wrap t0 %15 %14
  ret %16
}
```

### 10.9 Two slice params at one place (`--passes=base`)

Both groups move to the start of `b0`, after the slot. They are ordered by `s`: the group of `%0`
comes first although the first part in print order reads `%1`.

```
stave.ir 4 "x86_64-linux-v2" release checked
type t0 int u size
type t1 ref t3
type t2 ref mut t0
type t3 slice t0
fn @0 main.f(t1, t1) -> t0 {
b0(%0: t1, %1: t1):
  %2 = slot t2
  %3 = slice.len t0 %1
  %4 = slice.len t0 %0
  %5 = slice.len t0 %1
  %6 = slice.len t0 %0
  %7 = add.wrap t0 %3 %4
  %8 = add.wrap t0 %5 %6
  %9 = add.wrap t0 %7 %8
  store () %2 %9
  %10 = load t0 %2
  ret %10
}
```

Output (B4: the second `add.wrap` of the parts has the key of the first, which dominates it, and
reads it):

```
fn @0 main.f(t1, t1) -> t0 {
b0(%0: t1, %1: t1):
  %2 = slot t2
  %3 = slice.len t0 %0
  %4 = slice.len t0 %1
  %5 = add.wrap t0 %4 %3
  %6 = add.wrap t0 %5 %5
  store () %2 %6
  %7 = load t0 %2
  ret %7
}
```

### 10.10 The budget cut on `CAP` (decision only, `--limit cap=20`)

With `CAP` = 20, `main`'s budget is `20 - size0(main)` = `20 - 10` = 10. The candidates sort `h8`
`(8, 0, 1)`, `h8` `(8, 0, 2)`, `h9` `(9, 0, 0)` with `a_j` = 5, 5, 6; the prefix sums 5 and 10
fit, 16 does not. With the table's `CAP` all three are inlined and `S(main)` is 26.

```
stave.ir 4 "x86_64-linux-v2" release checked
type t0 int u 64
type t1 int s 32
main @2
fn @0 main.h8(t0) -> t0 {
b0(%0: t0):
  %1 = add.wrap t0 %0 1
  %2 = add.wrap t0 %1 1
  %3 = add.wrap t0 %2 1
  %4 = add.wrap t0 %3 1
  %5 = add.wrap t0 %4 1
  %6 = add.wrap t0 %5 1
  %7 = add.wrap t0 %6 1
  %8 = add.wrap t0 %7 1
  ret %8
}
fn @1 main.h9(t0) -> t0 {
b0(%0: t0):
  %1 = add.wrap t0 %0 1
  %2 = add.wrap t0 %1 1
  %3 = add.wrap t0 %2 1
  %4 = add.wrap t0 %3 1
  %5 = add.wrap t0 %4 1
  %6 = add.wrap t0 %5 1
  %7 = add.wrap t0 %6 1
  %8 = add.wrap t0 %7 1
  %9 = add.wrap t0 %8 1
  ret %9
}
fn @2 main.main() -> t1 {
b0():
  %0 = call t0 @1 1
  %1 = call t0 @0 %0
  %2 = call t0 @0 %1
  %3 = cast.wrap t1 %2
  ret %3
}
```

```
round 1
fn @0 size 8 closed 8 slots 0 level 0
fn @1 size 9 closed 9 slots 0 level 0
fn @2 size 10 closed 20 slots 0 level 1
site @2 b0 0 @1 9 budget
site @2 b0 1 @0 8 inline
site @2 b0 2 @0 8 inline
```

### 10.11 Identities (C2)

`t0` is `int u 64`. In one sweep `%1` reads `%0` (`x 0` of `add`), `%2` reads `%1`, so `%0`
(`1 x` of `mul`), `%3` reads `%0` (`x ones`, `ones` = 2^64 - 1), `%4` reads the constant `0`
(`x 0` of `mul`, column *k*), and `%6 = add t0 0 %5` then reads `%5`. `sub t0 0 %3` stays: `0 x`
is no row of `sub`, and it traps for every `%0` above 0.

```
fn @0 m.f(t0) -> t0 {
b0(%0: t0):
  %1 = add t0 %0 0
  %2 = mul t0 1 %1
  %3 = and t0 %2 18446744073709551615
  %4 = mul t0 %3 0
  %5 = sub t0 0 %3
  %6 = add t0 %4 %5
  ret %6
}
```

After `C*` (one round changes the body):

```
fn @0 m.f(t0) -> t0 {
b0(%0: t0):
  %1 = sub t0 0 %0
  ret %1
}
```

### 10.12 A param with one argument besides itself (C1b)

`t0` is `int u 64`, `t1` `bool`. `b1`'s `%2` gets 5 from `b0` and itself from `b3`.

```
fn @0 m.g(t0) -> t0 {
b0(%0: t0):
  br b1(0, 5, %0)
b1(%1: t0, %2: t0, %3: t0):
  %4 = lt t1 %1 4
  cbr %4 b2() b4(%3)
b2():
  %5 = add.wrap t0 %2 8993
  %6 = lt t1 %5 %2
  cbr %6 b3() b4(%3)
b3():
  %7 = add t0 %1 1
  %8 = mul.wrap t0 %3 31
  br b1(%7, %2, %8)
b4(%9: t0):
  ret %9
}
```

Round 1: C1 nothing (`b1` and `b4` have two edges); C1b replaces `%2` by 5 and `%9` by `%3`
(both edges into `b4` pass `%3`) and drops them with their arguments; C2 folds `%5` = 8998 and
`%6 = lt t1 8998 5` = 0; C3 makes `b2` `br b4()`; C4 deletes `b3`, the only block besides `b0`
with an edge into `b1`. Round 2: C1 replaces `%1` by 0 and `%3` by `%0`; C2 folds `lt t1 0 4` = 1;
C3 makes `b1` `br b2()`; C5 merges `b1`, `b2`, `b4` into `b0`, which ends `ret %0`. Round 3
changes nothing. After `C*`:

```
fn @0 m.g(t0) -> t0 {
b0(%0: t0):
  ret %0
}
```

### 10.13 Negated compares and branches (C2, C3)

`t0` is `int u 64`, `t1` `float 64`, `t2` `bool`. In `f` the `le` has one reader, the `not`: C2
makes it `gt` and the `cbr` reads it. In `g` the `lt` has two readers, so its `not` stays for C3,
which makes the `cbr` test `%2` with its targets swapped; C6 then deletes the `not`. In `h` the
float `lt` keeps its `not`; the float `eq` becomes `ne`.

```
fn @0 m.f(t0, t0) -> t0 {
b0(%0: t0, %1: t0):
  %2 = le t2 %0 %1
  %3 = not t2 %2
  cbr %3 b1() b2()
b1():
  ret 1
b2():
  ret 2
}
fn @1 m.g(t0, t0) -> t0 {
b0(%0: t0, %1: t0):
  %2 = lt t2 %0 %1
  %3 = not t2 %2
  %4 = select t0 %2 5 6
  cbr %3 b1() b2()
b1():
  ret %4
b2():
  ret 2
}
fn @2 m.h(t1, t1) -> t2 {
b0(%0: t1, %1: t1):
  %2 = lt t2 %0 %1
  %3 = not t2 %2
  %4 = eq t2 %0 %1
  %5 = not t2 %4
  %6 = and t2 %3 %5
  ret %6
}
```

After `C*` (one round changes each body):

```
fn @0 m.f(t0, t0) -> t0 {
b0(%0: t0, %1: t0):
  %2 = gt t2 %0 %1
  cbr %2 b1() b2()
b1():
  ret 1
b2():
  ret 2
}
fn @1 m.g(t0, t0) -> t0 {
b0(%0: t0, %1: t0):
  %2 = lt t2 %0 %1
  %3 = select t0 %2 5 6
  cbr %2 b2() b1()
b1():
  ret %3
b2():
  ret 2
}
fn @2 m.h(t1, t1) -> t2 {
b0(%0: t1, %1: t1):
  %2 = lt t2 %0 %1
  %3 = not t2 %2
  %4 = ne t2 %0 %1
  %5 = and t2 %3 %4
  ret %5
}
```

### 10.14 Floats (C2)

`t0` is `float 32`, `t1` `float 64`, `t2` `int s 8`, `t3` `bool`. `%1` rounds in `f32`: 1 +
2^-24 is a tie between 1.0 and its successor, and goes to the even 1.0 (`0x3f800000`). `%2` of
`-0.0` and `+0.0` is `-0.0`. `%3` is +inf. `%4` is a NaN and stays. `%5` clamps -1000.0 to -128,
`%6` sends a NaN to 0. `%7` compares a NaN: false. `%8` is the tie 2^24 + 1 between 2^24 and
2^24 + 2, rounded to the even 2^24.

```
fn @0 m.f(t1) -> t1 {
b0(%0: t1):
  %1 = add t0 0x3f800000 0x33800000
  %2 = min t1 0x8000000000000000 0x0000000000000000
  %3 = div t1 0x3ff0000000000000 0x0000000000000000
  %4 = div t1 0x0000000000000000 0x0000000000000000
  %5 = cast.sat t2 0xc08f400000000000
  %6 = cast.sat t2 0x7ff8000000000000
  %7 = lt t3 0x7ff8000000000000 0x3ff0000000000000
  %8 = cast.round t0 16777217
  %9 = cast t1 %1
  %10 = cast t1 %8
  %11 = add t1 %9 %10
  %12 = add t1 %11 %2
  %13 = select t1 %7 %4 %12
  %14 = cast t1 %5
  %15 = add t1 %13 %14
  %16 = add t1 %15 %3
  %17 = add t1 %16 %0
  ret %17
}
```

C2 folds every float op on constants in one sweep: `%9` = 1.0, `%10` = 2^24, `%11` = 16777217.0,
`%12` the same (`+ -0.0`), the `select` on false reads `%12`, `%14 = cast t1 -128` = -128.0,
`%15` = 16777089.0, `%16` = +inf; `%4` stays (its result is a NaN) and goes in C6 with `%6`,
both unread. `canon` keeps one type, `float 64`, now `t0`:

```
fn @0 m.f(t0) -> t0 {
b0(%0: t0):
  %1 = add t0 0x7ff0000000000000 %0
  ret %1
}
```

### 10.15 If-conversion (C3b)

`t0` is `int u 64`, `t1` `bool`. `pick` is a diamond with empty arms; `count`'s inner `cbr` is a
triangle whose arm adds 1 to the counter `%3` that the other edge passes unchanged; `sum`'s arm
on the `else` side moves a `mul.wrap` and subtracts.

```
fn @0 m.pick(t1, t0) -> t0 {
b0(%0: t1, %1: t0):
  cbr %0 b1() b2()
b1():
  br b3(%1)
b2():
  br b3(9297)
b3(%2: t0):
  %3 = or t0 9791 %2
  ret %3
}
fn @1 m.count(t0, t0) -> t0 {
b0(%0: t0, %1: t0):
  br b1(0, 0)
b1(%2: t0, %3: t0):
  %4 = lt t1 %2 %0
  cbr %4 b2() b3()
b2():
  %5 = and t0 %2 %1
  %6 = eq t1 %5 0
  cbr %6 b4() b5(%3)
b3():
  ret %3
b4():
  %7 = add t0 %3 1
  br b5(%7)
b5(%8: t0):
  %9 = add.wrap t0 %2 1
  br b1(%9, %8)
}
fn @2 m.sum(t0, t1, t0) -> t0 {
b0(%0: t0, %1: t1, %2: t0):
  cbr %1 b2(%2) b1()
b1():
  %3 = mul.wrap t0 %0 3
  %4 = sub t0 %2 %3
  br b2(%4)
b2(%5: t0):
  ret %5
}
```

Round 1, C3b: `pick`'s `b0` gets `%s = select t0 %0 %1 9297` and ends `br b3(%s)`; `count`'s
`b2` gets `%s = select t0 %6 1 0`, then `%7 = add t0 %3 %s`, and ends `br b5(%7)`: when `%6` is 0
the add is `%3 + 0`, which cannot overflow; `sum`'s `b0` gets the `mul.wrap`, `%s = select t0 %1
0 %3`, and `%4 = sub t0 %2 %s`. Round 2: C1 drops the joins' params, C2 makes `select t0 %6 1 0`
`cast t0 %6`, C5 merges each join into the block that branched. After `C*`:

```
fn @0 m.pick(t1, t0) -> t0 {
b0(%0: t1, %1: t0):
  %2 = select t0 %0 %1 9297
  %3 = or t0 9791 %2
  ret %3
}
fn @1 m.count(t0, t0) -> t0 {
b0(%0: t0, %1: t0):
  br b1(0, 0)
b1(%2: t0, %3: t0):
  %4 = lt t1 %2 %0
  cbr %4 b2() b3()
b2():
  %5 = and t0 %2 %1
  %6 = eq t1 %5 0
  %7 = cast t0 %6
  %8 = add t0 %3 %7
  %9 = add.wrap t0 %2 1
  br b1(%9, %8)
b3():
  ret %3
}
fn @2 m.sum(t0, t1, t0) -> t0 {
b0(%0: t0, %1: t1, %2: t0):
  %3 = mul.wrap t0 %0 3
  %4 = select t0 %1 0 %3
  %5 = sub t0 %2 %4
  ret %5
}
```

The loop test of `count` stays a branch: its `else` edge leaves the loop for a `ret`.

## 11. Memory passes (planned)

Nothing in this section is implemented, and no pass of sections 3 to 6 forwards, moves, or adds
a memory access. The rules bind every pass that will: a pass enters this file with its exact
text (so that two implementations print equal `opt` text), its argument in
[soundness.md](soundness.md) "Memory facts", and the gates of A7. The facts named O1 to O7 here
are those of [borrow-model.md](borrow-model.md) "What a pass may assume", not O1 and O2 of
section 7.

**A1. Licence.** A memory pass may assume the facts O1 to O7 and no other rule of
borrow-model.md, and only through the lemmas of soundness.md "Memory facts". Its analysis may
conclude less than the analysis there, never more.

**A2. What carries the facts.** The `prot` rows of a fn (checked-ir.md "Protection rows"), its
`slot` instructions, the `cell` line, and, with lane loops, their marker. No instruction carries
alias data. P2 keeps the rows of every fn through every phase.

**A3. Place.** A memory phase runs after `X`, on the merged and cleaned body (H1 of section 12). It
uses the facts of the fn's own params and slots only. The rows of an expanded callee say nothing
about the merged body, and no marker is left where the call was, so its facts are lost. The
caller's rows still cover everything that runs during its call, the expanded code included. The
phase sees the bodies as they will be compiled. A scope marker for an expanded call is added only
when a measurement shows what the loss costs.

**A4. Primitives.** No pass expands `intrinsic.copy_bytes` / `intrinsic.fill_bytes` or inlines
an allocator fn (`runtime.alloc`, or the module an `allocator` declaration names) into a fn
outside it. Today F8 gives this for `runtime.alloc`, `std.slice.copy_raw`, and
`std.slice.fill_raw`: they are known items that are not marked `inline`. Inside an allocator fn no pass reads a block as an allocation of its own.

**A5. A memory pass never**
- moves an access out of the call or loop whose scope justifies it;
- adds a load or a store, except where soundness.md "Memory facts" (uses 3 and 4) allows one:
  a load of bytes that are allocated and that no other thread writes, a store of bytes that
  are allocated and exclusive;
- replaces a 64-bit word by another one that only a compare shows equal (opt-rules.txt);
- removes a read that exposes an allocation (borrow-model.md M20: a read, in part or as lanes,
  of bytes that may hold a stored 64-bit word), unless a read that stays exposes the same
  words before it on every path. The other instructions that expose are calls and
  intrinsics, which are not removable (K2). So C6 and the rules of opt-rules.txt, which
  delete and fold instructions that only compute, change nothing that is defined;
- reads a capture, the environment param of a closure body, a word loaded from memory, or a
  call result as protected;
- moves a store across a trap source, or removes one because a trap follows, in a fn compiled
  for a GPU kernel, for wasm32, or for a C library; in any other build only for bytes of a `w`
  param or of a slot with no escape (O7);
- treats the `UnsafeCell` bytes of a `static` or of an `r` param as fixed.

**A6. Summaries.** Whether a callee keeps an argument is computed (soundness.md "Capture
summaries"), as a least fixpoint over the direct calls of the module, never taken from a type or
assumed by a rule of the language. A `call.ind` and a fn without a body keep every argument.
A summary speaks of the param's own word, not of the words stored where it points: a slot
that may hold a member of a root has none, and a call given its address is an escape.

**A7. Gates.** A memory pass has, besides the gates of section 9:
- **Premise**: a memory pass is right for executions without undefined behaviour only, and no
  tool checks a program against borrow-model.md, so each Behaviour case is free of it by
  construction. Equal stdout, stderr, and exit status of the programs built with and without the
  pass is what shows that this pass is right.
- **Aliasing corpus**: the Behaviour gate's cases include programs that alias on purpose, each
  with a legal twin: two words of one `&mut` tag given to one call; a `&mut` and a raw pointer
  to the same bytes; a param to memory that is not allocated, ended, or not writable; a pointer
  that leaves its allocation; a masked pointer; a pointer rebuilt from bits that left its
  allocation, with and without its distance added back to a pointer that kept the tag;
  a lane loop over overlapping sources; a
  `static` holding a `Mutex` or an atomic written during a call; a write under a `&` param
  inside and outside `UnsafeCell`; a write past the range of a `&` through a pointer made
  from it; a pointer kept by a callee and used after it returned. The
  twin with undefined behaviour is outside the premise and is not compared; the legal twin must
  give equal output at both levels.
- **Mutants**: per memory pass a fixed list of seeded faults, each killed: one per row D1 to
  D10 of the analysis it uses (a row dropped, an escape not recorded, a slot read as holding
  nothing), a missing in-bounds proof, a `prot` row read off a type, a store moved across a
  trap, a load added without O3.
- **Rows**: the `prot` rows of every case of the IR corpus are a golden.

For the fills of opt-loops.md section 7 the corpus is `tests/conformance/run/release_fill_*.stv` (the
legal twins; the others are not kept, as nothing compares them) and the faults are
`tests/mutants/fill.txt`. That pass reads no `prot` row and adds no load, so those two faults have no
place in it.

**A8. Order.** The first memory pass uses O1 and O3 on `r` params alone: the fact the removal
of checks already rests on. A pass that uses O2 (a `w` param: stores, bytes kept in a register,
summaries) is added only after a measurement on the bench programs shows its gain: counts of
executed loads and stores, and the C twins of the kernels with `restrict` against without.
The lane-loop expander rests on M25, not on this order.

## 12. The phases on the merged body

Each phase has a file with its exact rules: [opt-memory.md](opt-memory.md) (`mem`) and
[opt-scalar.md](opt-scalar.md) (`scalar`), [opt-loops.md](opt-loops.md) (`loops`), and
[opt-late.md](opt-late.md) (`late`, with H6 below). `site` is specified in H3 below. A phase
without rules there changes nothing. This section holds what they share.

**H1. Order.** On `x86_64-linux`, `aarch64-linux`, their feature levels, `aarch64-none`, `aarch64-macos`, and the Windows targets, in the last round, per body `f`:

    C* ; mem ; scalar ; loops ; (when loops changed the body: mem ; scalar) ; site ; H3

`C*` runs again after `mem` and after `loops`, each time only when the phase changed the body, with the
rules of section 5; `scalar` runs it itself, between its turns and at its end. Then `B` and `canon`, the bounds audit, and the late step (H6).
On other targets the order is `C* ; H3 ; B ; canon`. A phase is skipped when its switch is 0, when
the body cannot hold anything for it (`mem`: no `load` and no `slot`; `scalar`: no `cbr` and no
`switch`; `loops`: no edge to a block that is not stored later; `site`: no kept store call), or when
the body is switched off (H5). [N: a composition of functions of one body, of the input module, and
of the limits.] The run that keeps bodies in memory and the run that writes a canonical module after
every phase print the same text. So a phase orders what it reads by the place in the body, never by
the number of a value, a block, or a type; it reads no other body of the module; and what it knows of
callees was computed on the module `X` read.

**H2. Growth.** Before the first phase a body gets a budget of a quarter of its instructions plus 200.
Every phase that copies instructions takes what it copies from the budget and copies nothing that
no longer fits. The budget is not refilled.

**H3. The call-site store.** `runtime.panic.set_user_site` stands before calls that report the
place of their caller. The decision counts its rows as rows of an inlined fn, so `S`, `size0`, and
every other verdict are what they are when `X` expands it. When its own body, with its accepted rows
expanded, is one block without slots and ends in `ret`, an accepted row gets the verdict `site`: the
call stays through `X`, through the rounds before the last, and through all phases, and after the last phase each one that is left is replaced by
the cleaned body of the store, its param by the argument, on every target and whatever the switches
say. Else (the store of a GPU target has several blocks) the row is an `inline` row. A row that is
not accepted stays a call.

The phase `site` moves and drops these calls. The word they write is a field of the thread's block: `set_user_site` stores the
whole field, at an address made of `intrinsic.thread_block`, casts, constant sums, and `addr.field`, whose offset is that of the
field in the block's layout. What a call does to the word is computed on the module `X` reads: a fn reads it (before it stores
it), writes it, or neither, through its callees too; the address may pass to one-block fns that only load from it, store to it,
or give it back. `call.ind`, a fn without a body, a call into C and a change of stack read and write it. The phase does nothing in the whole module when
the store has another form, when the address of the field goes anywhere else, when a fn other than `set_user_site` computes with
the block's address as a number, or when the signal handler or the report of a failed check (`runtime.panic.trap`, `begin`) reads the word. In a body, a store that every way overwrites before a
read is dropped, a store that only some ways read moves to those ways (never into a loop it stood in front of), and a read behind a constant store is the
constant. At a `ret` the word counts as read, unless every caller stores it again before a read.

**H4. Types.** A phase adds no type while bodies are worked on. Before the first body the type table
gets, in type order, `ptr const T` and `ptr mut T` for each element type `T` of a slice type, then for
each field or element type `T` of every struct, tuple, and array type that is the type of a value. The vectors
of 16 bytes for section 9 of [opt-loops.md](opt-loops.md) come between these two groups.
`canon` drops what no body uses.

**H5. A refused fn.** The bounds audit reads the module after `canon`. When it refuses fns, the
optimizer runs again on the input module with every switch of H1 off for these fns only. Inline
decisions do not depend on the switches, and after `X` bodies are independent, so no other body
changes. When the audit refuses again, all bodies run with the switches off; when it refuses that
module too, the compiler stops with an internal error (exit 3). Only the last round runs again: the rounds before it have no
phases, so the module they leave is the same. `--timings` then has a line
`opt again` with the number of fns whose switches were off in the last run. With `strict=1` the first refusal is the error, and
the IR verifier reads the module before the audit does. `--dump=off` lists the fns whose switches were off in
the last run. `stave ir opt` runs once and refuses what the audit refuses; with that list as `--off LIST` it switches the same fns
off and prints the texts of the compile.

**H6. The late step** runs behind the audit, on `x86_64-linux`, `aarch64-linux`, their feature levels, `aarch64-none`, `aarch64-macos`, and the Windows targets: it applies what the
audit proved, then splits and combines, and deletes what nothing reads any more ([opt-late.md](opt-late.md)). `split` lets the readers of the pointer and the length of a made slice read what it was made of. `share` makes the address of an element that is an aggregate once. `combine` joins loads: a tree of `or`, `xor`, `add`, and `add.wrap` in one
block whose leaves are 2, 4, or 8 loads of `u8`, each used once, widened, and shifted to a byte of its own (`shl`, `shl.wrap` by
a constant multiple of 8), and which covers the lowest bytes without a gap, becomes one load of that width when the addresses
are consecutive, going up (or down: then a `bswap` follows) with the byte, and nothing from the first load to the root may write.
Then it writes a `vec.lookup` of 8 or 16 byte lanes whose indices are loaded from a static as a `vec.permute`: every index byte is below
the lane count, the static holds no refs, no other static points at it, and in the whole module its address only reaches address rows and loads.
`--dump=opt` and `stave ir opt` print the module before the late step, the form the audit accepts; `--dump-phase=proved` prints the one in which
only the proofs are applied (checks gone, operations wrapped), and `--dump=late` and `--dump-phase=late` print the one behind the whole step.
The IR verifier reads the module after it. `stave ir build` on a text of
level `opt` runs the late step too, without proofs when the audit does not accept the text.

**H7. The texts between.** `stave ir opt --dump-phase=PHASE` prints the canonical module in which every body of the last round
stopped behind PHASE. A body that does not run a phase stops as it was in front of it, and no other body is
touched, so a body that a phase leaves alone has the same text on both sides of it, up to the numbers of types. A stopped body keeps its calls of the call-site store:
`clean` writes them (H3). The stops, in order:

| PHASE | Stands behind |
|---|---|
| `tidy` | the first `C*` |
| `load`, `load2` | the known values of `mem`, the loads they replace gone. No `C*` ran: the address of a load that is gone, and blocks made in front of loops, are still there |
| `slot`, `slot2` | the removal of the slots nothing reads, with their stores. No `C*` ran |
| `mem`, `mem2` | `mem` and its `C*` |
| `scalar`, `scalar2` | `scalar` |
| `unroll`, `unswitch`, `hoist`, `loops` | each part of `loops` (copies of a loop with few trips, a loop per side of a test that does not change, code moved in front of a loop, a copy of a loop behind tests of its lengths, blocks of 16 bytes) and its `C*` |
| `site` | `site` and its `C*` |

A name with a 2 is the second run of `mem` and `scalar`, behind `loops`. On a target without phases every stop has the text of `tidy`.

**H8. Dead fns** (`be.reached`). `stave build --release` of a program for x86-64 or AArch64, and `stave ir build` of its release text, then leave out every fn
that nothing left can reach: mostly fns whose every call was inlined. What stays is `main`, the exports, the fns the
image's own stubs call (start, trap, signal handler, thread start; on macOS `runtime.start.macos_entry` and `macos_signal`, on Windows `windows_entry` and `windows_fault`), and every fn that a fn which stays names, in a call,
as a value, or behind `copy_bytes`, `fill_bytes` and `cpu_init`. Statics name no fn. A Linux program in which only
unreached fns call C keeps the first of them, because its runtime was built to start under libc. A Linux program that calls no C and in which
only unreached fns hold `intrinsic.dl_open` keeps the first of those: its runtime was built with `link_dynamic()` not 0, so the image
has to stay a `dl_open` binary ([intrinsics.md](intrinsics.md)). No fn that stays changes, and none gets another row. `--dump=opt` prints the module before this step, so its text also has the fns left out, and the map
([a64-map.md](a64-map.md)) has no record for them. A debug build, `stave test`, and
`--all-fns` ([cli.md](cli.md)) keep every fn of the module. A wasm32 build leaves out what no root reaches in every mode
(`wasm.module`), except with `--release --all-fns`. The host part of a `gpu-sm86`
program is a release x86-64 program in both modes, so it goes through this step in a debug build too.
