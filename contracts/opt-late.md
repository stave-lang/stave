# Late step

Part of [opt-passes.md](opt-passes.md), section 12, H6: what runs behind the bounds audit of an
`x86_64-linux` release build, and the rules the audit has at level `opt` only. Files:
`compiler/ir/src/bopt.stv` (rules), `compiler/opt/src/late.stv` (order), `prove.stv` (proofs),
`combine.stv` (byte loads), `split.stv` (fat values). `shuffle.stv`, which turns a lookup in a constant
table into a permute for `x86_64-linux` and the AArch64 targets, is described in H6 only. The switch is `late` (`late=0`: the audit runs,
nothing is applied).

## 1. Rules of the audit at level `opt`

The audit asks, for an access or a `check.bounds` at the place `P`, whether `t < n`, where `t` and
`n` are a value or a slice length plus a constant. The facts are those of every level: tests on
dominating edges, checks and trapping arithmetic that ran before `P`, types. Only when these do not
answer, a fn body of level `opt` is asked further, in this order.

**L1. Loads of one address.** Two loads that no write separates give one value. The fact may be
about any of them that dominates `P`, not only about the first one. The nearest 64 loads of the
address are looked at, those before the load in question first, and at most 8 that dominate are tried.
Not used inside a body the audit reads as an inlined callee.

**L2. A counter that falls.** `t` is a block param `v` plus a constant. The claim holds at `v` when it
holds for the value each edge into the block passes. An edge out of a block that `v`'s block
dominates may pass `v` itself plus a constant `<= 0`: then it holds by induction over the steps of
the loop, because the sum is not a wrapping one.

**L3. Difference.** A trapping `d = sub x y` that dominates `P` ran, so `d = x - y` without wrap.
With `t = y + a`, `n = x + b` and a proof of `d >= a - b + 1` at `P`, `t < n`. Only `sub` counts, not
`sub.wrap`; at most 64 per body, in stored order.

**L4. Sum.** `t = (x + y) + a` where the sum is a trapping `add`: with `y <= h` it is enough that
`x + (h + a) < n` by the facts or by L3. Both operands are tried as `y`.

**L5. Range.** Each int value has a range: that of its type, narrowed by its definition when both
operands have ranges (`add sub mul shl shr and or xor div rem`, `select`, int casts, bit counts), and
at a place by the facts that hold there. A `.wrap` result has the exact range only when the exact range
fits the type, else that of the type. `t < n` when the upper end of `t`'s range is `< n`.
A range is computed when it is asked for, once per value, the operands of a definition before the
definition; a block param has the range of its type. A value the facts put above `t` counts with the
range its definition gives from the types of its operands alone.

**L6. Raw pointers through block params.** An access through a raw pointer that is loaded, returned
by a call, or cast from a constant int is the program's own claim (`unsafe`), as before. A block
param of pointer type counts as one when every value that reaches it, through pointer casts, is such a
pointer or another such param. A param of the entry block, a slot address, and every address made
from a safe value among the arguments of any edge make it none.

All searches have a limit on steps; when it is reached the answer is no.

## 2. Proofs

Behind the audit of a body, on the same facts, `prove` looks at each `check.bounds` and each trapping
int `add`, `sub`, `mul`, `shl`:

**P1.** A check is proved when the audit would accept an access in its place without it, that is from
the facts that hold right before the check. L1 is used only when the audit of the body needed it.

**P2.** An operation is proved when the exact result fits its type (`shl`: when the amount is less
than the width):
- from the ranges of its operands at its place (L5); `mul` by `c` so asks `x <= max / c`;
- `add x c` when `x + c <= y` for a value `y` of a type no wider, by the facts or by L3 with a
  difference `y - x`;
- `sub x y` when `y + min <= x` by the facts, where `min` is the least value of the type.

**P3.** Nothing is applied while a body is looked at. A proof at `P` uses only facts of instructions
that ran before `P`, so the proofs of a body hold together: by induction over the instructions an
execution runs, the first one whose trap is removed though it would fire cannot exist.

**P4.** Then proved checks are deleted, and proved operations become their `.wrap` form, without a
site. `neg` and `shr` have no `.wrap` form and keep their checks. Which programs trap, where, and with
what report does not change.

**P5.** The audit takes a trapping `add` as the evidence that a sum is exact, so it cannot read the
module with the `.wrap` forms. With `strict=1` it reads the module once more after the checks are
deleted and before the first `.wrap` is written; a refusal is an internal error (exit 3) of the
stage `late`.

A text of level `opt` the audit refuses (`stave ir build` of a hand-made text) gets no proofs.

## 3. Combined loads

**C1.** The root is an `or`, `xor`, `add` or `add.wrap` of an unsigned type of 16, 32 or 64 bits. From
it a tree goes through the same operations, `shl` by a constant multiple of 8, and unsigned casts that
do not narrow, down to `load`s of `u8`. All nodes are in the block of the root and all but the root
have one use. A constant 0 as an operand of a join is left out.

**C2.** The tree is combined when it has 2, 4 or 8 loads, the places `0 .. n-1` of the result get one
load each, and the address of the byte at place `k` is `p + k` for all `k`, or `p + n-1 - k` for all `k`.
Addresses are a base value, an index value, and a constant.

**C3.** No instruction between the first of the loads and the root may write memory, take part in
another thread's order, or call. A trap may stand between: the combined load is made at the root, where
all byte loads have run, so nothing is read that the program did not read and no report changes.

**C4.** The result is a cast of the address of the lowest byte, one `load` of 2, 4 or 8 bytes that
needs no alignment, `bswap` for the second form of C2, and a widening cast when the type of the root
is wider. The number of rows of a body only falls. No type is looked up by a later step in stored
order, so the new types are appended.

## 4. Strings of the image

Behind the late step the x86-64 back end writes a string literal only when an operand of a live
instruction, a target argument, or a static names it. The numbers of the strings do not change. Code
that names a string that was not written is an internal error.
