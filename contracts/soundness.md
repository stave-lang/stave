# Contract: soundness arguments of the static rules

One short argument per rule whose failure would let an accepted program misbehave: what the rule
assumes, what it guarantees, and what would break it. These are arguments, not machine-checked
proofs. A change to a rule changes its argument here in the same commit; a rule with no argument
that still holds is not ready.

## Integer arithmetic: a result is exact or the program traps

**Claim.** Let `e` be an expression built from integer values with the trapping operators
`+ - * / %`, unary `-`, lossless `as`, and comparisons. Evaluating `e` either traps or gives the
value of the same expression over the unbounded integers.

**Argument.** By induction on `e`. A leaf is its own value. For an operator, the operands are
exact by the induction hypothesis; the operator computes the exact result `r`; it returns `r` when
`r` is a value of the result type and traps otherwise (`/` and `%` also trap on a zero divisor). A
lossless `as` changes the type, never the value. A comparison of exact values is exact.

**Use.** On a path with no trap, a contract clause over such expressions means what it says in
ordinary arithmetic. The prover may treat an integer node as the mathematical value under its
type, and a reader of `requires` / `ensures` needs no knowledge of machine widths beyond the type
ranges.

**Not covered.** `+% -% *% <<%` (wrap), `+| -| *|` (saturate), `as% as| as? as~`, floats, and
bit operations: each is a function of the operand bits, exact in its own sense, but not the
unbounded-integer operation of the same name. A rule that reads one of them as arithmetic needs
its own argument.

## Removed checks: the first failure

**Claim.** Removing every check that has an accepted witness does not change the behaviour of any
execution.

**Assumptions.** A witness is accepted only by the witness checker (`checked-ir.md`), which
re-derives each step from the function's IR and from certified summaries of its callees. Every
fact a witness cites is established earlier in the same execution: a branch taken, a check that
stayed, a check that was removed with its own witness, or a call that returned (its callee's
`ensures` rows, and its `requires` rows, which held at the call or the callee would have
trapped). One kind of fact rests on the memory model instead: two reads of an int field behind a
`&` parameter of the running function (T not `UnsafeCell`; a direct load, or a getter call) give
one value (`Field` nodes, checked-ir.md "Bounds checks"). It holds because nothing writes those
bytes while the call runs: safe code cannot (a `&mut` to them would conflict with the live `&`,
E0501; a private field such as `Soa.len` is written only by `&mut self` methods), and such a write
by unsafe code is undefined behaviour (LANG.md §3, the protected `&` param; borrow-model.md M21,
M23: the tracking interpreter reports it as `write-under-shared`). So the claim holds for every
execution without undefined behaviour; one with it has no meaning to keep.

**Argument.** Suppose some execution of the program with checks removed differs from the
execution with all checks kept. Take the first removed check, in execution order, that would have
failed. Every fact its witness cites comes from an earlier point; all earlier removed checks
would have passed (this one is the first to fail), and kept checks and returned calls behave as
in the checked program. So every cited fact holds, the chain holds, and the check passes: a
contradiction.

**Recursion.** The argument orders checks by time, not by the call graph, so a function may use
its own `ensures` after a recursive call returns: that call's checks ran earlier. Nothing is
claimed about a call that does not return (partial correctness).

**What would break it.** A witness accepted by code other than the checker; a write behind a
`&` parameter outside an `UnsafeCell` that the memory model allows (a `Field` fact would be stale); a summary row not
certified against the callee's own IR; a fact taken from a point that does not dominate the
check; an unchecked entry reached by a call whose proof covered only some conjuncts of the
callee's `requires` (acceptance is all or nothing for that reason).

**Built from IR text.** A module loaded from IR text (`stave ir build`, `run`, `opt`; checked-ir.md
"Loading") carries its summaries as `claim` rows, and the text holds no witness section. Until it
does, the bounds audit trusts the loaded rows as certified: they are not re-derived from the
callee's IR, so the "summary row not certified" case above is open there, and a forged row can let
an access without a check pass the audit. The claim holds for such a build only when its rows are
the ones a compiler printed. A text at level `opt` is not audited at all (the release passes
inline the calls and params the audit reads facts from): building from it trusts the text as the
output of the release passes, whose own gates (opt-passes.md "Gates") are what establish it.
Building from source is unaffected.

## Overwritten values: loans are read after the statement

**Claim.** When a statement ends the value of a place and reports no live loan of it, no
reference into the ended value is used after the statement. The statements are the assignments
to a place that holds a value (`p = e`, `p.f = e`, `*q = e`).

**Assumptions.** The origin set of a local at a point holds the loan of every borrow its value
may hold there. A loan is live after a statement when a local that is used later holds it in the
state after the statement. A statement writes its destination last, after its operands are read
(the result of a call is written by a statement of its own).

**Argument.** The check must read the state after the statement. In
`x = H.{ s: x.name.as_str() }` nothing that is used later holds the borrow of `x.name` before
the statement: only the operand holds it, and the statement consumes the operand. After the
statement the new `x` holds it, and the assignment has dropped the old `x.name`. The state
before the statement cannot show that holder.

Reading the state after it is enough. The old value ends at the statement. A reference into it
does harm only when it is used later, and a reference used later is held by a local that is live
after the statement. The set of that local in the state after the statement holds the
reference's loan: the statement leaves the set of every other local as it is or adds to it, and
the set of the destination is that of the new value. So the loan is among the loans the write is
checked against, and the write conflicts with it.

The other statements that end a value give no local a new value that the state before them does
not show. A drop and the end of a local's storage give no value at all. A move out of a place is
a read of an operand: a loan in the value it makes came through an operand of the same
statement, and an operand's local is live at the statement. These are checked against the loans
live at the statement. The end of a statement's temporaries is such an end of storage, placed
after the statement's write: a borrow of one that the destination took is live there, so a
temporary kept past its statement conflicts (E0501 `temporary`).

**Not claimed.** A destination that is never read again may take a borrow of its own old value:
no reference is used. A destination with drop glue is read by its drop: the drop of the old
value is a statement of its own before the write ("Drops: one schedule" below), and the scope
end drops the new one.

**What would break it.** A statement that ends a value and gives a local a new one without this
check. A transfer function that leaves out of the destination's set a loan the new value holds.
Reading the loans live after a statement from the state before it.

## Loans through a redefined pointer: the place names the new pointee

**Claim.** Take a loan L of a place `x.π * ρ`, made through a `&mut` or `&` pointer held at
`x.π`, and an access at a point where every path from L's creation to that point redefines `x`
entirely. Then no use of a reference L stands for can conflict with the access through L's
place. The loan stays live and keeps everything it carries live, but the access is not checked
against it. So `for .. { let p = a.alloc(..); ps.push(p); }` reborrows each new `*p` while
`ps` holds the earlier ones.

**Assumptions.** A redefinition is a whole assignment to `x` or the end of its storage
(`check::stmt_def`): a `let` in a loop body, `x = e`, a pattern binding, the end of the
iteration's scope. A borrow carries its loan, the origins of the pointers it reborrows through
after the last `&` one, and that one's (stave-borrow `loans`, **Contents**). So the value
holding L also holds the loans that made the pointer at `x.π` when L was made, back to the
local or param it came from.

**Argument.** L stands for the memory reached from the pointer `p0` that `x.π` held when L was
made. After the redefinition `x.π` holds another pointer, and the place names the memory
reached from that one. The new value can reach `p0`'s memory only in these ways:
- From `p0` itself, taken out of `x` before the redefinition. A move of `x`, a `&mut` of `x`
  or of a part on the way to `x.π` (`mem.swap`, `mem.replace`, a callee given `&mut x`) are
  deep accesses above L, so they conflict with L while it is still bound to the old value. A
  `&mut` pointer is not Copy. A `&` one may be copied, but a loan made through a `&` conflicts
  only with writes and `&mut` borrows through it, which are E0503.
- From a value that holds L: the reborrow itself, kept in a vector, an `Option`, or a view.
  Taking it out moves it (the holder no longer has it), or reborrows through the holder, which
  makes a loan of the holder's place. The new `x` carries that loan, so the holder stays
  borrowed while the new `x` is used.
- Through the original lender: it is still borrowed by the loans L carries, so a new borrow of
  it conflicts there (`p = &mut x` again after `ps.push(p)`).

In each case one usable path to the memory remains, and the loan on that path is checked.

**Not claimed.** Nothing is claimed for a loan whose first dereference is a raw pointer
(Copy, and aliasing through it is the unsafe code's obligation). Nothing is claimed for a root
that is a closure capture or a static, or when the redefinition the checker does not see
happens through a pointer to `x` or by a write to a field of `x`: such a loan keeps its
conflicts. A loan made in the statement of an access that comes after that statement's
borrows (its write, the drop the write stands for) also keeps them. A path that reaches the
access without the redefinition keeps the conflict: a pointer reborrowed twice without being
redefined between is still E0501.

## Stores of a call: the result does not depend on order

**Claim.** Applying the stores of one call until nothing changes ends, and the sets it ends at
do not depend on the order of the params, of the entries of a clause, or of the steps.

**Assumptions.** A call has one store per target param with a clause. With `P` the set of the
target argument and `S` the union over the clause's entries of the set of the source argument
(`from q`) or of what the views it borrows hold (`from copy q`), the store is the rule: every
local view in `reach(P) ∪ reach(S)` holds `S`. One view may leave out a loan of a place of its
own local that overlaps the place it is reached by, unless `S` holds a loan made through a
pointer with that loan. Every read is monotone in the state: larger sets give a larger `P`, `S`
and `reach`, and leave out fewer loans (which loans may be left out is fixed by their places). A
step only adds atoms. A borrowed local is read by its set at the call once a store has grown a
local in the body, and by what it held when it was borrowed before that; a loan in `P` or `S` is
live at the call, so its place has only gained atoms since, and the change of reading adds atoms
like a step.

**Argument.** The state is a finite family of sets over a finite set of origin atoms. A step
replaces the state `x` by `x ∪ f(x)` for one rule `f`. Each step that changes the state adds an
atom, so there are at most (sets × atoms) of them: the loop ends, in a state closed under every
rule. That state is the least closed state above the start. Let `y` be closed and above the
start; if `x` is below `y` then `x ∪ f(x)` is below `y ∪ f(y) = y`, so every state the loop
passes through is below `y`. Two orders end at closed states above the same start, each below
the other: the same state.

**Use.** A verdict does not change when a signature lists its params, or a clause its sources, in
another order. A `from copy` source and a `from copy` result are read from the end state, and
each store is checked against it: they see the stores of the same call, whichever param they
belong to.

**What would break it.** A rule that removes an atom. A read that gets smaller when a set grows.
A `from copy` source or a result read before the loop ends. A bound that stops the loop early.

## What a caller may assume about a storing call comes from the signature only

**Claim.** A local view that a store of a call reaches keeps the loan it is reached by. After
`set_link(&mut l, &mut b)` with `fn set_link(l: &mut Link from q, q: &mut Pick)`, `b` holds the
loan of `&mut b` and stays borrowed for as long as it is used. No rule that looks at the form of
the argument (a borrow expression, a temporary, a named pointer) may leave that loan out.

**Assumptions.** A call is checked against the callee's signature, never its body. A callee may
store through a param that the clause of a `&mut` param names without `copy`, when that clause
covers the value; the value may hold the origin of that same param.

**Argument.** Take two bodies for the signature above. The first is `l.to = q;`. The second
moves `q` into a by-value argument of a helper that returns two pointers into `*q`, and stores
one through the other: `*q` then holds a pointer into itself. Both fit the callee rules (the
clause of `l` names `q` and covers its origin). A rule that reads the signature and the form of
the arguments gives one verdict for both. If that verdict leaves the loan of `&mut b` out of
`b`, then after the second body no local holds the loan once `l` is dead, and a write of the
part of `b` that `b` points to is accepted. So `b` holds the loan. A local that holds a `&mut`
loan of itself conflicts with every later use of itself, which is the cost: the first body
would have allowed those uses.

**What would break it.** A caller rule that reads a callee's body, or leaves a loan out because
of how the argument is written. Accepting a use of `b` after the last use of `l` needs a promise
in the signature that the callee keeps the source pointer whole and stores nothing made from it.
`from copy q` is not that promise: it names what `*q` holds, so a callee under it may not keep
`q` at all. A promise about values that hold the origin of `q` is not enough either: once the
pointer is in a view, an exchange returns it by value with the origin of that view's content,
the one `from copy` names, and a rule that follows the origin of `q` no longer sees it.

## Operands: a move is checked where it is evaluated

**Claim.** In an accepted program no operand of an expression reads, borrows, or moves a place
that an earlier by-value operand of the same expression moved.

**Assumptions.** The lowering evaluates the operands of a call (the receiver first), a literal,
an operator, `select`, and `p op= e` left to right, each to a value, and a nested call or borrow
of an operand before the operands after it. A by-value operand that is not Copy ends the bytes
of its place when it is evaluated (M9, M15).

**Argument.** The borrow CFG makes the move of every by-value operand that has operands after
it a statement of its own, at the operand's position, into a temporary the expression consumes
at its end. The statements of the later operands (nested calls, borrows, closure captures,
reads) and the expression's own statement come after it in the CFG, so each is checked against
a state in which the place is moved: a use of it or of a part of it is E0502, as for a use in a
later statement. Within one statement the operands are checked in order against the moves of
the ones before them, so two operands of one rvalue never share a moved place either.

**What would break it.** An expression kind whose operands the builder takes without this step;
a lowering that evaluates operands in another order than the CFG; a Copy operand treated as a
move (it reads its bytes where it stands and leaves them).

No operator moves an operand: the type checker accepts an operator only on operands that are
Copy where it is used (E0422 case `operand`; a bound `T: Add` without `Copy` is rejected), and
an operator trait is implemented only for Copy types (E0422), so the CFG takes every operator
operand as a copy and `p op= e` overwrites a value without drop glue.

## Reads: a place is accessed where it is evaluated

**Claim.** In an accepted program every load of a place happens at a point where the checker
made an access of that place: under the loans live there, against the moves made before it, and
as a use of every reference the place is reached through.

**Assumptions.** The lowering loads a by-value operand where the operand is evaluated, before
the operands after it (the operands of the section above, the fn value of a call through one,
a by-value receiver, both sides of a comparison, both ends of a range). It loads the value an
`if`, `while`, value `if`, `&&`, `||`, or guard branches on, and the range a `for` counts
through, where that value is evaluated.

**Argument.** Accesses and uses come from statements only: a branch of the CFG has no operand.
The builder makes the read of every such value a statement at the position of the load. An
operand that has an operand or the activation of a `&mut` receiver after it is copied into a
temporary there, which the expression consumes (the same step that makes a move, above); a
value that only decides a branch, a check of a clause, and an index are read by a statement of
their own (`Builder::read_here`). So a `&mut` of the place that is live at the load meets the
read, also when its last use is a later operand, and a reference whose last use is a condition
is live up to it. The reverse error is excluded as well: nothing the operand was read through
stays borrowed past the load on its account.

**What would break it.** A value the builder evaluates and takes into no statement (an operand
dropped after `Builder::read`); an expression kind that keeps a place as an operand of its
final statement across the evaluation of a later operand; a lowering that loads at another
point than the CFG reads.

## Drops: one schedule for the checks and the code

**Claim.** Every drop the generated code runs in a checked body is a drop the checks read: a
use of what the dropped value borrows (E0501), and a call of its drop glue at that point for
the lock-rank and join rules (E1405, E1406) and for the types a body drops.

**Assumptions.** A body's drop schedule (stave-sema `drops`, contracts/lang-details.md
"Drops") has one row per drop: point and owner, an owner naming one value (a temporary by its
statement and the first and last token of the expression whose value it holds, computed from
the syntax by both sides; two values of one statement never share them, and the lowering fails
the build when two values it makes do). The builder of the borrow CFG makes each row
together with the drop statement it stands for, in one function, and makes no drop statement
elsewhere; for a write through a dereference the assignment statement stands for the drop of
the old value (it uses the pointer, and the lock check reads it as a drop). The lowering emits
a drop only through one function, which fails the build when the schedule of the body has no
row for the point, the owner, and the outermost constructor of the dropped type (an instance
is checked against its definition's schedule, whose keys are nodes and tokens of the source),
when a drop emitted before already consumed that row, or when the drops of one scope end,
statement end, or exit are emitted in an order the rows of that point do not have. In the
other direction, when a body is lowered every row of its schedule in code the CFG reaches must
have been decided by that function's callers at its point (emitted, or left out because the
owner holds no value there or the type of that value has no drop glue in the instance): a row
never decided fails the build. A statement lowered more than once (an `ensures` clause, at
each return) is checked per copy, both ways. Code after a trap the lowering knows runs (an
index out of a constant length) is lowered as after a run-time trap, into a block nothing
reaches that the post-pass deletes, so no row is excused for it. A `const` has a type without drop
glue (E0413), so reading one in place makes no owner in either.
Which parts a moving pattern ignores, in what order, and what a type's drop glue runs, in what
order, are each one function called by both.

**Argument.** A drop without a row cannot be emitted. A row exists only with its statement, and
the checks read statements: the loan check takes a drop as a use of the dropped local, the lock
check takes it as a call of the glue of its type while every other local that may hold a guard
is counted, and the guards inside the dropped value are counted for each step of the glue
that runs before the glue reaches them. Whether the drop runs is the owner's init bit in both:
the CFG keeps a temporary on the drop list from the statement that makes it to the statement
that moves it out, so an exit taken between an operand's evaluation and the expression that
consumes it drops it; the lowering holds it as an owner over the same interval. The checks are
then conservative in one direction only: a drop statement for a value that was moved on this
path does nothing in the code and is at most a use the code does not make. It uses nothing a
loan check reads, because a local moved whole holds the empty origin set until it is written
again. The value took its borrows along: into the destination, into a callee's declared
stores, or nowhere (a callee param without a `from` clause keeps nothing past the call). The
local itself is not read (E0502 is judged on the moved marks, not on the sets), and no loan
of it is live across the move (the move conflicts with one). Where the local is moved on some
paths only, the join of the sets is the set of the other paths, and that is what the drop on
them reads.

**Not claimed.** Bodies the borrow checker does not build (const and `static mut`
initializers) have no schedule and are not compared.

**What would break it.** A drop emitted by code that does not ask the schedule (the one
function refuses a drop nobody asked for). A row added without its statement. A statement the
checks read as something weaker than a use of the value and a call of its glue.

## Destructors: a drop reaches what the value references

**Claim.** When a drop runs a destructor that can reach a borrow, no reference made through the
dropped value's references is used after the drop. Such a drop is a deep access of the
dropped place.

**Assumptions.** A destructor is `drop(&mut self)` of an ADT with a `Drop` impl. It can read and
write through every `&mut` and read through every `&` the value holds. The borrow CFG keeps
one answer per dropped type, `Body::deep_drop` (stave-borrow `Tys::drop_reaches_refs`). That
answer is yes when the drop glue reaches, through fields, enum payloads, tuple and array
elements, and type arguments, an ADT with a `Drop` impl whose type is ref-like. It is also yes
for a view-bounded param that is not Copy and for an unknown type. A type that is not ref-like
holds no reference, so its destructor reaches only its own storage.

**Argument.** A shallow drop conflicts only with loans of the dropped place and of places in its
own storage. A reborrow `&mut *w.r` is a loan of a place below the dereference of `w.r`, so a
shallow drop lets it pass, while `W.drop` writes `*w.r`. A deep drop conflicts with every live
loan of a place below the dropped one, except below a `&`. There the destructor can only read,
and no `&mut` loan is made below a `&` (E0503). The drop statements are the ones of the
schedule: scope ends, exits, a statement's temporaries, the parts a pattern ignores, and the
old value of an assignment. An assignment through a dereference stands for its old value's drop
and is checked as that drop too. At a return the exit's drops come after the `Return`
statement, so the returned value no longer counts as live there. The loans the returned value
holds are checked against each deep drop of that exit, because the destructor runs while the
caller already holds the result.

**Not claimed.** A destructor reaching memory through a raw pointer field is the unsafe code's
obligation. The drop of a moved value runs nothing and is no access.

## Whole moves: no value is left with a moved-out part

**Claim.** In an accepted program a place is either wholly initialized or wholly moved-out:
no drop, destructor, read, or later move sees a value with a moved-out part.

**Assumptions.** Every by-value use of a non-Copy place is built by one CFG builder step
(`move_out`, through `op_of_place` for operands and receivers and `bind_name` for pattern
bindings of `let`, `match`, and `for`). A pattern that binds a non-Copy part by value reads its
parts into the bindings, drops the parts it does not bind (the same list in the CFG and in the
lowering, "Drops: one schedule"), and then moves its source as one value
(contracts/lang-details.md "Whole moves").

**Argument.** Outside a pattern, a by-value use of a place with a field, tuple, or payload
projection is E0504 case `part`; a projection through a reference, an index, a capture, or a
static is E0504 already. Inside a pattern the bindings read parts and the source moves whole,
and the source itself must be a whole value by the same step; a pattern names a field once
(`P.{ a: x, a: y }` is E0105), so each part has one sub-pattern and one owner. A value whose type has an
`impl Drop` is not taken apart at all (case `drop`): its destructor gets every part. So every
move operand names a whole local or temporary, the checker's move state is one bit per local,
and a write of a part of a moved local is E0502. What is moved-out is always a whole value, and
a whole value is dropped or read only when it is initialized.

A generic body is checked once and run as its instances. Whether a pattern binding takes a
non-Copy value by value is decided by the type checker on the definition's types (a type
parameter without a `Copy` bound is not Copy), and both the CFG builder and the lowering of
every instance read that answer. So where the checked body moves a value and ends the parts
its pattern ignores (a lock guard released for the rank rule, a borrow ended), every instance
does, also one whose type argument is Copy.

**What would break it.** A by-value use built without `move_out`; a pattern whose ignored parts
the lowering keeps in the place; a stage that decides from the instance type whether a pattern
moves; `p.read()` of a part (unsafe: its obligation).

## The type of a value: one answer for every stage

**Claim.** The borrow checker judges each value (Copy or moved, with drop glue or without, what
it borrows) on the type the type checker gave it, and the lowering builds a value of that type.

**Assumptions.** A chain's node has the type of its last step only. For a step in the middle
that makes a value the type checker records the type with the step's target: the value of a
struct literal, of a variant constructor, and of a variant without payload; the result of a
built-in, which for `select` on a `bool` is its operands' type. A call's result type is its
signature's under the recorded generic args, a fn value's is in its fn type. The CFG builder
and the lowering read these and infer nothing from the operands.

**Argument.** An unknown type counts as Copy and as having no drop glue, so that a body with a
type error reports nothing more. A value of a body without type errors must therefore never
have one: its parts could be moved out unseen, and a borrow of it could outlive its drop. Every
temporary the CFG builder makes for a value goes through one step, which fails the body as not
checked (an internal error, the program is not accepted) when the type is unknown. A variant
without payload whose enum has drop glue is a temporary with drop glue, as a constructor's value
is; one without drop glue is a constant, and a borrow of it makes a temporary, as of any value.

**What would break it.** A stage that computes such a type for itself (inferring a literal's
generic args from its field values gives no answer where a field value is coerced, and ignores
written args), a step form that takes the chain's type for its own, or a value the CFG builder
makes without a typed temporary.

## Places that are never moved from: statics

**Claim.** No accepted program moves the value of an immutable `static` or of a part of it.

**Assumptions.** A static has one value for the whole run; every use reads it in place, and
none drops it. The borrow CFG gives every use of an immutable static path a temporary standing
for its storage; field, tuple, and index steps are places under it.

**Argument.** A by-value use of a non-Copy place rooted at such a temporary is E0504 case
`static`, at the same builder step as every other move, so `let o = O;`, `O.into_inner()`, an
argument, a literal field, a match or `let` pattern binding by value, a `for` over a static
array, and a use inside a closure are all rejected. A Copy read copies bytes and leaves the
static's value whole; a `&` of its storage is a constant that borrows nothing, and a `&mut` of
its storage, a write to it, or a `&mut self` call on it is E0503 case `static` (decided on the
place, whatever expression names it), so no `&mut` to the static exists to move out through.
`const` items are not places: each use is a fresh value.

**What would break it.** A path to a static that the builder takes as a constant; a `static
mut` (unsafe, std and runtime only: not covered).

## Match guards only read

**Claim.** Running a guard leaves every place as it was, and each name its arm binds by value
holds what its part of the scrutinee holds. So an arm reached after a guard was false sees the
state from before the match, and an arm whose guard was true owns the value the scrutinee held
when the guard ended.

**Assumptions.** A guard is evaluated after its arm's pattern is tested and its names are
bound; when it is false the next arm is tested on the same scrutinee and the same locals. The
lowering and the borrow CFG start every arm from the state before the match. A name bound by
value is a copy of its part made before the guard runs: the code binds it once, and when the
guard holds the arm keeps that copy as the moved value. No Copy type holds an `UnsafeCell`
inline (Copy needs Copy fields, E0415, and `UnsafeCell` is not Copy).

**Argument.** The CFG builder marks the evaluation of a guard expression (and of every
closure body written in it) and rejects there (E0505) each step that can change a place: a
by-value use of a non-Copy value (the only way to move), an assignment, a `&mut` borrow (the
only way a call can write a place: an argument by copy or `&` writes nothing outside
`UnsafeCell`), and `?` (which leaves the fn with the guard's moves undone). A write or `&mut`
of the arm's own bindings is E0503 and of the scrutinee E0501, as before. What is left reads
places and makes temporaries, which are dropped at the guard's end on both edges. So no move
or write made by a guard is undone or repeated by the next arm.

The copies. A name bound by reference is no copy. A name bound by value whose type is Copy has
no `UnsafeCell` in its own bytes, and neither has its part: no `&` to either changes them, so
they are equal when the guard ends, and neither has drop glue. A name that takes a non-Copy
part by value must have a `Frozen` type (E0505 cases `binding`, `binding-self`; the builder
decides it where it binds the guard's view of the name, from the type checker's answer to
"binds by move", whatever the guard does): no `UnsafeCell` is reachable from the copy or from
the part, so no call given a `&` to the name, or to the scrutinee through a reference made
before the `match`, changes a byte of either. The copy the arm keeps is then the part as it is
at the commit, and the copy a failed guard leaves behind (never dropped) is equal to the part
the next arm sees: no buffer has two owners, and none is freed under a live one.

**What would break it.** A by-value binding of a part with an `UnsafeCell` inline that the rule
let through: with `m if poke(&m) => ..` over a `sync.Mutex<String, R>` the guard replaces the
string inside the copy and frees the buffer the scrutinee still owns (use after free, double
free); written through a reference to the scrutinee instead, the arm owns the freed buffer.
`Frozen` is wider than this needs (it follows pointers and has no fn value), so a `&mut` to a
`Mutex` is rejected too. A Copy type that holds an `UnsafeCell`. Interior mutability anywhere
else (`Cell`, atomics, a `Mutex` locked in a guard: reached through a reference, or in a part
the pattern does not bind by value) is a write through `&` this rule does not see, and it is
not unsound: no copy of the changed bytes exists, and no place is moved or dropped twice. An
unsafe write through a raw pointer (its obligation).

## The whole-program rules: what the call graph must show

The rules below (effects, contract purity, lock ranks, `Once`, recursion, the stack bound) read one
whole-program call graph and say nothing about code it does not show. **Assumes.** Its nodes are
every fn and method instance reachable from a non-generic body (every package, `test fn`s included),
each closure and `spawn` body of an instance, one drop glue per type that needs dropping, and one
table per fn type keyed by params and return type (every fn item and closure of that key made into a
value anywhere). An edge is each call the source spells or implies (a `for` loop's `next`, an
f-string's `String` calls and `Display.fmt`, `String.as_str` of a coercion), each arm of a `dispatch
fn` the target's arch owns, each value a fn-value call can reach (the whole table where an untracked
value can), each `spawn` body, and each drop (glue to the `Drop` impl and to the glue of each part).
The calls lowering inserts (user site, error trace, `scope_spawn` / `scope_join`, traps, CPU
detection) are no edges: they run no user code, and a `spawn` body has its own edge. The values a
call through a fn value reaches are the solution of copy constraints between slots (each local and
param of an instance, each struct field declared with a fn type), fed by `let x = e`, `x = e`, `s.f
= e`, struct literals, and the arguments of direct and fn-value calls; a local fed once, by a fn
item or closure literal, holds that value everywhere; every other source (a call result, a value
`if` / `match`, a payload, a read through a reference, a param or field declared generic) is
untracked. An expression is a fn item only if it is the node naming one (typeck's list of such
nodes), never because its last token names one: a value `if` whose last arm is a fn item is
untracked. Every call through a fn value is a site of the flow, whatever expression yields the
callee (a call result `mk()()`, an index, a deref, a value `if`): its targets are the values its
callee's slot holds, or the whole table when the callee is no tracked place; it has none only when
its callee is a slot no value reaches (a param of a node no call gives a value), so the call never
runs (every build checks that every such call has a site, and that every direct call edge has a
record of the arguments it delivers). A param slot takes its values from the
argument events of the calls into its node, so it is precise only if every edge into the node
delivered them: a direct call with parenthesized arguments delivers every param (a method call
every param but the receiver), a call through a fn value delivers its arguments to each target;
any other edge into the node (an operator or compound assignment, an implied call such as a `for`
loop's `next` or a `Display.fmt`, a drop, a built-in method calling the fn value it is given)
delivers none, and each fn-typed param an edge does not deliver reaches the whole table. A node no
edge enters keeps empty param slots: nothing calls it. A tracked place (a fn-typed local or
param, a field declared with a fn type: one slot per field over all instances and values) is precise
only while every syntactic use of it is one of these harmless uses:

- its declaration (a `let x` binding, a param);
- the target of a plain `=` (`x = e`, `s.f = e`, also through `p.f`), which is an event;
- a read of its value by copy as the callee of a fn-value call (`x(..)`, `s.f(..)`), an argument
  of any call, a `let` initializer, the source of a plain `=`, a struct literal field, or a
  `return` value, possibly in parentheses.

Any other use, of a kind the flow code knows or not (a borrow `&x` / `&mut x`, a compound
assignment, an operator operand, a method receiver by value or by reference, a struct pattern
naming the field, a value `if` / `match` arm, an array or tuple element, an f-string hole, a `from`
origin), makes the slot untracked, and so does every use of a form added later: the check lists
the harmless forms and treats the rest as untracked. A read by copy writes nothing, and a plain
`=` is an event, so a write that no event shows (through a pointer, inside a callee) needs a use
of another kind first. No operator impl writes a fn value without an event: one for a fn type is
E0420 (operator traits and fn types are both `std`'s, and `std` has none), so an operator over fn
values takes a struct holding them (a Copy one, E0422), whose fields the impl's struct literals
feed. Whole values
of a struct copied or swapped (`*p = s2`, `mem.swap(&mut a, &mut b)`) carry field values the slot
already holds. A fn value elsewhere (a field declared generic, a tuple / array / slice element,
an enum payload, a `Vec` element) is read as untracked. A `static`, `const`, `Mutex`, `Once`, `Cell`, `UnsafeCell`,
`Arena`, atomic, or thread capture cannot hold one (E0413, E0414, E0802). A cast outside the
built-in packages that reinterprets memory (another pointee, an int made a pointer, `*mut` from `&`
or `*const`) makes every call of each fn type the two pointees hold reach its table. The built-in
packages reinterpret memory only where no tracked place lives (a container's buffer, a cell's
content, the thread record, which holds a `fn()` as two words), and C code writes no fn value
(its block's obligation). A call through a fn value whose words were not made as a value of a fn
type with its params and return type (a cast from another fn type) is undefined behaviour
(LANG.md §3): the tables are keyed by params and return type; the runtime rebuilds a `fn()` only
from the words of a `fn()`. A graph left incomplete (an instantiation chain too
deep, too many nodes) rejects the program (E0902 case `graph`). **Guarantees.** The edges of each
call include every fn or closure that call can run, so every run is a path of the graph. **What
would break it.** A use the check counts as harmless that is not a copy read (a built-in method
that takes its receiver by reference while its argument position is counted as a read would be
one), unsafe code in a built-in package that breaks the rule above, an unseen call in a built-in
package, and the specialization of a callee on known fn values (at most 16 nodes per instance,
then the shared node, whose param slots must take the values of every call that reaches it).

## Effects and `without(..)`: a denied effect never happens

**Assumes.** The call graph above. A node's own effects come from a fixed table: the runtime's
boundary fns (allocator, panic, lock word, futex, thread start and join) have fixed rows and what
they call does not count; an `extern "C"` import has every effect but those its `without` lists (a
claim of its block's obligation, never checked); a system-call intrinsic is `io`; `call_on_stack`
and `cpu_init` have every effect; a trapping instruction of the node's checked IR after the removal
of proven checks is `trap`, and a `panic.out_of_memory` there is `alloc`; membership in a call cycle
is `rec` and `trap`; an `unsafe(..)` outside the built-in packages is `unsafe`; a `scope` and
the runtime's file waits (`read`, `write`, `pread64`, `pwrite64`, `openat`, `flock`) are `block`; a
`spawn` is `alloc io trap`. A node's set is its own effects and, over each edge, the callee's set
minus the deny clause of a fn-value call's type: every value of that type is checked where it is
made or converted (E1403 case `made`, and the coercion rule between fn types). A conversion of a
value `if` / `match` or parentheses is the conversion of each arm: a fn item or closure literal
arm is checked on its effects, any other arm keeps its own type (E1403); every build checks that
each checked value is the one its node makes. A kept `requires` check is its
fn's entry effect `trap`, carried by every edge except one whose calls are all direct and all proved
in the caller's checked IR. That IR is lowered for the nodes the checks reach, as a build lowers
them, so every build mode traps at the same instructions. **Guarantees.** No run of a fn with
`without(D)`, or of a value of `fn(..) without(D)`, performs an effect of D: every op it runs
belongs to a node on a path of edges from it, and that node has the op's effect on its own. For
`trap`: no panic but `StackOverflow`, which no instruction raises; it is raised only in the entry
of a member of a cycle of the stack bound's graph (itself `trap`, as a call-cycle member or a
node whose set reaches one), never in code on no cycle, or else the stack bound is wrong (The
stack bound, below). **What would break it.** A missing edge (a write of a fn-typed place
the flow misses): the denied effect runs in a callee the set never sees. A conversion that
checks fewer values than its expression can have (the last arm of a value `if` only). A boundary fn whose body
does more than its row, an import whose `without` is false, and an IR built differently from the one
that runs.

## Contract purity: a clause changes nothing the program can observe

**Assumes.** The operand rules (E0211): no `unsafe`, closure literal, `spawn`, f-string, `?`, `&mut`
borrow, `static`, or intrinsic; calls only of safe fns whose every param is a shared reference or a
Copy value; a value consumed other than by a call is Copy or a shared reference. Every value a
clause touches (each expression, call result, receiver, called fn value) is `Frozen`, so nothing
reachable from it changes while it is shared; a `Frozen` type writes through no `&` outside
`UnsafeCell` (std's types obey it, unsafe code could break it). No callee of a clause has `io`,
`lock`, or `block` in its effect set or reaches a body naming a `static` that is not `Frozen` (a
`static mut` of the built-in packages does not count). A clause is borrow-checked as code of its fn
where it runs. **Guarantees.** A clause writes no place of its fn, moves nothing, and reaches no
shared mutable state through its arguments or a user `static`: what a callee changes is its own
frames and memory it allocates (`alloc` and `trap` are allowed), so a run that skips a proven check
behaves like one that evaluates it. The error trace and the user site are the states of the
built-in packages outside user statics that the program reads back (`debug.err_trace()`, an
`unwrap` panic, the location of a panic std raises or of a false `requires`). The trace is
restarted by every `Result.Err(..)` and extended by every `?` on an error, the site stored by every
user call into a built-in package, also in a clause's callees. Lowering saves both before
the `requires` checks (and the `old(e)` snapshots) and before the `ensures` checks of each return,
and puts both back after them and before a failing check reports, unless every form in the
clauses is one that runs no code but the clause's own and drops no value (a field, element, or
sub-slice access, a `const`, `size_of`, `old(..)`, a built-in operator or method such as `len`);
every other form (any other call, a struct or variant literal, an implied call, a fn value, a value
that needs dropping) counts as running code.
**What would break it.** State of the built-in packages a clause can change and the program can
read back other than the error trace and the user site. A form counted as running no code that
does. A missing edge (a fn-value write the flow
misses), which hides the `static` or the `io` / `lock` / `block` callee from both reach checks. A
type that is wrongly `Frozen`.

## Fn values: what a conversion and a call check

**Assumes.** A fn value's type states what every value of it guarantees (params and return type,
`needs`, `without`), and three rules keep it true. (a) Converting an expression to a fn type
checks every fn item and closure literal the expression can evaluate to against the target's
clauses: a value `if` / `match` and parentheses are converted arm by arm, a fn item or closure
literal arm is checked where it is made (its features covered by the target's `needs` and those
proven there, E0707; its effects against the target's `without`, E1403 case `made`), and any other
arm (a call result, a local, a field, a param) must already have a type that converts. (b) Calling
a fn value checks the caller against the value type's `needs`, as a direct call is checked against
the callee's (E0704 case `value`): a value whose type keeps `needs(F)` runs F's code only where F
is proven; one whose type drops F was made where F is proven, and CPU features never change while a
program runs. (c) Nothing is silently dropped: a diagnostic that cannot be built from its registry
template fails the run as an internal error, and every build checks that each value a conversion
checks is the one its node makes. **Guarantees.** Every call through a fn value runs code its
caller may run: no feature-gated instruction on a CPU without the feature, no denied effect.
**What would break it.** A value-producing form converted as a whole, a call through a fn value
that skips (b), a fn type changed outside the conversion rule (a cast reinterpreting memory:
undefined behaviour, LANG.md §3).

## Lock ranks and the join rule: no wait cycle on locks and joins

**Assumes.** The acquisitions are the instances of `std.sync`'s `Mutex.lock`, `Once.get_or_init`,
and `lock_pair`, found in the built-in package, each acquiring its const rank `R`; `try_lock` waits
for nothing and acquires nothing. The lowest rank a node may acquire is the minimum over everything
its edges reach (calls, fn values, spawns, drops; the drop edges of each fn and closure node
narrowed to the types the borrow checker says that node's own body drops, kept whole when that
is not known). A lock is held by a local whose type reaches a `MutexGuard` through
fields, payloads, tuple and array elements, or an ADT's raw-pointer pointee (or a `T: view` param an
instance makes one) while the local may be initialized: params from entry, until moved out or
dropped as a whole, and not at a call that moves it whole into the callee. `get_or_init` holds `R`
at every call in its body (its `f`). At each call the highest held rank is below the lowest the
callee acquires; at each `scope` join and each call of `thread.join` or `par_*`, below the lowest
the joined threads acquire; at each drop, below the drop glue's. The drops are the rows of the
drop schedule ("Drops: one schedule"), so none the code runs is left out. A guard inside a value
is held until the value's glue reaches it: the type's `Drop` impl and the glue of each part
dropped before it are checked against it, at every drop of such a value (a guard behind an
owning raw pointer counts as held while the owner's `Drop` runs). What a drop acquires is read
from the type's glue node, or, for a type the graph has no node for, from the steps of its glue;
a step without a node and a type that cannot be named count as acquiring any lock. A call the borrow checker's CFG has
no token for is checked against every lock the body may hold anywhere. **Guarantees.** Give a
waiting thread the rank it waits for: the mutex's, or at a join the lowest the joined threads may
take. Every lock it holds ranks below that, except inside `lock_pair`, whose second wait has the
first's rank and follows address order (compare rank, then address). A thread waiting for a lock
waits for the thread holding it, whose own wait therefore ranks higher; a thread waiting at a join
waits for its children, whose waits are on ranks among what the join was checked against, so at
least as high. Along a wait cycle the rank never falls and rises at each lock step, and a cycle of
joins alone would make a thread its own descendant. So safe code has no wait cycle on ranked locks
and joins; spins on `try_lock` or on atomics, file waits, and a panic report stuck on stderr are
outside the claim. **What would break it.** An acquisition the edges miss (a fn-value write the flow
misses: the call is checked against the wrong callee). A guard held where the scan does not look,
behind a reference: a guard a callee stores through a `&mut` param and keeps is no held lock at the
callee's own later calls (its caller's slot is counted at the call only because the slot's type
holds a guard). A target that runs spawned bodies on one thread (the IR interpreter) runs each
at its join, where the join rule compared what it takes with the locks held; one run earlier
(at the `spawn`) would wait where no rule looks. A rank changed by a pointer cast (unsafe code).

## `Once`: `get_or_init` is never re-entered from its own `f`

**Assumes.** The rank rule above, under which a `get_or_init` instance acquires `R` and runs `f`
holding `R`, so everything `f` reaches, on its thread or on threads it joins, must acquire above
`R`; the same `Once` has rank `R`. At run time the first caller moves the state from empty to
running, writes its thread id to the owner word before `f` runs, and publishes the value after; a
caller that finds the state running and the owner word naming its own thread traps `Deadlock`, any
other sleeps on the state word until the value is there. **Guarantees.** In an accepted program
without unsafe code `f` reaches no `get_or_init` of its own `Once` (rank `R` is not above `R`), so
neither the `Deadlock` trap nor a sleep that never ends can happen there; a thread waiting for the
value holds only ranks below `R`, and the running `f` takes only ranks above it. **What would break
it.** A call from `f` the graph misses (a fn-value write the flow misses), which makes the trap
reachable from safe code, and a `Once` reached under another rank through a pointer cast (unsafe
code, where the trap is the backstop).

## The recursion check: every call cycle is marked

**Assumes.** The call graph above. A cycle is a strongly connected component with more than one node
or a self-edge. One with a closure body is E1409; else one with an instance of a fn not declared
`rec` is E1402. A drop cycle is exempt: a cycle with a glue node whose every member is a glue node
or a fn of a built-in package. **Guarantees.** In an accepted program every recursion that can run
goes around a cycle of `rec` fns or a drop cycle, so a program with neither has a call depth bounded
by the graph; a drop cycle's depth is the nesting depth of the value dropped, since each glue node
and built-in `Drop` impl on it drops only parts of the value it is given (std's container drops obey
it). A user `Drop` impl that makes and drops a value of its own type is on an ordinary cycle and
needs `rec`, and so does one that pops or clears children of its own type; on a cycle through drop
glue the built-in fns (`Vec.drop`, `Vec.clear` of the user type) are there only through that impl
and need no marker. **What would break it.** A missing edge (a fn-value write the flow misses): a
cycle the check never sees. A built-in `Drop` impl that drops a value it makes. Neither kind of
cycle has a stack bound: a stack that reaches one gets `[run] stack` above what runs outside the
cycles, and each member probes the stack below it (The stack bound).

## The stack bound: code on no cycle never overruns a stack

**Assumes.** The bound's graph is the call graph without `Spawn` edges (a spawn body runs on its own
stack), plus a node per lowered function the call graph has none for and each direct call of the
lowered module that no edge covers (the runtime helpers lowering inserts). A node weighs the largest
frame the backend reports for its functions. A fn-value call takes the call graph's targets. No
bound for a node that calls C code, for one with a fn-value call but no such edge (or any fn-value
call while some function made into a value has no node; the call in `runtime.thread.run_queued` is
left out: it runs a queued spawn body at the join only in an image without a stack table, the IR
interpreter; natively a failed thread creation panics, so no spawn body runs on the joiner's
stack), or for one on or above a cycle. The panic report entries (`runtime.panic.trap` and the
other `-> never` report fns) run on the thread's alternate signal stack: their entry moves the
stack pointer there before it touches the stack (contracts/intrinsics.md "Alternate stack"), so
on a user stack their node weighs 16 bytes (the return address) and has no out-edges, and a node
with a trap stub adds 16 bytes; the report's own depth there is twice the deepest entry or
`on_signal`, which holds while nothing `runtime.panic.begin` reaches has a trap stub (checked;
else no bound for the report or for any trapping stack). A *member* is a node whose strongly connected
component is a cycle; every member is `trap` (a call-cycle member, or a node of a drop cycle, whose
set holds its `Vec.drop`'s cycle `trap`). A member's *reserve* is the most its callees off its
component can use (another member counted as the 16 bytes its call puts down before that member's
entry runs) and its own trap stub's 16 bytes. A function *probes* when one of its member nodes
makes a call other than a direct call of a node with code in its own component or of a report
entry (a node without code, such as a fn-type table through which an untracked fn-value call
goes, stands for the call, and its targets count below the caller), or has a call whose targets
are not known; it probes the largest of its members' reserves: its entry, after the frame, reads one word at most every 60 KiB from the stack
pointer down to the reserve below the frame's lowest byte, and that byte; each node of such a function adds the
reserve as a leaf, which the bound and every reserve above it count (repeated until no reserve
grows). Main's stack and each thread start function's get the bound plus 4 KiB, rounded up to the
page, above a `PROT_NONE` guard of `runtime.config.GUARD` (64 KiB, rounded up to the page:
`runtime.start.entry` maps main's, `runtime.thread.start` each thread's; a test keeps the probe's
stride a page below it); a stack that reaches a cycle gets `[run] stack` plus its
acyclic bound (each component one node: its largest weight and leaf, the callees of all its
members) plus 4 KiB; one that reaches an unresolved node gets `[run] stack`. **Guarantees.** The
frames live at once on a thread are the nodes of one path of the bound's graph from its start. On
a bounded stack that path is at most the bound, so the guard is never reached. On another stack,
if no member is on the path, the path is one of the acyclic bound, which fits; else let `x` be the
last member on it. What is below `x` is off every cycle. If `x`'s function probes, its entry found
`frame + reserve` bytes above the guard (each read is at most a guard width below a written stack
byte or an earlier read, so the first one below the stack is in the guard), and what is below is
at most the reserve. If it does not, all that is below `x` is a report entry, which writes only
the return address `x`'s call instruction pushes (in `x`'s code) and then runs on the alternate
stack; `x`'s own frame is paged by its prologue, so its first byte past the stack is in the guard,
in `x`'s code. So `StackOverflow` is raised
only in the entry or frame of a member, and every `without(trap)` fn and what it calls run without
it. **What would break it.** A fn-value call whose real target the call graph misses (a fn-value
write the flow misses): the bound counts the target it shows, and a bigger frame or a recursion
behind the real one runs into the guard of a stack the build summary calls bounded. A frame larger
than the backend reports, and stack use outside frames beyond the 4 KiB margin (signal handlers and
the report run on the alternate stacks). A report deeper than its stack faults in the guard below
it and ends the process (exit 101, no report line); the run suite keeps it within
`runtime.config.REPORT_STACK` and the signal handler within half of `runtime.config.ALTSTACK`. A guard narrower than the probe's stride plus a page. Below a member, an unresolved node counts what is known of it (its frame
and its resolved callees), C code and an unresolved fn-value target count nothing: their frames
can reach the guard below the member. A function with a member node and an acyclic node below its
own reserve: the repetition stops after 8 rounds with the reserve it has. A cycle of the bound's
graph whose members have no `trap` (one only lowering's added edges close; none is known).

## Threads of a `scope`: their captures stay borrowed until the join

**Assumes.** A spawned thread runs from its `spawn` until the `scope` joins it, which happens only
where control leaves the scope's block (its end, `return`, `break`, `continue`, `?`). The borrow
CFG keeps each spawn's capture loans in the scope's join local, read at each of those exits.
**Guarantees.** Main never writes, moves, drops, or `&mut`-borrows a captured place while a thread
may use it: the join local is used on every path from the spawn on, also on one that never leaves
the block. A path that stops in it (a block closed by a `-> never` call, also through a fn value or
a closure, a trap, a `match` with no reachable arm, an inner scope that stops) uses the join local
where it stops, and every edge back to the head of a loop inside the block whose head reaches no
exit uses it too, so a loop that is never left keeps the loans live through its whole body. From
a loop that can be left a path reaches its exit, and from there a join or one of these uses (by
induction over the loops, innermost first). Before the spawn the join local
holds none of its loans (they are made at the `spawn`), and those uses are no joins for the lock
ranks. **What would break it.** A way to stop or cycle the CFG does not show as a closed block or a
loop back edge, or a spawn whose loans go elsewhere than the join local.

## Closure environments: a fn value does not outlive the frame of its literal

**Assumes.** Lowering stores the environment of a closure literal with captures (the captured
places' addresses) in a slot of the frame of the body that evaluates the literal, and the fn value
points to it; a literal without captures has no environment. **Guarantees.** The fn value borrows
that slot (a local of the evaluating body that is never written, moved, or ended inside it), so a
value holding it is never returned from that body (E0512) nor stored where the body's locals cannot
go (E0513), whatever the captures are: in a closure body they may all be the outer closure's `&`
captures, which may themselves be returned. Within the frame the slot holds the same addresses at
every evaluation, so values of earlier evaluations stay valid. A value whose type cannot be or
reach a fn value (a call's result, a returned value) does not keep the loan: captures are
references only (LANG.md, `CaptureMode` is `&` or `&mut`; lowering's `env_type` makes every
element a pointer to the captured place), no expression names an environment or its elements,
so what a closure body hands out through a capture points to the captured place, which the
capture loan borrows; only a fn value points to an environment. **What would break it.** An
environment placed elsewhere (a heap or caller slot) without changing the rule; a capture held by
value in the environment (a reference into it could then leave through a call result); or a fn
value made from a literal that skips the closure path of the CFG.

## Capture modes: one answer for every rule

**Claim.** A capture held by `&` is never written, mutably borrowed, or moved out by its
closure, so the thread rule may ask only `T: Sync` for it, and the borrow checker may give it a
shared loan.

**Assumptions.** The capture analysis (stave-sema `closures`) gives each capture one mode, and
the thread rules (E0802) and the borrow checker read that mode; no rule derives its own. A
capture is `&` only when every use of it is a read in one of the listed contexts (LANG.md §1,
contracts/lang-details.md §1), whatever dereferences lie between the local and the use; a
by-value use of a non-Copy place is a move out of the capture, E0504.

**Argument.** A write or `&mut` through a capture reaches the captured place by a chain of
steps rooted at the local; the analysis classifies the context the chain ends in, not the
chain, so a dereference on the way (`*t.0`, `*a[0]`, `w.v.push`) cannot hide it. An unlisted
context is a mutation (fail-closed). The borrow checker's CFG writes, mutably borrows, and
activates places explicitly; where it does one of these to a capture the analysis held by `&`,
or captures a local the analysis did not list, the body fails as not checked instead of being
accepted with two answers.

**What would break it.** A rule that computes a mode of its own (for example the borrow
checker strengthening a mode only for itself), a new expression form that mutates a place
without the CFG showing it, or a context added to the read list that can write.

## `for` over a place: the checker's loop is the lowered loop

**Claim.** What the borrow checker assumes a `for` loop touches is what the generated code
touches.

**Argument.** An array or `[T]` place is never a source (E0219, contracts/lang-details.md §4
`for` sources), so no loop reads a place the body may change without a borrow saying so: the
source is a reference (each element or chunk of `*r` is borrowed per iteration, `&mut` only
through a `&mut` source), an array value (the loop's own temporary, which nothing else names),
a range, or an iterator: a value is moved into a loop temporary at the head, advanced there
and dropped right after the loop on every path out, after the locals of a body that is left, in
both the CFG and the code (the array value likewise; the drop schedule checks the order); a `&mut` to
an iterator is advanced through the reference in both (a `&` to one is E0219). A reference chunk binding is a borrow of the block's chunk temporary, which is what the
code binds, so it cannot outlive the block, and the chunk of the source stays borrowed until the
store back.

**What would break it.** A `for` source form the CFG models as a copy and the code reads in
place (as an array place was before E0219), or a binding the code points into memory the CFG
does not model as borrowed.
