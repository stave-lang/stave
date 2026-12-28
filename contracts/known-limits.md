# Known limits

What the compiler does not guarantee, what it rejects without need, and what it rejects on
purpose. The README has a summary; this file has every item, with the example and the rewrite.
A safe program that breaks a guarantee below, or is rejected for no good reason, and is not listed
here is a bug.

The checker was hardened by adversarial testing: hand-written probes and generated programs.
Every hole found was fixed and the fix reviewed; holes of the same kinds may remain.

## 1. Guarantees and where they have gaps

### Memory safety

Memory safety is the aim, not a proof: the borrow checker is young, and soundness bugs are
expected. A safe program that corrupts memory is a compiler bug.

- Unsafe code in `std` and `runtime` was checked against the borrow model by reading it; no tool
  runs it under a memory or borrow tracker.
- Unsafe code in the built-in packages, and C code, are trusted not to write function values into
  places the compiler tracks. This is an obligation, not a check.
- Races through raw pointers or `UnsafeCell` are the author's obligation (the undefined-behaviour
  list of `LANG.md` section 3). Nothing checks them.

### Deadlocks

"Safe code cannot deadlock" covers ranked locks and thread joins only. Not covered: a file wait
(`std.io` read, write, open: the `block` effect) on a pipe or FIFO whose other end this process
holds, a loop that spins on `try_lock` or an atomic until another thread acts (livelock), and a
panic report stuck on a full stderr pipe. The table is in [std/README.md](../std/README.md).

Lock-order tracking at run time is not built.

### Stack bound

The checker computes a stack size for every thread whose calls cannot reach a call cycle.

- A `rec fn` cycle, and the drop of a recursive value, have no bound. Their stack is `[run] stack`,
  and the program traps `StackOverflow` (exit 101) when it is exceeded. How deep a recursive value
  can be dropped is a run-time limit.
- Signal handlers and the panic report run on stacks of their own that no bound counts: the
  handler and the kernel's signal frame on a 32 KiB signal stack, the report on a 64 KiB report
  stack, per thread, each with a guard page below. The build keeps the report's depth within its
  stack and the handler's own use within half of the signal stack; the size of the kernel's
  signal frame depends on the CPU and is not checked. A frame that does not fit the signal stack
  ends the process by SIGSEGV; a handler that runs past its stack ends it with exit 101 and no
  report line.
- A stack overflow inside the compiler-made drop of a recursive value can be reported without a
  function: `panic: StackOverflow at <unknown>:0:0 in <unknown> (thread 0)`. Which fn the report
  names depends on where the stack ends: the same program can name `std.vec.Vec.drop` or
  `std.vec.Vec.truncate` on another target or in the other build. The exit code is 101 as always.
- `gpu-sm86` has no Stave frame stack yet: recursion runs on the hardware stack, whose limit is the
  bound of the non-recursive code (a call stack holding each function at most once) and at least
  4 KiB. A recursion deeper than that ends with `device fault: CUDA_ERROR_ILLEGAL_ADDRESS
  (unsafe code or compiler bug)` (exit 101), not `StackOverflow`. The debug-build
  `HwStackOverflow` check does not exist either.
- The `gpu-sm86` hardware stack bound matches calls through fn values by fn type, not by the fn
  values a program makes: a call through a value of one type counts every function made into a
  value of that type as a callee, so the bound can exceed what the program needs. A call through
  a fn value whose type differs from the one its function was made at (only unsafe code makes one)
  is not counted.
- The driver reserves the `gpu-sm86` hardware stack limit for every thread the device can hold
  (about 117,000 on an RTX A6000), whatever the grid: a 40 KB bound takes about 4.7 GB of device
  memory, before the heap is sized from what is left. A bound the device memory cannot hold, or
  one the driver rejects (512 KiB is rejected on that device), exits 125 at start; so can a
  smaller one on a device other processes already fill.
- `stave test` runs each `test fn` on the default 8 MiB stack and does not read `[run] stack`. With
  `[run] stack = "64MiB"` and `rec fn depth(n: u64) -> u64`, `depth(400000)` runs under `stave run`
  and traps `StackOverflow` in a `test fn`; with `[run] stack = "64KiB"` and `depth(50000)` the
  program traps and the test passes. Keep a test's recursion within 8 MiB and run the deep case in
  `main`.
- The `StackOverflow` report covers the stack of `main` and of at most 1,024 spawned threads that
  are started and not yet joined. A thread started past that runs, but an overflow of its stack
  ends the process by SIGSEGV after the `signal: SIGSEGV` line of any other fault, not the
  `StackOverflow` report and exit 101. The guard region below the stack still faults. A `par_for` inside a `par_for` body can pass the limit from 33 CPUs on.

### Allocation failure

The heap reports a failure (`OutOfMemory`, or `Result.Err` from a `try_` method) when the kernel
refuses a mapping or a size overflows `usize`, not when memory runs short. It maps memory with
`MAP_NORESERVE`, so under Linux's default overcommit a request for more than the free memory can
succeed. When its pages are written and no memory is left, the kernel's out-of-memory killer may
end the process with SIGKILL: no report, no exit 101. A cgroup memory limit does the same, and the
runtime has no heap cap. An address-space limit (`ulimit -v`) or strict accounting
(`vm.overcommit_memory=2`) makes the mapping itself fail. The capacity of a `std.arena.Arena` is a
limit of its own and is reported exactly.

### Effects and `without(..)`

The effect sets over-approximate: a denied effect is never run, but the checker may refuse a
program that does not run it.

- The effects of the `runtime` boundary functions (allocator, panic, lock word, futex, thread start
  and join) come from a table in the compiler: `runtime` has no syntax to state them. `io` does not
  include the allocator's, a lock's or a thread's system calls, so a function with `without(io)`
  may still make those.
- Effect checks run only on programs without other errors: a type or borrow error hides an E1401
  until it is fixed.
- A value that is moved out is still charged the drop where it was made. A fn that makes a
  `vec.Vec` and returns it is E1401 under `without(alloc)`: the drop of the local reaches
  `runtime.alloc.free`.
- A call that cannot run still counts. Each of these is E1401, `noisy` being a fn that prints:
  `fn f(n: u32) -> u32 without(io) { return n; noisy(); }`; the same after a call to a `-> never`
  fn, after `break` in a loop, and `if false { noisy(); }`. Delete the dead call.
- What a call through a bound does to a must-consume value (E1104) is known only where a call fixes
  the types: `fn f<S: Sink<Launch>>(s: &S, l: Launch) { s.put(l); }` is accepted while no call of `f`
  gives it an `S` whose `put` drops its argument. That call is the error.
- In a `self` method of a must-consume type, a value that a fn which is not generic puts in place of
  `self` is not seen (E1104): with `fn trade(a: &mut Lin, b: &mut Lin) { mem.swap(a, b); }`,
  `let mut s = self; trade(&mut s, slot);` accepts the loss of what `slot` held. `mem.swap(&mut s,
  slot)` in the method itself is checked.
- A must-consume value put into a `slots.Slots` that is split off and not given back is lost without
  E1104, as every value there is (std/README.md): the slots do not drop what they hold.

## 2. Valid programs the checker rejects

- `*g.get_mut() = *g.get() + 1;` on a `MutexGuard` is E0501: the left place is borrowed before the
  right side is read. Write `let x = *g.get(); *g.get_mut() = x + 1;`.
- Lock holding is judged per local type, not per value (E1405). A local whose type can hold a guard
  (`Option<MutexGuard<..>>`, `vec.Vec<MutexGuard<..>>`, an enum with a guard variant) counts as
  holding one while it is in scope, until an assignment to the whole local drops its old value
  (`g = Option.None;` releases the guard); an empty `vec.Vec<MutexGuard<..>>` blocks the lock that is pushed into it; a closure that takes the guard
  out of a captured `Option` and drops it leaves its caller holding it; an array
  `[E.G(guard), E.K(l)]` is judged as if the guard could be held while `l` drops, though elements
  drop in index order. Release a guard by moving it: `mem.drop(g)`, or a `match` whose every arm
  moves the `Option` (`other => { mem.drop(other); }` in place of `Option.None => {}`). Make a
  `vec.Vec` of guards after the lock is taken (`let g = m.lock(); v.push(g);`), and keep a guard
  and a value whose drop locks in separate locals of their own types, the guard declared last.
- A closure that passes a closure to a helper `fn call_ref(f: fn() -> &u64) -> &u64 from f`, which
  calls it, is E1409 (a call cycle through the closure literal).
- A closure that returns what an inner closure returns is E0512 when that is a reference to a
  function value or a view struct with a function-valued field (even a closure without captures):
  the type may hold a function value, so the inner closure's environment loan rides on the result.
- Whether a local may hold a must-consume value (E1104) is judged for the whole local, not per
  field or element: with `a` an array of two `Option.None`, the second of `a[0] = Option.Some(l);
  a[1] = Option.Some(m);` is E1104. Build the array whole, or use `mem.replace`.
- `map.BTreeMap.insert` and `remove` are E1104 when the value type is must-consume: the map drops
  empty tree nodes, and a node counts as holding values. Use a `map.HashMap`, or key the values
  into a `vec.Vec<Option<T>>`.
- An operand made in place counts as a must-consume value of its own (E1104): `j == J.Done` for a
  must-consume enum `J` drops the `J.Done`, and `H.id` of `const H: Lin` drops a copy of `H`. Use a
  `match`, and a const for the field.
- Match arms whose numbers cover a later arm only together are not added up for E1104: after
  `(Option.Some(l), 0..=4) => ..` and `(Option.Some(l), 5..=9) => ..`, the `_` of `(_, 0..=9) => ..`
  still counts as holding a value, though only `Option.None` can reach it. Write `Option.None` there.
- In an enum with 64 or more variants, those from the 64th on count as one for E1104 from one
  `match` or `let .. else` to the next on the same value. Within one `match` they are told apart.
- A type with a `Drop` impl and a must-consume part is E1104 at every implicit drop, also when its
  `drop` consumes the part: `struct Guard { o: Option<Lin> }` whose `drop` takes `o` out with
  `mem.replace` and consumes it. The body of `drop` is not judged for what it leaves. Such a type
  cannot be taken apart either (E0504): consume the value on each path instead of in a guard.
- A `vec.Vec` of a must-consume type is E1104 at the end of its scope also when it is empty. Pop
  every element, then `mem.forget` the empty `Vec` (its buffer leaks). A `vec.Vec<gpu.Launch>` is a
  view, which `mem.forget` refuses (E0412): keep launches in locals, a struct, or an array.
- A view keeps every loan stored into it, also after the field that held it is overwritten:
  `h.r = &z; h.r = &x; z = 4; ok(h.r);` is E0501 (`cannot assign to z`), and
  `put(&mut h, &f()); h.r = &x; ok(h.r);` is E0501 `temporary` (`put` stores its second
  argument). A reference local that is rebound (`r = &x;`) lets go. Assign the whole view:
  `h = H.{ r: &x };`.
- A `match` that moves its scrutinee in some arms only leaves it in place in the others, holding
  every loan its type can hold, also in a variant that holds none: with `o` an `Option` of a view
  that has a `Drop` impl and borrows `x`, `match o { Option.Some(w) => { .. } Option.None => {} }`
  and then moving `x` is E0501. Move it in every arm: `other => { mem.drop(other); }`.
- Dropping a value whose type has a destructor that can reach a reference counts as an access to
  every reference the value holds, also one no destructor reaches. With `view struct W { r: &mut
  P }` that has `impl Drop` and `view struct H { w: W, r: &mut P }`,
  `fn f(h: H) -> &mut P from h { return &mut *h.r; }` is E0501 `cannot drop h`; with
  `w: vec.Vec<u32>` (no reference behind the drop) it is accepted. Take the value apart and
  return the field itself: `let H.{ w: _, r } = h; return r;`.
- A `&mut` to a view with drop glue stored into a container counts as stored into that view as
  well: after `root.kids.push(&mut leaf);` with `view struct N { v: i64, kids: vec.Vec<&mut N> }`,
  `leaf` holds a borrow of itself, and its drop at the end of the fn is E0501 `cannot drop leaf`,
  also after `mem.drop(root)`. The same holds without recursion (`vec.Vec<&mut L>`, `L` a view
  with a `vec.Vec` field); a child type without drop glue (`next: Option<&mut N>`) or `&`
  children (`vec.Vec<&N>`) are accepted. Keep the nodes in one `vec.Vec<N>` and name children by
  index (`kids: vec.Vec<u32>`).
- `c.select(f, g)` of two function items is a call result, which has the plain fn type of its
  operands: where `fn() without(io)` is expected, `run(c.select(p1, p2))` is E1403 even when
  neither prints, though `run(p1)` and `run(if c then p1 else p2)` are accepted. Items that carry
  the clause themselves are accepted. Bind each item to a local of the wanted type first (`let a:
  fn() -> u32 without(io) = p1;`) and select between the locals. A value `if` or `select` that
  mixes an item with the clause and one without is E0201: convert the one without it alone
  first.
- A fn value read out of an array, a tuple or the arms of an `if` is not followed: a call through it
  reaches every function value of its type. Given `fn a() {}` and `fn b() { call(); }`, with `b`
  used as a value somewhere (`let keep: fn() = b;`),
  ```
  fn call() {
      let fs: [fn(); 1] = [a];
      let f = fs[0];
      f();
  }
  ```
  is E1402 (`b -> call -> b`); with `fn call() without(trap)` and a trapping `b` it is E1401. A
  closure that makes the call, when the closure has the fn type it calls, is a cycle through
  itself, E1409:
  ```
  let c = fn() {
      let fs: [fn(); 2] = [a, b];
      let f = fs[0];
      f();
  };
  ```
  A `spawn` body and a `thread.join` arm are such closures (`spawn` captures no collection of fn
  values: fn values are not `Sync`, E0802, so the collection is made inside the body). A fn item
  that makes the call for the closure does not help. Rewrites: bind the value to a plain local
  (`let f: fn() = a;` is followed), call by `if k { a(); } else { b(); }`, give the fns a param so
  their type differs from the closure's (`[fn(u32); 2]` in a `fn()` closure). For the E1402 case,
  also mark the cycle `rec fn`.
  The value need not come from a collection: a fn value that a call returns is not followed either.
  With `fn pick() -> fn() -> u64`, the closure `fn() -> u64 { let g = pick(); return g(); }` is a
  cycle through itself, E1409; the same body in a fn item is accepted. Of the rewrites above, the
  plain local does not apply when the value really comes from `pick`: give the closure a different
  type, or move the body into a fn item.
- One slot stands for the function field of every `iter.Map` of one instance type: a
  `.map(loud)` anywhere gives its fn to every other `Map<u32, u32>`, a dead one included. With
  `fn loud(x: &u32) -> u32 { io.print("loud\n"); return *x; }` mapped in `main`,
  `fn total(xs: &[u32]) -> u32 without(io)` that runs `for v in iter.iter(xs).map(quiet)` over a
  quiet `fn quiet(x: &u32) -> u32` is E1401. `loud` returning `u64` (another instance) is
  accepted, and so is `for x in iter.iter(xs) { s = s +% quiet(x); }`.
- Generic code that stores what a `from copy` call returns, through a `&mut` view param, is
  E0513 when the clause names the iterator by `copy`:
  ```
  fn drain<T: view>(it: &mut iter.SliceIter<T>, out: &mut vec.Vec<&T> from copy it) {
      loop {
          match it.next() {
              Option.Some(x) => { out.push(x); }
              Option.None => { return; }
          }
      }
  }
  ```
  The same fn with `T` replaced by `u32` is accepted. Write `from it` (the caller keeps `it`
  borrowed while `out` is used), or do not make the fn generic.
- Generic code over masks or vectors: only ints, floats and `bool` have the built-in operator
  impls, so `T: Not + Copy` at `mask32x4` or `u32x4`, and `T: Add + Copy` at `f32x4`, are E0901.
  The operators work on the vector or mask directly; for generic code write a trait of your own
  and implement it for each type
  (`impl Inv for mask32x4 { fn inv(self) -> mask32x4 { return ~self; } }`).
- A vector type wider than the target's registers cannot be named in a fn whose `needs(..)` do not
  cover it, nor in a struct or enum field: `vec.Vec::<f32x8>.new()` in a plain fn is E0702 at the
  type argument, although the `Vec` holds no vector by value. Put `needs(avx2)` on the fn and reach
  it by a `dispatch`, or build for `x86_64-linux-v3`. On AArch64 no feature covers 256 bits.
- The exhaustiveness search has a limit (patterns nested more than 2,000 levels, or over
  1,000,000 search steps): a `match` past it is E0300 `limit`. Every `let`, even one that binds a
  plain name, is checked like a `match`: a struct or tuple with 2,000 fields or more in all (a
  nested struct or tuple counts as a field) is E0300 at `let s = S.{ f0: 0, f1: 1, ... };` and at
  `let (a0, a1, ..., a1999) = t;`; with 1,999 fields it is accepted, and a fn param of that type
  is accepted. Keep bulk data in an array (`[u32; 5000]` in a tuple is accepted) or a `vec.Vec`.
- The frame of a fn is limited to 704,643,072 bytes: E0911 when the values it holds (parameters,
  bindings, every expression value but a place read in place, two slots for a value `if` / `match`,
  each call's result, receiver and arguments) take more together. A back end's frame holds 1 GiB
  and measures up to 1.5 times that sum for some shapes (a local filled from an array literal, an
  array passed by value), and the bound allows for that for every shape. A fn whose frame is
  smaller than 1.5 times its sum can be rejected although it would run: `let a: [u8; N] = if c
  then [1; N] else [2; N];` is rejected from N = 140,929,000 and its frame is the sum, 5N + 44
  bytes. Keep a large array in a `vec.Vec`, or in a part of the fn that is split off.

## 3. Rules that are deliberate

These keep the checker small and its rules checkable; each has a rewrite. They reject programs
that would run.

- **Moves go strictly left to right.** An operand that reads a value another operand of the same
  expression moves is E0502: `s.consume(s.len())` and `f(s, s.n)` are rejected. Write
  `let n = s.len(); s.consume(n)`.
- **No partial moves.** A value that is not Copy moves whole, or is taken apart whole by a pattern:
  `let x = s.f;` of a non-Copy field is E0504. Use `mem.replace`, `mem.swap`, or
  `let S.{ f, g: _ } = s;`. A value whose type has `impl Drop` is never taken apart.
- **A `static` is never moved from** (E0504).
- **`for` names its borrow.** The source of a `for` is a range, a reference, an iterator or an
  array value; an array or slice place is E0219: write `for x in &arr` or `for x in &mut arr`.
  A chunk binding borrows a per-block copy of the chunk and cannot leave its block.
- **A `match` guard only reads**: no move, no assignment, no `&mut` borrow, no `?` (E0505).
  An arm with a guard binds a non-Copy part by value only if its type is `Frozen` (E0505
  `binding`): generic code that matches a `T` part under a guard needs `T: Frozen` (or
  `T: Copy`), and the bound spreads to its callers. `Frozen` asks for more than the rule needs
  (no `UnsafeCell` in the part's own bytes): a non-Copy part that points to interior
  mutability (a `&mut` to it, a `vec.Vec<atomic.U32>` buffer, a non-Copy view holding a `&` to
  a `Cell`) and a view that holds a fn value are rejected although binding them is safe: the
  copy and the part share what they point to. Match on a reference (`match &x`), ignore the
  part, or test in the arm.
- **A temporary ends with its statement; there is no constant promotion.** `let r = &f();` is
  E0501: write `let t = f(); let r = &t;`. `&4u32` cannot be returned.
- **A write through a reference to a temporary is not an error.** An assignment to a temporary or
  a `const` (`mk().x = 1`, `C.x = 1`, `arr()[0] = 5`) is E0503, but a write through a `&mut` of
  one is accepted and lost with the value at the end of the statement: `hh().pm().x = 1` (its
  destructor sees the new value), `*&mut C.x = 1` and `C.set(2)` (the const keeps its value).
  Bind the value first: `let mut t = hh(); t.pm().x = 1;`.
- **Each cast of a `&mut` to a raw pointer is a new reborrow.** `m as *mut T` is `&mut *m`, so
  two casts of one `m` are two exclusive borrows: after `let p = m as *mut u32; let q = m as *mut
  u32;`, a write through `q` (or through `m`) makes `p` unusable, and using `p` is undefined
  behaviour (borrow-model.md M4, M7). The compiler accepts it and the native program runs.
  Cast once and copy the pointer: `let q = p;`.
- **`Drop` impls only on a struct or enum of the same package** (E0419). A `Drop` impl may not
  overlap a `Copy` impl by head (E0416), even if no instance is both. A destructor is no function
  value (E0909).
- **Operator traits only on `Copy` types** (E0422); an operator copies its operands, so a generic
  one needs `T: Add + Copy`.
- **No operator impl on a fn type** (E0420): the operator traits and fn types both belong to
  `std`, so `impl Add for fn(u32) -> u32` is outside both packages. A trait of your own may be
  implemented for a fn type: `impl Twice for fn(u32) -> u32` gives `f.twice(1)`.
- **A call through a function value is as precise as its flow.** A function-typed place is
  followed only while every use of it is one of: its declaration, a plain assignment to it, a copy
  of its value as a callee, a call argument, a `let` initializer, the source of an assignment, a
  struct-literal field, or a returned value. Any other use (a borrow `&x` / `&mut x`, a method
  receiver, an operator operand, an `if` or `match` arm, an array or tuple element, a struct
  pattern) makes its calls reach every function value of the same type. With `without(..)`, a
  lock rank, `rec` or the stack bound this can give a false error.
- **A method call on a param with two bounds of one trait is ambiguous** (E0908):
  `U: Conv<u32> + Conv<u64>` needs `Conv::<u64>.c(a)`.
- **Const parameters are unsigned integers** (E0201), and a const argument has the type of its
  parameter: a `usize` const cannot be a `Mutex` rank, which is a `u32`.
- **A `Drop` impl on a call cycle needs `rec fn drop`** (E1402).
- **A constant index past the length of an array is an error also where no run comes** (E0225, as
  E0205 for a shift amount): with `const WIDE: bool = false;` and `a: [u8; 4]`,
  `if WIDE { return a[7]; }` is rejected. Bind the index first: `let i: usize = 7; return a[i];`.
  An initializer is no exception: with `const N: usize = 2;` and `const T: [u8; N] = [1, 2];`,
  `const X: u8 = if N > 2 then T[2] else 0;` is rejected, though the arm is not taken. No `let` fits
  there: write the index as an expression, `T[N + 0]`, or call a fn that binds it. Only in the
  length of an array type is an arm that is not taken left out.
- **An operation on constants that must trap is an error also where no run comes** (E0203 cases
  `overflow` and `div-zero`): `255u8 + 1`, `-MIN`, and `x / 0`, `x % 0`, `x /= 0` for every int `x`.
  A shift amount is E0205.
  - Constant in a body: an int or byte literal, the name of an int const or static (not a `static mut`), and
    `-`, `~`, a binary operator, or one `as`, `as%`, `as|` between int types on constants, in
    parentheses too. Nothing else is: no local, const param, field or element of a const, call
    (`size_of`, `len` and int methods such as `div_ceil` included), value `if`, or second cast of
    `K as u8 as u32`. Such an operation still traps at run time.
  - No error where constants keep the operation from running: an arm or a loop body behind a
    condition, or an operand after `&&` or `||`, that constants decide; the body of a `for` over an
    empty range of constants; what follows a statement that always leaves, such as
    `if N == 0 { return 0; }`; any arm of a `match` on a constant. Decided by constants: `true`, `false`,
    a `bool` const, a comparison of constants, `u < 0` and `u >= 0` of an unsigned `u`, and `!`, `&&`,
    `||` of these.
  - Another guard does not help: with `const N: usize = 0;`, `for _ in xs { t = t + k / N; }` is an error
    though `xs` is always empty. Bind the constant first: `let n = N;`.
- **An index that fails whenever it is reached is an error also where no run comes** (E0226), when
  only one of these keeps runs out:
  - a fact on a length or param used through more than one step: `if k < 2 { if k * 4 > 8 { .. } }`,
    or `if s.len() == 4 { let end = s.len() - s.len() % 8; while i < end { .. } }`;
  - two tests of one `bool`: `if b { if !b { .. } }`;
  - a count that a loop makes out of constants: `while v < N { v = v * 2; lg = lg + 1; }`, then
    `for i in 0..lg - 2 { .. }`;
  - a `return` that every run takes before it: `for x in xs { if *x == key { return i; } }` where the
    key is always there, or a call that never comes back for a reason inside the called fn;
  - its callers: a fn that nobody calls, or only with values that do not reach the place.

  Take the index from a fn without an `ensures` (`xs[at(i)]`, `fn at(i: usize) -> usize { return i; }`),
  or put the place into a generic fn: the check stays there and traps if a run comes.
- **One type depth limit (1,000)**: a type nested deeper is E0005.

## 4. Targets and tooling

- Linux only.
- `check` accepts some programs that `build` cannot build; the build exits 2 with a reason:
  - `dispatch fn main() -> i32 { _ => m0, }` and `fn main<T>() -> i32 { return 0; }` build to "the
    program has no `fn main` in its root module"; `fn main(x: u32) -> i32 { return 0; }` to
    "`codegen` is not implemented yet: `main` with parameters". Write a plain `fn main() -> i32`
    that returns `pick()` of a `dispatch fn pick() -> i32 { _ => base, }`.
  - A fn with a 256-bit vector param and `needs(avx2)` used as a value builds on x86-64 only.
    `fn w(v: f32x8) -> f32 needs(avx2)` with `sink(w)`, `fn sink<T: view>(x: T) -> u32`, passes
    `check --target aarch64-linux`, and the AArch64 build fails with "reference to fn `main.w`
    without a body". A written `fn(f32x8) -> f32 needs(avx2)` type is E0702 there. Call `w`
    where the fn has `needs(avx2)`, or use `f32x4` (a value of it builds).
- `stave` checks a body at most 64 times: each check collects the trait questions it can ask, and
  the next one starts with their answers. A body that still waits after the 64th leaves the
  expressions that depend on a missing answer untyped (`?` in the `types` dump), and `stave`
  reports no diagnostic for them.
- `stave` refuses (exit 2, stage `typeck`) a program whose call graph reaches 2,097,152 nodes,
  where the registry gives E0902 case `graph`, and one whose graph has more than a tenth of that
  when the graph may lack some nodes (a body or call it does not decide). Reaching the
  limit is slow when instances branch: a `Drop` impl of `W<T>` that makes a `W<Option<T>>` and a
  `W<Option<(T, u8)>>`, and a `main` that makes a `W<u32>` (15 lines), is refused after about
  75 s and 5 GB: the graph spends about six times as long on each of its nodes as on a plain fn's.
  Stop the type arguments from growing.
- E0226 leaves out a bounds check that always fails in an instance of a generic fn, a closure with
  params, or a kernel, and one behind a test the compiler does not follow (a load, a call result).
  `stave bounds-report` and `stave trap-report` list the first and the last with class `always`
  ([cli.md](cli.md)). Such a row can stand at a place of a right program that no run comes to: where
  E0226 is wrong (§3), behind an `if` on a constant (`const WIDE: bool = false;`, then
  `if WIDE { let i: usize = 7; return a[i]; }`), or behind a test of a value the prover does not
  follow.
- `thread.par_for` and `par_for_mut` start their threads at every call and join them before
  returning; there is no pool. A call uses one worker per CPU of the affinity mask, the caller
  included, and at most one per index. A call in a loop pays the thread starts every time, and a
  `par_for` inside a `par_for` body starts threads of its own, so the counts multiply.
- Scalar code is slow next to `-O2`: `--release` inlines small functions, assigns registers, cleans up
  slice accesses and moves arithmetic on unchanged values out of loops, but no scalar loop is
  vectorized.
- Two searches of `--release` give up on a huge function. The result is the same program, slower:
  - Register assignment stops after 50 million block visits of its liveness walk and keeps every
    value of the function in its stack frame (the speed of a debug build). A function of values
    `let a0: u32 = n +% 1;`, each read at the end, then `if n == 7 { s = s +% 1; }` (a different
    constant each) and a loop of 10^9 steps: 0.65 s with 500 values and 500 `if`s, 0.59 s with
    5,000 and 4,000, 1.65 s with 10,000 and 4,000 (a debug build: 1.54 s). Split the function.
  - The merge of a repeated loop step (`let nx = i + 8;` after the test `i + 8 <= n`) looks at
    most 4,096 blocks for the loop head: with 4,096 `if`s between it and the back edge the
    `add 8` appears once in the code, with 4,500 twice.
- C code can call Stave (a `kind = "lib"` package for x86-64 Linux, [native-lib.md](native-lib.md)).
  Stave can call C on x86-64 and AArch64 Linux (`extern "C"` imports with `[target.<T>.link]`,
  [cli.md](cli.md)): shared libraries only, no structs by value, no C callbacks yet, and
  `kind = "lib"` packages may not reach imports. `aarch64-macos` links through `.tbd` stubs and
  `ld64.lld`; an `extern "C"` export there may not have the name of a libSystem function that the
  runtime imports (E0812 `runtime`). The Windows targets link through import libraries that the compiler writes and
  `lld-link`; the same rule holds there for the functions of `kernel32.dll` that the runtime calls.
  A module with a `[target.<T>.link]` entry for one Linux target silently defaults to `libc.so.6`
  on the other until startup reports any missing function. On `wasm32` an import is a function the
  host supplies (module `env`). On `aarch64-none` a program that calls an import cannot be built; a
  debug build refuses it also where only a fn that is never reached makes the call, and `--release`
  then builds.
- `build`, `run`, and `test` work for `aarch64-linux`, debug and release. For that target SVE and
  SVE2 are check only, and a `kind = "lib"` package and f16/bf16 vector arithmetic are refused
  (casts to and from f16/bf16 lanes work). GPU host code builds, but `gpu.probe()` there always
  returns `NoDriver`. CI runs the AArch64 programs under qemu-aarch64 (required) and on an AArch64
  machine (advisory).
- `aarch64-macos` needs macOS 14.4 or later; 14.4 itself is not tested. Sockets, `kind = "lib"`, GPU host
  code, and the compiler itself are not built for it. Where it differs from Linux:
  - SIGBUS is signal 10, so a misaligned access or a read past the end of a mapped file ends with
    status 138, not 135. A report of a sent signal names pid 0 as the sender. The system does not
    say whether a signal was sent: one that arrives after a page fault on memory that is gone by
    then is reported as a fault at that address, a sent SIGBUS then as SIGSEGV with status 139.
  - A path has at most 1,024 bytes. APFS refuses names that are not UTF-8 and usually takes `A` and
    `a` for one name. A folder that the system protects answers `Error.Os(1)`, not
    `PermissionDenied`. `remove_dir("link/")` removes the empty folder the link names, and
    `create_dir_all("dangling/")` makes the target. A synced write waits for the drive itself.
  - `std.process.run_image` writes the image to a file `stave-<16 hex digits>` in `$TMPDIR`, else
    `/tmp`, and removes it; a parent that is killed or panics meanwhile leaves it. It fails with
    `Error.Os(24)` when the file's descriptor would be above 4,095, whatever the process limit. A
    copy of an Apple program is killed by the system. C code of the program that forks while Stave
    makes a pipe may pass an end of it on.
  - The runtime ends a program through libSystem, whose stack need is not known. So main always gets
    `[run] stack` (8 MiB), and so does a thread unless it can reach no C code: a bound that the
    compiler computes on Linux is not used, and a smaller `[run] stack` can overflow.
  - `thread.workers()` is the number of CPUs switched on; there is no affinity or quota.
  - `without(unsafe)` refuses a fn that prints, opens files, or reads the clock (E1401), because the
    imports of the runtime count as the program's own.
  - Signals sent by another process while a thread starts or ends, or many of them while standard
    error is full, can end the program without a report; the status is that of the signal.
- `x86_64-windows` and `aarch64-windows` need Windows 10 version 1809, Windows Server 2019, or Windows 11 (ARM64: Windows 11).
  Only build 26100 was used for tests on x86-64.
  Sockets, `kind = "lib"`, GPU kernels, programs without a console, 32-bit Windows, and the compiler itself are not built for them;
  `gpu.probe()` returns `NoDriver`. Where they differ from Linux:
  - C `long` and `unsigned long` have 32 bits: declare them `i32` and `u32` (`DWORD` is `u32`, `BOOL` is `i32`), also where a header
    for Linux needs `i64`. The compiler cannot see the difference. `size_t` and pointers have 64 bits.
  - A program that names a DLL or a function that the system does not have is built, and does not start: it writes nothing and ends
    with status 0xC0000135 (no such DLL) or 0xC0000139 (no such function). On a desktop the system may first show a box that
    somebody must close.
  - The start of a program adds `SEM_FAILCRITICALERRORS` to the error mode of the process, so that the system answers with an error
    instead of a box. The children of the program get this mode too.
  - A fault in C code or in a function of the system goes to the handlers there first (`__try`), and ends the
    program as a fault in Stave code does if none of them takes it. A stack overflow there is always reported at once. A vectored
    handler that a DLL has added behind the one of the runtime is not asked about a fault in Stave code. A fault in foreign code
    that moves the stack pointer (on ARM64: or overwrites the link register) and has no unwind table may end the program with the
    system's status and without a report.
  - On ARM64 the report of a misaligned atomic access says `address unknown`: the system names no address for it.
  - The image has no debug information (PDB) and no unwind tables: a debugger shows no names and may not see the callers of a fn,
    and an exception that C or C++ code throws through a Stave frame ends the program.
  - The whole stack of `main` and of each thread is committed at the start, 9 MiB with the default `[run] stack`. That counts
    against memory plus page file of the machine, also where the pages are never touched; a program whose `[run] stack` does not
    fit there does not start.
  - The runtime ends a program through `kernel32.dll`, whose stack need is not known, so `main` gets `[run] stack` nearly always.
  - `without(unsafe)` refuses a fn that prints, opens files, or reads the clock (E1401), as on macOS.
  - The status that `main` returns is not cut to 8 bits: 300 stays 300. A program that a fault ends has the status that a shell shows
    on Linux, 128 plus the signal number.
  - A fault less than about 4 KiB above the guard of a stack is reported as StackOverflow with status 101, not as SIGSEGV with 139.
  - The end of a program runs no code of a DLL: text that a C library still holds in a buffer is lost.
  - `thread.workers()` is the number of processors; a processor mask of the process does not lower it.
  - `/` and `\` both separate the parts of a path that a file call takes, but `std.path` knows only `/`: `C:\x` is not absolute there.
    `write_file_atomic` and `write_temp` answer `Error.Os(22)` for a last part with a `:`, such as `a:b` or `C:name`.
  - A `:` in the last part of a path names a stream of the file, as the system reads it: `write_file("a:b", ..)` makes a file `a`
    that looks empty, and `read_dir` lists only `a`.
  - A name that ends in a dot or a space is listed and can be opened only with `//?/` in front; `CON`, `NUL`, and the like are devices.
  - A file used as a folder answers `NotFound`, and so does a name of more than 255 characters; a folder renamed into itself
    answers `PermissionDenied`.
  - Of the permissions only "read-only" is kept: a file shows 0644 or 0444, a folder 0755, the owner is 0. A link has size 0.
  - `std.env.var` takes `a` and `A` for one letter, as the system does, but only for ASCII letters.
  - `std.process.run_image` writes the image to `image.exe` in a new folder `stave-<32 hex digits>` in the temp folder of the system and
    removes both; a parent that is killed or panics meanwhile leaves them. An exit status above 255 is passed on. A handle that a
    parent opened for overlapped use does not work as standard input, output, or error. A working folder whose full path has more
    than about 260 characters answers `Error.Os(20)`: the system starts no program there.
  - `x86_64-windows` reads the TLS slot that holds the thread's block straight from the thread's block of the system. Microsoft shows
    the field and advises against it. The start checks that it reads back what `TlsSetValue` stored, and ends the program with a
    report if not.
- In an x86-64 or AArch64 executable, an `extern "C"` export entered from foreign code runs without
  the runtime's start-up (`runtime.start.entry`): no thread pointer is set, the CPU feature word is
  not filled, no signal stack or SIGSEGV handler is installed, and no stack is mapped. Its
  behaviour is undefined; build a library for that. On wasm32 the runtime state is statically
  initialized, so a host may call an export without `_start`.
- A C library: a failed call leaks what it had allocated and runs no `drop`; it cannot use threads or
  child processes; a panic in the runtime's own code ends it for good. Debuggers and profilers do not see
  the host's frames below an export, and AArch64, Windows, and macOS libraries are not built.
- GPU: tested by hand on one device, an RTX A6000 (`gpu-sm86`), not in CI. `stave test` runs no
  tests on `gpu-sm86`.
