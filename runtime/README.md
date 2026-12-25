# runtime (CPU)

The libc-free CPU runtime, written in Stave. Package
`runtime`; std depends on it. It serves the CPU targets only: for `gpu-sm86` the name `runtime`
is bound to the `runtime-gpu/` package instead (contracts/intrinsics.md "PTX"), with the same
module paths and raw `pub` signatures; std reaches it through `std/plat-gpu`, which gives them the typed names
of this package. std depends on the runtime, and the runtime on a part of std: the prelude and the
modules that import nothing of the runtime (`std.bytes`, `std.cell`, `std.tables`), and `std.atomic`,
which needs only `runtime.word`. An import cycle is E0102, so no other module of std can be used here.

| Module | File | Role |
|---|---|---|
| `runtime.start` | `start.stv` | `entry(sp) -> never`: argc/argv/envp/auxv, signal handler, main's stack + guard, run main, `exit_group` |
| `runtime.os` | `os.stv` | arch-neutral wrappers of the `syscalls.list` syscalls (raw result, `-errno` on failure); the only importer of `oscall.sys` |
| `runtime_x86_64.sys`, `runtime_aarch64.sys` | `{x86_64,aarch64}/sys.stv` | syscall numbers, `sc` (the one call of the `syscall6` intrinsic that takes a number from outside), `thread` (`clone3` or `clone`, in the arch's word order), ucontext PC offset (one arch package per build, below) |
| `runtime.alloc` | `alloc.stv` | global allocator over mmap/munmap/mremap with per-thread small-bin caches |
| `runtime.panic` | `panic.stv` | panic report, exit 101, SIGSEGV guard-page handler |
| `runtime.state` | `state.stv` | the process-wide state: `STATE`, a `static` of atomic words (start-up values, the thread registry, counters) and main's block |
| `runtime.block` | `block.stv` | the per-thread `Block` behind the thread pointer (thread id, user site, error trace, allocator caches, the depth of a library's own critical sections), all cells; `me() -> &Block` is the calling thread's own |
| `runtime.word` | `word.stv` | `Word32 Word64`: `load swap add cas` on `&self`, one atomic instruction each; std gets them as `plat.word` |
| `runtime.lock` | `lock.stv` | `Locked<T>`: a futex lock that owns its data, reached only through the guard `lock()` gives; its `Latch` hides the lock word, so no other module can unlock it |
| `runtime.futex` | `futex.stv` | `wait`, `wait_shared`, `wait_until`, `wake` on a borrowed `Word32` |
| `runtime.pages` | `pages.stv` | `Pages`, the one owner of a mapping: `map unmap resize split`, `fence` (guard pages; it unmaps everything when one cannot be protected), `words`; `Stack`, a list of idle mappings of one length |
| `runtime_own.blocks` | `own/blocks.stv` | the free lists of the allocator: `Bins` (a list per size class, linked through the first word of each block), `Dead` (a block nobody uses, by value), `Region` and `Stock` (memory not cut yet) |
| `runtime.errtrace` | `errtrace.stv` | the calling thread's error trace in its `state.Block`: `restart`, `push` (the compiler's hooks of `Result.Err(..)` and `?`), `clear`, `save` / `restore` (a `Trace` copy), all trap-free |
| `runtime.atomic` | `atomic.stv` | a three-state futex lock on a borrowed `Word32`: `lock_word try_lock_word unlock_word`. A word guards nothing by itself: whoever pairs it with data keeps the word private. `lock try_lock unlock` do the same on a raw word, for the GPU driver files and `std.gpu` |
| `runtime.thread` | `thread.stv` | threads: mapping = guard + stack + altstack + record, clone3 (clone if ENOSYS or EPERM), futex join on CLEARTID, ids, registry; `scope_spawn`/`scope_join` for `scope { spawn { } }`; `start`/`join`/`cpu_count` for std.thread |
| `runtime.link` | `link.stv` | the switches of library builds (contracts/intrinsics.md "Library builds"); `false` in an executable |
| `runtime.host` | `host.stv` | what a library build does in place of an executable's behaviour: the report and the end of a panicked call, the host's allocator, the cells of `std.sync`: `lock try_lock once_begin` take a word and give a view (`Held`, `Running`) that gives it back when it ends; `lock` calls `refuse` of its second argument, which does not return, when the mutex is poisoned or the library is dead, and an executable never does. An executable uses these three; the rest are stubs it never reaches. A library build puts `lib/host.stv` in its place |
| `runtime.ctx` | `ctx.stv` | one library call's context (`Ctx`, which starts with a `Block` and is `config.CTX_PAGE` bytes): the list of held cells and their poison marks, the phase of a report and its text, all cells behind safe methods; `here() -> &Ctx` is the running call's own. `Pool` keeps the free contexts. Both run in an executable too (`tests/runtime-ctx/`) |
| `runtime.lib` | `lib/lib.stv` | library builds only: `acquire` / `enter` / `release` / `refused` around every export (contracts/intrinsics.md "Library builds"), the first call's setup, `set_hooks`, the panic queries |
| `runtime.config` | `config.stv` | per-binary settings: the stack table, read as one slice of words (a stack without bytes gets `RUN_STACK`) |
| `runtime.cpu` | `cpu.stv` | feature word (contracts/intrinsics.md "CPU feature detection"): `detect()` probes (through `arch.cpu`) and closes under implication; `init()` checks it against the target baseline (`cpu_baseline()`; UnsupportedCpu), applies `STAVE_CPU` and `STAVE_DISPATCH_TRACE`, and stores it once in `WORD`, a `static mut` (start code, through the `cpu_init` intrinsic, only in programs that read the word, a dispatch body or `features()`, or whose baseline is above the arch's lowest); dispatch bodies load `WORD` directly, `features()` returns it, `trace(line)` writes a dispatch trace line |
| `runtime_x86_64.cpu`, `runtime_aarch64.cpu` | `{x86_64,aarch64}/cpu.stv` | `probe(hwcap, hwcap2)`: raw feature bits from CPUID + XCR0 (x86-64) or AT_HWCAP/AT_HWCAP2 (AArch64); imported only by `runtime.cpu` |

**System calls.** A call that touches memory takes it as a type, so its caller has no obligation: a
path is a `bytes.CStr`, bytes to read a `&[u8]`, bytes to fill a `bytes.Room` (a call that filled r bytes moves it on by
r), an argument list a `bytes.CList`. `fstat` fills `struct stat`, 144 bytes on x86-64 and 128 on AArch64.
`readlinkat` gives the target without a NUL and `-EINVAL` for a path that is no symlink. `ppoll` takes records of two
words (`i32 fd`, then `u16 events` and `u16 revents`) and gives the number of ready ones, 0 when the time is up; the kernel writes the time
that was left into `ts`, so it is lent `&mut`. `memfd_create` makes a file in memory, which `MFD_CLOEXEC` closes on
execve. `utimensat_now` sets both times of a path to now. `map_pages` gives fresh pages where the
kernel picks them. Calls that unmap or protect memory, start threads or install handlers stay `unsafe fn`: only
their callers know what lives there.

`syscalls.list`: the system calls a program makes, one per line, each an `NR_*` constant in every `sys.stv`
(the `unsafe-core` guard compares them). A row with an arch directory after the name (`arch_prctl x86_64`) is
that arch's own, and `exit compiler` is made by code of the compiler, the end of a thread: no `sys.stv` names it.
`panic.begin` and what it calls, down to `sys.sc`, hold no operation that can trap: a trap there would start the
report again.

## Per-arch selection: per-target dependencies

A built-in package may have a `stave.toml`; the loader reads it as for any package. Its modules
stay at the directory root (`os.stv` is `runtime.os`, no `src/`), and a subdirectory with its own
`stave.toml` is a nested package, not part of `runtime`'s modules. `runtime/stave.toml`:

```toml
name = "runtime"
kind = "lib"
[target.x86_64-linux.dependencies]      # every x86-64 level
arch = { path = "x86_64" }
oscall = { path = "x86_64" }
[target.aarch64-linux.dependencies]     # every AArch64 target (+sve, +sve2 too)
arch = { path = "aarch64" }
oscall = { path = "aarch64" }
```

`runtime/x86_64/stave.toml` names the package `runtime_x86_64`, `runtime/aarch64/stave.toml`
`runtime_aarch64`; each has two modules, `sys.stv` and `cpu.stv`. Dependencies of a built-in package are
built-in too (same layout; intrinsics allowed, E0805). `os.stv` does `import oscall.sys;` and `cpu.stv`
`import arch.cpu;`, so a build contains exactly one arch's syscall layer and every call is static: no
`dispatch`, no `needs`, no `cfg`. The two names let `runtime/hosted/stave.toml` replace the syscall
layer alone: with host hooks `oscall` is `runtime/hosted/x86_64/`, whose calls all fail with `-ENOSYS`
and which ends the process by `ud2`. A `gpu-sm86` build uses `runtime-gpu/` instead of this package.

## Compiler contract (backends)

`contracts/intrinsics.md` is the source of truth for the intrinsics, stubs, and table layouts
below; this section restates what the runtime expects.

**Entry.** `_start` calls `runtime.start.entry(sp: *const usize) -> never` (declared
`pub unsafe(..) fn`; only `_start` calls it).

**Traps.** Every failing check calls

```
runtime.panic.trap(kind: u32, site: u32) -> never
runtime.panic.trap_msg(kind: u32, site: u32, msg: &[u8]) -> never  // + one line `msg` (std.debug.assert, Option.expect, Result.expect_err)
runtime.panic.trap_err(kind: u32, site: u32) -> never  // + the thread's error trace (std's Result.unwrap)
runtime.panic.trap_err_msg(kind: u32, site: u32, msg: &[u8]) -> never  // + `msg` line, then error trace (std's Result.expect)
runtime.panic.requires_failed(clause: &str) -> never           // Contract at the user site, + the clause
runtime.panic.ensures_failed(site: u32, clause: &str) -> never  // Contract at the return, + the clause
```

`kind`: `KIND_BOUNDS 0, KIND_OVERFLOW 1, KIND_DIV_BY_ZERO 2, KIND_ASSERT 3, KIND_OUT_OF_MEMORY 4,
KIND_STACK_OVERFLOW 5, KIND_UNWRAP 6, KIND_UNSUPPORTED_CPU 7, KIND_DEADLOCK 8, KIND_CONTRACT 9, KIND_POISONED 10` (panic kind names; `Poisoned` only in library builds; shift amount >= width
is `Overflow`; `UnsupportedCpu` only from `runtime.cpu.init`, at `SITE_NONE`).
`site`: index into the compiler-emitted **site table**, `SITE_NONE = 0xFFFF_FFFF` for unknown.
Output: `panic: <Kind> at <file>:<line>:<col> in <fn> (thread <n>)` on fd 2, then `exit_group(101)`.
A panic during a panic exits 101 at once.

**User site**: before a call from a non-std/runtime package into a
std fn that may allocate (OutOfMemory) or panics for its caller (`std.debug.assert`,
`Option/Result.unwrap`, `Vec.get_ref/get_mut` Bounds), store the call's site id with
`runtime.panic.set_user_site(site: u32)` (or the same store inline: the `user_site` field of
the calling thread's `runtime.state.Block`). std reports `runtime.panic.user_site()`. In a program where some fn checks
a `requires` clause, user code also stores the site before a direct call of such a fn or of a
`dispatch fn`, and before every call through a fn value: `requires_failed` reports there.

**Error trace**: in fns of user packages, `runtime.errtrace.push(site)` where `?` on a `Result`
takes the error path (before the scope drops and `ensures` checks; site: the `?` token) and
`runtime.errtrace.restart(site)` after each evaluated `Result.Err(..)` constructor (site: the
`Err` token). Neither is a call-graph edge (no effect).

**Signals.** The compiler emits a C-ABI stub `__stave_signal(sig: int, info: *siginfo, uctx: *void)`
that calls `runtime.panic.on_signal(sig: usize, info: usize, uctx: usize) -> never`; its address is
the `signal_handler_addr()` intrinsic. A SIGSEGV fault (`si_code` > 0) with `si_addr` in
`[guard_lo, guard_hi)` reports `StackOverflow` at the faulting fn's name token (PC table); any
other SIGSEGV/SIGBUS prints `signal: <SIGSEGV|SIGBUS> at <file>:<line>:<col> in <fn> (thread <n>),
address 0x<a>, pc 0x<pc>` (`sent by pid <p>` for a sent one, `address unknown` for `SI_KERNEL`) and re-raises with the default action;
while another thread owns `panicking` it prints nothing and waits for that thread to end the process. Frames larger than `runtime.config.GUARD` (64 KiB) must be probed page by page
by the prologue, or an overflow can jump the guard. A fn on a call cycle that calls other code
off its cycle reads its reserve below its frame at entry every 60 KiB (contracts/intrinsics.md
"reserve table"), which needs a guard of at least 64 KiB on every stack.

**Alternate stacks.** Each thread has, above its stack, a report stack and a signal stack
(`sigaltstack`), each over a guard page (`runtime.panic.alt_len`). The trap entries above and
`abort` run on the report stack: the compiler's entry of each moves the stack pointer to the
block's `alt_top` unless it is already in that stack or `alt_size` is 0 (contracts/intrinsics.md
"Alternate stack"). So a trap at any depth reports without stack below the trapping frame; a
trap during the report stays there and exits in `begin`; a fault during the report (one that
runs past its guard) ends the process in `on_signal` with exit 101, and so does a second entry of
`on_signal` on one thread (a fault in the handler itself). A fault that is no stack overflow
gets the default action: SIGSEGV/SIGBUS reset, the signal raised again at the handler's own
thread (`tgkill`), then a fault of it, so the process is killed by a signal, never a normal exit. The report blocks SIGPIPE, so
a write to a closed stderr keeps exit 101. `runtime.panic.install` writes main's two words,
`runtime.thread.start` a thread's, before any user code runs on it; a thread whose
`sigaltstack` fails panics in `runtime.thread.entry` before its body.

**Tables** (read-only data; little-endian; addresses from `site_table()`, `pc_table()`, and
`stack_table()`):

- site table: `u64 count`, then rows of 32 bytes: `+0 file ptr u64, +8 file_len u32, +12 line u32,
  +16 fn ptr u64, +24 fn_len u32, +28 col u32` (line/col 1-based, col in bytes; fn = checked-IR path);
- PC table: `u64 count`, then rows of 16 bytes sorted by `pc_lo`: `+0 pc_lo u64, +8 site u32, +12 pad`
  (site = the fn's name token).
- stack table: `+0 default u64` (`[run] stack`; 0: `RUN_STACK`), `+8 main u64` (0: no bound),
  `+16 count u64`, then rows of 16 bytes: `+0 code u64` (a fn value's code address), `+8 bytes
  u64` (0: no bound). `runtime.config.main_stack` and `thread_stack(code)` read it.

**Main.** `main_addr()` is the address of the compiler-emitted C-ABI stub
`__stave_main(arg: usize) -> usize` (calls `main`, returns its status: i32 sign-extended, 0 for a
unit main). `call_on_stack(f, arg, top)` runs it on main's own stack.

**Allocator.** `runtime.alloc`:

```
pub fn alloc(size: usize, alignment: usize) -> *mut u8                 // never null; OOM panics
pub unsafe(..) fn free(p: *mut u8, size: usize, alignment: usize)
pub fn try_alloc(size: usize, alignment: usize) -> *mut u8             // null instead of OOM
pub unsafe(..) fn try_realloc(p: *mut u8, old_size: usize, alignment: usize, new_size: usize) -> *mut u8
```

Sized deallocation (no headers); `alignment` a power of two; size 0 → a dangling aligned pointer.
`try_alloc` and `try_realloc` return null where `alloc` panics `OutOfMemory`; a failed `try_realloc` leaves its block unchanged.

| Request | Served by |
|---|---|
| up to 32 KiB, alignment up to 4096 | one of 23 size classes (16 B to 32 KiB, powers of two and 1.5x between), cut from 64 KiB slabs of 4 MiB chunks; a cache per thread (below), shared lists behind one lock |
| up to 256 KiB, alignment up to 4096 | one of 6 more classes (48 KiB to 256 KiB). Each block is a mapping of its class's size: up to a third more address space than asked, no memory for an untouched tail. A freed block goes to a shared list behind a second lock while the lists hold at most 8 MiB together, else back to the kernel |
| above, or a wider alignment | a mapping of its own, unmapped by `free`. For an alignment above a page the mapping starts larger by the alignment, and both ends go back to the kernel at once |

An allocation takes the first block of its class from the cache in the calling thread's `Block`, without a lock,
and a free puts it back there. An empty cache takes the lock once: it gets one block and a
batch of blocks already cut (`TLS_BATCH`: 8, fewer for the large classes). When a free leaves two batches in the cache, one batch goes back
to the shared list under the lock. The cache is on from the moment the thread pointer
names the block, before the thread runs any code that allocates, until `flush_thread_cache` gives everything
back at the end of the thread.

`try_realloc` inside a class returns the same pointer. Between two classes it copies; between two
mappings, one of them above 256 KiB, it is one `mremap`. When the kernel refuses a mapping, here or
for a thread's stack, the free blocks of the 48 KiB to 256 KiB lists go back to it (`trim`) and the
request is tried once more, so a free block never makes an allocation or a thread start fail.
`mapped()` counts the bytes mapped for chunks and for blocks above 32 KiB, the free ones on the
lists included.

`alloc` is derived: `try_alloc` plus the `OutOfMemory` trap.
Planned: `allocator my.alloc;` provides only the fallible forms and `free` (`try_alloc`,
`try_realloc`, `free`, the signatures above) and the compiler binds `runtime.alloc`'s calls of
them to its module; `alloc` stays derived. Today the declaration is only parsed and
checked (at most one per binary, E0104), and release builds keep its module's `alloc`, `free`,
and `realloc` as roots; std's calls still go to `runtime.alloc`.

## Assumptions (not yet specified)

- **State block**: `runtime.state.STATE` is a zero-initialized `static` in writable data (.bss), because its
  fields are cells and atomic words: it exists before `start.entry` runs and needs no mapping. The
  start-up values (`argc` to `altstack_size`, the guard and stack bounds, `page_size`, `hwcap`, `tls_ready`)
  are written before main, while no other thread exists. A registry entry is four words, `lo hi guard_hi generation`:
  written under the registry lock and read without it by the signal handler, which believes an
  entry only when its generation is odd and the same before and after. `lo` is 0 in a free entry.
  The allocator's lists, the `pthread` symbols and the registry lock are `Locked` statics of
  their own modules. The page size is 4096 until `start` has read the auxiliary vector.
- **Thread block**: only its own thread reads or writes a `Block`, so its fields need no lock, and `Block`
  is not Sync, so a `&Block` cannot leave the thread. It has 400 bytes on every target. The compiler reads
  its first word (its own address: `fs:[0]` in a static x86-64 image, `gs:[0]` in a dynamic one, where glibc
  owns FS), `user_site`, and `alt_top` and `alt_size` at 160 and 168 (contracts/intrinsics.md).
  `in_signal` is 1 once `on_signal` runs, which never returns.
- **Stack sizes**: main's and each thread's stack size come from the compiler-emitted stack
  table (`stack_table()`, contracts/intrinsics.md): the computed bound, else `[run] stack`;
  `runtime.config.RUN_STACK` (8 MiB) is the default where the manifest sets none or there is no
  table.
- **Threads**: main runs on the start thread, switched onto its own mmap'd stack by
  `call_on_stack` (id 0, not in the registry). Other threads: runtime/thread.stv header. The
  allocator's shared lists are guarded by two futex locks (`SMALL` and `MEDIUM` in `alloc.stv`; the
  second may be taken while the first is held, never the reverse); `panicking` is
  process-wide (a second concurrent panic sleeps until the first report's exit). Each thread's id,
  user site, and error trace are in its own `state.Block`, found through the thread pointer
  (contracts/intrinsics.md "Thread pointer"): main's in `STATE`, set first by `start.entry`; a
  thread's in its record page, set by `CLONE_SETTLS`. If a thread cannot be created (no memory, the
  guard pages cannot be protected, clone fails) the program panics with "cannot create thread".
- **Who owns a thread**: a `Handle` is a started thread and an `Idle` a record that no thread runs on. Both
  are move-only and the only name of the record, so a second join, a second unmapping and a use of the
  record after it are E0502 or E0501 in `thread.stv`. `wait` takes the `Handle` and gives the `Idle` once
  the kernel has cleared `tid` or `pthread_join` has returned; `free` takes the `Idle`, leaves the registry
  and unmaps. `start` makes an `Idle` and gives it to `by_pthread` or `by_clone`, which returns the `Handle` of the started
  thread or the `Idle` again. A record has two parts: `Thread`, all that the running thread reaches, and `Owner` (its own
  pages, its `pthread`, the next `Handle` of a scope), which only a `&mut Idle` gives. The record's page starts with the
  thread's block, and the record is in its upper half. A handle
  outside `thread.stv` (`start`, `join`, the `usize` list of a scope) is a number, and turning it back into
  a `Handle` is the caller's promise.
- **A5** a fn value is two words, (code, environment) (contracts/checked-ir.md "Closures");
  runtime.thread stores and rebuilds one through `*const [usize; 2]`.
- **Names the compiler knows**: `read write openat futex fork execve` of `runtime.os`, `alloc try_alloc free realloc try_realloc` of
  `runtime.alloc`, the locks of `runtime.atomic`, the entries of `runtime.thread` and `runtime.panic`. The effects of a
  program follow from these paths (compiler/src/effects.stv), so a fn of this list keeps its module and its name.
- **Layouts used by pointer casts**: `&str`/`&[u8]` = (data, len) words; kernel structs are
  written as `u64` arrays (sigaction 4 words, stack_t 3 words, sigset 1 word, timespec `[i64; 2]`).
- Imports inside `runtime` are package-qualified (`import runtime.os;`: LANG.md lets the first
  segment name the own package); the arch package is reached through its dependency names
  (`import arch.cpu;`, `import oscall.sys;`).
