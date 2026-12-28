# Contract: C libraries for x86-64 Linux

`stave build` of a `kind = "lib"` package for `x86_64-linux` (or `-v2` to `-v4`) writes a relocatable
object with the package's C exports, for a C linker to put in a shared library or an executable. This
file says what the host program gets, what it must do, and the numbers the compiler and the runtime
share. How the object is made: [intrinsics.md](intrinsics.md) "Library builds",
[obj-input.md](obj-input.md) "Relocatable file".

## Build

| command | writes |
|---|---|
| `stave build` | `./<name>.o`, mode 0644 |
| `stave build -o OUT.a` | an archive with the member `<name>.o` |
| `stave build -o OUT` | the object, for any other name |

- Exports: every `extern "C"` fn with a body, in any package of the program, `pub` or not, under its
  own name. A library without one is E0108 (`no-export`).
- Five more, in every library: `stave_set_hooks`, `stave_panic_count`, `stave_last_panic_copy`,
  `stave_last_panic_ptr`, `stave_last_panic_len`. An `extern "C"` fn of such a name is E0812 (`library`),
  and so is one of a name with a meaning to the linker (`linker`): `_init`, `_fini`, `_DYNAMIC`,
  `_GLOBAL_OFFSET_TABLE_`. Two Stave objects in one image clash on the five names ("Several libraries in
  one process").
- Without `--all-fns` ([cli.md](cli.md)), code that no export reaches is not in the object, and does not stop a build. One exception: when an export
  reaches a call of a fn value that no value can reach, every fn that reached code names as a value is kept,
  and one a library can't hold (it starts threads, say) stops the build (exit 2).
- Every other symbol is local, and nothing is undefined: no libc, no TLS, no constructors.
- C imports: an export that reaches an `extern "C"` import is refused (exit 2).
- For each export, in source order, the build prints ``stack: export `name`: N bytes``, the stack it uses
  down to its next stack check, with the arguments it takes on the stack. The library's own entry code, under
  3 KiB, is not in N; the check against `stack` counts it. A debug build needs more than a release build, so a
  package may fit its `stack` in release only.
- Other targets: AArch64 is refused (exit 2). `wasm32` builds a module instead
  ([intrinsics.md](intrinsics.md)). `stave run` of a library is refused (exit 2); `stave test` runs its
  `test fn`s as an executable does.

### `[lib]` in `stave.toml`

Read from the root package. Every key is optional.

| key | value | meaning |
|---|---|---|
| `host` | `"linux"` (default), `"hooks"` | the library makes its own system calls, or none: the host gives it memory ("Hooks") |
| `panic` | `"return"` (default), `"abort"` | what a failed call does ("Panics") |
| `stderr` | `false` (default), `true` | whether the report of a failed call also goes to fd 2; `host = "linux"` only (E1002 with `"hooks"`). The write waits as long as fd 2 does: a full pipe nobody reads blocks the failed call |
| `stack` | a size from `"4KiB"` to `"1GiB"`, default `"8MiB"` | the stack a call gets, at least |

A bad key or value is E1002. So is `[run]` in the root package when `stave build` writes a C library; a
`wasm32` module, a dependency, and `stave check` accept it. So does `stave test`, except in a package that
also has `[lib]`: it builds that one as a C library. In a `bin` package `[lib]` is checked and has no effect.

### What a library cannot do

| rule | code |
|---|---|
| start a thread or a child process, or use the GPU, in a fn an export reaches | E0814 |
| export a fn that returns `never` | E0815 |
| with `host = "hooks"`: reach a system call from an export; each has an implied `without(io)` | E1401 |

In a library `Mutex.lock`, `try_lock`, `lock_pair`, and `Once.get_or_init` have the effect `trap` ("Panics":
a poisoned lock), so a fn `without(trap)` that locks compiles in an executable and is E1401 in a library.

`stave check` reports them too (E0108 only `build`). `stave effects`, `loops`, `dup`,
`bounds-report`, and `trap-report` read a library as an executable's code and do not.

### Link

```text
gcc -shared -nostdlib -Wl,-z,text,-z,now,-z,noexecstack,--no-undefined -o libX.so X.o
```

- For .NET add `-z nodelete` (".NET").
- `-z pack-relative-relocs` makes the file smaller, and needs glibc 2.36 or later at run time. An older
  loader ignores the packed relocations; the first call then fails with kind `Assert` and leaves the library
  dead, instead of reading wrong tables.
- `ld.lld` takes `-shared` with the same `-z` options. A plain `gcc -shared X.o` works too: the
  C start files then add four weak undefined symbols and their sections, and an export must not be named
  `__gmon_start__`, `__TMC_END__`, or `__dso_handle`.
- An archive needs `-Wl,--whole-archive X.a -Wl,--no-whole-archive`: a linker takes a member only when
  something refers to it.
- Local names stay in the object, for `perf` and `gdb`. `-Wl,-s` drops them.

### Several libraries in one process

Every Stave library exports the same five `stave_*` names, and the ELF loader binds a name to the first
library that defines it. A program linked with two of them sets the hooks of one twice, and the other has
none. Do one of these:

- load each with `dlopen(path, RTLD_NOW | RTLD_LOCAL)` and look its names up with `dlsym` in its own handle;
- link each `.so` with a version script that keeps the five names local, when the host does not need them;
- rename the five in each object before the link: `objcopy --redefine-sym stave_set_hooks=x_set_hooks ..`.

## Calls

- Any thread may call an export, at any time, several at once, on a stack of any size: Stave code runs on
  a stack of its own ("Contexts"), the host's stack holds only the entry code.
- Arguments and results are as in the System V x86-64 psABI. The bits above a narrow integer or `bool`
  argument may hold anything. The control bits of MXCSR and the x87 control word are put back as the call
  found them; Stave code runs with their defaults, and may leave exception flags of MXCSR set. The direction
  flag must be clear, as the psABI says.
- The first call reads the CPU's features. A CPU without a feature of the `--target` baseline makes the
  library dead, with a report of kind `UnsupportedCpu`.
- The library installs no signal handler, changes no signal mask, alternate stack, `fs`, or `gs`, starts
  no thread, reads no environment variable and no entropy, and writes nothing on its own. `std.env` is
  empty, `STAVE_CPU` and `STAVE_DISPATCH_TRACE` have no effect. `io` that its own code does works with
  `host = "linux"`.
- **Signal handlers.** Exports and `stave_set_hooks` are not async-signal-safe: a handler that interrupted a
  call may wait for ever for a lock the call holds. A handler may call only the four queries ("Panics").
- **`fork`.** The child has only the thread that called `fork`. If another thread was in a call then, the
  child must not call the library, not even once: locks and the first call's set-up may be half done for
  ever. `fork` followed by `exec` is always fine.
- **Never unload the library.** `dlclose` gives back neither the contexts nor the allocator's memory, and
  hooks and pointers into the library stay behind.

## Panics

A panic ends the call, not the process. With `panic = "return"`:

- The export returns the zero of its type (0, null, +0.0, false). Before it returns, the **panic hook**
  runs exactly once, on the calling thread and its own stack, with the report's text and kind. It never
  runs for a call that returned normally, so a host tells a legal zero from a failed call by a
  thread-local flag it clears before the call and the hook sets.
- A call fails when it panics, or when it is refused at entry: no memory for a context (kind
  `OutOfMemory`), or a dead library (kind `Poisoned`, naming the panic that ended it).
- **Without a panic hook a failed call aborts.**
- The report is the text an executable prints, at most 3512 bytes, cut before a character. The number in
  `(thread N)` names the context, not a thread.

| kind | value | kind | value |
|---|---|---|---|
| `Bounds` | 0 | `Unwrap` | 6 |
| `Overflow` | 1 | `UnsupportedCpu` | 7 |
| `DivByZero` | 2 | `Deadlock` | 8 |
| `Assert` | 3 | `Contract` | 9 |
| `OutOfMemory` | 4 | `Poisoned` | 10 |
| `StackOverflow` | 5 | | |

The queries may be called at any time, from a hook and from a signal handler too. None of them takes a lock:

```c
uint64_t stave_panic_count(void);                          /* failed calls so far */
size_t   stave_last_panic_copy(uint8_t *buf, size_t cap);  /* the last report, cut to cap; its full length */
const uint8_t *stave_last_panic_ptr(void);                 /* its bytes; later panics rewrite them */
uint32_t stave_last_panic_len(void);
```

`stave_last_panic_copy` returns 0 when no call failed yet, and also when other calls failed so fast that each
of its 1000 tries met a new report. Bytes of `buf` past the copied text may be set to 0. While a call is
still storing its report, the last report is the one before it. `stave_last_panic_ptr` and
`stave_last_panic_len` are two calls: they fit together only while no other call fails.

### What a failed call leaves

1. No code of the call runs after the panic: no `drop`, no `ensures`, no unlock. Its heap blocks leak, and
   a host buffer it was writing may be partly written.
2. Each `std.sync` mutex it held, and each `Once` whose fn it ran, is *poisoned* and its waiters wake. A
   later `lock`, `try_lock`, `lock_pair`, or `get_or_init` of one panics with kind `Poisoned`, and that
   call fails the same way.
3. Nothing stays on the host's thread: the state of a call is in its context, and no later call sees
   it.
4. A panic inside the allocator or another part of the runtime that holds its lock, a call that holds more
   than 16 locks, or a panic while a report is made leaves the library dead: every later call fails at
   entry.
5. Calls on other threads go on. They fail only at a poisoned lock, so state of independent sessions
   belongs behind a lock per session. In a dead library a call that waits for a lock fails with kind
   `Poisoned` too, within a second, whatever the state of that lock.
6. Not covered: `static mut` data and memory behind raw pointers that the call left half changed (a
   `BTreeMap` whose `clear` panicked in a `drop` keeps an unspecified part of its entries and a wrong length
   until a later `clear` ends; no memory is damaged), and faults in `unsafe` code, which are signals of the
   host process.
7. Running out of stack is a panic (`StackOverflow`), on any host thread: the members of a call cycle and
   every fn made a fn value test the space left before they use it.

Leaving the panic hook by `longjmp`, an exception, or `pthread_exit` is undefined behaviour: the call still
holds its context, and the host's floating-point state is not put back yet.

### Abort

With `panic = "abort"`, or without a panic hook, a failed call runs the panic hook if there is one, then the
`abort` hook if there is one, which must not return. Otherwise a `host = "linux"` library writes the report
to fd 2 and ends the process by `SIGABRT`, as C's `abort` does: it unblocks the signal and sends it to its
thread, and if a handler returns, sets the default action and sends it again. A `host = "hooks"` library
executes `ud2` (`SIGILL`).

## Hooks

```c
typedef struct stave_hooks {
    uint32_t size;       /* sizeof(stave_hooks) */
    uint32_t version;    /* 1 */
    void *ctx;           /* the first argument of every hook */
    void *(*alloc)(void *ctx, size_t size, size_t align);
    void  (*free)(void *ctx, void *p, size_t size, size_t align);
    void *(*realloc)(void *ctx, void *p, size_t old_size, size_t align, size_t new_size);
    void *(*map)(void *ctx, size_t size, size_t align);
    void  (*unmap)(void *ctx, void *p, size_t size);
    void  (*panic)(void *ctx, const uint8_t *msg, size_t len, uint32_t kind);
    void  (*abort)(void *ctx);
    int32_t (*wait)(void *ctx, uint32_t *addr, uint32_t expected, uint64_t timeout_ns);
    void  (*wake)(void *ctx, uint32_t *addr, uint32_t n);
} stave_hooks;           /* 88 bytes */

uint32_t stave_set_hooks(const stave_hooks *hooks);
```

| result | meaning |
|---|---|
| 0 | set; the struct was copied |
| 1 | an export already ran, or hooks were set before |
| 2 | `hooks` is null, or `size` or `version` is not one the library knows |
| 3 | a required hook is missing |

| hook | `host = "linux"` | `host = "hooks"` | what it does |
|---|---|---|---|
| `alloc` | optional, with `free` | required | memory at a multiple of `align`; null is a panic of kind `OutOfMemory`, or the `Err` of a `try_` fn. `size` may be anything up to the top of `size_t`: rounding it up must not wrap |
| `free` | optional, with `alloc` | required | gives back any pointer `alloc` or `realloc` returned, in whichever call |
| `realloc` | optional | optional | without it: `alloc`, copy, `free` |
| `map` | not called | required | `size` bytes at a multiple of `align`, for the life of the process: the contexts. They need not be zero, and may be committed on first touch. The memory must lie below 2^47, or the call is refused as without memory. On Linux keep huge pages away from it (`MAP_STACK`, or `madvise` with `MADV_NOHUGEPAGE`): with them every context costs 2 MB at once |
| `unmap` | not called | not called | reserved |
| `panic` | optional | optional | the report of a failed call: `len` bytes of UTF-8, valid during the hook, and the kind |
| `abort` | optional | optional | must not return |
| `wait` | optional, with `wake` | optional, with `wake` | sleeps while `*addr == expected`, at most `timeout_ns`; may return early. Without it a `host = "hooks"` library spins |
| `wake` | optional, with `wait` | optional, with `wait` | wakes at most `n` threads that wait at `addr`; `addr` is only the key of the waiters: its memory may be gone already |

- Set them once, before the first export. Later is result 1.
- A hook runs on the thread that called the export, on its own stack, during the call, with the default
  MXCSR; hooks of several calls may run at once. The library holds none of its runtime locks then, but the
  call may hold locks of the library's code: from a hook call only the four queries.
- `ctx` is one value for the library. A host that routes by session keeps the current session in a
  thread-local that it sets around each call.
- **An arena per session is wrong for `alloc`.** Memory allocated in one session's call may belong to the
  library (a static, a table that grew) and be freed in another's. Give the library one allocator; use the
  thread-local for accounting, and return null over a quota. To take back what failed calls leaked, restart
  the process after some number of panics.

## Contexts

A call runs in a *context*: R bytes at a multiple of R, where R is the smallest power of two that holds
`[lib] stack` and `CTX_FIXED`. The base of the running context is `rsp & -R`. A library keeps as many as
calls ever ran at once, and never gives them back; only touched pages use memory.

Free contexts are a lock-free stack. Its one word holds the address of the first, bits log2(R) to 46, and in
the other 17 + log2(R) bits a count that each take and each give raises by one. Another thread's calls can
fool a thread that is stopped between reading the word and replacing it only when they raise the count by a
multiple of 2^(17 + log2(R)) meanwhile: 2^34 calls for the smallest R (2^18), 2^40 for the default.

| offset | size | holds |
|---|---|---|
| 0 | 400 | the runtime's block (`runtime.block.Block`) |
| `CTX_HOST_SP` = 400 | 8 | the host's `rsp` in the entry code |
| `CTX_RESUME` = 408 | 8 | where a failed call goes on |
| 416 | 3680 | the runtime's fields of the call (`runtime.ctx.Ctx`) |
| `CTX_PAGE` = 4096 | `CTX_GUARD` = 65536 | the guard, no access with `host = "linux"` |
| `CTX_STACK_LO` = 69632 | R - `CTX_FIXED` | the stack of the call; its top is R - 69632 |
| R - 69632 | 4096 | one page, no access with `host = "linux"` |
| R - 65536 | `CTX_REPORT_STACK` = 65536 | the stack that a panic's report runs on |

`CTX_FIXED` is 139264, so `stack = "1MiB"` gives R = 2 MiB and a stack of 1957888 bytes, and the default
gives R = 16 MiB. `CTX_HEADROOM` = 32768 bytes of each stack are kept free for a signal frame of the host:
a stack check counts them as used, and the build refuses (exit 2) an export whose bound, its stack
arguments included, does not fit without them. The constants are `obj.stub.CTX_*`; the runtime reads the same layout.

## .NET

1. Use the exact C types: `uint` for `u32`, `nint` or `byte*` for a pointer, `[MarshalAs(UnmanagedType.U1)]
   bool` for `bool` (one byte). Never `[SuppressGCTransition]`: a call may be long, and hooks go back into
   managed code.
2. Call `stave_set_hooks` once before any export (a static constructor or `[ModuleInitializer]`). Hooks are
   static `[UnmanagedCallersOnly]` methods passed as `delegate* unmanaged`; `ctx` is 0 or a `GCHandle` kept
   for the life of the process.
3. The panic hook copies the text and sets a `[ThreadStatic]` status. The binding clears it before each
   call, and throws after the P/Invoke returned if it is set. No exception may leave a hook.
4. `alloc` and `free` are for the whole library ("Hooks").
5. Never `NativeLibrary.Free` the library ("Calls"). Link with `-z nodelete`.
6. A session whose call failed is dead: do not call it again, and do not destroy it, since its drop would run
   over inconsistent state. Leak it.
7. Debuggers, `perf`, and `createdump` see the stack only up to the export: there is no unwind information
   across the change of stack.
