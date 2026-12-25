# runtime (WebAssembly)

The zero-import WebAssembly runtime, written in Stave. Package `runtime`, selected for `wasm32`
and `wasm32+simd128` targets in place of `runtime/`. It imports the modules of `std` that need no
runtime (`std.cell`, `std.bytes`, `std.tables`) and the small block lists of `runtime/own`, which
both runtimes share. Programs can import neither `runtime` nor `own`.

| Module | File | Role |
|---|---|---|
| `runtime.start` | `start.stv` | `entry_wasm()` and `entry(sp)` initialization; empty `argc`/`arg`/`env_at`/`hwcap` stubs |
| `runtime.os` | `os.stv` | `-ENOSYS` (`-38`) stubs for POSIX/Linux syscalls; `exit_group` calls `wasm_unreachable` |
| `runtime.alloc` | `alloc.stv` | The global allocator: small blocks (up to 32 KiB) from the lists of `own.blocks`, all others from `runtime.heap` |
| `runtime.heap` | `heap.stv` | Blocks with a header in linear memory over `wasm_heap_base` and `wasm_memory_grow`: `take give resize used` |
| `runtime.one` | `one.stv` | `One<T>`: a value that may be a `static` because this target runs one thread |
| `runtime.panic` | `panic.stv` | Static 4096-byte panic buffer (`stave_last_panic_ptr` / `stave_last_panic_len`) and `wasm_unreachable` trap |
| `runtime.state` | `state.stv` | `me()`: the one thread's `Block` of cells in static linear memory (`page_size` = 65536) |
| `runtime.errtrace` | `errtrace.stv` | Error trace ring in `state.Block`: `restart`, `push`, `clear`, `save`, `restore` |
| `runtime.atomic` | `atomic.stv` | The lock of one thread: `lock_word try_lock_word unlock_word` on a `Word32`, and on a raw word. Taking a word that is held never returns: no other thread could release it |
| `runtime.word` | `word.stv` | `Word32 Word64`: `load swap add cas` as plain loads and stores of linear memory |
| `runtime.futex` | `futex.stv` | `wait wake`, which do nothing here |
| `runtime.thread` | `thread.stv` | `cpu_count() -> 1`; traps on OS thread spawn (`start`, `scope_spawn`) |
| `runtime.config` | `config.stv` | Stack constants matching `runtime.config` |
| `runtime.cpu` | `cpu.stv` | Constant feature word from `cpu_baseline()` (`SIMD128` bit 24 when enabled, else `0`) |
| `runtime.gpu_*` | `gpu_{driver,launch,module,probe}.stv` | No-device stubs matching the CUDA runtime surface for `std.gpu` |

## Zero-Import Panic Contract

Every panic formats its message into a static 4096-byte buffer and ends via
`wasm_unreachable()`. Hosts catch `WebAssembly.RuntimeError` and read the UTF-8 diagnostic from
exported memory using `stave_last_panic_ptr() -> *const u8` and `stave_last_panic_len() -> u32`.

## Calls After a Trap

After a trap the host may call the module again. A lock held by the call that was cut stays held, and
the next call that takes it never returns. What the call that was cut owned is not given back.

The heap marks itself while it changes its lists. Before that it goes down its own deepest calls with
nothing to do, so a stack that is too short for its work ends there: nothing is written, nothing is
marked, and later calls allocate as before. The heap tests of the wasm gate check this at each depth, in
debug and release builds and with both compilers of the engine. If a call is cut while the heap is marked
all the same, every later allocation of a large block ends in a Poisoned panic, and so does every release
of one, every change of its size that does not fit its block, and every small allocation that needs new
memory from the heap. Memory of values is never shared.

The buffer keeps the text of the first panic of an instance: a later panic only traps. A trap of the
engine itself (the end of its stack) writes no text, so the length is 0 until a panic follows.

## Linear Memory

The heap owns linear memory from `wasm_heap_base` to the end of memory, whoever added the pages: when
the host or another module calls `memory.grow`, the heap takes those pages too as soon as it needs more
memory. A host or another module must not write there, except into memory that the module handed out
for it.
