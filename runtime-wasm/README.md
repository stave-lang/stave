# runtime (WebAssembly)

The zero-import WebAssembly runtime, written in Stave. Package `runtime`, selected for `wasm32`
and `wasm32+simd128` targets in place of `runtime/`. It does not depend on `std`, so it sees no
prelude and uses no `Option`, `Result`, or `std` traits.

| Module | File | Role |
|---|---|---|
| `runtime.start` | `start.stv` | `entry_wasm()` and `entry(sp)` initialization; empty `argc`/`arg`/`env_at`/`hwcap` stubs |
| `runtime.os` | `os.stv` | `-ENOSYS` (`-38`) stubs for POSIX/Linux syscalls; `exit_group` calls `wasm_unreachable` |
| `runtime.alloc` | `alloc.stv` | General-purpose linear-memory heap allocator over `wasm_heap_base` and `wasm_memory_grow` |
| `runtime.panic` | `panic.stv` | Static 4096-byte panic buffer (`stave_last_panic_ptr` / `stave_last_panic_len`) and `wasm_unreachable` trap |
| `runtime.state` | `state.stv` | Single-threaded process `State` and `Block` in static linear memory (`page_size` = 65536) |
| `runtime.errtrace` | `errtrace.stv` | Error trace ring in `state.Block`: `restart`, `push`, `clear`, `save`, `restore` |
| `runtime.atomic` | `atomic.stv` | Single-threaded linear-memory load/store/xchg/add/cas and lock stubs |
| `runtime.thread` | `thread.stv` | `cpu_count() -> 1`; traps on OS thread spawn (`start`, `scope_spawn`) |
| `runtime.config` | `config.stv` | Stack constants matching `runtime.config` |
| `runtime.cpu` | `cpu.stv` | Constant feature word from `cpu_baseline()` (`SIMD128` bit 24 when enabled, else `0`) |
| `runtime.gpu_*` | `gpu_{driver,launch,module,probe}.stv` | No-device stubs matching the CUDA runtime surface for `std.gpu` |

## Zero-Import Panic Contract

Every panic formats its message into a static 4096-byte buffer (`PANIC_BUF`) and ends via
`wasm_unreachable()`. Hosts catch `WebAssembly.RuntimeError` and read the UTF-8 diagnostic from
exported memory using `stave_last_panic_ptr() -> *const u8` and `stave_last_panic_len() -> u32`.
