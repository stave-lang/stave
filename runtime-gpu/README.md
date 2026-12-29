# runtime (gpu-sm86)

The GPU program device runtime, written in Stave (`name = "runtime"`, `kind = "lib"`). Selected for `--target gpu-sm86` builds in place of `runtime/`. `runtime-gpu` and `std` depend on each other: `std` gets this package as `plat`, and this package sees the prelude (`Option`, `Result`, `Drop`) and uses `std.bytes` and `std.cell`.

## Layout

| Module | File | Role |
|---|---|---|
| `runtime.gpu.channel` | `gpu/channel.stv` | `ControlBlock` (384 B), `ReqSlot` (4096 B), `ReplySlot` (2560 B), `ErrorRecord` (128 B), warp-batched host-service protocol |
| `runtime.gpu.start` | `gpu/start.stv` | `__stave_rt(ctl)` entry bridge to `runtime.start.entry` |
| `runtime.start` | `start.stv` | `entry(ctl)` device bootstrap, worker loop launch, cached `argc`/`arg`/`env_at` via ops 20–21 |
| `runtime.alloc` | `alloc.stv` | Concurrent 23-class slab + 64-bin boundary-tag device heap allocator with op 30 `heap_grow` |
| `runtime.thread` | `thread.stv` | Lock-free Vyukov bounded MPMC region queue (`start`/`join`/`scope_spawn`/`scope_join`) with help-own-region wait |
| `runtime.panic` | `panic.stv` | Writes `ErrorRecord` (+256), sets `stop = 1`, sends op 41 `panic_report` |
| `runtime.errtrace` | `errtrace.stv` | Per-thread error trace ring in `runtime.state.Block` |
| `runtime.os` | `os.stv` | POSIX/std I/O, fs, clock, random, and exit routed through `gpu/channel` (ops 1–16, 22, 23, 40); device futex polling |
| `runtime.atomic` | `atomic.stv` | SC atomics on raw addresses, and backoff spinlocks on a `Word32`: acquire-release CAS, acquire load, release store, and `nanosleep`, without `fence.sc.gpu` |
| `runtime.word` | `word.stv` | `Word32`, `Word64`: `load swap add cas` on `&self`, sequentially consistent by `fence.sc.gpu` |
| `runtime.futex` | `futex.stv` | `wait` and `wake` on a `Word32`, over `runtime.os.futex` |
| `runtime.host` | `host.stv` | Lock guard `Held` and `Once` guard `Running` for `std.sync`; no lock is ever poisoned and no waiter sleeps |
| `runtime.link` | `link.stv` | Constant answers of `runtime.link` (no library, no host process) |
| `runtime.state` | `state.stv` | Device runtime `State` and per-thread/per-warp `Block` table |
| `runtime.cpu` | `cpu.stv` | Feature word reporting `CUDA` (`1 << 23`) |
| `runtime.config` | `config.stv` | Stack constants matching `runtime.config` |
| `runtime.gpu_*` | `gpu_{driver,launch,module,probe}.stv` | Device-side `std.gpu` support (`CUDA_SUCCESS` on device 0, typed `DeviceMem` device heap alloc/copy in `gpu_driver`, `ErrorRecord` decode) |
| `core/` | `core/src/*.stv` | Pure-Stave wire layouts, `AllocCore`, and `QueueCore` shared between `runtime-gpu` and CPU unit tests (`tests/`) |

## Host Channel & Memory Rules

- Device polls device memory only (`ReplySlot.reply_seq` and `ControlBlock.stop` via `ld.acquire.sys` with `nanosleep` backoff capped at 20 us).
- Device writes mapped host `ReqSlot` payloads and commits with `st.release.sys` on `req_seq`.
- Buffers outside the global device heap range (`heap_base..heap_base+heap_max`) are transparently routed through `inline_out` or temporary heap bounce buffers so host DMA (`cuMemcpyHtoD`/`cuMemcpyDtoH`) never receives `.local` stack or `.rodata` pointers.
- `runtime-gpu` provides `plat.{word,atomic,futex,host,start,os}` directly for `std` on `gpu-sm86`, and `gpu_driver` exposes typed `DeviceMem`.
