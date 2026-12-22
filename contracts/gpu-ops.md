# Contract: GPU operations and availability (v0.3)

This file is the source for the GPU target table `crates/stave-target/tables/ptx.toml` (column `sm86`), for
`stave lowering --target gpu-sm86`, and for the GPU conformance suite. It uses the same classes as
[simd-ops.md](simd-ops.md): **N** = native (a few instructions), **M** = multi-instruction sequence, **U** =
unavailable (E0700 unless inside `emulate { }`; inside `strict { }` M and U are E0701). In device code a
U row stays E0700 inside `emulate { }`: a warp operation or a device atomic has no scalar-loop form.

Tier 1 device: `gpu-sm86` (sm_86, RTX A6000), one name for the kernels of CPU programs and for
`--target gpu-sm86` programs. Two profiles: **kernel** (kernels of a CPU program: `.version 7.1`, `.nc` reads of
`gpu.In`, barrier 0 free) and **program** (`--target gpu-sm86`: `.version 7.3`, no `.nc`, barrier 0 the runtime's).
Every module starts `.version V`, `.target sm_86`, `.address_size 64`. Columns for other compute capabilities are
added when they are supported.

## Scalars in device code

| Op | Syntax | sm_86 | Lowering notes |
|---|---|---|---|
| f32 add/sub/mul | `a + b` … | N | `add.rn.f32` etc. Explicit rounding prevents contraction |
| f32 div / sqrt (IEEE) | `a / b`, `a.sqrt()` | M | `div.rn.f32`, `sqrt.rn.f32` |
| f64 arithmetic | `a + b` … | N | `add.rn.f64` etc. Low throughput on GA102 (1/64 of f32), still class N |
| int add/sub/mul, checked | `a + b` … | M | Op plus overflow check, cold failure block |
| int wrapping / saturating | `a +% b`, `a +| b` | N | `add.s32`, `add.sat.s32` (saturating i8/i16/u*: M) |
| int div / rem | `a / b`, `a % b` | M | Software sequence from ptxas, plus a zero check |
| shifts | `a << b` … | M | Amount check (as on the CPU) plus `shl` |
| conversions | `as`, `as%`, `as|`, `as?`, `as~` | N–M | `cvt` with explicit rounding |
| approximate math (named only) | `gpu.fast_exp(x)`, `gpu.fast_log`, `gpu.fast_sin`, `gpu.fast_cos`, `gpu.fast_rsqrt`, `gpu.fast_div`, `gpu.fast_rcp` | N | `.approx` forms. Never used implicitly |
| f16/bf16 arithmetic | on `f16` lanes | N | `add.rn.f16` etc. |

## Vectors in device code

Fixed vectors up to 128 bits (`f32x4`, `i32x4`, `u8x16`, `f16x8`, …) are allowed in registers. Lane
operations lower to per-lane scalar instructions (explicit `v.fma(b, c)` to per-lane `fma.rn`),
plus `ld.v2`/`ld.v4` and `st.v2`/`st.v4` for aligned loads and stores. Wider vectors in device code
are E0702. Horizontal operations (`reduce_*`, `permute`, `compress`) are M.

## Device memory

| Op | Syntax | sm_86 | Lowering notes |
|---|---|---|---|
| read input | `x[i]` on `gpu.In<T>` | N | `ld.global.nc` (`gpu-sm86`: `ld.global`, below), plus a bounds check (hoisted when possible) |
| vector read input | `f32x4.load_in(x, i)` | N | `ld.global.nc.v4.f32` (`gpu-sm86`: `ld.global.v4.f32`), alignment from the buffer type |
| per-thread write | `*y.at(t) = v` | N | `st.global`. The `at` check is one compare against the length. `Thread2`: index `gy * nx + gx`, compares against `nx`, `ny`, and the length (gpu-lang.md "2-D grids") |
| atomic add i32/u32/f32/i64/u64 | `h.atomic_add(i, v)` | N | `red.global.add` when the result is unused, else `atom.global.add`. f32 sums in hardware order: not reproducible (see below) |
| atomic min/max i32/u32/i64/u64 | `h.atomic_min(i, v)` | N | `atom.global.min/max` |
| atomic min/max f32 | `h.atomic_min(i, v)` | M | CAS loop (no native float min/max on sm_86) |

The atomic rows are per target: they are the element types and operations `gpu.AtomicOut<T>`
offers there (gpu-lang.md); any other is class U.

An `ld.global.nc` load is outside the PTX memory consistency model: it is valid only for memory that
nothing writes while the PTX kernel runs. A kernel launched from a CPU program is one PTX kernel
per launch, and the launch borrows its `gpu.In` buffers until `wait`. On `gpu-sm86` a launch is a
virtual grid inside the one resident kernel ([gpu-program.md](gpu-program.md)), and the buffer it
reads may have been written earlier in that same kernel, so a `gpu-sm86` module has no `.nc` access.

## Cooperative operations (checked, safe; `std.gpu`)

All are collectives: block-uniform control flow (warp-uniform for `warp_*`), E1105 otherwise.
The `warp_*` rows and `gpu.WarpMask` assume 32-lane warps: on a target whose devices have
another warp width they are class U.

| Op | Syntax | sm_86 | Notes |
|---|---|---|---|
| block reduce add/min/max/and/or | `gpu.block_reduce_add(&t, v) -> T` | M | Warp shuffle tree, then shared memory. Float add uses the fixed order below (reproducible) |
| block inclusive/exclusive scan add | `gpu.block_scan_add(&t, v) -> T` | M | Warp scan plus a shared-memory pass |
| warp reduce add/min/max | `gpu.warp_reduce_add(&t, v) -> T` | N–M | `shfl.sync` tree, or `redux.sync` for integers |
| warp shuffle | `gpu.warp_shuffle(&t, v, lane)`, `_up`, `_down`, `_xor` | N | `shfl.sync` with a full mask |
| warp ballot / any / all | `gpu.warp_ballot(&t, p) -> gpu.WarpMask`, `warp_any`, `warp_all` | N | `vote.sync.ballot.b32`, `vote.sync.any.pred`, `vote.sync.all.pred` |
| tile load | `gpu.tile_load::<T, N>(&t, x, start) -> gpu.Tile<T, N>` | M | Cooperative coalesced `ld.global` to `st.shared`, then `bar.sync`. Out-of-range elements read as zero. Read with `tile.get(i)` |
| 2-D tile load | `gpu.tile_load_2d::<T, R, C>(&t, x, width, row0, col0) -> gpu.Tile2<T, R, C>` | M | Element `(r, c)` is `x[(row0 + r) * width + col0 + c]`, zero when `col0 + c ≥ width` or the index is ≥ `x.len()`. Coalesced row loads to `st.shared` with one pad column (`R × (C + 1)` elements, counted in `shared_bytes`), then `bar.sync`. Read with `tile.get(r, c)` |

Block collectives count as warp operations: the launcher requires a block size that is a multiple
of the device warp width (32 on the CUDA target). A tile's borrow ends at the next collective on any path (another `tile_load`, or a call to a
device fn that runs a collective, included); a later use of the tile is E1111.

### Reduction and scan order

CPU references (Stave code, "Conformance tests") replay this order bit-exactly. Integer adds are
checked in the same order.
- **Warp reduce:** `shfl.sync.bfly` with lane offsets 16, 8, 4, 2, 1; each step adds
  `own + partner`. IEEE addition is commutative, so every lane ends with the same bits: the
  pairwise tree `((v0 + v16) + (v8 + v24)) + …` by lane index.
- **Block reduce:** each warp reduces as above; warp w's result goes to shared slot w; after the
  barrier, warp 0 loads slot l in lane l (lanes ≥ warp count load `-0.0`, the IEEE additive
  identity) and reduces again with the same tree; the result is broadcast through shared memory.
- **Multi-block (reference kernels):** per-block partials are written to `gpu.Out` by block
  index, then reduced by a second launch with the same tree, so the order is by lane, then by
  block index.
- **std `sum` / `dot`:** the two-level rule of simd-ops.md with the CPU's L (32 for f32, 16
  for f64) and B (4096). Pass 0: one warp per block k; lane l adds the block's terms l, l + L,
  … in order from `-0.0` (f64: lanes 16–31 stay `-0.0`), then the warp reduce above, which is
  the L-lane tree; lane 0 writes S_k to slot k. Passes 1, 2, …: level j + 1 slot i = slot 2i +
  slot 2i + 1 of level j (a last odd slot is copied), by index, never by arrival; a CTA may run
  several levels in shared memory as long as each add is the same pair. Depth: ceil(log2 m)
  passes after pass 0; n = 16M f32 is 4096 warps in pass 0, then 12 levels. Same bits as every
  CPU target and any CPU thread split.
- **Block scan:** inclusive Hillis–Steele per warp (`shfl.sync.up`, offsets 1, 2, 4, 8, 16, lane
  ≥ offset adds `partner + own`); warp totals are scanned the same way by warp 0; lane result =
  `exclusive warp prefix + lane value` (warp 0: the lane value alone). Exclusive scan = the
  inclusive result of the previous thread; thread 0 gets `0.0` (integer: 0).
- **f32 `atomic_add`** sums in hardware order and is outside the reproducibility guarantee (which
  covers collectives). Conformance goldens use it only with exactly representable sums
  (small integers); deterministic float sums use a collective or a two-pass reduction.

## Unsafe device operations

| Op | Syntax | Obligation the programmer states |
|---|---|---|
| raw barrier | `unsafe("…") gpu.barrier()` | Reached by every thread of the block |
| raw shared memory | `gpu.Shared<[T; N]>` access | No two threads write the same element between barriers; reads after barriers |
| unchecked index | `unsafe("…") x.get_unchecked(i)` | `i < x.len()` |
| raw warp intrinsics with a custom mask | `unsafe("…") gpu.shfl_sync(mask, …)` | Every lane in `mask` participates |

## Device operations in checked IR

The checked IR has no GPU ops. `std.gpu` implements every device operation (witness reads,
`x[i]` on `gpu.In`, `at`, atomics, barriers, shuffles, votes, shared memory, `gpu.fast_*`) as
Stave code that calls PTX intrinsics ([intrinsics.md](intrinsics.md) "PTX"), which print as
`intrinsic.<name>` with the checked signature of their row ([checked-ir.md](checked-ir.md)).
The safety facts (witness, memory spaces, the write rule, uniformity, tile borrows) are decided
by the front end on the source and are not carried in the IR. Checked collectives are `std.gpu`
Stave code and print as calls. A failed check stays one instruction, as on the CPU; the
error-record path is PTX lowering, not checked IR.

A kernel module is one function: the kernel, with every device fn it reaches inlined; the PTX back end refuses a
module with another function body. IR `unreachable` lowers to `exit` (PTX `trap` is never emitted; no path reaches
it after a failed check, which ends in the error record and `exit`).

The IR verifier ([checked-ir.md](checked-ir.md)) checks each kernel module right after lowering, again after the
kernel rewrites, before the removal of proven checks, and again after the release passes, which leave the module at
level `opt` whether or not they inlined a call. The kernel rewrites replace the thread witness param by its `make`,
and devirtualize `call.ind` both before proven-check removal and on every inlining round: a `call.ind` becomes direct
when its callee resolves to `@f` or a `fn.make` (passing the `fn.make`'s environment as the last argument), following
same-pointee ref/ptr casts, constant `addr.field` steps, and loads of uniquely stored, non-escaping, dominating local
slots, fields, or whole-slot `make` stores when no field store writes the target field (loading an aggregate that may hold
a ref or raw pointer conservatively escapes its address, and exceeding the resolution step limit skips slot forwarding
and dead-store removal for that function). Strictly in the single-entry kernel module's inlining loop, the `V_INDIRECT`
veto is overridden to `V_INLINE` so helpers and capturing closures containing `call.ind` are inlined (all other inlining
guards and CPU inlining are unchanged); the loop iterates to convergence up to `MAX_INLINE_ROUNDS` (256) and
`MAX_KERNEL_INS` (1048576), refusing with exit 2 (stage `typeck`) if either limit is exceeded during inlining. On each round and once after the loop before the final base pass, dead-store removal runs on functions holding
closure state (`fn.make`, `O_FUNC` stores or `make` operands, or slots whose type may hold a `fn`), dropping unused
`fn.make`, `make`, constant `addr.field`, same-pointee casts, and unused ref/ptr loads from precise non-escaping local
origins, forwarding ref/ptr loads from uniquely stored, non-escaping, dominating local slots or fields, dropping stores
to never-loaded non-escaping local slots or fields, and splitting unique whole-slot `make` stores on
slots whose whole value is never loaded or escaped into per-field `addr.field` + `store` instructions for only the
loaded or escaped fields whenever at least one unreferenced field may hold a `fn`, so dead closure plumbing neither
blocks forwarding nor reaches PTX emission. Sub-place reads and escapes under a constant outermost slot field (nested
fields, safe reference element indexing, or enum payloads) keep that outermost field live without marking the whole slot
loaded; raw-pointer element offsets conservatively mark the whole slot. Only a rejection of the module as lowering wrote it or hitting the device
inlining limit is a refusal, as for a CPU module (exit 2, stage `typeck`); a rejection by any later verify or an
unresolved call after convergence is a compiler bug (exit 3).

Rows `std.gpu` needs beyond the intrinsics.md PTX table; each lands, with signature and lowering, when first
lowered: `ld_global_nc_{b32,b64,b128}(p: usize)`, `atom_{min,max}_gpu_{s32,s64}`, `atom_add_gpu_f32`,
`red_add_gpu_{u32,u64,f32}`, `shfl_{up,down,bfly}_u32(mask, v, d)`, `vote_any(mask, pred: u32) -> u32`,
`vote_all(mask, pred: u32) -> u32`, `redux_add_u32`, `ld_kshared_{b32,b64,b128}(off: u32)` and
`st_kshared_{b32,b64,b128}` on the kernel module's one `.shared .align 16` array (sized by `shared_bytes`),
`{ex2,lg2,sin,cos,rsqrt,rcp}_approx_f32`, `div_approx_f32`. No other path reaches PTX from `std.gpu`.

## Conformance tests

- PTX text is checked without a GPU: golden PTX per IR input (byte-exact), lint rules over the
  goldens (no `trap`, no `.ftz`, no generic `ld`/`st`, `.rn` on every f32/f64 `add sub mul div fma sqrt rcp`
  outside `gpu.fast_*`, one `.entry` and no `.func` per kernel module, `.nc` only for `gpu.In` reads), and `ptxas` (CUDA toolkit) on every golden as a validator
  only. No build step runs `ptxas`.
- A run test computes its expected result on the CPU in Stave, in the same program: scalar loops,
  and for collectives and sums the fixed orders above.
- Test-only helpers may be C (an early PTX loader, a driver fault shim, `nvcc` baselines). They
  live in `tests/gpu/support/`, are built on the test host only, and are never shipped or linked
  into a Stave program. GPU tests and helpers add no Rust.
- GPU run tests set `CUDA_CACHE_DISABLE=1` (the JIT is timed) and point `XDG_CACHE_HOME` at a
  directory under `target/` (the built GPU host shim is cached there, cli.md): no writes under `$HOME`.
  `run-nodev` tests set `CUDA_VISIBLE_DEVICES=` (the probe reports `NoDevice`).

## Unavailable in device code (E1101 / E1102)

Heap allocation (`Vec`, `String`, `Map`, allocator), file and console I/O, threads and `scope`,
`extern "C"` calls, `dispatch`, recursion, calls through fn values, and `f"…"` strings.
Closures that are inlined are allowed.

## Host operations (`std.gpu`; all return `Result`)

| Op | Syntax |
|---|---|
| open device | `gpu.Device.open(i)` |
| device info | `dev.compute_capability()`, `dev.max_threads_per_block()`, `dev.shared_mem_per_block()`. On `gpu-sm86` they report the virtual limits ([gpu-program.md](gpu-program.md)): R and the shared-memory carve-out |
| stream | `dev.stream()` |
| allocate | `dev.alloc::<T>(n)` (zero-filled with `cuMemsetD8_v2`, so no kernel reads uninitialized device memory), `dev.alloc_copy(&[T])` (synchronous) |
| async copy | `s.copy_to_device(&[T], &mut gpu.Buf<T>) -> Result<gpu.Launch, gpu.Error>`, `s.copy_to_host(&gpu.Buf<T>, &mut [T]) -> Result<gpu.Launch, gpu.Error>` |
| launch | `k.launch(&s, grid, args...) -> Result<gpu.Launch, gpu.Error>` (gpu-lang.md "Launching") |
| wait | `l.wait()` |
| synchronous copy back | `buf.to_host(&mut [T])` |
| reset after a failure | none: the first `wait` that reports a kernel failure resets the stream's error record (gpu-lang.md "Waiting") |

Driver entry points are the names `cuda.h` maps to (`cuMemAlloc_v2`, `cuMemFree_v2`,
`cuMemcpyHtoD_v2`, `cuMemcpyDtoH_v2`, `cuMemcpyHtoDAsync_v2`, `cuMemcpyDtoHAsync_v2`,
`cuMemsetD8_v2`; `cuInit`, `cuLaunchKernel` unsuffixed), never the legacy 32-bit names or
`_ptds`/`_ptsz`. A thread makes the device's primary context current (`cuCtxSetCurrent`) before
its first driver call.

Host operations need no `needs(cuda)`. Without a usable device they return the probe's error
(`NoDriver`, `DriverTooOld`, `NoDevice`, `CcTooLow`). `needs(cuda)` only marks code that runs
after a successful probe (gpu-lang.md "Dispatch").

## Errors (`gpu.Error`)

`gpu.Error` is an enum with these variants. It implements `Display` with the texts below (`{x}` is a
field). On CPU-program targets a `gpu.Error` is an ordinary `Err`: there is no fixed exit code,
and `main` chooses its status (the examples and goldens print the text to stderr and return 1).
Exit code 125 ([gpu-program.md](gpu-program.md)) applies only to `--target gpu-sm86` programs that cannot start.

| Variant | Fields | Raised by | `Display` |
|---|---|---|---|
| `NoDriver` | `reason: String` (`dlerror` text) | probe: `dlopen("libcuda.so.1")` fails; always on AArch64 in v1 | `no CUDA driver: {reason}` |
| `DriverTooOld` | `found: i32`, `needed: i32` | probe: `cuDriverGetVersion` below 11010; a module load that returns `CUDA_ERROR_UNSUPPORTED_PTX_VERSION` (222) | `CUDA driver too old: version {found}, need {needed} or newer` |
| `NoDevice` | none | probe: `cuInit` returns 100, or the device count is 0 | `no CUDA device` |
| `CcTooLow` | `device: u32`, `found: (u32, u32)`, `needed: (u32, u32)` | probe: compute capability below the profile's | `CUDA device {device} has compute capability {found}, need {needed} or higher` (as `8.6`) |
| `OutOfMemory` | `bytes: u64` | allocation: `CUDA_ERROR_OUT_OF_MEMORY` | `CUDA device out of memory: allocating {bytes} bytes` |
| `LaunchConfig` | `kernel_name: String`, `limit: gpu.Limit`, `value: u64`, `max: u64` | launcher, before launching | `launch of kernel {kernel_name}: ` + the limit text |
| `KernelError` | `kernel_name: String`, `span: gpu.Span { file: String, line: u32, col: u32 }`, `kind: gpu.CheckKind`, `block: [u32; 3]`, `thread: [u32; 3]` | `wait`: a failed check in the launch, or in an earlier launch on the stream (skipped launch) | `kernel {kernel_name} failed: {kind} at {file}:{line}:{col} (block [x, y, z], thread [x, y, z])` |
| `Driver` | `call: String`, `code: i32`, `name: String`, `text: String` | any other `CUresult` ≠ 0, including a lost device (sticky: every later operation on the device fails too); a failed module load carries the JIT error log (`cuModuleLoadDataEx`, `CU_JIT_ERROR_LOG_BUFFER`) in `text` | `CUDA driver error in {call}: {name} ({code}): {text}` (`cuGetErrorName`, `cuGetErrorString`) |

`gpu.Limit` texts: `GridShape` "grid shape does not match the kernel's thread witness",
`BlockSize` "block size {value} exceeds the device limit {max}", `WarpMultiple` "block size {value}
is not a multiple of 32", `GridSize` "grid size {value} exceeds the limit {max}" (a grid
dimension, or 2^40 threads in total), `SharedMem` "{value} bytes of shared memory exceed the device
limit {max}".

`gpu.CheckKind` texts: `Bounds` "index out of bounds", `Overflow` "integer overflow", `DivZero`
"division by zero", `Shift` "shift amount out of range".
