# std (minimal)

The Stave standard library, written in Stave. A built-in package (no
manifest, supplied by the driver): `std/io.stv` is `std.io`; it depends on
the built-in `runtime`, and every package depends on it implicitly. The prelude is the
`pub` items of `std.core` plus the built-in type names (ints, floats, `bool`, `char`, `str`,
`never`); `Vec`, `String`, and the rest need an import (`import std.vec;` → `vec.Vec`).

| Module | Contents |
|---|---|
| `std.core` | `Option<T: view>` (`ok_or` restarts the error trace), `Result<T: view, E: view>` (`unwrap` of an `Err` prints the error trace; `map_err(f)` keeps it and adds a via at the caller), `Copy`, `unsafe` `Send`/`Sync`, `Drop`, operator traits `fn op(self, rhs: Self) -> Self` (`Add WrapAdd SatAdd Sub WrapSub SatSub Mul WrapMul SatMul Div Rem Shl WrapShl Shr BitAnd BitOr BitXor`; unary `Neg Not`), `Write`, `Display` (+ `impl Display for str`); all `pub` items are the prelude |
| `std.mem` | raw-memory helpers: `type_size type_align` (over `size_of`/`align_of`), `drop forget replace swap` (`forget` runs no destructor; views rejected, E0412; `replace(dst: &mut T from v, v: T) -> T from copy dst`, `swap(a: &mut T from copy b, b: &mut T from copy a)` take views), raw pointers `dangling add add_mut` (an address past usize traps `Overflow`) and unsafe `offset offset_mut` (the same address without the checks, for an offset inside one allocation), `usable_size(size, alignment)` (the bytes of the block the global allocator gives that request: its size class, or whole pages), slice/str parts `slice_ptr slice_ptr_mut str_ptr str_bytes` and unsafe `slice slice_mut str_from`, float bits `f64_bits f64_from_bits f32_bits f32_from_bits`, `pub unsafe trait Zeroable` (all-zero bytes are a valid value: impls for every int, float, `bool`, `char`, `[T; N]` and tuples of 2 to 4 elements of Zeroable types; another type claims it with an `unsafe(..) impl`); **every representation assumption std makes is here** (A3, A4) |
| `std.vec` | `Vec<T: view>`: `new with_capacity len is_empty capacity reserve push pop get get_ref get_mut as_slice as_mut_slice clear truncate swap swap_remove spare_ptr`, `permute(perm: &[u32])` (element k becomes the one at `perm[k]`; `Bounds` unless perm is a permutation of `0..len`, checked before anything moves; allocates n/8 bytes of marks, `PermMarks`: `alloc`, `OutOfMemory`), unsafe `set_len`, `extend_from_slice filled resize from_slice` (T: Copy; `filled`/`resize` fill a 1-byte T by bytes, a wider one by copies of the filled prefix), `zeroed try_zeroed` (T: `mem.Zeroable`; one byte fill), `Drop`; `v[i]` and `v[a..b]` are places of its `[T]` and `&v` / `&mut v` is a `for` source (built into the compiler, not methods); storing methods carry `from` clauses (`push(&mut self from x, x: T)`, `pop` `from copy self`, `filled` `from val`, `resize(&mut self from val, n, val)`, `from_slice` `from copy xs`); Send / Sync when T is; allocation failure (capacity overflow included) panics `OutOfMemory`, except in `try_with_capacity try_reserve try_extend_from_slice try_filled try_resize try_from_slice try_zeroed`, which return `Result.Err(AllocError)`, and `try_push(x) -> Result<(), T>`, which returns `Result.Err(x)`; all leave the Vec unchanged; `AllocError` (Copy, `Display`) |
| `std.arena` | `Arena`, a bump allocator for Copy values with a capacity in bytes fixed at `new(capacity)` / `try_new` (one buffer, never grown or moved): `alloc<T: Copy>(&self, v: T) -> &mut T from self` (many live at once; `OutOfMemory` when the value does not fit, padding counted), `try_alloc` (`Result<&mut T, vec.AllocError>`, takes nothing on failure), `reset(&mut self)` (E0501 while a value is used), `capacity used`; Send, not Sync |
| `std.soa` | `Soa<T: Flat>`, T a struct (E0910), a struct of arrays known to the compiler: outside `std.soa` its fields are T's columns (`ps.x` is the `[F]` place of field `x`, borrowed like a struct field). `new with_capacity len is_empty capacity reserve push pop clear truncate swap swap_remove permute`, as on `Vec` (rows moved whole through the row built-ins, every column on one path), `get(i) -> T` (T: Copy; a non-Copy row leaves only by `pop` / `swap_remove`), `extend_from_slice` (T: Copy), `set(i, x)`, `try_with_capacity try_reserve try_extend_from_slice` (`Result<_, vec.AllocError>`), `try_push(x) -> Result<(), T>`; `Drop` frees the buffer (rows own nothing). One buffer; column k at byte `cap * (sizes of fields 0..k)`, `cap` a multiple of `align_of::<T>()`; rows move through the `std.soa`-only built-ins `soa_read soa_write soa_row_size` (contracts/intrinsics.md). Out-of-range `get set swap swap_remove` and a bad `permute` panic `Bounds`; allocation failure panics `OutOfMemory` except in the `try_` methods; Send / Sync when T is |
| `std.idx` | `Id<T>`, a typed row index (a `u32`; Copy, Send, Sync; Flat and Frozen only when T is, as the derivation counts type arguments: a Soa row referring to a non-Flat record stores `raw()`): `new(i)` (`Overflow` unless i < `NONE`), `checked_new` (`Option`), `from_raw raw none is_none`, `index()` (`Bounds` on `NONE`), `checked_index`, `eq ne lt le gt ge`, `of(xs: &[T]) -> &T`, `of_mut`, `row(&soa.Soa<T>) -> T` (T: Copy); `NONE = u32 max` is no row. Not tied to one container: every use is bounds-checked, so a stale or foreign Id of the same T reads a wrong row or panics `Bounds`. `IdVec<K, V: view>`: a typed-index vector backed by `vec.Vec<V>` indexed by `Id<K>` (`new with_capacity try_with_capacity len is_empty capacity reserve try_reserve`, `push` trapping `Overflow` if `len >= NONE`, `try_push`, `pop`, `get`/`get_mut` returning `Option`, `at`/`at_mut` trapping `Bounds` on `NONE` or out of range, `as_slice as_mut_slice clear truncate`, `Drop`, Send / Sync when `V` is) |
| `std.string` | `String` (UTF-8 over `Vec<u8>`; Send + Sync): `new with_capacity from_str from_utf8 len is_empty clear push_str push as_str as_bytes into_bytes starts_with ends_with find contains`, `try_with_capacity try_reserve try_push_str try_push` (`Result<_, vec.AllocError>`); `Write`, `Display`; `impl str` (`starts_with ends_with find contains`) and free functions `starts_with ends_with find contains`; `valid_utf8`; ASCII `u8` helpers `is_ascii_digit is_ascii_hexdigit is_ascii_whitespace is_ascii_alpha is_ascii_alphanumeric to_ascii_lowercase to_ascii_uppercase` |
| `std.path` | lexical POSIX path helpers over `&str`/`String` and `*_bytes` over `&[u8]`/`Vec<u8>`: `is_absolute`, zero-copy `parent file_name extension strip_prefix` (`from p`), and owned `join join_into normalize with_extension` |
| `std.bitset` | `BitSet`: dynamic fixed-universe bit set over `Vec<u64>` (`new with_bits try_with_bits len_bits set clear toggle has set_all clear_all resize union_with intersect_with difference_with count_ones first_set_bit next_set_bit is_empty eq`, `cmp.Eq`; `has` checks bit membership since `test` is a keyword; out-of-range indices panic `Bounds`; length mismatches in binary ops panic `Assert`; Send + Sync) |
| `std.buf` | `BufErr` (`UnexpectedEof`, `VarintOverflow`; Copy, `Display`, `cmp.Eq`, restarts error trace at user site), stateless cursor `ByteReader` (`remaining is_eof skip read_bytes` returning `&[u8] from buf`, checked LE/BE `u8 i8 u16 i16 u32 i32 u64 i64 f32 f64`, `read_uleb read_sleb`), and owned `ByteWriter` (`new with_capacity len is_empty clear reserve as_slice into_vec`, `write_*`, `write_uleb write_sleb`) |
| `std.endian` | `u16 u32 u64` to and from little- and big-endian bytes: `{T}_from_le_bytes {T}_from_be_bytes` (`[u8; size] -> T`), `{T}_to_le_bytes {T}_to_be_bytes`, and slice forms `load_{T}_le load_{T}_be(s, i)`, `store_{T}_le store_{T}_be(s, i, x)` over `s[i..i + size]` (out of range: `Bounds` at the caller, nothing written) |
| `std.cmp` | `Ordering` (`Less Equal Greater`, Copy, `is_less is_eq is_greater reverse`, `Eq`, `Ord`), `Eq` (`eq(&self, other: &Self) -> bool`), `Ord` (`cmp(&self, other: &Self) -> Ordering`), `min<T: Ord> max<T: Ord> clamp<T: Ord>` (`clamp` panics `Assert` if `lo > hi`); impls for `i8..i64`, `isize`, `u8..u64`, `usize`, `bool`, `char`, `str`, `string.String`, `idx.Id<T>` |
| `std.hash` | `Hasher` (deterministic 64-bit Wyhash-style mixer, Copy: `new with_seed write_bytes write_u8 write_u32 write_u64 finish(&self) -> u64`), `Hash` (`hash(&self, h: &mut Hasher)`); impls for `i8..i64`, `isize`, `u8..u64`, `usize`, `bool`, `char`, `str`, `string.String`, `[u8]`, `idx.Id<T>` |
| `std.map` | `HashMap<K: view, V: view>` (open-addressed power-of-two linear probing, backward-shift delete, 75% load factor; `new with_capacity try_with_capacity len is_empty capacity reserve try_reserve get_with get_mut_with clear for_each`, keyed ops `insert try_insert get get_mut contains_key remove` for `K: hash.Hash + cmp.Eq`, `Drop`, Send / Sync when K and V are) and `BTreeMap<K: view, V: view>` (iterative balanced B-tree, degree 6, no recursion; `new len is_empty get_with get_mut_with first last clear for_each`, keyed ops `insert try_insert get get_mut contains_key remove` for `K: cmp.Ord`, `Drop`, Send / Sync when K and V are); `try_with_capacity` / `try_reserve` return `Result<_, vec.AllocError>` and `try_insert` returns `Result<Option<V>, (K, V)>` leaving the map unchanged |
| `std.io` | `print`, `eprint`, `write_all`, `FdWriter`/`stdout()`/`stderr()`, `read_all`, `read_file`, `read_to_string`, `write_file` (create with mode 0644 or truncate), `write_file_mode` (create or truncate and `fchmod` to `mode` ignoring umask), `write_file_atomic` (write a fresh `O_CREAT \| O_EXCL` temporary file, `fchmod` to `mode`, close, and replace via `renameat2`), `write_file_atomic_synced` (the same with an `fsync` before the rename), `rename`, `metadata(path)` / `metadata_nofollow(path) -> Result<Meta, Error>` (`fstat`: `kind uid perm dev ino size mtime_ns ctime_ns`; `metadata_nofollow` does not follow a final symlink: `Other`), `read_file_nofollow(path) -> Result<FileRead, Error>` (`bytes` and `meta` of one open; a final symlink is `Os(ELOOP)`, anything but a regular file `Os(EINVAL)`), `kind(path) -> Result<Kind, Error>` (`Kind`: `File Dir Other`, `is_file is_dir`; symlinks followed), `read_dir(path) -> Result<Vec<DirEntry>, Error>` (`DirEntry`: `name` as the kernel's bytes, `kind`; no `.` `..`, kernel order), `create_dir_all` (mode 0755; an existing directory is fine), `remove_file`, `remove_dir` (empty only), `touch(path)` (set modification and access times to now; a final symlink is the target itself), `read_link(path) -> Result<Option<String>, Error>` (a symlink's target as stored; `None` when path is no symlink), forms over raw path bytes `read_file_bytes kind_bytes read_dir_bytes read_link_bytes` (the last gives `Option<Vec<u8>>`) and `lkind_bytes` (`kind` without following a final symlink: `Other`), `c_path_bytes` (the NUL-terminated copy for the kernel), `Error` (a path with a NUL byte is `Error.InvalidInput`); every `Err` it makes restarts the error trace at the user site, as do the `try_` methods of `vec`, `string`, `arena`, `soa`, `map` and `String.from_utf8` |
| `std.debug` | `assert(cond: bool, msg: &str)`; `err_trace() -> ErrTrace`, a copy of this task's error trace (runtime.errtrace): `origin() -> Option<Site>`, `len()` (kept via sites, at most 32), `skipped() -> u32`, `via(i) -> Site` (oldest first; `Bounds` past `len()`), `Display` (the panic report's trace lines); `Site` (Copy, Flat; one site-table row): `file() line() col() func()` |
| `std.cell` | `UnsafeCell<T>` (fixed path: the only interior mutability) `new get get_mut into_inner`; `Cell<T: Copy>` `new get set replace`. None is Sync |
| `std.sync` | `Mutex<T, R>` on a futex, `R` a `u32` rank (`new lock try_lock with_lock get_mut into_inner`, Send + Sync for T: Send), guard view `MutexGuard<T, R>` (`get get_mut`, unlocks in its destructor; never Send, Sync when T is); `lock_pair(a, b)`: two mutexes of one rank, locked in address order (one mutex twice traps `Deadlock`); `Once<T, R>` (`new`, `get_or_init(f) -> &T`: the first caller runs `f`, callers arriving meanwhile sleep on a futex, a call from inside `f` traps `Deadlock`; Sync for T: Send + Sync). Locks are taken in increasing rank order (checked by the compiler, E1405 E1406). `Mutex.new` and `Once.new` are const-exprs |
| `std.atomic` | `U32 U64 Usize Bool` over the runtime's CPU atomics, sequentially consistent: `new load store swap fetch_add compare_exchange` (`Bool` without `fetch_add`); Sync, usable as `static`; `new` is a const-expr |
| `std.thread` | `join<A: Send, B: Send>(a: fn() -> A, b: fn() -> B) -> (A, B)`, `par_for(lo, hi, body: fn(usize))`, `par_for_mut<T: Send>(xs: &mut [T], body: fn(usize, &mut T))`, `workers()`: one worker per CPU of the affinity mask, at most the cgroup v2 `cpu.max` quota rounded up, chunks claimed from an atomic counter; threads created per call and joined before return; each `join` arm and body call is a task with its own error trace, and the caller's trace is unchanged after the call |
| `std.cpu` | `features() -> u64`: the CPU features of the running machine as a feature word (CPUID + XCR0 on x86-64, AT_HWCAP/AT_HWCAP2 on AArch64), closed under implication; one mask constant per feature (`SSE42 AVX AVX2 FMA BMI2 F16C AVX512F … NEON FP16 DOTPROD BF16 SVE SVE2 PCLMUL PMULL`), bit order of contracts/intrinsics.md "CPU feature detection" |
| `std.env` | `count() -> usize`, `arg(i) -> Option<String>` (argv copied; None past the end or for non-UTF-8), `var(name) -> Option<String>` (the first `name=value` entry's value copied; None if `name` is empty or holds `=` or NUL, unset, or not UTF-8) |
| `std.process` | provisional and narrow: only what `stave run` / `test` need, until a general process API is designed. `run_image(name, image: &[u8], args: &[String], cwd: &str, capture: bool, limit_ms: u64) -> Result<Ran, io.Error>` and `run_image_env(..., extra_env: &[String], ...)` (`run_image_cwd_bytes`: `cwd` as raw bytes): runs the ELF `image` from an anonymous memory file (`memfd_create`, close-on-exec) as a child process (`fork`, `execve` of `/proc/self/fd/N`) with argv `name, args...`, this environment (with `extra_env` `NAME=VALUE` entries overriding matching keys), and working directory `cwd` (`""`: this one); without `capture` it shares stdio, with it stdin is `/dev/null` and stdout and stderr are collected; `limit_ms` (0: none) kills (SIGKILL) a child that has not exited and closed its output by then, collecting what it writes for one more second. `Ran`: `exit` (the status, `128 + n` for signal n), `stdout`, `stderr`, `timed_out`. Every descriptor it makes is close-on-exec and numbered 3 or above (a standard fd closed here is a read-write `/dev/null` in a child that shares stdio); the label is cut to 200 bytes; the memory file asks `MFD_EXEC` (without it on EINVAL); a NUL byte in `name`, an argument, `extra_env`, or `cwd` is `InvalidInput`; other failures carry the errno. `io.os_error(r)` is the `Error` of a failed system call's result `r` |
| `std.time` | `now_ns() -> u64`: CLOCK_MONOTONIC in nanoseconds through `runtime.os.clock_gettime`; never decreases within a run, its zero is unspecified (differences only), not wall-clock time; has the `io` effect |
| `std.iter` | `SliceIter<T: view>` (`iter(xs)`, `next(&mut self) -> Option<&T> from copy self`, `len`, `map(f)`), `Map<T: view, U: view>`, `zip(xs, ys)` → `Zip<A: view, B: view>` (items `(&A, &B)`); over slices only (no iterator trait) |
| `std.slice` | SIMD methods on the built-in slice types (`impl [T]` blocks, so no import): `sum min max find eq fill` on every int and float element type (`find eq fill` also on `bool`), `dot` on `[f32]` and `[f64]`, `find_byte find_any_byte starts_with ends_with find_slice contains` on `[u8]` (`find_slice` uses `find_byte` + `eq`), `count any all` on any Copy T (a view too), `copy_from` on any Copy T but a view. 128-bit vectors, and on x86-64 256-bit loops (`needs(avx2)`, behind a `dispatch fn` per method and element type) for slices of 1 KiB or more (512 B or more for 4- and 8-byte elements, except `eq` and `copy_from` of ints and `bool`) on an AVX2 CPU (float `sum` and `dot` also 512-bit loops, `needs(v4)`, on an AVX-512 CPU), with the same results; float `min`/`max` propagate NaN and return it as the canonical quiet NaN (`0x7fc00000` / `0x7ff8000000000000`) whatever NaNs the slice holds, with -0.0 < +0.0; int `sum` traps `Overflow` at the element the sequential loop would; float `sum` and `dot` follow the logical-lane rule (LANG.md §4) with 32 (f32) / 16 (f64) lanes from -0.0 (empty: -0.0), `dot` adding rounded products, two-level past 4096 elements (blocks summed by that rule, block sums by a fixed tree); `eq` is element-wise `==` (floats: NaN never equal, -0.0 == +0.0); the `count any all` predicate may run on any elements, in any order, any number of times. Reinterprets same-size element slices through `mem.slice` (A3, A4; a `bool` is one byte, 0 or 1). `copy_from` and `Vec.extend_from_slice` move bytes with the `copy_bytes` intrinsic (contracts/intrinsics.md: padding moves uninitialized, never read as a value), whose native code is the 128-bit loop and the dispatch of `std.slice.copy_raw`. Free functions (`import std.slice;`): unsafe `fill_raw(dst: *mut u8, val: u8, n: usize)` (memset by the loops of `[u8].fill`, without calling it; `dst..dst+n` may be uninitialized; the native code of the `fill_bytes` intrinsic), `sort_by<T: view>(xs: &mut [T], less: fn(&T, &T) -> bool)` (in-place, non-allocating, deterministic worst-case `O(n log n)` iterative introsort), `binary_search_by<T: view>(xs: &[T], cmp_target: fn(&T) -> i32) -> Result<usize, usize>` (returns `Ok(index)` or `Err(insert_index)` restarting the error trace at the user site), `is_sorted_by<T: view>(xs: &[T], less: fn(&T, &T) -> bool) -> bool`. The file head has the full rules |
| `std.fmt` | `Display` for `u8..u64 usize i8..i64 isize bool char f32 f64`; `write_u64`, `write_i64`, `write_char`, `f64_text`, `f32_text` → `Text` (`len as_str write_to`, at most `TEXT_CAP` bytes); `Dec` |
| `std.num` | integer bounds (`I8_MIN..ISIZE_MAX`, `U8_MIN..USIZE_MAX`); `parse_u64 parse_i64 parse_u32 parse_i32 parse_usize parse_f64 parse_f32` (all `-> Option<_>`) |
| `std.math` | pure-Stave IEEE-754 float constants (`PI TAU FRAC_PI_2 FRAC_PI_4 E LN_2 LN_10 LOG2_E LOG10_E SQRT_2 INF NEG_INF NAN`, plus `*_F32`), bit-deterministic helpers (`f64` + `*_f32`: `is_nan is_inf is_finite abs copysign floor ceil trunc round min max clamp sqrt`, with `round` ties-to-even, `min`/`max` propagating NaN and ordering `-0.0 < +0.0`, `clamp` asserting `lo <= hi`), transcendentals (`f64` + `*_f32`: `sin cos tan asin acos atan atan2 exp exp2 ln log2 log10 pow hypot`), and integer helpers (`ilog2_u32 ilog2_u64 ilog2_usize` asserting `x > 0`, `abs_diff_i32 abs_diff_i64 abs_diff_u32 abs_diff_u64 abs_diff_usize` returning unsigned difference without overflow) |
| `std.gpu` | CUDA host types (`Device Stream Buf Launch Grid1 Grid2`, `Error`, `probe()`) and the kernel-side types and ops (witnesses `Thread1 Thread2`, `In Out AtomicOut Shared Tile Tile2 WarpMask`, warp and block reductions and shuffles, `fast_*` math); the rules are contracts/gpu-lang.md |
| `std.pow10` | generated 128-bit power-of-ten table shared by fmt and num |

## Blocking waits

Every operation of `std` and `runtime` that can wait, and what bounds the wait. "Claim": covered by
"safe code cannot deadlock" (LANG.md §3, lock ranks). std has no channels, condition variables,
parking, or sleep; user code cannot import `runtime`, so its futex and thread fns are reached only
through the rows below.

| Operation | Waits on another thread | Static rule / effect | Claim |
|---|---|---|---|
| `Mutex.lock`, `with_lock` | yes: futex until the holder unlocks | rank rule E1405 / E1406; `lock` | yes |
| `lock_pair` | yes | rank rule (one rank, address order; one mutex twice traps `Deadlock`); `lock` | yes |
| `Mutex.try_lock` | no: one compare-and-swap; `None` on any held mutex, this thread's too | its guard is held for the rank rule | yes; a retry loop is a livelock: no |
| `Once.get_or_init` | yes: futex until the first caller's `f` returns | rank rule (acquires R, `f` holds R; re-entry from `f` traps `Deadlock`); `lock` | yes |
| `MutexGuard` drop | no (futex wake) | none | n/a |
| `scope` end (also `return`, `break`, `continue`, `?` out of it) | yes: its spawns | join rule E1406; `block` | yes |
| `spawn` | no | none (`alloc io trap`) | n/a |
| `thread.join` | yes: arm `b` | join rule E1406; `block` | yes |
| `thread.par_for`, `par_for_mut` | yes: the workers | join rule E1406; `block` | yes |
| `thread.workers` (open, read of `/proc/self/cgroup` and `cpu.max` files, on the first call) | no | `io block` | n/a |
| allocator lock (`runtime.alloc`, every allocation and free) | yes: another allocating thread | none needed: a leaf lock, held only around free-list work and `mmap`, never across a wait or another lock; `alloc` | yes |
| thread registry lock (`runtime.thread`, thread start and exit) | yes: another starting or exiting thread | none needed: a leaf lock around a table scan; part of `spawn` / join | yes |
| a second panic while one is reported (`runtime.panic`) | yes: sleeps (futex wait) until the first report's `exit_group` | none; `trap` | no: the report write can wait on a full stderr pipe |
| `io.print`, `eprint`, `write_all`, `FdWriter` (write) | only through a pipe whose reader is this process (inherited fd) | `io block` | no |
| `io.read_all` (read) | only through a pipe whose writer is this process (inherited fd) | `io block` | no |
| `io.read_file`, `read_to_string` (open, read) | opening a FIFO waits for a writer | `io block` | no |
| `io.write_file`, `write_file_mode` (open, write) | opening a FIFO waits for a reader | `io block` | no |
| `io.write_file_atomic`, `write_file_atomic_synced` (temp open, write, `fchmod`, `fsync`, rename), `rename`, `touch` | no (`O_CREAT \| O_EXCL` opens a new regular file; `renameat2` and `utimensat` do not wait) | `io block` | n/a |
| `io.kind`, `metadata`, `metadata_nofollow`, `read_dir`, `create_dir_all` (open), `read_link`, `read_file_nofollow` | no (`kind`, `metadata`, `metadata_nofollow` open with `O_PATH`, `read_dir` and `read_file_nofollow` with `O_NONBLOCK`: none waits) | `io block` | n/a |
| `process.run_image` (`wait4`, `ppoll` and reads of the child's output) | no: on another process, until it ends (or `limit_ms`, then it is killed) | `io block` | no without a limit |

## f-string lowering (contract for the front end)

`Display` is `fn fmt<W: Write>(&self, w: &mut W)`, `Write` is `fn write_str(&mut self, s: &str)`.
An f-string `f"a{x}b"` evaluates to an **owned** `std.string.String`:

```
let mut t = String.new(); t.push_str("a"); Display.fmt(&x, &mut t); t.push_str("b");  // value: t
```

Where `&str` is expected, an f-string argument is borrowed automatically and `&String` converts
to `&str` (`String` derefs to `str`: the compiler calls `String.as_str`); the temporary lives to
the end of the enclosing statement. So `io.print(f"n = {n}\n")`, `io.print("hi\n")`, and
`debug.assert(ok, f"bad {n}")` all type-check against `&str` parameters. To keep the text, bind
it: `let s = f"..";` (a `String`), then pass `&s`.

## Floats

- **f64/f32 → text** (`std.fmt`): Schubfach (Giulietti), integer only on `u64.mul_wide`;
  shortest round-trip digits, nearest to the value among the shortest; then the Stave text form
  (decimal for first-digit exponent −5..16, else `d.ddde-x`; `inf -inf NaN -0.0`). f32 uses the
  same code with its own significand and exponent.
- **text → f64/f32** (`std.num`): Eisel–Lemire (fast_float `compute_float`) on the first 19
  significant digits; if digits were dropped and w, w + 1 round differently, an exact big-integer
  comparison (80 × u64 limbs, first 800 digits plus a sticky bit) against the halfway point.
  Designed to round correctly, ties to even. Accepts `-?d+(.d+)?([eE][+-]?d+)?`, `inf`, `-inf`, `NaN`.
- **Tests in the tree**: `tests/conformance/run/json_lite` (`parse_f64` and `Display` on a
  handful of values: `0.1`, `1e21`, `-0.0`, `2.5e-7`, `6.02e23`),
  `tests/conformance/run/num_float_long.stv` (2·10^5-digit inputs with six-digit exponents, a
  halfway case decided by a digit past the 800th, a tie to even, inf and 0 from huge exponents,
  f32), `tests/conformance/std/num_float_exp7.stv` (10^6 digits, seven-digit exponents), and the LANG.md examples (`tests/conformance/langmd`).
  These are spot checks: correct rounding on every input rests on the algorithms above, not on
  an exhaustive test in the tree.

## Language rules std relies on

- `size_of::<T>()` / `align_of::<T>()` are built-in generic fns, used through
  `mem.type_size` / `mem.type_align`.
- `needs_drop::<T>()` (built-in, a constant per instance): `Vec.truncate` / `clear` / drop
  loop over the elements only when it is true; an `if` on it compiles the taken arm only.
- Raw pointers: `*p = v` drops the old pointee (a place assignment); `p.write(v)`
  stores without dropping (Vec fills uninitialized slots with it); `p.read()` copies the pointee
  out bitwise, a move unless its type is Copy (Vec `pop`, `clear`). Both are unsafe.
- `Drop` runs at scope end and on overwrite, never explicitly (E0909); `mem.drop(x)`
  ends a value's life early.
- `-> never`: `runtime.panic.trap`/`trap_msg`/`abort` and `runtime.os.exit_group`
  return `never`, so a call to them ends a path for E0207 (no `loop { }` after a trap).

## Assumptions (not yet specified)

- **A2** `&*p` / `&mut *p` on a raw pointer gives a reference whose origin is the enclosing fn's
  `from` clause.
- **A3** `&[T]`, `&mut [T]`, `&str` are (data pointer, length) word pairs; pointer casts between
  `*const &str`, `*const &[T]`, `*const [usize; 2]` reinterpret them.
- **A4** a value read through a raw pointer carries no loan, so it satisfies any `from` clause.
- std modules use Option/Result unqualified (prelude) and name traits as `core.Display` etc.
  Generic params of Option/Result/Vec, the iter adapters, `mem.replace`/`swap`, and the raw
  helpers (`type_size add add_mut dangling slice slice_mut`) are `view`-bounded. The checker
  does not see stores through raw pointers (A4): a method that keeps a `T` through one needs a
  `from` clause on its `&mut self`, and one that hands a `T` back a return `from` covering it.
- `impl Display for str` (an impl on the unsized `str`) is allowed; `x.fmt(w)` on `&str` finds it.
- A panic raised by std for its caller uses `runtime.panic.user_site()` (runtime/README.md).
