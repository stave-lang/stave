# Differential tests of SIMD kernels

Hand-written vector kernels checked against element-by-element scalar references, in native
builds for x86_64-linux and x86_64-linux-v3, and in aarch64-linux builds under qemu-aarch64. Run by `tools/ci-step/run.sh differential kernels`
(the `kernels` section of `tools/ci-step/stage1-differential.sh`); Linux, x86-64 host.

## Files

- `kernels/<k>.stv`: one program per kernel family. Its vector kernels use 128-bit vectors and
  build for every target; each has a scalar reference that does the same arithmetic in the same
  order (see the file's head comment). `main` reads the cases and prints, per case, the vector
  results, ` =`, then the reference results.
- `kernels/<k>_v3.stv`: the same kernels with 256-bit vectors, x86_64-linux-v3 only. They call
  the references of `<k>.stv`, which the script adds to the package as module `base`.
- `kernels/<k>_disp.stv`: `dispatch fn`s with four arms: `needs(v4)` (512-bit kernels),
  `needs(avx2)` (256-bit kernels), `needs(sve)` (the 128-bit kernels again: the AArch64 backend
  emits the same code under `needs(sve)`, so these arms only give an AArch64 binary a pick at run
  time) and `_` (the 128-bit kernels of `base`). Only kernels whose results do not depend on the
  vector width qualify (`bytesearch_disp`, the integer sums of `sum_disp`, and `reduce_disp`,
  whose float sums fix the logical lane count; the float sums of `sum` use the vector's lane
  count), so every arm must print the same. See "Dispatch runs".
- `diff.stv`: module `diff` of every kernel package: reads `cases.bin`, places each input array
  a given number of elements past a 64-byte boundary with guard elements around it, and prints
  result tokens (`u` / `i` integers, `f` / `d` float bits, `h` array hashes; with any
  command-line argument, arrays element by element).
- `gen.stv`: the case generator (SplitMix64): `gen KERNEL SEED FULL RANDOM OUT`. It holds the
  case kinds of every kernel.

| kernel | what | vector ops it exercises |
|---|---|---|
| sum | f32 tree and ordered sums, f64, wrapping i32, u8 widened to u32 | chunk loops, masked and scalar tails, `reduce_add`, `reduce_add_ordered`, `widen_lo/hi` |
| dot | f32, f64, i32, u8 dot products | `load`, `load_masked`, `first_n`, widening multiplies |
| minmax | f32 `min max min_num max_x86`, f64, i32, u8 | float NaN and signed-zero rules, `reduce_min/max`, `select` |
| filter | elements above a threshold, f32 / i32 / u8 | `compress`, `store_masked`, `to_bits`, `popcount` |
| bytesearch | first and last index of a byte, count | `to_bits`, scalar `ctz` / `clz`, backward loads |
| bytesearch_disp | bytesearch through `dispatch fn`s: 512-bit `needs(v4)`, 256-bit `needs(avx2)`, `needs(sve)` and 128-bit `_` arms | dispatch, per-function feature sets, `mask8x64` bits |
| sum_disp | wrapping i32 and widened u8 sums through `dispatch fn`s with the arms of bytesearch_disp | dispatch, 512-bit `widen_lo/hi`, `reduce_add_wrap` |
| reduce | std's f32 / f64 `sum` and `dot` against the two-level rule (blocks of 4096 by the logical-lane rule, 32 / 16 lanes from -0.0, then the block tree), written out one term at a time; the same sums from 128-bit kernels per block (last block first, combined by the tree's recursive split), from std on the root's two children under `thread.join`, and from std on two-block pieces under `thread.par_for_mut`; lengths to 6L + 1 and around and past several blocks | `load_masked`, `select` of `-0.0` into a tail, the 8-vector fold, `reduce_add`, threads |
| reduce_disp | reduce's blocks through `dispatch fn`s with the arms of bytesearch_disp (the L lanes in 2 x 512-bit and 4 x 256-bit vectors), combined by the tree's passes and by its split, and std's own one- and two-level `sum` / `dot` arms | dispatch, 512-bit masked loads and `reduce_add`, std's `v4` / `avx2` / `_` arms |
| prefix | in-place inclusive prefix sums, f32 / f64 / i32 | `scan_add`, `scan_add_wrap`, `permute`, `&mut` chunk binding |
| histogram | 256-bin byte histogram | `gather`, `scatter` (inside `emulate`), lane-private bins |
| matmul4 | 4x4 matrix times 4-element points | `permute` broadcasts, `join` (v3), `select` |
| utf8 | UTF-8 validation (Keiser–Lemire), code points | `lookup`, `>>`, `-|`, `reduce_or` |
| mulhi | high halves of products on every int lane type (the i32 inputs bitcast), every pair of 8-bit values | `mul_hi`, scalar `mul_hi` and `mul_wide` as references |
| divconst | division of i32 vectors by constants | `div_const` |
| combinators | the `std.slice` methods on f32 / f64 / i32 / u8 (no `_v3` file: std picks its loops; these slices are mostly shorter than the 512 B to 1 KiB where its 256-bit loops start, which `tests/conformance/simd/combinators_wide.stv` covers) | `sum min max find find_byte find_any_byte count any all eq fill copy_from` |
| stream_copy | copies f32 / f64 / i32 / u8 into a misaligned destination | `store_stream` (vector and scalar), `write_stream`, `fence_stream`, prefetches past the end |

## Cases

For each case kind of a kernel (element type and lane count N): every length from 0 to 3N + 1,
each at two misalignments from a 64-byte boundary (`STAVE_DIFF_FULL=1`: every misalignment),
then `STAVE_DIFF_RANDOM` (default 24) cases of random length up to 3N + 257 and random
misalignment. Each case draws its values from one palette: a few distinct values, edge values
(±0, ±inf, NaNs with payloads, subnormals, extremes), moderate random values, or raw bits. The
`reduce` kernels add four: all `-0.0` (dot: times 1.0), cancelling values of either sign from
2^-20 to 2^21, ±MAX at every eighth element among ±1 (overflow and inf + -inf depend on the lane
count), and moderate values with NaNs; their kinds also list lengths at and past one block of
4096, each from the cancelling palette and from a step palette (2^12 in the first block, 2^-12
after it) whose block sums round differently in any other block order.
`STAVE_DIFF_SEED` (default 24301, 0x5eed) seeds the generator; `STAVE_DIFF_KERNELS=sum,dot` runs
only those programs; `STAVE_DIFF_MODES` lists the build modes (default `debug release`).

## Checks

For every leg (native debug and release builds for x86_64-linux and x86_64-linux-v3; the `_v3`
programs for x86_64-linux-v3 only):

- the program exits 0 with one line per case and nothing on stderr;
- on every line the vector tokens equal the reference tokens: two NaNs of one float type are
  equal whatever their sign and payload (unspecified, LANG.md §3), every other token compares
  bit for bit (`-0.0` is not `0.0`), and an `h` hash replaces each NaN by one canonical NaN first;
- every leg's lines equal those of the first leg;
- in `reduce_disp` runs, std's `sum` / `dot` dispatch fns pick the run's arm too
  (`std.slice.<f>_v4`, `_v3`, or `_`);
- outputs keep their guard elements (a flag token);
- the reference tokens of `utf8`, `bytesearch`, `sum_disp` and `reduce` kernels equal those
  `tools/ci-step/guards/differential-check.pl oracle` computes from `cases.bin` (UTF-8 validity,
  first / last / count of a byte, wrapping sums, and for `reduce` the two-level rule of LANG.md
  in perl's doubles, rounded to f32 where needed). With the default seed the `reduce` cases also
  tell the rule from its variants: half or twice the lanes, sequential, lanes from `+0.0`, one
  level, half or twice the block, block sums left to right, and NaN-ness under other lane counts.

A leg the host cannot run (x86_64-linux-v3 without AVX2) is a note, or a failure when
`STAVE_REQUIRE_LEGS` lists `v3` (`v4`: no AVX-512 CPU and no `STAVE_SDE`; `nehalem`: no
qemu-x86_64; `a64`: no qemu-aarch64). The result line names the legs this host ran.

Default run: about 8,450 cases over the 28 programs, 195 runs, a few seconds on a 16-thread host.

## Dispatch runs

A `_disp` kernel's binary for a target runs several times, with `STAVE_DISPATCH_TRACE=1`: every
trace line of its dispatch fns must name the arm the run's CPU allows, and the output must equal
the first leg's. The x86_64-linux binary runs natively (the widest arm of the host CPU),
natively with `STAVE_CPU=-avx2` (`_`), on an AVX-512 host with `STAVE_CPU` removing the five
AVX-512 names or only `avx512cd` (`avx2`; without AVX-512 the same under Intel SDE when `STAVE_SDE`
names its `sde64`, which also runs the v4 arm), and under `qemu-x86_64 -cpu Nehalem` (`_`; skipped
without qemu-x86_64, or a failure when `STAVE_REQUIRE_LEGS` lists `nehalem`). The x86_64-linux-v3
binary picks `avx2` natively and `v4` on an AVX-512 host. The aarch64-linux binary runs under
`qemu-aarch64` with `-cpu cortex-a72` (`_`), with `-cpu max` (`sve`), and
with `-cpu max` and `STAVE_CPU=-sve,-sve2` (`_`).

## Other sections of the script

- `dispatch`: `tests/conformance/dispatch/run_vector_arms.stv`, `run_generic_needs.stv`,
  `run_default_arm_baseline.stv` and `run_foreign_fn_value.stv` under `qemu-x86_64 -cpu Nehalem`
  (the first three also name their arms with an argument: `_` arms only), and the first two
  natively (the host's arms) and for x86_64-linux-v3 (every line the 256-bit arm, `dot` the
  `avx2, fma` one, and no dispatch of the program left to run time). The first two also run for
  aarch64-linux under `qemu-aarch64` (`_` arms), and traced aarch64-linux runs of
  `tests/conformance/run/dispatch_nested.stv` under CPU models with and without sve take its
  `neon` arm at build time and pick the other arm by the CPU.
- `cpu`: `STAVE_CPU` and `STAVE_DISPATCH_TRACE` on a dispatch program (the mask, its errors,
  the trace), and `UnsupportedCpu` for `-v3` and `-v4` builds under Nehalem (`-v4` on a host CPU
  without AVX-512 when there is no qemu-x86_64).
- `simd`: the programs of `tests/conformance/simd` of the default target that have a `.stdout`
  and are CHECK-ONLY (with `.exit`, `.stderr` files) or `//~ STDOUT` tests, built and run for
  x86_64-linux (natively and under Nehalem), x86_64-linux-v3, and aarch64-linux (under
  `qemu-aarch64`).
