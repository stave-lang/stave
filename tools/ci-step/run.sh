#!/bin/sh
# Single entry point for every CI step. Runs on Linux only: tests execute the ELF binaries the
# compiler produces.
#   tools/ci-step/run.sh <step> [args...]
# Env: STAVE_REQUIRE_LEGS=v2,v3,aarch64 makes a native test leg that cannot run here (CPU feature,
# qemu-aarch64) fail instead of being skipped; CI sets it, unset skips (tests/support/legs.rs).
# Leg v4 (AVX-512) runs natively or under the Intel SDE `sde64` that STAVE_SDE names; CI does
# not list it.
set -eu
if [ "$(uname -s)" != Linux ]; then
  echo "run.sh: refusing to run on $(uname -s): steps run on Linux" >&2
  exit 2
fi
CALLER="$PWD"
cd "$(dirname "$0")/../.."
if [ -n "${STAVE_STAGE1_BIN:-}" ]; then
  case "$STAVE_STAGE1_BIN" in /*) ;; *) STAVE_STAGE1_BIN="$CALLER/$STAVE_STAGE1_BIN" ;; esac
  export STAVE_STAGE1_BIN
fi
export PATH="$HOME/.cargo/bin:$PATH"
step="${1:-}"; [ $# -gt 0 ] && shift
usage() {
  echo "usage: run.sh fmt|stave-fmt|clippy|build|test|test-shard 1|2|3|4 [ARGS]|interp-gate|interp-gate-slow|rand|stage1-rules|stage1-gate|stage1-fmt-gate|stage1-ir-gate [K/N]|stage1-irmut|stage1-opt-gate|stage1-be-gate [UNIT...]|stage1-selfhost-gate|stage1-run-test-gate|stage1-explain-gate|stage1-dump-goldens|stage1-debug-elf-gate|stage1-guards [SECTION...]|stage1-conformance|seed fetch|verify|make|verify-rotation|stage1-test|gen|gen-check|gen-stale|lang-budget|dup-gate|check|check-test [1|2|3|4]|check-gates|check-gates-rest|unsafe-diff|gpu-ptx-gate|gpu-run|gpu-sanitize|wasm-gate|agent-eval ARGS|bench [ARGS]|cargo ARGS" >&2
  exit 2
}
# One tree always tests the same random cases in `test` and `test-shard`: proptest draws them from
# this seed (the `rand` step draws fresh ones). PROPTEST_RNG_SEED overrides it.
fixed_seed() { export PROPTEST_RNG_SEED="${PROPTEST_RNG_SEED:-1}"; }
# rand_part CASES ARGS..: `cargo test ARGS` with $scale times CASES cases per property.
rand_part() {
  cases=$(($1 * scale)); shift
  PROPTEST_CASES="$cases" cargo test --locked "$@" || rc=1
}
# Run a stave CLI command via STAVE_STAGE1_BIN, a seed-built stage1 when SEED is present or crates/ is absent, or stage0.
run_stave() {
  if [ -n "${STAVE_STAGE1_BIN:-}" ]; then
    if [ ! -x "$STAVE_STAGE1_BIN" ]; then
      echo "run.sh: STAVE_STAGE1_BIN is not executable: $STAVE_STAGE1_BIN" >&2
      exit 2
    fi
    STAVE_STD_DIR="$PWD" "$STAVE_STAGE1_BIN" "$@"
  elif [ -f "$PWD/tools/seed/SEED" ] || [ ! -d "$PWD/crates/stave-cli" ]; then
    _s1="$PWD/target/stage1-run/stage1"
    if [ ! -x "$_s1" ]; then
      mkdir -p "$PWD/target/stage1-run"
      _seed=$(sh "$PWD/tools/ci-step/seed.sh" fetch) || exit 1
      PATH="/bin:/usr/bin" STAVE_STD_DIR="$PWD" timeout 1800 "$_seed" build "$PWD/stage1" -o "$_s1" || exit 1
    fi
    STAVE_STD_DIR="$PWD" "$_s1" "$@"
  else
    cargo run -q --locked -p stave-cli -- "$@"
  fi
}
# Verify the pinned seed fixed point once and share the resulting stage1 binary across `check` steps.
ensure_stage1_bin() {
  if [ -z "${STAVE_STAGE1_BIN:-}" ] && [ -f "$PWD/tools/seed/SEED" ]; then
    "$0" seed verify release
    STAVE_STAGE1_BIN="$PWD/target/seed/verify/release/B"
    export STAVE_STAGE1_BIN
  fi
}
case "$step" in
  fmt)     cargo fmt --all --check ;;
  stave-fmt) run_stave fmt --check std runtime runtime-wasm stage1/src stage1/prims stage1/ir stage1/opt stage1/obj stage1/be stage1/x64 stage1/ptx stage1/wasm stage1/a64 stage1/betool stage1/irmut stage1/gpu_front stage1/gpu_sema stage1/gpu_opt stage1/daemon ;;
  clippy)  cargo clippy --locked --workspace --all-targets -- -D warnings ;;
  build)   cargo build --locked --workspace "$@" ;;
  test)    fixed_seed; cargo test --locked --workspace "$@" ;;
  # `test` in four shards: each builds every test binary and starts its own binaries or tests
  # (tools/ci-step/test-shard.sh). Extra arguments go to cargo.
  test-shard)
           case "${1:-}" in 1|2|3|4) shard="$1"; shift ;; *) usage ;; esac
           fixed_seed
           STAVE_TEST_SHARD="$shard" cargo test --locked --workspace \
             --config "target.'cfg(unix)'.runner=['sh', '$PWD/tools/ci-step/test-shard.sh']" "$@" ;;
  # The accepted programs under borrow tracking (minutes);
  # `test` leaves this ignored test out.
  interp-gate)
           cargo test --locked -p stave-driver --test interp_gate -- --ignored --nocapture --exact \
             accepted_programs_run_clean_under_borrow_tracking ;;
  # The same with the slow programs too (nightly).
  interp-gate-slow)
           cargo test --locked -p stave-driver --test interp_gate -- --ignored --nocapture --exact \
             with_the_slow_programs ;;
  # Every property test at STAVE_RAND_SCALE (default 50) times its usual case count, from a fresh
  # proptest seed that is printed first: the same PROPTEST_RNG_SEED and scale repeat a run
  # (nightly). `test` keeps one seed, so a property suite without a part here never sees new
  # cases. Every part runs even when one fails.
  rand)
           scale="${STAVE_RAND_SCALE:-50}"
           PROPTEST_RNG_SEED="${PROPTEST_RNG_SEED:-$(od -An -N8 -tu8 /dev/urandom | tr -d ' ')}"
           export PROPTEST_RNG_SEED
           echo "run.sh rand: PROPTEST_RNG_SEED=$PROPTEST_RNG_SEED STAVE_RAND_SCALE=$scale"
           rc=0
           rand_part 200 -p stave-codegen-x64 --lib debug::tests::props::
           rand_part 200 -p stave-codegen-a64 --test random
           rand_part 2000 -p stave-codegen-x64 --lib enc::tests::props::
           rand_part 3000 -p stave-codegen-a64 --lib enc::tests::props::
           rand_part 3000 -p stave-ir --test fuzz never_panic
           rand_part 2000 -p stave-ir --test fuzz int_chain_matches_rust
           rand_part 256 -p stave-syntax --test roundtrip
           rand_part 400 -p stave-syntax --test fmt
           rand_part 256 -p stave-sema --test program fuzz::
           rand_part 128 -p stave-diag --test order
           rand_part 128 -p stave-obj --test static_elf props::
           rand_part 256 -p stave-intern --lib
           exit "$rc" ;;
  # The house rules of stage1 source, by search (no build).
  stage1-rules) sh tools/ci-step/stage1-rules.sh ;;
  # Each generated file's inputs line (line 2) against `sha256sum` of the input files (no build).
  gen-stale) sh tools/ci-step/gen-stale.sh ;;
  gen-check)
           cargo run -q --locked -p ll1gen -- --check
           cargo run -q --locked -p diaggen -- --check
           cargo run -q --locked -p gen-tables -- --check ;;
  gen)     cargo run -q --locked -p ll1gen
           cargo run -q --locked -p diaggen
           cargo run -q --locked -p gen-tables ;;
  # stage1 dumps and diagnostics against stage0's on the conformance corpus and stage1 itself.
  stage1-gate) sh tools/ci-step/stage1-gate.sh "$@" ;;
  # stage1's `fmt` against stage0's on every `.stv` file of std, runtime, stage1, tests, bench.
  stage1-fmt-gate) sh tools/ci-step/stage1-fmt-gate.sh ;;
  # stage1's IR library against stage0's IR text: round trip of every dumped text, mutant verdicts.
  # K/N: only shard K of N of the corpus roots; the N shards together cover every root.
  stage1-ir-gate) sh tools/ci-step/stage1-ir-gate.sh "$@" ;;
  # The IR text mutator in Stave (`stage1/irmut`): its unit tests, and its mutants of the reader
  # fuzz corpus against stage0's, byte for byte (not in `check`: `stage1-ir-gate` compares the
  # two on its own inputs).
  stage1-irmut) sh tools/ci-step/stage1-irmut.sh ;;
  # stage1 optimizing itself: `ir emit --release`, `stage1 ir opt`, `ir build` make `stage1-fast`; its
  # output is the normal stage1's, and the conformance run programs built through the optimizer behave
  # as the plain release builds. Prints counts and times (no time is judged).
  stage1-opt-gate) sh tools/ci-step/stage1-opt-gate.sh ;;
  # stage1's back-end parts (object writer, layouts, plan, stack tables, encoders) against stage0's output for the
  # IR text corpus; `stage1-be-gate UNIT...` runs the named units only.
  stage1-be-gate) sh tools/ci-step/stage1-be-gate.sh "$@" ;;
  # Self-host bootstrap gate: debug & --release 3-stage fixed point plus conformance spot checks.
  stage1-selfhost-gate) sh tools/ci-step/stage1-selfhost-gate.sh ;;
  # stage1 `run` and `test` against stage0's on stage1 packages, small packages, and run programs.
  stage1-run-test-gate) sh tools/ci-step/stage1-run-test-gate.sh ;;
  # stage1's dumps of tests/conformance/dumps cases against the golden files, byte for byte; the
  # refusals it may have are listed in tools/ci-step/stage1-dump-goldens-known.txt (capped).
  stage1-dump-goldens) sh tools/ci-step/stage1-dump-goldens.sh ;;
  # stage1 `explain` against stage0's on every registry code (text and --json), unregistered codes,
  # and the command-line errors and flags.
  stage1-explain-gate) sh tools/ci-step/stage1-explain-gate.sh ;;
  # `stage1 test` against `stave test` on every directory of tests/conformance (not in `check`).
  stage1-corpus-diff) sh tools/ci-step/stage1-run-test-gate.sh corpus ;;
  # `stage1 build` writes the same debug ELF as `stave build` on every program with run
  # expectations, but for the programs of tools/ci-step/stage1-debug-elf-known.txt (capped; not in
  # `check`).
  stage1-debug-elf-gate) sh tools/ci-step/stage1-debug-elf-gate.sh ;;
  # The file-based guards of the Rust compiler's tests, held to stage1 alone: tests/borrowcheck,
  # the LANG.md blocks, the effects, loops, and dup goldens, the diagnostic JSON schema, the
  # syntax limits (`stage1-guards SECTION...` runs the named sections).
  stage1-guards) sh tools/ci-step/stage1-guards.sh "$@" ;;
  # The conformance corpus (`tests/conformance`, every non-`_` directory): checks every `//~`
  # annotation and `expected.*` expectation with stage1.
  stage1-conformance) run_stave test tests/conformance "$@" ;;
  # The pinned stage1 seed (tools/seed/SEED): `seed fetch`, `seed verify [release] [debug]`,
  # `seed make --tag TAG [--from stage0|FILE] [--ddc]`, `seed verify-rotation` (not in `check`).
  seed) sh tools/ci-step/seed.sh "$@" ;;
  # The unit tests of the stage1 library packages and of stage1 itself.
  stage1-test) run_stave test stage1/prims/seq && run_stave test stage1/prims/gpu && run_stave test stage1/ir && run_stave test stage1/opt && run_stave test stage1/obj && run_stave test stage1/be && run_stave test stage1/x64 && run_stave test stage1/ptx && run_stave test stage1/wasm && run_stave test stage1/a64 && run_stave test stage1/betool && run_stave test stage1/irmut && run_stave test stage1/gpu_front && run_stave test stage1/gpu_sema && run_stave test stage1/gpu_opt && run_stave test stage1/daemon && run_stave test stage1 ;;
  # LANG.md is at most 18000 tokens, ceil(bytes / 4) (no build).
  lang-budget) sh tools/ci-step/lang-budget.sh LANG.md 18000 ;;
  # No new class of fns with the same code in the shipped trees (stage1 with ir, prims, std, runtime
  # for x86_64-linux) beyond tools/ci-step/dup-baseline.txt, and the same for the back-end tool
  # `stage1/betool` (with `be`, `obj`, `x64`, `ptx`, `a64`) beyond tools/ci-step/dup-baseline-be.txt;
  # STAVE_BLESS=1 rewrites both baselines (review the diff: a new line is a new duplicate).
  dup-gate)
           for dup_pkg in stage1:dup-baseline.txt stage1/betool:dup-baseline-be.txt; do
             if [ -n "${STAVE_BLESS:-}" ]; then
               run_stave dup "${dup_pkg%%:*}" --all --target x86_64-linux --write-baseline "tools/ci-step/${dup_pkg#*:}"
             else
               run_stave dup "${dup_pkg%%:*}" --all --target x86_64-linux --baseline "tools/ci-step/${dup_pkg#*:}"
             fi
           done ;;
  # `check` runs the stage1 gates without `cargo`: `check-gates-rest`, `stage1-guards`,
  # `stage1-conformance`, `stage1-gate`, `stage1-test`, `stage1-ir-gate`, `stage1-opt-gate`,
  # `stage1-selfhost-gate`, `stage1-run-test-gate`, `stage1-dump-goldens`, `stage1-be-gate`, and
  # `wasm-gate`. `check-test` remains for manual or legacy stage0 runs.
  check-test)
           case "${1:-}" in
             ''|1) "$0" fmt; "$0" stave-fmt; "$0" clippy ;;
             2|3|4) ;;
             *) usage ;;
           esac
           if [ -n "${1:-}" ]; then "$0" test-shard "$1"; else "$0" test; fi ;;
  check-gates-rest)
           ensure_stage1_bin; "$0" stage1-rules; "$0" stave-fmt; "$0" stage1-fmt-gate; "$0" stage1-explain-gate; "$0" gen-stale; "$0" lang-budget; "$0" dup-gate ;;
  check-gates)
           ensure_stage1_bin; "$0" check-gates-rest; "$0" stage1-guards; "$0" stage1-conformance; "$0" stage1-gate; "$0" stage1-test; "$0" stage1-ir-gate; "$0" stage1-opt-gate; "$0" stage1-selfhost-gate; "$0" stage1-run-test-gate; "$0" stage1-dump-goldens; "$0" stage1-be-gate obj objdyn plan layout x64fn x64mod irbuild stack x64enc x64vex x64evex a64enc a64simd a64mod a64fn; "$0" wasm-gate ;;
  check)   ensure_stage1_bin; "$0" check-gates ;;
  unsafe-diff) sh tools/ci-step/unsafe-diff.sh ;;
  gpu-ptx-gate|ptx-gate) sh tools/ci-step/gpu-ptx-gate.sh ;;
  gpu-run) sh tools/ci-step/gpu-run.sh ;;
  gpu-sanitize) sh tools/ci-step/gpu-sanitize.sh ;;
  wasm-gate) sh tools/ci-step/wasm-gate.sh ;;
  # Scores a directory of answers (`--answers DIR`, `DIR/<task>/answer.stv`) against
  # tests/agent-eval with the release compiler; the result goes to target/agent-eval/. `test`
  # runs the self-test over the reference answers.
  agent-eval)
           cargo build -q --locked --release -p stave-cli -p agent-eval
           target/release/agent-eval --stave target/release/stave --out target/agent-eval/result.json \
             --work target/agent-eval/work "$@" ;;
  bench)   sh bench/run.sh "$@" ;;
  cargo)   cargo "$@" ;;
  *)       usage ;;
esac
