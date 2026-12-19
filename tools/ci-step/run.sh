#!/bin/sh
# Single entry point for every CI step. Runs on Linux only: tests execute the ELF binaries the
# compiler produces.
#   tools/ci-step/run.sh <step> [args...]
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
  echo "usage: run.sh fmt|stave-fmt|clippy|build|test [ARGS]|stage1-rules|stage1-gate|stage1-fmt-gate|stage1-ir-gate [K/N]|stage1-irmut|stage1-opt-gate|stage1-be-gate [UNIT...]|stage1-selfhost-gate|stage1-run-test-gate|stage1-explain-gate|stage1-dump-goldens|stage1-guards [SECTION...]|stage1-conformance|seed fetch|verify|make|verify-rotation|stage1-test|gen|gen-check|gen-stale|lang-budget|dup-gate|check|check-gates|check-gates-rest|golden-guard|unsafe-diff|gpu-ptx-gate|gpu-run|gpu-sanitize|wasm-gate|agent-eval ARGS|bench [ARGS]|cargo ARGS" >&2
  exit 2
}
# Run a stave CLI command via STAVE_STAGE1_BIN or a seed-built stage1. Its caches (the built GPU
# host shim) go under target/, never under $HOME.
run_stave() {
  if [ -n "${STAVE_STAGE1_BIN:-}" ]; then
    if [ ! -x "$STAVE_STAGE1_BIN" ]; then
      echo "run.sh: STAVE_STAGE1_BIN is not executable: $STAVE_STAGE1_BIN" >&2
      exit 2
    fi
    STAVE_STD_DIR="$PWD" XDG_CACHE_HOME="$PWD/target/stave-cache" "$STAVE_STAGE1_BIN" "$@"
  else
    _s1="$PWD/target/stage1-run/stave"
    if [ ! -x "$_s1" ]; then
      mkdir -p "$PWD/target/stage1-run"
      _seed=$(sh "$PWD/tools/ci-step/seed.sh" fetch) || exit 1
      PATH="/bin:/usr/bin" STAVE_STD_DIR="$PWD" timeout 1800 "$_seed" build "$PWD/compiler" -o "$_s1" || exit 1
    fi
    STAVE_STD_DIR="$PWD" XDG_CACHE_HOME="$PWD/target/stave-cache" "$_s1" "$@"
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
  stave-fmt) run_stave fmt --check std runtime runtime-wasm compiler/src compiler/prims compiler/ir compiler/opt compiler/obj compiler/be compiler/x64 compiler/ptx compiler/wasm compiler/a64 compiler/betool compiler/irmut compiler/gpu_front compiler/gpu_sema compiler/gpu_opt compiler/daemon ;;
  clippy)  cargo clippy --locked --workspace --all-targets -- -D warnings ;;
  build)   cargo build --locked --workspace "$@" ;;
  test)    cargo test --locked --workspace "$@" ;;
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
  # The IR text mutator in Stave (`stage1/irmut`): its unit tests, and the SHA manifest of its
  # mutants of the reader fuzz corpus (not in `check`: `stage1-ir-gate` takes the verdicts on the
  # mutants of its own inputs).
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
  # `stave explain` on every registry code (text and --json), unregistered codes, and the
  # command-line errors and flags: contract invariants, then tests/golden/explain.
  stage1-explain-gate) sh tools/ci-step/stage1-explain-gate.sh ;;
  # The file-based guards of tests/borrowcheck, the LANG.md blocks, the effects, loops, and dup
  # goldens, the diagnostic JSON schema, and syntax limits (`stage1-guards SECTION...`).
  stage1-guards) sh tools/ci-step/stage1-guards.sh "$@" ;;
  # The conformance corpus (`tests/conformance`, every non-`_` directory): checks every `//~`
  # annotation and `expected.*` expectation with stage1.
  stage1-conformance) run_stave test tests/conformance "$@" ;;
  # The pinned stage1 seed (tools/seed/SEED): `seed fetch`, `seed verify [release] [debug]`,
  # `seed make --tag TAG [--from stage0|FILE] [--ddc]`, `seed verify-rotation` (not in `check`).
  seed) sh tools/ci-step/seed.sh "$@" ;;
  # The unit tests of the stage1 library packages and of stage1 itself.
  stage1-test) run_stave test compiler/prims/seq && run_stave test compiler/prims/gpu && run_stave test compiler/ir && run_stave test compiler/opt && run_stave test compiler/obj && run_stave test compiler/be && run_stave test compiler/x64 && run_stave test compiler/ptx && run_stave test compiler/wasm && run_stave test compiler/a64 && run_stave test compiler/betool && run_stave test compiler/irmut && run_stave test compiler/gpu_front && run_stave test compiler/gpu_sema && run_stave test compiler/gpu_opt && run_stave test compiler/daemon && run_stave test compiler ;;
  # LANG.md is at most 18000 tokens, ceil(bytes / 4) (no build).
  lang-budget) sh tools/ci-step/lang-budget.sh LANG.md 18000 ;;
  # No new class of fns with the same code in the shipped trees (stage1 with ir, prims, std, runtime
  # for x86_64-linux) beyond tools/ci-step/dup-baseline.txt, and the same for the back-end tool
  # `stage1/betool` (with `be`, `obj`, `x64`, `ptx`, `a64`) beyond tools/ci-step/dup-baseline-be.txt;
  # STAVE_BLESS=1 rewrites both baselines (review the diff: a new line is a new duplicate).
  dup-gate)
           for dup_pkg in compiler:dup-baseline.txt compiler/betool:dup-baseline-be.txt; do
             if [ -n "${STAVE_BLESS:-}" ]; then
               run_stave dup "${dup_pkg%%:*}" --all --target x86_64-linux --write-baseline "tools/ci-step/${dup_pkg#*:}"
             else
               run_stave dup "${dup_pkg%%:*}" --all --target x86_64-linux --baseline "tools/ci-step/${dup_pkg#*:}"
             fi
           done ;;
  # `check` runs the stage1 gates without `cargo`: `check-gates-rest`, `stage1-guards`,
  # `stage1-conformance`, `stage1-gate`, `stage1-test`, `stage1-ir-gate`, `stage1-opt-gate`,
  # `stage1-selfhost-gate`, `stage1-run-test-gate`, `stage1-dump-goldens`, `stage1-be-gate`, and
  # `wasm-gate`.
  # No hash manifest under tests/golden/ (they live in target/golden-manifest/; no build).
  golden-guard) ROOT="$PWD" sh -c '. tools/ci-step/golden-lib.sh && golden_hash_guard' ;;
  check-gates-rest)
           ensure_stage1_bin; "$0" golden-guard; "$0" stage1-rules; "$0" stave-fmt; "$0" stage1-fmt-gate; "$0" stage1-explain-gate; "$0" gen-stale; "$0" lang-budget; "$0" dup-gate ;;
  check-gates)
           ensure_stage1_bin; "$0" check-gates-rest; "$0" stage1-guards; "$0" stage1-conformance; "$0" stage1-gate; "$0" stage1-test; "$0" stage1-ir-gate; "$0" stage1-opt-gate; "$0" stage1-selfhost-gate; "$0" stage1-run-test-gate; "$0" stage1-dump-goldens; "$0" stage1-be-gate obj objdyn plan layout x64fn x64mod irbuild stack x64enc x64vex x64evex a64enc a64simd a64mod a64fn; "$0" wasm-gate ;;
  check)   ensure_stage1_bin; "$0" check-gates ;;
  unsafe-diff) sh tools/ci-step/unsafe-diff.sh ;;
  gpu-ptx-gate|ptx-gate) sh tools/ci-step/gpu-ptx-gate.sh ;;
  gpu-run) sh tools/ci-step/gpu-run.sh ;;
  gpu-sanitize) sh tools/ci-step/gpu-sanitize.sh ;;
  wasm-gate) sh tools/ci-step/wasm-gate.sh ;;
  # Scores a directory of answers (`--answers DIR`, `DIR/<task>/answer.stv`) against
  # tests/agent-eval with stage1; the result goes to target/agent-eval/. `test`
  # runs the self-test over the reference answers.
  agent-eval)
           cargo build -q --locked --release -p agent-eval
           ensure_stage1_bin
           _s1="${STAVE_STAGE1_BIN:-$PWD/target/stage1-run/stave}"
           if [ ! -x "$_s1" ]; then
             mkdir -p "$PWD/target/stage1-run"
             _seed=$(sh "$PWD/tools/ci-step/seed.sh" fetch) || exit 1
             PATH="/bin:/usr/bin" STAVE_STD_DIR="$PWD" timeout 1800 "$_seed" build "$PWD/compiler" -o "$_s1" || exit 1
           fi
           STAVE_STD_DIR="$PWD" target/release/agent-eval --stave "$_s1" --out target/agent-eval/result.json \
             --work target/agent-eval/work "$@" ;;
  bench)   sh bench/run.sh "$@" ;;
  cargo)   cargo "$@" ;;
  *)       usage ;;
esac
