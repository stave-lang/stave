#!/bin/sh
# GPU conformance test step: runs tests/conformance/gpu/ through `stage1 test` with GPU device
# execution enabled (`STAVE_GPU_RUN=1`) when a GPU device is present. Exits 0 cleanly when
# tests/conformance/gpu/ has no tests yet.
#   tools/ci-step/run.sh gpu-run
set -eu
CALLER="$PWD"
cd "$(dirname "$0")/../.."
ROOT="$PWD"
OUT="$ROOT/target/gpu-run"
TESTS_DIR="$ROOT/tests/conformance/gpu"
TEST_TIMEOUT="${STAVE_GPU_TEST_TIMEOUT:-30}"
STEP_TIMEOUT="${STAVE_GPU_STEP_TIMEOUT:-300}"

if [ ! -d "$TESTS_DIR" ]; then
  echo "gpu-run: ok (0 tests; tests/conformance/gpu absent)"
  exit 0
fi

mkdir -p "$OUT"
find "$TESTS_DIR" \( -name '.*' -o -name '_*' \) -prune -o -type f \( -name '*.stv' -o -name 'stave.toml' \) -print > "$OUT/found.txt"
if [ ! -s "$OUT/found.txt" ]; then
  echo "gpu-run: ok (0 tests)"
  exit 0
fi

has_run=0
if [ -d "$TESTS_DIR/run" ]; then
  if find "$TESTS_DIR/run" \( -name '.*' -o -name '_*' \) -prune -o -type f \( -name '*.stv' -o -name 'stave.toml' \) -print | grep -q .; then
    has_run=1
  fi
fi

gpu_run=0
if [ -e /dev/nvidia0 ]; then
  gpu_run=1
elif [ "$has_run" = 1 ]; then
  echo "gpu-run: /dev/nvidia0 not found (GPU device required for tests/conformance/gpu/run)" >&2
  exit 1
fi

S1_BIN="${STAVE_STAGE1_BIN:-${STAGE1:-}}"
export STAVE_STD_DIR="$ROOT"

if [ -n "$S1_BIN" ]; then
  case "$S1_BIN" in /*) S1="$S1_BIN" ;; *) S1="$CALLER/$S1_BIN" ;; esac
  if [ ! -x "$S1" ]; then
    echo "gpu-run: STAVE_STAGE1_BIN is not executable: $S1_BIN" >&2
    exit 2
  fi
else
  S1="$OUT/stave"
  if [ ! -d "$ROOT/crates/stave-cli" ]; then
    seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
    PATH="/bin:/usr/bin" STAVE_STD_DIR="$ROOT" timeout 1800 "$seed" build "$ROOT/compiler" -o "$S1" > "$OUT/build.log" 2>&1 || {
      cat "$OUT/build.log" >&2
      exit 1
    }
  else
    PROFILE="${STAVE_GATE_PROFILE:-debug}"
    S0="$ROOT/target/$PROFILE/stave"
    if [ "$PROFILE" = release ]; then
      cargo build -q --locked --release -p stave-cli
    else
      cargo build -q --locked -p stave-cli
    fi
    timeout 1800 "$S0" build "$ROOT/compiler" -o "$S1" > "$OUT/build.log" 2>&1 || {
      cat "$OUT/build.log" >&2
      exit 1
    }
  fi
fi

# No writes under $HOME: the CUDA JIT cache is off, and the built GPU host shim is cached here.
export CUDA_CACHE_DISABLE=1
export XDG_CACHE_HOME="$OUT/cache"
STAVE_GPU_RUN="$gpu_run" timeout "$STEP_TIMEOUT" "$S1" test "$TESTS_DIR" --timeout "$TEST_TIMEOUT"
