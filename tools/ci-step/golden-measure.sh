#!/bin/sh
# Runs golden-capable CI gates under STAVE_GOLDEN=measure and prints a per-gate / per-kind
# byte-size summary via golden_measure_summary. Hash manifests land in the manifest dir
# (golden-lib.sh), not tests/golden/.
#   tools/ci-step/golden-measure.sh [--stage1 PATH] [--log PATH] [--gates "g1 g2 ..."] [--self-test]
# Env: STAVE_STAGE1_BIN, GOLDEN_MEASURE_LOG. Exit: 0 ok, 1 gate failure, 2 usage/invalid bin.
set -eu

CALLER="$PWD"
cd "$(dirname "$0")/../.."
ROOT="$PWD"
. "$ROOT/tools/ci-step/golden-lib.sh"

usage() {
  echo 'usage: golden-measure.sh [--stage1 PATH] [--log PATH] [--gates "g1 g2 ..."] [--self-test]' >&2
  exit 2
}

STAGE1_ARG="${STAVE_STAGE1_BIN:-}"
LOG_ARG="${GOLDEN_MEASURE_LOG:-}"
GATES="${STAVE_MEASURE_GATES:-stage1-fmt-gate stage1-explain-gate stage1-run-test-gate stage1-dump-goldens stage1-opt-gate stage1-ir-gate stage1-be-gate stage1-selfhost-gate stage1-gate}"
SELF_TEST=0

while [ $# -gt 0 ]; do
  case "$1" in
    --stage1)
      [ $# -ge 2 ] || usage
      STAGE1_ARG="$2"
      shift 2
      ;;
    --log)
      [ $# -ge 2 ] || usage
      LOG_ARG="$2"
      shift 2
      ;;
    --gates)
      [ $# -ge 2 ] || usage
      GATES="$2"
      shift 2
      ;;
    --self-test)
      SELF_TEST=1
      shift
      ;;
    -h | --help)
      usage
      ;;
    *)
      usage
      ;;
  esac
done

abs_from_caller() {
  case "$1" in
    /*) printf '%s\n' "$1" ;;
    *) printf '%s/%s\n' "$CALLER" "$1" ;;
  esac
}

if [ "$SELF_TEST" = 1 ]; then
  _st_dir=$(mktemp -d)
  trap 'rm -rf "$_st_dir"' EXIT

  rc=0
  sh "$ROOT/tools/ci-step/golden-measure.sh" --bad-flag >/dev/null 2>&1 || rc=$?
  [ "$rc" = 2 ] || { echo "self-test: --bad-flag returned $rc, expected 2" >&2; exit 1; }

  printf '#!/bin/sh\nexit 0\n' > "$_st_dir/nonexec"
  rc=0
  sh "$ROOT/tools/ci-step/golden-measure.sh" --stage1 "$_st_dir/nonexec" >/dev/null 2>&1 || rc=$?
  [ "$rc" = 2 ] || { echo "self-test: non-executable --stage1 returned $rc, expected 2" >&2; exit 1; }

  STAVE_GOLDEN=measure
  GOLDEN_MEASURE_LOG="$_st_dir/measure.log"
  export STAVE_GOLDEN GOLDEN_MEASURE_LOG
  golden_measure_setup "$_st_dir/default.log"
  cat > "$GOLDEN_MEASURE_LOG" <<'EOF'
120 fmt/check.txt
80 fmt/diff.txt
5000 gate/exit.txt
24000 gate/dumps.sha payload=987654 entries=42
EOF
  _st_sum=$(golden_measure_summary "$GOLDEN_MEASURE_LOG")
  printf '%s\n' "$_st_sum" | grep -q 'golden-measure: gate=fmt' || { echo "self-test: missing gate=fmt" >&2; exit 1; }
  printf '%s\n' "$_st_sum" | grep -q 'total fmt: 2 artifact(s), 200 bytes' || { echo "self-test: missing fmt total" >&2; exit 1; }
  printf '%s\n' "$_st_sum" | grep -q 'payload=987654 bytes, entries=42' || { echo "self-test: missing gate manifest stats" >&2; exit 1; }
  printf '%s\n' "$_st_sum" | grep -q 'total all: 4 artifact(s), 29200 bytes (manifest_payload=987654 bytes, entries=42)' || { echo "self-test: missing overall total" >&2; exit 1; }

  echo "golden-measure: self-test passed"
  exit 0
fi

OUT="$ROOT/target/golden-measure"
mkdir -p "$OUT"
if [ -n "$STAGE1_ARG" ]; then
  S1=$(abs_from_caller "$STAGE1_ARG")
  if [ ! -x "$S1" ]; then
    echo "golden-measure: stage1 binary is not executable: $S1" >&2
    exit 2
  fi
else
  S1="$OUT/stage1"
  if [ -d "$ROOT/crates/stave-cli" ]; then
    cargo build -q --locked --release -p stave-cli
    STAVE_STD_DIR="$ROOT" timeout 1800 "$ROOT/target/release/stave" build --release "$ROOT/compiler" -o "$S1"
  else
    seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
    PATH="/bin:/usr/bin" STAVE_STD_DIR="$ROOT" timeout 1800 "$seed" build --release "$ROOT/compiler" -o "$S1"
  fi
fi

if [ -n "$LOG_ARG" ]; then
  GOLDEN_MEASURE_LOG=$(abs_from_caller "$LOG_ARG")
else
  GOLDEN_MEASURE_LOG="$OUT/measure.log"
fi
STAVE_GOLDEN=measure
STAVE_STAGE1_BIN="$S1"
export STAVE_GOLDEN STAVE_STAGE1_BIN GOLDEN_MEASURE_LOG
: > "$GOLDEN_MEASURE_LOG"

fail=0
for gate in $GATES; do
  echo "golden-measure: running $gate" >&2
  case "$gate" in
    stage1-be-gate)
      sh "$ROOT/tools/ci-step/run.sh" stage1-be-gate obj objdyn plan layout x64fn x64mod irbuild stack x64enc x64vex x64evex a64enc a64simd a64mod a64fn || fail=1
      ;;
    *)
      sh "$ROOT/tools/ci-step/run.sh" "$gate" || fail=1
      ;;
  esac
done

golden_measure_summary "$GOLDEN_MEASURE_LOG"
if [ "$fail" != 0 ]; then
  echo "golden-measure: one or more gates failed" >&2
  exit 1
fi
