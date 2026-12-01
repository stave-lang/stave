#!/bin/sh
# stage1 `fmt` equivalence gate: builds stage0 (the debug build `test` leaves, or
# STAVE_GATE_PROFILE=release) and stage1 with it, copies every `.stv` file below std, runtime,
# stage1/src, tests, and bench into two trees, and runs on them, with the same directory
# arguments, `stave fmt` (tree 0) and `stage1 fmt` (tree 1):
#   1. `fmt --check`: stdout (the files that would change, in order), stderr (the diagnostics of
#      the files refused), and the exit status must be equal;
#   2. `fmt`: the same, then the two trees must be equal byte for byte;
#   3. `fmt --check` again on the formatted trees (idempotence): equal, and no file listed.
# stage0's lines that start `stave: ` are compared as `stage1: ` (each compiler names itself). The
# two compilers of a step run at the same time.
# Fails on any difference; on a byte difference it lists the files that differ.
#   tools/ci-step/run.sh stage1-fmt-gate
set -eu
cd "$(dirname "$0")/../.."
ROOT="$PWD"
OUT="$ROOT/target/stage1-fmt-gate"
PROFILE="${STAVE_GATE_PROFILE:-debug}"
S0="$ROOT/target/$PROFILE/stave"
S1="$OUT/stage1"
DIRS="std runtime stage1/src tests bench"
export STAVE_STD_DIR="$ROOT"

if [ "$PROFILE" = release ]; then cargo build -q --locked --release -p stave-cli; else cargo build -q --locked -p stave-cli; fi
mkdir -p "$OUT"
"$S0" build "$ROOT/stage1" -o "$S1" >"$OUT/build.log" 2>&1 || { cat "$OUT/build.log"; exit 1; }

rm -rf "$OUT/0" "$OUT/1"
mkdir -p "$OUT/0" "$OUT/1"
# shellcheck disable=SC2086
find $DIRS -name '*.stv' -type f | LC_ALL=C sort > "$OUT/files.txt"
tar -cf "$OUT/files.tar" -T "$OUT/files.txt"
tar -xf "$OUT/files.tar" -C "$OUT/0"
tar -xf "$OUT/files.tar" -C "$OUT/1"

fail=0
# one K EXE PHASE ARGS..: compiler K's run in tree K; its exit status goes to PHASE.K.rc.
one() {
  k=$1
  exe=$2
  ph=$3
  shift 3
  rc=0
  # shellcheck disable=SC2086
  (cd "$OUT/$k" && timeout 300 "$exe" fmt "$@" $DIRS) >"$OUT/$ph.$k.out" 2>"$OUT/$ph.$k.err" || rc=$?
  echo "$rc" > "$OUT/$ph.$k.rc"
}
# run PHASE ARGS..: both compilers at once, each in its tree; compares stdout, stderr, and exit
# status.
run() {
  phase=$1
  shift
  one 0 "$S0" "$phase" "$@" &
  one 1 "$S1" "$phase" "$@"
  wait
  s0=$(cat "$OUT/$phase.0.rc")
  s1=$(cat "$OUT/$phase.1.rc")
  sed -i 's/^stave: /stage1: /' "$OUT/$phase.0.err"
  if [ "$s0" != "$s1" ]; then
    echo "stage1-fmt-gate: $phase: exit status stage0 $s0, stage1 $s1"
    fail=1
  fi
  for x in out err; do
    if ! cmp -s "$OUT/$phase.0.$x" "$OUT/$phase.1.$x"; then
      echo "stage1-fmt-gate: $phase: std$x differs (first lines of the diff):"
      diff "$OUT/$phase.0.$x" "$OUT/$phase.1.$x" | head -20 || true
      fail=1
    fi
  done
  echo "stage1-fmt-gate: $phase: exit $s0, $(wc -l < "$OUT/$phase.0.out") files listed, $(wc -l < "$OUT/$phase.0.err") stderr lines"
}

run check --check
run write
if ! diff -rq "$OUT/0" "$OUT/1" > "$OUT/write.diff"; then
  echo "stage1-fmt-gate: the formatted trees differ in $(wc -l < "$OUT/write.diff") files:"
  head -20 "$OUT/write.diff"
  fail=1
fi
run again --check
if [ -s "$OUT/again.1.out" ]; then
  echo "stage1-fmt-gate: formatting is not idempotent for $(wc -l < "$OUT/again.1.out") files:"
  head -20 "$OUT/again.1.out"
  fail=1
fi

if [ "$fail" != 0 ]; then
  echo "stage1-fmt-gate: FAILED" >&2
  exit 1
fi
echo "stage1-fmt-gate: ok ($(wc -l < "$OUT/files.txt") files, $(tr '\n' '\0' < "$OUT/files.txt" | xargs -0 cat | wc -l) lines)"
