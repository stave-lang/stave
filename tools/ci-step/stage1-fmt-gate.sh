#!/bin/sh
# Env:
#   STAVE_STAGE1_BIN=PATH                 pre-built stage1 binary (skips stage0/stage1 build
#     when STAVE_GOLDEN is non-off).
#   tools/ci-step/run.sh stage1-fmt-gate
set -eu
CALLER="$PWD"
cd "$(dirname "$0")/../.."
ROOT="$PWD"
STAVE_GOLDEN="${STAVE_GOLDEN:-check}"
. "$ROOT/tools/ci-step/golden-lib.sh"
OUT="$ROOT/target/stage1-fmt-gate"
PROFILE="${STAVE_GATE_PROFILE:-debug}"
S0="$ROOT/target/$PROFILE/stave"
S1="$OUT/stage1"
DIRS="std runtime compiler tests bench"
export STAVE_STD_DIR="$ROOT"

mkdir -p "$OUT"
golden_measure_setup "$OUT/golden-measure.log"
if [ "$STAVE_GOLDEN" != off ] && [ -n "${STAVE_STAGE1_BIN:-}" ]; then
  case "$STAVE_STAGE1_BIN" in /*) S1="$STAVE_STAGE1_BIN" ;; *) S1="$CALLER/$STAVE_STAGE1_BIN" ;; esac
  if [ ! -x "$S1" ]; then
    echo "stage1-fmt-gate: STAVE_STAGE1_BIN is not executable: $STAVE_STAGE1_BIN" >&2
    exit 2
  fi
elif [ "$STAVE_GOLDEN" != off ] && [ ! -d "$ROOT/crates/stave-cli" ]; then
  seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
  PATH="/bin:/usr/bin" STAVE_STD_DIR="$ROOT" timeout 1800 "$seed" build "$ROOT/compiler" -o "$S1" >"$OUT/build.log" 2>&1 || { cat "$OUT/build.log"; exit 1; }
else
  if [ "$PROFILE" = release ]; then cargo build -q --locked --release -p stave-cli; else cargo build -q --locked -p stave-cli; fi
  "$S0" build "$ROOT/compiler" -o "$S1" >"$OUT/build.log" 2>&1 || { cat "$OUT/build.log"; exit 1; }
fi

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
# run PHASE ARGS..: in STAVE_GOLDEN=off, both compilers at once, comparing stdout, stderr, and
# exit status; in golden modes, runs stage1 alone and applies golden_text under fmt/.
run() {
  phase=$1
  shift
  if [ "$STAVE_GOLDEN" = off ]; then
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
  else
    one 1 "$S1" "$phase" "$@"
    s1=$(cat "$OUT/$phase.1.rc")
    if [ "$phase" = check ]; then
      golden_text fmt check.rc "$OUT/check.1.rc" || fail=1
      golden_norm < "$OUT/check.1.out" > "$OUT/check.1.out.norm"
      golden_text fmt check.out "$OUT/check.1.out.norm" || fail=1
      golden_norm < "$OUT/check.1.err" | fmt_err > "$OUT/check.1.err.norm"
      golden_text fmt check.err "$OUT/check.1.err.norm" || fail=1
    else
      if ! cmp -s "$OUT/check.1.rc" "$OUT/$phase.1.rc"; then
        echo "stage1-fmt-gate: $phase: exit $s1, \`fmt --check\` exited $(cat "$OUT/check.1.rc")"
        fail=1
      fi
      if ! cmp -s "$OUT/check.1.err" "$OUT/$phase.1.err"; then
        echo "stage1-fmt-gate: $phase: stderr differs from that of \`fmt --check\` (first lines of the diff):"
        diff "$OUT/check.1.err" "$OUT/$phase.1.err" | head -20 || true
        fail=1
      fi
      if [ "$phase" = write ] && [ -s "$OUT/write.1.out" ]; then
        echo "stage1-fmt-gate: write: stdout is not empty:"
        head -20 "$OUT/write.1.out"
        fail=1
      fi
    fi
    echo "stage1-fmt-gate: $phase: exit $s1, $(wc -l < "$OUT/$phase.1.out") files listed, $(wc -l < "$OUT/$phase.1.err") stderr lines"
  fi
}

fmt_err() {
  LC_ALL=C awk '
    inrec && substr($0, 1, 2) == "  " { next }
    { inrec = 0 }
    match($0, /: (error|warning|suggestion)\[E[0-9][0-9][0-9][0-9]\]: /) {
      print substr($0, 1, RSTART - 1) ": " substr($0, RSTART + RLENGTH - 8, 5)
      inrec = 1
      next
    }
    { print }'
}

run check --check
run write
if [ "$STAVE_GOLDEN" = off ]; then
  if ! diff -rq "$OUT/0" "$OUT/1" > "$OUT/write.diff"; then
    echo "stage1-fmt-gate: the formatted trees differ in $(wc -l < "$OUT/write.diff") files:"
    head -20 "$OUT/write.diff"
    fail=1
  fi
else
  golden_manifest_init "$OUT/formatted.tmp"
  (cd "$OUT" && LC_ALL=C diff -rq 0 1 > "$OUT/write.diff") || {
    _dr=$?
    [ "$_dr" -eq 1 ] || { cat "$OUT/write.diff" >&2; fail=1; }
  }
  if grep -q '^Only in ' "$OUT/write.diff"; then
    echo "stage1-fmt-gate: write added or removed files:" >&2
    grep '^Only in ' "$OUT/write.diff" | head -20 >&2
    fail=1
  fi
  sed -n 's|^Files 0/\(.*\) and 1/\1 differ$|\1|p' "$OUT/write.diff" | LC_ALL=C sort > "$OUT/formatted.list"
  while IFS= read -r f; do
    [ -n "$f" ] || continue
    golden_manifest_add "$OUT/formatted.tmp" "$f" "$OUT/1/$f" || fail=1
  done < "$OUT/formatted.list"
  golden_manifest_finish fmt formatted.sha "$OUT/formatted.tmp" || fail=1
fi
run again --check
if [ -s "$OUT/again.1.out" ]; then
  echo "stage1-fmt-gate: formatting is not idempotent for $(wc -l < "$OUT/again.1.out") files:"
  head -20 "$OUT/again.1.out"
  fail=1
fi
golden_measure_summary "${GOLDEN_MEASURE_LOG:-}" fmt || fail=1
for f in "$ROOT"/tests/golden/fmt/*; do
  [ -e "$f" ] || continue
  case "${f##*/}" in
    check.rc | check.out | check.err | formatted.keys) ;;
    *)
      if [ "$STAVE_GOLDEN" = write ]; then
        rm -f "$f"
      elif [ "$STAVE_GOLDEN" = check ]; then
        echo "stage1-fmt-gate: tests/golden/fmt/${f##*/} is not a golden of this gate; STAVE_GOLDEN=write deletes it" >&2
        fail=1
      fi
      ;;
  esac
done

if [ "$fail" != 0 ]; then
  echo "stage1-fmt-gate: FAILED" >&2
  exit 1
fi
echo "stage1-fmt-gate: ok ($(wc -l < "$OUT/files.txt") files, $(tr '\n' '\0' < "$OUT/files.txt" | xargs -0 cat | wc -l) lines)"
