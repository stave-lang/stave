#!/bin/sh
# The IR text mutator in Stave (`compiler/irmut`) on its own: the package's unit tests, then
# STAVE_IR_MUTANTS (default 4000) mutants of the IR texts below tests (every case file below
# tests/conformance/dumps that starts with `stave.ir `, and the printer goldens), at most 128 KiB
# each; every mutant is written and not empty. stage1-ir-gate runs irmut on its own inputs and
# checks the verdicts. The compiler: STAVE_STAGE1_BIN, else the one the seed builds from compiler/.
# Env:
#   STAVE_GOLDEN=off|write|check|measure  non-off modes also write the SHA manifest
#     irmut/mutants.sha to the manifest dir (golden-lib.sh).
#   STAVE_STAGE1_BIN=PATH                 pre-built compiler.
#   tools/ci-step/run.sh stage1-irmut
# Internal: stage1-irmut.sh --same DIR0 DIR1 N compares DIR0/k.ir with DIR1/k.ir for every k
# below N: prints `irmut: mutant k differs` for the first 20 that differ, exit 1 on any.
set -eu
CALLER="$PWD"
cd "$(dirname "$0")/../.."
ROOT="$PWD"

if [ "${1:-}" = "--same" ]; then
  seq 0 $(($4 - 1)) | while read -r k; do
    cmp -s "$2/$k.ir" "$3/$k.ir" || echo "irmut: mutant $k differs ($2/$k.ir, $3/$k.ir)"
  done > "$3/differ.txt"
  if [ -s "$3/differ.txt" ]; then
    head -20 "$3/differ.txt"
    echo "irmut: $(wc -l < "$3/differ.txt") of $4 mutants differ"
    exit 1
  fi
  exit 0
fi

. "$ROOT/tools/ci-step/golden-lib.sh"

OUT="$ROOT/target/stage1-irmut"
MUTANTS="${STAVE_IR_MUTANTS:-4000}"
export STAVE_STD_DIR="$ROOT"
mkdir -p "$OUT"

S1_BIN="${STAVE_STAGE1_BIN:-${STAGE1:-}}"
if [ -n "$S1_BIN" ]; then
  case "$S1_BIN" in /*) BUILDER="$S1_BIN" ;; *) BUILDER="$CALLER/$S1_BIN" ;; esac
else
  seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
  PATH="/bin:/usr/bin" STAVE_STD_DIR="$ROOT" timeout 1800 "$seed" build "$ROOT/compiler" -o "$OUT/stage1" >"$OUT/build-stage1.log" 2>&1 || { cat "$OUT/build-stage1.log"; exit 1; }
  BUILDER="$OUT/stage1"
fi
if [ ! -x "$BUILDER" ]; then
  echo "stage1-irmut: compiler is not executable: $BUILDER" >&2
  exit 2
fi
rm -rf "$OUT/s1"
"$BUILDER" test "$ROOT/compiler/irmut" >"$OUT/test.log" 2>&1 || { cat "$OUT/test.log"; exit 1; }
"$BUILDER" build "$ROOT/compiler/irmut" -o "$OUT/irmut" >"$OUT/build.log" 2>&1 || { cat "$OUT/build.log"; exit 1; }

for f in "$ROOT"/tests/conformance/dumps/*/*.txt "$ROOT"/tests/ir/print_golden/*.ir; do
  [ -f "$f" ] && [ "$(wc -c < "$f")" -le 131072 ] && [ "$(head -c 9 "$f")" = "stave.ir " ] && echo "$f"
done | LC_ALL=C sort > "$OUT/inputs.txt"
if [ ! -s "$OUT/inputs.txt" ]; then
  echo "stage1-irmut: no inputs found in $OUT/inputs.txt" >&2
  exit 1
fi
"$OUT/irmut" "$OUT/inputs.txt" "$OUT/s1" "$MUTANTS" 2>"$OUT/s1.log" || { cat "$OUT/s1.log"; exit 1; }
golden_manifest_init "$OUT/mutants.tmp"
k=0
while [ "$k" -lt "$MUTANTS" ]; do
  f="$OUT/s1/$k.ir"
  if [ ! -s "$f" ]; then
    echo "stage1-irmut: missing or empty mutant: $f" >&2
    exit 1
  fi
  golden_manifest_add "$OUT/mutants.tmp" "$k.ir" "$f" || exit 1
  k=$((k + 1))
done
# The keys are 0.ir .. MUTANTS-1.ir, each checked above: no key golden.
if ! golden_manifest_finish irmut mutants.sha "$OUT/mutants.tmp" -; then
  echo "stage1-irmut: FAILED" >&2
  exit 1
fi
echo "stage1-irmut: $MUTANTS mutants ($STAVE_GOLDEN, $(wc -l < "$OUT/inputs.txt" | tr -d ' ') inputs)"
