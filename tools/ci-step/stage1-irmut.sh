#!/bin/sh
# The IR text mutator in Stave (`stage1/irmut`) against stage0's (the ignored stave-ir test
# `ir_text_mutants`, which the stage1 IR gate takes its mutants and verdicts from): the package's
# unit tests, then STAVE_IR_MUTANTS (default 4000) mutants of one input list written by both,
# equal byte for byte. Inputs: the texts the reader fuzz test mutates (every case file below
# tests/conformance/dumps that starts with `stave.ir `, and the printer goldens), at most 64 KiB
# each. Builds stage0 (the debug build `test` leaves, or STAVE_GATE_PROFILE=release) and irmut
# with it.
#   tools/ci-step/run.sh stage1-irmut
# Internal: stage1-irmut.sh --same DIR0 DIR1 N compares DIR0/k.ir with DIR1/k.ir for every k
# below N: prints `irmut: mutant k differs` for the first 20 that differ, exit 1 on any.
set -eu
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

OUT="$ROOT/target/stage1-irmut"
PROFILE="${STAVE_GATE_PROFILE:-debug}"
S0="$ROOT/target/$PROFILE/stave"
MUTANTS="${STAVE_IR_MUTANTS:-4000}"
export STAVE_STD_DIR="$ROOT"

if [ "$PROFILE" = release ]; then cargo build -q --locked --release -p stave-cli; else cargo build -q --locked -p stave-cli; fi
mkdir -p "$OUT"
"$S0" test "$ROOT/stage1/irmut" >"$OUT/test.log" 2>&1 || { cat "$OUT/test.log"; exit 1; }
"$S0" build "$ROOT/stage1/irmut" -o "$OUT/irmut" >"$OUT/build.log" 2>&1 || { cat "$OUT/build.log"; exit 1; }

for f in "$ROOT"/tests/conformance/dumps/*/*.txt "$ROOT"/crates/stave-ir/tests/print_golden/*.ir; do
  [ -f "$f" ] && [ "$(wc -c < "$f")" -le 65536 ] && [ "$(head -c 9 "$f")" = "stave.ir " ] && echo "$f"
done | LC_ALL=C sort > "$OUT/inputs.txt"

STAVE_IR_MUTANTS_LIST="$OUT/inputs.txt" STAVE_IR_MUTANTS_OUT="$OUT/s0" STAVE_IR_MUTANTS="$MUTANTS" \
  cargo test -q --locked -p stave-ir --test ir_text_mutants -- --ignored >"$OUT/s0.log" 2>&1 \
  || { cat "$OUT/s0.log"; exit 1; }
"$OUT/irmut" "$OUT/inputs.txt" "$OUT/s1" "$MUTANTS" 2>"$OUT/s1.log" || { cat "$OUT/s1.log"; exit 1; }
if sh "$ROOT/tools/ci-step/stage1-irmut.sh" --same "$OUT/s0" "$OUT/s1" "$MUTANTS"; then
  echo "stage1-irmut: $MUTANTS / $MUTANTS mutants equal ($(wc -l < "$OUT/inputs.txt") inputs)"
else
  echo "stage1-irmut: FAILED" >&2
  exit 1
fi
