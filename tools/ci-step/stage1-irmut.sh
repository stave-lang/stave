#!/bin/sh
# The IR text mutator in Stave (`stage1/irmut`) against stage0's (the ignored stave-ir test
# `ir_text_mutants`, which the stage1 IR gate takes its mutants and verdicts from): the package's
# unit tests, then STAVE_IR_MUTANTS (default 4000) mutants of one input list written by both,
# equal byte for byte. Inputs: the texts the reader fuzz test mutates (every case file below
# tests/conformance/dumps that starts with `stave.ir `, and the printer goldens), at most 64 KiB
# each. Builds stage0 (the debug build `test` leaves, or STAVE_GATE_PROFILE=release) and irmut
# with it.
# Env:
#   STAVE_GOLDEN=off|write|check|measure  off (default) compares against stage0; non-off modes
#     write the SHA manifest irmut/mutants.sha to the manifest dir (golden-lib.sh) without
#     running stage0's ir_text_mutants.
#   STAVE_STAGE1_BIN=PATH                 pre-built stage1 binary (skips cargo/stage0 build when
#     STAVE_GOLDEN is non-off).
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
PROFILE="${STAVE_GATE_PROFILE:-debug}"
S0="$ROOT/target/$PROFILE/stave"
MUTANTS="${STAVE_IR_MUTANTS:-4000}"
export STAVE_STD_DIR="$ROOT"

S1_BIN="${STAVE_STAGE1_BIN:-${STAGE1:-}}"
if [ -n "$S1_BIN" ]; then
  case "$S1_BIN" in /*) S1="$S1_BIN" ;; *) S1="$CALLER/$S1_BIN" ;; esac
  if [ ! -x "$S1" ]; then
    echo "stage1-irmut: STAVE_STAGE1_BIN is not executable: $S1" >&2
    exit 2
  fi
fi

if [ "$STAVE_GOLDEN" != off ] && [ -n "$S1_BIN" ]; then
  BUILDER="$S1"
elif [ "$STAVE_GOLDEN" != off ] && [ ! -d "$ROOT/crates/stave-cli" ]; then
  seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
  mkdir -p "$OUT"
  PATH="/bin:/usr/bin" STAVE_STD_DIR="$ROOT" timeout 1800 "$seed" build "$ROOT/compiler" -o "$OUT/stage1" >"$OUT/build-stage1.log" 2>&1 || { cat "$OUT/build-stage1.log"; exit 1; }
  BUILDER="$OUT/stage1"
else
  if [ "$PROFILE" = release ]; then cargo build -q --locked --release -p stave-cli; else cargo build -q --locked -p stave-cli; fi
  BUILDER="$S0"
fi
if [ ! -x "$BUILDER" ]; then
  echo "stage1-irmut: compiler is not executable: $BUILDER" >&2
  exit 2
fi
mkdir -p "$OUT"
rm -rf "$OUT/s0" "$OUT/s1"
"$BUILDER" test "$ROOT/compiler/irmut" >"$OUT/test.log" 2>&1 || { cat "$OUT/test.log"; exit 1; }
"$BUILDER" build "$ROOT/compiler/irmut" -o "$OUT/irmut" >"$OUT/build.log" 2>&1 || { cat "$OUT/build.log"; exit 1; }

for f in "$ROOT"/tests/conformance/dumps/*/*.txt "$ROOT"/tests/ir/print_golden/*.ir; do
  [ -f "$f" ] && [ "$(wc -c < "$f")" -le 131072 ] && [ "$(head -c 9 "$f")" = "stave.ir " ] && echo "$f"
done | LC_ALL=C sort > "$OUT/inputs.txt"

if [ "$STAVE_GOLDEN" = off ]; then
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
else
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
fi
