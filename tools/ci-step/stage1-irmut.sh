#!/bin/sh
# The IR text mutator in Stave (`compiler/irmut`): the package's unit tests, then STAVE_IR_MUTANTS
# (default 4000) mutants of one input list, whose SHA manifest irmut/mutants.sha goes to the
# manifest dir (golden-lib.sh). Inputs: the texts the reader fuzz test mutates (every case file
# below tests/conformance/dumps that starts with `stave.ir `, and the printer goldens), at most
# 128 KiB each, each named by its path relative to the checkout, so the mutants do not depend on
# where the tree is. The verdicts on the mutants are the IR gate's (`stage1-ir-gate`).
# Env:
#   STAVE_GOLDEN=write|check|measure  check (default); `off` is refused: there is no stage0 to
#     compare against.
#   STAVE_STAGE1_BIN=PATH             pre-built compiler (else the one the seed builds from
#     compiler/).
#   tools/ci-step/run.sh stage1-irmut
set -eu
CALLER="$PWD"
cd "$(dirname "$0")/../.."
ROOT="$PWD"

STAVE_GOLDEN="${STAVE_GOLDEN:-check}"
if [ "$STAVE_GOLDEN" = off ]; then
  echo "stage1-irmut: STAVE_GOLDEN=off is gone (stage0 is not built any more): use check, write, or measure" >&2
  exit 2
fi
. "$ROOT/tools/ci-step/golden-lib.sh"

OUT="$ROOT/target/stage1-irmut"
MUTANTS="${STAVE_IR_MUTANTS:-4000}"
export STAVE_STD_DIR="$ROOT"
mkdir -p "$OUT"

S1_BIN="${STAVE_STAGE1_BIN:-${STAGE1:-}}"
mkdir -p "$OUT"
if [ -n "$S1_BIN" ]; then
  case "$S1_BIN" in /*) BUILDER="$S1_BIN" ;; *) BUILDER="$CALLER/$S1_BIN" ;; esac
  if [ ! -x "$BUILDER" ]; then
    echo "stage1-irmut: STAVE_STAGE1_BIN is not executable: $BUILDER" >&2
    exit 2
  fi
else
  seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
  PATH="/bin:/usr/bin" STAVE_STD_DIR="$ROOT" timeout 1800 "$seed" build "$ROOT/compiler" -o "$OUT/stage1" >"$OUT/build-stage1.log" 2>&1 || { cat "$OUT/build-stage1.log"; exit 1; }
  BUILDER="$OUT/stage1"
fi
rm -rf "$OUT/s1"
"$BUILDER" test "$ROOT/compiler/irmut" >"$OUT/test.log" 2>&1 || { cat "$OUT/test.log"; exit 1; }
"$BUILDER" build "$ROOT/compiler/irmut" -o "$OUT/irmut" >"$OUT/build.log" 2>&1 || { cat "$OUT/build.log"; exit 1; }

for f in "$ROOT"/tests/conformance/dumps/*/*.txt "$ROOT"/tests/ir/print_golden/*.ir; do
  [ -f "$f" ] && [ "$(wc -c < "$f")" -le 131072 ] && [ "$(head -c 9 "$f")" = "stave.ir " ] && printf '%s\t%s\n' "${f#"$ROOT"/}" "$f"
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
