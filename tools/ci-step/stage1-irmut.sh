#!/bin/sh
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
  echo "stage1-irmut: STAVE_GOLDEN must be check, write, or measure" >&2
  exit 2
fi
. "$ROOT/tools/ci-step/golden-lib.sh"

OUT="$ROOT/target/stage1-irmut"
PER_INPUT=80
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
if [ -x "${STAVE_IRMUT_BIN:-}" ]; then cp "$STAVE_IRMUT_BIN" "$OUT/irmut"
else "$BUILDER" build "$ROOT/compiler/irmut" -o "$OUT/irmut" >"$OUT/build.log" 2>&1 || { cat "$OUT/build.log"; exit 1; }; fi

rm -rf "$OUT/swapped"
mkdir -p "$OUT/swapped"
for f in "$ROOT"/tests/ir/arch/*.ir; do
  sed -e '1s/"x86_64-linux-v2"/"SWAP"/' -e '1s/"aarch64-linux"/"x86_64-linux-v2"/' -e '1s/"SWAP"/"aarch64-linux"/' "$f" > "$OUT/swapped/${f##*/}"
done
for f in "$ROOT"/tests/conformance/dumps/*/*.txt "$ROOT"/tests/ir/print_golden/*.ir "$ROOT"/tests/ir/arch/*.ir "$OUT"/swapped/*.ir "$ROOT"/tests/opt/*/input.ir; do
  [ -f "$f" ] && [ "$(wc -c < "$f")" -le 131072 ] && [ "$(head -c 9 "$f")" = "stave.ir " ] || continue
  case "$f" in "$OUT"/*) key="other-arch/tests/ir/arch/${f##*/}" ;; *) key="${f#"$ROOT"/}" ;; esac
  printf '%s\t%s\n' "$key" "$f"
done | LC_ALL=C sort > "$OUT/inputs.txt"

if [ ! -s "$OUT/inputs.txt" ]; then
  echo "stage1-irmut: no inputs found in $OUT/inputs.txt" >&2
  exit 1
fi
inputs=$(wc -l < "$OUT/inputs.txt" | tr -d ' ')
mutants=$((PER_INPUT * inputs))
"$OUT/irmut" "$OUT/inputs.txt" "$OUT/s1" "$mutants" 2>"$OUT/s1.log" || { cat "$OUT/s1.log"; exit 1; }
(cd "$OUT/s1" && seq 0 $((mutants - 1)) | sed 's/$/.ir/' | xargs sha256sum >../sha.txt && seq 0 $((mutants - 1)) | sed 's/$/.ir/' | xargs stat -c %s >../size.txt) || {
  echo "stage1-irmut: a mutant is missing below $OUT/s1" >&2
  exit 1
}
golden_manifest_init "$OUT/mutants.tmp"
if ! paste -d ' ' "$OUT/s1/recipes.txt" "$OUT/sha.txt" "$OUT/size.txt" | awk -v n="$mutants" '
  $1 != NR - 1 || $6 != $1 ".ir" || $7 == 0 { print "stage1-irmut: missing or empty mutant: " (NR - 1) ".ir" > "/dev/stderr"; bad = 1; exit 1 }
  { print $3 "/" $4, $5, $7 }
  END { if (!bad && NR != n) { print "stage1-irmut: " NR " of " n " mutants written" > "/dev/stderr"; exit 1 } }' >"$OUT/mutants.tmp"; then
  exit 1
fi
seq 0 $((mutants - 1)) | xargs -P "${STAVE_JOBS:-$(nproc)}" -I K sh -c '
  rc=0
  timeout -k 5 60 "$1" ir check "$2/K.ir" >/dev/null 2>"$2/K.err" || rc=$?
  if [ "$rc" = 0 ]; then v=a
  elif [ "$rc" = 1 ] && grep -q ": verify: " "$2/K.err"; then v=v
  elif [ "$rc" = 1 ] && grep -q ": error: " "$2/K.err"; then v=e
  elif [ "$rc" = 124 ]; then v="hang"
  else v="crash"; fi
  echo "K $v"' sh "$BUILDER" "$OUT/s1" > "$OUT/verdicts.raw"
if ! awk -v dir="$OUT/s1" '
  FILENAME == ARGV[1] { v[$1] = $2; next }
  { c = v[$1]
    if (c != "a" && c != "v" && c != "e") {
      printf "MUTANT %s/%s.ir (%s): %s\n", dir, $1, $4, (c == "" ? "no verdict" : c) > "/dev/stderr"; bad = 1; next }
    s[$4] = s[$4] c }
  END { for (key in s) printf "%s\t%s\n", key, s[key]; exit bad }' \
  "$OUT/verdicts.raw" "$OUT/s1/recipes.txt" > "$OUT/verdicts.tmp"; then
  echo "stage1-irmut: FAILED" >&2
  exit 1
fi
LC_ALL=C sort "$OUT/verdicts.tmp" > "$OUT/verdicts.txt"
fail=0
golden_text irmut verdicts.txt "$OUT/verdicts.txt" || fail=1
seq 0 $((mutants - 1)) | sed "s|.*|$OUT/s1/&.err|" | xargs cat |
  sed -E -n 's/^.*: (verify|error): /\1: /p' |
  sed -E 's/`[^`]*`/`_`/g; s/\([^()]*\)/()/g; s/0x[0-9a-fA-F]+|[0-9]+/N/g; s/unexpected byte .*/unexpected byte _/' |
  LC_ALL=C sort | uniq -c | sed 's/^ *//' > "$OUT/messages.txt"
golden_text irmut messages.txt "$OUT/messages.txt" || fail=1
golden_manifest_finish irmut mutants.sha "$OUT/mutants.tmp" - || fail=1
if [ "$fail" != 0 ]; then
  echo "stage1-irmut: FAILED" >&2
  exit 1
fi
echo "stage1-irmut: $mutants mutants ($STAVE_GOLDEN, $inputs inputs)"
