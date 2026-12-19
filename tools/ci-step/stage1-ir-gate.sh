#!/bin/sh
# stage1 IR text gate (contracts/checked-ir.md; stage-gates.md `lir`, `ir`, `opt`): stage1's IR
# library reads, verifies, and prints the IR text stage0 prints, byte for byte, and on mutated text
# its verdict is stage0's.
#
# Round trip: builds stage0 (the debug build `test` leaves, or STAVE_GATE_PROFILE=release) and
# stage1 with it, then per root of the corpus and per target (x86_64-linux, aarch64-linux) runs
# `stave check --dump=lir,ir` and `stave check --release --dump=lir,ir,opt`, and `stage1 ir fmt`
# on every text written (a root with error diagnostics writes none): its output must be the input.
# Counts per target, mode, and level. An empty file is no text: stage0 writes one for a program
# whose lowering it does not implement; such files are counted apart. A stage0 run may exit 0, 1
# (error diagnostics), or 2 (not implemented): any other status is a compiler bug (3, or a crash)
# and fails the gate, whether the run wrote a text or not.
#
# Mutants: STAVE_IR_MUTANTS (default 4000) mutants of the round trip's texts of at most 128 KiB,
# written by `stage1/irmut` and, with stage0's verdicts, by the ignored stave-ir test
# `ir_text_mutants` (the reader fuzz test's mutator): the two sets are equal byte for byte, and
# `stage1 ir check` on each of irmut's must agree: accepted, refused in lines or structure (an
# `error:` line), or refused by the verifier or the bounds audit (a `verify:` line).
# The mutants golden has one line per input, `ROOT:TARGET-MODE/LEVEL`, a tab, and a letter per mutant of
# that input (a accepted, v verify, e error), so a corpus change moves only the lines of the inputs it adds,
# drops, or edits (and the last ordinals the fixed total takes from or gives to the others).
#
# Optimizer goldens, each run under the case's `limits` (one `--limit` per line), on `input.ir`
# and on its `stage1 ir fmt` text, both byte-equal to the expected file: `--dump=inline` against
# `inline.txt`; `--dump-phase=inline --verify-phases` against `inline.ir`; and on every case without
# a `passes` file `--dump-phase=clean --verify-phases` against `clean.ir`, else `output.ir` (a
# decision-only case has neither: its module is verified, and the two runs must agree). On the same
# cases the plain run (all passes, no phase flag) equals `output.ir` the same way. stage0's
# `stave ir check` loads every module after a phase and every output. No case is skipped. The
# command line: usage errors exit 2, an input other than a `release checked` module exits 1, each
# with its message. (Exit 3, a phase module the verifier refuses, is `stave test stage1`'s, by a
# fault put into one phase.)
#
# Pipeline: on every release `checked` text of the round trip, under the table's limits and under
# `rounds=3 threshold=100 cap=20000`: `stage1 ir opt --dump-phase=clean --verify-phases` (the
# module after C*) and plain `stage1 ir opt` (the output, every pass), each exits 0 and stage0
# loads its module. stage0 runs the base passes only, so the output has no stage0 text to equal.
#
# Corpus: the roots of the stage1 gate (every package and other `.stv` file below
# tests/conformance), the bench programs, and the stage1 package itself (the largest text: its
# read + print time is printed against stage0's `stave ir fmt`).
#
# Shards: with K/N the round trip takes the roots dealt to shard K, and the base passes, the
# pipeline, and the mutants run on the texts of those roots: the N shards together cover every
# root, each in exactly one. Roots are dealt in list order, each to the shard with the least load
# (the lowest number on a tie); a root weighs 1 and the stage1 package, whose texts are about a
# sixth of all bytes and which alone runs for minutes, weighs 250. It is dealt first and starts
# first, so the other roots run beside it. Each shard runs all the optimizer goldens and command
# line cases, and its own STAVE_IR_MUTANTS mutants.
# Env:
#   STAVE_GOLDEN=off|write|check|measure  check (default) compares the mutant verdicts against
#     tests/golden/ir/; the round trip hashes (roundtrip*.sha) go to the manifest dir
#     (golden-lib.sh); off compares against stage0.
#   STAVE_STAGE1_BIN=PATH                 pre-built stage1 binary (skips stage0/stage1 build
#     when STAVE_GOLDEN is non-off).
#   tools/ci-step/run.sh stage1-ir-gate [K/N]
# Internal: stage1-ir-gate.sh --one N ROOT compares one root (run in parallel by xargs).
set -eu
CALLER="$PWD"
cd "$(dirname "$0")/../.."
ROOT="$PWD"
STAVE_GOLDEN="${STAVE_GOLDEN:-check}"
. "$ROOT/tools/ci-step/golden-lib.sh"
OUT="$ROOT/target/stage1-ir-gate"
PROFILE="${STAVE_GATE_PROFILE:-debug}"
S0="$ROOT/target/$PROFILE/stave"
S1="$OUT/stage1"
if [ "$STAVE_GOLDEN" != off ] && [ -n "${STAVE_STAGE1_BIN:-}" ]; then
  case "$STAVE_STAGE1_BIN" in /*) S1="$STAVE_STAGE1_BIN" ;; *) S1="$CALLER/$STAVE_STAGE1_BIN" ;; esac
  if [ ! -x "$S1" ]; then
    echo "stage1-ir-gate: STAVE_STAGE1_BIN is not executable: $STAVE_STAGE1_BIN" >&2
    exit 2
  fi
  export STAVE_STAGE1_BIN="$S1"
fi
export STAVE_STD_DIR="$ROOT"
. "$ROOT/tools/ci-step/corpus-lib.sh"
MUTANTS="${STAVE_IR_MUTANTS:-4000}"

if [ "${1:-}" = "--one" ]; then
  d="$OUT/w/$2"
  root="$3"
  for t in x86_64-linux aarch64-linux; do
    for m in debug release; do
      mkdir -p "$d/$t-$m"
      rm -f "$d/$t-$m/lir.txt" "$d/$t-$m/ir.txt" "$d/$t-$m/opt.txt"
    done
    for m in debug release; do
      if [ "$m" = release ]; then flags="--release --dump=lir,ir,opt"; else flags="--dump=lir,ir"; fi
      if [ "$STAVE_GOLDEN" = off ]; then
        # shellcheck disable=SC2086
        corpus_dump "$S0" "$root" "$d/$t-$m" "$t" "$m" $flags
      else
        # shellcheck disable=SC2086
        corpus_dump_as stage1 "$S1" "$root" "$d/$t-$m" "$t" "$m" $flags
      fi
    done
    for m in debug release; do
      for lv in lir ir opt; do
        f="$d/$t-$m/$lv.txt"
        [ -f "$f" ] || continue
        if [ ! -s "$f" ]; then
          echo "EMPTY $t $m $lv $f"
          continue
        fi
        if "$S1" ir fmt "$f" > "$f.s1" 2> "$f.err"; then
          if cmp -s "$f" "$f.s1"; then
            echo "SAME $t $m $lv $(wc -c < "$f") $f"
          else
            echo "DIFF $t $m $lv $f (first: $(cmp "$f" "$f.s1" 2>&1 | head -1))"
          fi
        else
          echo "FAIL $t $m $lv $f ($(head -c 300 "$f.err"))"
        fi
      done
    done
  done
  exit 0
fi

SHARD="${1:-1/1}"
K="${SHARD%/*}"
N="${SHARD#*/}"
if [ "$SHARD" != "$K/$N" ] || ! [ "$K" -ge 1 ] 2>/dev/null || ! [ "$K" -le "$N" ] 2>/dev/null; then
  echo "stage1-ir-gate: bad shard \`$SHARD\`: want K/N with 1 <= K <= N" >&2
  exit 2
fi
if [ "$N" -eq 1 ]; then
  RT_MANIFEST="roundtrip.sha"
  MUT_FILE="mutants.txt"
else
  RT_MANIFEST="roundtrip-$K-of-$N.sha"
  MUT_FILE="mutants-$K-of-$N.txt"
fi

mkdir -p "$OUT"
if [ "$STAVE_GOLDEN" != off ] && [ -n "${STAVE_STAGE1_BIN:-}" ]; then
  "$S1" build "$ROOT/compiler/irmut" -o "$OUT/irmut" >"$OUT/irmut-build.log" 2>&1 || { cat "$OUT/irmut-build.log"; exit 1; }
elif [ "$STAVE_GOLDEN" != off ] && [ ! -d "$ROOT/crates/stave-cli" ]; then
  seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
  PATH="/bin:/usr/bin" STAVE_STD_DIR="$ROOT" timeout 1800 "$seed" build "$ROOT/compiler" -o "$S1" >"$OUT/build.log" 2>&1 || { cat "$OUT/build.log"; exit 1; }
  "$S1" build "$ROOT/compiler/irmut" -o "$OUT/irmut" >"$OUT/irmut-build.log" 2>&1 || { cat "$OUT/irmut-build.log"; exit 1; }
else
  if [ "$PROFILE" = release ]; then cargo build -q --locked --release -p stave-cli; else cargo build -q --locked -p stave-cli; fi
  "$S0" build "$ROOT/compiler" -o "$S1" >"$OUT/build.log" 2>&1 || { cat "$OUT/build.log"; exit 1; }
  if [ "$STAVE_GOLDEN" = off ]; then
    "$S0" build "$ROOT/compiler/irmut" -o "$OUT/irmut" >"$OUT/irmut-build.log" 2>&1 || { cat "$OUT/irmut-build.log"; exit 1; }
  else
    "$S1" build "$ROOT/compiler/irmut" -o "$OUT/irmut" >"$OUT/irmut-build.log" 2>&1 || { cat "$OUT/irmut-build.log"; exit 1; }
  fi
fi

# Optimizer goldens (opt-passes.md "Gates").
fail=0
lims_of() { if [ -f "$1/limits" ]; then sed 's/^/--limit /' "$1/limits" | tr '\n' ' '; fi; }
ocases=0
osame=0
for c in "$ROOT"/tests/opt/*/; do
  [ -f "$c/inline.txt" ] || continue
  ocases=$((ocases + 1))
  lims=$(lims_of "$c")
  o="$OUT/opt-$(basename "$c")"
  # shellcheck disable=SC2086
  if "$S1" ir opt --dump=inline $lims "$c/input.ir" > "$o.inline" 2> "$o.err" &&
     "$S1" ir fmt "$c/input.ir" > "$o.fmt" &&
     "$S1" ir opt --dump=inline $lims "$o.fmt" > "$o.fmt.inline" &&
     cmp -s "$c/inline.txt" "$o.inline" && cmp -s "$c/inline.txt" "$o.fmt.inline"; then
    osame=$((osame + 1))
  else
    echo "OPT DIFF $(basename "$c") ($(diff "$c/inline.txt" "$o.inline" 2>&1 | head -3 | tr '\n' ' ')$(head -c 200 "$o.err"))"
    fail=1
  fi
done
echo "stage1-ir-gate: opt inline dumps $osame / $ocases equal"

# phase_ok CASE PHASE WANT: the module after PHASE of the last round, verified by stage1, on the
# input and on its fmt text, equals WANT (empty: the run on the input); stage0 loads it.
phase_ok() {
  lims=$(lims_of "$1")
  o="$OUT/opt-$(basename "$1").$2"
  exp="${3:-$o.ir}"
  # shellcheck disable=SC2086
  "$S1" ir opt --dump-phase="$2" --verify-phases $lims "$1/input.ir" > "$o.ir" 2> "$o.err" &&
    "$S1" ir fmt "$1/input.ir" > "$o.fmt" &&
    "$S1" ir opt --dump-phase="$2" --verify-phases $lims "$o.fmt" > "$o.fmt.ir" 2>> "$o.err" &&
    cmp -s "$exp" "$o.ir" && cmp -s "$exp" "$o.fmt.ir" &&
    { [ "$STAVE_GOLDEN" != off ] || "$S0" ir check "$o.ir" 2>> "$o.err"; }
}
phase_fail() {
  echo "OPT $2 DIFF $(basename "$1") ($(diff "$3" "$OUT/opt-$(basename "$1").$2.ir" 2>&1 | head -3 | tr '\n' ' ')$(head -c 200 "$OUT/opt-$(basename "$1").$2.err"))"
}
xcases=0
xsame=0
ccases=0
csame=0
cver=0
for c in "$ROOT"/tests/opt/*/; do
  if [ -f "$c/inline.ir" ]; then
    xcases=$((xcases + 1))
    if phase_ok "$c" inline "$c/inline.ir"; then xsame=$((xsame + 1)); else phase_fail "$c" inline "$c/inline.ir"; fail=1; fi
  fi
  [ -f "$c/passes" ] && continue
  ccases=$((ccases + 1))
  want=""
  if [ -f "$c/clean.ir" ]; then want="$c/clean.ir"; elif [ -f "$c/output.ir" ]; then want="$c/output.ir"; fi
  if phase_ok "$c" clean "$want"; then
    if [ -n "$want" ]; then csame=$((csame + 1)); else cver=$((cver + 1)); fi
  else
    phase_fail "$c" clean "${want:-/dev/null}"
    fail=1
  fi
done
if [ "$STAVE_GOLDEN" = off ]; then
  echo "stage1-ir-gate: opt modules after X $xsame / $xcases equal, verified, loaded by stage0"
  echo "stage1-ir-gate: opt modules after C* $csame / $((ccases - cver)) equal, $cver of $ccases without an expected text verified, all loaded by stage0"
else
  echo "stage1-ir-gate: opt modules after X $xsame / $xcases equal, verified"
  echo "stage1-ir-gate: opt modules after C* $csame / $((ccases - cver)) equal, $cver of $ccases without an expected text verified"
fi

# plain_ok CASE: the plain output (every pass, rule P1), verified by stage1, on the input and on its
# fmt text, equals output.ir (none: the two runs agree); stage0 loads it.
plain_ok() {
  lims=$(lims_of "$1")
  o="$OUT/opt-$(basename "$1").plain"
  exp="$o.ir"
  [ -f "$1/output.ir" ] && exp="$1/output.ir"
  # shellcheck disable=SC2086
  "$S1" ir opt $lims "$1/input.ir" > "$o.ir" 2> "$o.err" &&
    "$S1" ir fmt "$1/input.ir" > "$o.fmt" &&
    "$S1" ir opt $lims "$o.fmt" > "$o.fmt.ir" 2>> "$o.err" &&
    cmp -s "$exp" "$o.ir" && cmp -s "$exp" "$o.fmt.ir" &&
    { [ "$STAVE_GOLDEN" != off ] || "$S0" ir check "$o.ir" 2>> "$o.err"; }
}
pcases=0
psame=0
pnone=0
for c in "$ROOT"/tests/opt/*/; do
  [ -f "$c/passes" ] && continue
  pcases=$((pcases + 1))
  if plain_ok "$c"; then
    if [ -f "$c/output.ir" ]; then psame=$((psame + 1)); else pnone=$((pnone + 1)); fi
  else
    o="$OUT/opt-$(basename "$c").plain"
    echo "OPT plain DIFF $(basename "$c") ($(diff "$c/output.ir" "$o.ir" 2>&1 | head -3 | tr '\n' ' ')$(head -c 200 "$o.err"))"
    fail=1
  fi
done
if [ "$STAVE_GOLDEN" = off ]; then
  echo "stage1-ir-gate: opt plain outputs $psame / $((pcases - pnone)) equal output.ir, $pnone of $pcases without one verified, all loaded by stage0"
else
  echo "stage1-ir-gate: opt plain outputs $psame / $((pcases - pnone)) equal output.ir, $pnone of $pcases without one verified"
fi

# The command line of `stage1 ir opt` (cli-stage1.md): each case `EXIT|MESSAGE|ARGS` exits EXIT
# with MESSAGE in its stderr (none: empty stderr, a dump on stdout). @IN@ is a `release checked`
# case input, @OPT@ a `release opt` text, @DIR@ holds that input relabelled `debug checked` and
# `release lowered`, a text that does not load, and no file `none.ir`.
CLI="$OUT/cli"
mkdir -p "$CLI"
cin="$ROOT/tests/opt/10.1/input.ir"
sed '1s/ release checked$/ debug checked/' "$cin" > "$CLI/debug.ir"
sed '1s/ release checked$/ release lowered/' "$cin" > "$CLI/lowered.ir"
printf 'stave.ir 4 "x86_64-linux-v2" release checked\nfn @0\n' > "$CLI/bad.ir"
rm -f "$CLI/none.ir"
clicases=0
cliok=0
while IFS='|' read -r want msg args; do
  clicases=$((clicases + 1))
  args=$(echo "$args" | sed "s|@IN@|$cin|g; s|@OPT@|$ROOT/tests/opt/10.1/inline.ir|g; s|@DIR@|$CLI|g")
  got=0
  # shellcheck disable=SC2086
  "$S1" ir opt $args > "$CLI/out" 2> "$CLI/err" < /dev/null || got=$?
  if [ "$got" = "$want" ] && { if [ -n "$msg" ]; then grep -qF -- "$msg" "$CLI/err"; else [ ! -s "$CLI/err" ] && [ -s "$CLI/out" ]; fi; }; then
    cliok=$((cliok + 1))
  else
    echo "OPT CLI DIFF \`ir opt $args\`: exit $got, want $want with \`$msg\` ($(head -c 200 "$CLI/err" | tr '\n' ' '))"
    fail=1
  fi
done <<'EOF'
2|bad --limit `rounds=0`|--limit rounds=0 @IN@
2|bad --limit `call_saved=4`|--limit call_saved=4 @IN@
0||--limit call_saved=3 --limit rounds=1 --limit threshold=0 --dump=inline @IN@
0||--limit cap=18446744073709551615 --limit slot_callee=0 --limit slot_caller=0 --dump=inline @IN@
2|bad --limit `threshold=-1`|--limit threshold=-1 @IN@
2|bad --limit `threshold=+1`|--limit threshold=+1 @IN@
2|bad --limit `cap=18446744073709551616`|--limit cap=18446744073709551616 @IN@
2|bad --limit `depth=3`|--limit depth=3 @IN@
2|bad --limit `THRESHOLD=3`|--limit THRESHOLD=3 @IN@
2|bad --limit `cap`|--limit cap @IN@
2|unknown or repeated flag `--limit`|--limit @IN@
2|--dump and --dump-phase exclude each other|--dump=inline --dump-phase=clean @IN@
2|unknown or repeated flag `--dump-phase=inline`|--dump-phase=clean --dump-phase=inline @IN@
2|--passes=base runs no decision|--passes=base --dump=inline @IN@
2|--passes=base runs no decision|--passes=base --dump-phase=clean @IN@
2|unknown or repeated flag `--passes=full`|--passes=base --passes=full @IN@
2|unknown or repeated flag `--passes=none`|--passes=none @IN@
2|unknown or repeated flag `--verify`|--verify @IN@
2|stave: usage: stave ir opt|--verify-phases
2|unknown or repeated flag `|@IN@ @IN@
2|cannot read|@DIR@/none.ir
1|error: ir opt reads a `release checked` module|@DIR@/debug.ir
1|error: ir opt reads a `release checked` module|@DIR@/lowered.ir
1|error: ir opt reads a `release checked` module|--passes=base @OPT@
1|bad.ir:|@DIR@/bad.ir
EOF
echo "stage1-ir-gate: opt command line $cliok / $clicases cases exit and report as cli.md says"

LIST="$OUT/roots.txt"
corpus_roots "$OUT" > "$OUT/roots-all.txt"
awk -v k="$K" -v n="$N" -v heavy="$ROOT/compiler" -v hw=250 '
  { root[NR] = $0; if ($0 == heavy) h = NR }
  END {
    for (i = 1; i <= n; i++) load[i] = 0
    if (h == "") h = 0
    for (j = 0; j <= NR; j++) {
      r = j
      if (j == 0) r = h
      if (r == 0 || (j > 0 && r == h)) continue
      b = 1
      for (i = 2; i <= n; i++) if (load[i] < load[b]) b = i
      load[b] += (r == h) ? hw : 1
      if (b == k) print r, root[r]
    }
  }' "$OUT/roots-all.txt" > "$LIST"

# the later stages find their inputs below w/: nothing of an earlier run may be left there
rm -rf "$OUT/w"
start=$(date +%s)
xargs -P "${STAVE_JOBS:-$(nproc)}" -L 1 sh "$0" --one < "$LIST" > "$OUT/result.txt"
end=$(date +%s)
runs=$(wc -l < "$LIST")
for t in x86_64-linux aarch64-linux; do
  for m in debug release; do
    for lv in lir ir opt; do
      n=$(awk -v t="$t" -v m="$m" -v l="$lv" '$1 != "EMPTY" && $2 == t && $3 == m && $4 == l' "$OUT/result.txt" | wc -l)
      [ "$n" -gt 0 ] || continue
      s=$(awk -v t="$t" -v m="$m" -v l="$lv" '$1 == "SAME" && $2 == t && $3 == m && $4 == l' "$OUT/result.txt" | wc -l)
      echo "stage1-ir-gate: $t $m $lv: $s / $n texts equal"
    done
  done
done
total=$(grep -vc '^EMPTY\|^ICE' "$OUT/result.txt" || true)
empty=$(grep -c '^EMPTY' "$OUT/result.txt" || true)
ices=$(grep -c '^ICE' "$OUT/result.txt" || true)
same=$(grep -c '^SAME' "$OUT/result.txt" || true)
bytes=$(awk '$1 == "SAME" { s += $5 } END { print s + 0 }' "$OUT/result.txt")
if [ "$STAVE_GOLDEN" = off ]; then
  echo "stage1-ir-gate: round trip $same / $total texts equal ($bytes bytes) from $runs roots (shard $SHARD), $((end - start)) s; $empty empty files stage0 wrote (no text); $ices stage0 runs ended in a compiler bug"
else
  echo "stage1-ir-gate: round trip $same / $total texts idempotent ($bytes bytes) from $runs roots (shard $SHARD), $((end - start)) s; $empty empty files stage1 wrote (no text); $ices stage1 runs ended in a compiler bug"
fi
if grep -v '^SAME\|^EMPTY' "$OUT/result.txt"; then fail=1; fi
if [ "$STAVE_GOLDEN" != off ]; then
  golden_manifest_init "$OUT/roundtrip.tmp"
  LC_ALL=C awk -v root="$ROOT/" -v out="$OUT/w/" '
    NR == FNR {
      r = $1
      sub(/^[^ ]+ /, "", $0)
      if (index($0, root) == 1) $0 = substr($0, length(root) + 1)
      name[r] = $0
      next
    }
    $1 == "SAME" {
      f = $6
      rel = f
      if (index(rel, out) == 1) rel = substr(rel, length(out) + 1)
      slash = index(rel, "/")
      r = substr(rel, 1, slash - 1)
      rest = substr(rel, slash + 1)
      print name[r] "/" rest "\t" f
    }
  ' "$LIST" "$OUT/result.txt" | LC_ALL=C sort > "$OUT/roundtrip.list"
  while IFS='	' read -r key file; do
    [ -n "$key" ] || continue
    golden_manifest_add "$OUT/roundtrip.tmp" "$key" "$file" || fail=1
  done < "$OUT/roundtrip.list"
  # The key set (ROOT/TARGET-MODE/DUMP) is one golden for all shards, a line per root: a text that
  # turns EMPTY or is no longer written drops its key. A shard checks the lines of its own roots,
  # so adding a root moves no line between files.
  awk -v root="$ROOT/" '{ if (index($0, root) == 1) $0 = substr($0, length(root) + 1); print $0 "/" }' \
    "$OUT/roots-all.txt" > "$OUT/keys-all.txt"
  cut -d' ' -f2- "$LIST" | awk -v root="$ROOT/" '{ if (index($0, root) == 1) $0 = substr($0, length(root) + 1); print $0 "/" }' \
    > "$OUT/keys-part.txt"
  golden_manifest_finish ir "$RT_MANIFEST" "$OUT/roundtrip.tmp" roundtrip.keys 2 "$OUT/keys-part.txt" "$OUT/keys-all.txt" || fail=1
fi

# Lowered -> checked (`stage1 ir elide`): on every non-empty `lir.txt` of the round trip that has
# stage0's `ir.txt` dump beside it, `stage1 ir elide` exits 0 and equals `ir.txt` byte for byte.
find "$OUT/w" -name 'lir.txt' -size +0 | LC_ALL=C sort > "$OUT/elide-inputs.txt"
elide_t0=$(date +%s)
xargs -P "${STAVE_JOBS:-$(nproc)}" -I '{}' sh -c '
  d="$(dirname "$2")"
  ir="$d/ir.txt"
  [ -s "$ir" ] || exit 0
  tm=$(basename "$d")
  t="${tm%-*}"
  m="${tm##*-}"
  if "$1" ir elide "$2" > "$d/s1.checked" 2> "$d/s1.checked.err"; then
    if cmp -s "$ir" "$d/s1.checked"; then
      echo "SAME $t $m $(wc -c < "$ir") $2"
    else
      echo "DIFF $t $m $2 (first: $(cmp "$ir" "$d/s1.checked" 2>&1 | head -1))"
    fi
  else
    echo "FAIL $t $m $2 ($(head -c 300 "$d/s1.checked.err" | tr "\n" " "))"
  fi
  rm -f "$d/s1.checked"' sh "$S1" '{}' < "$OUT/elide-inputs.txt" > "$OUT/elide.txt"
elide_t1=$(date +%s)
for t in x86_64-linux aarch64-linux; do
  for m in debug release; do
    n=$(awk -v t="$t" -v m="$m" '$2 == t && $3 == m' "$OUT/elide.txt" | wc -l)
    [ "$n" -gt 0 ] || continue
    s=$(awk -v t="$t" -v m="$m" '$1 == "SAME" && $2 == t && $3 == m' "$OUT/elide.txt" | wc -l)
    if [ "$STAVE_GOLDEN" = off ]; then
      echo "stage1-ir-gate: lowered -> checked $t $m: $s / $n texts equal stage0's ir dump"
    else
      echo "stage1-ir-gate: lowered -> checked $t $m: $s / $n texts equal stage1's ir dump"
    fi
  done
done
etotal=$(wc -l < "$OUT/elide.txt")
esame=$(grep -c '^SAME' "$OUT/elide.txt" || true)
ebytes=$(awk '$1 == "SAME" { s += $4 } END { print s + 0 }' "$OUT/elide.txt")
echo "stage1-ir-gate: lowered -> checked $esame / $etotal texts equal ($ebytes bytes), $((elide_t1 - elide_t0)) s"
if grep -v '^SAME' "$OUT/elide.txt"; then fail=1; fi

# Base passes (opt-passes.md section 9 "Base"): `stage1 ir opt --passes=base` on every `release`
# `ir` text of the round trip that has stage0's `opt` dump beside it equals that dump byte for
# byte; on every tests/opt case with a `passes` file it equals the case's `output.ir`.
find "$OUT/w" -path '*-release/ir.txt' -size +0 | LC_ALL=C sort > "$OUT/base-inputs.txt"
if [ "$STAVE_GOLDEN" = off ]; then
  xargs -P "${STAVE_JOBS:-$(nproc)}" -I '{}' sh -c '
    o="$(dirname "$2")/opt.txt"
    [ -s "$o" ] || exit 0
    t=$(basename "$(dirname "$2")" | sed "s/-release\$//")
    if "$1" ir opt --passes=base "$2" > "$2.base" 2> "$2.base.err"; then
      if cmp -s "$o" "$2.base"; then echo "SAME $t $(wc -c < "$2") $2"; else echo "DIFF $t $2 (first: $(cmp "$o" "$2.base" 2>&1 | head -1))"; fi
    else
      echo "FAIL $t $2 ($(head -c 300 "$2.base.err"))"
    fi' sh "$S1" '{}' < "$OUT/base-inputs.txt" > "$OUT/base.txt"
else
  xargs -P "${STAVE_JOBS:-$(nproc)}" -I '{}' sh -c '
    t=$(basename "$(dirname "$2")" | sed "s/-release\$//")
    if "$1" ir opt --passes=base "$2" > "$2.base" 2> "$2.base.err"; then
      echo "SAME $t $(wc -c < "$2") $2"
    else
      echo "FAIL $t $2 ($(head -c 300 "$2.base.err"))"
    fi' sh "$S1" '{}' < "$OUT/base-inputs.txt" > "$OUT/base.txt"
fi
bcases=0
bsame=0
for c in "$ROOT"/tests/opt/*/; do
  [ -f "$c/passes" ] || continue
  bcases=$((bcases + 1))
  o="$OUT/base-$(basename "$c").ir"
  if grep -qx base "$c/passes" && "$S1" ir opt --passes=base "$c/input.ir" > "$o" 2>&1 && cmp -s "$c/output.ir" "$o"; then
    bsame=$((bsame + 1))
  else
    echo "BASE DIFF $(basename "$c") ($(diff "$c/output.ir" "$o" 2>&1 | head -3 | tr '\n' ' '))"
    fail=1
  fi
done
for t in x86_64-linux aarch64-linux; do
  n=$(awk -v t="$t" '$2 == t' "$OUT/base.txt" | wc -l)
  s=$(awk -v t="$t" '$1 == "SAME" && $2 == t' "$OUT/base.txt" | wc -l)
  if [ "$STAVE_GOLDEN" = off ]; then
    echo "stage1-ir-gate: base passes $t: $s / $n release texts equal stage0's opt dump"
  else
    echo "stage1-ir-gate: base passes $t: $s / $n release texts verified"
  fi
done
echo "stage1-ir-gate: base passes cases $bsame / $bcases equal output.ir"
if grep -v '^SAME' "$OUT/base.txt"; then fail=1; fi
bbig=$(awk '$1 == "SAME" { print $3, $4 }' "$OUT/base.txt" | LC_ALL=C sort -n | tail -1 | cut -d' ' -f2)
if [ -n "$bbig" ]; then
  if [ "$STAVE_GOLDEN" = off ]; then
    t0=$(date +%s%N)
    "$S0" ir opt "$bbig" > "$OUT/bbig.s0" 2>/dev/null || true
    t1=$(date +%s%N)
    "$S1" ir opt --passes=base "$bbig" > "$OUT/bbig.s1"
    t2=$(date +%s%N)
    echo "stage1-ir-gate: base passes on the largest release text $(wc -c < "$bbig") bytes ($bbig): stage0 ir opt $(( (t1 - t0) / 1000000 )) ms, stage1 ir opt --passes=base $(( (t2 - t1) / 1000000 )) ms"
  else
    t1=$(date +%s%N)
    "$S1" ir opt --passes=base "$bbig" > "$OUT/bbig.s1"
    t2=$(date +%s%N)
    echo "stage1-ir-gate: base passes on the largest release text $(wc -c < "$bbig") bytes ($bbig): stage1 ir opt --passes=base $(( (t2 - t1) / 1000000 )) ms"
  fi
fi

# Pipeline on the corpus (opt-passes.md section 9 "Gates"): on every `release` `checked` text of
# the round trip, under the table's limits and under a second set that inlines more and over
# several rounds, `stage1 ir opt --dump-phase=clean --verify-phases` (it stops after C*) and plain
# `stage1 ir opt` (the output) exit 0 and their modules load in stage0 (`stave ir check`).
for set in table "rounds=3 threshold=100 cap=20000"; do
  lims=""
  if [ "$set" != table ]; then for l in $set; do lims="$lims --limit $l"; done; fi
  for module in "after C*" output; do
    flags="$lims"
    if [ "$STAVE_GOLDEN" = off ]; then
      checked="exit 0, loaded by stage0"
      if [ "$module" != output ]; then
        flags="--dump-phase=clean --verify-phases$lims"
        checked="exit 0, verified at every phase, loaded by stage0"
      fi
    else
      checked="exit 0"
      if [ "$module" != output ]; then
        flags="--dump-phase=clean --verify-phases$lims"
        checked="exit 0, verified at every phase"
      fi
    fi
    start=$(date +%s)
    xargs -P "${STAVE_JOBS:-$(nproc)}" -I '{}' sh -c '
      o="$2.pipe"
      # shellcheck disable=SC2086
      if "$1" ir opt $4 "$2" > "$o" 2> "$o.err" && { [ "$5" != off ] || "$3" ir check "$o" 2>> "$o.err"; }; then
        echo "OK $2"
      else
        echo "FAIL $2 (ir opt $4: $(head -c 300 "$o.err" | tr "\n" " "))"
      fi
      rm -f "$o"' sh "$S1" '{}' "$S0" "$flags" "$STAVE_GOLDEN" < "$OUT/base-inputs.txt" > "$OUT/pipe.txt"
    end=$(date +%s)
    echo "stage1-ir-gate: opt pipeline ($set limits) on the corpus, module $module: $(grep -c '^OK' "$OUT/pipe.txt" || true) / $(wc -l < "$OUT/base-inputs.txt") release texts $checked, $((end - start)) s"
    if grep -v '^OK' "$OUT/pipe.txt"; then fail=1; fi
  done
done

# the largest text: stage1 read + print against stage0's
big=$(awk '$1 == "SAME" { print $5, $6 }' "$OUT/result.txt" | LC_ALL=C sort -n | tail -1 | cut -d' ' -f2)
if [ -n "$big" ]; then
  if [ "$STAVE_GOLDEN" = off ]; then
    t0=$(date +%s%N)
    "$S0" ir fmt "$big" > "$OUT/big.s0" 2>/dev/null || true
    t1=$(date +%s%N)
    "$S1" ir fmt "$big" > "$OUT/big.s1"
    t2=$(date +%s%N)
    echo "stage1-ir-gate: largest text $(wc -c < "$big") bytes ($big): stage0 ir fmt $(( (t1 - t0) / 1000000 )) ms, stage1 ir fmt $(( (t2 - t1) / 1000000 )) ms"
  else
    t1=$(date +%s%N)
    "$S1" ir fmt "$big" > "$OUT/big.s1"
    t2=$(date +%s%N)
    echo "stage1-ir-gate: largest text $(wc -c < "$big") bytes ($big): stage1 ir fmt $(( (t2 - t1) / 1000000 )) ms"
  fi
fi

# mutants
MDIR="$OUT/mutants"
mkdir -p "$MDIR"
# Each input is named `ROOT:TARGET-MODE/LEVEL`, ROOT relative to the checkout: the name is what irmut
# derives a text's mutants from, and the path (it holds the root's number in the list) is not stable.
awk -v out="$OUT/w/" -v top="$ROOT/" '
  FILENAME == ARGV[1] { r = $2; if (index(r, top) == 1) r = substr(r, length(top) + 1); root[$1] = r; next }
  $1 == "SAME" && $5 <= 131072 {
    rest = substr($6, length(out) + 1)
    i = index(rest, "/")
    lv = substr(rest, i + 1)
    sub(/\.txt$/, "", lv)
    printf "%s:%s\t%s\n", root[substr(rest, 1, i - 1)], lv, $6
  }' "$LIST" "$OUT/result.txt" | LC_ALL=C sort > "$OUT/mutant-inputs.txt"
M1="$OUT/mutants-s1"
rm -rf "$M1"
if [ "$STAVE_GOLDEN" = off ]; then
  STAVE_IR_MUTANTS_LIST="$OUT/mutant-inputs.txt" STAVE_IR_MUTANTS_OUT="$MDIR" STAVE_IR_MUTANTS="$MUTANTS" \
    cargo test -q --locked -p stave-ir --test ir_text_mutants -- --ignored >"$OUT/mutants.log" 2>&1 \
    || { cat "$OUT/mutants.log"; exit 1; }
  "$OUT/irmut" "$OUT/mutant-inputs.txt" "$M1" "$MUTANTS" 2>"$OUT/irmut.log" || { cat "$OUT/irmut.log"; exit 1; }
  sh "$ROOT/tools/ci-step/stage1-irmut.sh" --same "$MDIR" "$M1" "$MUTANTS" || fail=1
else
  "$OUT/irmut" "$OUT/mutant-inputs.txt" "$M1" "$MUTANTS" 2>"$OUT/irmut.log" || { cat "$OUT/irmut.log"; exit 1; }
fi
seq 0 $((MUTANTS - 1)) | xargs -P "${STAVE_JOBS:-$(nproc)}" -I K sh -c '
  if "$1" ir check "$2/K.ir" >/dev/null 2>"$2/K.err"; then v=accept
  elif grep -q ": verify: " "$2/K.err"; then v=verify
  elif grep -q ": error: " "$2/K.err"; then v=error
  else v="crash"; fi
  echo "K $v"' sh "$S1" "$M1" | LC_ALL=C sort > "$MDIR/stage1.txt"
if [ "$STAVE_GOLDEN" = off ]; then
  awk '{ v = $2; if (v == "audit") v = "verify"; if (v == "syntax" || v == "structure") v = "error"; print $1, v }' \
    "$MDIR/verdicts.txt" | LC_ALL=C sort > "$MDIR/stage0.txt"
  agree=$(LC_ALL=C join "$MDIR/stage0.txt" "$MDIR/stage1.txt" | awk '$2 == $3' | wc -l)
  acc0=$(awk '$2 == "accept"' "$MDIR/stage0.txt" | wc -l)
  acc1=$(awk '$2 == "accept"' "$MDIR/stage1.txt" | wc -l)
  echo "stage1-ir-gate: mutants $agree / $MUTANTS verdicts agree (accepted: stage0 $acc0, stage1 $acc1; $(wc -l < "$OUT/mutant-inputs.txt") inputs)"
  if [ "$agree" != "$MUTANTS" ]; then
    LC_ALL=C join "$MDIR/stage0.txt" "$MDIR/stage1.txt" | awk '$2 != $3 { print "MUTANT " $1 ".ir stage0 " $2 " stage1 " $3 }' | head -20
    fail=1
  fi
else
  acc1=$(awk '$2 == "accept"' "$MDIR/stage1.txt" | wc -l)
  crash1=$(awk '$2 == "crash"' "$MDIR/stage1.txt" | wc -l)
  echo "stage1-ir-gate: mutants $MUTANTS verdicts (accepted: stage1 $acc1, crash: $crash1; $(wc -l < "$OUT/mutant-inputs.txt") inputs)"
  if [ "$crash1" != 0 ]; then
    awk '$2 == "crash" { print "MUTANT " $1 ".ir stage1 crash" }' "$MDIR/stage1.txt" | head -20
    fail=1
  else
    # One line per input, `NAME<TAB>V...`, a letter per ordinal in order: a accept, v verify, e error.
    # A mutant's verdict does not depend on the other inputs, so a corpus change moves only its lines.
    awk -F ' ' '
      FILENAME == ARGV[1] { v[$1] = $2; next }
      { k = $1; key = $0; sub(/^[^ ]+ [^ ]+ [^ ]+ /, "", key)
        c = (v[k] == "accept") ? "a" : (v[k] == "verify") ? "v" : "e"
        s[key] = s[key] c }
      END { for (key in s) printf "%s\t%s\n", key, s[key] }' \
      "$MDIR/stage1.txt" "$M1/recipes.txt" | LC_ALL=C sort > "$MDIR/verdicts-by-input.txt"
    golden_text ir "$MUT_FILE" "$MDIR/verdicts-by-input.txt" || fail=1
  fi
fi
if [ "$fail" != 0 ]; then
  echo "stage1-ir-gate: FAILED" >&2
  exit 1
fi
