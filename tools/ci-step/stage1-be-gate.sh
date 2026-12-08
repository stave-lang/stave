#!/bin/sh
# stage1 back-end gates: parts of stage1's back end (`stage1/obj`, `be`, `x64`, run through the
# tool `stage1/betool`) against stage0's output for the same IR text.
#
# Builds stage0 (the debug build `test` leaves, or STAVE_GATE_PROFILE=release) and `betool` with
# it, makes the IR text corpus, then runs the gate of each unit named on the command line (none:
# all). The corpus is the roots of the stage1 IR gate (tools/ci-step/corpus-lib.sh), per target
# in STAVE_BE_TARGETS (default `x86_64-linux aarch64-linux`) and mode:
#   $OUT/w/N/TARGET-debug/ir.txt        `check --dump=ir`
#   $OUT/w/N/TARGET-release/opt.txt     `check --release --dump=opt`
# with OUT = target/stage1-be-gate and N the number of the root in the list. A root with error
# diagnostics writes no text; an empty file is no text (stage0 writes one for a program whose
# lowering it does not implement). A stage0 run may exit 0, 1, or 2; any other status is a compiler
# bug and fails the gate.
#
# A unit's gate is the file tools/ci-step/be-gate/UNIT.sh, sourced by this script after the corpus
# exists; it is the only file a unit adds here. It runs in this shell with these set: ROOT, OUT,
# S0 (stage0's `stave`), BETOOL (the built tool), TARGETS, `fail` (set it to 1 to fail the gate).
# `corpus_texts TARGET MODE LEVEL` lists the corpus texts (`MODE` debug|release, `LEVEL` ir|opt),
# the non-empty ones, sorted. It prints one line `stage1-be-gate: UNIT: N compared, M equal` (or
# the unit's own counts) and prints each difference. `be_stage1` builds the stage1 binary as
# $STAGE1 (once per run).
#
# Units: obj layout plan stack x64enc x64vex x64evex x64mod x64fn irbuild. The corpus is made only when a named unit
# reads it (every unit but those in NO_CORPUS). The units of the code generator share
# tools/ci-step/be-gate/lib.sh (stage0's link input texts, the landed lowerings of
# be-gate/ops-UNIT.txt); `x64fn` compares a fn once every lowering it needs is landed
# (be-gate/x64fn.sh).
#   tools/ci-step/run.sh stage1-be-gate [UNIT...]
# STAVE_BE_CORPUS=keep reuses the corpus an earlier run left (for work on one unit: the texts
# are stage0's, so they stay valid until stage0, std, or a root changes). A gate run leaves it unset.
# Internal: stage1-be-gate.sh --one N ROOT makes the texts of one root (run in parallel by xargs).
set -eu
cd "$(dirname "$0")/../.."
ROOT="$PWD"
OUT="$ROOT/target/stage1-be-gate"
PROFILE="${STAVE_GATE_PROFILE:-debug}"
S0="$ROOT/target/$PROFILE/stave"
BETOOL="$OUT/betool"
TARGETS="${STAVE_BE_TARGETS:-x86_64-linux aarch64-linux}"
UNITS="obj layout plan stack x64enc x64vex x64evex x64mod x64fn irbuild"
# units whose gate reads no text of this corpus (`stack` makes texts of its own)
NO_CORPUS="x64enc x64vex x64evex stack"
export STAVE_STD_DIR="$ROOT"
. "$ROOT/tools/ci-step/corpus-lib.sh"

if [ "${1:-}" = "--one" ]; then
  d="$OUT/w/$2"
  root="$3"
  for t in $TARGETS; do
    mkdir -p "$d/$t-debug" "$d/$t-release"
    rm -f "$d/$t-debug/ir.txt" "$d/$t-release/opt.txt"
    corpus_dump "$S0" "$root" "$d/$t-debug" "$t" debug --dump=ir
    corpus_dump "$S0" "$root" "$d/$t-release" "$t" release --release --dump=opt
  done
  exit 0
fi

run_units="${*:-$UNITS}"
for u in $run_units; do
  case " $UNITS " in
    *" $u "*) ;;
    *)
      echo "stage1-be-gate: unknown unit \`$u\` (units: $UNITS)" >&2
      exit 2
      ;;
  esac
done

if [ "$PROFILE" = release ]; then cargo build -q --locked --release -p stave-cli; else cargo build -q --locked -p stave-cli; fi
mkdir -p "$OUT"
"$S0" build "$ROOT/stage1/betool" -o "$BETOOL" >"$OUT/build.log" 2>&1 || { cat "$OUT/build.log"; exit 1; }

fail=0
# be_stage1: builds `stage1` with stage0 as $STAGE1, once per run (units `irbuild` and `stack`).
STAGE1="$OUT/stage1"
be_stage1_built=0
be_stage1() {
  if [ "$be_stage1_built" = 1 ]; then return 0; fi
  "$S0" build "$ROOT/stage1" -o "$STAGE1" > "$OUT/stage1-build.log" 2>&1 || {
    cat "$OUT/stage1-build.log"
    exit 1
  }
  be_stage1_built=1
}
# corpus_texts TARGET MODE LEVEL
corpus_texts() {
  find "$OUT/w" -path "*/$1-$2/$3.txt" -size +0 | LC_ALL=C sort
}
need_corpus=0
for u in $run_units; do
  case " $NO_CORPUS " in *" $u "*) ;; *) need_corpus=1 ;; esac
done
if [ "$need_corpus" = 1 ]; then
  LIST="$OUT/roots.txt"
  corpus_roots "$OUT" | awk '{ print NR, $0 }' > "$LIST"
  start=$(date +%s)
  if [ "${STAVE_BE_CORPUS:-}" = keep ] && [ -d "$OUT/w" ] && [ -f "$OUT/result.txt" ]; then
    echo "stage1-be-gate: corpus of an earlier run kept"
  else
    # the units find their inputs below w/: nothing of an earlier run may be left there
    rm -rf "$OUT/w"
    xargs -P "$(nproc)" -L 1 sh "$0" --one < "$LIST" > "$OUT/result.txt"
  fi
  end=$(date +%s)
  ices=$(grep -c '^ICE' "$OUT/result.txt" || true)
  for t in $TARGETS; do
    echo "stage1-be-gate: $t: $(corpus_texts "$t" debug ir | wc -l) ir texts (debug), $(corpus_texts "$t" release opt | wc -l) opt texts (release)"
  done
  echo "stage1-be-gate: corpus from $(wc -l < "$LIST") roots, $((end - start)) s; $ices stage0 runs ended in a compiler bug"
  if [ "$ices" != 0 ]; then
    cat "$OUT/result.txt"
    fail=1
  fi
fi

for u in $run_units; do
  . "$ROOT/tools/ci-step/be-gate/$u.sh"
done

if [ "$fail" != 0 ]; then
  echo "stage1-be-gate: FAILED" >&2
  exit 1
fi
