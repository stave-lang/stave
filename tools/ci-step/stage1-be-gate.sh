#!/bin/sh
# stage1 back-end gates: parts of stage1's back end (`stage1/obj`, `be`, `x64`, run through the
# tool `stage1/betool`) against stage0's output for the same IR text.
#
# Builds stage0 (the debug build `test` leaves, or STAVE_GATE_PROFILE=release) and `betool` with
# it, makes the IR text corpus, then runs the gate of each unit named on the command line (none:
# all). The corpus is the roots of the stage1 IR gate (tools/ci-step/corpus-lib.sh), per target
# in STAVE_BE_TARGETS (default: the targets the named units read) and mode, one job each:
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
# Units: obj objdyn layout plan stack x64enc x64vex x64evex a64enc a64simd x64mod x64fn a64mod a64fn a64run irbuild.
# The corpus is made only when a named unit
# reads it (every unit but those in NO_CORPUS). The units of the code generator share
# tools/ci-step/be-gate/lib.sh (stage0's link input texts, the landed lowerings of
# be-gate/ops-UNIT.txt); `x64fn` compares a fn once every lowering it needs is landed
# (be-gate/x64fn.sh).
#   tools/ci-step/run.sh stage1-be-gate [UNIT...]
# STAVE_BE_CORPUS=keep reuses the corpus an earlier run left (for work on one unit: the texts
# stay valid until their source compiler, std, or a root changes). A gate run leaves it unset.
#   STAVE_BE_CORPUS_SRC=stage0|stage1 (default stage1 when STAVE_GOLDEN != off, else stage0)
#   selects which compiler dumps `$OUT/w` (`stage1` builds `$STAGE1` first when needed;
#   `$OUT/corpus.src` and `$OUT/corpus.targets` record the source and the targets, so `keep`
#   never mixes corpora or runs a unit without its target's texts).
#   STAVE_GOLDEN=off|write|check|measure  check (default) compares the encoder reports against
#     tests/golden/be/ and hashes the other units' outputs into the manifest dir (be/UNIT.sha,
#     golden-lib.sh); off compares against stage0; write/measure record/measure them.
#   STAVE_STAGE1_BIN=PATH                 pre-built stage1 binary (skips cargo/stage0 build
#     when STAVE_GOLDEN is non-off; builds $BETOOL and supplies $STAGE1).
#   STAVE_BETOOL_BIN=PATH                 with STAVE_STAGE1_BIN: absolute path of a betool that
#     compiler built, used instead of building one.
# Internal: stage1-be-gate.sh --one N TARGET MODE ROOT makes one text of root N (run in parallel
# by xargs).
set -eu
CALLER="$PWD"
cd "$(dirname "$0")/../.."
ROOT="$PWD"
STAVE_GOLDEN="${STAVE_GOLDEN:-check}"
. "$ROOT/tools/ci-step/golden-lib.sh"
OUT="$ROOT/target/stage1-be-gate"
PROFILE="${STAVE_GATE_PROFILE:-debug}"
S0="$ROOT/target/$PROFILE/stave"
STAGE1="$OUT/stage1"
if [ "$STAVE_GOLDEN" != off ] && [ -n "${STAVE_STAGE1_BIN:-}" ]; then
  case "$STAVE_STAGE1_BIN" in /*) STAGE1="$STAVE_STAGE1_BIN" ;; *) STAGE1="$CALLER/$STAVE_STAGE1_BIN" ;; esac
  if [ ! -x "$STAGE1" ]; then
    echo "stage1-be-gate: STAVE_STAGE1_BIN is not executable: $STAVE_STAGE1_BIN" >&2
    exit 2
  fi
  export STAVE_STAGE1_BIN="$STAGE1"
fi
BETOOL="$OUT/betool"
UNITS="obj objdyn layout plan stack x64enc x64vex x64evex a64enc a64simd x64mod x64fn a64mod a64fn a64run irbuild"
# units whose gate reads no text of this corpus (`stack` makes texts of its own)
NO_CORPUS="x64enc x64vex x64evex a64enc a64simd stack objdyn"
if [ -n "${STAVE_BE_CORPUS_SRC:-}" ]; then
  CORPUS_SRC="$STAVE_BE_CORPUS_SRC"
elif [ "$STAVE_GOLDEN" != off ]; then
  CORPUS_SRC="stage1"
else
  CORPUS_SRC="stage0"
fi
case "$CORPUS_SRC" in
  stage0 | stage1) ;;
  *)
    echo "stage1-be-gate: unknown STAVE_BE_CORPUS_SRC \`$CORPUS_SRC\` (expected: stage0 or stage1)" >&2
    exit 2
    ;;
esac
export STAVE_BE_CORPUS_SRC="$CORPUS_SRC"
export STAVE_STD_DIR="$ROOT"
. "$ROOT/tools/ci-step/corpus-lib.sh"

if [ "${1:-}" = "--one" ]; then
  d="$OUT/w/$2/$3-$4"
  root="$5"
  if [ "$CORPUS_SRC" = stage1 ]; then
    corpus_bin="$STAGE1"
  else
    corpus_bin="$S0"
  fi
  mkdir -p "$d"
  if [ "$4" = debug ]; then
    rm -f "$d/ir.txt"
    corpus_dump_as "$CORPUS_SRC" "$corpus_bin" "$root" "$d" "$3" debug --dump=ir
  else
    rm -f "$d/opt.txt"
    corpus_dump_as "$CORPUS_SRC" "$corpus_bin" "$root" "$d" "$3" release --release --dump=opt
  fi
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
if [ -n "${STAVE_BE_TARGETS:-}" ]; then
  TARGETS="$STAVE_BE_TARGETS"
else
  be_x86=0
  be_a64=0
  for u in $run_units; do
    case "$u" in
      obj | layout | stack) be_x86=1; be_a64=1 ;;
      plan | x64fn | x64mod | irbuild) be_x86=1 ;;
      a64mod | a64fn | a64run) be_a64=1 ;;
      objdyn | x64enc | x64vex | x64evex | a64enc | a64simd) ;;
      *)
        echo "stage1-be-gate: unit \`$u\` names no targets it reads" >&2
        exit 2
        ;;
    esac
  done
  TARGETS=""
  if [ "$be_x86" = 1 ]; then TARGETS="x86_64-linux"; fi
  if [ "$be_a64" = 1 ]; then TARGETS="${TARGETS:+$TARGETS }aarch64-linux"; fi
fi

mkdir -p "$OUT"
be_stage1_built=0
if [ "$STAVE_GOLDEN" != off ] && [ -n "${STAVE_STAGE1_BIN:-}" ]; then
  if [ -x "${STAVE_BETOOL_BIN:-}" ]; then cp "$STAVE_BETOOL_BIN" "$BETOOL"
  else "$STAGE1" build "$ROOT/compiler/betool" -o "$BETOOL" >"$OUT/build.log" 2>&1 || { cat "$OUT/build.log"; exit 1; }; fi
  be_stage1_built=1
elif [ "$STAVE_GOLDEN" != off ] && [ ! -d "$ROOT/crates/stave-cli" ]; then
  seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
  PATH="/bin:/usr/bin" STAVE_STD_DIR="$ROOT" timeout 1800 "$seed" build "$ROOT/compiler" -o "$STAGE1" >"$OUT/stage1-build.log" 2>&1 || { cat "$OUT/stage1-build.log"; exit 1; }
  be_stage1_built=1
  "$STAGE1" build "$ROOT/compiler/betool" -o "$BETOOL" >"$OUT/build.log" 2>&1 || { cat "$OUT/build.log"; exit 1; }
else
  if [ "$PROFILE" = release ]; then cargo build -q --locked --release -p stave-cli; else cargo build -q --locked -p stave-cli; fi
  "$S0" build "$ROOT/compiler/betool" -o "$BETOOL" >"$OUT/build.log" 2>&1 || { cat "$OUT/build.log"; exit 1; }
fi

fail=0
# be_stage1: builds `compiler` with stage0 as $STAGE1, once per run (units `irbuild` and `stack`, and
# corpus generation when STAVE_BE_CORPUS_SRC=stage1).
be_stage1() {
  if [ "$be_stage1_built" = 1 ]; then return 0; fi
  if [ "$STAVE_GOLDEN" != off ] && [ -n "${STAVE_STAGE1_BIN:-}" ]; then
    be_stage1_built=1
    return 0
  fi
  "$S0" build "$ROOT/compiler" -o "$STAGE1" > "$OUT/stage1-build.log" 2>&1 || {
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
  corpus_roots "$OUT" | grep -v -E '/tests/conformance/gpu(/|$)' | awk '{ print NR, $0 }' > "$LIST"
  start=$(date +%s)
  if [ "${STAVE_BE_CORPUS:-}" = keep ] && [ -d "$OUT/w" ] && [ -f "$OUT/result.txt" ]; then
    kept_src=missing
    if [ -f "$OUT/corpus.src" ]; then
      kept_src=$(cat "$OUT/corpus.src")
    fi
    if [ "$kept_src" != "$CORPUS_SRC" ]; then
      echo "stage1-be-gate: kept corpus in $OUT/w is from \`$kept_src\`, cannot reuse for STAVE_BE_CORPUS_SRC=\`$CORPUS_SRC\`" >&2
      exit 2
    fi
    kept_targets=""
    if [ -f "$OUT/corpus.targets" ]; then
      kept_targets=$(cat "$OUT/corpus.targets")
    fi
    for t in $TARGETS; do
      case " $kept_targets " in
        *" $t "*) ;;
        *)
          echo "stage1-be-gate: kept corpus in $OUT/w has no texts for $t (its targets: ${kept_targets:-none recorded})" >&2
          exit 2
          ;;
      esac
    done
    echo "stage1-be-gate: corpus of an earlier run kept (source: $CORPUS_SRC)"
  else
    if [ "$CORPUS_SRC" = stage1 ]; then
      be_stage1
    fi
    # the units find their inputs below w/: nothing of an earlier run may be left there
    rm -rf "$OUT/w" "$OUT/corpus.src" "$OUT/corpus.targets"
    awk -v ts="$TARGETS" '{ n = split(ts, t, " "); for (i = 1; i <= n; i++) {
      print $1, t[i], "debug", $2; print $1, t[i], "release", $2 } }' "$LIST" > "$OUT/jobs.txt"
    # the stage1 package's jobs run for minutes: started first, the other roots run beside them
    { awk -v heavy="$ROOT/compiler" '$4 == heavy' "$OUT/jobs.txt"; awk -v heavy="$ROOT/compiler" '$4 != heavy' "$OUT/jobs.txt"; } |
      xargs -P "${STAVE_JOBS:-$(nproc)}" -L 1 sh "$0" --one > "$OUT/result.txt"
    printf '%s\n' "$CORPUS_SRC" > "$OUT/corpus.src"
    printf '%s\n' "$TARGETS" > "$OUT/corpus.targets"
  fi
  end=$(date +%s)
  ices=$(grep -c '^ICE' "$OUT/result.txt" || true)
  for t in $TARGETS; do
    echo "stage1-be-gate: $t: $(corpus_texts "$t" debug ir | wc -l) ir texts (debug), $(corpus_texts "$t" release opt | wc -l) opt texts (release)"
  done
  echo "stage1-be-gate: corpus from $(wc -l < "$LIST") roots, $((end - start)) s; $ices $CORPUS_SRC runs ended in a compiler bug"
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
