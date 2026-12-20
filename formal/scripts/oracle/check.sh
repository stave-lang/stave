#!/bin/sh
# Differential check of generated core programs against the compiler.
#
#   check.sh STAVE STD_DIR DIR [JOBS]
#
# Builds every DIR/*.stv in debug and release with STAVE (STAVE_STD_DIR=STD_DIR), runs each
# binary without arguments and compares what it shows with DIR/NAME.expect, the model's result:
# `exit C` (exit code C, empty stderr), or `panic Kind at LINE in FN` (exit 101, stderr
# starting `panic: Kind at NAME.stv:LINE:COL in MODULE.FN`). A program prints nothing, so any
# stdout is a difference too. One line per difference, then a summary.
#
# Exit 1 on any difference, when DIR is missing or holds no program, or when more builds than
# ORACLE_MAX_REJECT (default 0) fail with only the codes in ORACLE_KNOWN_REJECT (default
# E0215 E0218: rejections of programs the core accepts, listed in formal/README.md). Such a
# build is reported as REJECT. Work files go to DIR/.check; those of passing runs are removed.
# ORACLE_RUN_TIMEOUT (seconds, default 10) bounds each run.
set -u
if [ $# -lt 3 ]; then
  echo "usage: check.sh STAVE STD_DIR DIR [JOBS]" >&2
  exit 2
fi
STAVE=$1
STAVE_STD_DIR=$2
export STAVE_STD_DIR
DIR=$3
JOBS=${4:-4}
KNOWN=${ORACLE_KNOWN_REJECT:-E0215 E0218}
MAXREJ=${ORACLE_MAX_REJECT:-0}
TMO=${ORACLE_RUN_TIMEOUT:-10}
if [ ! -d "$DIR" ]; then
  echo "check.sh: no directory $DIR" >&2
  exit 1
fi
OUT=$DIR/.check
rm -rf "$OUT"
mkdir -p "$OUT"

check_one() {
  src=$1
  n=$(basename "$src" .stv)
  if [ ! -s "$DIR/$n.expect" ]; then
    echo "MISMATCH $n debug: no $n.expect"
    echo "MISMATCH $n release: no $n.expect"
    return
  fi
  want=$(cat "$DIR/$n.expect")
  for mode in debug release; do
    flag=""
    [ "$mode" = release ] && flag=--release
    bin=$OUT/$n.$mode
    if ! "$STAVE" build "$src" $flag -o "$bin" > "$bin.build" 2>&1; then
      codes=$(sed -n 's/.*error\[\(E[0-9]*\)\].*/\1/p' "$bin.build" | sort -u | tr '\n' ' ')
      known=yes
      [ -z "$codes" ] && known=no
      for c in $codes; do
        case " $KNOWN " in
          *" $c "*) ;;
          *) known=no ;;
        esac
      done
      if [ "$known" = yes ]; then
        echo "REJECT $n $mode: ${codes% }"
      else
        ice=$(grep -m1 'internal compiler error' "$bin.build" | cut -c1-160)
        echo "MISMATCH $n $mode: build failed: ${codes% }${ice}"
      fi
      continue
    fi
    # The exit code goes through a file: a program may itself exit with timeout's 124.
    rm -f "$bin.rc"
    timeout "$TMO" sh -c '"$1" > "$1.stdout" 2> "$1.stderr"; echo $? > "$1.rc"' sh "$bin"
    site=$(sed -n '1s/^panic: \([A-Za-z]*\) at [^ ]*:\([0-9]*\):[0-9]* in \([^ ]*\).*/\1 \2 \3/p' \
      "$bin.stderr" 2> /dev/null)
    if [ ! -s "$bin.rc" ]; then
      got="timeout"
    else
      rc=$(cat "$bin.rc")
      if [ "$rc" = 101 ] && [ -n "$site" ]; then
        set -- $site
        got="panic $1 at $2 in ${3##*.}"
      else
        got="exit $rc"
        [ -s "$bin.stderr" ] && got="$got, stderr: $(head -1 "$bin.stderr" | cut -c1-120)"
      fi
    fi
    [ -s "$bin.stdout" ] && got="$got, stdout not empty"
    if [ "$got" = "$want" ]; then
      echo "OK $n $mode"
      rm -f "$bin" "$bin.build" "$bin.stdout" "$bin.stderr" "$bin.rc"
    else
      echo "MISMATCH $n $mode: got $got, model $want"
    fi
  done
}

ls "$DIR" | sed -n 's/\.stv$//p' | sort > "$OUT/all"
total=$(wc -l < "$OUT/all" | tr -d ' ')
if [ "$total" -eq 0 ]; then
  echo "check.sh: no .stv program in $DIR" >&2
  exit 1
fi
i=0
while [ "$i" -lt "$JOBS" ]; do
  (
    awk -v j="$JOBS" -v k="$i" '(NR - 1) % j == k' "$OUT/all" | while read -r n; do
      check_one "$DIR/$n.stv"
    done > "$OUT/res.$i"
  ) &
  i=$((i + 1))
done
wait

cat "$OUT"/res.* | sort -k2 > "$OUT/results"
grep -v '^OK ' "$OUT/results"
ok=$(grep -c '^OK ' "$OUT/results")
bad=$(grep -c '^MISMATCH ' "$OUT/results")
rej=$(grep -c '^REJECT ' "$OUT/results")
echo "programs $total, runs $((total * 2)), ok $ok, mismatch $bad, reject $rej"
[ "$bad" -eq 0 ] && [ "$rej" -le "$MAXREJ" ] && [ "$((ok + rej))" -eq "$((total * 2))" ]
