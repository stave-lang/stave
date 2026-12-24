#!/bin/sh
set -eu
usage() {
  echo "usage: two-trees.sh [-b STAVE] [-j JOBS] OLD_TREE NEW_TREE OUT_DIR PATH..." >&2
  exit 2
}

build_and_run() {
  tree="$1"
  dir="$2"
  mkdir -p "$dir/cwd"
  rc=0
  STAVE_STD_DIR="$tree" timeout 120 "$TT_STAVE" build "$TT_OLD/$TT_PATH" --release -o "$dir/program" >"$dir/raw" 2>&1 </dev/null || rc=$?
  sed -e "s#$dir/program#PROGRAM#g" -e "s#$TT_OLD/$TT_PATH#SOURCE#g" -e "s#$tree/#TREE/#g" -e '/^stack:/s/[0-9][0-9]*/N/g' -e '/^compiled /d' "$dir/raw" >"$dir/text"
  echo "exit $rc" >>"$dir/text"
  run_only "$dir" output
}

panics() {
  sed -n -e 's/ (thread [0-9]*)$//' -e 's#^\(panic: [^ ]*\) at \(std\|runtime\|runtime-wasm\|runtime-gpu\)/.*#\1#' -e '/^panic: /p' "$1" | sort
}

run_only() {
  : >"$1/$2"
  : >"$1/$2.err"
  [ -x "$1/program" ] || return 0
  rc=0
  (cd "$1/cwd" && timeout 30 ../program </dev/null >"../$2" 2>"../$2.err") || rc=$?
  { printf '\nexit %s\n' "$rc"; panics "$1/$2.err"; } >>"$1/$2"
}

one() {
  TT_PATH="$1"
  home="$TT_OUT/$(printf '%s' "$TT_PATH" | tr / _)"
  build_and_run "$TT_OLD" "$home/old"
  build_and_run "$TT_NEW" "$home/new"
  text=same
  output=same
  ran=ran
  cmp -s "$home/old/text" "$home/new/text" || text=TEXT
  [ -x "$home/old/program" ] || [ -x "$home/new/program" ] || ran=refused
  if ! cmp -s "$home/old/output" "$home/new/output"; then
    output=OUTPUT
    run_only "$home/old" again
    cmp -s "$home/old/output" "$home/old/again" || output=varies
  fi
  rm -f "$home/old/program" "$home/new/program"
  echo "$text $output $ran $TT_PATH"
}

if [ "${1:-}" = --one ]; then
  one "$2"
  exit 0
fi

stave="${STAVE_STAGE1_BIN:-}"
jobs=3
while getopts b:j: o; do
  case "$o" in
    b) stave="$OPTARG" ;;
    j) jobs="$OPTARG" ;;
    *) usage ;;
  esac
done
shift $((OPTIND - 1))
[ $# -ge 4 ] || usage
[ -x "$stave" ] || { echo "two-trees: no compiler: give -b STAVE or STAVE_STAGE1_BIN" >&2; exit 2; }
TT_STAVE=$(cd "$(dirname "$stave")" && pwd)/$(basename "$stave")
TT_OLD=$(cd "$1" && pwd)
TT_NEW=$(cd "$2" && pwd)
mkdir -p "$3"
TT_OUT=$(cd "$3" && pwd)
export TT_STAVE TT_OLD TT_NEW TT_OUT
shift 3

: >"$TT_OUT/list"
for p in "$@"; do
  p="${p#"$TT_OLD"/}"
  p="${p%/}"
  if [ -f "$TT_OLD/$p" ] || [ -f "$TT_OLD/$p/stave.toml" ]; then
    echo "$p" >>"$TT_OUT/list"
  elif [ -d "$TT_OLD/$p" ]; then
    (cd "$TT_OLD" && find "$p" -name stave.toml) | sed 's#/stave.toml$##' | sort >"$TT_OUT/packages"
    cat "$TT_OUT/packages" >>"$TT_OUT/list"
    (cd "$TT_OLD" && find "$p" -name '*.stv') | sort | awk -v packages="$TT_OUT/packages" '
      BEGIN { while ((getline l < packages) > 0) dirs[l "/"] = 1 }
      { for (d in dirs) if (index($0, d) == 1) next; print }' >>"$TT_OUT/list"
  else
    echo "two-trees: $p is not in $TT_OLD" >&2
    exit 2
  fi
done
sort -u "$TT_OUT/list" | xargs -P "$jobs" -I{} sh "$(cd "$(dirname "$0")" && pwd)/two-trees.sh" --one {} | sort -k 4 >"$TT_OUT/result"
awk '$1 != "same" || $2 != "same"' "$TT_OUT/result"
want=$(sort -u "$TT_OUT/list" | wc -l)
awk -v want="$want" '
  { n++ }
  $1 != "same" { text++ }
  $2 == "OUTPUT" { output++ }
  $2 == "varies" { varies++ }
  $3 == "ran" { ran++ }
  END {
    printf "two-trees: %d programs, %d ran: %d differ in text, %d in output, %d vary from run to run\n", n, ran, text, output, varies
    exit n != want || text + output > 0
  }' "$TT_OUT/result"
