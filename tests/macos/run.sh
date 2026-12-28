#!/bin/sh
set -eu
[ $# -ge 1 ] || { echo "usage: run.sh OUT [folder...]" >&2; exit 2; }
out=$(cd "$1" && pwd)
shift
[ $# -gt 0 ] || set -- $(cd "$out" && ls -d */ | tr -d /)
top=$(mktemp -d "${TMPDIR:-/tmp}/crs-mac-run.XXXXXX")
export TMPDIR="$top"
passed=0
failed=0
for dir in "$@"; do
  for bin in "$out/$dir"/*.debug "$out/$dir"/*.release; do
    file=$(basename "$bin")
    name=${file%.*}
    want=0
    if [ -f "$out/$dir/$name.code" ]; then want=$(cat "$out/$dir/$name.code"); fi
    work="$top/$dir.$file"
    mkdir -p "$work"
    chmod +x "$bin"
    set +e
    (cd "$work" && exec perl -e '$SIG{PIPE} = "DEFAULT"; alarm shift; exec @ARGV' 60 "$bin") > "$work.out" 2> "$work.err" < /dev/null
    got=$?
    set -e
    why=
    [ "$got" -eq "$want" ] || why="status $got, not $want"
    if [ -f "$out/$dir/$name.out" ]; then cmp -s "$out/$dir/$name.out" "$work.out" || why="$why stdout differs"; fi
    if [ -f "$out/$dir/$name.err" ]; then
      while IFS= read -r line; do
        grep -qF -e "$line" "$work.err" || why="$why no '$line' in stderr"
      done < "$out/$dir/$name.err"
    fi
    if [ -z "$why" ]; then
      passed=$((passed + 1))
    else
      failed=$((failed + 1))
      echo "FAILED $dir/$file: $why"
      head -c 600 "$work.out"
      head -c 600 "$work.err"
    fi
  done
done
chmod -R u+rwx "$top"
rm -rf "$top"
echo "passed $passed, failed $failed"
[ "$failed" -eq 0 ] && [ "$passed" -gt 0 ]
