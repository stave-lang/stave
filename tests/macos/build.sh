#!/bin/sh
set -eu
[ $# -ge 2 ] || { echo "usage: build.sh STAVE OUT [folder...]" >&2; exit 2; }
stave=$1
out=$2
shift 2
here=$(cd "$(dirname "$0")" && pwd)
[ $# -gt 0 ] || set -- $(cd "$here" && ls -d */ | tr -d /)
bad=0
for dir in "$@"; do
  mkdir -p "$out/$dir"
  for src in "$here/$dir"/*.stv; do
    name=$(basename "$src" .stv)
    for mode in debug release; do
      flag=
      [ "$mode" = debug ] || flag=--release
      if ! "$stave" build "$src" $flag --target aarch64-macos -o "$out/$dir/$name.$mode" > "$out/log" 2>&1; then
        echo "build failed: $dir/$name $mode"
        grep -m 5 error "$out/log" || tail -n 5 "$out/log"
        bad=1
      fi
    done
    for ext in out err code; do
      if [ -f "$here/$dir/$name.$ext" ]; then cp "$here/$dir/$name.$ext" "$out/$dir/"; fi
    done
  done
done
rm -f "$out/log"
exit $bad
