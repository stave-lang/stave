#!/bin/sh
set -eu
[ $# -ge 3 ] || { echo "usage: build.sh STAVE x86_64-windows|aarch64-windows OUT [folder...]" >&2; exit 2; }
stave=$1
target=$2
out=$3
shift 3
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
[ $# -gt 0 ] || set -- start threads files proc calls
mkdir -p "$out"
out=$(cd "$out" && pwd)
bad=0
build_one() {
  dir=$1
  src=$2
  from=$3
  name=$(basename "$src" .stv)
  for mode in debug release; do
    flag=
    [ "$mode" = debug ] || flag=--release
    if ! "$stave" build "$src" $flag --target "$target" -o "$out/$dir/$name.$mode.exe" > "$out/log" 2>&1; then
      echo "build failed: $dir/$name $mode"
      grep -m 5 -i error "$out/log" || tail -n 5 "$out/log"
      bad=1
    fi
  done
  for ext in out err code in args vars cases; do
    if [ -f "$from/$name.$ext" ]; then cp "$from/$name.$ext" "$out/$dir/"; fi
  done
}
for dir in "$@"; do
  mkdir -p "$out/$dir"
  for src in "$here/$dir"/*.stv "$here/$dir"/*/stave.toml; do
    [ -f "$src" ] || continue
    case "$src" in */stave.toml) src=$(dirname "$src") ;; esac
    build_one "$dir" "$src" "$here/$dir"
  done
  for name in $(sed -n "s|^$dir/||p" "$here/shared.txt"); do
    build_one "$dir" "$root/tests/macos/$dir/$name.stv" "$root/tests/macos/$dir"
  done
  if [ "$dir" = calls ]; then
    side="$out.librec"
    mkdir -p "$side/librec"
    cp -R "$root/tests/ccall/pkg/." "$side/librec/"
    { cat "$root/tests/ccall/pkg/stave.toml"; printf '\n[target.%s.link]\nlibrec = "librec.dll"\n' "$target"; } > "$side/librec/stave.toml"
    build_one calls "$side/librec" "$here/calls"
    for name in librec guard; do
      if ! sh "$here/calls/$name.sh" "$target" "$side/dll" "$out/calls/$name.dll" > "$out/log" 2>&1; then
        echo "build failed: calls/$name.dll"
        tail -n 5 "$out/log"
        bad=1
      fi
    done
  fi
done
rm -f "$out/log"
exit $bad
