#!/bin/sh
set -eu
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
DIR=$ROOT/scripts/a64run
LEAN=${LEAN:-lean}
[ "$(uname -m)" = aarch64 ] || { echo "quad_cpu: needs an ARM64 machine" >&2; exit 2; }
tmp=$(mktemp -d)
trap 'rm -f "$tmp/cpu" "$tmp/out" "$tmp/bad"; rmdir "$tmp"' EXIT
cc -O1 -Wall -Werror -o "$tmp/cpu" "$DIR/quad_cpu.c"
"$tmp/cpu" > "$tmp/out"
export LEAN_PATH="$ROOT/.lake/build/lib/lean"
"$LEAN" --run "$DIR/QuadCpu.lean" "$tmp/out"
awk '/^op/ && ++n % 100 == 1 { $(5 + n % 16) = ($(5 + n % 16) == "1" ? "2" : "1") } { print }' "$tmp/out" > "$tmp/bad"
planted=$(diff "$tmp/out" "$tmp/bad" | grep -c '^>' || true)
found=$("$LEAN" --run "$DIR/QuadCpu.lean" "$tmp/bad" | sed -n 's/.* bad //p' || true)
[ "$planted" -gt 0 ] && [ "$found" = "$planted" ] || { echo "quad_cpu: $planted wrong results planted, $found found" >&2; exit 1; }
echo "quad_cpu: ok, $planted planted wrong results found"
