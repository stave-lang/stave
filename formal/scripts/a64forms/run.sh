#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
gcc -O1 -Wall -o "$dir/cpu" "$here/cpu.c"
"$dir/cpu" "${1:-1}" "${2:-8}" > "$dir/cases"
cd "$here/../.."
lake env lean --run scripts/a64forms/model.lean "$dir/cases"
