#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
dir="${1:-$(mktemp -d)}"
[ $# -eq 0 ] || shift
bin=.lake/build/bin/wasmtest
[ -x "$bin" ] || { echo "run.sh: build wasmtest first" >&2; exit 2; }
"$bin" make "$dir" "$@"
timeout 300 node scripts/wasmtest/run.mjs "$dir"
"$bin" compare "$dir" "$@"
