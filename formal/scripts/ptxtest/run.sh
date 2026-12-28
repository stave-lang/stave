#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
BIN="$PWD/.lake/build/bin/ptxtest"
[ -x "$BIN" ] || { echo "ptxtest: build it first: lake build ptxtest" >&2; exit 2; }
OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT
"$BIN" same ../tests/ptx/*/output.ptx
"$BIN" forms scripts/ptxtest/forms.txt
"$BIN" gen "$OUT" "$@"
timeout 600 python3 scripts/ptxtest/card.py "$OUT" 300
"$BIN" check "$OUT" "$@"
