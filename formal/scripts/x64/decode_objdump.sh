#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
[ $# -gt 0 ] || { echo "usage: decode_objdump.sh sweep=<seed> | <x86-64 ELF file>..." >&2; exit 2; }
lake build X64.Decode >&2
exec python3 scripts/x64/decode_objdump.py "lake env lean --run scripts/x64/DecodeText.lean" "$@"
