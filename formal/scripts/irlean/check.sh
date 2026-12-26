#!/bin/sh
set -eu
if [ $# -ne 5 ]; then
  echo "usage: check.sh IRLEAN STAVE STD_DIR GENERATED_FILE EXAMPLE_DIR" >&2
  exit 2
fi
IRLEAN=$1
STAVE=$2
STD_DIR=$3
GENERATED_FILE=$4
EXAMPLE_DIR=$5
WORK=$(mktemp -d)
trap 'rm -r "$WORK"' EXIT
mkdir -p "$WORK/probe/src"
printf 'name = "probe"\n' > "$WORK/probe/stave.toml"
printf 'import std.num;\npub fn main() -> i32 { let _ = num.parse_u64("42"); return 0; }\n' > "$WORK/probe/src/main.stv"
STAVE_STD_DIR="$STD_DIR" "$STAVE" check "$WORK/probe" --target x86_64-linux --release --dump=ir --dump-dir "$WORK/dump"
"$IRLEAN" "$WORK/dump/ir.txt" --fn std.num.parse_u64 --ns StdNumPkg --name stdNum -o "$WORK/StdNum.lean"
if ! cmp -s "$GENERATED_FILE" "$WORK/StdNum.lean"; then
  diff -u "$GENERATED_FILE" "$WORK/StdNum.lean" >&2 || true
  exit 1
fi
(cd "$EXAMPLE_DIR" && lake build)
