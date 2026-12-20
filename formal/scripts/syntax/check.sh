#!/bin/sh
# Builds every program listed in target/gen/expect.txt in debug and release, runs it, and
# compares its exit code, or its panic kind (exit 101), with the model's `run` result.
# Also reports whether `stave fmt --check` accepts the rendered layout (informational).
# Run from the project root after `lake env lean --run scripts/syntax/samples.lean`.
set -u
STAVE=${STAVE:-target/bin/stave}
STAVE_STD_DIR=${STAVE_STD_DIR:-$PWD/target/stdroot}
export STAVE_STD_DIR
out=target/gen/out
mkdir -p "$out"
fail=0
while read -r name w1 w2; do
  want="$w1 $w2"
  src="target/gen/$name.stv"
  for mode in debug release; do
    flag=""
    [ "$mode" = release ] && flag=--release
    bin="$out/$name.$mode"
    if ! "$STAVE" build "$src" $flag -o "$bin" > "$bin.build" 2>&1; then
      echo "FAIL $name $mode: build"
      sed -n 1,20p "$bin.build"
      fail=1
      continue
    fi
    "$bin" > "$bin.stdout" 2> "$bin.stderr"
    rc=$?
    kind=$(sed -n 's/^panic: \([A-Za-z]*\).*/\1/p' "$bin.stderr" | head -1)
    if [ "$rc" = 101 ] && [ -n "$kind" ]; then got="panic $kind"; else got="exit $rc"; fi
    if [ "$got" = "$want" ]; then
      echo "ok   $name $mode: $got"
    else
      echo "FAIL $name $mode: got $got, model $want"
      fail=1
    fi
  done
  if "$STAVE" fmt --check "$src" > "$out/$name.fmt" 2>&1; then
    echo "     $name fmt: clean"
  else
    echo "     $name fmt: differs"
  fi
done < target/gen/expect.txt
exit $fail
