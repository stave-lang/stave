#!/bin/sh
# stage1 `explain` equivalence gate: builds stage0 (the debug build `test` leaves, or
# STAVE_GATE_PROFILE=release) and stage1 with it, then runs `stave explain` and `stage1 explain`
# on every code of the registry (contracts/diagnostics.toml, live and retired) in the text and the
# `--json` form, on codes the registry does not hold, and on a table of command lines that are
# not a plain `explain EXXXX [--json]` (no code, a malformed or extra code, every flag stage0
# knows, `-h`, `--`, empty arguments). For each, stdout, stderr, and the exit status must be
# equal; stage0's lines that start `stave: ` are compared as `stage1: ` (each compiler names
# itself). Fails on any difference, listing the command lines. Run time without the builds:
# a few seconds.
# Env:
#   STAVE_GOLDEN=off|write|check|measure  off (default) compares against stage0; non-off modes
#     record/check/measure stage1's outputs under tests/golden/explain/ without running stage0.
#   STAVE_STAGE1_BIN=PATH                 pre-built stage1 binary (skips stage0/stage1 build
#     when STAVE_GOLDEN is non-off).
#   tools/ci-step/run.sh stage1-explain-gate
set -eu
CALLER="$PWD"
cd "$(dirname "$0")/../.."
ROOT="$PWD"
. "$ROOT/tools/ci-step/golden-lib.sh"
OUT="$ROOT/target/stage1-explain-gate"
PROFILE="${STAVE_GATE_PROFILE:-debug}"
S0="$ROOT/target/$PROFILE/stave"
S1="$OUT/stage1"
export STAVE_STD_DIR="$ROOT"

mkdir -p "$OUT"
if [ "$STAVE_GOLDEN" != off ] && [ -n "${STAVE_STAGE1_BIN:-}" ]; then
  case "$STAVE_STAGE1_BIN" in /*) S1="$STAVE_STAGE1_BIN" ;; *) S1="$CALLER/$STAVE_STAGE1_BIN" ;; esac
  if [ ! -x "$S1" ]; then
    echo "stage1-explain-gate: STAVE_STAGE1_BIN is not executable: $STAVE_STAGE1_BIN" >&2
    exit 2
  fi
elif [ "$STAVE_GOLDEN" != off ] && [ ! -d "$ROOT/crates/stave-cli" ]; then
  seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
  PATH="/bin:/usr/bin" STAVE_STD_DIR="$ROOT" timeout 1800 "$seed" build "$ROOT/stage1" -o "$S1" >"$OUT/build.log" 2>&1 || { cat "$OUT/build.log"; exit 1; }
else
  if [ "$PROFILE" = release ]; then cargo build -q --locked --release -p stave-cli; else cargo build -q --locked -p stave-cli; fi
  "$S0" build "$ROOT/stage1" -o "$S1" >"$OUT/build.log" 2>&1 || { cat "$OUT/build.log"; exit 1; }
fi
rm -f "$OUT"/c.* "$OUT"/cases.*
if [ "$STAVE_GOLDEN" != off ]; then
  : >"$OUT/cases.rc"
  : >"$OUT/cases.out"
  : >"$OUT/cases.err"
fi

fmt_args() {
  _fa=""
  for _a in "$@"; do
    _fa="${_fa:+$_fa }[$_a]"
  done
  printf '%s' "$_fa"
}

n=0
bad=0
# chk ARGS..: both compilers on `explain ARGS...` (or stage1 alone in golden modes).
chk() {
  n=$((n + 1))
  if [ "$STAVE_GOLDEN" = off ]; then
    rc0=0
    rc1=0
    timeout 60 "$S0" explain "$@" >"$OUT/c.0.out" 2>"$OUT/c.0.err" || rc0=$?
    timeout 60 "$S1" explain "$@" >"$OUT/c.1.out" 2>"$OUT/c.1.err" || rc1=$?
    sed 's/^stave: /stage1: /' "$OUT/c.0.err" >"$OUT/c.0.errn"
    if [ "$rc0" != "$rc1" ] || ! cmp -s "$OUT/c.0.out" "$OUT/c.1.out" || ! cmp -s "$OUT/c.0.errn" "$OUT/c.1.err"; then
      bad=$((bad + 1))
      echo "DIFF explain $* (exit $rc0 / $rc1)"
    fi
  else
    rc1=0
    timeout 60 "$S1" explain "$@" >"$OUT/c.1.out" 2>"$OUT/c.1.err" || rc1=$?
    _desc=$(fmt_args "$@")
    _out_bytes=$(wc -c <"$OUT/c.1.out")
    _out_bytes=$((_out_bytes))
    _err_bytes=$(wc -c <"$OUT/c.1.err")
    _err_bytes=$((_err_bytes))
    printf '%03d rc=%s | %s\n' "$n" "$rc1" "$_desc" >>"$OUT/cases.rc"
    printf '=== CASE %03d (%sB) | %s ===\n' "$n" "$_out_bytes" "$_desc" >>"$OUT/cases.out"
    cat "$OUT/c.1.out" >>"$OUT/cases.out"
    printf '\n' >>"$OUT/cases.out"
    printf '=== CASE %03d (%sB) | %s ===\n' "$n" "$_err_bytes" "$_desc" >>"$OUT/cases.err"
    cat "$OUT/c.1.err" >>"$OUT/cases.err"
    printf '\n' >>"$OUT/cases.err"
  fi
}

codes=$(grep -o '^code = "E[0-9][0-9][0-9][0-9]"' contracts/diagnostics.toml | cut -d'"' -f2)
[ -n "$codes" ] || { echo "FAIL no registry codes found"; exit 1; }
live=0
for c in $codes; do
  live=$((live + 1))
  chk "$c"
  chk "$c" --json
done
# not in the registry
for c in E0000 E0200 E9999 E1999; do
  grep -q "^code = \"$c\"" contracts/diagnostics.toml && continue
  chk "$c"
  chk "$c" --json
done
# the command line
chk
chk --json
chk --compiler gpu
chk E201
chk E02011
chk e0201
chk x0201
chk EABCD
chk 0201
chk E+201
chk ' E0201'
chk 'E0201 '
chk E０００１
chk ''
chk E0201 ''
chk - E0201
chk E0201 -
chk E0201 E0202
chk E0201 E0202 E0203
chk E0201 E0202 --bogus
chk --bogus E0201 E0202
chk E0201 --json
chk --json E0201
chk E0201 --json --json
chk E0201 --json=1
chk E0201 --json=
chk E0201 --compiler gpu
chk E0201 --compiler cpu --json
chk --compiler=auto E0201
chk E0201 --compiler
chk E0201 --compiler=
chk E0201 --compiler ''
chk E0201 --compiler x
chk E0201 --compiler=x
chk E0201 --compiler=cpu --compiler gpu
chk E0201 --compiler gpu --compiler=gpu
chk --compiler --json E0201
chk --compiler E0201
chk E0201 --check
chk E0201 --release
chk E0201 --target x86_64-linux
chk E0201 --target
chk E0201 -o
chk E0201 -o out
chk E0201 --dry-run
chk E0201 --all
chk E0201 --min-size=3
chk E0201 --interp
chk E0201 --help=1
chk E0201 -x
chk E0201 -x=1
chk E0201 --bogus
chk E0201 --=1
chk E0201 --bogus=1
chk E0201 -V
chk E0201 --version
chk E0201 --
chk -- E0201
chk E0201 -- E0202
chk E0201 -h
chk E0201 --help
chk -h
chk --help
chk --help E0201
chk -h --bogus
chk --bogus -h
chk E0201 E0202 -h
chk E201 -h
chk --json --json -h

if [ "$STAVE_GOLDEN" != off ]; then
  for x in rc out err; do
    golden_text explain "cases.$x" "$OUT/cases.$x" || bad=$((bad + 1))
  done
fi

echo "stage1-explain-gate: $n command lines ($live codes in two forms), $bad differ"
[ "$bad" -eq 0 ]
