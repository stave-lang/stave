#!/bin/sh
set -eu
CALLER="$PWD"
cd "$(dirname "$0")/../.."
ROOT="$PWD"
SRC="$ROOT/tests/nativelib"
OUT="$ROOT/target/native-lib-gate"
rm -rf "$OUT"
mkdir -p "$OUT/obj/dbg" "$OUT/obj/dbg2" "$OUT/obj/rel" "$OUT/obj/rel2" "$OUT/obj/ar" "$OUT/obj/v3" "$OUT/so"

fail() {
  echo "native-lib-gate: $*" >&2
  exit 1
}

if [ -n "${STAVE_STAGE1_BIN:-}" ]; then
  case "$STAVE_STAGE1_BIN" in /*) S1="$STAVE_STAGE1_BIN" ;; *) S1="$CALLER/$STAVE_STAGE1_BIN" ;; esac
  [ -x "$S1" ] || fail "STAVE_STAGE1_BIN is not executable: $STAVE_STAGE1_BIN"
else
  S1="$OUT/stage1"
  seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
  PATH="/bin:/usr/bin" STAVE_STD_DIR="$ROOT" timeout -k 5 1800 "$seed" build "$ROOT/compiler" -o "$S1" >"$OUT/build-stage1.log" 2>&1 || {
    cat "$OUT/build-stage1.log" >&2
    exit 1
  }
fi
export STAVE_STD_DIR="$ROOT"
export XDG_CACHE_HOME="$ROOT/target/stave-cache"

GCC=$(command -v gcc || :)
LLD=$(command -v ld.lld || :)
QEMU=$(command -v qemu-x86_64 || :)
[ -n "$GCC$LLD" ] || fail "no linker found (gcc, ld.lld)"
[ -n "$GCC" ] || fail "gcc is needed to build the driver"
linkers=bfd
if [ -n "$LLD" ]; then
  linkers="$linkers lld"
else
  echo "native-lib-gate: skipped lld (not found)"
  [ "${NL_ALL_LINKERS:-}" != 1 ] || fail "NL_ALL_LINKERS=1: lld is required"
fi
if [ -z "$QEMU" ]; then
  echo "native-lib-gate: skipped qemu-x86_64 runs (not found)"
  [ "${NL_ALL_LINKERS:-}" != 1 ] || fail "NL_ALL_LINKERS=1: qemu-x86_64 is required"
fi

build() {
  _pkg=$1
  _out=$2
  shift 2
  timeout -k 5 300 "$S1" build "$SRC/$_pkg" "$@" -o "$OUT/obj/$_out" >"$OUT/build.log" 2>&1 || {
    cat "$OUT/build.log" >&2
    fail "build of $_pkg ($_out) failed"
  }
}

build basic dbg/basic.o
build basic dbg2/basic.o
cmp "$OUT/obj/dbg/basic.o" "$OUT/obj/dbg2/basic.o" || fail "two debug builds differ"
build basic rel/basic.o --release
build basic rel2/basic.o --release
cmp "$OUT/obj/rel/basic.o" "$OUT/obj/rel2/basic.o" || fail "two release builds differ"
build basic rel/basic.a --release
ar rcsD "$OUT/obj/ar/basic.a" "$OUT/obj/rel/basic.o"
cmp "$OUT/obj/rel/basic.a" "$OUT/obj/ar/basic.a" || fail "-o basic.a differs from ar rcsD of the object"
build hooked rel/hooked.o --release
build abort rel/abort.o --release
build misuse dbg/misuse.o
build misuse rel/misuse.o --release
build basic v3/basic.o --release --target x86_64-linux-v3

{ cat "$SRC/exports.txt"; } >"$OUT/exports-basic.txt"
{ grep '^stave_' "$SRC/exports.txt"; echo nl_work; echo nl_panic; echo nl_consts; } >"$OUT/exports-hooked.txt"
{ grep '^stave_' "$SRC/exports.txt"; echo nl_panic; } >"$OUT/exports-abort.txt"

objcheck() {
  timeout -k 5 120 sh "$SRC/objcheck.sh" "$@" || fail "object check failed: $1"
}
objcheck "$OUT/obj/dbg/basic.o" "$OUT/exports-basic.txt"
objcheck "$OUT/obj/rel/basic.o" "$OUT/exports-basic.txt"
objcheck "$OUT/obj/v3/basic.o" "$OUT/exports-basic.txt"
objcheck "$OUT/obj/rel/hooked.o" "$OUT/exports-hooked.txt" nosyscall
objcheck "$OUT/obj/rel/abort.o" "$OUT/exports-abort.txt"

mkdir -p "$OUT/gen"
printf '.globl f\n.type f, @function\nf: movsd k(%%rip), %%xmm0\n%s\nret\n.balign 8\nk: .quad 0x40000025048b4864\n.size f, .-f\n' 'mov %fs:0, %rax' >"$OUT/gen/fs.s"
printf '.globl f\n.type f, @function\nf: movsd k(%%rip), %%xmm0\n%s\nret\n.balign 8\nk: .quad 0x40050f050f050f\n.size f, .-f\n' 'syscall' >"$OUT/gen/sys.s"
echo f >"$OUT/gen/f.txt"
for x in 'fs:uses FS or GS' 'sys:makes system calls'; do
  _name=${x%%:*}
  "$GCC" -c -o "$OUT/gen/$_name.o" "$OUT/gen/$_name.s" || fail "$_name.s does not assemble"
  sh "$SRC/objcheck.sh" "$OUT/gen/$_name.o" "$OUT/gen/f.txt" nosyscall >"$OUT/gen/$_name.log" 2>&1 && fail "the object check passes $_name.s"
  grep -q "${x#*:}" "$OUT/gen/$_name.log" || fail "the object check misses what $_name.s does: $(cat "$OUT/gen/$_name.log")"
done

SHARED="-shared -z text -z now -z noexecstack --no-undefined --fatal-warnings"
BFD="-shared -nostdlib -Wl,-z,text,-z,now,-z,noexecstack,--no-undefined,--fatal-warnings"

socheck() {
  _so=$1
  _exports=$2
  _kind=$3
  _n=$(basename "$_so")
  readelf -dW "$_so" >"$OUT/d"
  readelf -lW "$_so" >"$OUT/l"
  readelf --dyn-syms -W "$_so" >"$OUT/y"
  readelf -rW "$_so" >"$OUT/r"
  ! grep -qE 'TEXTREL|STATIC_TLS' "$OUT/d" || fail "$_n: TEXTREL or STATIC_TLS"
  _needed=$(sed -n 's/.*(NEEDED).*\[\(.*\)\].*/\1/p' "$OUT/d" | tr '\n' ' ')
  if [ "$_kind" = plain ]; then
    case "$_needed" in "" | "libc.so.6 ") ;; *) fail "$_n: NEEDED $_needed" ;; esac
  else
    [ -z "$_needed" ] || fail "$_n: NEEDED $_needed"
  fi
  [ "$(awk '$1 == "GNU_STACK" {print $7}' "$OUT/l")" = RW ] || fail "$_n: GNU_STACK is not RW"
  awk '$1 == "GNU_RELRO" {f = 1} END {exit !f}' "$OUT/l" || fail "$_n: no GNU_RELRO"
  awk '$1 == "TLS" {f = 1} END {exit f}' "$OUT/l" || fail "$_n: has a TLS segment"
  awk '$1 ~ /^[0-9]+:$/ && $5 != "LOCAL" && $7 != "UND" {sub(/@.*/, "", $8); print $8}' "$OUT/y" | LC_ALL=C sort >"$OUT/got"
  LC_ALL=C sort "$_exports" >"$OUT/want"
  cmp -s "$OUT/want" "$OUT/got" || fail "$_n: dynamic symbols differ from the exports: $(diff "$OUT/want" "$OUT/got" | grep '^[<>]' | tr '\n' ' ')"
  _und=$(awk '$1 ~ /^[0-9]+:$/ && $7 == "UND" && $8 != "" {sub(/@.*/, "", $8); print $5 " " $8}' "$OUT/y" | LC_ALL=C sort | tr '\n' ' ')
  _types=$(awk '$3 ~ /^R_X86_64_/ && $3 != "R_X86_64_RELATIVE" {sub(/@.*/, "", $5); print $3 " " $5}' "$OUT/r" | LC_ALL=C sort | tr '\n' ' ')
  if [ "$_kind" = plain ]; then
    [ "$_und" = "WEAK _ITM_deregisterTMCloneTable WEAK _ITM_registerTMCloneTable WEAK __cxa_finalize WEAK __gmon_start__ " ] || fail "$_n: undefined symbols: $_und"
    [ "$_types" = "R_X86_64_GLOB_DAT _ITM_deregisterTMCloneTable R_X86_64_GLOB_DAT _ITM_registerTMCloneTable R_X86_64_GLOB_DAT __cxa_finalize R_X86_64_GLOB_DAT __gmon_start__ " ] || fail "$_n: relocations: $_types"
  else
    [ -z "$_und" ] || fail "$_n: undefined symbols: $_und"
    [ -z "$_types" ] || fail "$_n: relocations other than RELATIVE: $_types"
  fi
}

link() {
  _linker=$1
  _so=$2
  shift 2
  case "$_linker" in
    bfd) timeout -k 5 120 "$GCC" $BFD -o "$_so" "$@" ;;
    relr) timeout -k 5 120 "$GCC" $BFD -Wl,-z,pack-relative-relocs -o "$_so" "$@" ;;
    lld) timeout -k 5 120 "$LLD" $SHARED -o "$_so" "$@" ;;
    archive) timeout -k 5 120 "$GCC" $BFD -o "$_so" -Wl,--whole-archive "$@" -Wl,--no-whole-archive ;;
    plain) timeout -k 5 120 "$GCC" -shared -o "$_so" "$@" ;;
  esac || fail "link with $_linker failed: $*"
}

variants="$linkers relr"
timeout -k 5 300 "$GCC" -O2 -fno-omit-frame-pointer -Wall -Wextra -pthread -o "$OUT/driver" "$SRC/driver.c" "$SRC/regs.S" -ldl -lrt || fail "the driver does not build"

basics=
hookeds=
aborts=
for l in $variants; do
  link "$l" "$OUT/so/basic-$l.so" "$OUT/obj/rel/basic.o"
  link "$l" "$OUT/so/hooked-$l.so" "$OUT/obj/rel/hooked.o"
  link "$l" "$OUT/so/abort-$l.so" "$OUT/obj/rel/abort.o"
  basics="$basics basic-$l"
  hookeds="$hookeds hooked-$l"
  aborts="$aborts abort-$l"
done
link bfd "$OUT/so/basic-debug.so" "$OUT/obj/dbg/basic.o"
link archive "$OUT/so/basic-archive.so" "$OUT/obj/rel/basic.a"
link plain "$OUT/so/basic-plain.so" "$OUT/obj/rel/basic.o"
link bfd "$OUT/so/v3.so" "$OUT/obj/v3/basic.o"
basics="$basics basic-debug basic-archive basic-plain"

for so in $basics v3; do
  case "$so" in basic-plain) k=plain ;; *) k=strict ;; esac
  socheck "$OUT/so/$so.so" "$OUT/exports-basic.txt" "$k"
done
for so in $hookeds; do
  socheck "$OUT/so/$so.so" "$OUT/exports-hooked.txt" strict
done
for so in $aborts; do
  socheck "$OUT/so/$so.so" "$OUT/exports-abort.txt" strict
done

package() {
  mkdir -p "$OUT/gen/$1/src"
  printf 'name = "%s"\nkind = "lib"\n%s' "$1" "$2" >"$OUT/gen/$1/stave.toml"
  cat >"$OUT/gen/$1/src/lib.stv"
}
stave() {
  _want=$1
  shift
  _rc=0
  timeout -k 5 120 "$S1" "$@" >"$OUT/gen/log" 2>&1 || _rc=$?
  [ "$_rc" -eq "$_want" ] || {
    cat "$OUT/gen/log" >&2
    fail "exit $_rc, want $_want: stave $*"
  }
}
wide() {
  awk -v n="$1" 'BEGIN {
    printf "pub extern \"C\" fn wide(a0: u64"
    for (i = 1; i < n; i++) printf ", a%d: u64", i
    printf ") -> u64 {\n    return a0 + a%d;\n}\n", n - 1
  }'
}
wide 5000 | package fits '[lib]
stack = "4KiB"
'
wide 20000 | package wide '[lib]
stack = "4KiB"
'
stave 0 build "$OUT/gen/fits" -o "$OUT/gen/fits.o"
_need=$(sed -n 's/^stack: export `wide`: \([0-9]*\) bytes$/\1/p' "$OUT/gen/log")
[ "${_need:-0}" -ge 39952 ] || fail "the stack need of an export leaves out its stack arguments: ${_need:-none}"
stave 2 build "$OUT/gen/wide" -o "$OUT/gen/wide.o"
grep -q 'wide' "$OUT/gen/log" || fail "the refusal does not name the export"

echo 'pub extern "C" fn one() -> u32 { return 1; }' | package run '[run]
stack = "1MiB"
'
stave 1 build "$OUT/gen/run" -o "$OUT/gen/run.o"
grep -q 'E1002' "$OUT/gen/log" || fail "a C library with a [run] table is not E1002"
stave 0 check "$OUT/gen/run"
stave 0 build "$OUT/gen/run" --target wasm32 -o "$OUT/gen/run.wasm"
stave 0 test "$OUT/gen/run"
echo 'import run;
pub extern "C" fn two() -> u32 { return run.one() + 1; }' | package user '[dependencies]
run = { path = "../run" }
'
stave 0 build "$OUT/gen/user" -o "$OUT/gen/user.o"

drive() {
  _t=$1
  shift
  timeout -k 5 "$_t" "$@" || fail "failed (exit $?): $*"
}
for so in $basics; do
  drive 120 "$OUT/driver" "$OUT/so/$so.so" all
  drive 60 "$OUT/driver" "$OUT/so/$so.so" nohook
done
for so in $hookeds; do
  drive 120 "$OUT/driver" "$OUT/so/$so.so" hooked
done
for so in $aborts; do
  drive 60 "$OUT/driver" "$OUT/so/$so.so" abort
done
for m in dbg rel; do
  timeout -k 5 120 "$GCC" -O2 -Wall -Wextra -pthread -o "$OUT/misuse-$m" "$SRC/misuse.c" "$OUT/obj/$m/misuse.o" || fail "the misuse driver does not link ($m)"
  drive 60 "$OUT/misuse-$m"
done
CC="$GCC" sh "$SRC/held.sh" "$S1" "$OUT/held" || fail "the locks, hooks, and contexts of failed calls"
if [ -n "$QEMU" ]; then
  drive 300 "$QEMU" -cpu Nehalem "$OUT/driver" "$OUT/so/basic-bfd.so" all
  drive 120 "$QEMU" -cpu Nehalem "$OUT/driver" "$OUT/so/v3.so" nocpu
fi
echo "native-lib-gate: ok (linkers: $variants)"
