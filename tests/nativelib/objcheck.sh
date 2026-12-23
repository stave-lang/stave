#!/bin/sh
set -eu
if [ $# -lt 2 ]; then
  echo "usage: objcheck.sh OBJ EXPORTS [nosyscall]" >&2
  exit 2
fi
o=$1
want=$2
mode=${3:-}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
rc=0
bad() { echo "objcheck: $o: $*" >&2; rc=1; }

readelf -hW "$o" >"$tmp/h"
grep -q 'Type: *REL (Relocatable file)' "$tmp/h" || bad "not ET_REL"
grep -q 'Machine: *Advanced Micro Devices X86-64' "$tmp/h" || bad "not x86-64"
grep -q 'Number of program headers: *0$' "$tmp/h" || bad "has program headers"

readelf -sW "$o" >"$tmp/s"
awk '$1 ~ /^[0-9]+:$/ && $5 != "LOCAL" && $7 != "UND" {print $8}' "$tmp/s" | LC_ALL=C sort >"$tmp/got"
LC_ALL=C sort "$want" >"$tmp/want"
cmp -s "$tmp/want" "$tmp/got" || bad "global symbols differ from the exports: $(diff "$tmp/want" "$tmp/got" | grep '^[<>]' | tr '\n' ' ')"
x=$(awk '$1 ~ /^[0-9]+:$/ && $5 != "LOCAL" && $7 != "UND" && ($4 != "FUNC" || $5 != "GLOBAL" || $6 != "DEFAULT") {print $8 " " $4 " " $5 " " $6}' "$tmp/s")
[ -z "$x" ] || bad "export not GLOBAL DEFAULT FUNC: $x"
x=$(nm -u "$o")
[ -z "$x" ] || bad "undefined symbols: $x"

readelf -SW "$o" | sed -n 's/^ *\[ *[0-9]*\] //p' >"$tmp/S"
n=$(awk '$1 == ".note.GNU-stack"' "$tmp/S" | wc -l)
[ "$n" -eq 1 ] || bad "want one .note.GNU-stack, found $n"
awk '$1 == ".note.GNU-stack" && NF == 10 && $7 ~ /X/ {f = 1} END {exit f}' "$tmp/S" || bad ".note.GNU-stack asks for an executable stack"
x=$(awk '$1 ~ /^\.(tbss|tdata|init_array|fini_array|eh_frame|interp|dynamic)$/ || $1 ~ /^\.debug_/ {print $1}' "$tmp/S" | tr '\n' ' ')
[ -z "$x" ] || bad "unexpected sections: $x"

readelf -rW "$o" >"$tmp/r"
x=$(awk -v want="$tmp/want" '
  BEGIN { while ((getline s < want) > 0) export[s] = 1 }
  /^Relocation section/ { sec = $3; gsub(/\047/, "", sec); next }
  $3 ~ /^R_X86_64_/ {
    ok = (sec == ".rela.text" && $3 == "R_X86_64_PC32") || (sec ~ /^\.rela\.data/ && $3 == "R_X86_64_64")
    if (!ok) print sec " " $3 " " $5
    else if ($5 in export) print sec " " $3 " against export " $5
  }' "$tmp/r" | sort | uniq | head -5 | tr '\n' ';')
[ -z "$x" ] || bad "relocations: $x"

objdump -dr --no-show-raw-insn "$o" | awk '
  function num(h,  i, v) {
    v = 0
    for (i = 1; i <= length(h); i++) v = v * 16 + index("0123456789abcdef", substr(h, i, 1)) - 1
    return v
  }
  function flush() {
    if (line != "") print line
    if (target >= 0 && (data < 0 || target < data)) data = target
    line = ""
    target = -1
  }
  BEGIN { target = data = -1 }
  /^[0-9a-f]+ <.*>:$/ { flush(); data = -1; print; next }
  /^[ \t]+[0-9a-f]+: R_X86_64_/ { target = -1; next }
  /^[ \t]+[0-9a-f]+:/ {
    flush()
    at = $1
    sub(/:$/, "", at)
    if (data >= 0 && num(at) >= data) next
    line = $0
    if ($2 !~ /^lea/ && match($0, /\(%rip\).*# [0-9a-f]+/)) {
      t = substr($0, RSTART, RLENGTH)
      sub(/.*# /, "", t)
      if (num(t) > num(at)) target = num(t)
    }
  }
  END { flush() }' >"$tmp/d"
x=$(grep -E '%(fs|gs):' "$tmp/d" | head -3 || :)
[ -z "$x" ] || bad "uses FS or GS: $x"
if [ "$mode" = nosyscall ]; then
  x=$(grep -wE 'syscall|sysenter' "$tmp/d" | head -3 || :)
  [ -z "$x" ] || bad "a hooks library makes system calls: $x"
fi
exit $rc
