#!/bin/sh
set -eu

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
BASE_DIR="$HOME/sw-base"
STAVE="${STAVE:-$BASE_DIR/target/seed/verify/release/B}"
BETOOL="${BETOOL:-$BASE_DIR/target/stage1-tools/betool}"
STAVE_STD_DIR="${STAVE_STD_DIR:-$ROOT}"
WORK="${WORK:-$ROOT/target/bench-native}"
OBJDUMP="${OBJDUMP:-aarch64-linux-gnu-objdump}"
QEMU="${QEMU:-qemu-aarch64}"
CC="${CC:-clang}"
KERNELS="${KERNELS:-sha256 aes128 crc32 inflate deflate_hash dct png_unfilter utf8}"

export STAVE_STD_DIR

mkdir -p "$WORK"

printf '| kernel | checksum | dyn_total | dyn_main | stv_main_total | stv_main_frame | stv_main_const | stv_main_movww | stv_main_cset | stv_main_ldpstp | stv_all_total | stv_all_frame | stv_all_const | stv_all_movww | stv_all_cset | stv_all_ldpstp | c_o2_total | c_o2_frame | c_o2_const | c_o2_movww | c_o2_cset | c_o2_ldpstp |\n'
printf '|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|\n'

for k in $KERNELS; do
  kdir="$ROOT/bench/native/$k"
  d="$WORK/$k"
  mkdir -p "$d"

  if ! timeout 120 "$STAVE" check --release --target aarch64-linux --dump=opt --dump-dir="$d" "$kdir" >"$d/check.log" 2>&1; then
    cat "$d/check.log" >&2
    exit 1
  fi
  timeout 120 "$BETOOL" emit "$d/opt.txt" >"$d/k.objin"
  timeout 120 "$BETOOL" link "$d/k.objin" -o "$d/k.elf"

  "$CC" -std=c99 -O2 -ffp-contract=off -pedantic -Wall -Wextra -Werror "$kdir/main.c" -o "$d/c.bin"
  if ! "$CC" --target=aarch64-linux-gnu -std=c99 -O2 -ffp-contract=off -pedantic -Wall -Wextra -Werror -c "$kdir/main.c" -o "$d/c.o" 2>"$d/c_cross.err"; then
    if grep -qE "fatal error: '(stdio|bits/[^']+)\\.h' file not found" "$d/c_cross.err"; then
      sed 's/#include <stdio.h>/int printf(const char *, ...);/' "$kdir/main.c" >"$d/c_cross.c"
      "$CC" --target=aarch64-linux-gnu -std=c99 -O2 -ffreestanding -ffp-contract=off -pedantic -Wall -Wextra -Werror -I"$kdir" -c "$d/c_cross.c" -o "$d/c.o"
    else
      cat "$d/c_cross.err" >&2
      exit 1
    fi
  fi

  stv_sum=$(timeout 60 "$QEMU" "$d/k.elf")
  c_sum=$(timeout 60 "$d/c.bin")
  if [ "$stv_sum" != "$c_sum" ]; then
    printf 'checksum mismatch for %s: stave=%s c=%s\n' "$k" "$stv_sum" "$c_sum" >&2
    exit 1
  fi

  dyn_counts=$(timeout 120 "$QEMU" -one-insn-per-tb -d exec,nochain "$d/k.elf" >/dev/null 2>"$d/trace.txt" && python3 - "$d/trace.txt" <<'PY'
import sys
total = 0
main = 0
with open(sys.argv[1], "r", errors="replace") as f:
    for line in f:
        if line.startswith("Trace "):
            total += 1
            parts = line.split()
            if parts and parts[-1].startswith("main."):
                main += 1
print(f"{total} {main}")
PY
)
  dyn_total=$(printf '%s\n' "$dyn_counts" | awk '{print $1}')
  dyn_main=$(printf '%s\n' "$dyn_counts" | awk '{print $2}')

  "$OBJDUMP" -d "$d/k.elf" >"$d/k.dis"
  "$OBJDUMP" -d "$d/c.o" >"$d/c.dis"

  mix() {
    python3 - "$1" "$2" <<'PY'
import re
import sys

path = sys.argv[1]
mode = sys.argv[2]

fn_re = re.compile(r'^[0-9a-f]+\s+<([^>]+)>:\s*$')
ins_re = re.compile(r'^\s*[0-9a-f]+:\s+[0-9a-f]{8}\s+([a-z0-9.]+)\s*(.*)$')
movww_re = re.compile(r'^w(\d+),\s*w\1$')
zero_mov_re = re.compile(r'^[wx]\d+,\s*[wx]zr$')
ldst_ops = {
    "ldr", "ldrb", "ldrh", "ldrsb", "ldrsh", "ldrsw", "ldur", "ldurb", "ldurh",
    "ldursb", "ldursh", "ldursw", "ldp", "ldpsw",
    "str", "strb", "strh", "stur", "sturb", "sturh", "stp",
}
const_ops = {"mov", "movz", "movn", "movk", "movi"}

active = (mode == "all")
total = 0
frame = 0
consts = 0
movww = 0
cset = 0
ldpstp = 0

with open(path, "r", errors="replace") as f:
    for line in f:
        m = fn_re.match(line)
        if m:
            if mode == "main":
                active = m.group(1).startswith("main.")
            else:
                active = True
            continue
        if not active:
            continue
        mi = ins_re.match(line)
        if not mi:
            continue
        op = mi.group(1)
        ops = mi.group(2).split("//")[0].strip()
        total += 1
        if op in ldst_ops and ("[sp" in ops or "[x29" in ops):
            frame += 1
        if op in const_ops and ("#" in ops or (op == "mov" and zero_mov_re.match(ops))):
            consts += 1
        if op == "mov" and movww_re.match(ops):
            movww += 1
        if op == "cset" or op == "csetm":
            cset += 1
        if op == "ldp" or op == "stp":
            ldpstp += 1

print(f"{total} {frame} {consts} {movww} {cset} {ldpstp}")
PY
  }

  sm=$(mix "$d/k.dis" main)
  sa=$(mix "$d/k.dis" all)
  sc=$(mix "$d/c.dis" all)

  set -- $sm
  sm_tot=$1; sm_fr=$2; sm_co=$3; sm_mw=$4; sm_cs=$5; sm_lp=$6
  set -- $sa
  sa_tot=$1; sa_fr=$2; sa_co=$3; sa_mw=$4; sa_cs=$5; sa_lp=$6
  set -- $sc
  sc_tot=$1; sc_fr=$2; sc_co=$3; sc_mw=$4; sc_cs=$5; sc_lp=$6

  printf '| %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s |\n' \
    "$k" "$stv_sum" "$dyn_total" "$dyn_main" \
    "$sm_tot" "$sm_fr" "$sm_co" "$sm_mw" "$sm_cs" "$sm_lp" \
    "$sa_tot" "$sa_fr" "$sa_co" "$sa_mw" "$sa_cs" "$sa_lp" \
    "$sc_tot" "$sc_fr" "$sc_co" "$sc_mw" "$sc_cs" "$sc_lp"
done
