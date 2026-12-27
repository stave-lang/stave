#!/bin/sh
set -eu

DIR=$(cd "$(dirname "$0")" && pwd)
OUT=${CCALL_OUT:-"$DIR/out"}
mkdir -p "$OUT"

CC=${CC:-gcc}
CFLAGS=${CFLAGS:-}
OBJDUMP=${OBJDUMP:-objdump}
RUNNER=${RUNNER:-}

$CC $CFLAGS -shared -fPIC -O2 -Wall -Wextra -Werror \
    -o "$OUT/librec.so" "$DIR/librec.c"

$CC $CFLAGS -O2 -Wall -Wextra -Werror \
    -Wl,-rpath,'$ORIGIN' \
    -o "$OUT/c_check" "$DIR/c_check.c" \
    -L"$OUT" -lrec -lm

"$OBJDUMP" -d "$OUT/librec.so" > "$OUT/librec.asm"

for fn in rec_dirty_bool rec_dirty_i8 rec_dirty_u8 rec_dirty_i16 rec_dirty_u16 rec_dirty_i32 rec_dirty_u32; do
    if ! awk -v target="<$fn>:" '
        index($0, target) { in_fn = 1; next }
        in_fn && /^$/ { exit !ok }
        in_fn { print; if ($0 ~ /rec_impl_dirty_/) ok = 1 }
        END { if (in_fn && !ok) exit 1 }
    ' "$OUT/librec.asm" > "$OUT/$fn.asm"; then
        echo "check_c_side: missing dirty wrapper call for $fn" >&2
        exit 1
    fi
    if grep -qE 'movz|movs|and\s+\$0x(ff|ffff|1),|sxt[bhw]|uxt[bhw]|and\s+[wx]0,\s*[wx]0,' "$OUT/$fn.asm"; then
        echo "check_c_side: wrapper $fn unexpectedly extends/masks return value" >&2
        cat "$OUT/$fn.asm" >&2
        exit 1
    fi
done

timeout -k 5 60 $RUNNER "$OUT/c_check" > "$OUT/c_check.out"

FIRST=$(head -n 1 "$OUT/c_check.out")
SECOND=$(sed -n '2p' "$OUT/c_check.out")
PENULT=$(tail -n 2 "$OUT/c_check.out" | head -n 1)
LAST=$(tail -n 1 "$OUT/c_check.out")

[ "$FIRST" = "rec:ctor" ] || { echo "check_c_side: expected first line rec:ctor, got: $FIRST" >&2; exit 1; }
[ "$SECOND" = "rec:main_start" ] || { echo "check_c_side: expected second line rec:main_start, got: $SECOND" >&2; exit 1; }
[ "$PENULT" = "rec:main_end" ] || { echo "check_c_side: expected penultimate line rec:main_end, got: $PENULT" >&2; exit 1; }
[ "$LAST" = "rec:dtor" ] || { echo "check_c_side: expected last line rec:dtor, got: $LAST" >&2; exit 1; }

grep -q '^rec:summary calls=93 align_bad=0 ctor=1 trunc=0 hash=0x' "$OUT/c_check.out" || {
    echo "check_c_side: bad summary line" >&2
    grep '^rec:summary' "$OUT/c_check.out" >&2 || true
    exit 1
}

python3 - "$OUT/c_check.out" <<'PY'
import re
import sys

data = open(sys.argv[1], "rb").read().decode("ascii")
lines = data.splitlines()
summary_idx = next(i for i, line in enumerate(lines) if line.startswith("rec:summary "))
end_idx = lines.index("rec:main_end")
m = re.match(r"^rec:summary calls=(\d+) align_bad=0 ctor=1 trunc=0 hash=0x([0-9a-f]{16})$", lines[summary_idx])
if not m:
    sys.stderr.write("check_c_side: summary format mismatch\n")
    sys.exit(1)
want_calls = int(m.group(1))
want_hash = int(m.group(2), 16)
body_lines = lines[summary_idx + 1 : end_idx]
if len(body_lines) != want_calls:
    sys.stderr.write(f"check_c_side: log line count {len(body_lines)} != calls {want_calls}\n")
    sys.exit(1)
body_bytes = ("\n".join(body_lines) + "\n").encode("ascii")
h = 14695981039346656037
for b in body_bytes:
    h ^= b
    h = (h * 1099511628211) & 0xFFFFFFFFFFFFFFFF
if h != want_hash:
    sys.stderr.write(f"check_c_side: body hash 0x{h:016x} != summary 0x{want_hash:016x}\n")
    sys.exit(1)
required = [
    "i8 -128",
    "i8 127",
    "u8 0",
    "u8 255",
    "i16 -32768",
    "i16 32767",
    "u16 0",
    "u16 65535",
    "i32 -2147483648",
    "i32 2147483647",
    "u32 0",
    "u32 4294967295",
    "i64 -9223372036854775808",
    "i64 9223372036854775807",
    "u64 0",
    "u64 18446744073709551615",
    "ptr_roundtrip nonnull=1",
    "ptr_roundtrip nonnull=0",
    "var_mix tag=spill ni=9 nf=10 i1 i2 i3 i4 i5 i6 i7 i8 i9 f0.50 f1.00 f1.50 f2.00 f2.50 f3.00 f3.50 f4.00 f4.50 f5.00 s=ok",
    "dirty_bool 0",
    "dirty_bool 1",
    "dirty_u32 4026531845",
]
body_set = set(body_lines)
for item in required:
    if item not in body_set:
        sys.stderr.write(f"check_c_side: missing log line: {item}\n")
        sys.exit(1)
PY

EXIT_RC=0
timeout -k 5 30 $RUNNER "$OUT/c_check" exit7 > "$OUT/c_exit.out" || EXIT_RC=$?
[ "$EXIT_RC" -eq 7 ] || { echo "check_c_side: rec_exit(7) exited $EXIT_RC" >&2; exit 1; }
if grep -q '^rec:dtor$' "$OUT/c_exit.out"; then
    echo "check_c_side: rec_exit unexpectedly ran destructor" >&2
    exit 1
fi

echo "check_c_side: ok"
grep '^rec:summary' "$OUT/c_check.out"
