#!/bin/sh
set -eu

if [ "$#" -ne 4 ]; then
    echo "usage: $0 IRCODE STAVE STD_DIR GENERATED_FILE" >&2
    exit 2
fi

IRCODE="$1"
STAVE="$2"
STD_DIR="$3"
GENERATED_FILE="$4"

WORK="$STD_DIR/target/extracted-check"

cleanup() {
    if [ -d "$WORK" ]; then
        find "$WORK" \( -type f -o -type l \) -exec rm -f {} +
        find "$WORK" -depth -type d -exec rmdir {} +
    fi
}
trap cleanup EXIT

cleanup
mkdir -p "$WORK/probe/src" "$WORK/dump"

cat > "$WORK/probe/stave.toml" <<'EOF'
name = "stave_std_ir_probe"
kind = "bin"

[dependencies]
ir = { path = "../../../compiler/ir" }
EOF

cat > "$WORK/probe/src/main.stv" <<'EOF'
import ir.bytes;
import ir.vtypes;
import ir.wcheck;
import std.math;
import std.mem;
import std.string;

pub fn main() -> i32 {
    let _ = math.abs_diff_i32(-5i32, 3i32);
    let _ = math.abs_diff_i64(-5i64, 3i64);
    let _ = math.abs_diff_u32(10u32, 3u32);
    let _ = math.abs_diff_u64(10u64, 3u64);
    let _ = math.abs_diff_usize(10usize, 3usize);

    let _ = mem.align_to(13usize, 8usize);
    let _ = string.is_ascii_digit(48u8);
    let _ = string.is_ascii_alpha(65u8);
    let _ = string.is_ascii_whitespace(32u8);
    let _ = string.is_ascii_hexdigit(65u8);
    let _ = string.is_ascii_alphanumeric(97u8);

    let _ = vtypes.is_char(0u64, 65u64);
    let _ = vtypes.valid_lanes(8u32);
    let _ = vtypes.to_bits_width(12u32);
    let _ = vtypes.cast_kind(56u16);
    let _ = vtypes.digits(0u32);

    let _ = bytes.is_alpha(65u8);
    let _ = bytes.is_digit(48u8);
    let _ = bytes.is_lower_hex(97u8);
    let _ = bytes.is_ws_byte(32u8);
    let _ = bytes.is_word_byte(95u8);
    let _ = wcheck.int_width(2u32);
    return 0;
}
EOF

STAVE_STD_DIR="$STD_DIR" "$STAVE" check "$WORK/probe" --target x86_64-linux --release --dump=ir --dump-dir "$WORK/dump"

"$IRCODE" --module staveStdIr "$WORK/dump/ir.txt" \
    std.math.abs_diff_i32 \
    std.math.abs_diff_i64 \
    std.math.abs_diff_u32 \
    std.math.abs_diff_u64 \
    std.math.abs_diff_usize \
    std.mem.align_to \
    std.string.is_ascii_digit \
    std.string.is_ascii_alpha \
    std.string.is_ascii_whitespace \
    std.string.is_ascii_hexdigit \
    std.string.is_ascii_alphanumeric \
    ir.vtypes.is_char \
    ir.vtypes.valid_lanes \
    ir.vtypes.to_bits_width \
    ir.vtypes.cast_kind \
    ir.vtypes.digits \
    ir.bytes.is_alpha \
    ir.bytes.is_digit \
    ir.bytes.is_lower_hex \
    ir.bytes.is_ws_byte \
    ir.bytes.is_word_byte \
    ir.wcheck.int_width \
    > "$WORK/StaveStdIr.lean"

if ! cmp -s "$GENERATED_FILE" "$WORK/StaveStdIr.lean"; then
    diff -u "$GENERATED_FILE" "$WORK/StaveStdIr.lean" || true
    exit 1
fi
