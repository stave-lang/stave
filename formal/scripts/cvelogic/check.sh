#!/bin/sh
set -eu

if [ "$#" -ne 5 ]; then
    echo "usage: $0 IRCODE STAVE STD_DIR GENERATED_FILE PKG_DIR" >&2
    exit 2
fi

IRCODE="$1"
STAVE="$2"
STD_DIR="$3"
GENERATED_FILE="$4"
PKG_DIR="$5"

WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT

STAVE_STD_DIR="$STD_DIR" "$STAVE" check "$PKG_DIR" --target aarch64-linux --release --dump=ir --dump-dir "$WORK/dump"

"$IRCODE" --module cveLogicIr "$WORK/dump/ir.txt" \
    lane1.cve_2022_0492_vuln \
    lane1.cve_2022_0492_fixed \
    lane2.cve_2021_3156_vuln \
    lane2.cve_2021_3156_fixed \
    lane3.cve_2026_53217_vuln \
    lane3.cve_2026_53217_fixed \
    lane4.cve_2021_44228_vuln \
    lane4.cve_2021_44228_fixed \
    lane5.cve_2018_8611_vuln \
    lane5.cve_2018_8611_fixed \
    lane6.cve_2025_38352_vuln \
    lane6.cve_2025_38352_fixed \
    > "$WORK/Extracted.lean"

if ! cmp -s "$GENERATED_FILE" "$WORK/Extracted.lean"; then
    diff -u "$GENERATED_FILE" "$WORK/Extracted.lean" || true
    exit 1
fi
