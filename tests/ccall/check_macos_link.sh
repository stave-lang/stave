#!/bin/sh
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
STAVE="${STAVE_BIN:-$ROOT/target/seed/verify/release/B}"
if [ ! -x "$STAVE" ]; then
    echo "missing stage1 binary: $STAVE" >&2
    exit 1
fi
find_tool() {
    for cand in "$@"; do
        if command -v "$cand" >/dev/null 2>&1; then
            command -v "$cand"
            return 0
        fi
    done
    echo "missing tool: $1" >&2
    exit 1
}
absent() {
    if grep "$@"; then
        echo "macos-link-gate: not allowed: grep $*" >&2
        exit 1
    fi
}
LD64=$(find_tool ld64.lld ld64.lld-19 ld64.lld-18)
OBJDUMP=$(find_tool llvm-objdump llvm-objdump-19 llvm-objdump-18)
READOBJ=$(find_tool llvm-readobj llvm-readobj-19 llvm-readobj-18)
export STAVE_LLD="${STAVE_LLD:-$(dirname -- "$LD64")}"
export STAVE_STD_DIR="$ROOT"
WORK="$ROOT/.scratch/macos-link-gate"
mkdir -p "$WORK/twolib/src" "$WORK/own/src" "$WORK/clash/src"

cat > "$WORK/hello.stv" << 'EOF'
import std.io;
fn main() -> i32 {
    io.print("hello from macos\n");
    return 7;
}
EOF

cat > "$WORK/panic.stv" << 'EOF'
import std.debug;
fn main() -> i32 {
    debug.assert(false, "boom");
    return 0;
}
EOF

cat > "$WORK/twolib/stave.toml" << 'EOF'
name = "twolib"
kind = "bin"

[target.aarch64-macos.link]
zlib = "/usr/lib/libz.1.dylib"
EOF

cat > "$WORK/twolib/src/zlib.stv" << 'EOF'
unsafe("zlib.h crc32 signature") extern "C" {
    fn crc32(c: u64, p: *const u8, n: u32) -> u64 without(alloc, io, lock, block, unsafe);
}
pub fn sum(c: u64, p: *const u8, n: u32) -> u64 without(alloc, io, lock, block) {
    return crc32(c, p, n);
}
EOF

cat > "$WORK/twolib/src/main.stv" << 'EOF'
import std.io;
import std.mem;
import zlib;
fn main() -> i32 {
    let data = mem.str_bytes("hello");
    let c = zlib.sum(0u64, mem.slice_ptr(data), data.len() as% u32);
    if c == 0 {
        io.print("zero\n");
    }
    return 0;
}
EOF

cat > "$WORK/export.stv" << 'EOF'
import std.io;
extern "C" fn write(_fd: i32, _buf: *const u8, n: usize) -> isize {
    return n as% isize;
}
fn main() -> i32 {
    io.print("printed\n");
    return 3;
}
EOF

cat > "$WORK/own/stave.toml" << 'EOF'
name = "own"
kind = "bin"

[run]
stack = "64MiB"
EOF

cat > "$WORK/own/src/main.stv" << 'EOF'
unsafe("munmap(2)") extern "C" {
    fn munmap(at: *mut u8, n: usize) -> i32;
}
rec fn down(n: u32) -> u32 {
    if n == 0 { return 0; }
    return 1 +% down(n - 1);
}
fn main() -> i32 {
    if down(3) != 3 { return 1; }
    return unsafe("munmap(2)") munmap(1usize as *mut u8, 1);
}
EOF

cat > "$WORK/clash/stave.toml" << 'EOF'
name = "clash"
kind = "bin"

[target.aarch64-macos.link]
other = "/usr/lib/libz.1.dylib"
EOF

cat > "$WORK/clash/src/other.stv" << 'EOF'
unsafe("a second library") extern "C" {
    fn munmap(at: *mut u8, n: usize) -> i32;
}
pub fn unmap() -> i32 {
    return unsafe("a second library") munmap(1usize as *mut u8, 1);
}
EOF

cat > "$WORK/clash/src/main.stv" << 'EOF'
import other;
fn main() -> i32 {
    return other.unmap();
}
EOF

"$STAVE" build "$WORK/hello.stv" --target aarch64-macos -o "$WORK/hello-dbg"
"$STAVE" build "$WORK/own" --release --target aarch64-macos -o "$WORK/own-rel"
"$STAVE" build "$WORK/hello.stv" --release --target aarch64-macos -o "$WORK/hello-rel"
"$STAVE" build "$WORK/panic.stv" --release --target aarch64-macos -o "$WORK/panic-rel"
"$STAVE" build "$ROOT/tests/ccall/pkg" --target aarch64-macos -o "$WORK/ccall-dbg"
"$STAVE" build "$ROOT/tests/ccall/pkg" --release --target aarch64-macos -o "$WORK/ccall-rel"
"$STAVE" build "$WORK/twolib" --release --target aarch64-macos -o "$WORK/twolib-rel"

set +e
STAVE_LLD=/no/such/stave-lld PATH=/empty "$STAVE" build "$WORK/hello.stv" --target aarch64-macos -o "$WORK/hello-fail" > "$WORK/miss.out" 2> "$WORK/miss.err"
mrc=$?
set -e
test "$mrc" -eq 2
grep -q "ld64.lld" "$WORK/miss.err"

set +e
"$STAVE" build "$WORK/export.stv" --target aarch64-macos -o "$WORK/export" > "$WORK/export.out" 2> "$WORK/export.err"
erc=$?
set -e
test "$erc" -eq 1
grep -q "error\[E0812\]: C symbol .write. is a system library fn that the runtime calls" "$WORK/export.err"
"$STAVE" build "$WORK/export.stv" --target aarch64-linux -o "$WORK/export-linux"

set +e
"$STAVE" build "$WORK/clash" --target aarch64-macos -o "$WORK/clash-bin" > "$WORK/clash.out" 2> "$WORK/clash.err"
crc=$?
set -e
test "$crc" -eq 1
grep -q "src/other.stv:2:8: error\[E0812\]: C symbol .munmap. is imported from two libraries" "$WORK/clash.err"

set +e
"$STAVE" build "$WORK/hello.stv" --target aarch64-macos --dump=map --dump-dir "$WORK/map" -o "$WORK/hello-map" > "$WORK/map.out" 2> "$WORK/map.err"
prc=$?
set -e
test "$prc" -eq 2
grep -q -e "--dump=map is not supported for .aarch64-macos." "$WORK/map.err"

"$OBJDUMP" --macho --private-headers "$WORK/hello-rel" > "$WORK/hello.hdr"
grep -q "platform macos" "$WORK/hello.hdr"
grep -q "minos 14.4" "$WORK/hello.hdr"
grep -q "LC_DYLD_CHAINED_FIXUPS" "$WORK/hello.hdr"
grep -q "LC_CODE_SIGNATURE" "$WORK/hello.hdr"

"$READOBJ" --symbols "$WORK/hello-rel" > "$WORK/hello.sym"
grep -q "Name: _main " "$WORK/hello.sym"
grep -q "Name: _write " "$WORK/hello.sym"
grep -q "Name: __exit " "$WORK/hello.sym"
absent "Name: __main " "$WORK/hello.sym"
absent "Name: ___exit " "$WORK/hello.sym"

"$OBJDUMP" --macho --dylibs-used "$WORK/twolib-rel" > "$WORK/twolib.dylib"
grep -q "/usr/lib/libSystem.B.dylib" "$WORK/twolib.dylib"
grep -q "/usr/lib/libz.1.dylib" "$WORK/twolib.dylib"

"$OBJDUMP" --macho --chained-fixups "$WORK/twolib-rel" > "$WORK/twolib.fix"
grep -q "lib_ordinal = 1 (libSystem)" "$WORK/twolib.fix"
grep -q "lib_ordinal = 2 (libz)" "$WORK/twolib.fix"
grep -q "(_crc32)" "$WORK/twolib.fix"
grep -q "(_write)" "$WORK/twolib.fix"
grep -q "(__exit)" "$WORK/twolib.fix"

"$OBJDUMP" --macho --dylibs-used "$WORK/ccall-rel" > "$WORK/ccall.dylib"
grep -q "/usr/lib/libSystem.B.dylib" "$WORK/ccall.dylib"
grep -q "@rpath/librec.dylib" "$WORK/ccall.dylib"

"$OBJDUMP" --macho --chained-fixups "$WORK/ccall-rel" > "$WORK/ccall.fix"
grep -q "(_mmap)" "$WORK/ccall.fix"
grep -q "(_munmap)" "$WORK/ccall.fix"
grep -q "(_mprotect)" "$WORK/ccall.fix"

for bin in hello-dbg hello-rel panic-rel ccall-dbg ccall-rel twolib-rel own-rel; do
    "$OBJDUMP" --macho -d "$WORK/$bin" > "$WORK/$bin.asm"
    absent -E "[[:space:]]svc[[:space:]]" "$WORK/$bin.asm"
    absent -i "tpidr" "$WORK/$bin.asm"
    absent -E "\bx18\b|\bw18\b" "$WORK/$bin.asm"
    grep -E "\bx28\b|\bw28\b" "$WORK/$bin.asm" > "$WORK/$bin.x28" || true
    if [ -s "$WORK/$bin.x28" ]; then
        absent -vE "mov[[:space:]]+(x0|x16), x28|mov[[:space:]]+x28, x0|(str|ldr)[[:space:]]+x28, \[sp, #0x10\]" "$WORK/$bin.x28"
    fi
done

"$OBJDUMP" --macho -d "$WORK/ccall-dbg" > "$WORK/ccall-dbg.asm"
grep -q "str[[:space:]]*w15, \[sp, #0xc\]" "$WORK/ccall-dbg.asm"
grep -q "sxtb[[:space:]]*x0, w0" "$WORK/ccall-dbg.asm"

find "$WORK" \( -type f -o -type l \) -exec rm -f {} +
find "$WORK" -depth -type d -exec rmdir {} +
echo "macos-link-gate: ok"
