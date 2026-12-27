#!/bin/sh
set -eu
CALLER="$PWD"
cd "$(dirname "$0")/../.."
ROOT="$PWD"
OUT="$ROOT/target/c-call-gate"
rm -rf "$OUT"
mkdir -p "$OUT/lib" "$OUT/bin" "$OUT/src"

fail() {
  echo "c-call-gate: $*" >&2
  exit 1
}

if [ -n "${STAVE_STAGE1_BIN:-}" ]; then
  case "$STAVE_STAGE1_BIN" in /*) S1="$STAVE_STAGE1_BIN" ;; *) S1="$CALLER/$STAVE_STAGE1_BIN" ;; esac
  [ -x "$S1" ] || fail "STAVE_STAGE1_BIN is not executable: $STAVE_STAGE1_BIN"
else
  S1="$OUT/stage1"
  seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
  PATH="/bin:/usr/bin" STAVE_STD_DIR="$ROOT" timeout -k 5 1800 "$seed" build "$ROOT/compiler" -o "$S1" >"$OUT/build-stage1.log" 2>&1 || {
    tail -n 60 "$OUT/build-stage1.log" >&2
    exit 1
  }
fi
export STAVE_STD_DIR="$ROOT"
export XDG_CACHE_HOME="$ROOT/target/stave-cache"

CC=${CC:-gcc}
command -v "$CC" >/dev/null 2>&1 || fail "gcc is required"
command -v readelf >/dev/null 2>&1 || fail "readelf is required"
command -v python3 >/dev/null 2>&1 || fail "python3 is required"

CCALL_OUT="$OUT/lib" timeout -k 5 300 sh "$ROOT/tests/ccall/check_c_side.sh" >"$OUT/c_side.log" 2>&1 || {
  tail -n 60 "$OUT/c_side.log" >&2
  fail "check_c_side.sh failed"
}

cat >"$OUT/lib/helper.c" <<'EOF'
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static void on_exit_marker(void) {
    fprintf(stderr, "helper:atexit\n");
}

__attribute__((destructor))
static void on_dtor_marker(void) {
    fprintf(stderr, "helper:dtor\n");
}

void helper_register_atexit(void) {
    atexit(on_exit_marker);
}

int helper_recurse(int n) {
    volatile char pad[4096];
    pad[0] = (char)n;
    if (n == -1) {
        return (int)pad[0];
    }
    return helper_recurse(n + 1) + (int)pad[0];
}
EOF
"$CC" -shared -fPIC -O2 -Wall -Wextra -Werror -o "$OUT/lib/libhelper.so" "$OUT/lib/helper.c"

check_dynamic_elf() {
  _bin=$1
  _want_needed=$2
  _want_imps=$3
  readelf -dW "$_bin" >"$OUT/dyn.txt"
  readelf --dyn-syms -W "$_bin" >"$OUT/dynsym.txt"
  _needed=$(sed -n 's/.*(NEEDED).*\[\(.*\)\].*/\1/p' "$OUT/dyn.txt" | LC_ALL=C sort | tr '\n' ' ')
  [ "$_needed" = "$_want_needed" ] || fail "$(basename "$_bin"): NEEDED got '$_needed' want '$_want_needed'"
  _imps=$(awk '$1 ~ /^[0-9]+:$/ && $7 == "UND" && $8 != "" { print $8 }' "$OUT/dynsym.txt" | LC_ALL=C sort | tr '\n' ' ')
  [ "$_imps" = "$_want_imps" ] || fail "$(basename "$_bin"): GOT imports got '$_imps' want '$_want_imps'"
}

check_slot_page_isolated() {
  _bin=$1
  readelf -sW "$_bin" >"$OUT/sym.txt"
  python3 - "$OUT/sym.txt" "$_bin" <<'PY'
import sys

syms = []
slot_addr = None
slot_size = None
for line in open(sys.argv[1]):
    parts = line.split()
    if len(parts) < 8 or not parts[0].endswith(":"):
        continue
    try:
        addr = int(parts[1], 16)
        size = int(parts[2], 0)
    except ValueError:
        continue
    name = parts[7]
    if name == "__stave_c_slots":
        slot_addr = addr
        slot_size = size
    elif addr != 0 and parts[3] == "OBJECT" and parts[6] != "UND":
        syms.append((name, addr, size if size > 0 else 1))
if slot_addr is None:
    sys.stderr.write(f"missing __stave_c_slots in {sys.argv[2]}\n")
    sys.exit(1)
if slot_addr % 4096 != 0 or slot_size % 4096 != 0 or slot_size == 0:
    sys.stderr.write(f"__stave_c_slots not page aligned/padded: addr=0x{slot_addr:x} size={slot_size}\n")
    sys.exit(1)
lo, hi = slot_addr, slot_addr + slot_size
for name, addr, size in syms:
    if addr < hi and addr + size > lo:
        sys.stderr.write(f"symbol {name} [0x{addr:x}, 0x{addr+size:x}) shares slot page [0x{lo:x}, 0x{hi:x})\n")
        sys.exit(1)
PY
}

get_slot_addr() {
  _bin=$1
  readelf -sW "$_bin" | awk '$8 == "__stave_c_slots" { print $2 }'
}

mkdir -p "$OUT/src/slotro/src"
cat >"$OUT/src/slotro/stave.toml" <<'EOF'
name = "slotro"
kind = "bin"
EOF
cat >"$OUT/src/slotro/src/main.stv" <<'EOF'
import std.env;
import std.io;
import std.mem;

unsafe("libc.h") extern "C" {
    fn getenv(name: *const u8) -> *const u8 without(alloc, io, lock, block);
}

fn parse_hex(s: &str) -> usize {
    let b = mem.str_bytes(s);
    let mut v: usize = 0;
    for i in 0..b.len() {
        let c = b[i];
        let mut d: usize = 0;
        if c >= 48 && c <= 57 {
            d = (c - 48) as usize;
        } else if c >= 97 && c <= 102 {
            d = (c - 87) as usize;
        } else if c >= 65 && c <= 70 {
            d = (c - 55) as usize;
        } else {
            return v;
        }
        v = v * 16 + d;
    }
    return v;
}

fn main() -> i32 {
    let _ = unsafe("getenv reads static NUL string") getenv(mem.slice_ptr(mem.str_bytes("PATH\0")));
    let mut addr: usize = 0;
    match env.arg(1) {
        Option.Some(a) => {
            addr = parse_hex(a.as_str());
        }
        Option.None => {
            io.eprint("missing slot addr\n");
            return 2;
        }
    }
    unsafe("intentional write to protected slot page") {
        *(addr as *mut usize) = 0;
    }
    return 0;
}
EOF

mkdir -p "$OUT/src/libc_test/src"
cat >"$OUT/src/libc_test/stave.toml" <<'EOF'
name = "libc_test"
kind = "bin"
EOF
cat >"$OUT/src/libc_test/src/main.stv" <<'EOF'
import std.io;
import std.mem;

unsafe("libc stdio.h and stdlib.h") extern "C" {
    fn printf(fmt: *const u8, ...) -> i32 without(alloc, lock, block);
    fn realpath(path: *const u8, resolved: *mut u8) -> *mut u8 without(lock, block);
    fn free(p: *mut u8) without(io, lock, block);
    fn getenv(name: *const u8) -> *const u8 without(alloc, io, lock, block);
}

fn cstr_eq(p: *const u8, want: &str) -> bool {
    let wb = mem.str_bytes(want);
    for i in 0..wb.len() {
        let ch = unsafe("p is a NUL-terminated C string") *((p as usize + i) as *const u8);
        if ch != wb[i] { return false; }
    }
    let end = unsafe("p is a NUL-terminated C string") *((p as usize + wb.len()) as *const u8);
    return end == 0;
}

fn main() -> i32 {
    let ev = unsafe("static NUL string") getenv(mem.slice_ptr(mem.str_bytes("STAVE_CCALL_ENV\0")));
    if (ev as usize) == 0 {
        io.eprint("getenv returned null\n");
        return 1;
    }
    if !cstr_eq(ev, "ok-value-42") {
        io.eprint("getenv mismatch\n");
        return 2;
    }
    let rp = unsafe("static NUL string and null buffer") realpath(mem.slice_ptr(mem.str_bytes("/usr\0")), 0usize as *mut u8);
    if (rp as usize) == 0 {
        io.eprint("realpath returned null\n");
        return 3;
    }
    let ok = cstr_eq(rp as *const u8, "/usr");
    unsafe("rp was allocated by realpath") {
        free(rp);
    }
    if !ok {
        io.eprint("realpath mismatch\n");
        return 4;
    }
    let _ = unsafe("printf format matches arguments") printf(mem.slice_ptr(mem.str_bytes("env=%s rp=%s n=%d f=%.1f\0")), ev, mem.slice_ptr(mem.str_bytes("/usr\0")), 7i32, 2.5f64);
    return 0;
}
EOF

mkdir -p "$OUT/src/zlib_test/src"
cat >"$OUT/src/zlib_test/stave.toml" <<'EOF'
name = "zlib_test"
kind = "bin"

[target.x86_64-linux.link]
z = "libz.so.1"
EOF
cat >"$OUT/src/zlib_test/src/z.stv" <<'EOF'
unsafe("zlib.h") extern "C" {
    fn crc32(crc: u64, buf: *const u8, len: u32) -> u64 without(alloc, io, lock, block);
    fn compress(dest: *mut u8, dest_len: *mut u64, source: *const u8, source_len: u64) -> i32 without(alloc, io, lock, block);
    fn uncompress(dest: *mut u8, dest_len: *mut u64, source: *const u8, source_len: u64) -> i32 without(alloc, io, lock, block);
}

pub unsafe("buf is valid for len bytes")
fn z_crc32(crc: u64, buf: *const u8, len: u32) -> u64 {
    return unsafe("forwarded") crc32(crc, buf, len);
}

pub unsafe("dest and source buffers are valid")
fn z_compress(dest: *mut u8, dest_len: *mut u64, source: *const u8, source_len: u64) -> i32 {
    return unsafe("forwarded") compress(dest, dest_len, source, source_len);
}

pub unsafe("dest and source buffers are valid")
fn z_uncompress(dest: *mut u8, dest_len: *mut u64, source: *const u8, source_len: u64) -> i32 {
    return unsafe("forwarded") uncompress(dest, dest_len, source, source_len);
}
EOF
cat >"$OUT/src/zlib_test/src/main.stv" <<'EOF'
import z;
import std.io;
import std.mem;

fn main() -> i32 {
    let msg = mem.str_bytes("hello stave zlib ccall hello stave zlib ccall hello stave zlib ccall");
    let crc = unsafe("msg is valid for msg.len()") z.z_crc32(0u64, mem.slice_ptr(msg), msg.len() as% u32);
    let mut comp = [0u8; 256];
    let mut comp_len: u64 = 256;
    let rc1 = unsafe("comp holds 256 bytes and msg holds msg.len()") z.z_compress(mem.slice_ptr_mut(&mut comp), &mut comp_len as *mut u64, mem.slice_ptr(msg), msg.len() as u64);
    if rc1 != 0 {
        io.eprint("compress failed\n");
        return 1;
    }
    let mut out = [0u8; 256];
    let mut out_len: u64 = 256;
    let rc2 = unsafe("out holds 256 bytes and comp holds comp_len") z.z_uncompress(mem.slice_ptr_mut(&mut out), &mut out_len as *mut u64, mem.slice_ptr(&comp), comp_len);
    if rc2 != 0 || (out_len as usize) != msg.len() {
        io.eprint("uncompress failed\n");
        return 2;
    }
    for i in 0..msg.len() {
        if out[i] != msg[i] {
            io.eprint("roundtrip mismatch\n");
            return 3;
        }
    }
    io.print(f"crc={crc}\n");
    return 0;
}
EOF

mkdir -p "$OUT/src/mt_test/src"
cat >"$OUT/src/mt_test/stave.toml" <<'EOF'
name = "mt_test"
kind = "bin"

[target.x86_64-linux.link]
z = "libz.so.1"
EOF
cat >"$OUT/src/mt_test/src/z.stv" <<'EOF'
unsafe("zlib.h") extern "C" {
    fn crc32(crc: u64, buf: *const u8, len: u32) -> u64 without(alloc, io, lock, block);
}

pub unsafe("buf is valid for len bytes")
fn z_crc32(crc: u64, buf: *const u8, len: u32) -> u64 {
    return unsafe("forwarded") crc32(crc, buf, len);
}
EOF
cat >"$OUT/src/mt_test/src/main.stv" <<'EOF'
import z;
import std.io;
import std.mem;
import std.thread;

fn check_worker(data: &[u8], want: u64, out: &mut u64) {
    let mut ok: u64 = 1;
    for _i in 0..500usize {
        let got = unsafe("data valid") z.z_crc32(0u64, mem.slice_ptr(data), data.len() as% u32);
        if got != want { ok = 0; }
    }
    *out = ok;
}

fn main() -> i32 {
    let data = mem.str_bytes("concurrent ccall crc32 payload");
    let want = unsafe("data valid") z.z_crc32(0u64, mem.slice_ptr(data), data.len() as% u32);
    let mut res = [0u64; 4];
    thread.par_for_mut(&mut res, fn(_i: usize, r: &mut u64) { check_worker(data, want, r); });
    for t in 0..4usize {
        if res[t] != 1 {
            io.eprint("thread mismatch\n");
            return 1;
        }
    }
    io.print("mt:ok\n");
    return 0;
}
EOF

mkdir -p "$OUT/src/test_pkg/src"
cat >"$OUT/src/test_pkg/stave.toml" <<'EOF'
name = "ctest"
kind = "bin"

[target.x86_64-linux.link]
z = "libz.so.1"
EOF
cat >"$OUT/src/test_pkg/src/z.stv" <<'EOF'
unsafe("zlib.h") extern "C" {
    fn crc32(crc: u64, buf: *const u8, len: u32) -> u64 without(alloc, io, lock, block);
}

pub unsafe("buf is valid for len bytes")
fn z_crc32(crc: u64, buf: *const u8, len: u32) -> u64 {
    return unsafe("forwarded") crc32(crc, buf, len);
}
EOF
cat >"$OUT/src/test_pkg/src/main.stv" <<'EOF'
import z;
import std.debug;
import std.mem;

test fn crc32_matches() {
    let data = mem.str_bytes("123456789");
    let c = unsafe("data valid") z.z_crc32(0u64, mem.slice_ptr(data), data.len() as% u32);
    debug.assert(c == 0xcbf43926u64, "crc32 of 123456789");
}

fn main() -> i32 {
    return 0;
}
EOF

mkdir -p "$OUT/src/panic_test/src"
cat >"$OUT/src/panic_test/stave.toml" <<'EOF'
name = "panic_test"
kind = "bin"

[target.x86_64-linux.link]
helper = "libhelper.so"
EOF
cat >"$OUT/src/panic_test/src/helper.stv" <<'EOF'
unsafe("helper.c") extern "C" {
    fn helper_register_atexit() without(alloc, io, lock, block);
}

pub fn reg_atexit() {
    unsafe("helper_register_atexit takes no args") { helper_register_atexit(); }
}
EOF
cat >"$OUT/src/panic_test/src/main.stv" <<'EOF'
import helper;
import std.debug;
import std.mem;

unsafe("libc stdio.h") extern "C" {
    fn printf(fmt: *const u8, ...) -> i32 without(alloc, lock, block);
}

fn main() -> i32 {
    helper.reg_atexit();
    let _ = unsafe("printf format matches") printf(mem.slice_ptr(mem.str_bytes("buffered-before-panic\0")));
    debug.assert(false, "boom");
    return 0;
}
EOF

mkdir -p "$OUT/src/overflow_test/src"
cat >"$OUT/src/overflow_test/stave.toml" <<'EOF'
name = "overflow_test"
kind = "bin"

[target.x86_64-linux.link]
helper = "libhelper.so"
EOF
cat >"$OUT/src/overflow_test/src/helper.stv" <<'EOF'
unsafe("helper.c") extern "C" {
    fn helper_recurse(n: i32) -> i32 without(alloc, io, lock, block);
}

pub fn recurse(n: i32) -> i32 {
    return unsafe("helper_recurse intentionally overflows stack") helper_recurse(n);
}
EOF
cat >"$OUT/src/overflow_test/src/main.stv" <<'EOF'
import helper;

fn main() -> i32 {
    return helper.recurse(0);
}
EOF

mkdir -p "$OUT/src/missing_lib/src"
cat >"$OUT/src/missing_lib/stave.toml" <<'EOF'
name = "missing_lib"
kind = "bin"

[target.x86_64-linux.link]
nope = "libmissing_does_not_exist.so.99"
EOF
cat >"$OUT/src/missing_lib/src/nope.stv" <<'EOF'
unsafe("missing") extern "C" {
    fn nope_fn() without(alloc, io, lock, block);
}

pub fn call_nope() {
    unsafe("unreachable") { nope_fn(); }
}
EOF
cat >"$OUT/src/missing_lib/src/main.stv" <<'EOF'
import nope;

fn main() -> i32 {
    nope.call_nope();
    return 0;
}
EOF

mkdir -p "$OUT/src/missing_fn/src"
cat >"$OUT/src/missing_fn/stave.toml" <<'EOF'
name = "missing_fn"
kind = "bin"

[target.x86_64-linux.link]
z = "libz.so.1"
EOF
cat >"$OUT/src/missing_fn/src/z.stv" <<'EOF'
unsafe("missing") extern "C" {
    fn stave_missing_sym_one() without(alloc, io, lock, block);
    fn stave_missing_sym_two() without(alloc, io, lock, block);
}

pub fn call_missing() {
    unsafe("unreachable") {
        stave_missing_sym_one();
        stave_missing_sym_two();
    }
}
EOF
cat >"$OUT/src/missing_fn/src/main.stv" <<'EOF'
import z;

fn main() -> i32 {
    z.call_missing();
    return 0;
}
EOF

mkdir -p "$OUT/src/lib_refuse/src"
cat >"$OUT/src/lib_refuse/stave.toml" <<'EOF'
name = "lib_refuse"
kind = "lib"
EOF
cat >"$OUT/src/lib_refuse/src/lib.stv" <<'EOF'
import std.mem;

unsafe("libc.h") extern "C" {
    fn getenv(name: *const u8) -> *const u8 without(alloc, io, lock, block);
}

pub extern "C" fn use_it() -> usize {
    return unsafe("getenv") getenv(mem.slice_ptr(mem.str_bytes("PATH\0"))) as usize;
}
EOF

mkdir -p "$OUT/src/shadow_exp/src"
cat >"$OUT/src/shadow_exp/stave.toml" <<'EOF'
name = "shadow_exp"
kind = "bin"

[target.x86_64-linux.link]
imp = "libnope_unused.so.1"
EOF
cat >"$OUT/src/shadow_exp/src/imp.stv" <<'EOF'
unsafe("shadow") extern "C" {
    fn my_shadow_fn(x: i32) -> i32 without(alloc, io, lock, block);
}

pub fn call_shadow(x: i32) -> i32 {
    return unsafe("shadowed by export") my_shadow_fn(x);
}
EOF
cat >"$OUT/src/shadow_exp/src/main.stv" <<'EOF'
import imp;

pub extern "C" fn my_shadow_fn(x: i32) -> i32 {
    return x + 1;
}

fn main() -> i32 {
    let v = imp.call_shadow(41);
    return if v == 42 then 0 else 1;
}
EOF

WANT_CRC=$(python3 -c 'import zlib; print(zlib.crc32(b"hello stave zlib ccall hello stave zlib ccall hello stave zlib ccall"))')
HAVE_ZLIB=0
if python3 -c 'import ctypes; ctypes.CDLL("libz.so.1")' 2>/dev/null; then
  HAVE_ZLIB=1
else
  echo "c-call-gate: libz.so.1 not found, skipping zlib/mt/test checks"
fi

rc=0
timeout -k 5 120 "$S1" build "$OUT/src/lib_refuse" -o "$OUT/bin/lib_refuse.o" >"$OUT/lib_refuse.log" 2>&1 || rc=$?
[ "$rc" -eq 2 ] || fail "kind=lib with import returned $rc, want 2: $(cat "$OUT/lib_refuse.log")"

for mode in debug release; do
  flag=""
  [ "$mode" = release ] && flag="--release"
  echo "c-call-gate: mode=$mode"

  timeout -k 5 300 "$S1" build "$ROOT/tests/ccall/pkg" $flag -o "$OUT/bin/ccall_$mode" >"$OUT/build.log" 2>&1 || {
    tail -n 60 "$OUT/build.log" >&2
    fail "build ccall ($mode) failed"
  }
  check_dynamic_elf "$OUT/bin/ccall_$mode" "libc.so.6 librec.so " "__libc_start_main dlerror dlsym "
  check_slot_page_isolated "$OUT/bin/ccall_$mode"
  LD_LIBRARY_PATH="$OUT/lib" timeout -k 5 60 "$OUT/bin/ccall_$mode" >"$OUT/ccall_$mode.out" 2>"$OUT/ccall_$mode.err" || {
    cat "$OUT/ccall_$mode.err" >&2
    fail "run ccall ($mode) failed"
  }
  [ "$(head -n 1 "$OUT/ccall_$mode.out")" = "rec:ctor" ] || fail "ccall ($mode): missing rec:ctor"
  [ "$(sed -n '2p' "$OUT/ccall_$mode.out")" = "rec:main_start" ] || fail "ccall ($mode): missing rec:main_start"
  [ "$(tail -n 2 "$OUT/ccall_$mode.out" | head -n 1)" = "rec:main_end" ] || fail "ccall ($mode): missing rec:main_end"
  [ "$(tail -n 1 "$OUT/ccall_$mode.out")" = "rec:dtor" ] || fail "ccall ($mode): missing rec:dtor"
  grep -q '^rec:summary calls=85 align_bad=0 ctor=1 trunc=0 hash=0x' "$OUT/ccall_$mode.out" || fail "ccall ($mode): bad summary: $(grep '^rec:summary' "$OUT/ccall_$mode.out" || true)"

  erc=0
  LD_LIBRARY_PATH="$OUT/lib" timeout -k 5 30 "$OUT/bin/ccall_$mode" exit7 >"$OUT/ccall_exit_$mode.out" 2>&1 || erc=$?
  [ "$erc" -eq 7 ] || fail "ccall exit7 ($mode): got $erc want 7"
  ! grep -q '^rec:dtor$' "$OUT/ccall_exit_$mode.out" || fail "ccall exit7 ($mode): dtor ran"

  timeout -k 5 300 "$S1" build "$OUT/src/slotro" $flag -o "$OUT/bin/slotro_$mode" >"$OUT/build.log" 2>&1 || {
    tail -n 60 "$OUT/build.log" >&2
    fail "build slotro ($mode) failed"
  }
  check_slot_page_isolated "$OUT/bin/slotro_$mode"
  SADDR=$(get_slot_addr "$OUT/bin/slotro_$mode")
  [ -n "$SADDR" ] || fail "slotro ($mode): no __stave_c_slots"
  src_rc=0
  timeout -k 5 30 "$OUT/bin/slotro_$mode" "$SADDR" >"$OUT/slotro_$mode.out" 2>"$OUT/slotro_$mode.err" || src_rc=$?
  [ "$src_rc" -eq 139 ] || fail "slotro ($mode): expected SIGSEGV (139), got $src_rc"

  timeout -k 5 300 "$S1" build "$OUT/src/libc_test" $flag -o "$OUT/bin/libc_$mode" >"$OUT/build.log" 2>&1 || {
    tail -n 60 "$OUT/build.log" >&2
    fail "build libc_test ($mode) failed"
  }
  check_dynamic_elf "$OUT/bin/libc_$mode" "libc.so.6 " "__libc_start_main dlerror dlsym "
  LOUT=$(STAVE_CCALL_ENV="ok-value-42" timeout -k 5 30 "$OUT/bin/libc_$mode")
  [ "$LOUT" = "env=ok-value-42 rp=/usr n=7 f=2.5" ] || fail "libc_test ($mode): got '$LOUT'"

  if [ "$HAVE_ZLIB" -eq 1 ]; then
    timeout -k 5 300 "$S1" build "$OUT/src/zlib_test" $flag -o "$OUT/bin/zlib_$mode" >"$OUT/build.log" 2>&1 || {
      tail -n 60 "$OUT/build.log" >&2
      fail "build zlib_test ($mode) failed"
    }
    check_dynamic_elf "$OUT/bin/zlib_$mode" "libc.so.6 libz.so.1 " "__libc_start_main dlerror dlsym "
    ZOUT=$(timeout -k 5 30 "$OUT/bin/zlib_$mode")
    [ "$ZOUT" = "crc=$WANT_CRC" ] || fail "zlib_test ($mode): got '$ZOUT' want 'crc=$WANT_CRC'"

    timeout -k 5 300 "$S1" build "$OUT/src/mt_test" $flag -o "$OUT/bin/mt_$mode" >"$OUT/build.log" 2>&1 || {
      tail -n 60 "$OUT/build.log" >&2
      fail "build mt_test ($mode) failed"
    }
    MOUT=$(timeout -k 5 60 "$OUT/bin/mt_$mode")
    [ "$MOUT" = "mt:ok" ] || fail "mt_test ($mode): got '$MOUT'"

    timeout -k 5 300 "$S1" test "$OUT/src/test_pkg" $flag >"$OUT/test_$mode.out" 2>&1 || {
      cat "$OUT/test_$mode.out" >&2
      fail "stave test ($mode) failed"
    }
    grep -q 'test fns: 1 passed, 0 failed, 0 not run' "$OUT/test_$mode.out" || fail "stave test ($mode): unexpected output: $(cat "$OUT/test_$mode.out")"
  fi

  timeout -k 5 300 "$S1" build "$OUT/src/panic_test" $flag -o "$OUT/bin/panic_$mode" >"$OUT/build.log" 2>&1 || {
    tail -n 60 "$OUT/build.log" >&2
    fail "build panic_test ($mode) failed"
  }
  prc=0
  LD_LIBRARY_PATH="$OUT/lib" timeout -k 5 30 "$OUT/bin/panic_$mode" >"$OUT/panic_$mode.out" 2>"$OUT/panic_$mode.err" || prc=$?
  [ "$prc" -eq 101 ] || fail "panic_test ($mode): exit $prc want 101"
  [ ! -s "$OUT/panic_$mode.out" ] || fail "panic_test ($mode): buffered stdout flushed: $(cat "$OUT/panic_$mode.out")"
  ! grep -q 'helper:atexit\|helper:dtor' "$OUT/panic_$mode.err" || fail "panic_test ($mode): cleanup ran: $(cat "$OUT/panic_$mode.err")"

  timeout -k 5 300 "$S1" build "$OUT/src/overflow_test" $flag -o "$OUT/bin/overflow_$mode" >"$OUT/build.log" 2>&1 || {
    tail -n 60 "$OUT/build.log" >&2
    fail "build overflow_test ($mode) failed"
  }
  orc=0
  LD_LIBRARY_PATH="$OUT/lib" timeout -k 5 30 "$OUT/bin/overflow_$mode" >"$OUT/overflow_$mode.out" 2>"$OUT/overflow_$mode.err" || orc=$?
  [ "$orc" -eq 101 ] || fail "overflow_test ($mode): exit $orc want 101"
  grep -q 'StackOverflow' "$OUT/overflow_$mode.err" || fail "overflow_test ($mode): missing StackOverflow: $(cat "$OUT/overflow_$mode.err")"
  grep -q '<unknown>:0:0 in <unknown>' "$OUT/overflow_$mode.err" || fail "overflow_test ($mode): blamed a Stave fn: $(cat "$OUT/overflow_$mode.err")"

  timeout -k 5 300 "$S1" build "$OUT/src/missing_lib" $flag -o "$OUT/bin/missing_lib_$mode" >"$OUT/build.log" 2>&1 || {
    tail -n 60 "$OUT/build.log" >&2
    fail "build missing_lib ($mode) failed"
  }
  mlrc=0
  timeout -k 5 30 "$OUT/bin/missing_lib_$mode" >"$OUT/ml_$mode.out" 2>"$OUT/ml_$mode.err" || mlrc=$?
  [ "$mlrc" -eq 127 ] || fail "missing_lib ($mode): exit $mlrc want 127"

  timeout -k 5 300 "$S1" build "$OUT/src/missing_fn" $flag -o "$OUT/bin/missing_fn_$mode" >"$OUT/build.log" 2>&1 || {
    tail -n 60 "$OUT/build.log" >&2
    fail "build missing_fn ($mode) failed"
  }
  mfrc=0
  timeout -k 5 30 "$OUT/bin/missing_fn_$mode" >"$OUT/mf_$mode.out" 2>"$OUT/mf_$mode.err" || mfrc=$?
  [ "$mfrc" -eq 127 ] || fail "missing_fn ($mode): exit $mfrc want 127"
  grep -qxF 'error: C function "stave_missing_sym_one" not found (module z, library libz.so.1)' "$OUT/mf_$mode.err" || fail "missing_fn ($mode): bad msg: $(cat "$OUT/mf_$mode.err")"
  grep -qxF 'error: C function "stave_missing_sym_two" not found (module z, library libz.so.1)' "$OUT/mf_$mode.err" || fail "missing_fn ($mode): bad msg: $(cat "$OUT/mf_$mode.err")"

  timeout -k 5 300 "$S1" build "$OUT/src/shadow_exp" $flag -o "$OUT/bin/shadow_$mode" >"$OUT/build.log" 2>&1 || {
    tail -n 60 "$OUT/build.log" >&2
    fail "build shadow_exp ($mode) failed"
  }
  ! readelf -dW "$OUT/bin/shadow_$mode" | grep -q 'libnope_unused' || fail "shadow_exp ($mode): unused library in DT_NEEDED"
  timeout -k 5 30 "$OUT/bin/shadow_$mode" || fail "shadow_exp ($mode): runtime check failed"
done

echo "c-call-gate: ok"
