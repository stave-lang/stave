#!/bin/sh
# End-to-end WebAssembly (`wasm32`, `wasm32+simd128`) gate:
#   - builds `stage1` and `betool` (using `STAVE_GATE_PROFILE`, default `debug`), or uses
#     `STAVE_STAGE1_BIN=PATH` / the pinned seed when `crates/stave-cli` is absent; with
#     `STAVE_STAGE1_BIN`, an executable absolute `STAVE_BETOOL_BIN` is used as betool
#   - compiles and executes standalone `.wasm` binaries in Node.js with zero host imports `{ env: {} }`:
#     1) `fn main()` program mode (debug + `--release`), plus `stage1 check`, `ir emit`, `ir build`,
#        and `betool wasm`; and the conformance run cases `tests/conformance/*/run_wasm_*.stv`
#        built for `wasm32+simd128` (debug + `--release`) and `wasm32` (debug)
#     2) `kind = "lib"` reactor mode (`wasm32` debug + `--release`, and `wasm32+simd128` scalar):
#        multiple `extern "C" fn` exports (`i32`/`u32`/`f32`/`f64`/`*const u8`/`*mut u8`),
#        `std.vec.Vec` / `alloc` / `realloc` / `dealloc` multi-MB transient buffer reuse,
#        indirect function calls, loops, switches, checked arithmetic, saturating float-to-int
#        casts (`as|`), `memory.copy` / `memory.fill`, and trap/panic buffer inspection via
#        `stave_last_panic_ptr` / `stave_last_panic_len`.
#     3) `tests/conformance/run/simd_narrow_mem.stv` (`wasm32` debug, `wasm32+simd128` debug and
#        `--release`): sub-16-byte, widening, splat, gather/scatter, and masked SIMD memory forms; the
#        program asserts every lane itself.
#     4) `tests/conformance/run/simd_half_lanes.stv` (same three builds): f16/bf16 lanes moved as bits and
#        converted to and from f32/f64 lanes, asserted bit for bit by the program.
#     5) f16/bf16 lane arithmetic: every wasm32 build refuses it with a source position and the fn it
#        is written in.
#   tools/ci-step/run.sh wasm-gate
set -eu
CALLER="$PWD"
cd "$(dirname "$0")/../.."
ROOT="$PWD"
OUT="$ROOT/target/wasm-gate"
PROFILE="${STAVE_GATE_PROFILE:-debug}"
S0="$ROOT/target/$PROFILE/stave"
S1="$OUT/stage1"
BETOOL="$OUT/betool"
NODE="${STAVE_NODE:-}"
if [ -z "$NODE" ]; then
  if [ -x /usr/bin/node ]; then
    NODE=/usr/bin/node
  else
    NODE="$(command -v node || true)"
  fi
fi
if [ -z "$NODE" ] || [ ! -x "$NODE" ]; then
  echo "wasm-gate: node binary not found (checked /usr/bin/node and PATH)" >&2
  exit 1
fi

export STAVE_STD_DIR="$ROOT"
rm -rf "$OUT"
mkdir -p "$OUT/prog/src" "$OUT/reactor/src"

if [ -n "${STAVE_STAGE1_BIN:-}" ]; then
  case "$STAVE_STAGE1_BIN" in /*) S1="$STAVE_STAGE1_BIN" ;; *) S1="$CALLER/$STAVE_STAGE1_BIN" ;; esac
  if [ ! -x "$S1" ]; then
    echo "wasm-gate: STAVE_STAGE1_BIN is not executable: $STAVE_STAGE1_BIN" >&2
    exit 2
  fi
  if [ -x "${STAVE_BETOOL_BIN:-}" ]; then cp "$STAVE_BETOOL_BIN" "$BETOOL"
  else timeout 1800 "$S1" build "$ROOT/compiler/betool" -o "$BETOOL" > "$OUT/build-betool.log" 2>&1 || {
    cat "$OUT/build-betool.log" >&2
    exit 1
  }; fi
elif [ ! -d "$ROOT/crates/stave-cli" ]; then
  seed=$(sh "$ROOT/tools/ci-step/seed.sh" fetch) || exit 1
  PATH="/bin:/usr/bin" STAVE_STD_DIR="$ROOT" timeout 1800 "$seed" build "$ROOT/compiler" -o "$S1" > "$OUT/build-stage1.log" 2>&1 || {
    cat "$OUT/build-stage1.log" >&2
    exit 1
  }
  timeout 1800 "$S1" build "$ROOT/compiler/betool" -o "$BETOOL" > "$OUT/build-betool.log" 2>&1 || {
    cat "$OUT/build-betool.log" >&2
    exit 1
  }
else
  if [ "$PROFILE" = release ]; then
    cargo build -q --locked --release -p stave-cli
  else
    cargo build -q --locked -p stave-cli
  fi

  timeout 1800 "$S0" build "$ROOT/compiler" -o "$S1" > "$OUT/build-stage1.log" 2>&1 || {
    cat "$OUT/build-stage1.log" >&2
    exit 1
  }
  timeout 1800 "$S0" build "$ROOT/compiler/betool" -o "$BETOOL" > "$OUT/build-betool.log" 2>&1 || {
    cat "$OUT/build-betool.log" >&2
    exit 1
  }
fi

# 1. Program mode package (`fn main()`).
cat > "$OUT/prog/stave.toml" <<'EOF'
name = "wasm_prog"
kind = "bin"
EOF

cat > "$OUT/prog/src/main.stv" <<'EOF'
import std.debug;
import std.fmt;
import std.hash;
import std.map;
import std.mem;
import std.slice;
import std.string;
import std.vec;

fn sum_loop(n: i32) -> i32 {
    let mut acc: i32 = 0;
    for i in 1..=n {
        acc = acc + i;
    }
    return acc;
}

fn switch_val(x: i32) -> i32 {
    return match x {
        0 => 10,
        1 => 20,
        2 => 30,
        3 => 40,
        4 => 50,
        5 => 60,
        6 => 70,
        7 => 80,
        8 => 90,
        9 => 100,
        _ => x * 2,
    };
}

struct Rgb {
    pub r: u8,
    pub g: u16,
}

impl Copy for Rgb {}

// `Vec.zeroed`, `filled`, `resize` by byte fill (1-byte T, zeroed) and by prefix copies (wider T).
fn vec_fill_checks() {
    let sizes = [0usize, 1, 15, 16, 17, 4097];
    for k in 0..sizes.len() {
        let n = sizes[k];
        let z8 = vec.Vec::<u8>.zeroed(n);
        let z64 = vec.Vec::<u64>.zeroed(n);
        let f8 = vec.Vec::<u8>.filled(n, 0x5a);
        let f32v = vec.Vec::<u32>.filled(n, 0x01020304);
        let fp = vec.Vec::<Rgb>.filled(n, Rgb.{ r: 9, g: 777 });
        let mut r = vec.Vec::<u16>.filled(2, 1);
        r.resize(2 + n, 3);
        debug.assert(z8.len() == n && z64.len() == n && f8.len() == n && f32v.len() == n && fp.len() == n && r.len() == 2 + n, "vec fill len");
        for i in 0..n {
            debug.assert(z8[i] == 0 && z64[i] == 0 && f8[i] == 0x5a && f32v[i] == 0x01020304, "vec fill value");
            debug.assert(fp[i].r == 9 && fp[i].g == 777 && r[i + 2] == 3, "vec fill struct / resize");
        }
        debug.assert(r[0] == 1 && r[1] == 1, "vec resize prefix");
    }
}

fn main() {
    vec_fill_checks();
    let mut v = vec.Vec::<u32>.new();
    for i in 0..32u32 {
        v.push(i * 3);
    }
    debug.assert(v.len() == 32 && v[10] == 30, "vec check");
    let total = sum_loop(10);
    debug.assert(total == 55, "loop check");
    let sw = switch_val(7) + switch_val(12);
    debug.assert(sw == 104, "switch check");
    let s = f"sum={total} sw={sw}";
    debug.assert(s.len() > 0, "fstring check");

    // std.slice, std.map, std.string, std.fmt, std.hash + user SIMD checks.
    let mut b1 = [0u8; 40];
    (&mut b1[0..40]).fill(0x5a);
    let mut b2 = [0u8; 40];
    (&mut b2[0..40]).copy_from(&b1[0..40]);
    debug.assert((&b1[0..40]).eq(&b2[0..40]), "slice fill/eq/copy_from");
    b2[37] = 0x99;
    debug.assert(!(&b1[0..40]).eq(&b2[0..40]), "slice neq tail");
    match (&b2[0..40]).find(0x99) {
        Option.Some(pos) => { debug.assert(pos == 37, "slice find"); }
        Option.None => { debug.assert(false, "slice find expected Some"); }
    }

    let mut mp = map.HashMap::<u32, u64>.new();
    let _ = mp.insert(7, 700);
    let _ = mp.insert(42, 4200);
    debug.assert(mp.contains_key(&7) && *mp.get(&42).unwrap() == 4200, "map get");

    let mut h = hash.Hasher.new();
    h.write_u32(42);
    h.write_bytes(mem.str_bytes("wasm-p1"));
    debug.assert(h.finish() != 0, "hash finish");

    let mut sb = string.String.new();
    fmt.write_i64(&mut sb, -12345);
    debug.assert(mem.str_bytes(sb.as_str()).eq(mem.str_bytes("-12345")), "fmt write_i64");

    // Explicit SIMD types: u8x16, u16x8, u32x4, i32x4, f32x4, u8x4, mask.
    let va = u8x16.splat(200);
    let vb = u8x16.splat(100);
    let vsat = va +| vb;
    let vwrap = va +% vb;
    let mut u8out = [0u8; 16];
    vsat.store(&mut u8out[0..16], 0);
    debug.assert(u8out[0] == 255 && vwrap.reduce_min() == 44, "u8x16 sat/wrap");
    let ma = vsat == u8x16.splat(255);
    let mb = ma ^ mask8x16.none();
    debug.assert(ma.to_bits() == 0xffff && mb.to_bits() == 0xffff && (ma & mask8x16.all()).to_bits() == 0xffff, "mask checks");

    let fin = [1.0f32, 4.0f32, 9.0f32, 16.0f32];
    let f0 = f32x4.load(&fin[0..4], 0);
    let fs = f0.sqrt();
    let mut fout = [0.0f32; 4];
    fs.store(&mut fout[0..4], 0);
    debug.assert(fout[0] == 1.0f32 && fout[3] == 4.0f32, "f32x4 sqrt");

    let s4 = u8x4.splat(10) +% u8x4.splat(20);
    let mut s4out = [0u8; 4];
    s4.store(&mut s4out[0..4], 0);
    debug.assert(s4out[2] == 30, "u8x4 sub-128 fallback");
}
EOF

"$S1" check "$OUT/prog" --target wasm32
"$S1" build "$OUT/prog" --target wasm32 -o "$OUT/prog-dbg.wasm"
"$S1" build "$OUT/prog" --target wasm32+simd128 --timings --diagnostics json -o "$OUT/prog-simd128.wasm" 2>"$OUT/prog-timings.err" || {
  cat "$OUT/prog-timings.err" >&2
  exit 1
}
"$S1" build "$OUT/prog" --release --target wasm32 -o "$OUT/prog-rel.wasm"
"$S1" ir emit "$OUT/prog" --target wasm32 -o "$OUT/prog.ir"
"$S1" ir build "$OUT/prog.ir" -o "$OUT/prog-ir.wasm"
"$BETOOL" wasm "$OUT/prog.ir" -o "$OUT/prog-betool.wasm"

# 1b. Conformance run cases named `run_wasm_*.stv`: built for `wasm32+simd128` (debug and
# `--release`) and `wasm32` (debug: vectors without simd128) into `conf/`, then validated and run (`_start` must return without a trap). On wasm32
# the gate sees only a trap: stdout goes nowhere and `_start` drops main's return value (the native
# conformance run checks both). So such a case checks itself with `debug.assert`, and its `main`
# returns nothing or only `return 0;`; the gate refuses a case that does not.
mkdir -p "$OUT/conf"
for c in "$ROOT"/tests/conformance/*/run_wasm_*.stv; do
  [ -f "$c" ] || continue
  n=$(basename "$c" .stv)
  if ! grep -q 'debug\.assert' "$c"; then
    echo "wasm-gate: $c: a run_wasm case checks itself with debug.assert (wasm32 shows no stdout)" >&2
    exit 1
  fi
  if ! awk '/^fn main\(/ { m = 1 } m && /return/ && !/return( 0)?;/ { bad = 1 } m && /^}/ { m = 0 } END { exit bad }' "$c"; then
    echo "wasm-gate: $c: main returns a value other than 0, which wasm32 drops unseen" >&2
    exit 1
  fi
  "$S1" build "$c" --target wasm32+simd128 -o "$OUT/conf/$n-dbg.wasm"
  "$S1" build "$c" --release --target wasm32+simd128 -o "$OUT/conf/$n-rel.wasm"
  "$S1" build "$c" --target wasm32 -o "$OUT/conf/$n-w32.wasm"
done

mkdir -p "$OUT/bounds"
for bn in bounds_shr_const bounds_wasm_u32_loop bounds_wasm_u32_trap bounds_wasm_u32_max_trap bounds_wasm_u32_bounded_trap; do
  bc="$ROOT/tests/conformance/run/$bn.stv"
  "$S1" build "$bc" --target wasm32 -o "$OUT/bounds/$bn-w32-dbg.wasm"
  "$S1" build "$bc" --release --target wasm32 -o "$OUT/bounds/$bn-w32-rel.wasm"
  "$S1" build "$bc" --target wasm32+simd128 -o "$OUT/bounds/$bn-simd-dbg.wasm"
  "$S1" build "$bc" --release --target wasm32+simd128 -o "$OUT/bounds/$bn-simd-rel.wasm"
done

H="$ROOT/tests/runtime-alloc"
for ht in wasm32 wasm32+simd128; do
  if "$S1" check "$H/wasm_imports.stv" --target $ht > "$OUT/heap-imports.log" 2>&1; then
    echo "wasm-gate: a program for $ht imports the parts of the allocator" >&2
    exit 1
  fi
  if [ "$(grep -c '^wasm_imports.stv:[1-4]:.*error\[E0101\]' "$OUT/heap-imports.log")" != 4 ]; then
    cat "$OUT/heap-imports.log" >&2
    exit 1
  fi
done
mkdir -p "$OUT/heap-tree" "$OUT/heap-debug" "$OUT/heap-release"
cp -R "$ROOT/std" "$ROOT/runtime" "$ROOT/runtime-wasm" "$ROOT/runtime-gpu" "$OUT/heap-tree/"
cp "$H/wasm_bridge.stv" "$OUT/heap-tree/std/bridge.stv"
cat "$H/wasm_wrong.stv" >> "$OUT/heap-tree/runtime-wasm/heap.stv"
for hp in debug release; do
  o=""
  if [ "$hp" = release ]; then o=--release; fi
  for hn in wasm_addresses wasm_cut_one_block wasm_cut_many_blocks; do
    "$S1" build "$H/$hn.stv" $o --target wasm32 -o "$OUT/heap-$hp/$hn.wasm"
  done
  STAVE_STD_DIR="$OUT/heap-tree" "$S1" build "$H/wasm_walk.stv" $o --target wasm32 -o "$OUT/heap-$hp/wasm_walk.wasm"
  "$NODE" "$H/wasm.js" "$OUT/heap-$hp"
done

# 2. Reactor / library mode package (`kind = "lib"`, no `fn main`).
cat > "$OUT/reactor/stave.toml" <<'EOF'
name = "wasm_reactor"
kind = "lib"
EOF

cat > "$OUT/reactor/src/lib.stv" <<'EOF'
import std.atomic;
import std.debug;
import std.fmt;
import std.hash;
import std.map;
import std.mem;
import std.slice;
import std.string;
import std.sync;
import std.vec;

fn apply_fn(f: fn(i32) -> i32, x: i32) -> i32 {
    return f(x);
}

fn add_five(x: i32) -> i32 {
    return x + 5;
}

pub extern "C" fn check_ops(a: i32, b: i32) -> i32 {
    let mut acc: i32 = 0;
    for i in 0..a {
        if i == 2 { continue; }
        if i == 7 { break; }
        acc = acc + i;
    }
    let sw = match b {
        0 => 100,
        1 => 101,
        2 => 102,
        3 => 103,
        4 => 104,
        5 => 105,
        6 => 106,
        7 => 107,
        8 => 108,
        9 => 109,
        _ => b * 3,
    };
    let k: i32 = 4;
    let c1 = apply_fn(add_five, acc);
    let c2 = apply_fn(fn(v: i32) -> i32 { return v + k; }, sw);
    let opt: Option<i32> = if a > 0 then Option.Some(c1 + c2) else Option.None;
    return opt.unwrap_or(0);
}

pub extern "C" fn add_u32(a: u32, b: u32) -> u32 {
    return a +% b;
}

pub extern "C" fn mix_f32(x: f32, y: f32) -> f32 {
    return (x * 2.5f32) + y;
}

pub extern "C" fn sat_f32_i32(x: f32) -> i32 {
    return x as| i32;
}

pub extern "C" fn sat_f64_u32(x: f64) -> u32 {
    return x as| u32;
}

// One lane of a splat through an integer vector cast: kind 0..4 saturate, 5 wraps.
pub extern "C" fn vec_cast_lane(c: u32, x: i64) -> i64 {
    if c == 0 {
        let mut t: [i16; 4] = [0; 4];
        (i32x4.splat(x as% i32) as| i16x4).store(&mut t, 0);
        return t[1] as i64;
    }
    if c == 1 {
        let mut t: [u16; 4] = [0; 4];
        (i32x4.splat(x as% i32) as| u16x4).store(&mut t, 0);
        return t[1] as i64;
    }
    if c == 2 {
        let mut t: [i64; 2] = [0; 2];
        (u64x2.splat(x as% u64) as| i64x2).store(&mut t, 0);
        return t[1];
    }
    if c == 3 {
        let mut t: [u32; 2] = [0; 2];
        (i64x2.splat(x) as| u32x2).store(&mut t, 0);
        return t[1] as i64;
    }
    if c == 4 {
        let mut t: [u8; 8] = [0; 8];
        (i16x8.splat(x as% i16) as| u8x8).store(&mut t, 0);
        return t[1] as i64;
    }
    let mut t: [i16; 4] = [0; 4];
    (i32x4.splat(x as% i32) as% i16x4).store(&mut t, 0);
    return t[1] as i64;
}

static SLOTS: sync.Once<sync.Mutex<vec.Vec<vec.Vec<u8>>, 1>, 0> = sync.Once::<sync.Mutex<vec.Vec<vec.Vec<u8>>, 1>, 0>.new();

fn init_slots() -> sync.Mutex<vec.Vec<vec.Vec<u8>>, 1> {
    return sync.Mutex::<vec.Vec<vec.Vec<u8>>, 1>.new(vec.Vec::<vec.Vec<u8>>.new());
}

pub extern "C" fn buf_alloc(n: u32) -> *mut u8 {
    let m = SLOTS.get_or_init(init_slots);
    let mut g = m.lock();
    let slots = g.get_mut();
    let mut v = vec.Vec::<u8>.with_capacity(n as usize);
    for _ in 0..n { v.push(0u8); }
    let p = mem.slice_ptr_mut(v.as_mut_slice());
    slots.push(v);
    return p;
}

pub extern "C" fn buf_realloc(p: *mut u8, old_n: u32, new_n: u32) -> *mut u8 {
    let m = SLOTS.get_or_init(init_slots);
    let mut g = m.lock();
    let slots = g.get_mut();
    let s = slots.as_mut_slice();
    for i in 0..s.len() {
        if (mem.slice_ptr_mut(s[i].as_mut_slice()) as usize) == (p as usize) {
            if (new_n as usize) > s[i].len() {
                let add = (new_n as usize) - s[i].len();
                s[i].reserve(add);
                for _ in 0..add { s[i].push(0u8); }
            } else {
                s[i].truncate(new_n as usize);
            }
            return mem.slice_ptr_mut(s[i].as_mut_slice());
        }
    }
    return 0usize as *mut u8;
}

pub extern "C" fn buf_free(p: *mut u8, n: u32) {
    let m = SLOTS.get_or_init(init_slots);
    let mut g = m.lock();
    let slots = g.get_mut();
    for i in 0..slots.len() {
        if (mem.slice_ptr(slots.as_slice()[i].as_slice()) as usize) == (p as usize) {
            let _ = slots.swap_remove(i);
            return;
        }
    }
}

pub extern "C" fn buf_copy_fill_sum(dst: *mut u8, src: *const u8, len: u32, fill_byte: u8) -> u32 {
    let n = len as usize;
    let src_anchor: u8 = 0;
    let mut dst_anchor: u8 = 0;
    let src_s = unsafe("caller provides readable src[0..n]") mem.slice(&src_anchor, src, n);
    let dst_s = unsafe("caller provides non-overlapping writable dst[0..n]") mem.slice_mut(&mut dst_anchor, dst, n);
    dst_s.copy_from(src_s);
    let half = n / 2;
    let mut sum: u32 = 0;
    for i in 0..n {
        sum = sum + (dst_s[i] as u32);
    }
    for i in 0..half {
        dst_s[i] = fill_byte;
    }
    return sum;
}

pub extern "C" fn vec_churn(rounds: u32, mb: u32) -> u32 {
    let bytes_n = (mb as usize) * 1024 * 1024;
    let mut acc: u32 = 0;
    for r in 0..rounds {
        let pat = ((r + 1) & 0xff) as% u8;
        let chunk = [pat; 4096];
        let mut v = vec.Vec::<u8>.with_capacity(bytes_n);
        let n_chunks = bytes_n / 4096;
        for _ in 0..n_chunks {
            v.extend_from_slice(&chunk);
        }
        v[0] = 0x5a;
        v[bytes_n - 1] = 0xa5;
        let mut s = vec.Vec::<u8>.with_capacity(64);
        for _ in 0..64usize {
            s.push(7u8);
        }
        let tail_b = v[bytes_n - 1];
        acc = acc +% (v[0] as u32) +% (tail_b as u32) +% (s[0] as u32);
    }
    return acc;
}

pub extern "C" fn panic_assert(cond: u32) {
    debug.assert(cond != 0, "wasm assert tripped");
}

pub extern "C" fn panic_bounds(idx: u32) -> u32 {
    let arr: [u32; 4] = [10, 20, 30, 40];
    return arr[idx as usize];
}

pub extern "C" fn panic_overflow(a: i32, b: i32) -> i32 {
    return a + b;
}

pub extern "C" fn div_i64(a: i64, b: i64) -> i64 {
    return a / b;
}

pub extern "C" fn rem_i64(a: i64, b: i64) -> i64 {
    return a % b;
}

pub extern "C" fn trap_div_const_i8(x: i32) -> i32 {
    let a: [i8; 16] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, x as% i8];
    let mut o: [i8; 16] = [0; 16];
    i8x16.load(&a, 0).div_const(-1).store(&mut o, 0);
    return o[15] as i32;
}

pub extern "C" fn trap_div_const_i16(x: i32) -> i32 {
    let a: [i16; 8] = [0, 0, 0, 0, 0, 0, 0, x as% i16];
    let mut o: [i16; 8] = [0; 8];
    i16x8.load(&a, 0).div_const(-1).store(&mut o, 0);
    return o[7] as i32;
}

pub extern "C" fn trap_div_const_i32(x: i32) -> i32 {
    let a: [i32; 4] = [0, 0, 0, x];
    let mut o: [i32; 4] = [0; 4];
    i32x4.load(&a, 0).div_const(-1).store(&mut o, 0);
    return o[3];
}

pub extern "C" fn trap_div_const_i64(x: i64) -> i64 {
    let a: [i64; 2] = [0, x];
    let mut o: [i64; 2] = [0; 2];
    i64x2.load(&a, 0).div_const(-1).store(&mut o, 0);
    return o[1];
}

pub extern "C" fn trap_div_const_i8x4(x: i32) -> i32 {
    let a: [i8; 4] = [0, 0, 0, x as% i8];
    let mut o: [i8; 4] = [0; 4];
    i8x4.load(&a, 0).div_const(-1).store(&mut o, 0);
    return o[3] as i32;
}

pub extern "C" fn trap_div_const_i16x4(x: i32) -> i32 {
    let a: [i16; 4] = [0, 0, 0, x as% i16];
    let mut o: [i16; 4] = [0; 4];
    i16x4.load(&a, 0).div_const(-1).store(&mut o, 0);
    return o[3] as i32;
}

pub extern "C" fn trap_div_const_i32x2(x: i32) -> i32 {
    let a: [i32; 2] = [0, x];
    let mut o: [i32; 2] = [0; 2];
    i32x2.load(&a, 0).div_const(-1).store(&mut o, 0);
    return o[1];
}

pub extern "C" fn trap_div_lanes_i8(a: i32, b: i32) -> i32 {
    let va: [i8; 16] = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, a as% i8];
    let vb: [i8; 16] = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, b as% i8];
    let mut o: [i8; 16] = [0; 16];
    emulate {
        i8x16.load(&va, 0).div_lanes(i8x16.load(&vb, 0)).store(&mut o, 0);
    }
    return o[15] as i32;
}

pub extern "C" fn trap_div_lanes_u32(a: u32, b: u32) -> u32 {
    let va: [u32; 4] = [1, 1, 1, a];
    let vb: [u32; 4] = [1, 1, 1, b];
    let mut o: [u32; 4] = [0; 4];
    emulate {
        u32x4.load(&va, 0).div_lanes(u32x4.load(&vb, 0)).store(&mut o, 0);
    }
    return o[3];
}

fn pick_idx(i: usize, n: usize) -> usize
    requires(i < n)
    ensures(result < n)
{
    return i;
}

fn sum_bounded(xs: &[u32], n: usize) -> u32
    requires(n <= xs.len())
    ensures(result <= 100000)
{
    let mut s: u32 = 0;
    let mut i: usize = 0;
    while i < n {
        s = s +% xs[i];
        i = i + 1;
    }
    return s & 0xffff;
}

pub extern "C" fn contract_elided(idx: u32) -> u32 {
    let arr: [u32; 4] = [10, 20, 30, 40];
    let s = &arr[0..4];
    let k = (idx as usize) & 3;
    let p = pick_idx(k, s.len());
    return s[p] +% sum_bounded(s, k + 1);
}

pub extern "C" fn contract_requires_trap(idx: u32) -> u32 {
    return pick_idx(idx as usize, 4) as% u32;
}

pub extern "C" fn contract_export_requires(x: u32) -> u32
    requires(x < 10)
{
    return x +% 1;
}

pub extern "C" fn contract_ensures_trap(x: u32) -> u32
    ensures(result < 10)
{
    return x;
}

pub extern "C" fn simd_exercise(seed: u32) -> u32 {
    let u8a = u8x16.splat((seed & 0xff) as% u8);
    let u8b = u8x16.splat(30u8);
    let u8_s = (u8a +| u8b) +% u8x16.splat(1u8);
    let m8 = u8_s == u8a;
    let picked8 = m8.select(u8_s, u8x16.splat(7u8));

    let u16a = u16x8.splat(1000u16);
    let u16b = u16x8.splat(200u16);
    let u16c = u16a +% u16b;

    let u32a = u32x4.splat(seed +% 10u32);
    let u32b = u32x4.splat(3u32);
    let u32c = u32a *% u32b;

    let i32a = i32x4.splat(-5i32);
    let i32b = i32a.abs_wrap() +% i32x4.splat(2i32);

    let fin = [1.25f32, 4.75f32, 9.0f32, 16.0f32];
    let f32a = f32x4.load(&fin[0..4], 0);
    let f32b = f32a.floor() + f32x4.splat(0.5f32);
    let f32c = f32b.min(f32x4.splat(10.0f32)).max(f32x4.splat(2.0f32));

    let sub4 = u8x4.splat(11u8) +% u8x4.splat(22u8);

    // Exercise std.slice + std.map + std.string + std.fmt + std.hash.
    let mut sbuf = [0u8; 48];
    (&mut sbuf[0..48]).fill(0x2a);
    let mut cbuf = [0u8; 48];
    (&mut cbuf[0..48]).copy_from(&sbuf[0..48]);
    debug.assert((&sbuf[0..48]).eq(&cbuf[0..48]), "reactor slice eq");
    cbuf[41] = 0x7e;
    debug.assert((&cbuf[0..48]).find(0x7e).unwrap() == 41, "reactor slice find");

    let mut mp = map.HashMap::<u32, u32>.new();
    let _ = mp.insert(seed, u32c.reduce_min());
    let mut strb = string.String.new();
    fmt.write_u64(&mut strb, (*mp.get(&seed).unwrap()) as u64);
    let mut h = hash.Hasher.new();
    h.write_bytes(mem.str_bytes(strb.as_str()));
    let hv = (h.finish() & 0xffff) as% u32;

    return (picked8.reduce_add_wrap() as u32) +% (u16c.reduce_add_wrap() as u32) +% (i32b.reduce_add_wrap() as% u32) +% ((f32c.reduce_add() as| i32) as% u32) +% (sub4.reduce_add_wrap() as u32) +% (m8.to_bits() as u32) +% hv;
}

struct Pair {
    pub a: u32,
    pub b: u32,
}

impl Copy for Pair {}

struct Holder {
    pub pad: u32,
    pub tbl: [Pair; 4],
}

impl Copy for Holder {}

struct PairF {
    pub a: u32,
    pub f: f64,
}

impl Copy for PairF {}

enum EVal {
    A(u32),
    B(u64),
}

impl Copy for EVal {}

static TBL_P: [Pair; 4] = [
    Pair.{ a: 1, b: 10 },
    Pair.{ a: 2, b: 20 },
    Pair.{ a: 3, b: 30 },
    Pair.{ a: 4, b: 40 },
];
static H0: Holder = Holder.{
    pad: 99,
    tbl: [
        Pair.{ a: 5, b: 50 },
        Pair.{ a: 6, b: 60 },
        Pair.{ a: 7, b: 70 },
        Pair.{ a: 8, b: 80 },
    ],
};
static TBL_2D: [[u32; 4]; 4] = [
    [1, 2, 103, 4],
    [5, 6, 207, 8],
    [9, 10, 311, 12],
    [13, 14, 415, 16],
];
static TBL_U32: [u32; 4] = [11, 22, 33, 44];
static TBL_TUP: [(u32, u32); 4] = [(1, 111), (2, 222), (3, 333), (4, 444)];
static TBL_PF: [PairF; 4] = [
    PairF.{ a: 1, f: 1.0 },
    PairF.{ a: 2, f: 2.0 },
    PairF.{ a: 3, f: 3.0 },
    PairF.{ a: 4, f: 4.0 },
];
static TBL_E: [EVal; 4] = [EVal.A(15), EVal.B(25), EVal.A(35), EVal.B(45)];
static TBL_A64: [atomic.U64; 4] = [
    atomic.U64.new(100),
    atomic.U64.new(200),
    atomic.U64.new(300),
    atomic.U64.new(400),
];

fn rd_u32(p: &u32) -> u32 {
    return *p;
}

fn first_of(a: &[u32; 4], n: u32) -> &[u32] from a {
    return &a[0..((n & 3u32) as usize)];
}

pub extern "C" fn bounds_slice_hi_const(n: u32) -> u32 {
    let a: [u32; 4] = [11, 22, 33, 44];
    let s: &[u32] = first_of(&a, n);
    return s[0x1_0000_0000usize];
}

pub extern "C" fn static_elem_u32_field(i: u32) -> u32 {
    let idx = i & 3u32;
    let ch: char = if (idx & 1u32) == 0u32 then '\x00' else '\x01';
    let mut dst: u32 = 0;
    let p: *mut u32 = &mut dst as *mut u32;
    unsafe("p points to local dst") { *p = TBL_P[idx as usize].b; }
    let sub_i = (idx +% 1u32) - 1u32;
    return TBL_P[idx as usize].b +% TBL_P[(idx as% u8) as usize].b +% TBL_P[(idx as% u16) as usize].b +% TBL_P[sub_i as usize].b +% TBL_P[ch as usize].b +% H0.tbl[idx as usize].b +% rd_u32(&TBL_P[idx as usize].b) +% dst;
}

pub extern "C" fn static_elem_tuple_and_f64(i: u32) -> u64 {
    let idx = i & 3u32;
    return (TBL_TUP[idx as usize].1 as u64) +% (TBL_PF[idx as usize].f as| u64);
}

pub extern "C" fn static_elem_2d_and_cast(i: u32) -> i32 {
    let idx = i & 3u32;
    let p: *const i32 = &TBL_U32[idx as usize] as *const u32 as *const i32;
    let v = unsafe("aligned readable u32 static") *p;
    return v +% (TBL_2D[idx as usize][2] as% i32);
}

pub extern "C" fn static_elem_enum_match(i: u32) -> u64 {
    let idx = i & 3u32;
    return match TBL_E[idx as usize] {
        EVal.A(v) => v as u64,
        EVal.B(v) => v,
    };
}

pub extern "C" fn static_elem_slice_len_field(n: u32) -> u32 {
    let a: [u32; 4] = [1, 2, 3, 4];
    let s: &[u32] = &a[0..((n & 3u32) as usize)];
    return TBL_P[s.len()].b;
}

pub extern "C" fn static_elem_loop_field(n: u32) -> u32 {
    let a: [u32; 4] = [1, 2, 3, 4];
    let s: &[u32] = &a[0..((n & 3u32) as usize)];
    let mut i: usize = 0;
    let mut acc: u32 = 0;
    while i < s.len() {
        acc = acc +% TBL_P[i].b;
        i = i + 1;
    }
    return acc;
}

pub extern "C" fn static_elem_atomic_u64(i: u32) -> u64 {
    let idx = i & 3u32;
    return TBL_A64[idx as usize].load();
}
EOF

"$S1" check "$OUT/reactor" --target wasm32
"$S1" build "$OUT/reactor" --target wasm32 -o "$OUT/reactor-dbg.wasm"
"$S1" build "$OUT/reactor" --release --target wasm32 -o "$OUT/reactor-rel.wasm"
"$S1" build "$OUT/reactor" --target wasm32+simd128 -o "$OUT/reactor-simd128.wasm"
"$S1" build "$OUT/reactor" --release --target wasm32+simd128 -o "$OUT/reactor-simd128-rel.wasm"
"$S1" ir emit "$OUT/reactor" --target wasm32 -o "$OUT/reactor.ir"
"$S1" ir build "$OUT/reactor.ir" -o "$OUT/reactor-ir.wasm"
"$BETOOL" wasm "$OUT/reactor.ir" -o "$OUT/reactor-betool.wasm"

# 3. Sub-16-byte and per-lane SIMD memory forms: the conformance case asserts every lane it prints, so a
#    wrong lane traps in `_start` (its stdout goes nowhere on wasm32).
mkdir -p "$OUT/narrow/src"
cat > "$OUT/narrow/stave.toml" <<'EOF'
name = "wasm_narrow"
kind = "bin"
EOF
cp "$ROOT/tests/conformance/run/simd_narrow_mem.stv" "$OUT/narrow/src/main.stv"
"$S1" build "$OUT/narrow" --target wasm32 -o "$OUT/narrow-dbg.wasm"
"$S1" build "$OUT/narrow" --target wasm32+simd128 -o "$OUT/narrow-simd128.wasm"
"$S1" build "$OUT/narrow" --release --target wasm32+simd128 -o "$OUT/narrow-simd128-rel.wasm"

# 4. f16/bf16 lanes: the conformance case asserts every converted or moved lane bit for bit.
mkdir -p "$OUT/half/src"
cat > "$OUT/half/stave.toml" <<'EOF'
name = "wasm_half"
kind = "bin"
EOF
cp "$ROOT/tests/conformance/run/simd_half_lanes.stv" "$OUT/half/src/main.stv"
"$S1" build "$OUT/half" --target wasm32 -o "$OUT/half-dbg.wasm"
"$S1" build "$OUT/half" --target wasm32+simd128 -o "$OUT/half-simd128.wasm"
"$S1" build "$OUT/half" --release --target wasm32+simd128 -o "$OUT/half-simd128-rel.wasm"

for vname in vec_shuffle vec_build vec_half_shuffle vec_half_build vec_narrow_sat_unsigned; do
  mkdir -p "$OUT/$vname/src"
  cat > "$OUT/$vname/stave.toml" <<EOF
name = "wasm_$vname"
kind = "bin"
EOF
  cp "$ROOT/tests/conformance/simd/$vname.stv" "$OUT/$vname/src/main.stv"
  "$S1" build "$OUT/$vname" --target wasm32 -o "$OUT/$vname-dbg.wasm"
  "$S1" build "$OUT/$vname" --target wasm32+simd128 -o "$OUT/$vname-simd128.wasm"
  "$S1" build "$OUT/$vname" --release --target wasm32+simd128 -o "$OUT/$vname-simd128-rel.wasm"
done

# 5. f16/bf16 lane arithmetic is refused with a source position (the op's, else its fn's: the IR gives
#    sites to calls and trapping ops only) and the fn it is written in, on every wasm32 build, also
#    where simd128 would inline the op into its single use and where `--release` inlines its fn into
#    the caller (`half-call`).
mkdir -p "$OUT/half-arith/src"
cat > "$OUT/half-arith/stave.toml" <<'EOF'
name = "wasm_half_arith"
kind = "bin"
EOF
cat > "$OUT/half-arith/src/main.stv" <<'EOF'
import std.debug;

fn main() {
    let a = u16x8.load(&[0x3c00u16, 0xc000, 0, 0x8000, 0x7c00, 0x7e01, 1, 0x7bff], 0).bitcast::<f16x8>();
    let mut o: [u16; 8] = [0; 8];
    (a + a).bitcast::<u16x8>().store(&mut o, 0);
    debug.assert(o[0] == 0x4000, "f16 add");
}
EOF
for half_t in wasm32 wasm32+simd128; do
  for half_r in "" --release; do
    if "$S1" build "$OUT/half-arith" $half_r --target "$half_t" -o "$OUT/half-arith.wasm" >"$OUT/half-arith.log" 2>&1; then
      echo "wasm-gate: f16x8 lane arithmetic built for $half_t $half_r" >&2
      exit 1
    fi
    if ! grep -Eq 'src/main.stv:(6:[0-9]+|3:4): in main.main: f16/bf16 lanes on wasm32 support only' "$OUT/half-arith.log"; then
      echo "wasm-gate: f16x8 lane arithmetic for $half_t $half_r: no refusal at its source position" >&2
      cat "$OUT/half-arith.log" >&2
      exit 1
    fi
  done
done
mkdir -p "$OUT/half-call/src"
cat > "$OUT/half-call/stave.toml" <<'EOF'
name = "wasm_half_call"
kind = "bin"
EOF
cat > "$OUT/half-call/src/main.stv" <<'EOF'
import std.debug;

fn dbl(a: f16x8) -> u16x8 {
    return (a + a).bitcast::<u16x8>();
}

fn main() {
    let a = u16x8.load(&[0x3c00u16, 0xc000, 0, 0x8000, 0x7c00, 0x7e01, 1, 0x7bff], 0).bitcast::<f16x8>();
    let mut o: [u16; 8] = [0; 8];
    dbl(a).store(&mut o, 0);
    debug.assert(o[0] == 0x4000, "f16 add");
}
EOF
for half_t in wasm32 wasm32+simd128; do
  for half_r in "" --release; do
    if "$S1" build "$OUT/half-call" $half_r --target "$half_t" -o "$OUT/half-call.wasm" >"$OUT/half-call.log" 2>&1; then
      echo "wasm-gate: f16x8 lane arithmetic in a called fn built for $half_t $half_r" >&2
      exit 1
    fi
    if ! grep -Eq 'src/main.stv:(4:[0-9]+|3:4): in main.dbl: f16/bf16 lanes on wasm32 support only' "$OUT/half-call.log"; then
      echo "wasm-gate: f16x8 lane arithmetic in a called fn for $half_t $half_r: the refusal does not name that fn" >&2
      cat "$OUT/half-call.log" >&2
      exit 1
    fi
  done
done
# An unused f16/bf16 lane op is dead code, which codegen drops: every build succeeds.
mkdir -p "$OUT/half-dead/src"
cat > "$OUT/half-dead/stave.toml" <<'EOF'
name = "wasm_half_dead"
kind = "bin"
EOF
cat > "$OUT/half-dead/src/main.stv" <<'EOF'
import std.debug;

fn main() {
    let a = u16x8.load(&[0x3c00u16, 0, 0, 0, 0, 0, 0, 0], 0).bitcast::<f16x8>();
    let d = a + a;
    debug.assert(true, "dead f16 add");
}
EOF
for half_t in wasm32 wasm32+simd128; do
  for half_r in "" --release; do
    if ! "$S1" build "$OUT/half-dead" $half_r --target "$half_t" -o "$OUT/half-dead.wasm" >"$OUT/half-dead.log" 2>&1; then
      echo "wasm-gate: a dead f16x8 add refused for $half_t $half_r" >&2
      cat "$OUT/half-dead.log" >&2
      exit 1
    fi
  done
done

cat > "$OUT/verify.mjs" <<'EOF'
import fs from 'node:fs';
import assert from 'node:assert/strict';

const dir = process.argv[2];
let passed = 0;

function loadWasm(name) {
  const bytes = fs.readFileSync(`${dir}/${name}`);
  let mod;
  try {
    mod = new WebAssembly.Module(bytes);
  } catch (e) {
    assert.fail(`${name}: invalid module: ${e.message}`);
  }
  assert.equal(WebAssembly.validate(bytes), true, `${name}: WebAssembly.validate failed`);
  assert.equal(WebAssembly.Module.imports(mod).length, 0, `${name}: expected 0 host imports`);
  return mod;
}

function readUleb(bytes, pos) {
  let res = 0;
  let shift = 0;
  while (true) {
    const b = bytes[pos.i++];
    res |= (b & 0x7f) << shift;
    if ((b & 0x80) === 0) return res >>> 0;
    shift += 7;
  }
}

function hasSimd128InCode(bytes) {
  let pos = 8;
  while (pos < bytes.length) {
    const id = bytes[pos++];
    const size = readUleb(bytes, { get i() { return pos; }, set i(v) { pos = v; } });
    const end = pos + size;
    if (id === 10) {
      // Quick, exact scan of function bodies after local decls: walk WASM instructions.
      let p = pos;
      const fnCount = readUleb(bytes, { get i() { return p; }, set i(v) { p = v; } });
      for (let f = 0; f < fnCount; f++) {
        const bSize = readUleb(bytes, { get i() { return p; }, set i(v) { p = v; } });
        const bEnd = p + bSize;
        const declCnt = readUleb(bytes, { get i() { return p; }, set i(v) { p = v; } });
        for (let d = 0; d < declCnt; d++) {
          readUleb(bytes, { get i() { return p; }, set i(v) { p = v; } });
          p++; // valtype
        }
        while (p < bEnd) {
          const op = bytes[p++];
          if (op === 0xfd) return true;
          if (op === 0x02 || op === 0x03 || op === 0x04) {
            // blocktype (s33 LEB; single byte 0x40 / 0x7x)
            const bt = bytes[p++];
            if ((bt & 0x80) !== 0 && bt !== 0x40 && bt < 0x70) { while (bytes[p++] & 0x80) {} }
          } else if (op === 0x0c || op === 0x0d || op === 0x10 || (op >= 0x20 && op <= 0x24) || op === 0x3f || op === 0x40) {
            readUleb(bytes, { get i() { return p; }, set i(v) { p = v; } });
          } else if (op === 0x0e) {
            const n = readUleb(bytes, { get i() { return p; }, set i(v) { p = v; } });
            for (let k = 0; k <= n; k++) readUleb(bytes, { get i() { return p; }, set i(v) { p = v; } });
          } else if (op === 0x11) {
            readUleb(bytes, { get i() { return p; }, set i(v) { p = v; } });
            readUleb(bytes, { get i() { return p; }, set i(v) { p = v; } });
          } else if (op === 0x1c) {
            const n = readUleb(bytes, { get i() { return p; }, set i(v) { p = v; } });
            p += n;
          } else if (op >= 0x28 && op <= 0x3e) {
            readUleb(bytes, { get i() { return p; }, set i(v) { p = v; } });
            readUleb(bytes, { get i() { return p; }, set i(v) { p = v; } });
          } else if (op === 0x41 || op === 0x42) {
            while (bytes[p++] & 0x80) {}
          } else if (op === 0x43) {
            p += 4;
          } else if (op === 0x44) {
            p += 8;
          } else if (op === 0xfc) {
            const sub = readUleb(bytes, { get i() { return p; }, set i(v) { p = v; } });
            if (sub === 10 || sub === 11) { p += 2; }
            else if (sub === 8 || sub === 12) { readUleb(bytes, { get i() { return p; }, set i(v) { p = v; } }); p++; }
            else if (sub === 9 || sub === 13 || sub === 14) { readUleb(bytes, { get i() { return p; }, set i(v) { p = v; } }); }
          }
        }
        p = bEnd;
      }
      return false;
    }
    pos = end;
  }
  return false;
}

for (const progName of ['prog-dbg.wasm', 'prog-simd128.wasm', 'prog-rel.wasm', 'prog-ir.wasm', 'prog-betool.wasm']) {
  const bytes = fs.readFileSync(`${dir}/${progName}`);
  const hasFd = hasSimd128InCode(bytes);
  if (progName === 'prog-simd128.wasm') {
    assert.equal(hasFd, true, `${progName}: expected 0xFD SIMD instructions`);
  } else if (progName === 'prog-dbg.wasm') {
    assert.equal(hasFd, false, `${progName}: expected zero 0xFD instructions on plain wasm32`);
  }
  const mod = loadWasm(progName);
  const inst = new WebAssembly.Instance(mod, { env: {} });
  assert.ok(inst.exports.memory instanceof WebAssembly.Memory, `${progName}: memory export`);
  assert.equal(typeof inst.exports._start, 'function', `${progName}: _start export`);
  assert.equal(typeof inst.exports.stave_last_panic_ptr, 'function', `${progName}: panic ptr export`);
  assert.equal(typeof inst.exports.stave_last_panic_len, 'function', `${progName}: panic len export`);
  inst.exports._start();
  passed++;
}

for (const confName of fs.readdirSync(`${dir}/conf`).filter((n) => n.endsWith('.wasm')).sort()) {
  const mod = loadWasm(`conf/${confName}`);
  const inst = new WebAssembly.Instance(mod, { env: {} });
  try {
    inst.exports._start();
  } catch (e) {
    const ptr = inst.exports.stave_last_panic_ptr();
    const len = inst.exports.stave_last_panic_len();
    const msg = new TextDecoder('utf-8').decode(new Uint8Array(inst.exports.memory.buffer, ptr, len));
    assert.fail(`conf/${confName}: trapped: ${msg || e.message}`);
  }
  passed++;
}

for (const bName of fs.readdirSync(`${dir}/bounds`).filter((n) => n.endsWith('.wasm')).sort()) {
  const mod = loadWasm(`bounds/${bName}`);
  const inst = new WebAssembly.Instance(mod, { env: {} });
  const expectsTrap = bName.includes('_trap-');
  if (expectsTrap) {
    assert.throws(() => inst.exports._start(), WebAssembly.RuntimeError, `bounds/${bName}: expected Bounds trap`);
    const ptr = inst.exports.stave_last_panic_ptr();
    const len = inst.exports.stave_last_panic_len();
    const msg = new TextDecoder('utf-8').decode(new Uint8Array(inst.exports.memory.buffer, ptr, len));
    assert.match(msg, /^panic: Bounds at /, `bounds/${bName}: Bounds panic header: ${msg}`);
  } else {
    try {
      inst.exports._start();
    } catch (e) {
      const ptr = inst.exports.stave_last_panic_ptr();
      const len = inst.exports.stave_last_panic_len();
      const msg = new TextDecoder('utf-8').decode(new Uint8Array(inst.exports.memory.buffer, ptr, len));
      assert.fail(`bounds/${bName}: trapped: ${msg || e.message}`);
    }
  }
  passed++;
}

// Verify static contract discharge and unchecked entry retargeting in reactor.ir.
{
  const ir = fs.readFileSync(`${dir}/reactor.ir`, 'utf8');
  const fns = new Map();
  const re = /^fn @(\d+)(\.u)? (\S+)\(/gm;
  let m;
  while ((m = re.exec(ir)) !== null) {
    const start = m.index;
    const end = ir.indexOf('\n}', start);
    assert.ok(end > start, `unterminated IR fn ${m[3]}`);
    const key = m[2] ? `${m[3]}.u` : m[3];
    fns.set(key, { id: m[1] + (m[2] || ''), body: ir.slice(start, end + 2) });
  }
  const hasCall = (body, id) =>
    new RegExp(`\\bcall \\S+ @${id.replace('.', '\\.')}(?:\\s|$)`).test(body);

  const reqFail = fns.get('runtime.panic.requires_failed');
  const ensFail = fns.get('runtime.panic.ensures_failed');
  assert.ok(reqFail, 'reactor.ir: missing runtime.panic.requires_failed');
  assert.ok(ensFail, 'reactor.ir: missing runtime.panic.ensures_failed');

  const pick = fns.get('lib.pick_idx');
  const pickU = fns.get('lib.pick_idx.u');
  assert.ok(pick, 'reactor.ir: missing checked lib.pick_idx');
  assert.ok(pickU, 'reactor.ir: missing unchecked clone lib.pick_idx.u');
  assert.equal(hasCall(pickU.body, reqFail.id), false, 'pick_idx.u kept requires_failed');
  assert.equal(hasCall(pickU.body, ensFail.id), false, 'pick_idx.u kept ensures_failed');

  const sumU = fns.get('lib.sum_bounded.u');
  assert.ok(sumU, 'reactor.ir: missing unchecked clone lib.sum_bounded.u');
  assert.equal(/\bcheck\.bounds\b/.test(sumU.body), false, 'sum_bounded.u kept check.bounds');
  assert.equal(hasCall(sumU.body, reqFail.id), false, 'sum_bounded.u kept requires_failed');
  assert.equal(hasCall(sumU.body, ensFail.id), false, 'sum_bounded.u kept ensures_failed');

  const elided = fns.get('lib.contract_elided');
  assert.ok(elided, 'reactor.ir: missing lib.contract_elided');
  assert.equal(hasCall(elided.body, pickU.id), true, `contract_elided did not call @${pickU.id}`);
  assert.equal(hasCall(elided.body, sumU.id), true, `contract_elided did not call @${sumU.id}`);
  assert.equal(/\bcheck\.bounds\b/.test(elided.body), false, 'contract_elided kept check.bounds');
  assert.equal(hasCall(elided.body, reqFail.id), false, 'contract_elided kept requires_failed');
  assert.equal(hasCall(elided.body, ensFail.id), false, 'contract_elided kept ensures_failed');

  const reqTrap = fns.get('lib.contract_requires_trap');
  assert.ok(reqTrap, 'reactor.ir: missing lib.contract_requires_trap');
  assert.equal(hasCall(reqTrap.body, pick.id), true, `contract_requires_trap did not call checked @${pick.id}`);
}

for (const rName of [
  'reactor-dbg.wasm',
  'reactor-rel.wasm',
  'reactor-simd128.wasm',
  'reactor-simd128-rel.wasm',
  'reactor-ir.wasm',
  'reactor-betool.wasm',
]) {
  const rBytes = fs.readFileSync(`${dir}/${rName}`);
  if (rName === 'reactor-simd128.wasm' || rName === 'reactor-simd128-rel.wasm') {
    assert.equal(hasSimd128InCode(rBytes), true, `${rName}: expected 0xFD SIMD instructions`);
  } else if (rName === 'reactor-dbg.wasm') {
    assert.equal(hasSimd128InCode(rBytes), false, `${rName}: expected zero 0xFD instructions on plain wasm32`);
  }
  const mod = loadWasm(rName);
  const inst = new WebAssembly.Instance(mod, { env: {} });
  const ex = inst.exports;
  assert.ok(ex.memory instanceof WebAssembly.Memory, `${rName}: memory export`);
  assert.equal(typeof ex.stave_last_panic_ptr, 'function');
  assert.equal(typeof ex.stave_last_panic_len, 'function');

  // Loops + switch + indirect calls (fn item + capturing closure).
  // a=6 -> i in 0..6 skipping 2: 0+1+3+4+5 = 13 -> +5 = 18. b=7 -> 107 -> +4 = 111. 18+111 = 129.
  assert.equal(ex.check_ops(6, 7), 129, `${rName}: check_ops(6, 7)`);
  // a=10 -> breaks at 7: 0+1+3+4+5+6 = 19 -> +5 = 24. b=20 -> 60 -> +4 = 64. 24+64 = 88.
  assert.equal(ex.check_ops(10, 20), 88, `${rName}: check_ops(10, 20)`);
  assert.equal(ex.check_ops(0, 7), 0, `${rName}: check_ops(0, 7) Option.None`);

  assert.equal(ex.add_u32(0xffffffff, 2) >>> 0, 1, `${rName}: add_u32 wrap`);
  assert.equal(ex.div_i64(-42n, 5n), -8n, `${rName}: div_i64(-42, 5)`);
  assert.equal(ex.rem_i64(-42n, 5n), -2n, `${rName}: rem_i64(-42, 5)`);
  assert.equal(ex.trap_div_const_i8(-127), 127, `${rName}: trap_div_const_i8(-127)`);
  assert.equal(ex.trap_div_const_i16(-32767), 32767, `${rName}: trap_div_const_i16(-32767)`);
  assert.equal(ex.trap_div_const_i32(-2147483647), 2147483647, `${rName}: trap_div_const_i32(-2147483647)`);
  assert.equal(ex.trap_div_const_i64(-9223372036854775807n), 9223372036854775807n, `${rName}: trap_div_const_i64(-MAX)`);
  assert.equal(ex.trap_div_const_i8x4(-127), 127, `${rName}: trap_div_const_i8x4(-127)`);
  assert.equal(ex.trap_div_const_i16x4(-32767), 32767, `${rName}: trap_div_const_i16x4(-32767)`);
  assert.equal(ex.trap_div_const_i32x2(-2147483647), 2147483647, `${rName}: trap_div_const_i32x2(-2147483647)`);
  assert.equal(ex.trap_div_lanes_i8(-127, -1), 127, `${rName}: trap_div_lanes_i8(-127, -1)`);
  assert.equal(ex.trap_div_lanes_u32(42, 6) >>> 0, 7, `${rName}: trap_div_lanes_u32(42, 6)`);
  assert.equal(ex.contract_elided(0), 20, `${rName}: contract_elided(0)`);
  assert.equal(ex.contract_elided(3), 140, `${rName}: contract_elided(3)`);
  assert.equal(ex.contract_elided(7), 140, `${rName}: contract_elided(7)`);
  assert.equal(ex.contract_requires_trap(2), 2, `${rName}: contract_requires_trap(2)`);
  assert.equal(ex.contract_export_requires(3), 4, `${rName}: contract_export_requires(3)`);
  assert.equal(ex.contract_ensures_trap(5), 5, `${rName}: contract_ensures_trap(5)`);
  assert.equal(ex.static_elem_u32_field(2) >>> 0, 260, `${rName}: static_elem_u32_field(2)`);
  assert.equal(ex.static_elem_tuple_and_f64(2), 336n, `${rName}: static_elem_tuple_and_f64(2)`);
  assert.equal(ex.static_elem_2d_and_cast(2), 344, `${rName}: static_elem_2d_and_cast(2)`);
  assert.equal(ex.static_elem_enum_match(1), 25n, `${rName}: static_elem_enum_match(1)`);
  assert.equal(ex.static_elem_enum_match(2), 35n, `${rName}: static_elem_enum_match(2)`);
  assert.equal(ex.static_elem_slice_len_field(2) >>> 0, 30, `${rName}: static_elem_slice_len_field(2)`);
  assert.equal(ex.static_elem_loop_field(3) >>> 0, 60, `${rName}: static_elem_loop_field(3)`);
  assert.equal(ex.static_elem_atomic_u64(2), 300n, `${rName}: static_elem_atomic_u64(2)`);
  assert.ok(Math.abs(ex.mix_f32(1.5, 0.25) - 4.0) < 1e-6, `${rName}: mix_f32`);
  const simdRes = ex.simd_exercise(100) >>> 0;
  assert.ok(simdRes !== 0, `${rName}: simd_exercise returned ${simdRes}`);
  assert.equal(simdRes, ex.simd_exercise(100) >>> 0, `${rName}: simd_exercise deterministic`);

  // Saturating float-to-int casts (`as|`).
  assert.equal(ex.sat_f32_i32(NaN), 0, `${rName}: NaN as| i32 == 0`);
  assert.equal(ex.sat_f32_i32(1e30), 2147483647, `${rName}: +huge as| i32 == INT_MAX`);
  assert.equal(ex.sat_f32_i32(-1e30), -2147483648, `${rName}: -huge as| i32 == INT_MIN`);
  assert.equal(ex.sat_f64_u32(-5.0) >>> 0, 0, `${rName}: -5.0 as| u32 == 0`);
  assert.equal(ex.sat_f64_u32(1e20) >>> 0, 0xffffffff, `${rName}: +huge as| u32 == UINT_MAX`);
  assert.equal(ex.sat_f64_u32(NaN) >>> 0, 0, `${rName}: NaN as| u32 == 0`);

  // Saturating integer vector casts clamp each lane; the wrapping cast truncates.
  {
    const xs = [-1n, 2147483647n, -2147483648n, 70000n, 9223372036854775807n, -5n, -32769n, 300n];
    const want = [
      [-1n, 32767n, -32768n, 32767n, -1n, -5n, -32768n, 300n],
      [0n, 65535n, 0n, 65535n, 0n, 0n, 0n, 300n],
      [9223372036854775807n, 2147483647n, 9223372036854775807n, 70000n, 9223372036854775807n, 9223372036854775807n, 9223372036854775807n, 300n],
      [0n, 2147483647n, 0n, 70000n, 4294967295n, 0n, 0n, 300n],
      [0n, 0n, 0n, 255n, 0n, 0n, 255n, 255n],
      [-1n, -1n, 0n, 4464n, -1n, -5n, 32767n, 300n],
    ];
    for (let c = 0; c < want.length; c++) {
      for (let k = 0; k < xs.length; k++) {
        assert.equal(ex.vec_cast_lane(c, xs[k]), want[c][k], `${rName}: vec cast case ${c} lane ${k}`);
      }
    }
  }

  // Allocator + realloc + dealloc + memory.copy + memory.fill + pointer args/returns.
  const srcPtr = ex.buf_alloc(64);
  const dstPtr = ex.buf_alloc(32);
  assert.ok(srcPtr !== 0 && dstPtr !== 0);
  {
    const mem = new Uint8Array(ex.memory.buffer);
    for (let i = 0; i < 64; i++) mem[srcPtr + i] = i + 1;
  }
  const dstPtr2 = ex.buf_realloc(dstPtr, 32, 64);
  assert.ok(dstPtr2 !== 0);
  const sum = ex.buf_copy_fill_sum(dstPtr2, srcPtr, 64, 0x77);
  assert.equal(sum, (64 * 65) / 2, `${rName}: memory.copy sum`);
  {
    const mem = new Uint8Array(ex.memory.buffer);
    for (let i = 0; i < 32; i++) assert.equal(mem[dstPtr2 + i], 0x77, `${rName}: memory.fill byte`);
    for (let i = 32; i < 64; i++) assert.equal(mem[dstPtr2 + i], i + 1, `${rName}: memory.copy tail`);
  }
  ex.buf_free(srcPtr, 64);
  ex.buf_free(dstPtr2, 64);

  // Multi-MB transient buffer reuse across 12 rounds of 4 MiB = 48 MiB total churn.
  const beforeBytes = ex.memory.buffer.byteLength;
  const churn = ex.vec_churn(12, 4);
  assert.equal(churn >>> 0, 12 * (0x5a + 0xa5 + 7), `${rName}: vec_churn checksum`);
  const afterBytes = ex.memory.buffer.byteLength;
  assert.ok(
    afterBytes <= beforeBytes + 16 * 1024 * 1024,
    `${rName}: multi-MB allocator reuse failed (before=${beforeBytes}, after=${afterBytes})`,
  );

  // Panic handling on fresh instances: Assert, Bounds, Overflow.
  const readPanic = (pInst) => {
    const ptr = pInst.exports.stave_last_panic_ptr();
    const len = pInst.exports.stave_last_panic_len();
    assert.ok(ptr > 0 && len > 0, `${rName}: non-empty panic buffer`);
    return new TextDecoder('utf-8').decode(new Uint8Array(pInst.exports.memory.buffer, ptr, len));
  };

  {
    const pInst = new WebAssembly.Instance(mod, { env: {} });
    assert.throws(() => pInst.exports.panic_assert(0), WebAssembly.RuntimeError);
    const msg = readPanic(pInst);
    assert.match(msg, /^panic: Assert at /, `${rName}: Assert panic header: ${msg}`);
    assert.match(msg, /wasm assert tripped/, `${rName}: Assert panic message: ${msg}`);
  }
  {
    const pInst = new WebAssembly.Instance(mod, { env: {} });
    assert.throws(() => pInst.exports.panic_bounds(99), WebAssembly.RuntimeError);
    const msg = readPanic(pInst);
    assert.match(msg, /^panic: Bounds at /, `${rName}: Bounds panic header: ${msg}`);
  }
  {
    const pInst = new WebAssembly.Instance(mod, { env: {} });
    assert.throws(() => pInst.exports.bounds_slice_hi_const(3), WebAssembly.RuntimeError);
    const msg = readPanic(pInst);
    assert.match(msg, /^panic: Bounds at /, `${rName}: bounds_slice_hi_const header: ${msg}`);
  }
  {
    const pInst = new WebAssembly.Instance(mod, { env: {} });
    assert.throws(() => pInst.exports.panic_overflow(2147483647, 1), WebAssembly.RuntimeError);
    const msg = readPanic(pInst);
    assert.match(msg, /^panic: Overflow at /, `${rName}: Overflow panic header: ${msg}`);
  }
  {
    const pInst = new WebAssembly.Instance(mod, { env: {} });
    assert.throws(() => pInst.exports.div_i64(-9223372036854775808n, -1n), WebAssembly.RuntimeError);
    const msg = readPanic(pInst);
    assert.match(msg, /^panic: Overflow at /, `${rName}: i64 div Overflow panic header: ${msg}`);
  }
  const hasSite = !rName.includes('-rel.');
  for (const [fn, args, kind] of [
    ['trap_div_const_i8', [-128], 'Overflow'],
    ['trap_div_const_i16', [-32768], 'Overflow'],
    ['trap_div_const_i32', [-2147483648], 'Overflow'],
    ['trap_div_const_i64', [-9223372036854775808n], 'Overflow'],
    ['trap_div_const_i8x4', [-128], 'Overflow'],
    ['trap_div_const_i16x4', [-32768], 'Overflow'],
    ['trap_div_const_i32x2', [-2147483648], 'Overflow'],
    ['trap_div_lanes_i8', [-128, -1], 'Overflow'],
    ['trap_div_lanes_i8', [10, 0], 'DivByZero'],
    ['trap_div_lanes_u32', [10, 0], 'DivByZero'],
  ]) {
    const pInst = new WebAssembly.Instance(mod, { env: {} });
    assert.throws(() => pInst.exports[fn](...args), WebAssembly.RuntimeError, `${rName}: ${fn}(${args}) should trap`);
    const msg = readPanic(pInst);
    assert.match(msg, new RegExp(`^panic: ${kind} at `), `${rName}: ${fn}(${args}) panic header: ${msg}`);
    if (hasSite) {
      assert.match(msg, /src\/lib\.stv:\d+:\d+/, `${rName}: ${fn}(${args}) caller site: ${msg}`);
    }
  }
  {
    const pInst = new WebAssembly.Instance(mod, { env: {} });
    assert.throws(() => pInst.exports.contract_requires_trap(4), WebAssembly.RuntimeError);
    const msg = readPanic(pInst);
    assert.match(msg, /^panic: Contract at /, `${rName}: Contract requires_trap header: ${msg}`);
    assert.match(msg, /i < n/, `${rName}: Contract requires_trap clause: ${msg}`);
  }
  {
    const pInst = new WebAssembly.Instance(mod, { env: {} });
    assert.throws(() => pInst.exports.contract_export_requires(10), WebAssembly.RuntimeError);
    const msg = readPanic(pInst);
    assert.match(msg, /^panic: Contract at /, `${rName}: Contract export_requires header: ${msg}`);
    assert.match(msg, /x < 10/, `${rName}: Contract export_requires clause: ${msg}`);
  }
  {
    const pInst = new WebAssembly.Instance(mod, { env: {} });
    assert.throws(() => pInst.exports.contract_ensures_trap(10), WebAssembly.RuntimeError);
    const msg = readPanic(pInst);
    assert.match(msg, /^panic: Contract at /, `${rName}: Contract ensures_trap header: ${msg}`);
    assert.match(msg, /result < 10/, `${rName}: Contract ensures_trap clause: ${msg}`);
  }
  passed++;
}

for (const nName of [
  'narrow-dbg.wasm', 'narrow-simd128.wasm', 'narrow-simd128-rel.wasm',
  'half-dbg.wasm', 'half-simd128.wasm', 'half-simd128-rel.wasm',
  'vec_shuffle-dbg.wasm', 'vec_shuffle-simd128.wasm', 'vec_shuffle-simd128-rel.wasm',
  'vec_build-dbg.wasm', 'vec_build-simd128.wasm', 'vec_build-simd128-rel.wasm',
  'vec_half_shuffle-dbg.wasm', 'vec_half_shuffle-simd128.wasm', 'vec_half_shuffle-simd128-rel.wasm',
  'vec_half_build-dbg.wasm', 'vec_half_build-simd128.wasm', 'vec_half_build-simd128-rel.wasm',
  'vec_narrow_sat_unsigned-dbg.wasm', 'vec_narrow_sat_unsigned-simd128.wasm', 'vec_narrow_sat_unsigned-simd128-rel.wasm',
]) {
  const nBytes = fs.readFileSync(`${dir}/${nName}`);
  assert.equal(hasSimd128InCode(nBytes), !nName.endsWith('-dbg.wasm'), `${nName}: 0xFD instructions iff simd128`);
  const nInst = new WebAssembly.Instance(loadWasm(nName), { env: {} });
  try {
    nInst.exports._start();
  } catch (e) {
    const ptr = nInst.exports.stave_last_panic_ptr();
    const len = nInst.exports.stave_last_panic_len();
    const msg = new TextDecoder('utf-8').decode(new Uint8Array(nInst.exports.memory.buffer, ptr, len));
    assert.fail(`${nName}: ${e} ${msg}`);
  }
  passed++;
}

{
  const lines = fs.readFileSync(`${dir}/prog-timings.err`, 'utf8').trim().split('\n');
  const timingsLine = lines.find((l) => l.startsWith('{"kind":"timings"'));
  assert.ok(timingsLine, 'prog-timings.err: missing JSON timings line');
  const timings = JSON.parse(timingsLine);
  const cg = timings.stages.find((s) => s.stage === 'codegen');
  assert.ok(cg, 'prog-timings.err: missing codegen stage');
  assert.ok(Number.isInteger(cg.fallbacks) && cg.fallbacks >= 0, `prog-timings.err: invalid codegen.fallbacks: ${cg.fallbacks}`);
  console.log(`wasm-gate: prog-simd128 codegen fallbacks=${cg.fallbacks}`);
}

console.log(`wasm-gate: ok (${passed} wasm modules validated and executed in node)`);
EOF

"$NODE" "$OUT/verify.mjs" "$OUT"

# 3. Function names: debug images and `--release --names` images carry the `name` custom section
#    (subsection 1, sorted dense function indices, Stave paths), `--release` alone none; the
#    named release image is the plain one plus the appended section, byte for byte.
"$S1" build "$OUT/prog" --release --names --target wasm32 -o "$OUT/prog-rel-names.wasm"
"$S1" build "$OUT/reactor" --release --names --target wasm32 -o "$OUT/reactor-rel-names.wasm"
cat > "$OUT/names.mjs" <<'EOF'
import fs from 'node:fs';
import assert from 'node:assert/strict';

const dir = process.argv[2];

function uleb(b, pos) {
  let res = 0;
  let shift = 0;
  for (;;) {
    const x = b[pos.i++];
    res += (x & 0x7f) * 2 ** shift;
    if ((x & 0x80) === 0) return res;
    shift += 7;
  }
}

function sections(b) {
  const out = [];
  const pos = { i: 8 };
  while (pos.i < b.length) {
    const start = pos.i;
    const id = b[pos.i++];
    const len = uleb(b, pos);
    out.push({ id, start, body: pos.i, end: pos.i + len });
    pos.i += len;
  }
  return out;
}

function vecCount(b, sec) {
  return sec ? uleb(b, { i: sec.body }) : 0;
}

function decodeNames(name, bytes) {
  const mod = new WebAssembly.Module(bytes);
  const custom = WebAssembly.Module.customSections(mod, 'name');
  assert.equal(custom.length, 1, `${name}: one name section`);
  const b = new Uint8Array(custom[0]);
  const pos = { i: 0 };
  assert.equal(b[pos.i++], 1, `${name}: function names subsection`);
  const subLen = uleb(b, pos);
  assert.equal(pos.i + subLen, b.length, `${name}: one subsection fills the section`);
  const n = uleb(b, pos);
  const names = [];
  const dec = new TextDecoder('utf-8', { fatal: true });
  for (let k = 0; k < n; k++) {
    assert.equal(uleb(b, pos), k, `${name}: entry ${k} has function index ${k}`);
    const len = uleb(b, pos);
    names.push(dec.decode(b.subarray(pos.i, pos.i + len)));
    pos.i += len;
  }
  assert.equal(pos.i, b.length, `${name}: exact subsection size`);
  const secs = sections(bytes);
  const nFuncs = vecCount(bytes, secs.find((s) => s.id === 2)) + vecCount(bytes, secs.find((s) => s.id === 10));
  assert.equal(n, nFuncs, `${name}: a name for every function index`);
  assert.equal(secs[secs.length - 1].id, 0, `${name}: name section last`);
  return names;
}

function read(name) {
  const bytes = fs.readFileSync(`${dir}/${name}`);
  assert.equal(WebAssembly.validate(bytes), true, `${name}: WebAssembly.validate failed`);
  return bytes;
}

for (const name of ['prog-rel.wasm', 'reactor-rel.wasm']) {
  const mod = new WebAssembly.Module(read(name));
  assert.equal(WebAssembly.Module.customSections(mod, 'name').length, 0, `${name}: no name section without --names`);
}
for (const [plain, named] of [['prog-rel.wasm', 'prog-rel-names.wasm'], ['reactor-rel.wasm', 'reactor-rel-names.wasm']]) {
  const p = read(plain);
  const q = read(named);
  const secs = sections(q);
  const last = secs[secs.length - 1];
  assert.equal(last.end, q.length, `${named}: name section ends the module`);
  assert.equal(Buffer.compare(q.subarray(0, last.start), p), 0, `${named}: ${plain} plus the name section`);
  console.log(`wasm-gate: ${named}: name section ${q.length - p.length} bytes on ${p.length}`);
}
for (const name of ['prog-dbg.wasm', 'prog-rel-names.wasm']) {
  const names = decodeNames(name, read(name));
  assert.equal(names[names.length - 1], '_start', `${name}: _start named, last`);
  assert.ok(names.some((s) => /^[A-Za-z_][\w.]*\.main$/.test(s)), `${name}: fn main named by its path`);
}
for (const name of ['reactor-dbg.wasm', 'reactor-rel-names.wasm']) {
  const names = decodeNames(name, read(name));
  const fn = names.find((s) => /^[A-Za-z_][\w.]*\.add_u32$/.test(s));
  assert.ok(fn, `${name}: extern "C" fn add_u32 named by its path`);
  assert.ok(names.includes(`${fn}#export`), `${name}: its export trampoline named ${fn}#export`);
  console.log(`wasm-gate: ${name}: ${names.length} names, e.g. ${fn}`);
}
console.log('wasm-gate: name sections ok');
EOF
"$NODE" "$OUT/names.mjs" "$OUT"
