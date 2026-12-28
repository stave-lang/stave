#!/usr/bin/env python3
import argparse
import concurrent.futures
import dataclasses
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time

INTS = ["u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "usize", "isize"]
FIXED_INTS = ["u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64"]
BITS = {
    "u8": 8,
    "u16": 16,
    "u32": 32,
    "u64": 64,
    "i8": 8,
    "i16": 16,
    "i32": 32,
    "i64": 64,
    "usize": 64,
    "isize": 64,
}
FLT = ["f32", "f64"]

VECS128 = {
    "u8x16": ("u8", 16),
    "i8x16": ("i8", 16),
    "u16x8": ("u16", 8),
    "i16x8": ("i16", 8),
    "u32x4": ("u32", 4),
    "i32x4": ("i32", 4),
    "u64x2": ("u64", 2),
    "i64x2": ("i64", 2),
    "u8x8": ("u8", 8),
    "i16x4": ("i16", 4),
    "u32x2": ("u32", 2),
}
FVECS128 = {
    "f32x4": ("f32", 4),
    "f64x2": ("f64", 2),
}
VECS_WIDE = {
    "u8x32": ("u8", 32),
    "i8x32": ("i8", 32),
    "u16x16": ("u16", 16),
    "i16x16": ("i16", 16),
    "u32x8": ("u32", 8),
    "i32x8": ("i32", 8),
    "u64x4": ("u64", 4),
    "i64x4": ("i64", 4),
    "u8x64": ("u8", 64),
    "i8x64": ("i8", 64),
    "u16x32": ("u16", 32),
    "i16x32": ("i16", 32),
    "u32x16": ("u32", 16),
    "i32x16": ("i32", 16),
    "u64x8": ("u64", 8),
    "i64x8": ("i64", 8),
}
FVECS_WIDE = {
    "f32x8": ("f32", 8),
    "f64x4": ("f64", 4),
    "f32x16": ("f32", 16),
    "f64x8": ("f64", 8),
}
ALL_IVECS = {**VECS128, **VECS_WIDE}
ALL_FVECS = {**FVECS128, **FVECS_WIDE}
ALL_VECS = {**ALL_IVECS, **ALL_FVECS}

KINDS = [
    "scalar",
    "bools",
    "loops",
    "aggregates",
    "calls",
    "vec128",
    "vecwide",
    "narrow",
    "fma",
    "minmax",
    "alias_mut",
    "struct_ret",
    "early_exit",
    "nested_loops",
    "int_edges",
    "traps",
    "loop_traps",
    "all",
]

NON_TRAP_KINDS = [
    "scalar",
    "bools",
    "loops",
    "aggregates",
    "calls",
    "vec128",
    "vecwide",
    "narrow",
    "fma",
    "minmax",
    "alias_mut",
    "struct_ret",
    "early_exit",
    "nested_loops",
    "int_edges",
]

DEFAULT_OPT_CONFIGS = ["debug", "opt-base", "opt-noinline", "opt-full"]
OPT_PHASE_SWITCHES = ["mem", "scalar", "loops", "site", "late"]

ALL_LEGS = [
    "x64-debug",
    "x64-release",
    "x64-v3",
    "x64-v4",
    "wasm32-debug",
    "wasm32-release",
    "wasm32+simd128-debug",
    "wasm32+simd128-release",
    "a64-debug",
    "a64-release",
]

DEFAULT_COMPARE_LEGS = [leg for leg in ALL_LEGS if leg != "x64-debug"]

F32_SPECIAL_BITS = [
    0x7FC00000,
    0x7FC00001,
    0xFFC00005,
    0x7F800001,
    0xFF800001,
    0x7F800000,
    0xFF800000,
    0x00000000,
    0x80000000,
    0x3F800000,
    0xBF800000,
    0x00000001,
    0x80000001,
    0x40400000,
    0xC1200000,
    0x7F7FFFFF,
]

F64_SPECIAL_BITS = [
    0x7FF8000000000000,
    0x7FF8000000000001,
    0xFFF8000000000005,
    0x7FF0000000000001,
    0xFFF0000000000001,
    0x7FF0000000000000,
    0xFFF0000000000000,
    0x0000000000000000,
    0x8000000000000000,
    0x3FF0000000000000,
    0xBFF0000000000000,
    0x0000000000000001,
    0x8000000000000001,
    0x4008000000000000,
    0xC024000000000000,
    0x7FEFFFFFFFFFFFFF,
]

EDGE_INTS = {
    "u8": [0, 1, 2, 127, 128, 254, 255],
    "i8": [-128, -127, -1, 0, 1, 126, 127],
    "u16": [0, 1, 127, 128, 255, 256, 32767, 32768, 65535],
    "i16": [-32768, -32767, -256, -129, -128, -1, 0, 1, 127, 128, 255, 32767],
    "u32": [0, 1, 255, 256, 32767, 32768, 65535, 65536, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF],
    "i32": [-2147483648, -65537, -32769, -32768, -129, -1, 0, 1, 127, 255, 32767, 32768, 65535, 2147483647],
    "u64": [
        0,
        1,
        5,
        0x7FFFFFFF,
        0x80000000,
        0xFFFFFFFF,
        0x100000003,
        0x200000007,
        0x500000007,
        0x7FFFFFFFFFFFFFFF,
        0x8000000000000000,
        0xFFFFFFFFFFFFFFFF,
    ],
    "i64": [
        -9223372036854775808,
        -21474836487,
        -4294967299,
        -2147483649,
        -2147483648,
        -65536,
        -1,
        0,
        1,
        4294967295,
        4294967299,
        8589934599,
        17179869193,
        9223372036854775807,
    ],
}

SHARED_HELPERS = """fn rp_mix(h: u64, x: u64) -> u64 {
    return (h ^ x) *% 1099511628211u64;
}

fn rp_any(k: usize) -> usize {
    return k;
}

fn rp_mix_bool(h: u64, c: bool) -> u64 {
    return h *% 31u64 +% c.select(1u64, 2u64);
}

fn rp_mix_f32(h: u64, x: f32) -> u64 {
    let b = if x.is_nan() then 0x7fc00000u32 else mem.f32_bits(x);
    return rp_mix(h, b as u64);
}

fn rp_mix_f64(h: u64, x: f64) -> u64 {
    let b = if x.is_nan() then 0x7ff8000000000000u64 else mem.f64_bits(x);
    return rp_mix(h, b);
}

rec fn rp_leaf(a: u64, b: u64, d: u64) -> u64 {
    if d > 0 { return rp_leaf(b, a, d - 1) +% 1; }
    return (a ^ 77) *% 31 +% b;
}

rec fn rp_leafb(c: bool, b: u64, d: u64) -> u64 {
    if d > 0 { return rp_leafb(!c, b, d - 1) +% 1; }
    return c.select(b, b ^ 1023);
}

rec fn rp_leaff(x: f64, d: u64) -> f64 {
    if d > 0 { return rp_leaff(x * 0.5, d - 1); }
    return x.abs() * 0.25;
}

rec fn rp_leafs(xs: &[u64], d: u64) -> u64 {
    if d > 0 { return rp_leafs(xs, d - 1) +% 1; }
    let mut h: u64 = xs.len() as u64;
    for x in xs { h = h *% 31 +% *x; }
    return h;
}

fn rp_aligned_mut_u32(buf: &mut [u32x4; 2]) -> &mut [u32 align 16] from buf {
    let a = buf as *mut [u32x4; 2] as usize;
    let mut parts: [usize; 2] = [a, 8];
    let q = &mut parts as *mut [usize; 2] as *mut &mut [u32 align 16];
    return unsafe("buf holds 8 u32 at a 16-byte aligned address, lent while the view lives; q points to parts, held exclusively here") q.read();
}
"""

NODE_RUNNER = r"""
const fs = require("fs");
const path = process.argv[2];
const bytes = fs.readFileSync(path);
let valid = false;
try {
  valid = WebAssembly.validate(bytes);
} catch (e) {
  console.log(JSON.stringify({ status: "invalid", error: String(e.message || e) }));
  process.exit(0);
}
if (!valid) {
  console.log(JSON.stringify({ status: "invalid", error: "WebAssembly.validate returned false" }));
  process.exit(0);
}
let mod;
try {
  mod = new WebAssembly.Module(bytes);
} catch (e) {
  console.log(JSON.stringify({ status: "invalid", error: String(e.message || e) }));
  process.exit(0);
}
let inst;
try {
  inst = new WebAssembly.Instance(mod, { env: {} });
} catch (e) {
  console.log(JSON.stringify({ status: "invalid", error: String(e.message || e) }));
  process.exit(0);
}
try {
  inst.exports._start();
  console.log(JSON.stringify({ status: "ok" }));
} catch (e) {
  let msg = "";
  let panic_read_error = "";
  try {
    if (typeof inst.exports.stave_last_panic_ptr === "function" && typeof inst.exports.stave_last_panic_len === "function") {
      const ptr = inst.exports.stave_last_panic_ptr();
      const len = inst.exports.stave_last_panic_len();
      if (ptr > 0 && len > 0) {
        msg = new TextDecoder("utf-8").decode(new Uint8Array(inst.exports.memory.buffer, ptr, len));
      }
    }
  } catch (ie) {
    panic_read_error = String(ie && ie.message || ie);
  }
  console.log(JSON.stringify({ status: "trap", error_name: String(e && e.name || "Error"), panic: msg, panic_read_error, error: String(e && e.message || e) }));
}
"""

LEG_CONFIGS = {
    "x64-debug": ("x86_64-linux", False, "native"),
    "x64-release": ("x86_64-linux", True, "native"),
    "x64-v3": ("x86_64-linux-v3", True, "native"),
    "x64-v4": ("x86_64-linux-v4", True, "sde"),
    "wasm32-debug": ("wasm32", False, "wasm"),
    "wasm32-release": ("wasm32", True, "wasm"),
    "wasm32+simd128-debug": ("wasm32+simd128", False, "wasm"),
    "wasm32+simd128-release": ("wasm32+simd128", True, "wasm"),
    "a64-debug": ("aarch64-linux", False, "a64"),
    "a64-release": ("aarch64-linux", True, "a64"),
}


def typed_int(t, val):
    if val < 0:
        if t == "i64" and val == -(1 << 63):
            return "(-9223372036854775807i64 -% 1i64)"
        if t == "i32" and val == -(1 << 31):
            return "(-2147483647i32 -% 1i32)"
        if t == "i16" and val == -(1 << 15):
            return "(-32767i16 -% 1i16)"
        if t == "i8" and val == -(1 << 7):
            return "(-127i8 -% 1i8)"
        return f"(-{-val}{t})"
    return f"{val}{t}"


def signed_min_lit(t):
    b = BITS[t]
    if t[0] == "i":
        return typed_int(t, -(1 << (b - 1)))
    return f"0{t}"


def signed_max_lit(t):
    b = BITS[t]
    if t[0] == "i":
        return typed_int(t, (1 << (b - 1)) - 1)
    return typed_int(t, (1 << b) - 1)


def is_release_wasm(leg):
    return leg in ("wasm32-release", "wasm32+simd128-release")


def parse_panic(text):
    lines = text.splitlines()
    for i, line in enumerate(lines):
        m = re.match(r"^panic:\s+(\S+)\s+at\s+([^:]+):(\d+):(\d+)", line)
        if m:
            kind = m.group(1)
            fbase = os.path.basename(m.group(2))
            ln = int(m.group(3))
            raw = line.strip()
            if i + 1 < len(lines) and lines[i + 1].strip():
                raw = raw + "\n" + lines[i + 1].strip()
            return (kind, fbase, ln, raw)
    for line in lines:
        if line.startswith("signal "):
            return ("signal", line.strip(), 0, line.strip())
    return None


@dataclasses.dataclass
class ProgBundle:
    seed: int
    kind: str
    ns: str
    decls: str
    entry_name: str
    is_trapping: bool = False


class BaseGen:
    def __init__(self, seed, ns, kind):
        self.seed = seed
        self.ns = ns
        self.kind = kind
        self.r = random.Random(seed)
        self.n = 0
        self.structs = []
        self.fns = []
        self.recs = set()
        self.apps = set()
        self.out = []
        self.itypes = self.r.sample(INTS, self.r.randint(2, 5))
        if self.r.random() < 0.7 and "u64" not in self.itypes:
            self.itypes.append("u64")
        self.wfloat = self.r.random() if self.r.random() < 0.55 else 0.0
        self.wvec = self.r.random() if self.r.random() < 0.35 else 0.0
        self.wagg = 0.0

    def nm(self, p="v"):
        self.n += 1
        return f"{self.ns}_{p}{self.n}"

    def pick(self, xs):
        return xs[self.r.randrange(len(xs))]

    def ity(self):
        return self.pick(self.itypes)

    def const_val(self, t, big=False):
        r = self.r
        b = BITS[t]
        if big and t in ("u64", "usize") and r.random() < 0.4:
            return r.randrange(1 << 40, 1 << 63)
        if big and t in ("i64", "isize") and r.random() < 0.4:
            v = r.randrange(1 << 40, 1 << 62)
            return -v if r.random() < 0.35 else v
        if big and t == "u32" and r.random() < 0.35:
            return r.randrange(1 << 20, 1 << 31)
        if big and t == "i32" and r.random() < 0.35:
            v = r.randrange(1 << 20, 1 << 30)
            return -v if r.random() < 0.35 else v
        k = r.random()
        if k < 0.45:
            v = r.randrange(0, 34)
        elif k < 0.65:
            v = 1 << r.randrange(0, b - 1)
        elif k < 0.78:
            v = (1 << r.randrange(1, b)) - 1
        elif k < 0.9:
            v = r.randrange(0, 1 << min(b - 1, 13))
        else:
            v = r.randrange(0, 1 << (b - 1))
        if t[0] == "i":
            v &= (1 << (b - 1)) - 1
            if r.random() < 0.35 and v:
                return -v
        return v

    def const_lit(self, t, big=False):
        return typed_int(t, self.const_val(t, big=big))

    def perm(self, n):
        r = self.r
        k = r.random()
        if k < 0.2:
            return list(range(n))[::-1]
        if k < 0.4:
            j = r.randrange(1, n)
            return [(i + j) % n for i in range(n)]
        if k < 0.55:
            return [r.randrange(n)] * n
        if k < 0.7:
            c = r.choice([
                [i // 2 for i in range(n)],
                [n // 2 + i // 2 for i in range(n)],
                [(2 * i) % n for i in range(n)],
                [(2 * i + 1) % n for i in range(n)],
                [i & ~1 for i in range(n)],
                [i | 1 for i in range(n)],
                [i ^ 1 for i in range(n)],
            ])
            return c
        return [r.randrange(n) for _ in range(n)]

    def mix_stmt(self, expr, t, ind):
        p = "    " * ind
        if t == "bool":
            return f"{p}h = rp_mix_bool(h, {expr});\n"
        if t in ("u64", "usize"):
            ex = expr if t == "u64" else f"({expr} as u64)"
            return f"{p}h = rp_mix(h, {ex});\n"
        if t in BITS:
            return f"{p}h = rp_mix(h, ({expr} as% u64));\n"
        if t == "f32":
            return f"{p}h = rp_mix_f32(h, {expr});\n"
        if t == "f64":
            return f"{p}h = rp_mix_f64(h, {expr});\n"
        if t in ALL_FVECS:
            lane, n = ALL_FVECS[t]
            arr = self.nm("fa")
            idx = self.nm("fi")
            fnm = "rp_mix_f32" if lane == "f32" else "rp_mix_f64"
            return (
                f"{p}let mut {arr}: [{lane}; {n}] = [0.0{lane}; {n}];\n"
                f"{p}{expr}.store(&mut {arr}, 0);\n"
                f"{p}for {idx} in 0..{n}usize {{ h = {fnm}(h, {arr}[{idx}]); }}\n"
            )
        if t in ALL_IVECS:
            lane, n = ALL_IVECS[t]
            arr = self.nm("ia")
            idx = self.nm("ii")
            if lane == "u64":
                return (
                    f"{p}let mut {arr}: [{lane}; {n}] = [0{lane}; {n}];\n"
                    f"{p}{expr}.store(&mut {arr}, 0);\n"
                    f"{p}for {idx} in 0..{n}usize {{ h = rp_mix(h, {arr}[{idx}]); }}\n"
                )
            return (
                f"{p}let mut {arr}: [{lane}; {n}] = [0{lane}; {n}];\n"
                f"{p}{expr}.store(&mut {arr}, 0);\n"
                f"{p}for {idx} in 0..{n}usize {{ h = rp_mix(h, {arr}[{idx}] as% u64); }}\n"
            )
        if t.startswith("arr:"):
            et = t[4:]
            w = self.nm("w")
            return f"{p}for {w} in &{expr} {{\n{p}    let {w}q = *{w};\n{self.mix_stmt(w + 'q', et, ind + 1)}{p}}}\n"
        if t.startswith("[") and "; " in t:
            et, cnt = t[1:-1].split("; ")
            w = self.nm("ai")
            q = self.nm("aq")
            return f"{p}for {w} in 0..{int(cnt)}usize {{\n{p}    let {q} = {expr}[{w}];\n{self.mix_stmt(q, et, ind + 1)}{p}}}\n"
        for sname, fields in self.structs:
            if sname == t:
                return "".join(self.mix_stmt(f"{expr}.{fn}", ft, ind) for fn, ft in fields)
        raise ValueError(f"cannot mix type {t}")

    def arg_expr(self, t):
        r = self.r
        if t == "bool":
            return f"((s0 >> {r.randrange(0, 60)}) & 1) == 1"
        if t in BITS:
            if r.random() < 0.35:
                return f"(small as% {t})" if t != "u64" else "small"
            return f"(s0 >> {r.randrange(0, 40)})" if t == "u64" else f"((s0 >> {r.randrange(0, 40)}) as% {t})"
        if t == "f32":
            k = r.random()
            if k < 0.25:
                return f"mem.f32_from_bits({self.pick(F32_SPECIAL_BITS):#x}u32)"
            return "(((s0 >> 48) as% i32) as~ f32) * 0.25f32"
        if t == "f64":
            k = r.random()
            if k < 0.25:
                return f"mem.f64_from_bits({self.pick(F64_SPECIAL_BITS):#x}u64)"
            return "(((s0 >> 48) as% i64) as~ f64) * 0.25f64"
        if t in ALL_VECS:
            lane, _ = ALL_VECS[t]
            return f"{t}.splat({self.arg_expr(lane)})"
        for sname, fields in self.structs:
            if sname == t:
                return f"{sname}.{{ {', '.join(f'{fn}: {self.arg_expr(ft)}' for fn, ft in fields)} }}"
        raise ValueError(f"cannot build arg for {t}")


class ExprGen(BaseGen):
    def __init__(self, seed, ns, kind):
        super().__init__(seed, ns, kind)
        if kind == "scalar":
            self.wvec = 0.0
            self.wagg = 0.0
            self.wfloat = self.r.random() if self.r.random() < 0.7 else 0.0
        elif kind == "calls":
            self.wvec = 0.45
            self.wagg = 0.65
            self.wfloat = 0.55

    def ty(self):
        x = self.r.random()
        if x < 0.16:
            return "bool"
        if x < 0.16 + 0.24 * self.wfloat:
            return self.pick(FLT)
        if x < 0.42 + 0.28 * self.wvec and self.wvec > 0:
            return self.pick(list(VECS128) + list(FVECS128))
        if x > 1.0 - 0.25 * self.wagg and self.structs:
            return self.pick(self.structs)[0]
        return self.ity()

    def vars_of(self, env, t):
        return [n for n, ty, _ in env if ty == t]

    def e(self, t, env, d):
        r = self.r
        vs = self.vars_of(env, t)
        if vs and (d <= 0 or r.random() < 0.28):
            return self.pick(vs)
        if t == "bool":
            return self.eb(env, d)
        if t in FLT:
            return self.ef(t, env, d)
        if t in VECS128:
            return self.ev(t, env, d)
        if t in FVECS128:
            return self.efv(t, env, d)
        if t in BITS:
            return self.ei(t, env, d)
        for sname, fields in self.structs:
            if sname == t:
                return f"{sname}.{{ {', '.join(f'{fn}: {self.e(ft, env, min(d - 1, 1))}' for fn, ft in fields)} }}"
        raise ValueError(t)

    def nc(self, fn, t, env):
        vs = self.vars_of(env, t)
        for _ in range(5):
            x = fn()
            if self.ns in x or "h" in x:
                return x
        if vs:
            return self.pick(vs)
        return "h" if t == "u64" else f"(h as% {t})"

    def fields(self, env, t):
        o = []
        for n, ty, _ in env:
            for sname, fields in self.structs:
                if sname == ty:
                    o.extend(f"{n}.{fn}" for fn, ft in fields if ft == t)
            if ty == "arr:" + t:
                o.append(("arr", n))
        return o

    def safe_div_rhs(self, t, env, d):
        b = BITS[t]
        if t[0] == "u" or t == "usize":
            return f"({self.nc(lambda: self.e(t, env, d - 1), t, env)} | 1{t})"
        return typed_int(t, self.r.choice([1, 2, 3, 5, 7, 8, 10, 16, 100]))

    def ei(self, t, env, d):
        r = self.r
        if d <= 0:
            return self.const_lit(t)
        fs = self.fields(env, t)
        if fs and r.random() < 0.22:
            f = self.pick(fs)
            if isinstance(f, tuple):
                return f"{f[1]}[({self.e('usize', env, d - 1)}) & 7]"
            return f
        k = r.randrange(0, 26)
        a = lambda: self.e(t, env, d - 1)
        b = BITS[t]
        if k < 8:
            return f"({a()} {self.pick(['+%', '-%', '*%'])} {a()})"
        if k < 11:
            return f"({a()} {self.pick(['&', '|', '^'])} {a()})"
        if k < 12:
            return f"({a()} {self.pick(['&', '|', '^', '+%', '-%', '*%'])} {self.const_lit(t)})"
        if k < 14:
            return f"({self.nc(a, t, env)} {self.pick(['<<', '>>', '<<%', '>>%'])} {r.randrange(0, b)}{t})"
        if k < 15:
            return f"({self.nc(a, t, env)} {self.pick(['<<%', '>>%'])} {a()})"
        if k < 16:
            return f"({self.nc(a, t, env)} {self.pick(['/', '%'])} {self.safe_div_rhs(t, env, d)})"
        if k < 17:
            return f"({self.nc(a, t, env)} {self.pick(['/', '%'])} {typed_int(t, r.choice([1, 2, 3, 5, 7, 8, 10, 16, 100]))})"
        if k < 20:
            return f"({self.e('bool', env, d - 1)}).select({a()}, {a()})"
        if k < 21:
            o = self.ity()
            if o == t:
                return f"(~{self.nc(a, t, env)})"
            return f"({self.nc(lambda: self.e(o, env, d - 1), o, env)} as% {t})"
        if k < 22:
            m = self.pick(["popcount", "clz", "ctz", "bswap", "reverse_bits", "min", "max", "rotl", "rotr"])
            x = self.nc(a, t, env)
            if m in ("min", "max"):
                return f"{x}.{m}({a()})"
            if m in ("rotl", "rotr"):
                return f"{x}.{m}({r.randrange(0, 70)}u32)"
            if m in ("popcount", "clz", "ctz"):
                return f"({x}.{m}() as% {t})"
            if b == 8 and m == "bswap":
                return x
            return f"{x}.{m}()"
        if k < 23:
            mh = max((1 << (b // 2 - 1)) - 1, 1)
            return f"(({self.nc(a, t, env)} & {mh}{t}) + ({self.nc(a, t, env)} & {mh}{t}))"
        if k < 24 and self.wfloat > 0:
            return f"({self.e(self.pick(FLT), env, d - 1)} as| {t})"
        if k < 25 and self.wvec > 0:
            vt = [v for v in VECS128 if VECS128[v][0] == t and self.vars_of(env, v)]
            if vt:
                v = self.pick(vt)
                meth = self.pick(["reduce_add_wrap", "reduce_min", "reduce_max", "reduce_or", "reduce_and"])
                return f"{self.pick(self.vars_of(env, v))}.{meth}()"
        cands = [f for f in self.fns if f[2] == t]
        if cands and r.random() < 0.55:
            fnm, ps, _ = self.pick(cands)
            args = [self.e(p, env, d - 2) for p in ps]
            if fnm in self.recs:
                args.append("0u64")
            return f"{fnm}({', '.join(args)})"
        return a()

    def eb(self, env, d):
        r = self.r
        vs = self.vars_of(env, "bool")
        if d <= 0:
            if vs:
                return self.pick(vs)
            ints = [ty for _, ty, _ in env if ty in BITS] or ["u64"]
            t = self.pick(ints)
            v = self.vars_of(env, t)
            return f"({self.pick(v)} < {self.const_lit(t)})" if v else "true"
        k = r.randrange(0, 20)
        b = lambda: self.eb(env, d - 1)
        if k < 7:
            t = self.ity()
            x = self.nc(lambda: self.e(t, env, d - 2), t, env)
            y = self.e(t, env, d - 2) if r.random() < 0.5 else self.const_lit(t)
            return f"({x} {self.pick(['<', '<=', '>', '>=', '==', '!='])} {y})"
        if k < 9 and self.wfloat > 0:
            t = self.pick(FLT)
            return f"({self.ef(t, env, d - 2)} {self.pick(['<', '<=', '>', '>=', '==', '!='])} {self.ef(t, env, d - 2)})"
        if k < 11:
            return f"({b()} && {b()})"
        if k < 13:
            return f"({b()} || {b()})"
        if k < 15:
            return f"({b()} & {b()})"
        if k < 17:
            return f"({b()} | {b()})"
        if k < 18:
            return f"({b()} {self.pick(['^', '==', '!='])} {b()})"
        return f"(!{b()})"

    def ef(self, t, env, d):
        r = self.r
        if d <= 0:
            if r.random() < 0.25:
                bits = self.pick(F32_SPECIAL_BITS if t == "f32" else F64_SPECIAL_BITS)
                sfx = "u32" if t == "f32" else "u64"
                return f"mem.{t}_from_bits({bits:#x}{sfx})"
            return f"{self.pick(['0.5', '1.0', '3.25', '100.0', '0.0', '-0.0', '7.0'])}{t}"
        k = r.randrange(0, 14)
        a = lambda: self.ef(t, env, d - 1)
        if k < 6:
            return f"({a()} {self.pick(['+', '-', '*', '/'])} {a()})"
        if k < 7:
            return f"(-{a()})"
        if k < 9:
            return f"({a()}).{self.pick(['min', 'max', 'min_num', 'max_num', 'copysign'])}({a()})"
        if k < 10:
            return f"({a()}).{self.pick(['abs', 'sqrt', 'floor', 'ceil', 'trunc', 'round'])}()"
        if k < 11:
            return f"({self.eb(env, d - 1)}).select({a()}, {a()})"
        if k < 12:
            return f"({a()}).fma({a()}, {a()})"
        i = self.ity()
        if BITS[i] > 16:
            return f"({self.nc(lambda: self.e(i, env, d - 1), i, env)} as~ {t})"
        return a()

    def ev(self, t, env, d):
        r = self.r
        l, n = VECS128[t]
        b = BITS[l]
        if d <= 0:
            return f"{t}.splat({self.e(l, env, 0) if r.random() < 0.5 else self.const_lit(l)})"
        k = r.randrange(0, 20)
        a = lambda: self.ev(t, env, d - 1)
        vv = self.vars_of(env, t)
        q = lambda: self.pick(vv) if vv else f"{t}.splat({self.const_lit(l)})"
        if k < 6:
            return f"({a()} {self.pick(['+%', '-%', '*%'])} {a()})"
        if k < 8:
            return f"({a()} {self.pick(['&', '|', '^'])} {a()})"
        if k < 10:
            return f"({q()} {self.pick(['<<', '>>', '<<%', '>>%'])} {t}.splat({r.randrange(0, b)}{l}))"
        if k < 11:
            return f"({q()} {self.pick(['<<%', '>>%'])} {a()})"
        if k < 14:
            op = self.pick(["<", "<=", ">", ">=", "==", "!="])
            return f"({a()} {op} {a()}).select({a()}, {a()})"
        if k < 15:
            return f"{q()}.{self.pick(['rotl', 'rotr', 'min', 'max', 'andnot'])}({a()})"
        if k < 16:
            meth = self.pick(["popcount", "clz", "bswap", "reverse_bits", "scan_add_wrap"]) if b > 8 else "popcount"
            return f"{q()}.{meth}()"
        if k < 17:
            return f"{q()}.permute::<[{', '.join(str(x) for x in self.perm(n))}]>()"
        if k < 18:
            op = self.pick(["+|", "-|"]) if b <= 16 else "+%"
            return f"({a()} {op} {a()})"
        if k < 19:
            return f"(~{q()})"
        return f"{t}.splat({self.e(l, env, d - 1)})"

    def efv(self, t, env, d):
        r = self.r
        l, _ = FVECS128[t]
        if d <= 0:
            return f"{t}.splat({self.ef(l, env, 0)})"
        a = lambda: self.efv(t, env, d - 1)
        k = r.randrange(0, 12)
        if k < 5:
            return f"({a()} {self.pick(['+', '-', '*', '/'])} {a()})"
        if k < 7:
            return f"({a()} {self.pick(['<', '<=', '>', '>=', '==', '!='])} {a()}).select({a()}, {a()})"
        if k < 9:
            return f"{a()}.{self.pick(['min', 'max', 'min_num', 'max_num'])}({a()})"
        if k < 10:
            return f"{a()}.{self.pick(['abs', 'sqrt', 'floor', 'trunc'])}()"
        return f"{t}.splat({self.ef(l, env, d - 1)})"

    def special(self, env, p):
        r = self.r
        t = self.ity()
        v = self.nm()
        k = r.randrange(0, 7)
        if k < 2:
            x = f"({self.nc(lambda: self.e(t, env, 2), t, env)}) & 7{t}"
            z = self.pick(["bool", t, "u64"])
            arms = [f"0{t} => {self.e(z, env, 1)}"]
            if r.random() < 0.7:
                arms.append(f"{self.pick([f'1{t} | 2{t}', f'1{t}', f'2{t} | 5{t}'])} => {self.e(z, env, 1)}")
            if r.random() < 0.7:
                arms.append(f"3{t} => {self.e(z, env, 1)}")
            if r.random() < 0.5:
                arms.append(f"4{t} => {self.e(z, env, 1)}")
            if r.random() < 0.4:
                arms.append(f"6{t} => {self.e(z, env, 1)}")
            body = "".join(f"{p}    {a},\n" for a in arms)
            dflt = self.e(z, env, 1)
            env.append((v, z, False))
            return f"{p}let {v}: {z} = match {x} {{\n{body}{p}    _ => {dflt},\n{p}}};\n"
        if k < 4:
            m = self.pick(["checked_add", "checked_sub", "checked_mul"])
            lhs = self.nc(lambda: self.e(t, env, 1), t, env)
            rhs = self.e(t, env, 1)
            dflt = self.e(t, env, 1)
            env.append((v, t, False))
            return (
                f"{p}let {v}: {t} = match {lhs}.{m}({rhs}) {{\n"
                f"{p}    Option.Some(z) => z,\n"
                f"{p}    Option.None => {dflt},\n"
                f"{p}}};\n"
            )
        if k < 5 and t in ("u32", "i32", "u64", "i64"):
            a, b = self.nm(), self.nm()
            lhs = self.nc(lambda: self.e(t, env, 1), t, env)
            rhs = self.e(t, env, 1)
            env.append((a, t, False))
            return f"{p}let ({a}, {b}) = {lhs}.mul_wide({rhs});\n"
        if k < 6:
            u = self.ty()
            if u.startswith("arr"):
                u = "u64"
            a, b = self.nm(), self.nm()
            e1 = self.e(t, env, 1)
            e2 = self.e(u, env, 1)
            env.append((a, t, False))
            env.append((b, u, False))
            return f"{p}let ({a}, {b}): ({t}, {u}) = ({e1}, {e2});\n"
        cands = [n for n, ty, _ in env if ty == t]
        if not cands:
            return ""
        q = self.pick(cands)
        arg0 = self.e(t, env, 1)
        self.apps.add(t)
        env.append((v, t, False))
        return (
            f"{p}let {v}: {t} = {self.ns}_app_{t}("
            f"fn(x: {t}) -> {t} {{ return x *% {q} +% {self.const_lit(t)}; }}, {arg0}, 0u64);\n"
        )

    def stmts(self, env, ind, budget, in_loop, ret):
        r = self.r
        p = "    " * ind
        env = list(env)
        o = ""
        count = r.randint(2, 6) if ind > 1 else r.randint(4, 11)
        for _ in range(count):
            if budget[0] <= 0:
                break
            budget[0] -= 1
            k = r.randrange(0, 24)
            mv = [(a, t) for a, t, m in env if m]
            if k < 7 or not mv:
                t = self.ty()
                if r.random() < 0.08 and self.wagg > 0:
                    et = self.ity()
                    v = self.nm()
                    o += f"{p}let mut {v}: [{et}; 8] = [{self.e(et, env, 1)}; 8];\n"
                    env.append((v, "arr:" + et, True))
                    continue
                v = self.nm()
                m = r.random() < 0.5
                o += f"{p}let {'mut ' if m else ''}{v}: {t} = {self.e(t, env, r.randint(1, 3))};\n"
                env.append((v, t, m))
            elif k < 14:
                a, t = self.pick(mv)
                if t.startswith("arr:"):
                    o += f"{p}{a}[({self.e('usize', env, 1)}) & 7] = {self.e(t[4:], env, 2)};\n"
                else:
                    st = [x for x in self.structs if x[0] == t]
                    if st and r.random() < 0.6:
                        fn, ft = self.pick(st[0][1])
                        o += f"{p}{a}.{fn} = {self.e(ft, env, 2)};\n"
                    else:
                        o += f"{p}{a} = {self.e(t, env, r.randint(1, 3))};\n"
            elif k < 18 and ind < 4:
                o += f"{p}if {self.eb(env, r.randint(1, 3))} {{\n{self.stmts(env, ind + 1, budget, in_loop, ret)}{p}}}"
                if r.random() < 0.5:
                    o += f" else {{\n{self.stmts(env, ind + 1, budget, in_loop, ret)}{p}}}"
                o += "\n"
            elif k < 21 and ind < 3:
                idx = self.nm("i")
                lim = r.randint(1, 6)
                it = self.pick(["u64", "usize", "u32", "i32"])
                body = self.stmts(env + [(idx, it, False)], ind + 1, budget, True, ret)
                if r.random() < 0.5:
                    o += f"{p}for {idx} in 0..{lim}{it} {{\n{body}{p}}}\n"
                else:
                    c = f"{idx} < {lim}{it}"
                    if r.random() < 0.4:
                        c += f" && {self.eb(env, 2)}"
                    o += f"{p}let mut {idx}: {it} = 0{it};\n{p}while {c} {{\n{p}    {idx} = {idx} + 1{it};\n{body}{p}}}\n"
            elif k < 22 and r.random() < 0.65:
                o += self.special(env, p)
            elif k < 22 and in_loop and ind > 2:
                o += f"{p}{self.pick(['break', 'continue'])};\n"
                break
            elif k < 23:
                a, t, _ = self.pick(env)
                o += self.mix_stmt(a, t, ind)
            elif ind > 1 and r.random() < 0.4:
                o += f"{p}return {self.e(ret, env, 1)};\n"
                break
        return o

    def build_fn(self, force_many=False):
        r = self.r
        nm = self.nm("f")
        nargs = r.randint(8, 14) if (force_many or r.random() < 0.25) else r.randint(1, 7)
        ps = [(f"p{i}", self.ty()) for i in range(nargs)]
        ret = self.ty()
        if ret in VECS128 or ret in FVECS128 or ret == "bool" or ret in FLT:
            if r.random() < 0.55:
                ret = "u64"
        env = [(n, t, False) for n, t in ps] + [("h", "u64", True)]
        body = f"    let mut h: u64 = {r.randrange(1, 1 << 30)}u64;\n"
        for a, b in ps:
            body += f"    let mut m{a}: {b} = {a};\n"
            env.append(("m" + a, b, True))
        bud = [r.choice([10, 18, 30])]
        rec = r.random() < 0.55
        body += self.stmts(env, 1, bud, False, ret)
        for a, b in ps:
            body += self.mix_stmt("m" + a, b, 1)
        if ret == "u64":
            body += "    return h;\n"
        elif ret in BITS:
            body += f"    return (h >> 7) as% {ret};\n"
        else:
            body += f"    return {self.e(ret, env, 1)};\n"
        sig_ps = [f"{a}: {b}" for a, b in ps] + (["dd: u64"] if rec else [])
        rec_guard = f"    if dd > 0 {{ return {nm}({', '.join(a for a, _ in ps)}, dd - 1); }}\n" if rec else ""
        self.out.append(f"{'rec ' if rec else ''}fn {nm}({', '.join(sig_ps)}) -> {ret} {{\n{rec_guard}{body}}}\n")
        if rec:
            self.recs.add(nm)
        self.fns.append((nm, [t for _, t in ps], ret))

    def bundle(self):
        r = self.r
        if self.wagg > 0:
            for i in range(r.randint(1, 2)):
                sn = f"{self.ns}_S{i}"
                ft_pool = self.itypes + ["bool", "u8", "u32"] + (FLT if self.wfloat > 0 else [])
                fields = [(f"a{j}", self.pick(ft_pool)) for j in range(r.randint(2, 5))]
                self.structs.append((sn, fields))
        n_fns = 2 if self.kind == "calls" else r.randint(1, 3)
        for i in range(n_fns):
            self.build_fn(force_many=(self.kind == "calls" and i == 0))
        decls = ""
        for sn, fields in self.structs:
            decls += f"struct {sn} {{\n" + "".join(f"    {fn}: {ft},\n" for fn, ft in fields) + f"}}\nimpl Copy for {sn} {{}}\n\n"
        for t in sorted(self.apps):
            decls += (
                f"rec fn {self.ns}_app_{t}(f: fn({t}) -> {t}, x: {t}, d: u64) -> {t} {{\n"
                f"    if d > 0 {{ return {self.ns}_app_{t}(f, f(x), d - 1); }}\n"
                f"    return f(x);\n"
                f"}}\n\n"
            )
        decls += "\n".join(self.out)
        en = f"{self.ns}_entry"
        body = f"    let mut h: u64 = {self.seed & 0xFFFFFFFF}u64;\n"
        body += f"    for it in 0..{r.randint(2, 4)}u64 {{\n"
        body += "        let s0 = it *% 11400714819323198485u64 +% h;\n"
        body += "        let small = it & 7u64;\n"
        for nm, ps, ret in self.fns:
            args = [self.arg_expr(t) for t in ps]
            if nm in self.recs:
                args.append("0u64")
            w = self.nm("r")
            body += f"        let {w} = {nm}({', '.join(args)});\n"
            body += self.mix_stmt(w, ret, 2)
        body += "    }\n    return h;\n"
        decls += f"\nrec fn {en}(dd: u64) -> u64 {{\n    if dd > 0 {{ return {en}(dd - 1); }}\n{body}}}\n"
        return ProgBundle(self.seed, self.kind, self.ns, decls, en)


class BoolsGen(BaseGen):
    def bundle(self):
        r = self.r
        en = f"{self.ns}_entry"
        decls = ""
        n_fns = r.randint(1, 2)
        fnames = []
        for fi in range(n_fns):
            fnm = f"{self.ns}_b{fi}"
            fnames.append(fnm)
            flavor = r.choice(["tree", "short_reuse", "nan_cmp"])
            if flavor == "short_reuse":
                body = self._short_reuse_fn()
                sig = "a: usize, b: usize, c: i64, d: u32"
                call_args = "it as usize, (it *% 3 + 1) as usize, ((it as% i64) -% 4), (it as% u32)"
                iters = 32
            elif flavor == "nan_cmp":
                body = self._nan_cmp_fn()
                sig = "x: u64, y: u64, z: u64"
                call_args = "it, (it >> 2) & 7u64, (it >> 4) & 3u64"
                iters = 32
            else:
                body = self._flag_tree_fn()
                sig = "p0: u64, p1: u64, p2: u64, p3: u64"
                call_args = "it & 3u64, (it >> 2) & 3u64, (it >> 4) & 3u64, (it >> 6) & 3u64"
                iters = 64
            call_self = sig.split(",")
            names_only = ", ".join(s.strip().split(":")[0] for s in call_self)
            decls += f"rec fn {fnm}({sig}, dd: u64) -> u64 {{\n    if dd > 0 {{ return {fnm}({names_only}, dd - 1); }}\n{body}}}\n\n"
            fnames[-1] = (fnm, call_args, iters)
        body = "    let mut h: u64 = 17u64;\n"
        for fnm, call_args, iters in fnames:
            body += f"    for it in 0..{iters}u64 {{\n        h = rp_mix(h, {fnm}({call_args}, 0u64));\n    }}\n"
        body += "    return h;\n"
        decls += f"rec fn {en}(dd: u64) -> u64 {{\n    if dd > 0 {{ return {en}(dd - 1); }}\n{body}}}\n"
        return ProgBundle(self.seed, self.kind, self.ns, decls, en)

    def _short_reuse_fn(self):
        r = self.r
        op1 = self.pick(["&&", "||"])
        op2 = self.pick(["&&", "||"])
        k1 = r.randint(1, 10)
        k2 = r.randint(2, 14)
        k3 = r.randint(0, 6)
        k4 = r.randint(3, 12)
        return (
            f"    let hit = (a >= {k1} {op1} b < {k2}) {op2} d > {k3}u32;\n"
            f"    let mut r: i64 = 1;\n"
            f"    if hit {{ r = r +% c *% 3; }} else {{ r = r +% (d as i64) *% 5; }}\n"
            f"    if r > {k4} {{ r = r -% 7; }}\n"
            f"    let x = if hit then r +% (a as% i64) else (b as% i64) -% r;\n"
            f"    let y = if x < -4 then -4 else if x > 9 then 9 else x;\n"
            f"    let all2 = hit && (y >= 0 || c < 0);\n"
            f"    let mut acc: u64 = (r as% u64) ^ (y as% u64);\n"
            f"    if !hit {{ acc = acc +% (d as u64); }}\n"
            f"    if all2 {{ acc = acc *% 31 +% (a as u64); }}\n"
            f"    return acc;\n"
        )

    def _nan_cmp_fn(self):
        r = self.r
        op1 = self.pick(["<", "<=", ">", ">=", "==", "!="])
        op2 = self.pick(["<", "<=", ">", ">=", "==", "!="])
        op3 = self.pick(["<", "<=", ">", ">=", "==", "!="])
        bop = self.pick(["&", "|", "&&", "||", "^"])
        c1 = self.pick(["0.0", "1.0", "0.5", "2.0", "-0.0"])
        return (
            f"    let f0 = ((x & 7u64) as~ f64) / ((y & 7u64) as~ f64);\n"
            f"    let f1 = mem.f64_from_bits({self.pick(F64_SPECIAL_BITS):#x}u64);\n"
            f"    let p = f0 {op1} {c1};\n"
            f"    let q = f0 {op2} f1;\n"
            f"    let s = (z & 3u64) {op3} {r.randint(0, 3)}u64;\n"
            f"    let t = (x & 1u64) == 1u64;\n"
            f"    let u = (p {bop} ((q & s) | t));\n"
            f"    let v = (p & ((q | s) & t));\n"
            f"    let mut h: u64 = u.select(11u64, 29u64) +% v.select(3u64, 7u64);\n"
            f"    if (!q) && (p || s) {{ h = h *% 31 +% 5; }}\n"
            f"    if p {{ h = rp_mix(h, (f0 as| i64) as% u64); }}\n"
            f"    return h;\n"
        )

    def _flag_tree_fn(self):
        r = self.r
        ps = ["p0", "p1", "p2", "p3"]
        ops = self.pick([["&&", "||"], ["&", "|"], ["&&", "||", "&", "|"], ["&", "|", "^", "&&", "||", "==", "!="]])
        bs = []

        def cmp_e():
            a, b = self.pick(ps), self.pick(ps)
            if r.random() < 0.35:
                return f"(({a} as~ f64) / ({b} as~ f64) {self.pick(['<', '<=', '>', '>=', '==', '!='])} {self.pick(['1.0', '0.5', '0.0', '2.0'])})"
            if r.random() < 0.75:
                return f"({a} {self.pick(['<', '<=', '>', '>=', '==', '!='])} {r.randrange(0, 4)}u64)"
            return f"({a} {self.pick(['<', '<=', '>', '>=', '==', '!='])} {b})"

        def btree(d):
            if d <= 0 or r.random() < 0.2:
                if bs and r.random() < 0.45:
                    return self.pick(bs)
                return cmp_e()
            if r.random() < 0.2:
                return f"(!{btree(d - 1)})"
            return f"({btree(d - 1)} {self.pick(ops)} {btree(d - 1)})"

        lines = ["    let mut h: u64 = 1u64;"]
        for i in range(4):
            bn = f"b{i}"
            lines.append(f"    let {bn} = {cmp_e()};")
            bs.append(bn)
        lines.append("    let m1 = (b0 | ((b1 & b2) | b3)).select(1u64, 2u64);")
        lines.append("    let m2 = (b0 & ((b1 | b2) & b3)).select(3u64, 5u64);")
        lines.append("    h = h *% 31 +% m1 +% m2;")
        for _ in range(r.randint(2, 5)):
            if r.random() < 0.4:
                bn = f"b{len(bs)}"
                lines.append(f"    let {bn} = {btree(r.randint(1, 3))};")
                bs.append(bn)
            elif r.random() < 0.7:
                lines.append(f"    h = h *% 31 +% ({btree(r.randint(1, 3))}).select({self.pick(ps)}, 7u64);")
            else:
                lines.append(f"    if {btree(r.randint(1, 2))} {{ h = h *% 17 +% 3u64; }} else {{ h = h ^ 19u64; }}")
        lines.append("    return h;")
        return "\n".join(lines) + "\n"


class LoopsGen(BaseGen):
    def __init__(self, seed, ns, kind):
        super().__init__(seed, ns, kind)
        self.itypes = self.r.sample(["u64", "u32", "i64", "i32", "u8", "u16", "i16", "usize"], self.r.randint(1, 2))
        if "u64" not in self.itypes:
            self.itypes.append("u64")
        self.wfloat = self.r.random() if self.r.random() < 0.3 else 0.0
        self.wvec = self.r.random() if self.r.random() < 0.25 else 0.0

    def bundle(self):
        r = self.r
        flavor = r.choices(["tight", "mem", "nested"], weights=[50, 35, 15], k=1)[0]
        if flavor == "mem":
            return self._mem_bundle()
        if flavor == "nested":
            return self._nested_bundle()
        return self._tight_bundle()

    def _tight_bundle(self):
        r = self.r
        fnm = f"{self.ns}_lp"
        en = f"{self.ns}_entry"
        calls = r.random() < 0.65
        many = r.random() < 0.3
        nst = r.choice([9, 12, 16, 20, 26]) if many else r.choice([2, 3, 4, 5, 8, 12])
        vk = r.sample(list(VECS128), 2) + ["f32x4"]

        def et():
            z = r.random()
            if z < 0.22:
                return "bool"
            if self.wfloat > 0 and z < 0.22 + 0.25 * self.wfloat:
                return self.pick(FLT)
            if self.wvec > 0 and z > 1.0 - 0.25 * self.wvec:
                return self.pick(vk)
            return self.ity()

        ps = [(f"p{i}", et()) for i in range(r.randint(1, 3))]
        arrs = [(f"x{i}", self.ity()) for i in range(r.randint(0, 2))]
        if calls:
            arrs.append(("x9", "u64"))
        st = [(f"{'abcd'[i % 4]}{i}", et()) for i in range(nst)]
        if not any(t in BITS for _, t in st):
            st.append(("a99", "u64"))
        stv = st + ps + [("k", "u64")]
        pool = []

        def use(t):
            c = [x for x in pool if x[1] == t]
            if c and r.random() < 0.6:
                x = self.pick(c)
                pool.remove(x)
                return x[0]
            c = [n for n, ty in stv if ty == t]
            if c and r.random() < 0.9:
                return self.pick(c)
            if t in BITS:
                return self.const_lit(t, big=True)
            if t == "bool":
                return cmp_e()
            if t in FLT:
                return f"{self.pick(['0.5', '1.0', '3.25', '7.0'])}{t}"
            lane = ALL_VECS[t][0]
            return f"{t}.splat({use(lane)})"

        def cmp_e():
            ints = [ty for _, ty in stv if ty in BITS]
            t = self.pick(ints)
            c = [n for n, ty in stv if ty == t]
            x = self.pick(c) if c else self.const_lit(t)
            y = use(t) if r.random() < 0.4 else self.const_lit(t, big=True)
            return f"({x} {self.pick(['<', '<=', '>', '>=', '==', '!='])} {y})"

        def expr_of(t):
            if t == "bool":
                return f"({cmp_e()} {self.pick(['&', '|', '&&', '||', '^'])} {cmp_e()})"
            if t in BITS:
                b = BITS[t]
                k = r.randrange(0, 10)
                if k < 4:
                    return f"({use(t)} {self.pick(['+%', '-%', '*%', '&', '|', '^'])} {use(t)})"
                if k < 6:
                    return f"({use(t)} {self.pick(['<<', '>>', '<<%', '>>%'])} {r.randrange(0, b)}{t})"
                if k < 8:
                    return f"({cmp_e()}).select({use(t)}, {use(t)})"
                return f"({use(t)} +% {self.const_lit(t, big=True)})"
            if t in FLT:
                return f"({use(t)} {self.pick(['+', '-', '*'])} {use(t)})"
            return f"({use(t)} {'+%' if t in VECS128 else '+'} {use(t)})"

        def init_of(t):
            if t == "bool":
                return self.pick(["true", "false"])
            if t in BITS:
                return "p_n" if t == "u64" else f"(p_n as% {t})"
            if t in FLT:
                return f"1.5{t}"
            lane = ALL_VECS[t][0]
            return f"{t}.splat({'2' + lane if lane in BITS else '1.25' + lane})"

        body = ""
        for an, at in arrs:
            body += f"    let mut {an}: [{at}; 8] = [{self.const_lit(at)}; 8];\n"
        for sn, st_ty in st:
            cp = [pn for pn, pt in ps if pt == st_ty]
            body += f"    let mut {sn}: {st_ty} = {self.pick(cp) if cp else init_of(st_ty)};\n"
        body += "    let mut k: u64 = 0u64;\n"
        mut_st = [x for x in st if x[1] != "bool"]
        if calls and r.random() < 0.7:
            q = self.nm("t")
            u = self.nm("sl")
            nv = self.pick([x[0] for x in st if x[1] in BITS])
            m = f"(({nv} as% usize) & 7usize)"
            if r.random() < 0.6:
                body += f"    let {u} = unsafe(\"at most 8\") mem.slice(&x9, &x9[0] as *const u64, {m});\n"
            else:
                body += f"    let {u} = &x9[{m}..8];\n"
            if mut_st:
                n2, t2 = self.pick(mut_st)
                body += f"    {n2} = {expr_of(t2)};\n"
            body += f"    let {q}: u64 = rp_leafs({u}, 1u64);\n"
            pool.append((q, "u64"))

        use_go = r.random() < 0.35
        if use_go:
            body += f"    let mut go = {cmp_e()};\n    while go && k < p_n {{\n"
        else:
            body += "    while k < p_n {\n"
        for _ in range(r.randint(2, 6)):
            kind_s = r.randrange(0, 6)
            n, t = self.pick(st)
            if kind_s == 0 and t in BITS:
                q = self.nm("t")
                sh = r.randrange(1, BITS[t])
                body += f"        let {q}: {t} = {n} << {sh}{t};\n"
                body += f"        {n} = {n} +% {self.const_lit(t, big=True)};\n"
                pool.append((q, t))
            elif kind_s == 1 and t in BITS:
                q = self.nm("t")
                body += f"        let {q}: bool = {n} < {self.const_lit(t, big=True)};\n"
                body += f"        {n} = {n} +% {self.const_lit(t)};\n"
                pool.append((q, "bool"))
            elif kind_s == 2 and arrs and mut_st:
                an, at = self.pick(arrs)
                q = self.nm("t")
                wr = self.nm("r")
                idxn = self.pick([x[0] for x in st if x[1] in BITS])
                body += f"        let {wr} = &mut {an}[({idxn} as% usize) & 7usize];\n"
                n2, t2 = self.pick(mut_st)
                body += f"        {n2} = {expr_of(t2)};\n"
                body += f"        let {q} = *{wr};\n"
                body += f"        *{wr} = {q} +% {self.const_lit(at)};\n"
                pool.append((q, at))
            elif kind_s == 3 and calls and mut_st:
                u = self.nm("sl")
                q = self.nm("t")
                idxn = self.pick([x[0] for x in st if x[1] in BITS])
                if r.random() < 0.65:
                    body += f"        let {u} = unsafe(\"at most 8\") mem.slice(&x9, &x9[0] as *const u64, (({idxn} as% usize) & 7usize));\n"
                else:
                    body += f"        let {u} = &x9[(({idxn} as% usize) & 7usize)..8];\n"
                body += f"        {idxn} = {idxn} +% 1;\n"
                body += f"        let {q}: u64 = rp_leafs({u}, 1u64);\n"
                pool.append((q, "u64"))
            elif kind_s == 4 and t in BITS:
                q = self.nm("t")
                body += f"        let {q}: {t} = {n} *% {use(t)};\n"
                body += f"        {n} = {n} +% {self.const_lit(t)};\n"
                pool.append((q, t))
            else:
                body += f"        {n} = {expr_of(t)};\n"
        for q, t in list(pool):
            if r.random() < 0.85:
                c = [n for n, ty in st if ty == t]
                d = [(n, ty) for n, ty in st if ty in BITS]
                if c and t in BITS:
                    n = self.pick(c)
                    body += f"        {n} = {n} {self.pick(['+%', '^'])} {q};\n"
                elif t == "bool":
                    n, ty = self.pick(d)
                    body += f"        {n} = {n} +% {q}.select({use(ty)}, {use(ty)});\n"
                elif t in BITS:
                    n, ty = self.pick(d)
                    body += f"        {n} = {n} +% ({q} as% {ty});\n"
                elif c:
                    n = self.pick(c)
                    body += f"        {n} = {n} {'+' if t in FLT or t in FVECS128 else '+%'} {q};\n"
        body += "        k = k + 1u64;\n"
        if use_go:
            body += f"        go = (k < p_n) & {cmp_e()};\n"
        body += "    }\n"
        body += "    let mut h: u64 = 1u64;\n"
        for sn, st_ty in st:
            body += self.mix_stmt(sn, st_ty, 1)
        for an, at in arrs:
            body += self.mix_stmt(an, "arr:" + at, 1)
        body += "    return h;\n"
        sig = ["p_n: u64"] + [f"{pn}: {pt}" for pn, pt in ps]
        decls = f"fn {fnm}({', '.join(sig)}) -> u64 {{\n{body}}}\n\n"
        ebody = "    let mut h: u64 = 7u64;\n"
        ebody += f"    for it in 0..{r.randint(2, 4)}u64 {{\n"
        ebody += "        let s0 = it *% 11400714819323198485u64 +% h;\n"
        ebody += "        let small = it & 7u64;\n"
        args = ["(it *% 3u64 +% 4u64)"] + [self.arg_expr(pt) for _, pt in ps]
        ebody += f"        h = rp_mix(h, {fnm}({', '.join(args)}));\n"
        ebody += "    }\n    return h;\n"
        decls += f"rec fn {en}(dd: u64) -> u64 {{\n    if dd > 0 {{ return {en}(dd - 1); }}\n{ebody}}}\n"
        return ProgBundle(self.seed, self.kind, self.ns, decls, en)

    def _mem_bundle(self):
        r = self.r
        fnm = f"{self.ns}_mm"
        en = f"{self.ns}_entry"
        cs = [r.randrange(1 << 33, 1 << 63) for _ in range(r.randint(2, 5))]
        ops = self.pick([["&&"], ["&&", "||"], ["&", "|"], ["&&", "||", "&", "|"]])
        ps = [f"p{i}" for i in range(r.randint(2, 4))]
        vs = list(ps)
        bs = []

        def c64():
            k = r.random()
            if k < 0.35:
                return f"{r.randrange(0, 40)}u64"
            if k < 0.45:
                return f"{1 << r.randrange(0, 62)}u64"
            return f"{r.choice(cs)}u64" if r.random() < 0.6 else f"{r.randrange(1 << 20, 1 << 63)}u64"

        def cmp_e():
            a = self.pick(vs) if r.random() < 0.6 else f"xs[{r.randrange(0, 16)}]"
            return f"({a} {self.pick(['<', '<=', '>', '>=', '==', '!='])} {c64()})"

        def b_e(d):
            if d <= 0 or r.random() < 0.2:
                if bs and r.random() < 0.35:
                    return self.pick(bs)
                return cmp_e()
            if r.random() < 0.2:
                return f"(!{b_e(d - 1)})"
            return f"({b_e(d - 1)} {self.pick(ops)} {b_e(d - 1)})"

        def u_e(d):
            if d <= 0 or r.random() < 0.2:
                k = r.random()
                if k < 0.45:
                    return self.pick(vs)
                if k < 0.8:
                    return f"xs[{r.randrange(0, 16)}]"
                return c64()
            a, b = u_e(d - 1), u_e(d - 1)
            k = r.randrange(0, 12)
            if k < 6:
                return f"({a} {self.pick(['+%', '-%', '*%', '^', '&', '|'])} {b})"
            if k < 8:
                return f"(({a} ^ h) {self.pick(['<<', '>>'])} {r.randrange(0, 64)}u64)"
            if k < 10:
                return f"({b_e(2)}).select({a}, {b})"
            return f"xs[(({a}) & 15u64) as% usize]"

        o = f"    let mut h: u64 = {r.randrange(1, 99)}u64;\n"
        o += "    h = h +% rp_leaf(xs[1], p0, 1u64);\n"
        for _ in range(r.choice([3, 5, 8, 12])):
            v = self.nm("inv")
            o += f"    let {v} = xs[{r.randrange(0, 16)}] *% {r.randrange(3, 99)}u64;\n"
            vs.append(v)
        for _ in range(r.randint(1, 2)):
            nv, nb = len(vs), len(bs)
            if r.random() < 0.5:
                bn = self.nm("b")
                o += f"    let {bn} = {b_e(1)};\n"
                bs.append(bn)
            o += "    xs[0] = 0u64;\n"
            go = self.nm("go")
            o += f"    let mut {go} = {b_e(r.randint(0, 2))};\n"
            o += f"    while {go} {{\n"
            for _ in range(r.randint(2, 5)):
                if r.random() < 0.25:
                    o += f"        if {b_e(2)} {{ xs[{r.randrange(1, 16)}] = {u_e(2)}; }}\n"
                else:
                    o += f"        xs[{r.randrange(1, 16)}] = {u_e(2)};\n"
            lim = r.randint(2, 6)
            tail = f"xs[0] < {lim}u64"
            if r.random() < 0.45:
                tail = f"({tail}) {'&&' if '&&' in ops else '&'} {b_e(1)}"
            o += f"        xs[0] = xs[0] +% 1u64;\n"
            o += f"        {go} = {tail};\n"
            o += "    }\n"
            del vs[nv:]
            del bs[nb:]
            if r.random() < 0.4:
                o += f"    h = h ^ rp_leaf(xs[{r.randrange(0, 16)}], h, 1u64);\n"
        o += "    return h;\n"
        sig = f"xs: &mut [u64; 16], {', '.join(p + ': u64' for p in ps)}, dd: u64"
        rec_call = f"{fnm}(xs, {', '.join(ps)}, dd - 1)"
        decls = f"rec fn {fnm}({sig}) -> u64 {{\n    if dd > 0 {{ return {rec_call}; }}\n{o}}}\n\n"
        mul_init = r.randrange(1, 1 << 62)
        ebody = (
            f"    let mut h: u64 = 7u64;\n"
            f"    let mut xs: [u64; 16] = [3u64; 16];\n"
            f"    for i in 0..16usize {{ xs[i] = (i as u64) *% {mul_init}u64; }}\n"
            f"    for it in 0..4u64 {{\n"
            f"        h = rp_mix(h, {fnm}(&mut xs, {', '.join(self.pick(['it', 'h', 'it *% 7u64', '3u64']) for _ in ps)}, 0u64));\n"
            f"    }}\n"
            f"    for x in &xs {{ h = rp_mix(h, *x); }}\n"
            f"    return h;\n"
        )
        decls += f"rec fn {en}(dd: u64) -> u64 {{\n    if dd > 0 {{ return {en}(dd - 1); }}\n{ebody}}}\n"
        return ProgBundle(self.seed, self.kind, self.ns, decls, en)

    def _nested_bundle(self):
        r = self.r
        en = f"{self.ns}_entry"
        fnm = f"{self.ns}_nl"
        k1 = r.randint(1, 6)
        k2 = r.randint(1, 5)
        m1 = r.randrange(3, 97)
        m2 = r.randrange(3, 97)
        decls = f"""rec fn {fnm}(n: u64, m: u64, s: u64, dd: u64) -> u64 {{
    if dd > 0 {{ return {fnm}(n, m, s, dd - 1); }}
    let mut a: u64 = s;
    let mut b: u64 = s ^ 0x9e3779b97f4a7c15u64;
    let mut c: u64 = m;
    let mut i: u64 = 0u64;
    while i < n {{
        let pick = ((a ^ i) & 3u64) == 0u64;
        let saved = if pick then a +% {m1}u64 else b +% {m2}u64;
        let mut j: u64 = 0u64;
        while j < m {{
            let step = if (j & 1u64) == 0u64 then c +% j else saved ^ j;
            if step > (a ^ b) {{
                c = c *% {m1}u64 +% step;
            }} else {{
                b = b ^ step;
            }}
            j = j + 1u64;
        }}
        if pick {{
            a = saved +% c;
        }} else {{
            a = a ^ saved;
        }}
        i = i + 1u64;
    }}
    return rp_mix(rp_mix(a, b), c);
}}

rec fn {en}(dd: u64) -> u64 {{
    if dd > 0 {{ return {en}(dd - 1); }}
    let mut h: u64 = 11u64;
    for it in 0..4u64 {{
        h = rp_mix(h, {fnm}({k1}u64 +% it, {k2}u64, h ^ it, 0u64));
    }}
    return h;
}}
"""
        return ProgBundle(self.seed, self.kind, self.ns, decls, en)


class AggregatesGen(BaseGen):
    def bundle(self):
        r = self.r
        ft_pool = ["u8", "u16", "u32", "u64", "i8", "i32", "i64", "bool", "f32", "f64"]
        defs = {}
        for i in range(r.randint(1, 3)):
            sn = f"{self.ns}_S{i}"
            fs = []
            for j in range(r.randint(2, 6)):
                k = r.random()
                if k < 0.14 and defs:
                    t = self.pick(list(defs))
                elif k < 0.25:
                    t = f"[{self.pick(['u8', 'u16', 'u32', 'u64'])}; {r.randint(1, 4)}]"
                else:
                    t = self.pick(ft_pool)
                fs.append((f"f{j}", t))
            defs[sn] = fs
        self.structs = list(defs.items())

        def sval(t, us, paths):
            if paths and r.random() < 0.3:
                c = [p for p, pt in paths if pt == t]
                if c:
                    return self.pick(c)
            a = self.pick(us)
            if t == "bool":
                return f"({a} {self.pick(['<', '>', '==', '!='])} {r.randrange(0, 40)}u64)"
            if t in ("f32", "f64"):
                return f"(({a} & 1023u64) as~ {t})"
            if t == "u64":
                return f"({a} {self.pick(['+%', '*%', '^', '>>'])} {r.randrange(1, 60)}u64)"
            return f"({a} as% {t})"

        def lit_s(sn, us, paths):
            parts = []
            for fn, ft in defs[sn]:
                if ft in defs:
                    parts.append(f"{fn}: {lit_s(ft, us, paths)}")
                elif ft.startswith("["):
                    et, cnt = ft[1:-1].split("; ")
                    parts.append(f"{fn}: [{', '.join(sval(et, us, paths) for _ in range(int(cnt)))}]")
                else:
                    parts.append(f"{fn}: {sval(ft, us, paths)}")
            return f"{sn}.{{ {', '.join(parts)} }}"

        decls = ""
        for sn, fs in defs.items():
            decls += f"struct {sn} {{\n" + "".join(f"    {fn}: {ft},\n" for fn, ft in fs) + f"}}\nimpl Copy for {sn} {{}}\n\n"
        for sn in defs:
            scal = [(fn, ft) for fn, ft in defs[sn] if ft in ft_pool]
            edits = "".join(f"    r.{fn} = {sval(ft, ['u'], [])};\n" for fn, ft in scal[: r.randint(0, 3)])
            decls += (
                f"rec fn {self.ns}_mk_{sn}(x: {sn}, u: u64, d: u64) -> {sn} {{\n"
                f"    if d > 0 {{ return {self.ns}_mk_{sn}(x, u +% 1u64, d - 1); }}\n"
                f"    let mut r = x;\n{edits}    return r;\n}}\n\n"
                f"rec fn {self.ns}_opt_{sn}(x: {sn}, u: u64, d: u64) -> Option<{sn}> {{\n"
                f"    if d > 0 {{ return {self.ns}_opt_{sn}(x, u +% 1u64, d - 1); }}\n"
                f"    if (u & 3u64) == 1u64 {{ return Option.None; }}\n"
                f"    let mut r = x;\n{edits}    return Option.Some(r);\n}}\n\n"
                f"rec fn {self.ns}_two_{sn}(x: {sn}, u: u64, d: u64) -> ({sn}, u64) {{\n"
                f"    if d > 0 {{ return {self.ns}_two_{sn}(x, u +% 1u64, d - 1); }}\n"
                f"    let mut r = x;\n{edits}    return (r, u *% 7u64);\n}}\n\n"
            )
        sv = []
        us = ["p0", "h"]
        paths = []
        arrs = {}
        ps = [(f"q{j}", self.pick(list(defs))) for j in range(r.randint(1, 2))]
        b = "    let mut h: u64 = p0;\n"
        for q, sn in ps:
            b += f"    let mut m{q} = {q};\n"
            sv.append(("m" + q, sn))
            for fn, ft in defs[sn]:
                if ft in ft_pool:
                    paths.append((f"m{q}.{fn}", ft))
        for sn in defs:
            if r.random() < 0.6:
                b += f"    let mut a{sn}: [{sn}; 4] = [{lit_s(sn, us, paths)}; 4];\n"
                arrs[sn] = "a" + sn
        us.append("k")
        b += "    for k in 0..4u64 {\n"
        for _ in range(r.randint(4, 10)):
            k = r.random()
            if k < 0.25:
                v, sn = self.pick(sv)
                b += f"        {v} = if ({self.pick(us)} & 1u64) == 0u64 then {self.ns}_mk_{sn}({v}, {self.pick(us)}, 0u64) else {lit_s(sn, us, paths)};\n"
            elif k < 0.45:
                v, sn = self.pick(sv)
                fn, ft = self.pick(defs[sn])
                if ft in defs:
                    b += f"        {v}.{fn} = {lit_s(ft, us, paths)};\n"
                elif ft.startswith("["):
                    et, cnt = ft[1:-1].split("; ")
                    b += f"        {v}.{fn}[({self.pick(us)} % {cnt}u64) as% usize] = {sval(et, us, paths)};\n"
                else:
                    b += f"        {v}.{fn} = {sval(ft, us, paths)};\n"
            elif k < 0.65 and arrs:
                sn = self.pick(list(arrs))
                b += f"        {arrs[sn]}[({self.pick(us)} & 3u64) as% usize] = {lit_s(sn, us, paths)};\n"
            elif k < 0.85:
                v, sn = self.pick(sv)
                u = self.nm("s")
                b += (
                    f"        let mut {u}: {sn} = match {self.ns}_opt_{sn}({v}, {self.pick(us)}, 0u64) {{\n"
                    f"            Option.Some(z) => z,\n"
                    f"            Option.None => {lit_s(sn, us, paths)},\n"
                    f"        }};\n"
                )
                sv.append((u, sn))
            else:
                v, sn = self.pick(sv)
                a, c = self.nm("s"), self.nm("u")
                b += f"        let ({a}, {c}) = {self.ns}_two_{sn}({v}, {self.pick(us)}, 0u64);\n"
                b += self.mix_stmt(a, sn, 2)
                us.append(c)
        b += "    }\n"
        for q, sn in ps:
            b += self.mix_stmt("m" + q, sn, 1)
        for sn, an in arrs.items():
            for j in range(4):
                b += self.mix_stmt(f"{an}[{j}]", sn, 1)
        sig = ", ".join(["p0: u64"] + [f"{q}: {sn}" for q, sn in ps])
        fnm = f"{self.ns}_agg"
        decls += f"fn {fnm}({sig}) -> u64 {{\n{b}    return h;\n}}\n\n"
        en = f"{self.ns}_entry"
        ebody = "    let mut h: u64 = 7u64;\n    for it in 0..4u64 {\n"
        lits = ", ".join(lit_s(sn, ["h", "it"], []) for _, sn in ps)
        ebody += f"        h = {fnm}(h +% it, {lits});\n    }}\n    return h;\n"
        decls += f"rec fn {en}(dd: u64) -> u64 {{\n    if dd > 0 {{ return {en}(dd - 1); }}\n{ebody}}}\n"
        return ProgBundle(self.seed, self.kind, self.ns, decls, en)


class VecGen(BaseGen):
    def __init__(self, seed, ns, kind):
        super().__init__(seed, ns, kind)
        self.ivec_pool = VECS_WIDE if kind == "vecwide" else VECS128
        self.fvec_pool = FVECS_WIDE if kind == "vecwide" else FVECS128
        self.vec_pool = {**self.ivec_pool, **self.fvec_pool}

    def bundle(self):
        r = self.r
        fnm = f"{self.ns}_vv"
        en = f"{self.ns}_entry"
        ts = r.sample(list(self.vec_pool), r.randint(1, 3))
        vs = []
        st = []
        o = "    let mut h: u64 = p0;\n"
        o += "    let mut bs: [u8; 128] = [7u8; 128];\n"
        o += "    let mut ws: [u32; 32] = [77u32; 32];\n"
        o += "    let mut fs: [f32; 32] = [1.25f32; 32];\n"
        o += "    let mut ds: [f64; 16] = [1.5f64; 16];\n"
        o += "    for i in 0..128usize { bs[i] = (i as% u8) *% 37u8; }\n"
        o += "    for i in 0..32usize { ws[i] = (i as% u32) *% 2654435769u32; fs[i] = ((i as% i32) -% 16) as~ f32 * 0.5f32; }\n"
        o += "    for i in 0..16usize { ds[i] = ((i as% i32) -% 8) as~ f64 * 0.25f64; }\n"

        def sc(l):
            if l in FLT:
                return f"{self.pick(['1.5', '0.25', '-3.0', '100.0', '0.0', '-0.0'])}{l}"
            if r.random() < 0.35:
                return "k" if l == "u64" else f"(k as% {l})"
            return self.const_lit(l)

        def gv(t):
            c = [n for n, ty in vs if ty == t]
            if c and r.random() < 0.7:
                return self.pick(c)
            lane, n = self.vec_pool[t]
            if lane == "u8" and r.random() < 0.5:
                return f"{t}.load(&bs, ((k & 31u64) as% usize))"
            if lane == "u32" and r.random() < 0.5:
                return f"{t}.load(&ws, ((k & 7u64) as% usize))"
            if lane == "f32" and r.random() < 0.5:
                return f"{t}.load(&fs, ((k & 7u64) as% usize))"
            if lane == "f64" and r.random() < 0.5:
                return f"{t}.load(&ds, ((k & 3u64) as% usize))"
            return f"{t}.splat({sc(lane)})"

        def mask_of(t):
            op = self.pick(["<", "<=", ">", ">=", "==", "!="])
            m = f"({gv(t)} {op} {gv(t)})"
            if r.random() < 0.25:
                m = f"({m} {self.pick(['&', '|', '^'])} ({gv(t)} < {gv(t)}))"
            if r.random() < 0.1:
                m = f"(~{m})"
            return m

        for i in range(r.choice([2, 3, 4, 6])):
            t = self.pick(ts)
            v = f"m{i}"
            lane = self.vec_pool[t][0]
            init = f"{t}.splat({'p0' if lane == 'u64' else f'(p0 as% {lane})' if lane in BITS else f'1.25{lane}'})"
            o += f"    let mut {v}: {t} = {init};\n"
            st.append((v, t))
        vs = list(st)
        if r.random() < 0.5:
            o += "    h = h +% rp_leaf(h, p1, 1u64);\n"
        o += f"    for k in 0..{r.randint(2, 5)}u64 {{\n"
        for _ in range(r.randint(3, 8)):
            t = self.pick([ty for _, ty in vs])
            q = self.nm("w")
            if t in self.fvec_pool:
                lane, n = self.fvec_pool[t]
                k = r.randrange(0, 7)
                a = gv(t)
                if k < 2:
                    o += f"        let {q}: {t} = {a} {self.pick(['+', '-', '*', '/'])} {gv(t)};\n"
                    vs.append((q, t))
                elif k < 3:
                    o += f"        let {q}: {t} = {mask_of(t)}.select({a}, {gv(t)});\n"
                    vs.append((q, t))
                elif k < 4:
                    o += f"        let {q}: {t} = {a}.{self.pick(['min', 'max', 'min_num', 'max_num', 'copysign'])}({gv(t)});\n"
                    vs.append((q, t))
                elif k < 5:
                    o += f"        let {q}: {t} = {a}.{self.pick(['abs', 'floor', 'ceil', 'trunc', 'round'])}();\n"
                    vs.append((q, t))
                elif k < 6:
                    o += f"        let {q}: {t} = {a}.permute::<[{', '.join(str(x) for x in self.perm(n))}]>();\n"
                    vs.append((q, t))
                else:
                    ot = ("i32" if lane == "f32" else "i64") + f"x{n}"
                    if ot in self.ivec_pool:
                        o += f"        let {q}: {ot} = {a} as| {ot};\n"
                        vs.append((q, ot))
                    else:
                        o += f"        let {q}: {t} = {a}.sqrt();\n"
                        vs.append((q, t))
            else:
                lane, n = self.ivec_pool[t]
                b = BITS[lane]
                a = gv(t)
                k = r.randrange(0, 20)
                if k < 4:
                    o += f"        let {q}: {t} = {a} {self.pick(['+%', '-%', '*%', '^', '&', '|'])} {gv(t)};\n"
                    vs.append((q, t))
                elif k < 6:
                    o += f"        let {q}: {t} = {a} {self.pick(['<<', '>>', '<<%', '>>%'])} {t}.splat({r.randrange(0, b)}{lane});\n"
                    vs.append((q, t))
                elif k < 8:
                    o += f"        let {q}: {t} = {a} {self.pick(['<<%', '>>%'])} {gv(t)};\n"
                    vs.append((q, t))
                elif k < 10:
                    o += f"        let {q}: {t} = {a}.{self.pick(['rotl', 'rotr', 'min', 'max', 'andnot'])}({gv(t)});\n"
                    vs.append((q, t))
                elif k < 12:
                    o += f"        let {q}: {t} = {a}.permute::<[{', '.join(str(x) for x in self.perm(n))}]>();\n"
                    vs.append((q, t))
                elif k < 13:
                    d = r.choice([2, 3, 5, 7, 8, 10, 13, 25, 100])
                    if lane[0] == "i":
                        m = (1 << (b - 1)) - 1
                        if b <= 32:
                            o += f"        let {q}: {t} = ({a} & {t}.splat({m}{lane})).div_const(-{d}{lane});\n"
                        else:
                            o += f"        let {q}: {t} = {a}.div_const({d}{lane});\n"
                    else:
                        o += f"        let {q}: {t} = {a}.div_const({d}{lane});\n"
                    vs.append((q, t))
                elif k < 15:
                    o += f"        let {q}: {t} = {mask_of(t)}.select({a}, {gv(t)});\n"
                    vs.append((q, t))
                elif k < 16 and self.kind == "vec128" and t == "u8x16":
                    o += f"        let {q}: {t} = {a}.{self.pick(['lookup', 'lookup16'])}({gv(t)});\n"
                    vs.append((q, t))
                elif k < 17 and self.kind == "vec128":
                    o += f"        let {q}: {t} = {a}.{self.pick(['compress', 'expand'])}({mask_of(t)});\n"
                    vs.append((q, t))
                elif k < 18:
                    o += f"        let {q}: {t} = (mask{b}x{n}.first_n(((k & {n}u64) as% usize))).select({a}, {gv(t)});\n"
                    vs.append((q, t))
                elif k < 19:
                    u = self.nm("u")
                    o += f"        let {u} = {mask_of(t)}.to_bits();\n"
                    o += f"        h = rp_mix(h, {u} as% u64);\n"
                else:
                    meth = self.pick(["reduce_add_wrap", "reduce_min", "reduce_max", "reduce_or", "reduce_and"])
                    u = self.nm("u")
                    o += f"        let {u} = {a}.{meth}();\n"
                    o += f"        h = rp_mix(h, {u} as% u64);\n"
            c_upd = [n for n, ty in vs if ty == t and n.startswith(self.ns)]
            if c_upd and r.random() < 0.45:
                sv, st_ty = self.pick(st)
                if st_ty == t:
                    o += f"        {sv} = {sv} {'^' if t in self.ivec_pool else '+'} {self.pick(c_upd)};\n"
        o += "    }\n"
        for sv, st_ty in st:
            o += self.mix_stmt(sv, st_ty, 1)
        decls = f"rec fn {fnm}(p0: u64, p1: u64, dd: u64) -> u64 {{\n    if dd > 0 {{ return {fnm}(p0, p1, dd - 1); }}\n{o}    return h;\n}}\n\n"
        en = f"{self.ns}_entry"
        ebody = "    let mut h: u64 = 7u64;\n    for it in 0..3u64 {\n"
        ebody += f"        h = rp_mix(h, {fnm}(h *% (it +% 1u64) +% 3u64, it, 0u64));\n    }}\n    return h;\n"
        decls += f"rec fn {en}(dd: u64) -> u64 {{\n    if dd > 0 {{ return {en}(dd - 1); }}\n{ebody}}}\n"
        return ProgBundle(self.seed, self.kind, self.ns, decls, en)


class NarrowGen(BaseGen):
    def bundle(self):
        r = self.r
        en = f"{self.ns}_entry"
        fnm = f"{self.ns}_nw"
        cases = [
            ("u64", 2, "u32", 4, "narrow"),
            ("i64", 2, "i32", 4, "narrow"),
            ("u64", 4, "u32", 8, "narrow"),
            ("i64", 4, "i32", 8, "narrow"),
            ("u32", 4, "u16", 8, "narrow"),
            ("i32", 4, "i16", 8, "narrow"),
            ("u16", 8, "u8", 16, "narrow"),
            ("i16", 8, "i8", 16, "narrow"),
            ("u8", 16, "u16", 8, "widen"),
            ("i8", 16, "i16", 8, "widen"),
            ("u16", 8, "u32", 4, "widen"),
            ("i16", 8, "i32", 4, "widen"),
            ("u32", 4, "u64", 2, "widen"),
            ("i32", 4, "i64", 2, "widen"),
            ("i16", 8, "i32", 4, "dot"),
        ]
        chosen = r.sample(cases, r.randint(2, 4))
        body = "    let mut h: u64 = p0;\n"
        for src_l, src_n, dst_l, dst_n, opk in chosen:
            sv = f"{src_l}x{src_n}"
            dv = f"{dst_l}x{dst_n}"
            vals_a = [typed_int(src_l, self.pick(EDGE_INTS[src_l])) for _ in range(src_n)]
            vals_b = [typed_int(src_l, self.pick(EDGE_INTS[src_l])) for _ in range(src_n)]
            aa = self.nm("a")
            ab = self.nm("b")
            va = self.nm("va")
            vb = self.nm("vb")
            body += f"    let mut {aa}: [{src_l}; {src_n}] = [{', '.join(vals_a)}];\n"
            body += f"    let mut {ab}: [{src_l}; {src_n}] = [{', '.join(vals_b)}];\n"
            body += f"    {aa}[(p0 as% usize) % {src_n}usize] = {aa}[(p0 as% usize) % {src_n}usize] +% (p0 as% {src_l});\n"
            body += f"    {ab}[((p0 +% 1u64) as% usize) % {src_n}usize] = {ab}[((p0 +% 1u64) as% usize) % {src_n}usize] ^ (p1 as% {src_l});\n"
            body += f"    let {va} = {sv}.load(&{aa}, 0);\n"
            body += f"    let {vb} = {sv}.load(&{ab}, 0);\n"
            if opk == "narrow":
                r1, r2 = self.nm("nw"), self.nm("ns")
                body += f"    let {r1}: {dv} = {va}.narrow_wrap({vb});\n"
                body += f"    let {r2}: {dv} = {va}.narrow_sat({vb});\n"
                body += self.mix_stmt(r1, dv, 1)
                body += self.mix_stmt(r2, dv, 1)
            elif opk == "widen":
                w1, w2, w3 = self.nm("wl"), self.nm("wh"), self.nm("ap")
                body += f"    let {w1}: {dv} = {va}.widen_lo();\n"
                body += f"    let {w2}: {dv} = {vb}.widen_hi();\n"
                body += f"    let {w3}: {dv} = {va}.add_pairs();\n"
                body += self.mix_stmt(w1, dv, 1)
                body += self.mix_stmt(w2, dv, 1)
                body += self.mix_stmt(w3, dv, 1)
                if r.random() < 0.7:
                    m1, m2 = self.nm("ml"), self.nm("mh")
                    body += f"    let {m1}: {dv} = {va}.mul_wide_lo({vb});\n"
                    body += f"    let {m2}: {dv} = {va}.mul_wide_hi({vb});\n"
                    body += self.mix_stmt(m1, dv, 1)
                    body += self.mix_stmt(m2, dv, 1)
            else:
                dp = self.nm("dp")
                body += f"    let {dp}: {dv} = {va}.dot_pairs_wrap({vb});\n"
                body += self.mix_stmt(dp, dv, 1)
        body += "    return h;\n"
        decls = (
            f"rec fn {fnm}(p0: u64, p1: u64, dd: u64) -> u64 {{\n"
            f"    if dd > 0 {{ return {fnm}(p0, p1, dd - 1); }}\n{body}}}\n\n"
            f"rec fn {en}(dd: u64) -> u64 {{\n"
            f"    if dd > 0 {{ return {en}(dd - 1); }}\n"
            f"    let mut h: u64 = 13u64;\n"
            f"    for it in 0..4u64 {{\n"
            f"        h = rp_mix(h, {fnm}(it *% 3u64 +% 1u64, h, 0u64));\n"
            f"    }}\n"
            f"    return h;\n}}\n"
        )
        return ProgBundle(self.seed, self.kind, self.ns, decls, en)


class FmaGen(BaseGen):
    def bundle(self):
        r = self.r
        en = f"{self.ns}_entry"
        fnm = f"{self.ns}_fm"
        ft = self.pick(["f32", "f64"])
        vt = self.pick(["f32x4", "f64x2", "f32x8", "f64x4", "f32x16", "f64x8"])
        v_lane, v_n = ALL_FVECS[vt]
        pool = F32_SPECIAL_BITS if ft == "f32" else F64_SPECIAL_BITS
        sfx = "u32" if ft == "f32" else "u64"
        cmp_op = self.pick(["<", "<=", ">", ">=", "==", "!="])
        cmp_op2 = self.pick(["<", "<=", ">", ">=", "==", "!="])
        b1, b2, b3 = self.pick(pool), self.pick(pool), self.pick(pool)
        k_val = self.pick(["0.0", "3.0", "-1.0", "1.5", "0.5"]) + ft
        body = (
            f"    let mut h: u64 = p0;\n"
            f"    let sx: {ft} = mem.{ft}_from_bits({b1:#x}{sfx}) + ((p0 & 3u64) as~ {ft});\n"
            f"    let sy: {ft} = mem.{ft}_from_bits({b2:#x}{sfx}) + 1.5{ft};\n"
            f"    let sz: {ft} = mem.{ft}_from_bits({b3:#x}{sfx}) - 0.5{ft};\n"
            f"    let x: {ft} = if (p0 & 1u64) == 0u64 then sx else 2.0{ft};\n"
            f"    let y: {ft} = if (p0 & 2u64) == 0u64 then sy else 2.5{ft};\n"
            f"    let z: {ft} = if (p0 & 4u64) == 0u64 then sz else -7.0{ft};\n"
            f"    let r0 = x.fma(y, z);\n"
            f"{self.mix_stmt('r0', ft, 1)}"
            f"    if x.fma(y, z) {cmp_op} {k_val} {{\n"
            f"        h = rp_mix(h, 41u64);\n"
            f"    }} else {{\n"
            f"        h = rp_mix(h, 83u64);\n"
            f"    }}\n"
            f"    if y.fma(z, x) {cmp_op2} {k_val} {{}}\n"
            f"    let sel = (z.fma(x, y) < r0).select(x, y);\n"
            f"{self.mix_stmt('sel', ft, 1)}"
        )
        vpool = F32_SPECIAL_BITS if v_lane == "f32" else F64_SPECIAL_BITS
        vsfx = "u32" if v_lane == "f32" else "u64"
        la = [f"mem.{v_lane}_from_bits({self.pick(vpool):#x}{vsfx})" for _ in range(v_n)]
        lb = [f"mem.{v_lane}_from_bits({self.pick(vpool):#x}{vsfx})" for _ in range(v_n)]
        lc = [f"mem.{v_lane}_from_bits({self.pick(vpool):#x}{vsfx})" for _ in range(v_n)]
        body += (
            f"    let mut aa: [{v_lane}; {v_n}] = [{', '.join(la)}];\n"
            f"    let mut ab: [{v_lane}; {v_n}] = [{', '.join(lb)}];\n"
            f"    let mut ac: [{v_lane}; {v_n}] = [{', '.join(lc)}];\n"
            f"    aa[(p0 as% usize) % {v_n}usize] = (p0 as~ {v_lane}) * 0.5{v_lane};\n"
            f"    let va = {vt}.load(&aa, 0);\n"
            f"    let vb = {vt}.load(&ab, 0);\n"
            f"    let vc = {vt}.load(&ac, 0);\n"
            f"    let mut vd = va;\n"
            f"    emulate {{ vd = va.fma(vb, vc); }}\n"
            f"{self.mix_stmt('vd', vt, 1)}"
            f"    return h;\n"
        )
        decls = (
            f"rec fn {fnm}(p0: u64, dd: u64) -> u64 {{\n"
            f"    if dd > 0 {{ return {fnm}(p0, dd - 1); }}\n{body}}}\n\n"
            f"rec fn {en}(dd: u64) -> u64 {{\n"
            f"    if dd > 0 {{ return {en}(dd - 1); }}\n"
            f"    let mut h: u64 = 19u64;\n"
            f"    for it in 0..5u64 {{\n"
            f"        h = rp_mix(h, {fnm}(it, 0u64));\n"
            f"    }}\n"
            f"    return h;\n}}\n"
        )
        return ProgBundle(self.seed, self.kind, self.ns, decls, en)


class MinMaxGen(BaseGen):
    def bundle(self):
        r = self.r
        en = f"{self.ns}_entry"
        fnm = f"{self.ns}_mm"
        vt = self.pick(["f32x4", "f64x2", "f32x8", "f64x4", "f32x16", "f64x8"])
        lane, n = ALL_FVECS[vt]
        pool = F32_SPECIAL_BITS if lane == "f32" else F64_SPECIAL_BITS
        sfx = "u32" if lane == "f32" else "u64"
        nans = pool[:5]
        specials = pool
        la = []
        lb = []
        for i in range(n):
            if i == 0:
                la.append(f"mem.{lane}_from_bits({self.pick(nans):#x}{sfx})")
                lb.append(f"mem.{lane}_from_bits({self.pick(nans):#x}{sfx})")
            elif i == 1:
                la.append(f"mem.{lane}_from_bits({self.pick(nans):#x}{sfx})")
                lb.append(f"mem.{lane}_from_bits({self.pick(specials):#x}{sfx})")
            else:
                la.append(f"mem.{lane}_from_bits({self.pick(specials):#x}{sfx})")
                lb.append(f"mem.{lane}_from_bits({self.pick(specials):#x}{sfx})")
        op_s = self.pick(["min_num", "max_num", "min", "max"])
        sb1, sb2 = self.pick(nans), self.pick(specials)
        body = (
            f"    let mut h: u64 = p0;\n"
            f"    let mut aa: [{lane}; {n}] = [{', '.join(la)}];\n"
            f"    let mut ab: [{lane}; {n}] = [{', '.join(lb)}];\n"
            f"    let va = {vt}.load(&aa, 0);\n"
            f"    let vb = {vt}.load(&ab, 0);\n"
            f"    let vmax = va.max_num(vb);\n"
            f"    let vmin = va.min_num(vb);\n"
            f"    let vpmax = va.max(vb);\n"
            f"    let vpmin = va.min(vb);\n"
            f"{self.mix_stmt('vmax', vt, 1)}"
            f"{self.mix_stmt('vmin', vt, 1)}"
            f"{self.mix_stmt('vpmax', vt, 1)}"
            f"{self.mix_stmt('vpmin', vt, 1)}"
            f"    let sa = {vt}.splat(mem.{lane}_from_bits({self.pick(nans):#x}{sfx}));\n"
            f"    let sb = {vt}.splat(mem.{lane}_from_bits({self.pick(specials):#x}{sfx}));\n"
            f"    let sr = sa.{op_s}(sb);\n"
            f"{self.mix_stmt('sr', vt, 1)}"
            f"    let x0 = mem.{lane}_from_bits({sb1:#x}{sfx});\n"
            f"    let y0 = mem.{lane}_from_bits({sb2:#x}{sfx});\n"
            f"    let s0 = x0.{op_s}(y0);\n"
            f"    let s1 = y0.{op_s}(x0);\n"
            f"{self.mix_stmt('s0', lane, 1)}"
            f"{self.mix_stmt('s1', lane, 1)}"
            f"    return h;\n"
        )
        decls = (
            f"rec fn {fnm}(p0: u64, dd: u64) -> u64 {{\n"
            f"    if dd > 0 {{ return {fnm}(p0, dd - 1); }}\n{body}}}\n\n"
            f"rec fn {en}(dd: u64) -> u64 {{\n"
            f"    if dd > 0 {{ return {en}(dd - 1); }}\n"
            f"    return {fnm}(1u64, 0u64);\n}}\n"
        )
        return ProgBundle(self.seed, self.kind, self.ns, decls, en)


class TrapsGen(BaseGen):
    def bundle(self):
        r = self.r
        en = f"{self.ns}_entry"
        cat = r.choice(["arith", "div", "bounds", "aligned", "deferred_trap"])
        if cat == "arith":
            t = self.pick(FIXED_INTS)
            op = self.pick(["+", "-", "*"])
            if op == "+":
                a, b = signed_max_lit(t), f"1{t}"
            elif op == "-":
                a, b = signed_min_lit(t), f"1{t}"
            else:
                a, b = signed_max_lit(t), f"2{t}"
            body = (
                f"    let mut x: {t} = {a};\n"
                f"    let mut y: {t} = {b};\n"
                f"    let z: {t} = x {op} y;\n"
                f"    return rp_mix(1u64, z as% u64);\n"
            )
        elif cat == "div":
            sub = r.choice(["zero", "min_neg1", "vec_zero", "vec_const"])
            if sub == "zero":
                t = self.pick(FIXED_INTS)
                op = self.pick(["/", "%"])
                body = (
                    f"    let mut x: {t} = 17{t};\n"
                    f"    let mut y: {t} = 0{t};\n"
                    f"    let z: {t} = x {op} y;\n"
                    f"    return rp_mix(1u64, z as% u64);\n"
                )
            elif sub == "min_neg1":
                t = self.pick(["i8", "i16", "i32", "i64"])
                op = self.pick(["/", "%"])
                body = (
                    f"    let mut x: {t} = {signed_min_lit(t)};\n"
                    f"    let mut y: {t} = -1{t};\n"
                    f"    let z: {t} = x {op} y;\n"
                    f"    return rp_mix(1u64, z as% u64);\n"
                )
            elif sub == "vec_zero":
                vt = self.pick(["u32x4", "i32x4", "u16x8", "i8x16"])
                l = VECS128[vt][0]
                body = (
                    f"    let mut z: {l} = 0{l};\n"
                    f"    let a = {vt}.splat(10{l});\n"
                    f"    let b = {vt}.splat(z);\n"
                    f"    let mut c = a;\n"
                    f"    emulate {{ c = a.div_lanes(b); }}\n"
                    f"    return rp_mix(1u64, c.reduce_add_wrap() as% u64);\n"
                )
            else:
                vt = self.pick(["i8x16", "i16x8", "i32x4", "i64x2"])
                l = VECS128[vt][0]
                body = (
                    f"    let mut x: {l} = {signed_min_lit(l)};\n"
                    f"    let a = {vt}.splat(x);\n"
                    f"    let c = a.div_const(-1{l});\n"
                    f"    return rp_mix(1u64, c.reduce_add_wrap() as% u64);\n"
                )
        elif cat == "bounds":
            sub = r.choice(["index", "subslice", "huge"])
            if sub == "index":
                idx = r.randint(8, 20)
                body = (
                    f"    let a: [u64; 8] = [1u64; 8];\n"
                    f"    let mut k: usize = {idx}usize;\n"
                    f"    return a[rp_any(k)];\n"
                )
            elif sub == "subslice":
                lo, hi = r.choice([(5, 3), (0, 9), (9, 10)])
                body = (
                    f"    let a: [u64; 8] = [1u64; 8];\n"
                    f"    let mut lo: usize = {lo}usize;\n"
                    f"    let mut hi: usize = {hi}usize;\n"
                    f"    let s = &a[rp_any(lo)..rp_any(hi)];\n"
                    f"    return s.len() as u64;\n"
                )
            else:
                body = (
                    "    let a: [u32; 4] = [1u32; 4];\n"
                    "    let mut n: usize = 2usize;\n"
                    "    let s = &a[0..n];\n"
                    "    return s[rp_any(0x1_0000_0000usize)] as u64;\n"
                )
        elif cat == "aligned":
            use_store = r.random() < 0.5
            k = r.choice([1, 2, 3])
            if use_store:
                body = (
                    "    let mut buf: [u32x4; 2] = [u32x4.splat(1u32), u32x4.splat(1u32)];\n"
                    f"    let mut k: usize = {k}usize;\n"
                    "    let sa = rp_aligned_mut_u32(&mut buf);\n"
                    "    u32x4.splat(9u32).store_aligned(sa, k);\n"
                    "    return rp_mix(1u64, buf[0].reduce_add_wrap() as u64);\n"
                )
            else:
                body = (
                    "    let a: [u32; 32] = [1u32; 32];\n"
                    f"    let mut k: usize = {k}usize;\n"
                    "    let mut h: u64 = 0u64;\n"
                    "    let mut off: usize = 0usize;\n"
                    "    while off < 8usize {\n"
                    "        let mut ok: bool = false;\n"
                    "        match (&a[off..off + 16]).align_to::<16>() {\n"
                    "            Option.Some(sa) => {\n"
                    "                h = u32x4.load_aligned(sa, k).reduce_add_wrap() as u64;\n"
                    "                ok = true;\n"
                    "            }\n"
                    "            Option.None => {}\n"
                    "        }\n"
                    "        if ok { return h; }\n"
                    "        off = off + 1usize;\n"
                    "    }\n"
                    "    return h;\n"
                )
        else:
            body = (
                "    let mut xs: [u64; 4] = [1u64, 2u64, 3u64, 4u64];\n"
                "    let mut i: usize = 0usize;\n"
                "    let mut k: usize = 0usize;\n"
                "    while k < 2usize {\n"
                "        let p = &mut xs[i];\n"
                "        i = i +% 100000000usize;\n"
                "        *p = 7u64;\n"
                "        k = k + 1usize;\n"
                "    }\n"
                "    return xs[0];\n"
            )
        decls = f"fn {en}(_dd: u64) -> u64 {{\n{body}}}\n"
        return ProgBundle(self.seed, self.kind, self.ns, decls, en, is_trapping=True)


class AliasMutGen(BaseGen):
    def bundle(self):
        r = self.r
        sn = f"{self.ns}_AM"
        fn_bump = f"{self.ns}_am_bump"
        fn_fill = f"{self.ns}_am_fill"
        fn_sum = f"{self.ns}_am_sum"
        fn_mut = f"{self.ns}_am_mut"
        en = f"{self.ns}_entry"
        n = r.choice([8, 12, 16])
        k1 = r.randint(1, 31)
        k2 = r.randint(3, 97)
        lo = r.randint(0, n // 2 - 1)
        hi = r.randint(lo + 2, n)
        mid = r.randint(1, n - 2)
        decls = f"""struct {sn} {{
    a: u64,
    b: u64,
    c: u64,
    d: u64,
    xs: [u64; {n}],
}}
impl Copy for {sn} {{}}

fn {fn_bump}(p: &mut u64, delta: u64) {{
    let v = *p;
    *p = (v *% {k2}u64) +% delta;
    let w = *p;
    *p = w ^ (v >> 3u64);
}}

fn {fn_fill}(sl: &mut [u64], seed: u64) {{
    let mut i: usize = 0usize;
    while i < sl.len() {{
        sl[i] = sl[i] +% seed +% ((i as u64) *% {k1}u64);
        i = i + 1usize;
    }}
}}

fn {fn_sum}(sl: &[u64], init: u64) -> u64 {{
    let mut h: u64 = init;
    let mut i: usize = 0usize;
    while i < sl.len() {{
        h = rp_mix(h, sl[i]);
        i = i + 1usize;
    }}
    return h;
}}

rec fn {fn_mut}(s: &mut {sn}, n: usize, seed: u64, dd: u64) -> u64 {{
    if dd > 0 {{ return {fn_mut}(s, n, seed, dd - 1); }}
    let mut h: u64 = seed ^ s.b;
    {fn_bump}(&mut s.a, s.b +% seed);
    h = rp_mix(h, s.b);
    h = rp_mix(h, s.a);
    let mut i: usize = 0usize;
    while i < n {{
        let idx = (i + (seed as% usize)) % {n}usize;
        let prev = s.xs[idx];
        s.xs[idx] = prev +% s.a +% ((i as u64) *% {k1}u64);
        let after = s.xs[idx];
        if (after & 1u64) == 0u64 {{
            s.c = s.c ^ after;
        }} else {{
            s.d = s.d +% after;
        }}
        h = rp_mix(h, after ^ s.c);
        i = i + 1usize;
    }}
    {{
        let s1 = &mut s.xs[0..{mid}];
        {fn_fill}(s1, seed +% s.c);
    }}
    {{
        let s2 = &mut s.xs[{lo}..{hi}];
        {fn_fill}(s2, seed ^ s.d);
    }}
    {{
        let r1 = &s.xs[{lo}..{n}];
        h = {fn_sum}(r1, h);
    }}
    let mut j: usize = 0usize;
    while j < {n}usize {{
        let p = &mut s.xs[j];
        *p = (*p) +% s.d;
        j = j + 1usize;
    }}
    {fn_bump}(&mut s.b, s.c ^ s.d);
    return rp_mix(h, {fn_sum}(&s.xs[0..{n}], s.a ^ s.b));
}}

rec fn {en}(dd: u64) -> u64 {{
    if dd > 0 {{ return {en}(dd - 1); }}
    let mut s = {sn}.{{
        a: {r.randint(1, 999)}u64,
        b: {r.randint(1, 999)}u64,
        c: {r.randint(1, 999)}u64,
        d: {r.randint(1, 999)}u64,
        xs: [{r.randint(1, 97)}u64; {n}],
    }};
    let mut h: u64 = {self.seed & 0xFFFFFFFF}u64;
    for it in 0..{r.randint(3, 5)}u64 {{
        let r = {fn_mut}(&mut s, {r.randint(2, n)}usize, h +% it, 0u64);
        h = rp_mix(h, r);
        h = rp_mix(h, s.a ^ s.b);
        h = rp_mix(h, s.xs[(it as% usize) % {n}usize]);
    }}
    return h;
}}
"""
        return ProgBundle(self.seed, self.kind, self.ns, decls, en)


class LoopTrapsGen(BaseGen):
    def bundle(self):
        r = self.r
        en = f"{self.ns}_entry"
        fnm = f"{self.ns}_lt"
        pos = r.choice(["first", "mid", "last"])
        trap_cat = r.choice(["bounds", "overflow", "div_zero", "shift"])
        n = r.choice([4, 5, 6, 8])
        if pos == "first":
            target = 0
        elif pos == "last":
            target = n - 1
        else:
            target = n // 2
        if trap_cat == "bounds":
            decls = f"""fn {fnm}(n: usize, hit: usize) -> u64 {{
    let mut arr: [u64; {n}] = [{r.randint(1, 50)}u64; {n}];
    let mut h: u64 = {r.randint(1, 99)}u64;
    let mut i: usize = 0usize;
    while i < n {{
        h = rp_mix(h, i as u64);
        let idx = if i == hit then {n}usize else i;
        let v = arr[idx];
        arr[i] = v +% h;
        h = rp_mix(h, arr[i]);
        i = i + 1usize;
    }}
    return h;
}}

fn {en}(_dd: u64) -> u64 {{
    return {fnm}({n}usize, {target}usize);
}}
"""
        elif trap_cat == "overflow":
            t = self.pick(["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"])
            op = self.pick(["+", "-", "*"])
            if op == "+":
                a_lit, b_lit = signed_max_lit(t), f"1{t}"
            elif op == "-":
                a_lit, b_lit = signed_min_lit(t), f"1{t}"
            else:
                a_lit, b_lit = signed_max_lit(t), f"2{t}"
            decls = f"""fn {fnm}(n: usize, hit: usize) -> u64 {{
    let mut h: u64 = {r.randint(1, 99)}u64;
    let mut acc: {t} = 0{t};
    let mut i: usize = 0usize;
    while i < n {{
        h = rp_mix(h, i as u64);
        let a: {t} = if i == hit then {a_lit} else 1{t};
        let b: {t} = if i == hit then {b_lit} else 1{t};
        let c: {t} = a {op} b;
        acc = acc +% c;
        h = rp_mix(h, acc as% u64);
        i = i + 1usize;
    }}
    return h;
}}

fn {en}(_dd: u64) -> u64 {{
    return {fnm}({n}usize, {target}usize);
}}
"""
        elif trap_cat == "div_zero":
            t = self.pick(["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"])
            op = self.pick(["/", "%"])
            if t[0] == "i" and r.random() < 0.35:
                a_lit = signed_min_lit(t)
                b_lit = f"-1{t}"
            else:
                a_lit = f"17{t}"
                b_lit = f"0{t}"
            decls = f"""fn {fnm}(n: usize, hit: usize) -> u64 {{
    let mut h: u64 = {r.randint(1, 99)}u64;
    let mut i: usize = 0usize;
    while i < n {{
        h = rp_mix(h, i as u64);
        let a: {t} = if i == hit then {a_lit} else 17{t};
        let d: {t} = if i == hit then {b_lit} else 3{t};
        let q: {t} = a {op} d;
        h = rp_mix(h, q as% u64);
        i = i + 1usize;
    }}
    return h;
}}

fn {en}(_dd: u64) -> u64 {{
    return {fnm}({n}usize, {target}usize);
}}
"""
        else:
            t = self.pick(["u8", "u16", "u32", "u64", "i32", "i64"])
            op = self.pick(["<<", ">>"])
            w = BITS[t]
            decls = f"""fn {fnm}(n: usize, hit: usize) -> u64 {{
    let mut h: u64 = {r.randint(1, 99)}u64;
    let mut i: usize = 0usize;
    while i < n {{
        h = rp_mix(h, i as u64);
        let amt: {t} = if i == hit then {w}{t} else 1{t};
        let v: {t} = 5{t} {op} amt;
        h = rp_mix(h, v as% u64);
        i = i + 1usize;
    }}
    return h;
}}

fn {en}(_dd: u64) -> u64 {{
    return {fnm}({n}usize, {target}usize);
}}
"""
        return ProgBundle(self.seed, self.kind, self.ns, decls, en, is_trapping=True)


class StructRetGen(BaseGen):
    def bundle(self):
        r = self.r
        sn = f"{self.ns}_Big"
        en = f"{self.ns}_entry"
        f_mk = f"{self.ns}_sr_mk"
        f_opt = f"{self.ns}_sr_opt"
        f_pair = f"{self.ns}_sr_pair"
        words = r.choice([2, 4, 6, 8, 12, 16, 24, 32, 48, 60])
        k1 = r.randint(3, 97)
        k2 = r.randint(1, 63)
        decls = f"""struct {sn} {{
    tag: u64,
    lo: u32,
    hi: u32,
    flag: bool,
    data: [u64; {words}],
}}
impl Copy for {sn} {{}}

rec fn {f_mk}(seed: u64, n: usize, dd: u64) -> {sn} {{
    if dd > 0 {{ return {f_mk}(seed, n, dd - 1); }}
    let mut s = {sn}.{{
        tag: seed,
        lo: (seed as% u32),
        hi: ((seed >> 8u64) as% u32),
        flag: (seed & 1u64) == 0u64,
        data: [0u64; {words}],
    }};
    let mut i: usize = 0usize;
    while i < n {{
        let idx = i % {words}usize;
        s.data[idx] = (seed *% {k1}u64) +% (i as u64);
        if (s.data[idx] & 7u64) == 5u64 && i > 1usize {{
            s.tag = s.tag ^ s.data[idx];
            return s;
        }}
        s.lo = s.lo +% (s.data[idx] as% u32);
        s.hi = s.hi ^ ((i as% u32) *% 3u32);
        i = i + 1usize;
    }}
    s.flag = (s.lo ^ s.hi) > {k2}u32;
    return s;
}}

rec fn {f_opt}(x: {sn}, seed: u64, dd: u64) -> Option<{sn}> {{
    if dd > 0 {{ return {f_opt}(x, seed, dd - 1); }}
    if (seed & 3u64) == 2u64 {{
        return Option.None;
    }}
    let mut s = x;
    s.tag = s.tag +% seed;
    s.data[(seed as% usize) % {words}usize] = s.tag ^ {k1}u64;
    if s.flag {{
        s.lo = s.lo +% 11u32;
        return Option.Some(s);
    }}
    s.hi = s.hi +% 17u32;
    return Option.Some(s);
}}

rec fn {f_pair}(x: {sn}, seed: u64, dd: u64) -> ({sn}, u64) {{
    if dd > 0 {{ return {f_pair}(x, seed, dd - 1); }}
    let mut s = x;
    let mut acc: u64 = seed;
    for i in 0..{words}usize {{
        if (i & 1usize) == 0usize {{
            s.data[i] = s.data[i] ^ (seed +% (i as u64));
        }}
        acc = rp_mix(acc, s.data[i]);
    }}
    s.tag = acc;
    return (s, acc +% (s.lo as u64));
}}

rec fn {en}(dd: u64) -> u64 {{
    if dd > 0 {{ return {en}(dd - 1); }}
    let mut h: u64 = {self.seed & 0xFFFFFFFF}u64;
    for it in 0..{r.randint(2, 4)}u64 {{
        let s0 = {f_mk}(h +% it, {r.randint(2, words + 2)}usize, 0u64);
        let s1 = match {f_opt}(s0, h ^ (it *% 3u64), 0u64) {{
            Option.Some(v) => v,
            Option.None => s0,
        }};
        let (s2, extra) = {f_pair}(s1, h +% it, 0u64);
        h = rp_mix(h, s2.tag);
        h = rp_mix(h, extra);
        h = rp_mix(h, (s2.lo as u64) ^ ((s2.hi as u64) << 16u64));
        h = rp_mix_bool(h, s2.flag);
        for i in 0..{words}usize {{
            h = rp_mix(h, s2.data[i]);
        }}
    }}
    return h;
}}
"""
        return ProgBundle(self.seed, self.kind, self.ns, decls, en)


class EarlyExitGen(BaseGen):
    def bundle(self):
        r = self.r
        en = f"{self.ns}_entry"
        fnm = f"{self.ns}_ee"
        n_outer = r.randint(3, 6)
        n_inner = r.randint(3, 6)
        m1 = r.randint(3, 97)
        m2 = r.randint(5, 89)
        ret_hit = r.randint(5, 19)
        brk_hit = r.randint(2, 7)
        decls = f"""rec fn {fnm}(lim_o: usize, lim_i: usize, xs: &mut [u64; 8], out_acc: &mut u64, seed: u64, dd: u64) -> u64 {{
    if dd > 0 {{ return {fnm}(lim_o, lim_i, xs, out_acc, seed, dd - 1); }}
    let mut a: u64 = seed;
    let mut b: u64 = seed ^ 0x9e37u64;
    let mut i: usize = 0usize;
    while i < lim_o {{
        let cur_i = i;
        i = i + 1usize;
        xs[cur_i & 7usize] = xs[cur_i & 7usize] +% a;
        if ((a +% (cur_i as u64)) % 5u64) == 0u64 {{
            *out_acc = (*out_acc) ^ a;
            continue;
        }}
        let mut j: usize = 0usize;
        while j < lim_i {{
            let cur_j = j;
            j = j + 1usize;
            let idx = (cur_i + cur_j) & 7usize;
            let v = xs[idx] *% {m1}u64 +% (cur_j as u64);
            xs[idx] = v;
            a = rp_mix(a, v);
            if (v % 7u64) == 1u64 {{
                b = b +% {m2}u64;
                continue;
            }}
            if (v % 11u64) == {brk_hit}u64 {{
                *out_acc = (*out_acc) +% b;
                break;
            }}
            if (a % 23u64) == {ret_hit}u64 {{
                *out_acc = (*out_acc) ^ (a +% b);
                return rp_mix(a, b);
            }}
            b = b ^ (v >> 2u64);
        }}
        if (b % 9u64) == 3u64 {{
            a = a +% 13u64;
            break;
        }}
        a = a +% b;
    }}
    *out_acc = (*out_acc) +% a ^ b;
    return rp_mix(a, b);
}}

rec fn {en}(dd: u64) -> u64 {{
    if dd > 0 {{ return {en}(dd - 1); }}
    let mut xs: [u64; 8] = [1u64, 3u64, 5u64, 7u64, 11u64, 13u64, 17u64, 19u64];
    let mut acc: u64 = 17u64;
    let mut h: u64 = {self.seed & 0xFFFFFFFF}u64;
    for it in 0..4u64 {{
        let r = {fnm}({n_outer}usize + ((it & 1u64) as% usize), {n_inner}usize, &mut xs, &mut acc, h ^ it, 0u64);
        h = rp_mix(h, r);
        h = rp_mix(h, acc);
    }}
    for k in 0..8usize {{
        h = rp_mix(h, xs[k]);
    }}
    return h;
}}
"""
        return ProgBundle(self.seed, self.kind, self.ns, decls, en)


class NestedLoopsGen(BaseGen):
    def bundle(self):
        r = self.r
        en = f"{self.ns}_entry"
        fn_inner = f"{self.ns}_nl_in"
        fnm = f"{self.ns}_nl"
        c_mid = r.randint(1, 3)
        m1 = r.randint(3, 97)
        depth3 = r.random() < 0.65
        if depth3:
            body_mid = f"""        for j in 0..{c_mid}usize {{
            let mut k: usize = 0usize;
            while k < n2 {{
                let idx = (i + j + k) & 7usize;
                let step = {fn_inner}(acc, (xs[idx] +% (k as u64)), (i ^ j) as u64);
                xs[idx] = step;
                acc = rp_mix(acc, step);
                k = k + 1usize;
            }}
        }}"""
        else:
            body_mid = f"""        let mut j: usize = 0usize;
        while j < n2 {{
            let idx = (i + j) & 7usize;
            let step = {fn_inner}(acc, xs[idx], (i + j) as u64);
            xs[idx] = step ^ (j as u64);
            acc = rp_mix(acc, step);
            j = j + 1usize;
        }}"""
        decls = f"""fn {fn_inner}(a: u64, b: u64, c: u64) -> u64 {{
    let t = (a ^ (b *% {m1}u64)) +% c;
    return t ^ (t >> 7u64);
}}

rec fn {fnm}(n1: usize, n2: usize, xs: &mut [u64; 8], seed: u64, dd: u64) -> u64 {{
    if dd > 0 {{ return {fnm}(n1, n2, xs, seed, dd - 1); }}
    let mut acc: u64 = seed;
    let mut i: usize = 0usize;
    while i < n1 {{
        acc = acc +% ((i as u64) *% 3u64);
{body_mid}
        acc = rp_mix(acc, xs[i & 7usize]);
        i = i + 1usize;
    }}
    return acc;
}}

rec fn {en}(dd: u64) -> u64 {{
    if dd > 0 {{ return {en}(dd - 1); }}
    let mut xs: [u64; 8] = [2u64, 4u64, 6u64, 8u64, 10u64, 12u64, 14u64, 16u64];
    let mut h: u64 = {self.seed & 0xFFFFFFFF}u64;
    let b1s: [usize; 5] = [0usize, 1usize, 2usize, 3usize, {r.randint(1, 4)}usize];
    let b2s: [usize; 5] = [0usize, 1usize, 3usize, 1usize, {r.randint(0, 4)}usize];
    for t in 0..5usize {{
        h = rp_mix(h, {fnm}(b1s[t], b2s[t], &mut xs, h ^ (t as u64), 0u64));
    }}
    for k in 0..8usize {{
        h = rp_mix(h, xs[k]);
    }}
    return h;
}}
"""
        return ProgBundle(self.seed, self.kind, self.ns, decls, en)


class IntEdgesGen(BaseGen):
    def bundle(self):
        r = self.r
        en = f"{self.ns}_entry"
        fnm = f"{self.ns}_ie"
        t = self.pick(["u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "usize", "isize"])
        b = BITS[t]
        if t[0] == "i":
            min_v = -(1 << (b - 1))
            max_v = (1 << (b - 1)) - 1
            vals = [0, 1, -1, min_v, max_v, min_v + 1, max_v - 1, 1 << (b - 2)]
        else:
            max_v = (1 << b) - 1
            vals = [0, 1, 2, max_v, max_v - 1, 1 << (b - 1), (1 << (b - 1)) - 1, 1 << (b - 2)]
        val_lits = [typed_int(t, v) for v in vals]
        k_guard = r.choice([1, 2, 3, 4])
        lo_v = -10 if t[0] == "i" else 2
        hi_v = 10 if t[0] == "i" else 20
        decls = f"""fn {fnm}(xs: &[u64], k: usize, seed: u64) -> u64 {{
    let vals: [{t}; {len(val_lits)}] = [{', '.join(val_lits)}];
    let mut h: u64 = seed;
    let lo: {t} = {typed_int(t, lo_v)};
    let hi: {t} = {typed_int(t, hi_v)};
    let mut i: usize = 0usize;
    while i < {len(val_lits)}usize {{
        let x = vals[i];
        let y = vals[(i + 1usize) % {len(val_lits)}usize];
        let s0: {t} = x << 0{t};
        let s1: {t} = x << {b - 1}{t};
        let s2: {t} = x >> 0{t};
        let s3: {t} = x >> {b - 1}{t};
        let sw1: {t} = x <<% {b}{t};
        let sw2: {t} = x >>% {b + 1}{t};
        let cl: {t} = x.clamp(lo, hi);
        let mn: {t} = x.min(y);
        let mx: {t} = x.max(y);
        h = rp_mix(h, s0 as% u64);
        h = rp_mix(h, s1 as% u64);
        h = rp_mix(h, s2 as% u64);
        h = rp_mix(h, s3 as% u64);
        h = rp_mix(h, sw1 as% u64);
        h = rp_mix(h, sw2 as% u64);
        h = rp_mix(h, cl as% u64);
        h = rp_mix(h, mn as% u64);
        h = rp_mix(h, mx as% u64);
        h = rp_mix_bool(h, x < y);
        h = rp_mix_bool(h, x <= y);
        h = rp_mix_bool(h, x == y);
        let wi: i64 = x as% i64;
        h = rp_mix(h, wi as% u64);
        i = i + 1usize;
    }}
    let mut j: usize = 0usize;
    while j <= xs.len() {{
        if xs.len() - j >= k {{
            let mut m: usize = 0usize;
            while m < k {{
                h = rp_mix(h, xs[j + m]);
                m = m + 1usize;
            }}
        }} else {{
            h = rp_mix(h, (xs.len() - j) as u64);
        }}
        j = j + 1usize;
    }}
    return h;
}}

rec fn {en}(dd: u64) -> u64 {{
    if dd > 0 {{ return {en}(dd - 1); }}
    let xs: [u64; 6] = [10u64, 20u64, 30u64, 40u64, 50u64, 60u64];
    let mut h: u64 = {self.seed & 0xFFFFFFFF}u64;
    h = rp_mix(h, {fnm}(&xs[0..6], {k_guard}usize, h));
    h = rp_mix(h, {fnm}(&xs[0..0], 1usize, h));
    h = rp_mix(h, {fnm}(&xs[0..{k_guard}], {k_guard}usize, h));
    return h;
}}
"""
        return ProgBundle(self.seed, self.kind, self.ns, decls, en)


def pick_effective_kind(seed, kind, allow_traps):
    if kind != "all":
        return kind
    r = random.Random(seed ^ 0x5A5A5A5A)
    if allow_traps and r.random() < 0.12:
        return "loop_traps" if r.random() < 0.5 else "traps"
    pool = [
        ("scalar", 9),
        ("bools", 10),
        ("loops", 14),
        ("aggregates", 7),
        ("calls", 7),
        ("vec128", 8),
        ("vecwide", 5),
        ("narrow", 4),
        ("fma", 3),
        ("minmax", 3),
        ("alias_mut", 7),
        ("struct_ret", 6),
        ("early_exit", 6),
        ("nested_loops", 5),
        ("int_edges", 6),
    ]
    names = [p[0] for p in pool]
    weights = [p[1] for p in pool]
    return r.choices(names, weights=weights, k=1)[0]


def gen_bundle(seed, kind, ns, allow_traps):
    ek = pick_effective_kind(seed, kind, allow_traps)
    if ek in ("scalar", "calls"):
        return ExprGen(seed, ns, ek).bundle()
    if ek == "bools":
        return BoolsGen(seed, ns, ek).bundle()
    if ek == "loops":
        return LoopsGen(seed, ns, ek).bundle()
    if ek == "aggregates":
        return AggregatesGen(seed, ns, ek).bundle()
    if ek in ("vec128", "vecwide"):
        return VecGen(seed, ns, ek).bundle()
    if ek == "narrow":
        return NarrowGen(seed, ns, ek).bundle()
    if ek == "fma":
        return FmaGen(seed, ns, ek).bundle()
    if ek == "minmax":
        return MinMaxGen(seed, ns, ek).bundle()
    if ek == "alias_mut":
        return AliasMutGen(seed, ns, ek).bundle()
    if ek == "loop_traps":
        return LoopTrapsGen(seed, ns, ek).bundle()
    if ek == "struct_ret":
        return StructRetGen(seed, ns, ek).bundle()
    if ek == "early_exit":
        return EarlyExitGen(seed, ns, ek).bundle()
    if ek == "nested_loops":
        return NestedLoopsGen(seed, ns, ek).bundle()
    if ek == "int_edges":
        return IntEdgesGen(seed, ns, ek).bundle()
    if ek == "traps":
        return TrapsGen(seed, ns, ek).bundle()
    raise ValueError(f"unknown kind {ek}")


def assemble_source(bundles, mode, expected=None):
    parts = ["import std.mem;\n"]
    if mode == "native":
        parts.append("import std.io;\n")
    else:
        parts.append("import std.debug;\n")
    parts.append("\n")
    parts.append(SHARED_HELPERS)
    parts.append("\n")
    for b in bundles:
        parts.append(b.decls)
        parts.append("\n")
    parts.append("fn main() -> i32 {\n")
    if mode == "native":
        for i, b in enumerate(bundles):
            parts.append(f"    let d_{i} = {b.entry_name}(0u64);\n")
            parts.append(f"    io.print(f\"{i} {{d_{i}}}\\n\");\n")
    else:
        for i, b in enumerate(bundles):
            parts.append(f"    let d_{i} = {b.entry_name}(0u64);\n")
            if expected is not None and i < len(expected) and expected[i] is not None:
                parts.append(f"    debug.assert(d_{i} == {expected[i]}u64, \"mismatch p_{i}\");\n")
    parts.append("    return 0;\n}\n")
    return "".join(parts)


def make_wasm_source(native_src, expected):
    lines = native_src.splitlines(True)
    out = []
    in_main = False
    for ln in lines:
        if ln.strip() == "import std.io;":
            out.append("import std.debug;\n")
            continue
        if ln.startswith("fn main("):
            in_main = True
            out.append(ln)
            continue
        if in_main:
            m = re.match(r'^(\s*)io\.print\(f"(\d+)\s+\{d_(\d+)\}\\n"\);\s*$', ln)
            if m and expected is not None:
                ind, idx_s, d_idx = m.group(1), m.group(2), int(m.group(3))
                if d_idx < len(expected) and expected[d_idx] is not None:
                    out.append(f"{ind}debug.assert(d_{d_idx} == {expected[d_idx]}u64, \"mismatch p_{idx_s}\");\n")
                    continue
            if ln.strip() == "}":
                in_main = False
        out.append(ln)
    return "".join(out)


def find_exe(explicit, env_key, fallbacks):
    if explicit:
        return os.path.expanduser(explicit)
    ev = os.environ.get(env_key, "")
    if ev:
        return os.path.expanduser(ev)
    for fb in fallbacks:
        p = os.path.expanduser(fb)
        if os.path.sep in p:
            if os.path.isfile(p) and os.access(p, os.X_OK):
                return p
        else:
            w = shutil.which(p)
            if w:
                return w
    return fallbacks[-1]


class Runner:
    def __init__(self, args, work_dir):
        self.stave = find_exe(args.stave, "STAVE_STAGE1_BIN", ["stave"])
        self.betool = find_exe(args.betool, "STAVE_BETOOL_BIN", ["betool"])
        self.sde = find_exe(args.sde, "STAVE_SDE", ["~/sde/sde64", "sde64"])
        self.node = find_exe(args.node, "STAVE_NODE", ["node", "/usr/bin/node"])
        self.qemu = find_exe(args.qemu, "STAVE_QEMU_A64", ["qemu-aarch64"])
        self.work_dir = work_dir
        self.compile_timeout = args.compile_timeout
        self.run_timeout = args.run_timeout
        self.node_script = os.path.join(work_dir, "rp_node.js")
        with open(self.node_script, "w", encoding="utf-8") as f:
            f.write(NODE_RUNNER)
        self.a64_direct = {}
        self.a64_lock = threading.Lock()

    def _run(self, cmd, cwd=None, timeout=60, env=None):
        try:
            r = subprocess.run(
                cmd,
                cwd=cwd,
                env=env,
                stdin=subprocess.DEVNULL,
                capture_output=True,
                timeout=timeout,
            )
            return r.returncode, r.stdout.decode("utf-8", "replace"), r.stderr.decode("utf-8", "replace")
        except subprocess.TimeoutExpired:
            return 124, "", "timeout"
        except FileNotFoundError as e:
            return 127, "", str(e)

    def dump_release_ir(self, src_path, out_dir, tag, target="x86_64-linux"):
        ddir = os.path.join(out_dir, f"{tag}_ir_d")
        shutil.rmtree(ddir, ignore_errors=True)
        os.makedirs(ddir, exist_ok=True)
        cmd = [self.stave, "check", "--release", "--dump=ir", "--dump-dir", ddir, "--target", target, src_path]
        rc, so, se = self._run(cmd, cwd=os.path.dirname(src_path), timeout=self.compile_timeout)
        if rc != 0:
            shutil.rmtree(ddir, ignore_errors=True)
            return None, {"status": "build_error", "rc": rc, "detail": (so + se)[:500]}
        ir_path = None
        for dp, dirs, fns in os.walk(ddir):
            dirs.sort()
            for fn in sorted(fns):
                if fn.startswith("ir") and fn.endswith(".txt"):
                    ir_path = os.path.join(dp, fn)
                    break
            if ir_path:
                break
        if not ir_path:
            shutil.rmtree(ddir, ignore_errors=True)
            return None, {"status": "build_error", "rc": 1, "detail": "missing ir.txt dump"}
        return ir_path, None

    def probe_opt_limits(self):
        pdir = os.path.join(self.work_dir, "probe_opt_limits")
        shutil.rmtree(pdir, ignore_errors=True)
        os.makedirs(pdir, exist_ok=True)
        try:
            src = os.path.join(pdir, "p.stv")
            with open(src, "w", encoding="utf-8") as f:
                f.write("fn main() -> i32 { return 0; }\n")
            ir_path, err = self.dump_release_ir(src, pdir, "p")
            if err is not None:
                return False
            env_good = dict(os.environ)
            env_good["STAVE_OPT_LIMITS"] = "mem=0"
            rc_good, _, _ = self._run(
                [self.stave, "ir", "opt", "--passes=full", ir_path],
                timeout=self.compile_timeout,
                env=env_good,
            )
            env_bad = dict(os.environ)
            env_bad["STAVE_OPT_LIMITS"] = "__stave_probe_invalid__=0"
            rc_bad, _, _ = self._run(
                [self.stave, "ir", "opt", "--passes=full", ir_path],
                timeout=self.compile_timeout,
                env=env_bad,
            )
            return rc_good == 0 and rc_bad == 2
        finally:
            shutil.rmtree(pdir, ignore_errors=True)

    def run_ir_opt(self, ir_path, cfg):
        cmd = [self.stave, "ir", "opt"]
        env = None
        if cfg == "opt-base":
            cmd.append("--passes=base")
        elif cfg == "opt-noinline":
            cmd += ["--passes=full", "--limit", "threshold=0"]
        elif cfg == "opt-full":
            cmd.append("--passes=full")
        elif cfg == "opt-all-off":
            cmd.append("--passes=full")
            env = dict(os.environ)
            env["STAVE_OPT_LIMITS"] = ",".join(f"{p}=0" for p in OPT_PHASE_SWITCHES)
        elif cfg.startswith("opt-no-") and cfg[7:] in OPT_PHASE_SWITCHES:
            cmd.append("--passes=full")
            env = dict(os.environ)
            env["STAVE_OPT_LIMITS"] = f"{cfg[7:]}=0"
        else:
            return None, {"status": "build_error", "rc": 2, "detail": f"unknown opt config {cfg}"}
        cmd.append(ir_path)
        rc, so, se = self._run(cmd, timeout=self.compile_timeout, env=env)
        if rc != 0:
            return None, {"status": "opt_error", "rc": rc, "detail": (so + se)[:500]}
        return so, None

    def emit_link_run_ir(self, ir_text, out_dir, tag):
        os.makedirs(out_dir, exist_ok=True)
        ir_file = os.path.join(out_dir, f"{tag}.ir")
        l_file = os.path.join(out_dir, f"{tag}.l")
        exe_file = os.path.join(out_dir, f"{tag}.elf")
        try:
            with open(ir_file, "w", encoding="utf-8") as f:
                f.write(ir_text)
            rc, so, se = self._run([self.betool, "emit", ir_file], timeout=self.compile_timeout)
            if rc != 0:
                return {"status": "emit_error", "rc": rc, "detail": (so + se)[:500]}
            with open(l_file, "w", encoding="utf-8") as f:
                f.write(so)
            rc2, so2, se2 = self._run([self.betool, "link", l_file, "-o", exe_file], timeout=self.compile_timeout)
            if rc2 != 0:
                return {"status": "link_error", "rc": rc2, "detail": (so2 + se2)[:500]}
            rc3, so3, se3 = self._run([exe_file], timeout=self.run_timeout)
            return self._classify_native(rc3, so3, se3)
        finally:
            for p in (ir_file, l_file, exe_file):
                try:
                    os.remove(p)
                except OSError:
                    pass

    def _has_a64_build(self, release):
        with self.a64_lock:
            if release in self.a64_direct:
                return self.a64_direct[release]
            pdir = os.path.join(self.work_dir, f"probe_a64_{'rel' if release else 'dbg'}")
            os.makedirs(pdir, exist_ok=True)
            src = os.path.join(pdir, "p.stv")
            out = os.path.join(pdir, "p.elf")
            with open(src, "w", encoding="utf-8") as f:
                f.write("fn main() -> i32 { return 0; }\n")
            cmd = [self.stave, "build"]
            if release:
                cmd.append("--release")
            cmd += ["--target", "aarch64-linux", src, "-o", out]
            rc, so, se = self._run(cmd, timeout=self.compile_timeout)
            ok = rc == 0
            self.a64_direct[release] = ok
            return ok

    def run_leg(self, leg, src_path, out_dir, tag):
        target, release, mode = LEG_CONFIGS[leg]
        os.makedirs(out_dir, exist_ok=True)
        base = os.path.join(out_dir, f"{tag}_{leg.replace('+', '_')}")
        if mode in ("native", "sde"):
            cmd = [self.stave, "build"]
            if release:
                cmd.append("--release")
            cmd += ["--target", target, src_path, "-o", base]
            rc, so, se = self._run(cmd, cwd=os.path.dirname(src_path), timeout=self.compile_timeout)
            if rc != 0:
                return {"status": "build_error", "rc": rc, "detail": (so + se)[:500]}
            run_cmd = [base] if mode == "native" else [self.sde, "-future", "--", base]
            rc, so, se = self._run(run_cmd, timeout=self.run_timeout)
            return self._classify_native(rc, so, se)
        if mode == "a64":
            if self._has_a64_build(release):
                cmd = [self.stave, "build"]
                if release:
                    cmd.append("--release")
                cmd += ["--target", target, src_path, "-o", base + ".elf"]
                rc, so, se = self._run(cmd, cwd=os.path.dirname(src_path), timeout=self.compile_timeout)
                if rc != 0:
                    return {"status": "build_error", "rc": rc, "detail": (so + se)[:500]}
            else:
                ddir = base + "_d"
                shutil.rmtree(ddir, ignore_errors=True)
                os.makedirs(ddir, exist_ok=True)
                lv = "opt" if release else "ir"
                cmd = [self.stave, "check"]
                if release:
                    cmd.append("--release")
                cmd += [f"--dump={lv}", "--dump-dir", ddir, "--target", target, src_path]
                rc, so, se = self._run(cmd, cwd=os.path.dirname(src_path), timeout=self.compile_timeout)
                if rc != 0:
                    return {"status": "build_error", "rc": rc, "detail": (so + se)[:500]}
                ir_path = None
                for dp, dirs, fns in os.walk(ddir):
                    dirs.sort()
                    for fn in sorted(fns):
                        if fn.startswith(lv) and fn.endswith(".txt"):
                            ir_path = os.path.join(dp, fn)
                            break
                    if ir_path:
                        break
                if not ir_path:
                    return {"status": "build_error", "rc": 1, "detail": f"missing {lv}.txt dump"}
                rc, so, se = self._run([self.betool, "emit", ir_path], timeout=self.compile_timeout)
                if rc != 0:
                    return {"status": "emit_error", "rc": rc, "detail": (so + se)[:500]}
                lpath = base + ".l"
                with open(lpath, "w", encoding="utf-8") as f:
                    f.write(so)
                if so.startswith("unsupported ") or "\nunsupported " in so:
                    m = re.search(r"^unsupported .*", so, re.M)
                    return {"status": "unsupported", "rc": 2, "detail": m.group(0)[:300] if m else "unsupported"}
                rc, so2, se2 = self._run([self.betool, "link", lpath, "-o", base + ".elf"], timeout=self.compile_timeout)
                if rc != 0:
                    return {"status": "link_error", "rc": rc, "detail": (so2 + se2)[:500]}
            rc, so, se = self._run([self.qemu, base + ".elf"], timeout=self.run_timeout)
            return self._classify_native(rc, so, se)
        if mode == "wasm":
            wpath = base + ".wasm"
            cmd = [self.stave, "build"]
            if release:
                cmd.append("--release")
            cmd += ["--target", target, src_path, "-o", wpath]
            rc, so, se = self._run(cmd, cwd=os.path.dirname(src_path), timeout=self.compile_timeout)
            if rc != 0:
                return {"status": "build_error", "rc": rc, "detail": (so + se)[:500]}
            rc, so, se = self._run([self.node, self.node_script, wpath], timeout=self.run_timeout)
            if rc != 0:
                if rc == 124:
                    return {"status": "timeout", "rc": 124, "detail": "timeout"}
                return {"status": "node_error", "rc": rc, "detail": (so + se)[:500]}
            try:
                data = json.loads(so.strip().splitlines()[-1])
            except (ValueError, IndexError):
                return {"status": "node_error", "rc": rc, "detail": (so + se)[:500]}
            st = data.get("status")
            if st == "ok":
                return {"status": "ok", "rc": 0, "digests": None}
            if st == "invalid":
                return {"status": "invalid", "rc": 1, "detail": data.get("error", "")[:400]}
            pmsg = data.get("panic", "")
            pread_err = data.get("panic_read_error", "")
            parsed = parse_panic(pmsg)
            if parsed:
                return {
                    "status": "trap",
                    "rc": 101,
                    "kind": parsed[0],
                    "file": parsed[1],
                    "line": parsed[2],
                    "raw": parsed[3],
                }
            raw_fallback = pmsg or data.get("error", "")
            if pread_err:
                raw_fallback = f"{raw_fallback} (panic_read_error: {pread_err})"
            return {"status": "trap", "rc": 101, "kind": data.get("error_name", "Trap"), "file": "<unknown>", "line": 0, "raw": raw_fallback}
        raise ValueError(f"unknown leg mode {mode}")

    def _classify_native(self, rc, so, se):
        if rc == 124:
            return {"status": "timeout", "rc": 124, "detail": "timeout"}
        if rc < 0:
            return {"status": "signal", "rc": 128 - rc, "detail": f"signal {-rc}"}
        if rc == 101:
            parsed = parse_panic(se)
            if parsed:
                return {
                    "status": "trap",
                    "rc": 101,
                    "kind": parsed[0],
                    "file": parsed[1],
                    "line": parsed[2],
                    "raw": parsed[3],
                }
            return {"status": "trap", "rc": 101, "kind": "Unknown", "file": "<unknown>", "line": 0, "raw": se.strip()[:300]}
        if rc >= 128:
            return {"status": "signal", "rc": rc, "detail": (se.strip() or f"exit {rc}")[:300]}
        if rc != 0:
            return {"status": "exit_error", "rc": rc, "detail": (so + se)[:300]}
        digests = {}
        for ln in so.splitlines():
            m = re.match(r"^(\d+)\s+(\d+)$", ln.strip())
            if m:
                digests[int(m.group(1))] = int(m.group(2))
        return {"status": "ok", "rc": 0, "digests": digests}


def format_result(res):
    st = res["status"]
    if st == "ok":
        if res.get("digests") is None:
            return "ok(assert-passed)"
        ds = res["digests"]
        if len(ds) == 1 and 0 in ds:
            return f"ok({ds[0]})"
        return f"ok({len(ds)} digests)"
    if st == "trap":
        return f"trap({res['kind']} at {res['file']}:{res['line']})"
    return f"{st}(rc={res.get('rc')}, {res.get('detail', '').replace(chr(10), ' ')[:160]})"


def compare_results(ref_res, leg_res, leg, count):
    rst = ref_res["status"]
    lst = leg_res["status"]
    if rst == "ok" and lst == "ok":
        if leg_res.get("digests") is None:
            return None
        for i in range(count):
            rv = ref_res["digests"].get(i)
            lv = leg_res["digests"].get(i)
            if rv != lv:
                return {"type": "value", "index": i, "ref": rv, "leg": lv}
        return None
    if rst == "trap" and lst == "trap":
        if ref_res["kind"] != leg_res["kind"]:
            return {"type": "trap_kind", "index": 0 if count == 1 else None, "ref": format_result(ref_res), "leg": format_result(leg_res)}
        if is_release_wasm(leg) and leg_res["file"] == "<unknown>" and leg_res["line"] == 0:
            return None
        if ref_res["file"] != leg_res["file"] or ref_res["line"] != leg_res["line"]:
            return {"type": "trap_site", "index": 0 if count == 1 else None, "ref": format_result(ref_res), "leg": format_result(leg_res)}
        return None
    if lst == "trap" and rst == "ok" and LEG_CONFIGS[leg][2] == "wasm" and leg_res["kind"] == "Assert":
        m = re.search(r"mismatch p_(\d+)", leg_res.get("raw", ""))
        if m:
            idx = int(m.group(1))
            return {"type": "value", "index": idx, "ref": ref_res["digests"].get(idx), "leg": "assert_mismatch"}
    return {"type": f"{rst}_vs_{lst}", "index": 0 if count == 1 else None, "ref": format_result(ref_res), "leg": format_result(leg_res)}


def same_diff_class(orig_type, new_diff):
    if new_diff is None:
        return False
    nt = new_diff["type"]
    if orig_type == "value":
        return nt == "value"
    if orig_type == "trap_kind":
        return nt == "trap_kind"
    if orig_type == "trap_site":
        return nt == "trap_site"
    if orig_type.endswith("_vs_invalid"):
        return nt.endswith("_vs_invalid")
    if orig_type.endswith("_vs_build_error") or orig_type.endswith("_vs_emit_error") or orig_type.endswith("_vs_link_error"):
        return nt == orig_type
    return nt == orig_type


def balanced_braces(lines):
    depth = 0
    for ln in lines:
        for ch in ln:
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth < 0:
                    return False
    return depth == 0


def test_candidate(runner, leg, src_text, orig_type, work_dir, slot):
    sdir = os.path.join(work_dir, f"shr_{slot}")
    os.makedirs(sdir, exist_ok=True)
    try:
        npath = os.path.join(sdir, "p.stv")
        with open(npath, "w", encoding="utf-8") as f:
            f.write(src_text)
        ref_res = runner.run_leg("x64-debug", npath, sdir, "ref")
        if ref_res["status"] not in ("ok", "trap"):
            return False, None, None
        if ref_res["status"] == "ok" and 0 not in ref_res["digests"]:
            return False, None, None
        if LEG_CONFIGS[leg][2] == "wasm":
            expected = [ref_res["digests"][0]] if ref_res["status"] == "ok" else None
            wdir = os.path.join(sdir, "w")
            os.makedirs(wdir, exist_ok=True)
            wpath = os.path.join(wdir, "p.stv")
            with open(wpath, "w", encoding="utf-8") as f:
                f.write(make_wasm_source(src_text, expected))
            leg_res = runner.run_leg(leg, wpath, sdir, "leg")
        else:
            leg_res = runner.run_leg(leg, npath, sdir, "leg")
        diff = compare_results(ref_res, leg_res, leg, 1)
        return same_diff_class(orig_type, diff), ref_res, leg_res
    finally:
        shutil.rmtree(sdir, ignore_errors=True)


def shrink_source(runner, leg, src_text, orig_type, work_dir, time_limit=60.0):
    t0 = time.time()
    lines = src_text.splitlines(True)
    ok, ref_r, leg_r = test_candidate(runner, leg, "".join(lines), orig_type, work_dir, 0)
    if not ok:
        return src_text, ref_r, leg_r
    cur = lines
    cur_ref, cur_leg = ref_r, leg_r
    n = max(len(cur) // 2, 1)
    step = 0
    while time.time() - t0 < time_limit and len(cur) > 3:
        changed = False
        i = 0
        while i < len(cur) and time.time() - t0 < time_limit:
            cands = []
            if n <= len(cur) and balanced_braces(cur[i : i + n]):
                cand = cur[:i] + cur[i + n :]
                if any("fn main(" in x for x in cand):
                    cands.append(cand)
            elif n <= 2 and i < len(cur) and cur[i].rstrip().endswith("{"):
                d = 0
                end = i
                for e in range(i, len(cur)):
                    d += cur[e].count("{") - cur[e].count("}")
                    end = e
                    if d == 0:
                        break
                if d == 0 and end > i:
                    c1 = cur[:i] + cur[end + 1 :]
                    if any("fn main(" in x for x in c1):
                        cands.append(c1)
                    c2 = cur[:i] + cur[i + 1 : end] + cur[end + 1 :]
                    if any("fn main(" in x for x in c2):
                        cands.append(c2)
            accepted = False
            for cand in cands:
                step += 1
                good, nr, nl = test_candidate(runner, leg, "".join(cand), orig_type, work_dir, step)
                if good:
                    cur = cand
                    cur_ref, cur_leg = nr, nl
                    changed = True
                    accepted = True
                    break
            if not accepted:
                i += max(n // 2, 1)
        if n > 1:
            n = max(n // 2, 1)
        elif not changed:
            break
    return "".join(cur), cur_ref, cur_leg


def eval_single_seed(runner, seed, kind, legs, work_dir, do_shrink):
    b = gen_bundle(seed, kind, "p_0", allow_traps=True)
    src = assemble_source([b], "native")
    sdir = os.path.join(work_dir, f"s_{seed}")
    os.makedirs(sdir, exist_ok=True)
    npath = os.path.join(sdir, "p.stv")
    with open(npath, "w", encoding="utf-8") as f:
        f.write(src)
    ref_res = runner.run_leg("x64-debug", npath, sdir, "ref")
    if ref_res["status"] not in ("ok", "trap") or (ref_res["status"] == "ok" and 0 not in ref_res.get("digests", {})):
        shutil.rmtree(sdir, ignore_errors=True)
        return {
            "seed": seed,
            "kind": pick_effective_kind(seed, kind, True),
            "compile_fail": True,
            "detail": format_result(ref_res),
            "diffs": [],
            "traps": 0,
        }
    expected = [ref_res["digests"][0]] if ref_res["status"] == "ok" else None
    wpath = None
    diffs = []
    for leg in legs:
        if LEG_CONFIGS[leg][2] == "wasm":
            if wpath is None:
                wdir = os.path.join(sdir, "w")
                os.makedirs(wdir, exist_ok=True)
                wpath = os.path.join(wdir, "p.stv")
                with open(wpath, "w", encoding="utf-8") as f:
                    f.write(assemble_source([b], "wasm", expected=expected))
            leg_res = runner.run_leg(leg, wpath, sdir, "leg")
        else:
            leg_res = runner.run_leg(leg, npath, sdir, "leg")
        d = compare_results(ref_res, leg_res, leg, 1)
        if d is not None:
            entry = {
                "seed": seed,
                "kind": pick_effective_kind(seed, kind, True),
                "leg": leg,
                "diff_type": d["type"],
                "ref": format_result(ref_res),
                "got": format_result(leg_res),
                "detail": d,
            }
            if do_shrink:
                shrunk, sref, sgot = shrink_source(runner, leg, src, d["type"], sdir)
                entry["shrunk"] = shrunk
                entry["shrunk_lines"] = len(shrunk.splitlines())
                if sref is not None:
                    entry["shrunk_ref"] = format_result(sref)
                if sgot is not None:
                    entry["shrunk_got"] = format_result(sgot)
            diffs.append(entry)
    shutil.rmtree(sdir, ignore_errors=True)
    return {
        "seed": seed,
        "kind": pick_effective_kind(seed, kind, True),
        "compile_fail": False,
        "detail": "",
        "diffs": diffs,
        "traps": 1 if ref_res["status"] == "trap" else 0,
    }


def eval_batch(runner, seeds, kind, legs, work_dir, do_shrink):
    if len(seeds) == 1:
        return [eval_single_seed(runner, seeds[0], kind, legs, work_dir, do_shrink)]
    bundles = [gen_bundle(sd, kind, f"p_{i}", allow_traps=False) for i, sd in enumerate(seeds)]
    src = assemble_source(bundles, "native")
    bdir = os.path.join(work_dir, f"b_{seeds[0]}_{len(seeds)}")
    os.makedirs(bdir, exist_ok=True)
    npath = os.path.join(bdir, "p.stv")
    with open(npath, "w", encoding="utf-8") as f:
        f.write(src)
    ref_res = runner.run_leg("x64-debug", npath, bdir, "ref")
    if ref_res["status"] != "ok" or set(ref_res.get("digests", {}).keys()) != set(range(len(seeds))):
        shutil.rmtree(bdir, ignore_errors=True)
        out = []
        for sd in seeds:
            out.append(eval_single_seed(runner, sd, kind, legs, work_dir, do_shrink))
        return out
    expected = [ref_res["digests"][i] for i in range(len(seeds))]
    wpath = None
    suspect_indices = set()
    wasm_stopped_at = None
    need_full_fallback = False
    for leg in legs:
        if LEG_CONFIGS[leg][2] == "wasm":
            if wpath is None:
                wdir = os.path.join(bdir, "w")
                os.makedirs(wdir, exist_ok=True)
                wpath = os.path.join(wdir, "p.stv")
                with open(wpath, "w", encoding="utf-8") as f:
                    f.write(assemble_source(bundles, "wasm", expected=expected))
            leg_res = runner.run_leg(leg, wpath, bdir, "leg")
        else:
            leg_res = runner.run_leg(leg, npath, bdir, "leg")
        d = compare_results(ref_res, leg_res, leg, len(seeds))
        if d is not None:
            if d["index"] is not None:
                suspect_indices.add(d["index"])
                if leg_res["status"] == "trap" and LEG_CONFIGS[leg][2] == "wasm":
                    if wasm_stopped_at is None or d["index"] < wasm_stopped_at:
                        wasm_stopped_at = d["index"]
            else:
                need_full_fallback = True
    shutil.rmtree(bdir, ignore_errors=True)
    if need_full_fallback:
        return [eval_single_seed(runner, sd, kind, legs, work_dir, do_shrink) for sd in seeds]
    if not suspect_indices:
        return [
            {
                "seed": sd,
                "kind": pick_effective_kind(sd, kind, False),
                "compile_fail": False,
                "detail": "",
                "diffs": [],
                "traps": 0,
            }
            for sd in seeds
        ]
    if len(suspect_indices) == 1 and wasm_stopped_at is None:
        bad_i = next(iter(suspect_indices))
        results = []
        for i, sd in enumerate(seeds):
            if i == bad_i:
                results.append(eval_single_seed(runner, sd, kind, legs, work_dir, do_shrink))
            else:
                results.append(
                    {
                        "seed": sd,
                        "kind": pick_effective_kind(sd, kind, False),
                        "compile_fail": False,
                        "detail": "",
                        "diffs": [],
                        "traps": 0,
                    }
                )
        return results
    if wasm_stopped_at is not None and len(suspect_indices) == 1:
        results = []
        for i in range(wasm_stopped_at):
            sd = seeds[i]
            results.append(
                {
                    "seed": sd,
                    "kind": pick_effective_kind(sd, kind, False),
                    "compile_fail": False,
                    "detail": "",
                    "diffs": [],
                    "traps": 0,
                }
            )
        results.append(eval_single_seed(runner, seeds[wasm_stopped_at], kind, legs, work_dir, do_shrink))
        tail = seeds[wasm_stopped_at + 1 :]
        if tail:
            results.extend(eval_batch(runner, tail, kind, legs, work_dir, do_shrink))
        return results
    results = []
    for sd in seeds:
        results.append(eval_single_seed(runner, sd, kind, legs, work_dir, do_shrink))
    return results


def load_plant_faults():
    here = os.path.dirname(os.path.abspath(__file__))
    if here not in sys.path:
        sys.path.insert(0, here)
    import plant_faults
    return plant_faults


def is_compile_diff(diff_type):
    for sfx in ("_vs_build_error", "_vs_opt_error", "_vs_emit_error", "_vs_link_error", "_vs_invalid"):
        if diff_type.endswith(sfx):
            return True
    return False


def compare_opt_results(ref_res, got_res, count):
    rst = ref_res["status"]
    gst = got_res["status"]
    if rst == "ok" and gst == "ok":
        for i in range(count):
            rv = ref_res["digests"].get(i)
            gv = got_res["digests"].get(i)
            if rv != gv:
                return {"type": "value", "index": i, "ref": rv, "leg": gv}
        return None
    if rst == "trap" and gst == "trap":
        if ref_res["kind"] != got_res["kind"]:
            return {"type": "trap_kind", "index": 0 if count == 1 else None, "ref": format_result(ref_res), "leg": format_result(got_res)}
        if ref_res["file"] != got_res["file"] or ref_res["line"] != got_res["line"]:
            return {"type": "trap_site", "index": 0 if count == 1 else None, "ref": format_result(ref_res), "leg": format_result(got_res)}
        return None
    return {"type": f"{rst}_vs_{gst}", "index": 0 if count == 1 else None, "ref": format_result(ref_res), "leg": format_result(got_res)}


def find_opt_diff_indices(ref_res, got_res, count):
    if ref_res["status"] == "ok" and got_res["status"] == "ok":
        return [
            i for i in range(count)
            if ref_res["digests"].get(i) != got_res["digests"].get(i)
        ]
    d = compare_opt_results(ref_res, got_res, count)
    if d is None:
        return []
    if d["index"] is None:
        return None
    return [d["index"]]


def resolve_opt_configs(runner, raw_configs):
    all_valid = set(DEFAULT_OPT_CONFIGS) | {"opt-all-off"} | {f"opt-no-{p}" for p in OPT_PHASE_SWITCHES}
    if raw_configs:
        cfgs = [x.strip() for x in raw_configs.split(",") if x.strip()]
        for c in cfgs:
            if c not in all_valid:
                raise ValueError(f"unknown opt config: {c}")
        if "debug" not in cfgs:
            cfgs = ["debug"] + cfgs
        return cfgs, False
    cfgs = list(DEFAULT_OPT_CONFIGS)
    has_switches = runner.probe_opt_limits()
    if has_switches:
        cfgs.append("opt-all-off")
        for p in OPT_PHASE_SWITCHES:
            cfgs.append(f"opt-no-{p}")
    return cfgs, has_switches


def eval_opt_switch_single(runner, seed, kind, opt_configs, work_dir, plant_fault=None):
    pf = load_plant_faults() if plant_fault else None
    b = gen_bundle(seed, kind, "p_0", allow_traps=True)
    ek = pick_effective_kind(seed, kind, True)
    src = assemble_source([b], "native")
    sdir = os.path.join(work_dir, f"os_{seed}")
    shutil.rmtree(sdir, ignore_errors=True)
    os.makedirs(sdir, exist_ok=True)
    try:
        npath = os.path.join(sdir, "p.stv")
        with open(npath, "w", encoding="utf-8") as f:
            f.write(src)
        ref_res = runner.run_leg("x64-debug", npath, sdir, "debug")
        if ref_res["status"] not in ("ok", "trap") or (ref_res["status"] == "ok" and 0 not in ref_res.get("digests", {})):
            return {
                "seed": seed,
                "kind": ek,
                "compile_fail": True,
                "detail": format_result(ref_res),
                "diffs": [],
                "traps": 0,
            }
        ir_cfgs = [c for c in opt_configs if c != "debug"]
        diffs = []
        if ir_cfgs:
            ir_path, ir_err = runner.dump_release_ir(npath, sdir, "s")
            if ir_err is not None:
                return {
                    "seed": seed,
                    "kind": ek,
                    "compile_fail": True,
                    "detail": format_result(ir_err),
                    "diffs": [],
                    "traps": 1 if ref_res["status"] == "trap" else 0,
                }
            for cfg in ir_cfgs:
                opt_text, opt_err = runner.run_ir_opt(ir_path, cfg)
                if opt_err is not None:
                    got_res = opt_err
                else:
                    if pf is not None and cfg == "opt-full":
                        opt_text, _ = pf.apply_fault(opt_text, plant_fault)
                    got_res = runner.emit_link_run_ir(opt_text, sdir, cfg.replace("-", "_"))
                d = compare_opt_results(ref_res, got_res, 1)
                if d is not None:
                    diffs.append({
                        "seed": seed,
                        "kind": ek,
                        "leg": cfg,
                        "diff_type": d["type"],
                        "ref": format_result(ref_res),
                        "got": format_result(got_res),
                        "detail": d,
                    })
        return {
            "seed": seed,
            "kind": ek,
            "compile_fail": False,
            "detail": "",
            "diffs": diffs,
            "traps": 1 if ref_res["status"] == "trap" else 0,
        }
    finally:
        shutil.rmtree(sdir, ignore_errors=True)


def eval_opt_switch_batch(runner, seeds, kind, opt_configs, work_dir, plant_fault=None):
    if len(seeds) == 1:
        return [eval_opt_switch_single(runner, seeds[0], kind, opt_configs, work_dir, plant_fault=plant_fault)]
    pf = load_plant_faults() if plant_fault else None
    bundles = [gen_bundle(sd, kind, f"p_{i}", allow_traps=False) for i, sd in enumerate(seeds)]
    src = assemble_source(bundles, "native")
    bdir = os.path.join(work_dir, f"ob_{seeds[0]}_{len(seeds)}")
    shutil.rmtree(bdir, ignore_errors=True)
    os.makedirs(bdir, exist_ok=True)
    suspect_indices = set()
    need_full_fallback = False
    try:
        npath = os.path.join(bdir, "p.stv")
        with open(npath, "w", encoding="utf-8") as f:
            f.write(src)
        ref_res = runner.run_leg("x64-debug", npath, bdir, "debug")
        if ref_res["status"] != "ok" or set(ref_res.get("digests", {}).keys()) != set(range(len(seeds))):
            need_full_fallback = True
        else:
            ir_cfgs = [c for c in opt_configs if c != "debug"]
            if ir_cfgs:
                ir_path, ir_err = runner.dump_release_ir(npath, bdir, "b")
                if ir_err is not None:
                    need_full_fallback = True
                else:
                    for cfg in ir_cfgs:
                        opt_text, opt_err = runner.run_ir_opt(ir_path, cfg)
                        if opt_err is not None:
                            got_res = opt_err
                        else:
                            if pf is not None and cfg == "opt-full":
                                opt_text, _ = pf.apply_fault(opt_text, plant_fault)
                            got_res = runner.emit_link_run_ir(opt_text, bdir, cfg.replace("-", "_"))
                        diff_indices = find_opt_diff_indices(ref_res, got_res, len(seeds))
                        if diff_indices is None:
                            need_full_fallback = True
                            break
                        if diff_indices:
                            suspect_indices.update(diff_indices)
    finally:
        shutil.rmtree(bdir, ignore_errors=True)
    if need_full_fallback:
        return [eval_opt_switch_single(runner, sd, kind, opt_configs, work_dir, plant_fault=plant_fault) for sd in seeds]
    if not suspect_indices:
        return [
            {
                "seed": sd,
                "kind": pick_effective_kind(sd, kind, False),
                "compile_fail": False,
                "detail": "",
                "diffs": [],
                "traps": 0,
            }
            for sd in seeds
        ]
    results = []
    for i, sd in enumerate(seeds):
        if i in suspect_indices:
            results.append(eval_opt_switch_single(runner, sd, kind, opt_configs, work_dir, plant_fault=plant_fault))
        else:
            results.append({
                "seed": sd,
                "kind": pick_effective_kind(sd, kind, False),
                "compile_fail": False,
                "detail": "",
                "diffs": [],
                "traps": 0,
            })
    return results


def eval_plant_seed(runner, pf, seed, kind, pending_fids, work_dir):
    b = gen_bundle(seed, kind, "p_0", allow_traps=True)
    ek = pick_effective_kind(seed, kind, True)
    src = assemble_source([b], "native")
    sdir = os.path.join(work_dir, f"pf_{seed}")
    shutil.rmtree(sdir, ignore_errors=True)
    os.makedirs(sdir, exist_ok=True)
    caught = {}
    emit_errs = {}
    try:
        npath = os.path.join(sdir, "p.stv")
        with open(npath, "w", encoding="utf-8") as f:
            f.write(src)
        ref_res = runner.run_leg("x64-debug", npath, sdir, "debug")
        if ref_res["status"] not in ("ok", "trap") or (ref_res["status"] == "ok" and 0 not in ref_res.get("digests", {})):
            return seed, ek, caught, emit_errs
        ir_path, ir_err = runner.dump_release_ir(npath, sdir, "p")
        if ir_err is not None:
            return seed, ek, caught, emit_errs
        opt_text, opt_err = runner.run_ir_opt(ir_path, "opt-full")
        if opt_err is not None:
            return seed, ek, caught, emit_errs
        for fid in pending_fids:
            mut_text, changed = pf.apply_fault(opt_text, fid)
            if not changed:
                continue
            got_res = runner.emit_link_run_ir(mut_text, sdir, f"m_{fid}")
            d = compare_opt_results(ref_res, got_res, 1)
            if d is not None:
                if is_compile_diff(d["type"]):
                    emit_errs[fid] = f"seed={seed} kind={ek} {d['type']} {format_result(got_res)}"
                else:
                    caught[fid] = {
                        "seed": seed,
                        "kind": ek,
                        "diff_type": d["type"],
                        "ref": format_result(ref_res),
                        "got": format_result(got_res),
                    }
        return seed, ek, caught, emit_errs
    finally:
        shutil.rmtree(sdir, ignore_errors=True)


def run_verify_plants(runner, args, work_dir):
    pf = load_plant_faults()
    t0 = time.time()
    all_faults = list(pf.FAULTS)
    caught = {}
    emit_errs = {}
    l1_limit = args.plant_l1
    l2_limit = args.plant_l2
    total_checked = 0
    for level_name, start_off, limit in (("L1", 0, l1_limit), ("L2", l1_limit, l2_limit)):
        pending = [fid for _, fid, _ in all_faults if fid not in caught]
        if not pending or limit <= 0:
            break
        chunk = max(4, args.jobs * 4)
        idx = 0
        while idx < limit and pending:
            end = min(limit, idx + chunk)
            seeds = [args.seed + start_off + k for k in range(idx, end)]
            idx = end
            if args.jobs <= 1 or len(seeds) == 1:
                for sd in seeds:
                    if not pending:
                        break
                    total_checked += 1
                    _, _, c_map, e_map = eval_plant_seed(runner, pf, sd, args.kind, list(pending), work_dir)
                    for fid, msg in e_map.items():
                        emit_errs.setdefault(fid, []).append(msg)
                    for fid, info in c_map.items():
                        if fid not in caught:
                            elapsed = round(time.time() - t0, 3)
                            caught[fid] = {
                                "phase": pf.FAULT_MAP[fid]["phase"],
                                "fault_id": fid,
                                "description": pf.FAULT_MAP[fid]["description"],
                                "level": level_name,
                                "first_seed": info["seed"],
                                "kind": info["kind"],
                                "diff_type": info["diff_type"],
                                "ref": info["ref"],
                                "got": info["got"],
                                "elapsed_s": elapsed,
                            }
                            print(
                                f"CAUGHT [{len(caught)}/{len(all_faults)}] {level_name} {fid} seed={info['seed']} kind={info['kind']} type={info['diff_type']} elapsed={elapsed:.2f}s",
                                flush=True,
                            )
                    pending = [fid for _, fid, _ in all_faults if fid not in caught]
            else:
                with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as ex:
                    futs = [ex.submit(eval_plant_seed, runner, pf, sd, args.kind, list(pending), work_dir) for sd in seeds]
                    for fut in concurrent.futures.as_completed(futs):
                        total_checked += 1
                        _, _, c_map, e_map = fut.result()
                        for fid, msg in e_map.items():
                            emit_errs.setdefault(fid, []).append(msg)
                        for fid, info in c_map.items():
                            if fid not in caught or info["seed"] < caught[fid]["first_seed"]:
                                elapsed = round(time.time() - t0, 3)
                                is_new = fid not in caught
                                caught[fid] = {
                                    "phase": pf.FAULT_MAP[fid]["phase"],
                                    "fault_id": fid,
                                    "description": pf.FAULT_MAP[fid]["description"],
                                    "level": level_name,
                                    "first_seed": info["seed"],
                                    "kind": info["kind"],
                                    "diff_type": info["diff_type"],
                                    "ref": info["ref"],
                                    "got": info["got"],
                                    "elapsed_s": elapsed,
                                }
                                if is_new:
                                    print(
                                        f"CAUGHT [{len(caught)}/{len(all_faults)}] {level_name} {fid} seed={info['seed']} kind={info['kind']} type={info['diff_type']} elapsed={elapsed:.2f}s",
                                        flush=True,
                                    )
                pending = [fid for _, fid, _ in all_faults if fid not in caught]
    elapsed_total = round(time.time() - t0, 3)
    missed = [fid for _, fid, _ in all_faults if fid not in caught]
    for fid in missed:
        print(f"MISSED {fid} emit_errors={len(emit_errs.get(fid, []))}", flush=True)
    rows = []
    for phase, fid, desc in all_faults:
        if fid in caught:
            r = dict(caught[fid])
            r["emit_errors"] = len(emit_errs.get(fid, []))
            rows.append(r)
        else:
            rows.append({
                "phase": phase,
                "fault_id": fid,
                "description": desc,
                "level": "MISSED",
                "first_seed": None,
                "kind": None,
                "diff_type": None,
                "ref": None,
                "got": None,
                "elapsed_s": elapsed_total,
                "emit_errors": len(emit_errs.get(fid, [])),
                "emit_error_samples": emit_errs.get(fid, [])[:3],
            })
    summary = {
        "seed": args.seed,
        "kind": args.kind,
        "l1_limit": l1_limit,
        "l2_limit": l2_limit,
        "checked": total_checked,
        "caught": len(caught),
        "total_faults": len(all_faults),
        "elapsed_s": elapsed_total,
        "results": rows,
    }
    print(
        f"PLANTS_SUMMARY caught={len(caught)}/{len(all_faults)} checked={total_checked} elapsed={elapsed_total:.2f}s",
        flush=True,
    )
    if args.json:
        jpath = os.path.abspath(os.path.expanduser(args.json))
        os.makedirs(os.path.dirname(jpath), exist_ok=True)
        with open(jpath, "w", encoding="utf-8") as f:
            json.dump(summary, f, indent=2, sort_keys=True)
    return 0 if not missed else 1


def main():
    ap = argparse.ArgumentParser(description="Differential random program tester for Stave.")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=1)
    ap.add_argument("--kind", choices=KINDS, default="all")
    ap.add_argument("--legs", type=str, default=",".join(DEFAULT_COMPARE_LEGS))
    ap.add_argument("--shrink", action="store_true")
    ap.add_argument("--batch", type=int, default=1)
    ap.add_argument("--opt-switches", action="store_true")
    ap.add_argument("--opt-configs", type=str, default=None)
    ap.add_argument("--plant", type=str, default=None)
    ap.add_argument("--verify-plants", action="store_true")
    ap.add_argument("--plant-l1", type=int, default=200)
    ap.add_argument("--plant-l2", type=int, default=5000)
    ap.add_argument("--stave", type=str, default=None)
    ap.add_argument("--betool", type=str, default=None)
    ap.add_argument("--sde", type=str, default=None)
    ap.add_argument("--node", type=str, default=None)
    ap.add_argument("--qemu", type=str, default=None)
    ap.add_argument("--work", type=str, default=None)
    ap.add_argument("--json", type=str, default=None)
    ap.add_argument("--max-compile-fail", type=int, default=0)
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--compile-timeout", type=int, default=90)
    ap.add_argument("--run-timeout", type=int, default=30)
    args = ap.parse_args()

    if args.plant:
        pf = load_plant_faults()
        if args.plant not in pf.FAULT_MAP:
            print(f"unknown fault id: {args.plant}", file=sys.stderr)
            return 2

    tmp_ctx = None
    if args.work:
        work_dir = os.path.abspath(os.path.expanduser(args.work))
        os.makedirs(work_dir, exist_ok=True)
    else:
        tmp_ctx = tempfile.TemporaryDirectory(prefix="randprog_")
        work_dir = tmp_ctx.name

    try:
        runner = Runner(args, work_dir)
        if args.verify_plants:
            return run_verify_plants(runner, args, work_dir)

        if args.opt_switches or args.plant:
            if args.opt_switches:
                try:
                    opt_configs, has_switches = resolve_opt_configs(runner, args.opt_configs)
                except ValueError as e:
                    print(str(e), file=sys.stderr)
                    return 2
            else:
                opt_configs, has_switches = ["debug", "opt-full"], False
            eff_batch = max(1, args.batch)
            if args.count <= 1 or args.kind in ("traps", "loop_traps"):
                eff_batch = 1
            seeds = [args.seed + i for i in range(args.count)]
            batches = [seeds[i : i + eff_batch] for i in range(0, len(seeds), eff_batch)]
            t0 = time.time()
            compile_fails = []
            diffs = []
            traps = 0
            checked = 0
            stopped_early = False
            if args.jobs <= 1 or len(batches) == 1:
                for bs in batches:
                    res_list = eval_opt_switch_batch(runner, bs, args.kind, opt_configs, work_dir, plant_fault=args.plant)
                    for res in res_list:
                        checked += 1
                        traps += res["traps"]
                        if res["compile_fail"]:
                            compile_fails.append(res)
                            print(f"COMPILE_FAIL seed={res['seed']} kind={res['kind']} {res['detail']}", flush=True)
                            if args.max_compile_fail > 0 and len(compile_fails) >= args.max_compile_fail:
                                stopped_early = True
                                break
                        for d in res["diffs"]:
                            diffs.append(d)
                            print(
                                f"DIFF seed={d['seed']} kind={d['kind']} leg={d['leg']} type={d['diff_type']} ref={d['ref']} got={d['got']}",
                                flush=True,
                            )
                    if stopped_early:
                        break
            else:
                with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as ex:
                    futs = [
                        ex.submit(eval_opt_switch_batch, runner, bs, args.kind, opt_configs, work_dir, args.plant)
                        for bs in batches
                    ]
                    for fut in concurrent.futures.as_completed(futs):
                        res_list = fut.result()
                        for res in res_list:
                            checked += 1
                            traps += res["traps"]
                            if res["compile_fail"]:
                                compile_fails.append(res)
                                print(f"COMPILE_FAIL seed={res['seed']} kind={res['kind']} {res['detail']}", flush=True)
                                if args.max_compile_fail > 0 and len(compile_fails) >= args.max_compile_fail:
                                    stopped_early = True
                            for d in res["diffs"]:
                                diffs.append(d)
                                print(
                                    f"DIFF seed={d['seed']} kind={d['kind']} leg={d['leg']} type={d['diff_type']} ref={d['ref']} got={d['got']}",
                                    flush=True,
                                )
                        if stopped_early:
                            for pending in futs:
                                pending.cancel()
                            break
            diffs.sort(key=lambda d: (d["seed"], d["leg"]))
            compile_fails.sort(key=lambda c: c["seed"])
            elapsed = time.time() - t0
            summary = {
                "seed": args.seed,
                "count": args.count,
                "checked": checked,
                "kind": args.kind,
                "batch": eff_batch,
                "opt_switches": True,
                "opt_configs": opt_configs,
                "opt_limits_probed": has_switches,
                "plant": args.plant,
                "traps": traps,
                "compile_fails": len(compile_fails),
                "diffs": len(diffs),
                "elapsed_s": round(elapsed, 3),
                "stopped_early": stopped_early,
                "diff_items": diffs,
                "compile_fail_items": compile_fails,
            }
            print(
                f"OPT_SUMMARY checked={checked} traps={traps} compile_fails={len(compile_fails)} diffs={len(diffs)} elapsed={elapsed:.2f}s configs={','.join(opt_configs)} limits_probed={int(has_switches)}",
                flush=True,
            )
            if args.json:
                jpath = os.path.abspath(os.path.expanduser(args.json))
                os.makedirs(os.path.dirname(jpath), exist_ok=True)
                with open(jpath, "w", encoding="utf-8") as f:
                    json.dump(summary, f, indent=2, sort_keys=True)
            return 1 if (compile_fails or diffs) else 0

        req_legs = [x.strip() for x in args.legs.split(",") if x.strip()]
        for lg in req_legs:
            if lg not in LEG_CONFIGS:
                print(f"unknown leg: {lg}", file=sys.stderr)
                return 2
        legs = [lg for lg in req_legs if lg != "x64-debug"]
        if not legs:
            print("no comparison legs requested (x64-debug is the reference)", file=sys.stderr)
            return 2

        eff_batch = max(1, args.batch)
        if args.count <= 1 or args.kind in ("traps", "loop_traps"):
            eff_batch = 1

        seeds = [args.seed + i for i in range(args.count)]
        batches = [seeds[i : i + eff_batch] for i in range(0, len(seeds), eff_batch)]
        t0 = time.time()
        compile_fails = []
        diffs = []
        traps = 0
        checked = 0
        stopped_early = False

        if args.jobs <= 1 or len(batches) == 1:
            for bs in batches:
                res_list = eval_batch(runner, bs, args.kind, legs, work_dir, args.shrink)
                for res in res_list:
                    checked += 1
                    traps += res["traps"]
                    if res["compile_fail"]:
                        compile_fails.append(res)
                        print(f"COMPILE_FAIL seed={res['seed']} kind={res['kind']} {res['detail']}", flush=True)
                        if args.max_compile_fail > 0 and len(compile_fails) >= args.max_compile_fail:
                            stopped_early = True
                            break
                    for d in res["diffs"]:
                        diffs.append(d)
                        print(
                            f"DIFF seed={d['seed']} kind={d['kind']} leg={d['leg']} type={d['diff_type']} ref={d['ref']} got={d['got']}",
                            flush=True,
                        )
                        if "shrunk" in d:
                            print(f"SHRUNK ({d['shrunk_lines']} lines) ref={d.get('shrunk_ref')} got={d.get('shrunk_got')}:", flush=True)
                            print(d["shrunk"], flush=True)
                if stopped_early:
                    break
        else:
            with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as ex:
                futs = [ex.submit(eval_batch, runner, bs, args.kind, legs, work_dir, args.shrink) for bs in batches]
                for fut in concurrent.futures.as_completed(futs):
                    res_list = fut.result()
                    for res in res_list:
                        checked += 1
                        traps += res["traps"]
                        if res["compile_fail"]:
                            compile_fails.append(res)
                            print(f"COMPILE_FAIL seed={res['seed']} kind={res['kind']} {res['detail']}", flush=True)
                            if args.max_compile_fail > 0 and len(compile_fails) >= args.max_compile_fail:
                                stopped_early = True
                        for d in res["diffs"]:
                            diffs.append(d)
                            print(
                                f"DIFF seed={d['seed']} kind={d['kind']} leg={d['leg']} type={d['diff_type']} ref={d['ref']} got={d['got']}",
                                flush=True,
                            )
                            if "shrunk" in d:
                                print(f"SHRUNK ({d['shrunk_lines']} lines) ref={d.get('shrunk_ref')} got={d.get('shrunk_got')}:", flush=True)
                                print(d["shrunk"], flush=True)
                    if stopped_early:
                        for pending in futs:
                            pending.cancel()
                        break

        diffs.sort(key=lambda d: (d["seed"], d["leg"]))
        compile_fails.sort(key=lambda c: c["seed"])
        elapsed = time.time() - t0
        summary = {
            "seed": args.seed,
            "count": args.count,
            "checked": checked,
            "kind": args.kind,
            "batch": eff_batch,
            "legs": legs,
            "traps": traps,
            "compile_fails": len(compile_fails),
            "diffs": len(diffs),
            "elapsed_s": round(elapsed, 3),
            "stopped_early": stopped_early,
            "diff_items": diffs,
            "compile_fail_items": compile_fails,
        }
        print(
            f"SUMMARY checked={checked} traps={traps} compile_fails={len(compile_fails)} diffs={len(diffs)} elapsed={elapsed:.2f}s legs={','.join(legs)}",
            flush=True,
        )
        if args.json:
            jpath = os.path.abspath(os.path.expanduser(args.json))
            os.makedirs(os.path.dirname(jpath), exist_ok=True)
            with open(jpath, "w", encoding="utf-8") as f:
                json.dump(summary, f, indent=2, sort_keys=True)
        return 1 if (compile_fails or diffs) else 0
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


if __name__ == "__main__":
    sys.exit(main())
