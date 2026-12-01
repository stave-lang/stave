//! Golden cases of the packed-vector x86-64 encoder (`enc/simd.rs`, `enc/simd_ops.rs`) for the
//! stage1 port (`stage1/x64`), which reads the same file, encodes each case, and compares
//! (`tools/ci-step/be-gate/x64vex.sh`). Ignored: the gate runs it.
//!
//! `STAVE_X64VEX_GOLD`: the output file, in the format of `enc_gold.rs`, whose interpreter runs
//! the scalar steps. Added steps: the encoder's method names. Added operands: `y0`..`y15`; table
//! operations by their lower-case variant names (`addps`, `fmadd231pd`); vector lengths `128`
//! and `256`; prefetch hints `nta t0 t1 t2`; a gather's base (`-` when absent), index register,
//! scale, and displacement as separate operands.

#[path = "enc_gold.rs"]
mod scalar;

use std::collections::HashSet;
use std::fmt::{Debug, Write as _};

use scalar::{MEMS_SMALL, REGS, Run, gpr, int, mems_full, size, xmm};
use stave_codegen_x64::enc::{
    Asm, EncError, PExtr, PInsr, Prefetch, Scale, VBin, VBinI, VBlendV, VCvtN, VExtract, VGather, VLen,
    VMaskStore, VMovMsk, VReg, VRm, VShiftI, VStore, VUn, VUnI, Ymm,
};

// ---- the step interpreter ----

fn ymm(t: &str) -> Ymm {
    Ymm::new(t.strip_prefix('y').and_then(|n| n.parse().ok()).unwrap_or_else(|| panic!("ymm {t}"))).unwrap()
}

fn vreg(t: &str) -> VReg {
    if t.starts_with('y') { VReg::Y(ymm(t)) } else { VReg::X(xmm(t)) }
}

fn name<T: Debug>(o: T) -> String {
    format!("{o:?}").to_lowercase()
}

fn op<T: Copy + Debug>(all: &[T], t: &str) -> T {
    *all.iter().find(|o| name(**o) == t).unwrap_or_else(|| panic!("operation {t}"))
}

const PREFETCH: [Prefetch; 4] = [Prefetch::Nta, Prefetch::T0, Prefetch::T1, Prefetch::T2];

fn scale(t: &str) -> Scale {
    match t {
        "1" => Scale::S1,
        "2" => Scale::S2,
        "4" => Scale::S4,
        "8" => Scale::S8,
        _ => panic!("scale {t}"),
    }
}

fn vlen(t: &str) -> VLen {
    match t {
        "128" => VLen::X128,
        "256" => VLen::X256,
        _ => panic!("length {t}"),
    }
}

/// The packed-vector steps; `None` for any other word.
fn vex_step(st: &Run, a: &mut Asm, t: &[&str]) -> Option<Result<(), EncError>> {
    let x = |i: usize| xmm(t[i]);
    let y = |i: usize| ymm(t[i]);
    let r = |i: usize| gpr(t[i]);
    let s = |i: usize| size(t[i]);
    let mem = |i: usize| st.mem(t[i]);
    let rm = |i: usize| st.rm(t[i]);
    let xrm = |i: usize| st.xrm(t[i]);
    let v = |i: usize| if t[i].contains(':') { VRm::M(st.mem(t[i])) } else { VRm::R(vreg(t[i])) };
    let imm = |i: usize| int::<u8>(t[i]);
    // a generic encoder's register type: that of its first register operand
    let wide = |i: usize| t[i].starts_with('y');
    Some(match t[0] {
        "sse_bin" => a.sse_bin(op(VBin::ALL, t[1]), x(2), xrm(3)),
        "sse_un" => a.sse_un(op(VUn::ALL, t[1]), x(2), xrm(3)),
        "sse_bin_i" => a.sse_bin_i(op(VBinI::ALL, t[1]), x(2), xrm(3), imm(4)),
        "sse_un_i" => a.sse_un_i(op(VUnI::ALL, t[1]), x(2), xrm(3), imm(4)),
        "sse_store" => a.sse_store(op(VStore::ALL, t[1]), mem(2), x(3)),
        "sse_cvt_n" => a.sse_cvt_n(op(VCvtN::ALL, t[1]), x(2), xrm(3)),
        "sse_movmsk" => {
            a.sse_movmsk(op(VMovMsk::ALL, t[1]), r(2), x(3));
            Ok(())
        }
        "sse_blendv" => a.sse_blendv(op(VBlendV::ALL, t[1]), x(2), xrm(3)),
        "sse_shift_i" => {
            a.sse_shift_i(op(VShiftI::ALL, t[1]), x(2), imm(3));
            Ok(())
        }
        "sse_movd_x" => a.sse_movd_x(s(1), x(2), rm(3)),
        "sse_movd_r" => a.sse_movd_r(s(1), rm(2), x(3)),
        "sse_pextr" => a.sse_pextr(op(PExtr::ALL, t[1]), rm(2), x(3), imm(4)),
        "sse_pinsr" => a.sse_pinsr(op(PInsr::ALL, t[1]), x(2), rm(3), imm(4)),
        "prefetch" => a.prefetch(op(&PREFETCH, t[1]), mem(2)),
        "movnti" => a.movnti(s(1), mem(2), r(3)),
        "sfence" => {
            a.sfence();
            Ok(())
        }
        "popcnt" => a.popcnt(s(1), r(2), rm(3)),
        "vex_bin" => {
            let o = op(VBin::ALL, t[1]);
            if wide(2) { a.vex_bin(o, y(2), y(3), v(4)) } else { a.vex_bin(o, x(2), x(3), v(4)) }
        }
        "vex_un" => {
            let o = op(VUn::ALL, t[1]);
            if wide(2) { a.vex_un(o, y(2), v(3)) } else { a.vex_un(o, x(2), v(3)) }
        }
        "vex_bin_i" => {
            let o = op(VBinI::ALL, t[1]);
            if wide(2) {
                a.vex_bin_i(o, y(2), y(3), v(4), imm(5))
            } else {
                a.vex_bin_i(o, x(2), x(3), v(4), imm(5))
            }
        }
        "vex_un_i" => {
            let o = op(VUnI::ALL, t[1]);
            if wide(2) { a.vex_un_i(o, y(2), v(3), imm(4)) } else { a.vex_un_i(o, x(2), v(3), imm(4)) }
        }
        "vex_store" => {
            let o = op(VStore::ALL, t[1]);
            if wide(3) { a.vex_store(o, mem(2), y(3)) } else { a.vex_store(o, mem(2), x(3)) }
        }
        "vex_cvt_n" => a.vex_cvt_n(op(VCvtN::ALL, t[1]), x(2), v(3), vlen(t[4])),
        "vex_movmsk" => {
            let o = op(VMovMsk::ALL, t[1]);
            if wide(3) {
                a.vex_movmsk(o, r(2), y(3))
            } else {
                a.vex_movmsk(o, r(2), x(3))
            }
            Ok(())
        }
        "vex_blendv" => {
            let o = op(VBlendV::ALL, t[1]);
            if wide(2) {
                a.vex_blendv(o, y(2), y(3), v(4), y(5))
            } else {
                a.vex_blendv(o, x(2), x(3), v(4), x(5))
            }
        }
        "vex_shift_i" => {
            let o = op(VShiftI::ALL, t[1]);
            if wide(2) { a.vex_shift_i(o, y(2), y(3), imm(4)) } else { a.vex_shift_i(o, x(2), x(3), imm(4)) }
        }
        "vex_movd_x" => a.vex_movd_x(s(1), x(2), rm(3)),
        "vex_movd_r" => a.vex_movd_r(s(1), rm(2), x(3)),
        "vex_extract" => {
            let o = op(VExtract::ALL, t[1]);
            if wide(3) {
                a.vex_extract(o, xrm(2), y(3), imm(4))
            } else {
                a.vex_extract(o, xrm(2), x(3), imm(4))
            }
        }
        "vex_maskstore" => {
            let o = op(VMaskStore::ALL, t[1]);
            if wide(3) {
                a.vex_maskstore(o, mem(2), y(3), y(4))
            } else {
                a.vex_maskstore(o, mem(2), x(3), x(4))
            }
        }
        "vex_pextr" => a.vex_pextr(op(PExtr::ALL, t[1]), rm(2), x(3), imm(4)),
        "vex_pinsr" => a.vex_pinsr(op(PInsr::ALL, t[1]), x(2), x(3), rm(4), imm(5)),
        "vex_gather" => {
            let base = (t[3] != "-").then(|| gpr(t[3]));
            a.vex_gather(
                op(VGather::ALL, t[1]),
                vreg(t[2]),
                base,
                vreg(t[4]),
                scale(t[5]),
                int(t[6]),
                vreg(t[7]),
            )
        }
        "vzeroupper" => {
            a.vzeroupper();
            Ok(())
        }
        "vzeroall" => {
            a.vzeroall();
            Ok(())
        }
        "pext" => a.pext(s(1), r(2), r(3), rm(4)),
        "pdep" => a.pdep(s(1), r(2), r(3), rm(4)),
        "bzhi" => a.bzhi(s(1), r(2), rm(3), r(4)),
        _ => return None,
    })
}

// ---- the case list ----

/// Register pairs and triples that set and clear each of VEX.R, VEX.vvvv's high bit, and VEX.B.
const PAIRS: [(u8, u8); 4] = [(0, 1), (9, 2), (3, 12), (15, 8)];
const TRIPLES: [(u8, u8, u8); 6] = [(0, 1, 2), (8, 1, 2), (0, 9, 2), (0, 1, 10), (15, 14, 13), (7, 15, 8)];
/// Immediates at the compare-predicate edges (below 8 legacy, below 32 VEX) and the byte edges.
const IMM8: [u8; 6] = [0, 7, 8, 31, 32, 255];
/// Register widths: `x` (xmm) and `y` (ymm).
const WIDTHS: [char; 2] = ['x', 'y'];
const SIZES: [&str; 4] = ["b", "w", "d", "q"];
/// Memory operands that fault: an `rsp` index, a label of another buffer.
const BAD_MEMS: [&str; 2] = ["m:rax:rsp:1:0", "rl:9:0"];

fn other(w: char) -> char {
    if w == 'x' { 'y' } else { 'x' }
}

struct Cases {
    lines: Vec<String>,
}

impl Cases {
    /// Adds one case; a single instruction with a RIP-relative label operand gets two labels
    /// around it, `L0` bound before it and `L1` after it.
    fn add(&mut self, steps: String) {
        let steps = if steps.contains("rl:") && !steps.starts_with("labels") {
            format!("labels 2 ; bind L0 ; {steps} ; nops 2 ; bind L1")
        } else {
            steps
        };
        self.lines.push(steps);
    }

    /// `head` with each of `MEMS_SMALL` in place of `M`, for every replacement of `R` in `regs`.
    fn mems<R: AsRef<str>>(&mut self, head: &str, regs: &[R]) {
        for m in MEMS_SMALL {
            for r in regs {
                self.add(head.replace('M', m).replace('R', r.as_ref()));
            }
        }
    }

    /// `head` with each of `mems` in place of `M`, `R` alternating over `regs`.
    fn mems_alt<R: AsRef<str>>(&mut self, head: &str, regs: &[R], mems: &[String]) {
        for (k, m) in mems.iter().enumerate() {
            self.add(head.replace('M', m).replace('R', regs[k % regs.len()].as_ref()));
        }
    }
}

fn table_ops(c: &mut Cases, mf: &[String]) {
    for &o in VBin::ALL {
        let n = name(o);
        for (d, s) in PAIRS {
            c.add(format!("sse_bin {n} x{d} x{s}"));
        }
        c.mems(&format!("sse_bin {n} R M"), &["x2", "x10"]);
        for w in WIDTHS {
            for (d, a, b) in TRIPLES {
                c.add(format!("vex_bin {n} {w}{d} {w}{a} {w}{b}"));
            }
            c.add(format!("vex_bin {n} {w}1 {w}2 {}3", other(w)));
            c.mems(&format!("vex_bin {n} {w}1 R M"), &[&format!("{w}2"), &format!("{w}11")]);
        }
    }
    for &o in VUn::ALL {
        let n = name(o);
        for (d, s) in PAIRS {
            c.add(format!("sse_un {n} x{d} x{s}"));
        }
        c.mems(&format!("sse_un {n} R M"), &["x2", "x10"]);
        for w in WIDTHS {
            for (d, s) in PAIRS {
                c.add(format!("vex_un {n} {w}{d} x{s}"));
                c.add(format!("vex_un {n} {w}{d} y{s}"));
            }
            c.mems(&format!("vex_un {n} R M"), &[&format!("{w}1"), &format!("{w}9")]);
        }
    }
    for &o in VBinI::ALL {
        let n = name(o);
        for (d, s) in PAIRS {
            c.add(format!("sse_bin_i {n} x{d} x{s} 5"));
        }
        for i in IMM8 {
            c.add(format!("sse_bin_i {n} x3 x12 {i}"));
        }
        c.mems(&format!("sse_bin_i {n} x2 M R"), &["1", "200"]);
        for w in WIDTHS {
            for (d, a, b) in TRIPLES {
                c.add(format!("vex_bin_i {n} {w}{d} {w}{a} {w}{b} 5"));
            }
            for i in IMM8 {
                c.add(format!("vex_bin_i {n} {w}1 {w}2 {w}3 {i}"));
            }
            c.add(format!("vex_bin_i {n} {w}1 {w}2 {}3 0", other(w)));
            c.mems(&format!("vex_bin_i {n} {w}9 {w}2 M R"), &["1", "31"]);
        }
    }
    for &o in VUnI::ALL {
        let n = name(o);
        for (d, s) in PAIRS {
            c.add(format!("sse_un_i {n} x{d} x{s} 3"));
        }
        for i in [0, 1, 255] {
            c.add(format!("sse_un_i {n} x5 x6 {i}"));
        }
        c.mems(&format!("sse_un_i {n} x11 M R"), &["0", "17"]);
        for w in WIDTHS {
            for (d, s) in PAIRS {
                c.add(format!("vex_un_i {n} {w}{d} x{s} 3"));
                c.add(format!("vex_un_i {n} {w}{d} y{s} 3"));
            }
            for i in [0, 1, 255] {
                c.add(format!("vex_un_i {n} {w}5 {w}6 {i}"));
            }
            c.mems(&format!("vex_un_i {n} {w}12 M R"), &["0", "17"]);
        }
    }
    for &o in VStore::ALL {
        let n = name(o);
        c.mems(&format!("sse_store {n} M R"), &["x0", "x9", "x15"]);
        c.mems_alt(&format!("sse_store {n} M R"), &["x2", "x10"], mf);
        for w in WIDTHS {
            c.mems(&format!("vex_store {n} M R"), &[&format!("{w}0"), &format!("{w}9"), &format!("{w}15")]);
        }
    }
    for &o in VCvtN::ALL {
        let n = name(o);
        for (d, s) in PAIRS {
            c.add(format!("sse_cvt_n {n} x{d} x{s}"));
        }
        c.mems(&format!("sse_cvt_n {n} R M"), &["x4", "x13"]);
        for len in ["128", "256"] {
            for (d, s) in [(0, 1), (9, 12), (3, 8)] {
                c.add(format!("vex_cvt_n {n} x{d} x{s} {len}"));
                c.add(format!("vex_cvt_n {n} x{d} y{s} {len}"));
            }
            c.mems(&format!("vex_cvt_n {n} R M {len}"), &["x4", "x13"]);
        }
    }
    for &o in VMovMsk::ALL {
        let n = name(o);
        for g in REGS {
            for v in [0, 9, 15] {
                c.add(format!("sse_movmsk {n} {g} x{v}"));
                for w in WIDTHS {
                    c.add(format!("vex_movmsk {n} {g} {w}{v}"));
                }
            }
        }
    }
    for &o in VBlendV::ALL {
        let n = name(o);
        for (d, s) in PAIRS {
            c.add(format!("sse_blendv {n} x{d} x{s}"));
        }
        c.mems(&format!("sse_blendv {n} R M"), &["x1", "x8"]);
        for w in WIDTHS {
            for (d, a, b, k) in [(1, 2, 3, 0), (8, 2, 3, 15), (1, 9, 3, 8), (1, 2, 11, 4), (15, 14, 13, 12)] {
                c.add(format!("vex_blendv {n} {w}{d} {w}{a} {w}{b} {w}{k}"));
            }
            c.add(format!("vex_blendv {n} {w}1 {w}2 {}3 {w}4", other(w)));
            c.mems(&format!("vex_blendv {n} {w}9 {w}2 M R"), &[&format!("{w}0"), &format!("{w}15")]);
            for k in 0..16 {
                c.add(format!("vex_blendv {n} {w}1 {w}2 {w}3 {w}{k}"));
            }
        }
    }
    for &o in VExtract::ALL {
        let n = name(o);
        for w in WIDTHS {
            for (d, s) in [(0, 1), (9, 12), (3, 8), (15, 15)] {
                c.add(format!("vex_extract {n} x{d} {w}{s} 1"));
            }
            for i in [0, 1, 255] {
                c.add(format!("vex_extract {n} x2 {w}3 {i}"));
            }
            c.mems(&format!("vex_extract {n} M R 1"), &[&format!("{w}1"), &format!("{w}12")]);
        }
    }
    for &o in VMaskStore::ALL {
        let n = name(o);
        for w in WIDTHS {
            for (k, s) in [(1, 2), (9, 2), (1, 10), (15, 14)] {
                c.mems(&format!("vex_maskstore {n} M R"), &[&format!("{w}{k} {w}{s}")]);
            }
        }
    }
    for &o in VShiftI::ALL {
        let n = name(o);
        for d in 0..16 {
            for i in [0, 1, 255] {
                c.add(format!("sse_shift_i {n} x{d} {i}"));
            }
        }
        for w in WIDTHS {
            for k in 0..16 {
                c.add(format!("vex_shift_i {n} {w}{k} {w}1 7"));
                c.add(format!("vex_shift_i {n} {w}2 {w}{k} 7"));
            }
            for i in [0, 1, 255] {
                c.add(format!("vex_shift_i {n} {w}9 {w}12 {i}"));
            }
        }
    }
}

fn lane_ops(c: &mut Cases, mf: &[String]) {
    for s in SIZES {
        for g in REGS {
            for v in [0, 9] {
                for form in ["sse", "vex"] {
                    c.add(format!("{form}_movd_x {s} x{v} {g}"));
                    c.add(format!("{form}_movd_r {s} {g} x{v}"));
                }
            }
        }
        for form in ["sse", "vex"] {
            c.mems(&format!("{form}_movd_x {s} R M"), &["x1", "x12"]);
            c.mems(&format!("{form}_movd_r {s} M R"), &["x1", "x12"]);
        }
    }
    for form in ["sse", "vex"] {
        c.mems_alt(&format!("{form}_movd_x q R M"), &["x3", "x11"], mf);
        c.mems_alt(&format!("{form}_movd_r d M R"), &["x3", "x11"], mf);
    }
    for &o in PExtr::ALL {
        let n = name(o);
        for form in ["sse", "vex"] {
            for g in REGS {
                for v in [0, 9] {
                    c.add(format!("{form}_pextr {n} {g} x{v} 1"));
                }
            }
            for v in 0..16 {
                c.add(format!("{form}_pextr {n} rcx x{v} 2"));
            }
            for i in [0, 255] {
                c.add(format!("{form}_pextr {n} rax x1 {i}"));
            }
            c.mems(&format!("{form}_pextr {n} M R 3"), &["x3", "x12"]);
        }
    }
    for &o in PInsr::ALL {
        let n = name(o);
        for g in REGS {
            for v in [0, 9] {
                c.add(format!("sse_pinsr {n} x{v} {g} 1"));
                c.add(format!("vex_pinsr {n} x{v} x{} {g} 1", 15 - v));
            }
        }
        for v in 0..16 {
            c.add(format!("sse_pinsr {n} x{v} rdx 2"));
            c.add(format!("vex_pinsr {n} x{v} x3 rdx 2"));
            c.add(format!("vex_pinsr {n} x3 x{v} rdx 2"));
        }
        for i in [0, 255] {
            c.add(format!("sse_pinsr {n} x1 rax {i}"));
            c.add(format!("vex_pinsr {n} x1 x2 rax {i}"));
        }
        c.mems(&format!("sse_pinsr {n} R M 3"), &["x3", "x12"]);
        c.mems(&format!("vex_pinsr {n} R M 3"), &["x3 x4", "x12 x13"]);
    }
    for form in ["sse", "vex"] {
        c.mems_alt(&format!("{form}_pextr pextrd M R 7"), &["x5", "x14"], mf);
    }
    c.mems_alt("sse_pinsr pinsrb R M 7", &["x5", "x14"], mf);
    c.mems_alt("vex_pinsr pinsrq R M 7", &["x5 x6", "x14 x7"], mf);
}

fn gathers(c: &mut Cases) {
    let bases: [(&str, i32); 8] = [
        ("rax", 0),
        ("rsp", 16),
        ("r13", 0),
        ("r12", -32),
        ("rbx", 4096),
        ("r9", 127),
        ("-", 256),
        ("rbp", 0),
    ];
    for &o in VGather::ALL {
        let n = name(o);
        // every width combination; the encoder decides which exist
        for dw in WIDTHS {
            for iw in WIDTHS {
                for kw in WIDTHS {
                    c.add(format!("vex_gather {n} {dw}1 rax {iw}2 4 0 {kw}3"));
                }
            }
        }
        for (dw, iw, kw) in [('x', 'x', 'x'), ('y', 'y', 'y'), ('y', 'x', 'y'), ('x', 'y', 'x')] {
            for (d, i, k) in [(1, 2, 3), (8, 9, 10), (15, 7, 0), (4, 12, 5)] {
                for sc in ["1", "2", "4", "8"] {
                    for (b, disp) in bases {
                        c.add(format!("vex_gather {n} {dw}{d} {b} {iw}{i} {sc} {disp} {kw}{k}"));
                    }
                }
            }
        }
        // repeated registers, alone and with a width fault
        for (d, i, k) in [(1, 1, 3), (1, 2, 1), (1, 2, 2), (5, 5, 5)] {
            c.add(format!("vex_gather {n} x{d} rax x{i} 4 0 x{k}"));
            c.add(format!("vex_gather {n} y{d} rax x{i} 4 0 x{k}"));
        }
    }
    // every index, destination, and mask register; every base; displacement edges
    for o in [VGather::Gatherdps, VGather::Pgatherqq] {
        let n = name(o);
        for w in WIDTHS {
            for r in 0..16u8 {
                let (a, b) = ((r + 1) % 16, (r + 2) % 16);
                c.add(format!("vex_gather {n} {w}{a} rdx {w}{r} 8 8 {w}{b}"));
                c.add(format!("vex_gather {n} {w}{r} rdx {w}{a} 8 8 {w}{b}"));
                c.add(format!("vex_gather {n} {w}{a} rdx {w}{b} 8 8 {w}{r}"));
            }
            for b in REGS.iter().chain(["-"].iter()) {
                c.add(format!("vex_gather {n} {w}1 {b} {w}2 2 0 {w}3"));
                c.add(format!("vex_gather {n} {w}1 {b} {w}10 2 0 {w}3"));
            }
            for b in ["rax", "rsp", "rbp", "r12", "r13", "r15", "-"] {
                for disp in [1, -1, 127, -128, 128, -129, i32::MAX, i32::MIN] {
                    c.add(format!("vex_gather {n} {w}1 {b} {w}2 1 {disp} {w}3"));
                }
            }
        }
    }
}

fn misc_ops(c: &mut Cases, mf: &[String]) {
    for h in PREFETCH {
        let n = name(h);
        c.mems_alt(&format!("prefetch {n} M"), &[""], mf);
    }
    for s in SIZES {
        c.mems(&format!("movnti {s} M R"), &["rax", "rsp", "r8", "r15"]);
        for g in REGS {
            c.add(format!("movnti {s} m:rax:-:1:0 {g}"));
        }
    }
    c.mems_alt("movnti q M R", &["rcx", "r10"], mf);
    for w in ["sfence", "vzeroupper", "vzeroall", "vzeroupper ; vzeroall ; sfence"] {
        c.add(w.into());
    }
    for s in SIZES {
        for g in REGS {
            c.add(format!("popcnt {s} {g} rcx"));
            c.add(format!("popcnt {s} rdx {g}"));
            c.add(format!("popcnt {s} r9 {g}"));
        }
        c.mems(&format!("popcnt {s} R M"), &["rax", "r10"]);
        for form in ["pext", "pdep"] {
            for g in REGS {
                c.add(format!("{form} {s} {g} rcx rdx"));
                c.add(format!("{form} {s} rcx {g} rdx"));
                c.add(format!("{form} {s} rcx rdx {g}"));
            }
            c.mems(&format!("{form} {s} R r12 M"), &["rax", "r9"]);
        }
        for g in REGS {
            c.add(format!("bzhi {s} {g} rcx rdx"));
            c.add(format!("bzhi {s} rcx {g} rdx"));
            c.add(format!("bzhi {s} rcx rdx {g}"));
        }
        c.mems(&format!("bzhi {s} R M r12"), &["rax", "r9"]);
    }
    for s in ["w", "q"] {
        c.mems_alt(&format!("popcnt {s} R M"), &["rbx", "r11"], mf);
    }
    c.mems_alt("pext d R rsi M", &["rbx", "r11"], mf);
    c.mems_alt("bzhi q R M r14", &["rbx", "r11"], mf);
}

/// Every register in every slot of the VEX prefix, for map 0F (where the 2-byte prefix may
/// apply), and every memory operand for the forms whose prefix, opcode, or trailing immediate
/// differ.
fn prefix_and_memory(c: &mut Cases, mf: &[String]) {
    for w in WIDTHS {
        for d in 0..16 {
            for a in 0..16 {
                for b in 0..16 {
                    c.add(format!("vex_bin addps {w}{d} {w}{a} {w}{b}"));
                }
            }
        }
        for o in ["addpd", "haddps", "pshufb", "fmadd231pd", "psllvq", "permd", "pmaskmovq"] {
            for k in 0..16 {
                c.add(format!("vex_bin {o} {w}{k} {w}1 {w}2"));
                c.add(format!("vex_bin {o} {w}3 {w}{k} {w}2"));
                c.add(format!("vex_bin {o} {w}3 {w}1 {w}{k}"));
            }
        }
        c.mems_alt("vex_bin addps R M", &[&format!("{w}1 {w}2"), &format!("{w}9 {w}11")], mf);
        c.mems_alt("vex_bin fmadd231ps R M", &[&format!("{w}1 {w}2"), &format!("{w}9 {w}11")], mf);
        c.mems_alt("vex_bin_i blendps R M 9", &[&format!("{w}1 {w}2"), &format!("{w}9 {w}11")], mf);
        c.mems_alt("vex_un movups R M", &[&format!("{w}4"), &format!("{w}12")], mf);
        c.mems_alt("vex_store movdqu M R", &[&format!("{w}4"), &format!("{w}12")], mf);
    }
    for o in ["addps", "pmulld", "pminsb"] {
        c.mems_alt(&format!("sse_bin {o} R M"), &["x2", "x10"], mf);
    }
    c.mems_alt("sse_un pmovsxbw R M", &["x2", "x10"], mf);
    c.mems_alt("sse_bin_i blendps R M 9", &["x2", "x10"], mf);
    c.mems_alt("sse_un_i pshufd R M 200", &["x2", "x10"], mf);
    c.mems_alt("vex_maskstore maskmovps M R", &["x1 x2", "y9 y11"], mf);
    // the scalar `vexs` mode leaves the packed legacy forms legacy
    c.add("vexs ; sse_bin addps x1 x2 ; sse_un movups x3 m:rax:-:1:0 ; sse add f64 x4 x5".into());
}

/// Steps with two faults (the first check wins), and sequences that mix forms and features.
fn faults_and_sequences(c: &mut Cases) {
    for m in BAD_MEMS {
        for st in [
            "sse_bin psllvd x1 M",
            "sse_bin movhlps x1 M",
            "sse_un broadcastss x1 M",
            "sse_bin_i cmpps x1 M 8",
            "sse_bin_i pblendd x1 M 0",
            "sse_store movq M x1",
            "sse_movd_x w x1 M",
            "sse_movd_r b M x1",
            "vex_bin fmadd132ss y1 y2 M",
            "vex_bin permd x1 x2 M",
            "vex_bin movhlps x1 x2 M",
            "vex_un broadcastsd x1 M",
            "vex_bin_i cmpps y1 y2 M 32",
            "vex_bin_i insertps y1 y2 M 0",
            "vex_un_i permq x1 M 0",
            "vex_store movq M y1",
            "vex_extract extractf128 M x1 0",
            "vex_movd_x b x1 M",
            "vex_movd_r w M x1",
            "movnti w M rax",
            "popcnt b rax M",
            "pext w rax rbx M",
            "bzhi b rax M rbx",
        ] {
            c.add(st.replace('M', m));
        }
    }
    // a compare predicate out of range and a register of the wrong width: the predicate wins
    c.add("vex_bin_i cmpps y1 y2 x3 32".into());
    c.add("vex_bin_i cmppd x1 x2 y3 255".into());
    c.add("vex_cvt_n cvtpd2ps x1 y2 128".into());
    c.add("vex_cvt_n cvtpd2ps x1 x2 256".into());
    c.add("vex_gather gatherdps y1 rax y1 4 0 x3".into());
    c.add("vex_gather gatherqps y1 rax y1 4 0 x3".into());
    c.add("vex_gather gatherdpd x1 rax y2 4 0 x2".into());
    c.add("vex_maskstore maskmovps m:rax:rsp:1:0 x1 x2".into());
    // forms of one op, features of several, RIP-relative operands with trailing immediates
    c.add("vex_bin addps x1 x2 x3 ; vex_bin psllvd y1 y2 y3 ; pext q rax rbx rcx".into());
    c.add("vex_un cvtph2ps x1 x2 ; vex_bin fmadd231ps x1 x2 x3".into());
    c.add("vex_un broadcastss y1 m:rax:-:1:0 ; vex_un broadcastss y2 x3".into());
    c.add(
        "sse_bin addps x1 x2 ; vex_bin addps x1 x1 x2 ; sse_bin pmulld x9 x10 ; vex_bin pmulld y9 y9 y10"
            .into(),
    );
    c.add("labels 2 ; bind L0 ; vex_bin_i cmpps y1 y2 rl:1:-4 31 ; sse_bin_i shufps x3 rl:0:0 27 ; vex_pextr pextrq rl:1:0 x4 1 ; sse_pinsr pinsrd x5 rl:0:8 3 ; vex_extract cvtps2ph rl:1:0 y6 4 ; vex_blendv pblendvb y1 y2 rl:0:0 y3 ; nops 3 ; bind L1".into());
    c.add("vex_bin_i blendps x1 x2 rs:5:-8 9 ; sse_un_i roundps x3 rs:6:0 1 ; vex_shift_i psrldq y1 y2 3 ; vex_gather pgatherqq y1 - y2 8 -8 y3".into());
}

fn cases() -> Vec<String> {
    let mf = mems_full();
    let mut c = Cases { lines: Vec::new() };
    table_ops(&mut c, &mf);
    lane_ops(&mut c, &mf);
    gathers(&mut c);
    misc_ops(&mut c, &mf);
    prefix_and_memory(&mut c, &mf);
    faults_and_sequences(&mut c);
    c.lines
}

#[test]
#[ignore]
fn write_vex_goldens() {
    let Ok(out) = std::env::var("STAVE_X64VEX_GOLD") else {
        panic!("set STAVE_X64VEX_GOLD");
    };
    let cases = cases();
    // a case listed twice (two lists overlap) is written once
    let mut seen = HashSet::new();
    let mut text = String::new();
    for k in &cases {
        if !seen.insert(k.as_str()) {
            continue;
        }
        writeln!(text, "{k} => {}", scalar::run_with(k, vex_step)).unwrap();
    }
    std::fs::write(&out, text).unwrap_or_else(|e| panic!("{out}: {e}"));
}
