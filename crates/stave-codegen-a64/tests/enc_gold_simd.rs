//! Golden cases of the Advanced SIMD (NEON) A64 encoder (`enc/simd.rs`) for the stage1 port
//! (`stage1/a64`), which reads the same file, encodes each case, and compares. Ignored: the gate
//! runs it (`--exact write_simd_goldens`).
//!
//! `STAVE_A64SIMD_GOLD`: the output file, in the format of `enc_gold.rs`, whose interpreter runs
//! the scalar steps (`labels N`, `bind L`, `nops N`, `line FILE LINE COLUMN`, `try STEP...`).
//! Added steps: the `Asm` method names in `enc/simd.rs`. Added operands: arrangements `8b 16b 4h
//! 8h 2s 4s 2d`; lanes `b h s d`; signs `signed unsigned`; immediate shifts `lsl:N` and `msl:N`;
//! structure addresses `base:REG`, `post_imm:REG`, `post_reg:BASE:INDEX`; prefetch hints
//! `pld|pli|pst:l1|l2|l3:keep|strm`; enum operations by lower-case variant name.

#[path = "enc_gold.rs"]
mod scalar;

use std::collections::HashSet;
use std::fmt::Write as _;

use scalar::{REGS, Rng, Run, addr, fcvt_round, find_op, fp, int, name, reg, run_with, vec_size, vreg, width};
use stave_codegen_a64::enc::{
    Across, Arr, Asm, CmpZ, EncError, ImmShift, Lane, Narrow, Perm, PrefKind, PrefLevel, Prefetch, Rev,
    Sign, Tbl, VBin, VFpBin, VFpUn, VIntUn, VLogic, VShift, VecAddr,
};

const ARRS: [Arr; 7] = Arr::ALL;
const LANES: [Lane; 4] = [Lane::B, Lane::H, Lane::S, Lane::D];
const SIGNS: [Sign; 2] = [Sign::Signed, Sign::Unsigned];
const VBINS: [VBin; 25] = [
    VBin::Add,
    VBin::Sub,
    VBin::Mul,
    VBin::SqAdd,
    VBin::UqAdd,
    VBin::SqSub,
    VBin::UqSub,
    VBin::Smax,
    VBin::Umax,
    VBin::Smin,
    VBin::Umin,
    VBin::Addp,
    VBin::Smaxp,
    VBin::Umaxp,
    VBin::Sminp,
    VBin::Uminp,
    VBin::Cmeq,
    VBin::Cmgt,
    VBin::Cmge,
    VBin::Cmhi,
    VBin::Cmhs,
    VBin::Cmtst,
    VBin::Sshl,
    VBin::Ushl,
    VBin::Uhadd,
];
const VLOGICS: [VLogic; 8] = [
    VLogic::And,
    VLogic::Bic,
    VLogic::Orr,
    VLogic::Orn,
    VLogic::Eor,
    VLogic::Bsl,
    VLogic::Bit,
    VLogic::Bif,
];
const VFP_BINS: [VFpBin; 21] = [
    VFpBin::Add,
    VFpBin::Sub,
    VFpBin::Mul,
    VFpBin::Div,
    VFpBin::Max,
    VFpBin::Min,
    VFpBin::MaxNm,
    VFpBin::MinNm,
    VFpBin::Fmla,
    VFpBin::Fmls,
    VFpBin::Addp,
    VFpBin::Maxp,
    VFpBin::Minp,
    VFpBin::MaxNmp,
    VFpBin::MinNmp,
    VFpBin::Cmeq,
    VFpBin::Cmge,
    VFpBin::Cmgt,
    VFpBin::Acge,
    VFpBin::Acgt,
    VFpBin::Abd,
];
const VINT_UNS: [VIntUn; 6] =
    [VIntUn::Abs, VIntUn::Neg, VIntUn::Cls, VIntUn::Clz, VIntUn::Cnt, VIntUn::Not];
const VFP_UNS: [VFpUn; 10] = [
    VFpUn::Abs,
    VFpUn::Neg,
    VFpUn::Sqrt,
    VFpUn::RintN,
    VFpUn::RintM,
    VFpUn::RintP,
    VFpUn::RintZ,
    VFpUn::RintA,
    VFpUn::RintX,
    VFpUn::RintI,
];
const CMP_ZS: [CmpZ; 5] = [CmpZ::Eq, CmpZ::Gt, CmpZ::Ge, CmpZ::Lt, CmpZ::Le];
const REVS: [Rev; 3] = [Rev::R16, Rev::R32, Rev::R64];
const VSHIFTS: [VShift; 6] =
    [VShift::Shl, VShift::Sshr, VShift::Ushr, VShift::Sli, VShift::Sri, VShift::Usra];
const NARROWS: [Narrow; 4] = [Narrow::Xtn, Narrow::Sqxtn, Narrow::Uqxtn, Narrow::Sqxtun];
const ACROSSES: [Across; 11] = [
    Across::Addv,
    Across::Saddlv,
    Across::Uaddlv,
    Across::Smaxv,
    Across::Umaxv,
    Across::Sminv,
    Across::Uminv,
    Across::Fmaxv,
    Across::Fminv,
    Across::FmaxNmv,
    Across::FminNmv,
];
const PERMS: [Perm; 6] = [Perm::Uzp1, Perm::Trn1, Perm::Zip1, Perm::Uzp2, Perm::Trn2, Perm::Zip2];
const TBLS: [Tbl; 2] = [Tbl::Tbl, Tbl::Tbx];

const VREGS_6: [&str; 6] = ["v0", "v1", "v7", "v16", "v30", "v31"];
const TRIPLES: [(&str, &str, &str); 6] = [
    ("v0", "v1", "v2"),
    ("v7", "v16", "v31"),
    ("v31", "v0", "v7"),
    ("v16", "v31", "v1"),
    ("v8", "v9", "v10"),
    ("v15", "v29", "v30"),
];
const PAIRS: [(&str, &str); 6] =
    [("v0", "v1"), ("v7", "v16"), ("v16", "v31"), ("v31", "v0"), ("v8", "v15"), ("v29", "v30")];

fn arr_name(a: Arr) -> &'static str {
    match a {
        Arr::B8 => "8b",
        Arr::B16 => "16b",
        Arr::H4 => "4h",
        Arr::H8 => "8h",
        Arr::S2 => "2s",
        Arr::S4 => "4s",
        Arr::D2 => "2d",
    }
}

fn arr(t: &str) -> Arr {
    match t {
        "8b" => Arr::B8,
        "16b" => Arr::B16,
        "4h" => Arr::H4,
        "8h" => Arr::H8,
        "2s" => Arr::S2,
        "4s" => Arr::S4,
        "2d" => Arr::D2,
        _ => panic!("arr {t}"),
    }
}

fn lane(t: &str) -> Lane {
    match t {
        "b" => Lane::B,
        "h" => Lane::H,
        "s" => Lane::S,
        "d" => Lane::D,
        _ => panic!("lane {t}"),
    }
}

fn lane_name(l: Lane) -> &'static str {
    match l {
        Lane::B => "b",
        Lane::H => "h",
        Lane::S => "s",
        Lane::D => "d",
    }
}

fn sign(t: &str) -> Sign {
    match t {
        "signed" => Sign::Signed,
        "unsigned" => Sign::Unsigned,
        _ => panic!("sign {t}"),
    }
}

fn flag(t: &str) -> bool {
    match t {
        "0" => false,
        "1" => true,
        _ => panic!("flag {t}"),
    }
}

fn imm_shift(t: &str) -> ImmShift {
    let (k, n) = t.split_once(':').unwrap_or_else(|| panic!("imm_shift {t}"));
    match k {
        "lsl" => ImmShift::Lsl(int(n)),
        "msl" => ImmShift::Msl(int(n)),
        _ => panic!("imm_shift {t}"),
    }
}

fn vec_addr(t: &str) -> VecAddr {
    let p: Vec<&str> = t.split(':').collect();
    match p[0] {
        "base" if p.len() == 2 => VecAddr::Base(reg(p[1])),
        "post_imm" if p.len() == 2 => VecAddr::PostImm(reg(p[1])),
        "post_reg" if p.len() == 3 => VecAddr::PostReg { base: reg(p[1]), index: reg(p[2]) },
        _ => panic!("vec_addr {t}"),
    }
}

fn prefetch(t: &str) -> Prefetch {
    let p: Vec<&str> = t.split(':').collect();
    assert_eq!(p.len(), 3, "prefetch {t}");
    let kind = match p[0] {
        "pld" => PrefKind::Pld,
        "pli" => PrefKind::Pli,
        "pst" => PrefKind::Pst,
        _ => panic!("prefetch kind {t}"),
    };
    let level = match p[1] {
        "l1" => PrefLevel::L1,
        "l2" => PrefLevel::L2,
        "l3" => PrefLevel::L3,
        _ => panic!("prefetch level {t}"),
    };
    let stream = match p[2] {
        "keep" => false,
        "strm" => true,
        _ => panic!("prefetch stream {t}"),
    };
    Prefetch { kind, level, stream }
}

fn simd_step(_: &Run, a: &mut Asm, t: &[&str]) -> Option<Result<(), EncError>> {
    let vr = |i: usize| vreg(t[i]);
    let r = |i: usize| reg(t[i]);
    let ar = |i: usize| arr(t[i]);
    Some(match t[0] {
        "vbin" => a.vbin(find_op(&VBINS, t[1]), ar(2), vr(3), vr(4), vr(5)),
        "vlogic" => a.vlogic(find_op(&VLOGICS, t[1]), ar(2), vr(3), vr(4), vr(5)),
        "vmov" => a.vmov(ar(1), vr(2), vr(3)),
        "vfp_bin" => a.vfp_bin(find_op(&VFP_BINS, t[1]), ar(2), vr(3), vr(4), vr(5)),
        "vext" => a.vext(ar(1), vr(2), vr(3), vr(4), int(t[5])),
        "vperm" => a.vperm(find_op(&PERMS, t[1]), ar(2), vr(3), vr(4), vr(5)),
        "vtbl" => a.vtbl(find_op(&TBLS, t[1]), ar(2), vr(3), vr(4), int(t[5]), vr(6)),
        "vint_un" => a.vint_un(find_op(&VINT_UNS, t[1]), ar(2), vr(3), vr(4)),
        "vaddlp" => a.vaddlp(sign(t[1]), ar(2), vr(3), vr(4)),
        "vrev" => a.vrev(find_op(&REVS, t[1]), ar(2), vr(3), vr(4)),
        "vfp_un" => a.vfp_un(find_op(&VFP_UNS, t[1]), ar(2), vr(3), vr(4)),
        "vcmp_zero" => a.vcmp_zero(find_op(&CMP_ZS, t[1]), ar(2), vr(3), vr(4)),
        "vfcmp_zero" => a.vfcmp_zero(find_op(&CMP_ZS, t[1]), ar(2), vr(3), vr(4)),
        "scvtf_v" => a.scvtf_v(ar(1), vr(2), vr(3)),
        "ucvtf_v" => a.ucvtf_v(ar(1), vr(2), vr(3)),
        "fcvt_v" => a.fcvt_v(fcvt_round(t[1]), ar(2), vr(3), vr(4)),
        "fcvtl" => a.fcvtl(ar(1), vr(2), vr(3)),
        "fcvtn" => a.fcvtn(ar(1), vr(2), vr(3)),
        "vwiden" => a.vwiden(sign(t[1]), ar(2), vr(3), vr(4)),
        "sxtl" => a.sxtl(ar(1), vr(2), vr(3)),
        "uxtl" => a.uxtl(ar(1), vr(2), vr(3)),
        "vshll" => a.vshll(sign(t[1]), ar(2), vr(3), vr(4), int(t[5])),
        "vnarrow" => a.vnarrow(find_op(&NARROWS, t[1]), ar(2), vr(3), vr(4)),
        "vshrn" => a.vshrn(flag(t[1]), ar(2), vr(3), vr(4), int(t[5])),
        "addhn" => a.addhn(ar(1), vr(2), vr(3), vr(4)),
        "vmull" => a.vmull(sign(t[1]), ar(2), vr(3), vr(4), vr(5)),
        "vacross" => a.vacross(find_op(&ACROSSES, t[1]), ar(2), vr(3), vr(4)),
        "addp_scalar" => a.addp_scalar(vr(1), vr(2)),
        "faddp_scalar" => a.faddp_scalar(fp(t[1]), vr(2), vr(3)),
        "vshift" => a.vshift(find_op(&VSHIFTS, t[1]), ar(2), vr(3), vr(4), int(t[5])),
        "dup_gpr" => a.dup_gpr(ar(1), vr(2), r(3)),
        "dup_elem" => a.dup_elem(ar(1), vr(2), vr(3), int(t[4])),
        "dup_scalar" => a.dup_scalar(lane(t[1]), vr(2), vr(3), int(t[4])),
        "ins_gpr" => a.ins_gpr(lane(t[1]), vr(2), int(t[3]), r(4)),
        "ins_elem" => a.ins_elem(lane(t[1]), vr(2), int(t[3]), vr(4), int(t[5])),
        "umov" => a.umov(lane(t[1]), r(2), vr(3), int(t[4])),
        "smov" => a.smov(lane(t[1]), width(t[2]), r(3), vr(4), int(t[5])),
        "movi" => a.movi(ar(1), vr(2), int(t[3]), imm_shift(t[4])),
        "mvni" => a.mvni(ar(1), vr(2), int(t[3]), imm_shift(t[4])),
        "movi_2d" => a.movi_2d(vr(1), int(t[2])),
        "fmov_vec" => a.fmov_vec(ar(1), vr(2), f64::from_bits(int(t[3]))),
        "ld1" => a.ld1(ar(1), vr(2), int(t[3]), vec_addr(t[4])),
        "st1" => a.st1(ar(1), vr(2), int(t[3]), vec_addr(t[4])),
        "ld1r" => a.ld1r(ar(1), vr(2), vec_addr(t[3])),
        "ldnp_fp" => a.ldnp_fp(vec_size(t[1]), vr(2), vr(3), r(4), int(t[5])),
        "stnp_fp" => a.stnp_fp(vec_size(t[1]), vr(2), vr(3), r(4), int(t[5])),
        "prfm" => a.prfm(prefetch(t[1]), addr(t[2])),
        _ => return None,
    })
}

struct Cases {
    lines: Vec<String>,
}

impl Cases {
    fn add(&mut self, steps: String) {
        self.lines.push(steps);
    }
}

fn three_same_cases(c: &mut Cases) {
    for a in ARRS {
        let an = arr_name(a);
        for op in VBINS {
            let on = name(op);
            for (d, n, m) in TRIPLES {
                c.add(format!("vbin {on} {an} {d} {n} {m}"));
            }
        }
        for op in VLOGICS {
            let on = name(op);
            for (d, n, m) in TRIPLES {
                c.add(format!("vlogic {on} {an} {d} {n} {m}"));
            }
        }
        for (d, n) in PAIRS {
            c.add(format!("vmov {an} {d} {n}"));
        }
        for op in VFP_BINS {
            let on = name(op);
            for (d, n, m) in TRIPLES {
                c.add(format!("vfp_bin {on} {an} {d} {n} {m}"));
            }
        }
    }
    for k in 0..32u8 {
        for (op, an) in [("add", "16b"), ("mul", "4s"), ("cmeq", "2d")] {
            c.add(format!("vbin {op} {an} v{k} v1 v2"));
            c.add(format!("vbin {op} {an} v3 v{k} v2"));
            c.add(format!("vbin {op} {an} v3 v1 v{k}"));
        }
        for op in ["and", "bsl"] {
            c.add(format!("vlogic {op} 16b v{k} v1 v2"));
            c.add(format!("vlogic {op} 16b v3 v{k} v2"));
            c.add(format!("vlogic {op} 16b v3 v1 v{k}"));
        }
        for (op, an) in [("add", "4s"), ("fmla", "2d")] {
            c.add(format!("vfp_bin {op} {an} v{k} v1 v2"));
            c.add(format!("vfp_bin {op} {an} v3 v{k} v2"));
            c.add(format!("vfp_bin {op} {an} v3 v1 v{k}"));
        }
    }
}

fn two_reg_and_cvt_cases(c: &mut Cases) {
    for a in ARRS {
        let an = arr_name(a);
        for (d, n) in PAIRS {
            for op in VINT_UNS {
                c.add(format!("vint_un {} {an} {d} {n}", name(op)));
            }
            for s in ["signed", "unsigned"] {
                c.add(format!("vaddlp {s} {an} {d} {n}"));
            }
            for op in REVS {
                c.add(format!("vrev {} {an} {d} {n}", name(op)));
            }
            for op in VFP_UNS {
                c.add(format!("vfp_un {} {an} {d} {n}", name(op)));
            }
            for op in CMP_ZS {
                let on = name(op);
                c.add(format!("vcmp_zero {on} {an} {d} {n}"));
                c.add(format!("vfcmp_zero {on} {an} {d} {n}"));
            }
            c.add(format!("scvtf_v {an} {d} {n}"));
            c.add(format!("ucvtf_v {an} {d} {n}"));
            for rnd in ["ns", "nu", "as", "au", "ps", "pu", "ms", "mu", "zs", "zu"] {
                c.add(format!("fcvt_v {rnd} {an} {d} {n}"));
            }
            c.add(format!("fcvtl {an} {d} {n}"));
            c.add(format!("fcvtn {an} {d} {n}"));
        }
    }
}

fn widen_narrow_reduce_cases(c: &mut Cases) {
    for a in ARRS {
        let an = arr_name(a);
        let esize = a.lane().bits();
        for (d, n) in PAIRS {
            for s in ["signed", "unsigned"] {
                c.add(format!("vwiden {s} {an} {d} {n}"));
            }
            c.add(format!("sxtl {an} {d} {n}"));
            c.add(format!("uxtl {an} {d} {n}"));
            for op in NARROWS {
                c.add(format!("vnarrow {} {an} {d} {n}", name(op)));
            }
            for op in ACROSSES {
                c.add(format!("vacross {} {an} {d} {n}", name(op)));
            }
        }
        for (d, n) in &PAIRS[..4] {
            for s in ["signed", "unsigned"] {
                for sh in [0, 1, esize / 2, esize - 1, esize, esize + 1] {
                    c.add(format!("vshll {s} {an} {d} {n} {sh}"));
                }
            }
            for round in [0, 1] {
                for sh in [0, 1, esize / 2, esize, esize + 1] {
                    c.add(format!("vshrn {round} {an} {d} {n} {sh}"));
                }
            }
        }
        for (d, n, m) in TRIPLES {
            c.add(format!("addhn {an} {d} {n} {m}"));
            for s in ["signed", "unsigned"] {
                c.add(format!("vmull {s} {an} {d} {n} {m}"));
            }
        }
    }
    for (d, n) in PAIRS {
        c.add(format!("addp_scalar {d} {n}"));
        c.add(format!("faddp_scalar s {d} {n}"));
        c.add(format!("faddp_scalar d {d} {n}"));
    }
    for k in 0..32u8 {
        c.add(format!("vacross addv 16b v{k} v3"));
        c.add(format!("vacross addv 16b v3 v{k}"));
        c.add(format!("vacross fmaxv 4s v{k} v5"));
        c.add(format!("vacross fmaxv 4s v5 v{k}"));
    }
}

fn shift_perm_tbl_cases(c: &mut Cases) {
    for a in ARRS {
        let an = arr_name(a);
        let e = a.lane().bits();
        for op in VSHIFTS {
            let on = name(op);
            for imm in [0, 1, e / 2, e - 1, e, e + 1, 255] {
                for (d, n) in PAIRS {
                    c.add(format!("vshift {on} {an} {d} {n} {imm}"));
                }
            }
        }
        for op in PERMS {
            let on = name(op);
            for (d, n, m) in TRIPLES {
                c.add(format!("vperm {on} {an} {d} {n} {m}"));
            }
        }
        let bytes = a.lanes();
        for idx in [0, 1, bytes / 2, bytes - 1, bytes, 15, 16] {
            for (d, n, m) in TRIPLES {
                c.add(format!("vext {an} {d} {n} {m} {idx}"));
            }
        }
        for op in TBLS {
            let on = name(op);
            for n_regs in 0u8..=5 {
                for (d, first, m) in TRIPLES {
                    c.add(format!("vtbl {on} {an} {d} {first} {n_regs} {m}"));
                }
                for first in ["v29", "v30", "v31"] {
                    c.add(format!("vtbl {on} {an} v0 {first} {n_regs} v1"));
                }
            }
        }
    }
    for sh in 0..=64u32 {
        c.add(format!("vshift shl 2d v0 v1 {sh}"));
        c.add(format!("vshift sshr 2d v0 v1 {sh}"));
    }
    for sh in 0..=8u32 {
        c.add(format!("vshift ushr 16b v7 v8 {sh}"));
    }
}

fn elem_and_imm_cases(c: &mut Cases) {
    let gprs = ["x0", "x1", "x7", "x15", "x16", "x29", "x30", "sp", "xzr"];
    for a in ARRS {
        let an = arr_name(a);
        let max = 15 >> (a.lane() as u32);
        for vd in ["v0", "v7", "v16", "v31"] {
            for r in gprs {
                c.add(format!("dup_gpr {an} {vd} {r}"));
            }
        }
        for r in REGS {
            c.add(format!("dup_gpr {an} v0 {r}"));
        }
        for idx in [0, 1.min(max), max / 2, max, max + 1, 16] {
            for (d, n) in PAIRS {
                c.add(format!("dup_elem {an} {d} {n} {idx}"));
            }
        }
    }
    for l in LANES {
        let ln = lane_name(l);
        let max = 15 >> (l as u32);
        for idx in [0, 1.min(max), max / 2, max, max + 1, 16] {
            for (d, n) in PAIRS {
                c.add(format!("dup_scalar {ln} {d} {n} {idx}"));
            }
            for vd in ["v0", "v16", "v31"] {
                for r in gprs {
                    c.add(format!("ins_gpr {ln} {vd} {idx} {r}"));
                    c.add(format!("umov {ln} {r} {vd} {idx}"));
                    for w in ["w", "x"] {
                        c.add(format!("smov {ln} {w} {r} {vd} {idx}"));
                    }
                }
            }
            for (d, n) in &PAIRS[..4] {
                for src_idx in [0, max.saturating_sub(idx), max, max + 1] {
                    c.add(format!("ins_elem {ln} {d} {idx} {n} {src_idx}"));
                }
            }
        }
    }
    let imms = [0u8, 1, 0x7f, 0x80, 0xff];
    let shifts = ["lsl:0", "lsl:4", "lsl:8", "lsl:16", "lsl:24", "msl:0", "msl:8", "msl:16", "msl:24"];
    for a in ARRS {
        let an = arr_name(a);
        for vd in ["v0", "v7", "v16", "v31"] {
            for imm8 in imms {
                for sh in shifts {
                    c.add(format!("movi {an} {vd} {imm8} {sh}"));
                    c.add(format!("mvni {an} {vd} {imm8} {sh}"));
                }
            }
            for val in [1.0f64, -0.5, 31.0, 0.125, 2.0, -31.0, 0.0, -0.0, 0.1, 32.0, f64::NAN] {
                c.add(format!("fmov_vec {an} {vd} {}", val.to_bits()));
            }
        }
    }
    let masks_2d: [u64; 14] = [
        0,
        1,
        0xff,
        0xffff,
        u64::MAX,
        0xff00_ff00_ff00_ff00,
        0x0000_0000_ffff_ffff,
        0x00ff_0000_0000_00ff,
        0xff00_00ff_ff00_00ff,
        0x8000_0000_0000_0001,
        0x0100_0000_0000_0000,
        0x00ff_00ff_00ff_00ff,
        0x0000_ff00_0000_0000,
        0x1234_5678_9abc_def0,
    ];
    for vd in VREGS_6 {
        for m in masks_2d {
            c.add(format!("movi_2d {vd} {m}"));
        }
    }
}

fn mem_and_prefetch_cases(c: &mut Cases) {
    let vec_addrs = [
        "base:x0",
        "base:x1",
        "base:sp",
        "base:xzr",
        "post_imm:x2",
        "post_imm:sp",
        "post_imm:xzr",
        "post_reg:x3:x30",
        "post_reg:sp:x1",
        "post_reg:x1:sp",
        "post_reg:x1:xzr",
    ];
    for a in ARRS {
        let an = arr_name(a);
        for n_regs in 0u8..=5 {
            for first in ["v0", "v16", "v31"] {
                for va in vec_addrs {
                    c.add(format!("ld1 {an} {first} {n_regs} {va}"));
                    c.add(format!("st1 {an} {first} {n_regs} {va}"));
                }
            }
        }
        for vt in ["v0", "v7", "v16", "v31"] {
            for va in vec_addrs {
                c.add(format!("ld1r {an} {vt} {va}"));
            }
        }
    }
    for (vs, unit) in [("s", 4i64), ("d", 8), ("q", 16)] {
        for off in [-65 * unit, -64 * unit, -unit, 0, unit, unit + 1, 63 * unit, 64 * unit] {
            for b in ["x1", "sp", "x30", "xzr"] {
                for (t1, t2) in [("v0", "v1"), ("v7", "v7"), ("v16", "v31")] {
                    c.add(format!("ldnp_fp {vs} {t1} {t2} {b} {off}"));
                    c.add(format!("stnp_fp {vs} {t1} {t2} {b} {off}"));
                    c.add(format!("ldp_fp {vs} {t1} {t2} off:{b}:{off}"));
                    c.add(format!("stp_fp {vs} {t1} {t2} off:{b}:{off}"));
                }
            }
        }
        c.add(format!("ldp_fp {vs} v0 v1 pre:x2:{unit}"));
        c.add(format!("stp_fp {vs} v0 v1 post:x2:{}", -unit));
    }
    for off in [0i64, 16, 65520, 65536, 1, -256, 255, -257] {
        c.add(format!("ldr_fp q v0 off:x1:{off}"));
        c.add(format!("str_fp q v31 off:sp:{off}"));
    }
    for (ext, sc) in [("lsl", 0), ("lsl", 1), ("uxtw", 1), ("sxtw", 0), ("sxtx", 1)] {
        c.add(format!("ldr_fp q v3 idx:x1:x2:{ext}:{sc}"));
        c.add(format!("str_fp q v4 idx:sp:xzr:{ext}:{sc}"));
    }
    let prf_addrs = [
        "off:x1:0",
        "off:sp:16",
        "off:xzr:0",
        "off:x1:8",
        "off:x1:32760",
        "off:x1:32768",
        "off:x1:3",
        "off:x1:-256",
        "off:x1:-257",
        "off:x1:255",
        "pre:x1:8",
        "post:x1:8",
        "idx:x1:x2:lsl:0",
        "idx:x1:x2:lsl:1",
        "idx:x1:x2:uxtw:0",
        "idx:x1:x2:sxtw:1",
        "idx:sp:x2:sxtx:0",
    ];
    for k in ["pld", "pli", "pst"] {
        for l in ["l1", "l2", "l3"] {
            for s in ["keep", "strm"] {
                for ad in prf_addrs {
                    c.add(format!("prfm {k}:{l}:{s} {ad}"));
                }
            }
        }
    }
}

fn random_and_seq_cases(c: &mut Cases) {
    let mut r = Rng::new(0xa645_1337_cafe_f00d);
    let signs = ["signed", "unsigned"];
    let shifts = ["lsl:0", "lsl:8", "lsl:16", "lsl:24", "lsl:4", "msl:8", "msl:16", "msl:24"];
    let rnds = ["ns", "nu", "as", "au", "ps", "pu", "ms", "mu", "zs", "zu"];
    let vec_sizes = ["s", "d", "q"];
    let prfs = ["pld:l1:keep", "pld:l2:strm", "pli:l1:keep", "pst:l3:strm"];
    for _ in 0..10500 {
        let a = arr_name(ARRS[r.below(7) as usize]);
        let l = lane_name(LANES[r.below(4) as usize]);
        let (d, n, m) = (r.vreg(), r.vreg(), r.vreg());
        let (gp, base, idx) = (r.reg_any(), r.reg_any(), r.reg_any());
        let imm = r.next();
        let small = r.next() as u32;
        let step = match r.below(26) {
            0 => format!("vbin {} {a} {d} {n} {m}", name(VBINS[r.below(25) as usize])),
            1 => format!("vlogic {} {a} {d} {n} {m}", name(VLOGICS[r.below(8) as usize])),
            2 => format!("vfp_bin {} {a} {d} {n} {m}", name(VFP_BINS[r.below(21) as usize])),
            3 => format!("vext {a} {d} {n} {m} {}", small % 20),
            4 => format!("vperm {} {a} {d} {n} {m}", name(PERMS[r.below(6) as usize])),
            5 => format!("vtbl {} {a} {d} {n} {} {m}", name(TBLS[r.below(2) as usize]), small % 6),
            6 => format!("vint_un {} {a} {d} {n}", name(VINT_UNS[r.below(6) as usize])),
            7 => format!("vaddlp {} {a} {d} {n}", signs[r.below(2) as usize]),
            8 => format!("vrev {} {a} {d} {n}", name(REVS[r.below(3) as usize])),
            9 => format!("vfp_un {} {a} {d} {n}", name(VFP_UNS[r.below(10) as usize])),
            10 => format!("vcmp_zero {} {a} {d} {n}", name(CMP_ZS[r.below(5) as usize])),
            11 => format!("vfcmp_zero {} {a} {d} {n}", name(CMP_ZS[r.below(5) as usize])),
            12 => format!("fcvt_v {} {a} {d} {n}", rnds[r.below(10) as usize]),
            13 => format!("vshll {} {a} {d} {n} {}", signs[r.below(2) as usize], small % 40),
            14 => format!("vnarrow {} {a} {d} {n}", name(NARROWS[r.below(4) as usize])),
            15 => format!("vshrn {} {a} {d} {n} {}", small % 2, small % 40),
            16 => format!("vmull {} {a} {d} {n} {m}", signs[r.below(2) as usize]),
            17 => format!("vacross {} {a} {d} {n}", name(ACROSSES[r.below(11) as usize])),
            18 => format!("vshift {} {a} {d} {n} {}", name(VSHIFTS[r.below(6) as usize]), small % 70),
            19 => format!("dup_gpr {a} {d} {gp}"),
            20 => format!("ins_gpr {l} {d} {} {gp}", small % 20),
            21 => format!("smov {l} {} {gp} {n} {}", r.width(), small % 20),
            22 => format!(
                "{} {a} {d} {} {}",
                if small & 1 == 0 { "movi" } else { "mvni" },
                small % 256,
                shifts[r.below(8) as usize]
            ),
            23 => format!("fmov_vec {a} {d} {imm}"),
            24 => match small % 3 {
                0 => format!("ld1 {a} {d} {} post_reg:{base}:{idx}", small % 6),
                1 => format!("st1 {a} {d} {} post_imm:{base}", small % 6),
                _ => format!("ld1r {a} {d} base:{base}"),
            },
            _ => {
                let off = ((imm as i64) >> 55) * 4;
                match small % 3 {
                    0 => format!("ldnp_fp {} {d} {n} {base} {off}", vec_sizes[r.below(3) as usize]),
                    1 => format!("stnp_fp {} {d} {n} {base} {off}", vec_sizes[r.below(3) as usize]),
                    _ => format!("prfm {} off:{base}:{off}", prfs[r.below(4) as usize]),
                }
            }
        };
        if r.below(8) == 0 {
            let follow = format!("vbin add 16b {d} {n} {m}");
            c.add(format!("try {step} ; {follow}"));
        } else {
            c.add(step);
        }
    }
    // Multi-step sequences mixing line rows, valid ops, and rejected ops under `try`.
    c.add("line 0 1 2 ; vbin add 16b v0 v1 v2 ; vfp_bin fmla 4s v0 v3 v4 ; line 1 5 9 ; ret".into());
    c.add(
        "try vbin mul 2d v0 v1 v2 ; try vlogic and 4s v0 v1 v2 ; try fcvtl 2d v0 v1 ; vmov 16b v0 v1"
            .into(),
    );
    c.add("try ld1 16b v0 5 base:x1 ; try ld1 16b v0 1 base:xzr ; try prfm pld:l1:keep pre:x1:8".into());
    c.add("try movi_2d v0 1 ; try fmov_vec 4s v0 0 ; movi_2d v0 18446744073709551615".into());
}

fn cases() -> Vec<String> {
    let mut c = Cases { lines: Vec::new() };
    three_same_cases(&mut c);
    two_reg_and_cvt_cases(&mut c);
    widen_narrow_reduce_cases(&mut c);
    shift_perm_tbl_cases(&mut c);
    elem_and_imm_cases(&mut c);
    mem_and_prefetch_cases(&mut c);
    random_and_seq_cases(&mut c);
    c.lines
}

#[test]
#[ignore]
fn write_simd_goldens() {
    let Ok(out) = std::env::var("STAVE_A64SIMD_GOLD") else {
        panic!("set STAVE_A64SIMD_GOLD");
    };
    let cases = cases();
    // a case listed twice (two lists overlap) is written once
    let mut seen = HashSet::new();
    let mut text = String::new();
    for k in &cases {
        if !seen.insert(k.as_str()) {
            continue;
        }
        writeln!(text, "{k} => {}", run_with(k, simd_step)).unwrap();
    }
    std::fs::write(&out, text).unwrap_or_else(|e| panic!("{out}: {e}"));
}
