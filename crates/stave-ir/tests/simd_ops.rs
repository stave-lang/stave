//! Lane semantics of the vector and mask ops in the interpreter: IEEE corner cases (NaN, ±0,
//! denormals, no contraction), the fixed reduction tree, integer wrap / saturate / trap rules,
//! memory forms with their bounds rules, masks, shapes; verifier typing, printing, bounds audit.

mod common;

use common::*;
use stave_ir::interp::{Config, Interp, Outcome, Val};
use stave_ir::{
    AdtShape, CastKind, DeclId, FloatBits, FuncBuilder, GenericArg, IntBits, Lanes, Module, Op, Operand,
    PanicKind, TypeId, TypeKey, VecOp, verify_module,
};

fn int(signed: bool, bits: u8) -> TypeKey {
    let bits = match bits {
        8 => IntBits::B8,
        16 => IntBits::B16,
        32 => IntBits::B32,
        _ => IntBits::B64,
    };
    TypeKey::Int { signed, bits }
}
const F32: TypeKey = TypeKey::Float(FloatBits::F32);
const F64: TypeKey = TypeKey::Float(FloatBits::F64);
const F16: TypeKey = TypeKey::Float(FloatBits::F16);

fn vk(m: &mut Module, lane: TypeKey, n: u8) -> TypeKey {
    let l = m.types.intern(lane);
    TypeKey::Vec { lane: l, n: Lanes(n) }
}
fn mk(w: u8, n: u8) -> TypeKey {
    TypeKey::Mask { width: w, n: Lanes(n) }
}
fn option(m: &mut Module, t: TypeId) -> TypeId {
    record_decl(m, DeclId(0), stave_ir::types::AdtKind::Enum, "t.Option");
    m.types.adt(DeclId(0), vec![GenericArg::Type(t)], AdtShape::enumeration(vec![vec![], vec![t]]))
}

fn lanes(v: &[u64]) -> Val {
    Val::agg(v.iter().map(|&x| Val::S(x)).collect())
}
fn f32s(v: &[f32]) -> Val {
    Val::agg(v.iter().map(|&x| Val::f32(x)).collect())
}
fn f64s(v: &[f64]) -> Val {
    Val::agg(v.iter().map(|&x| Val::f64(x)).collect())
}
fn out_lanes(v: &Val) -> Vec<u64> {
    v.fields().expect("vector").iter().map(|l| l.bits().expect("lane")).collect()
}
fn out_f32(v: &Val) -> Vec<f32> {
    out_lanes(v).into_iter().map(|b| f32::from_bits(b as u32)).collect()
}

/// One vector op over params `params` (type keys built with the module), result `res`.
fn one(
    build: impl FnOnce(&mut Module) -> (Vec<TypeId>, Option<TypeId>, Vec<Operand>),
    op: VecOp,
    args: Vec<Val>,
) -> Result<Val, PanicKind> {
    let mut m = Module::new();
    let (ps, rt, extra) = build(&mut m);
    let o = Op::Vec(op);
    let f = m.declare(inst(&[0]), "t.f", ps.clone(), rt);
    let mut b = FuncBuilder::new(&ps);
    let mut ops: Vec<Operand> = b.params().iter().map(|v| (*v).into()).collect();
    ops.extend(extra);
    let r = b.inst(o, rt, &ops);
    b.ret(r.map(Operand::from));
    m.define(f, b.finish().expect("builder"));
    if let Err(e) = verify_module(&m) {
        panic!("verify: {e:?}");
    }
    match run(&m, f, args) {
        Outcome::Return(Some(v)) => Ok(v),
        Outcome::Return(None) => Ok(Val::unit()),
        Outcome::Trap(t) => Err(t.kind),
        o => panic!("unexpected {o:?}"),
    }
}

/// `op` on `k` params of vector type `lane x n`, result of the same type.
fn same(lane: TypeKey, n: u8, k: usize, op: VecOp, args: Vec<Val>) -> Result<Val, PanicKind> {
    one(
        |m| {
            let v = vk(m, lane, n);
            let t = m.types.intern(v);
            (vec![t; k], Some(t), vec![])
        },
        op,
        args,
    )
}

fn f32_bin(op: VecOp, a: &[f32], b: &[f32]) -> Vec<u32> {
    let r = same(F32, a.len() as u8, 2, op, vec![f32s(a), f32s(b)]).unwrap();
    out_lanes(&r).into_iter().map(|x| x as u32).collect()
}

const QNAN: u32 = 0x7fc0_0000;
const SNAN: u32 = 0x7f80_0001;
const NEG_NAN_PAYLOAD: u32 = 0xffc1_2345;

fn is_qnan32(b: u32) -> bool {
    f32::from_bits(b).is_nan() && b & (1 << 22) != 0
}

#[test]
fn float_arithmetic_nan_results_are_quiet() {
    let s = f32::from_bits(SNAN);
    let q = f32::from_bits(QNAN);
    let inf = f32::INFINITY;
    let r = f32_bin(VecOp::Add, &[s, q, inf, 1.0], &[1.0, 2.0, -inf, 2.0]);
    assert!(is_qnan32(r[0]) && is_qnan32(r[1]) && is_qnan32(r[2]), "{r:x?}");
    assert_eq!(f32::from_bits(r[3]), 3.0);
    let r = f32_bin(VecOp::Mul, &[0.0, inf, s, -0.0], &[inf, 0.0, 0.0, 5.0]);
    assert!(r[..3].iter().all(|&x| is_qnan32(x)), "{r:x?}");
    assert_eq!(r[3], (-0.0f32).to_bits());
    let r = f32_bin(VecOp::Div, &[0.0, 1.0, -1.0, s], &[0.0, 0.0, 0.0, 1.0]);
    assert!(is_qnan32(r[0]) && is_qnan32(r[3]));
    assert_eq!((f32::from_bits(r[1]), f32::from_bits(r[2])), (inf, -inf));
    let sq = same(F32, 4, 1, VecOp::Sqrt, vec![f32s(&[-1.0, s, -0.0, 4.0])]).unwrap();
    let sq: Vec<u32> = out_lanes(&sq).into_iter().map(|x| x as u32).collect();
    assert!(is_qnan32(sq[0]) && is_qnan32(sq[1]));
    assert_eq!(sq[2], (-0.0f32).to_bits(), "sqrt(-0) = -0");
    assert_eq!(f32::from_bits(sq[3]), 2.0);
    for op in [VecOp::Floor, VecOp::Ceil, VecOp::Round, VecOp::Trunc] {
        let r = same(F32, 2, 1, op, vec![f32s(&[s, -0.5])]).unwrap();
        let r = out_lanes(&r);
        assert!(is_qnan32(r[0] as u32), "{op:?}");
        // floor(-0.5) = -1, the others -0: the sign is kept
        assert_eq!(r[1] >> 31, 1, "{op:?}");
    }
}

#[test]
fn neg_abs_copysign_are_bit_exact() {
    let n = f32::from_bits(NEG_NAN_PAYLOAD);
    let s = f32::from_bits(SNAN);
    let r = same(F32, 4, 1, VecOp::Neg, vec![f32s(&[n, s, 0.0, -1.5])]).unwrap();
    assert_eq!(out_lanes(&r), vec![0x7fc1_2345, 0xff80_0001, 0x8000_0000, 0x3fc0_0000]);
    let r = same(F32, 4, 1, VecOp::Abs, vec![f32s(&[n, s, -0.0, -1.5])]).unwrap();
    assert_eq!(out_lanes(&r), vec![0x7fc1_2345, 0x7f80_0001, 0, 0x3fc0_0000]);
    let r = f32_bin(VecOp::Copysign, &[s, 1.0, -0.0, 2.0], &[-1.0, n, 1.0, -0.0]);
    assert_eq!(r, vec![0xff80_0001, 0xbf80_0000, 0, 0xc000_0000]);
    // f64 and f16 lanes too
    let r = same(F64, 2, 1, VecOp::Neg, vec![f64s(&[0.0, f64::from_bits(0x7ff0_0000_0000_0001)])]).unwrap();
    assert_eq!(out_lanes(&r), vec![1 << 63, 0xfff0_0000_0000_0001]);
    let r = same(F16, 8, 1, VecOp::Abs, vec![lanes(&[0xfc01, 0x8000, 0xbc00, 0x3c00, 0, 1, 0x8001, 0xffff])])
        .unwrap();
    assert_eq!(out_lanes(&r), vec![0x7c01, 0, 0x3c00, 0x3c00, 0, 1, 1, 0x7fff]);
}

#[test]
fn min_max_forms() {
    let q = f32::from_bits(QNAN);
    let a = [-0.0, 0.0, q, 1.0];
    let b = [0.0, -0.0, 1.0, q];
    let min = f32_bin(VecOp::Min, &a, &b);
    assert_eq!(&min[..2], &[0x8000_0000, 0x8000_0000], "-0 < +0");
    assert!(is_qnan32(min[2]) && is_qnan32(min[3]), "NaN propagates");
    let max = f32_bin(VecOp::Max, &a, &b);
    assert_eq!(&max[..2], &[0, 0]);
    assert!(is_qnan32(max[2]) && is_qnan32(max[3]));
    let mn = f32_bin(VecOp::MinNum, &a, &b);
    assert_eq!(mn, vec![0x8000_0000, 0x8000_0000, 1f32.to_bits(), 1f32.to_bits()], "NaN is missing");
    let mx = f32_bin(VecOp::MaxNum, &[q, 2.0, q, -0.0], &[3.0, q, q, 0.0]);
    assert_eq!(&mx[..2], &[3f32.to_bits(), 2f32.to_bits()]);
    assert!(is_qnan32(mx[2]));
    assert_eq!(mx[3], 0);
    // x86: `a < b ? a : b`, so a NaN or equal pair yields b
    let x = f32_bin(VecOp::MinX86, &a, &b);
    assert_eq!(x[0], 0, "min_x86(-0, +0) = +0 (second operand)");
    assert_eq!(x[1], 0x8000_0000);
    assert_eq!(x[2], 1f32.to_bits());
    assert!(is_qnan32(x[3]));
    let x = f32_bin(VecOp::MaxX86, &[q, 1.0, 2.0, 0.0], &[1.0, q, 1.0, -0.0]);
    assert_eq!(x[0], 1f32.to_bits());
    assert!(is_qnan32(x[1]));
    assert_eq!(x[2], 2f32.to_bits());
    assert_eq!(x[3], 0x8000_0000);
}

#[test]
fn min_num_max_num_treat_signaling_nan_as_missing() {
    let neg_snan = 0xff81_2345u64;
    let a = lanes(&[SNAN as u64, 1f32.to_bits() as u64, SNAN as u64, neg_snan]);
    let b = lanes(&[2f32.to_bits() as u64, neg_snan, QNAN as u64, SNAN as u64]);
    for op in [VecOp::MinNum, VecOp::MaxNum] {
        let r = same(F32, 4, 2, op, vec![a.clone(), b.clone()]).unwrap();
        let r: Vec<u32> = out_lanes(&r).into_iter().map(|x| x as u32).collect();
        assert_eq!(&r[..2], &[2f32.to_bits(), 1f32.to_bits()], "{op:?}: the number wins");
        assert!(is_qnan32(r[2]) && is_qnan32(r[3]), "{op:?}: both NaN give a quiet NaN: {r:x?}");
    }
    let snan64 = 0x7ff0_0000_0000_0001u64;
    let (x, y) = (lanes(&[snan64, 3f64.to_bits()]), lanes(&[(-1f64).to_bits(), snan64]));
    let r = same(F64, 2, 2, VecOp::MinNum, vec![x, y]).unwrap();
    assert_eq!(out_lanes(&r), vec![(-1f64).to_bits(), 3f64.to_bits()]);
}

#[test]
fn denormals_are_kept() {
    let d = f32::from_bits(1);
    let r = f32_bin(VecOp::Add, &[d, d, f32::MIN_POSITIVE, 0.0], &[d, -d, -d, d]);
    assert_eq!(r, vec![2, 0, f32::MIN_POSITIVE.to_bits() - 1, 1]);
    // 1.5 * 2^-149 rounds to even (2^-148), 0.5 * 2^-149 rounds to 0
    let r = f32_bin(VecOp::Mul, &[f32::from_bits(3), d, d, 1e-25], &[0.5, 0.5, 1.5, 1e-25]);
    assert_eq!(r, vec![2, 0, 2, 0]);
    let r =
        same(F64, 2, 2, VecOp::Sub, vec![f64s(&[f64::MIN_POSITIVE, 0.0]), f64s(&[f64::from_bits(1), 0.0])])
            .unwrap();
    assert_eq!(out_lanes(&r), vec![f64::MIN_POSITIVE.to_bits() - 1, 0]);
}

#[test]
fn no_contraction_but_fma_is_fused() {
    // x = 1 + 2^-12: x*x = 1 + 2^-11 + 2^-24 rounds (tie) to 1 + 2^-11
    let x = 1.0 + 2f32.powi(-12);
    let c = -(1.0 + 2f32.powi(-11));
    let prod = f32_bin(VecOp::Mul, &[x, x], &[x, x]);
    let p = f32::from_bits(prod[0]);
    let sum = f32_bin(VecOp::Add, &[p, p], &[c, c]);
    assert_eq!(f32::from_bits(sum[0]), 0.0, "mul then add rounds twice");
    let fma = same(F32, 2, 3, VecOp::Fma, vec![f32s(&[x, x]), f32s(&[x, x]), f32s(&[c, c])]).unwrap();
    assert_eq!(out_f32(&fma)[0], 2f32.powi(-24), "fma rounds once");
    let fma64 = same(
        F64,
        2,
        3,
        VecOp::Fma,
        vec![f64s(&[0.1, f64::INFINITY]), f64s(&[10.0, 0.0]), f64s(&[-1.0, 1.0])],
    )
    .unwrap();
    let l = out_lanes(&fma64);
    assert_eq!(f64::from_bits(l[0]), 0.1f64.mul_add(10.0, -1.0));
    assert!(f64::from_bits(l[1]).is_nan());
}

/// Independent bit-exact IEEE-754 RNE fused multiply-add oracle for 16-bit formats (f16: 5/10,
/// bf16: 8/7) over a 576-bit unsigned integer lattice (`2^(2 * emin_sub)`).
fn exact_fma_16(f: FloatBits, a: u16, b: u16, c: u16) -> Option<u16> {
    #[derive(Clone, Copy)]
    enum Dec {
        NaN,
        Inf(bool),
        Zero(bool),
        Fin { neg: bool, mant: u32, exp: i32 },
    }
    let (exp_bits, man_bits) = match f {
        FloatBits::F16 => (5u32, 10u32),
        FloatBits::B16 => (8u32, 7u32),
        _ => unreachable!(),
    };
    let emax = (1u32 << exp_bits) - 1;
    let bias = (emax >> 1) as i32;
    let emin_sub = 1 - bias - man_bits as i32;
    let dec = |u: u16| -> Dec {
        let neg = (u >> 15) == 1;
        let e = ((u as u32) >> man_bits) & emax;
        let m = (u as u32) & ((1 << man_bits) - 1);
        if e == emax {
            if m == 0 { Dec::Inf(neg) } else { Dec::NaN }
        } else if e == 0 {
            if m == 0 { Dec::Zero(neg) } else { Dec::Fin { neg, mant: m, exp: emin_sub } }
        } else {
            Dec::Fin { neg, mant: m | (1 << man_bits), exp: e as i32 - bias - man_bits as i32 }
        }
    };
    let sign_of = |d: Dec| match d {
        Dec::Inf(s) | Dec::Zero(s) => s,
        Dec::Fin { neg, .. } => neg,
        Dec::NaN => false,
    };
    let (da, db, dc) = (dec(a), dec(b), dec(c));
    if matches!(da, Dec::NaN) || matches!(db, Dec::NaN) || matches!(dc, Dec::NaN) {
        return None;
    }
    if (matches!(da, Dec::Zero(_)) && matches!(db, Dec::Inf(_)))
        || (matches!(da, Dec::Inf(_)) && matches!(db, Dec::Zero(_)))
    {
        return None;
    }
    let sp = sign_of(da) ^ sign_of(db);
    if matches!(da, Dec::Inf(_)) || matches!(db, Dec::Inf(_)) {
        if let Dec::Inf(sc) = dc
            && sc != sp
        {
            return None;
        }
        return Some(((sp as u16) << 15) | ((emax as u16) << man_bits));
    }
    if let Dec::Inf(sc) = dc {
        return Some(((sc as u16) << 15) | ((emax as u16) << man_bits));
    }
    if matches!(da, Dec::Zero(_)) || matches!(db, Dec::Zero(_)) {
        return Some(match dc {
            Dec::Zero(sc) => ((sp && sc) as u16) << 15,
            _ => c,
        });
    }
    let (Dec::Fin { mant: ma, exp: ea, .. }, Dec::Fin { mant: mb, exp: eb, .. }) = (da, db) else {
        unreachable!()
    };
    let base_exp = 2 * emin_sub;
    let put = |val: u64, sh: u32| -> [u64; 9] {
        let mut w = [0u64; 9];
        let idx = (sh / 64) as usize;
        let rem = sh % 64;
        w[idx] = val << rem;
        if rem != 0 {
            w[idx + 1] = val >> (64 - rem);
        }
        w
    };
    let mut mag = put((ma as u64) * (mb as u64), (ea + eb - base_exp) as u32);
    let mut res_neg = sp;
    if let Dec::Fin { neg: sc, mant: mc, exp: ec } = dc {
        let wc = put(mc as u64, (ec - base_exp) as u32);
        if sp == sc {
            let mut carry = 0u128;
            for i in 0..9 {
                let s = (mag[i] as u128) + (wc[i] as u128) + carry;
                mag[i] = s as u64;
                carry = s >> 64;
            }
        } else {
            let cmp = (0..9).rev().map(|i| mag[i].cmp(&wc[i])).find(|o| !o.is_eq());
            let Some(ord) = cmp else {
                return Some(0);
            };
            let (hi, lo) = if ord.is_gt() {
                (mag, wc)
            } else {
                res_neg = sc;
                (wc, mag)
            };
            let mut borrow = 0i128;
            for i in 0..9 {
                let d = (hi[i] as i128) - (lo[i] as i128) - borrow;
                mag[i] = d as u64;
                borrow = i128::from(d < 0);
            }
        }
    }
    let top = (0..9).rev().find(|&i| mag[i] != 0).unwrap();
    let msb = (top as i32) * 64 + (63 - mag[top].leading_zeros() as i32);
    let ue = msb + base_exp;
    let q = ue.max(1 - bias) - man_bits as i32;
    let shift = (q - base_exp) as u32;
    let bit = |k: u32| -> bool {
        let wi = (k / 64) as usize;
        wi < 9 && ((mag[wi] >> (k % 64)) & 1) != 0
    };
    let mut keep = 0u64;
    for b in 0..=(man_bits + 2) {
        if bit(shift + b) {
            keep |= 1u64 << b;
        }
    }
    let half = bit(shift - 1);
    let sticky = {
        let h = shift - 1;
        let wi = (h / 64) as usize;
        let rem = h % 64;
        mag[..wi].iter().any(|&w| w != 0) || (rem > 0 && (mag[wi] & ((1u64 << rem) - 1)) != 0)
    };
    let mut r = keep + u64::from(half && (sticky || (keep & 1) == 1));
    let mut q = q;
    if (r >> (man_bits + 1)) != 0 {
        r >>= 1;
        q += 1;
    }
    let sign_u16 = (res_neg as u16) << 15;
    if r < (1u64 << man_bits) {
        return Some(sign_u16 | (r as u16));
    }
    let biased = q + man_bits as i32 + bias;
    if biased >= emax as i32 {
        return Some(sign_u16 | ((emax as u16) << man_bits));
    }
    Some(sign_u16 | ((biased as u16) << man_bits) | ((r as u16) & ((1 << man_bits) - 1)))
}

#[test]
fn f16_and_bf16_fma_are_single_rounded() {
    let is_qnan16 = |f: FloatBits, u: u16| -> bool {
        let (eb, mb, qbit) = match f {
            FloatBits::F16 => (5u32, 10u32, 1u16 << 9),
            FloatBits::B16 => (8u32, 7u32, 1u16 << 6),
            _ => unreachable!(),
        };
        let emax = (1u16 << eb) - 1;
        ((u >> mb) & emax) == emax && (u & ((1 << mb) - 1)) != 0 && (u & qbit) != 0
    };
    let check_case = |f: FloatBits, a: u16, b: u16, c: u16| {
        let got = stave_ir::simd::float_fma(f, a as u64, b as u64, c as u64).expect("16-bit fma");
        assert!(got <= 0xffff, "{f:?} ({a:#06x}, {b:#06x}, {c:#06x}) -> {got:#x}");
        let got16 = got as u16;
        match exact_fma_16(f, a, b, c) {
            None => assert!(is_qnan16(f, got16), "{f:?} ({a:#06x}, {b:#06x}, {c:#06x}) -> {got16:#06x}"),
            Some(want) => {
                assert_eq!(got16, want, "{f:?} ({a:#06x}, {b:#06x}, {c:#06x})");
                if f == FloatBits::F16 {
                    // Pure i128 cross-check at 2^-48 for finite non-Inf F16 inputs.
                    let to_k = |u: u16| -> Option<(bool, i128)> {
                        let neg = (u >> 15) == 1;
                        let e = (u >> 10) & 0x1f;
                        let m = (u & 0x3ff) as i128;
                        if e == 31 {
                            return None;
                        }
                        let k = if e == 0 { m } else { (m | 1024) << (e - 1) };
                        Some((neg, if neg { -k } else { k }))
                    };
                    if let (Some((sa, ka)), Some((sb, kb)), Some((sc, kc))) = (to_k(a), to_k(b), to_k(c)) {
                        let sum = ka * kb + (kc << 24);
                        if sum == 0 {
                            let want_neg = ka == 0 || kb == 0;
                            let z = if want_neg && (sa ^ sb) && sc { 0x8000 } else { 0x0000 };
                            assert_eq!(got16, z);
                        } else {
                            let expected = stave_ir::arith::round_to_format(
                                sum < 0,
                                sum.unsigned_abs() as u64,
                                -48,
                                5,
                                10,
                            ) as u16;
                            if sum.unsigned_abs() < (1u128 << 64) {
                                assert_eq!(got16, expected);
                            }
                        }
                    }
                }
            }
        }
    };

    // Double-rounding trap in B16: prod = (7 * 2^60) * (73 * 2^59) = 511 * 2^119 sits on the exact
    // halfway threshold between B16::MAX (0x7f7f) and +Inf (0x7f80). Adding c = -2^-133 (261 bits
    // below prod, far past f64's 53 bits) pulls the exact sum strictly below the tie -> 0x7f7f.
    let b16_7_2p60: u16 = ((62 + 127) << 7) | 0x60; // 1.75 * 2^62 = 7 * 2^60
    let b16_73_2p59: u16 = ((65 + 127) << 7) | 0x12; // (64 + 9)/64 * 2^65 = 73 * 2^59
    check_case(FloatBits::B16, b16_7_2p60, b16_73_2p59, 0x0000);
    assert_eq!(
        stave_ir::simd::float_fma(FloatBits::B16, b16_7_2p60 as u64, b16_73_2p59 as u64, 0),
        Some(0x7f80)
    );
    check_case(FloatBits::B16, b16_7_2p60, b16_73_2p59, 0x8001);
    assert_eq!(
        stave_ir::simd::float_fma(FloatBits::B16, b16_7_2p60 as u64, b16_73_2p59 as u64, 0x8001),
        Some(0x7f7f)
    );

    // Double-rounding traps on B16 halfway ties with |z| > 53 bits below |prod|:
    // - 0x3fc0 * 0x3f81 = (1 + 65 * 2^-7) + 2^-8 (odd keep 65, tie at 2^-8); c = -2^-133 -> 0x3fc1.
    // - 0x3fa0 * 0x3f82 = (1 + 34 * 2^-7) + 2^-8 (even keep 34, tie at 2^-8); c = +2^-133 -> 0x3fa3.
    assert_eq!(stave_ir::simd::float_fma(FloatBits::B16, 0x3fc0, 0x3f81, 0x8001), Some(0x3fc1));
    assert_eq!(stave_ir::simd::float_fma(FloatBits::B16, 0x3fa0, 0x3f82, 0x0001), Some(0x3fa3));

    // Power-of-two f64 boundary: prod = 2.0 (0x4000), z = -2^-133 (0x8001) -> s = 2.0 in f64 with
    // all-zero fraction bits and err < 0; nudging s down crosses the exponent boundary cleanly.
    check_case(FloatBits::B16, 0x4000, 0x3f80, 0x8001);
    check_case(FloatBits::B16, 0xc000, 0x3f80, 0x0001);

    // F16 overflow tie: 144 * 455 = 65520 -> +Inf (0x7c00), plus -2^-24 (0x8001) -> 65504 (0x7bff).
    let f16_144: u16 = ((7 + 15) << 10) | (1 << 7); // 1.125 * 128 = 144
    let f16_455: u16 = ((8 + 15) << 10) | ((455 - 256) << 2);
    assert_eq!(stave_ir::simd::float_fma(FloatBits::F16, f16_144 as u64, f16_455 as u64, 0), Some(0x7c00));
    assert_eq!(
        stave_ir::simd::float_fma(FloatBits::F16, f16_144 as u64, f16_455 as u64, 0x8001),
        Some(0x7bff)
    );

    let f16_vals: &[u16] = &[
        0x0000, 0x8000, 0x0001, 0x8001, 0x0002, 0x0003, 0x03ff, 0x83ff, 0x0400, 0x8400, 0x0401, 0x3555,
        0x3800, 0x3bff, 0x3c00, 0xbc00, 0x3c01, 0x3c02, 0x3e00, 0x3d00, 0x4000, 0xc000, f16_144, f16_455,
        0x7bfe, 0x7bff, 0xfbff, 0x7c00, 0xfc00, 0x7c01, 0xfc01, 0x7e00, 0xfe00,
    ];
    for &a in f16_vals {
        for &b in f16_vals {
            for &c in f16_vals {
                check_case(FloatBits::F16, a, b, c);
            }
        }
    }

    let b16_vals: &[u16] = &[
        0x0000,
        0x8000,
        0x0001,
        0x8001,
        0x0002,
        0x007f,
        0x807f,
        0x0080,
        0x8080,
        0x0081,
        0x3f7f,
        0x3f80,
        0xbf80,
        0x3f81,
        0x3f82,
        0x3fa0,
        0x3fc0,
        0x4000,
        0xc000,
        b16_7_2p60,
        b16_73_2p59,
        0x7f7e,
        0x7f7f,
        0xff7f,
        0x7f80,
        0xff80,
        0x7f81,
        0xff81,
        0x7fc0,
        0xffc0,
    ];
    for &a in b16_vals {
        for &b in b16_vals {
            for &c in b16_vals {
                check_case(FloatBits::B16, a, b, c);
            }
        }
    }

    // Interpreter end-to-end check on f16x8 and bf16x8 `vec.fma`.
    let fma_f16 = same(
        F16,
        8,
        3,
        VecOp::Fma,
        vec![
            lanes(&[0x3c01, f16_144 as u64, 0x8000, 0x8000, 0x0000, 0x7c01, 0x3c00, 0x0001]),
            lanes(&[0x3c01, f16_455 as u64, 0x3c00, 0x3c00, 0x7c00, 0x3c00, 0x3c00, 0x8001]),
            lanes(&[0xbc02, 0x8001, 0x8000, 0x0000, 0x3c00, 0x3c00, 0xbc00, 0x0000]),
        ],
    )
    .unwrap();
    let got_f16 = out_lanes(&fma_f16);
    // (1 + 2^-10)^2 - (1 + 2^-9) = 2^-20 (subnormal 16 * 2^-24 = 0x0010 in f16), whereas mul-then-add gives 0.
    assert_eq!(got_f16[0], 0x0010);
    assert_eq!(got_f16[1], 0x7bff);
    assert_eq!(got_f16[2], 0x8000, "-0.0 * 1.0 + -0.0 = -0.0");
    assert_eq!(got_f16[3], 0x0000, "-0.0 * 1.0 + +0.0 = +0.0");
    assert!(is_qnan16(FloatBits::F16, got_f16[4] as u16), "0 * Inf + 1 = qNaN");
    assert!(is_qnan16(FloatBits::F16, got_f16[5] as u16), "sNaN quieted");
    assert_eq!(got_f16[6], 0x0000, "1.0 * 1.0 + -1.0 = +0.0");
    assert_eq!(got_f16[7], 0x8000, "-2^-48 + +0.0 underflows to -0.0");

    let b16 = TypeKey::Float(FloatBits::B16);
    let fma_b16 = same(
        b16,
        8,
        3,
        VecOp::Fma,
        vec![
            lanes(&[0x3fc0, 0x3fa0, b16_7_2p60 as u64, 0x8000, 0x8000, 0x7f80, 0x7f81, 0x3f81]),
            lanes(&[0x3f81, 0x3f82, b16_73_2p59 as u64, 0x3f80, 0x3f80, 0x4000, 0x3f80, 0x3f81]),
            lanes(&[0x8001, 0x0001, 0x8001, 0x8000, 0x0000, 0xff80, 0x3f80, 0xbf82]),
        ],
    )
    .unwrap();
    let got_b16 = out_lanes(&fma_b16);
    assert_eq!(got_b16[0], 0x3fc1);
    assert_eq!(got_b16[1], 0x3fa3);
    assert_eq!(got_b16[2], 0x7f7f);
    assert_eq!(got_b16[3], 0x8000);
    assert_eq!(got_b16[4], 0x0000);
    assert!(is_qnan16(FloatBits::B16, got_b16[5] as u16), "+Inf * 2 + -Inf = qNaN");
    assert!(is_qnan16(FloatBits::B16, got_b16[6] as u16), "sNaN quieted");
    // (1 + 2^-7)^2 - (1 + 2^-6) = 2^-14 (0x3880 in bf16)
    assert_eq!(got_b16[7], 0x3880);
}

#[test]
fn round_is_ties_to_even() {
    let r = same(F32, 8, 1, VecOp::Round, vec![f32s(&[0.5, 1.5, 2.5, -2.5, -0.5, 3.7, -3.2, 1e30])]).unwrap();
    assert_eq!(out_f32(&r), vec![0.0, 2.0, 2.0, -2.0, -0.0, 4.0, -3.0, 1e30]);
    assert_eq!(out_lanes(&r)[4], 0x8000_0000);
    let f = same(F64, 4, 1, VecOp::Floor, vec![f64s(&[-0.5, 0.5, -1.0, 2.9])]).unwrap();
    assert_eq!(out_lanes(&f).into_iter().map(f64::from_bits).collect::<Vec<_>>(), vec![-1.0, 0.0, -1.0, 2.0]);
}

#[test]
fn reduction_tree_and_ordered_sum() {
    let v = f32s(&[1e8, 1.0, -1e8, 1.0]);
    let tree = one(
        |m| {
            let k = vk(m, F32, 4);
            let t = m.types.intern(k);
            let f = m.types.f32();
            (vec![t], Some(f), vec![])
        },
        VecOp::ReduceAdd,
        vec![v.clone()],
    )
    .unwrap();
    // lanes (0, 2) and (1, 3) first: (1e8 - 1e8) + (1 + 1)
    assert_eq!(tree.as_f32(), Some(2.0));
    let ordered = one(
        |m| {
            let k = vk(m, F32, 4);
            let t = m.types.intern(k);
            let f = m.types.f32();
            (vec![t, f], Some(f), vec![])
        },
        VecOp::ReduceAddOrdered,
        vec![v, Val::f32(0.0)],
    )
    .unwrap();
    // ((0 + 1e8) + 1) + -1e8 + 1 = 1 (the + 1 is lost)
    assert_eq!(ordered.as_f32(), Some(1.0));
    // 8 lanes: (0,4) (1,5) (2,6) (3,7), then (0,2) (1,3), then (0,1)
    let eight: Vec<f32> = vec![1e8, 1.0, 1.0, 1.0, -1e8, 1.0, 1.0, 1.0];
    let r = one(
        |m| {
            let k = vk(m, F32, 8);
            let t = m.types.intern(k);
            let f = m.types.f32();
            (vec![t], Some(f), vec![])
        },
        VecOp::ReduceAdd,
        vec![f32s(&eight)],
    )
    .unwrap();
    assert_eq!(r.as_f32(), Some(6.0));
}

fn reduce(lane: TypeKey, n: u8, op: VecOp, v: Vec<u64>) -> u64 {
    one(
        |m| {
            let k = vk(m, lane.clone(), n);
            let t = m.types.intern(k);
            let l = m.types.intern(lane.clone());
            (vec![t], Some(l), vec![])
        },
        op,
        vec![lanes(&v)],
    )
    .unwrap()
    .bits()
    .unwrap()
}

#[test]
fn int_reductions_wrap() {
    let i8t = int(true, 8);
    let v: Vec<u64> = [127i64, 1, -128, -1].iter().map(|&x| x as u64).collect();
    assert_eq!(reduce(i8t.clone(), 4, VecOp::ReduceAddWrap, v.clone()) as i64, -1);
    assert_eq!(reduce(i8t.clone(), 4, VecOp::ReduceMin, v.clone()) as i64, -128);
    assert_eq!(reduce(i8t.clone(), 4, VecOp::ReduceMax, v.clone()) as i64, 127);
    let u = int(false, 16);
    assert_eq!(reduce(u.clone(), 2, VecOp::ReduceAddWrap, vec![0xffff, 2]), 1);
    assert_eq!(
        reduce(u.clone(), 4, VecOp::ReduceAnd, vec![0xff0f, 0x0fff, 0xffff, 0xf0ff]),
        0x000f & 0x00ff & 0x0f0f
    );
    assert_eq!(reduce(u, 4, VecOp::ReduceOr, vec![1, 2, 4, 0x8000]), 0x8007);
}

/// Every lane type and every lane count from 2 to 64: splat, add, reduce, compare, to_bits.
#[test]
fn every_lane_count() {
    let lanes_t = [
        int(true, 8),
        int(false, 8),
        int(true, 16),
        int(false, 16),
        int(true, 32),
        int(false, 32),
        int(true, 64),
        int(false, 64),
        F32,
        F64,
    ];
    for lane in lanes_t {
        for n in [2u8, 4, 8, 16, 32, 64] {
            let mut m = Module::new();
            let l = m.types.intern(lane.clone());
            let k = vk(&mut m, lane.clone(), n);
            let v = m.types.intern(k);
            let bits = match &lane {
                TypeKey::Int { bits, .. } => bits.width(),
                TypeKey::Float(f) => f.width(),
                _ => 0,
            };
            let mt = m.types.intern(mk(bits, n));
            let ut = m.types.u64();
            let float = matches!(lane, TypeKey::Float(_));
            let (splat, add, red, lt, tb) = (
                Op::Vec(VecOp::Splat),
                Op::Vec(if float { VecOp::Add } else { VecOp::AddWrap }),
                Op::Vec(if float { VecOp::ReduceAdd } else { VecOp::ReduceAddWrap }),
                Op::Vec(VecOp::Lt),
                Op::Vec(VecOp::ToBits),
            );
            let tbt = match n {
                2..=8 => m.types.u8(),
                16 => m.types.u16(),
                32 => m.types.u32(),
                _ => ut,
            };
            let tup = m.types.tuple(vec![l, tbt]);
            let f = define(&mut m, &[0], "t.f", &[l], Some(tup), |b, _| {
                let x = b.param(0).unwrap();
                let s = b.op(splat, v, &[x.into()]);
                let s2 = b.op(add, v, &[s.into(), s.into()]);
                let r = b.op(red, l, &[s2.into()]);
                let c = b.op(lt, mt, &[s.into(), s2.into()]);
                let bits = b.op(tb, tbt, &[c.into()]);
                let t = b.op(Op::Make, tup, &[r.into(), bits.into()]);
                b.ret(Some(t.into()));
            });
            verify_module(&m).unwrap_or_else(|e| panic!("{lane:?} x{n}: {e:?}"));
            let arg = if float { if bits == 32 { Val::f32(1.0) } else { Val::f64(1.0) } } else { Val::S(1) };
            let out = ret_val(run(&m, f, vec![arg]));
            let fs = out.fields().unwrap();
            let want = 2 * n as u64;
            let got = match (float, bits) {
                (true, 32) => fs[0].as_f32().unwrap() as u64,
                (true, _) => fs[0].as_f64().unwrap() as u64,
                _ => fs[0].bits().unwrap() & if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 },
            };
            let wrapped = if !float && bits < 64 { want & ((1u64 << bits) - 1) } else { want };
            assert_eq!(got, wrapped, "{lane:?} x{n}");
            let all = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
            assert_eq!(fs[1].bits(), Some(all), "{lane:?} x{n}: to_bits");
        }
    }
}

fn i32x4(m: &mut Module) -> TypeId {
    let k = vk(m, int(true, 32), 4);
    m.types.intern(k)
}

fn ival(v: &Val) -> Vec<i64> {
    out_lanes(v).into_iter().map(|x| x as i64).collect()
}

fn ilanes(v: &[i64]) -> Val {
    lanes(&v.iter().map(|&x| x as u64).collect::<Vec<_>>())
}

#[test]
fn int_wrap_saturate_trap() {
    let min = i32::MIN as i64;
    let max = i32::MAX as i64;
    let a = ilanes(&[max, min, -1, 7]);
    let b = ilanes(&[1, -1, min, -2]);
    let w = same(int(true, 32), 4, 2, VecOp::AddWrap, vec![a.clone(), b.clone()]).unwrap();
    assert_eq!(ival(&w), vec![min, max, max, 5]);
    let s = same(int(true, 32), 4, 2, VecOp::AddSat, vec![a.clone(), b.clone()]).unwrap();
    assert_eq!(ival(&s), vec![max, min, min, 5]);
    let s = same(int(true, 32), 4, 2, VecOp::SubSat, vec![a.clone(), b.clone()]).unwrap();
    assert_eq!(ival(&s), vec![max - 1, min + 1, max, 9]);
    let m = same(int(true, 32), 4, 2, VecOp::MulWrap, vec![a.clone(), b.clone()]).unwrap();
    assert_eq!(ival(&m), vec![max, min, min, -14]);
    let u = same(int(false, 8), 4, 2, VecOp::AddSat, vec![lanes(&[250, 1, 0, 255]), lanes(&[10, 2, 0, 255])])
        .unwrap();
    assert_eq!(out_lanes(&u), vec![255, 3, 0, 255]);
    let u = same(int(false, 8), 4, 2, VecOp::SubSat, vec![lanes(&[1, 5, 0, 255]), lanes(&[2, 2, 0, 255])])
        .unwrap();
    assert_eq!(out_lanes(&u), vec![0, 3, 0, 0]);
    let abs = same(int(true, 32), 4, 1, VecOp::AbsWrap, vec![ilanes(&[min, -5, 0, max])]).unwrap();
    assert_eq!(ival(&abs), vec![min, 5, 0, max]);
    // division: MIN / -1 traps Overflow, a zero divisor traps DivByZero
    let d = same(int(true, 32), 4, 2, VecOp::DivLanes, vec![ilanes(&[7, -7, min, 1]), ilanes(&[2, 2, 3, 1])])
        .unwrap();
    assert_eq!(ival(&d), vec![3, -3, min / 3, 1]);
    let d = same(int(true, 32), 4, 2, VecOp::DivLanes, vec![ilanes(&[1, min, 1, 1]), ilanes(&[1, -1, 1, 1])]);
    assert_eq!(d, Err(PanicKind::Overflow));
    let d = same(int(true, 32), 4, 2, VecOp::DivLanes, vec![ilanes(&[1, 1, 1, 1]), ilanes(&[1, 1, 0, 1])]);
    assert_eq!(d, Err(PanicKind::DivByZero));
    let mut m = Module::new();
    let t = i32x4(&mut m);
    let dc = Op::Vec(VecOp::DivConst);
    let f = define(&mut m, &[0], "t.f", &[t], Some(t), |b, _| {
        let x = b.param(0).unwrap();
        let k = b.int(-3);
        let r = b.op(dc, t, &[x.into(), k]);
        b.ret(Some(r.into()));
    });
    verify_module(&m).unwrap();
    assert_eq!(ival(&ret_val(run(&m, f, vec![ilanes(&[9, -9, 10, min])]))), vec![-3, 3, -3, min / -3]);
}

#[test]
fn mul_hi_is_the_high_half() {
    let min = i32::MIN as i64;
    let max = i32::MAX as i64;
    let h = same(
        int(true, 32),
        4,
        2,
        VecOp::MulHi,
        vec![ilanes(&[min, min, -1, max]), ilanes(&[min, max, 1, max])],
    )
    .unwrap();
    assert_eq!(ival(&h), vec![1 << 30, (min * max) >> 32, -1, (max * max) >> 32]);
    let u = same(int(false, 8), 4, 2, VecOp::MulHi, vec![lanes(&[255, 255, 16, 0]), lanes(&[255, 2, 16, 9])])
        .unwrap();
    assert_eq!(out_lanes(&u), vec![254, 1, 1, 0]);
    let u =
        same(int(false, 64), 2, 2, VecOp::MulHi, vec![lanes(&[u64::MAX, 1 << 63]), lanes(&[u64::MAX, 4])])
            .unwrap();
    assert_eq!(out_lanes(&u), vec![u64::MAX - 1, 2]);
    let s = same(int(true, 64), 2, 2, VecOp::MulHi, vec![ilanes(&[i64::MIN, -1]), ilanes(&[i64::MIN, 1])])
        .unwrap();
    assert_eq!(ival(&s), vec![1 << 62, -1]);
}

#[test]
fn checked_ops_yield_option() {
    let res = |op: VecOp, a: Vec<i64>, b: Vec<i64>| {
        one(
            |m| {
                let t = i32x4(m);
                let o = option(m, t);
                (vec![t, t], Some(o), vec![])
            },
            op,
            vec![ilanes(&a), ilanes(&b)],
        )
        .unwrap()
    };
    let ok = res(VecOp::CheckedAdd, vec![1, 2, 3, 4], vec![1, 1, 1, 1]);
    assert_eq!(ok.fields().unwrap()[0], Val::S(1));
    assert_eq!(ival(&ok.fields().unwrap()[1]), vec![2, 3, 4, 5]);
    let bad = res(VecOp::CheckedAdd, vec![i32::MAX as i64, 0, 0, 0], vec![1, 0, 0, 0]);
    assert_eq!(bad.fields().unwrap(), &[Val::S(0)]);
    let bad = res(VecOp::CheckedSub, vec![0, i32::MIN as i64, 0, 0], vec![0, 1, 0, 0]);
    assert_eq!(bad.fields().unwrap(), &[Val::S(0)]);
    let bad = res(VecOp::CheckedMul, vec![0, 0, 65536, 0], vec![0, 0, 65536, 0]);
    assert_eq!(bad.fields().unwrap(), &[Val::S(0)]);
}

#[test]
fn shifts_trap_or_mask() {
    let u32k = int(false, 32);
    let a = lanes(&[1, 2, 3, 0x8000_0000]);
    let ok = same(u32k.clone(), 4, 2, VecOp::Shl, vec![a.clone(), lanes(&[0, 1, 31, 1])]).unwrap();
    assert_eq!(out_lanes(&ok), vec![1, 4, 0x8000_0000, 0]);
    let trap = same(u32k.clone(), 4, 2, VecOp::Shl, vec![a.clone(), lanes(&[0, 1, 32, 1])]);
    assert_eq!(trap, Err(PanicKind::Overflow));
    let wrap = same(u32k.clone(), 4, 2, VecOp::ShlWrap, vec![a.clone(), lanes(&[32, 33, 63, 1])]).unwrap();
    assert_eq!(out_lanes(&wrap), vec![1, 4, 0x8000_0000, 0]);
}

#[test]
fn shift_by_scalar_constant() {
    let mut m = Module::new();
    let t = i32x4(&mut m);
    let shr = Op::Vec(VecOp::Shr);
    let f = define(&mut m, &[0], "t.f", &[t], Some(t), |b, _| {
        let x = b.param(0).unwrap();
        let k = b.int(2);
        let r = b.op(shr, t, &[x.into(), k]);
        b.ret(Some(r.into()));
    });
    verify_module(&m).unwrap();
    let r = ret_val(run(&m, f, vec![ilanes(&[-8, 8, i32::MIN as i64, -1])]));
    assert_eq!(ival(&r), vec![-2, 2, i32::MIN as i64 / 4, -1]);
}

#[test]
fn compares_and_masks() {
    let q = f32::from_bits(QNAN);
    let r = one(
        |m| {
            let k = vk(m, F32, 4);
            let t = m.types.intern(k);
            let mt = m.types.intern(mk(32, 4));
            (vec![t, t], Some(mt), vec![])
        },
        VecOp::Ne,
        vec![f32s(&[q, 1.0, 0.0, 2.0]), f32s(&[q, 1.0, -0.0, 3.0])],
    )
    .unwrap();
    assert_eq!(out_lanes(&r), vec![1, 0, 0, 1], "unordered: only ne holds; -0 == +0");
    let r = one(
        |m| {
            let k = vk(m, F32, 4);
            let t = m.types.intern(k);
            let mt = m.types.intern(mk(32, 4));
            (vec![t, t], Some(mt), vec![])
        },
        VecOp::Lt,
        vec![f32s(&[q, 1.0, -1.0, 2.0]), f32s(&[0.0, q, 0.0, 3.0])],
    )
    .unwrap();
    assert_eq!(out_lanes(&r), vec![0, 0, 1, 1]);
    // unsigned vs signed compare of the same bits
    let cmp = |signed: bool| {
        one(
            |m| {
                let k = vk(m, int(signed, 8), 2);
                let t = m.types.intern(k);
                let mt = m.types.intern(mk(8, 2));
                (vec![t, t], Some(mt), vec![])
            },
            VecOp::Lt,
            vec![lanes(&[if signed { u64::MAX } else { 255 }, 1]), lanes(&[1, 2])],
        )
        .unwrap()
    };
    assert_eq!(out_lanes(&cmp(true)), vec![1, 1]);
    assert_eq!(out_lanes(&cmp(false)), vec![0, 1]);
}

/// A function over one `mask32x8` param running mask op `op` (`extra` builds more operands).
fn mask_fn(op: VecOp, res: impl FnOnce(&mut Module) -> TypeId, args: Vec<Val>, extra: usize) -> Val {
    one(
        |m| {
            let mt = m.types.intern(mk(32, 8));
            let r = res(m);
            (vec![mt; extra], Some(r), vec![])
        },
        op,
        args,
    )
    .unwrap()
}

fn bools(v: &[u8]) -> Val {
    Val::agg(v.iter().map(|&x| Val::bool(x != 0)).collect())
}

#[test]
fn mask_ops() {
    let a = bools(&[1, 0, 1, 0, 1, 1, 0, 0]);
    let b = bools(&[1, 1, 0, 0, 0, 1, 1, 0]);
    let mt = |m: &mut Module| m.types.intern(mk(32, 8));
    assert_eq!(
        out_lanes(&mask_fn(VecOp::MaskAnd, mt, vec![a.clone(), b.clone()], 2)),
        vec![1, 0, 0, 0, 0, 1, 0, 0]
    );
    assert_eq!(
        out_lanes(&mask_fn(VecOp::MaskOr, mt, vec![a.clone(), b.clone()], 2)),
        vec![1, 1, 1, 0, 1, 1, 1, 0]
    );
    assert_eq!(
        out_lanes(&mask_fn(VecOp::MaskXor, mt, vec![a.clone(), b.clone()], 2)),
        vec![0, 1, 1, 0, 1, 0, 1, 0]
    );
    assert_eq!(out_lanes(&mask_fn(VecOp::MaskNot, mt, vec![a.clone()], 1)), vec![0, 1, 0, 1, 0, 0, 1, 1]);
    let bits = mask_fn(VecOp::ToBits, |m| m.types.u8(), vec![a.clone()], 1);
    assert_eq!(bits.bits(), Some(0b0011_0101));
    let v = mask_fn(
        VecOp::ToVec,
        |m| {
            let k = vk(m, int(true, 32), 8);
            m.types.intern(k)
        },
        vec![a.clone()],
        1,
    );
    assert_eq!(ival(&v), vec![-1, 0, -1, 0, -1, -1, 0, 0]);
    let v = mask_fn(
        VecOp::ToVec,
        |m| {
            let k = vk(m, int(false, 32), 8);
            m.types.intern(k)
        },
        vec![a.clone()],
        1,
    );
    assert_eq!(out_lanes(&v)[0], 0xffff_ffff);
    let w = mask_fn(VecOp::Rewiden, |m| m.types.intern(mk(8, 8)), vec![a.clone()], 1);
    assert_eq!(out_lanes(&w), out_lanes(&a));
    for (op, want) in [(VecOp::MaskAll, 1), (VecOp::MaskNone, 0)] {
        let r = mask_fn(op, mt, vec![], 0);
        assert_eq!(out_lanes(&r), vec![want; 8]);
    }
    for k in [0u64, 3, 8, 9, u64::MAX] {
        let r = one(
            |m| {
                let us = m.types.usize();
                let mt = m.types.intern(mk(32, 8));
                (vec![us], Some(mt), vec![])
            },
            VecOp::FirstN,
            vec![Val::S(k)],
        )
        .unwrap();
        let got = out_lanes(&r).iter().filter(|&&x| x == 1).count() as u64;
        assert_eq!(got, k.min(8), "first_n({k})");
    }
}

#[test]
fn select_is_bit_exact() {
    let r = one(
        |m| {
            let mt = m.types.intern(mk(32, 4));
            let k = vk(m, F32, 4);
            let t = m.types.intern(k);
            (vec![mt, t, t], Some(t), vec![])
        },
        VecOp::Select,
        vec![
            bools(&[1, 0, 1, 0]),
            lanes(&[SNAN as u64, 1, NEG_NAN_PAYLOAD as u64, 2]),
            lanes(&[5, QNAN as u64, 6, SNAN as u64]),
        ],
    )
    .unwrap();
    assert_eq!(out_lanes(&r), vec![SNAN as u64, QNAN as u64, NEG_NAN_PAYLOAD as u64, SNAN as u64]);
}

#[test]
fn shapes() {
    // permute
    let mut m = Module::new();
    let t = i32x4(&mut m);
    let p = Op::Vec(VecOp::Permute);
    let f = define(&mut m, &[0], "t.f", &[t], Some(t), |b, _| {
        let x = b.param(0).unwrap();
        let ks: Vec<Operand> = [3, 3, 0, 1].iter().map(|&k| b.int(k)).collect();
        let mut ops = vec![x.into()];
        ops.extend(ks);
        let r = b.op(p, t, &ops);
        b.ret(Some(r.into()));
    });
    verify_module(&m).unwrap();
    assert_eq!(ival(&ret_val(run(&m, f, vec![ilanes(&[10, 11, 12, 13])]))), vec![13, 13, 10, 11]);
    // lookup: out-of-range index → 0
    let r = one(
        |m| {
            let k = vk(m, int(false, 8), 4);
            let t = m.types.intern(k);
            (vec![t, t], Some(t), vec![])
        },
        VecOp::Lookup,
        vec![lanes(&[7, 8, 9, 10]), lanes(&[3, 4, 0, 255])],
    )
    .unwrap();
    assert_eq!(out_lanes(&r), vec![10, 0, 7, 0]);
    // compress / expand
    let ce = |op| {
        one(
            |m| {
                let t = i32x4(m);
                let mt = m.types.intern(mk(32, 4));
                (vec![t, mt], Some(t), vec![])
            },
            op,
            vec![ilanes(&[1, 2, 3, 4]), bools(&[0, 1, 0, 1])],
        )
        .unwrap()
    };
    assert_eq!(ival(&ce(VecOp::Compress)), vec![2, 4, 0, 0]);
    assert_eq!(ival(&ce(VecOp::Expand)), vec![0, 1, 0, 2]);
    // widen / narrow
    let w = |op| {
        one(
            |m| {
                let k = vk(m, int(true, 16), 4);
                let t = m.types.intern(k);
                let k2 = vk(m, int(true, 32), 2);
                let r = m.types.intern(k2);
                (vec![t], Some(r), vec![])
            },
            op,
            vec![ilanes(&[-1, 2, -32768, 32767])],
        )
        .unwrap()
    };
    assert_eq!(ival(&w(VecOp::WidenLo)), vec![-1, 2]);
    assert_eq!(ival(&w(VecOp::WidenHi)), vec![-32768, 32767]);
    let nar = |op| {
        one(
            |m| {
                let k = vk(m, int(true, 32), 2);
                let t = m.types.intern(k);
                let k2 = vk(m, int(true, 16), 4);
                let r = m.types.intern(k2);
                (vec![t, t], Some(r), vec![])
            },
            op,
            vec![ilanes(&[70000, -1]), ilanes(&[-70000, 5])],
        )
        .unwrap()
    };
    assert_eq!(ival(&nar(VecOp::NarrowSat)), vec![32767, -1, -32768, 5]);
    assert_eq!(ival(&nar(VecOp::NarrowWrap)), vec![4464, -1, -4464, 5]);
    // bitcast: f32 lanes to u32 lanes and u8 lanes
    let bc = one(
        |m| {
            let k = vk(m, F32, 2);
            let t = m.types.intern(k);
            let k2 = vk(m, int(false, 8), 8);
            let r = m.types.intern(k2);
            (vec![t], Some(r), vec![])
        },
        VecOp::Bitcast,
        vec![f32s(&[1.0, -0.0])],
    )
    .unwrap();
    assert_eq!(out_lanes(&bc), vec![0, 0, 0x80, 0x3f, 0, 0, 0, 0x80]);
    // split / join
    let sp = one(
        |m| {
            let t = i32x4(m);
            let k = vk(m, int(true, 32), 2);
            let h = m.types.intern(k);
            let tup = m.types.tuple(vec![h, h]);
            (vec![t], Some(tup), vec![])
        },
        VecOp::Split,
        vec![ilanes(&[1, 2, 3, 4])],
    )
    .unwrap();
    assert_eq!(ival(&sp.fields().unwrap()[1]), vec![3, 4]);
    let j = one(
        |m| {
            let t = i32x4(m);
            let k = vk(m, int(true, 32), 2);
            let h = m.types.intern(k);
            (vec![h, h], Some(t), vec![])
        },
        VecOp::Join,
        vec![ilanes(&[1, 2]), ilanes(&[3, 4])],
    )
    .unwrap();
    assert_eq!(ival(&j), vec![1, 2, 3, 4]);
    // scan_add_wrap / scan_add
    let s = same(int(false, 8), 4, 1, VecOp::ScanAddWrap, vec![lanes(&[200, 50, 10, 1])]).unwrap();
    assert_eq!(out_lanes(&s), vec![200, 250, 4, 5]);
    let s = same(F32, 4, 1, VecOp::ScanAdd, vec![f32s(&[1e8, 1.0, -1e8, 1.0])]).unwrap();
    assert_eq!(out_f32(&s), vec![1e8, 1e8, 0.0, 1.0]);
    // popcount / clz / not / andnot
    let pc = same(int(false, 16), 2, 1, VecOp::Popcount, vec![lanes(&[0xffff, 0x0101])]).unwrap();
    assert_eq!(out_lanes(&pc), vec![16, 2]);
    let cz = same(int(false, 16), 2, 1, VecOp::Clz, vec![lanes(&[0, 1])]).unwrap();
    assert_eq!(out_lanes(&cz), vec![16, 15]);
    let an =
        same(int(false, 8), 2, 2, VecOp::Andnot, vec![lanes(&[0xff, 0x0f]), lanes(&[0x0f, 0xff])]).unwrap();
    assert_eq!(out_lanes(&an), vec![0xf0, 0]);
}

#[test]
fn lane_casts() {
    let cast = |kind: CastKind, from: TypeKey, to: TypeKey, n: u8, v: Val, try_: bool| {
        one(
            |m| {
                let a = vk(m, from.clone(), n);
                let at = m.types.intern(a);
                let b = vk(m, to.clone(), n);
                let bt = m.types.intern(b);
                let r = if try_ { option(m, bt) } else { bt };
                (vec![at], Some(r), vec![])
            },
            VecOp::Cast(kind),
            vec![v],
        )
        .unwrap()
    };
    let q = f32::from_bits(QNAN);
    let r = cast(CastKind::Sat, F32, int(true, 32), 4, f32s(&[q, 1e10, -1e10, -1.9]), false);
    assert_eq!(ival(&r), vec![0, i32::MAX as i64, i32::MIN as i64, -1], "NaN → 0, saturate, truncate");
    let r = cast(CastKind::Exact, int(true, 32), F64, 2, ilanes(&[i32::MIN as i64, -1]), false);
    assert_eq!(
        out_lanes(&r).into_iter().map(f64::from_bits).collect::<Vec<_>>(),
        vec![i32::MIN as f64, -1.0]
    );
    let r = cast(CastKind::Round, int(true, 32), F32, 2, ilanes(&[16_777_217, -16_777_219]), false);
    assert_eq!(out_f32(&r), vec![16_777_216.0, -16_777_220.0], "nearest even");
    let r = cast(CastKind::Try, F32, int(true, 32), 2, f32s(&[1.0, 2.0]), true);
    assert_eq!(r.fields().unwrap()[0], Val::S(1));
    let r = cast(CastKind::Try, F32, int(true, 32), 2, f32s(&[1.0, 2.5]), true);
    assert_eq!(r.fields().unwrap(), &[Val::S(0)]);
    let r = cast(CastKind::Round, F32, F16, 2, f32s(&[1.0, 65520.0]), false);
    assert_eq!(out_lanes(&r), vec![0x3c00, 0x7c00], "rounds to inf past f16 max");
    let r = cast(CastKind::Wrap, int(true, 32), int(false, 8), 2, ilanes(&[257, -1]), false);
    assert_eq!(out_lanes(&r), vec![1, 255]);
    // a float cast to its own type is a bit copy: signaling NaNs keep their bits
    let nans32 = [SNAN as u64, 0xff81_2345, QNAN as u64, 1.5f32.to_bits() as u64];
    let nans64 = [0x7ff0_0000_0000_0001, 0xfff0_0000_0001_2345];
    for kind in [CastKind::Exact, CastKind::Round, CastKind::Try] {
        let try_ = kind == CastKind::Try;
        for (ty, n, v) in [(F32, 4, &nans32[..]), (F64, 2, &nans64[..])] {
            let r = cast(kind, ty.clone(), ty, n, lanes(v), try_);
            let r = if try_ { r.fields().unwrap()[1].clone() } else { r };
            assert_eq!(out_lanes(&r), v, "{kind:?}");
        }
    }
    let f32_ = stave_ir::arith::CastTy::Float(FloatBits::F32);
    for kind in [CastKind::Exact, CastKind::Round, CastKind::Try] {
        assert_eq!(
            stave_ir::arith::convert(kind, f32_, f32_, SNAN as u64),
            Some(SNAN as u64),
            "scalar {kind:?}"
        );
    }
}

/// Runs `f(slice, extra..)` over a `u32` slice of `data`; returns the outcome and the slice after.
fn run_slice(m: &Module, f: stave_ir::FuncId, data: &[u32], extra: Vec<Val>) -> (Outcome, Vec<u32>) {
    let mut it = Interp::new(m, host(), Config::default()).expect("verify");
    let a = it.mem.alloc((data.len() as u64 * 4).max(4), 4).unwrap();
    for (k, &x) in data.iter().enumerate() {
        it.mem.write_uint(a + 4 * k as u64, 4, x as u64).unwrap();
    }
    let mut args = vec![Val::Pair(a, data.len() as u64)];
    args.extend(extra);
    let o = it.run(f, args).expect("run");
    let after = (0..data.len()).map(|k| it.mem.read_uint(a + 4 * k as u64, 4).unwrap() as u32).collect();
    (o, after)
}

/// `f(s: &mut [u32], i: usize, m: mask32x4)` performing a vector memory op `op` at `i`, with a
/// `check.bounds i (sub.sat len 3)` first when `checked`. Loads return the vector; stores store
/// lanes `100..104`.
fn mem_fn(op: VecOp, checked: bool) -> (Module, stave_ir::FuncId) {
    let mut m = Module::new();
    let u = m.types.u32();
    let sl = m.types.slice(u);
    let rs = m.types.ref_(true, sl);
    let us = m.types.usize();
    let mt = m.types.intern(mk(32, 4));
    let k = vk(&mut m, int(false, 32), 4);
    let v = m.types.intern(k);
    let o = Op::Vec(op);
    let splat = Op::Vec(VecOp::Splat);
    let ret = if op.is_store() { None } else { Some(v) };
    let f = define(&mut m, &[0], "t.f", &[rs, us, mt], ret, |b, _| {
        let (s, i, mk_) = (b.param(0).unwrap(), b.param(1).unwrap(), b.param(2).unwrap());
        if checked {
            let n = b.op(Op::SliceLen, us, &[s.into()]);
            let three = b.int(3);
            let lim = b.op(Op::SubSat, us, &[n.into(), three]);
            b.bounds_check(i, lim);
        }
        let masked = matches!(op, VecOp::LoadMasked | VecOp::StoreMasked);
        if op.is_store() {
            let c = b.int(100);
            let x = b.op(splat, v, &[c]);
            let mut ops: Vec<Operand> = vec![s.into(), i.into(), x.into()];
            if masked {
                ops.push(mk_.into());
            }
            b.inst(o, None, &ops);
            b.ret(None);
        } else {
            let mut ops: Vec<Operand> = vec![s.into(), i.into()];
            if masked {
                ops.push(mk_.into());
            }
            let r = b.op(o, v, &ops);
            b.ret(Some(r.into()));
        }
    });
    (m, f)
}

fn trap_kind(o: &Outcome) -> Option<PanicKind> {
    match o {
        Outcome::Trap(t) => Some(t.kind),
        _ => None,
    }
}

#[test]
fn load_store_bounds() {
    let data: Vec<u32> = (0..6).collect();
    let all = bools(&[1, 1, 1, 1]);
    let (m, f) = mem_fn(VecOp::Load, true);
    stave_ir::bounds::audit(&m).expect("checked load is guarded");
    for i in 0..=6u64 {
        let (o, _) = run_slice(&m, f, &data, vec![Val::S(i), all.clone()]);
        if i + 4 <= 6 {
            let want: Vec<u64> = (i..i + 4).collect();
            assert_eq!(out_lanes(&ret_val(o)), want, "load at {i}");
        } else {
            assert_eq!(trap_kind(&o), Some(PanicKind::Bounds), "load at {i}");
        }
    }
    let (o, _) = run_slice(&m, f, &data, vec![Val::S(u64::MAX), all.clone()]);
    assert_eq!(trap_kind(&o), Some(PanicKind::Bounds), "huge index");
    let (m, f) = mem_fn(VecOp::Store, true);
    let (o, after) = run_slice(&m, f, &data, vec![Val::S(2), all.clone()]);
    assert_eq!(o, Outcome::Return(None));
    assert_eq!(after, vec![0, 1, 100, 100, 100, 100]);
    let (o, after) = run_slice(&m, f, &data, vec![Val::S(3), all.clone()]);
    assert_eq!(trap_kind(&o), Some(PanicKind::Bounds));
    assert_eq!(after, data, "nothing written on a trap");
    // without the check the audit reports the access
    let (m, _) = mem_fn(VecOp::Load, false);
    let bad = stave_ir::bounds::audit(&m).unwrap_err();
    assert_eq!(bad[0].kind, stave_ir::bounds::AccessKind::Vector);
}

#[test]
fn masked_forms_check_active_lanes_only() {
    let data: Vec<u32> = (0..6).collect();
    let (m, f) = mem_fn(VecOp::LoadMasked, false);
    stave_ir::bounds::audit(&m).expect("masked forms check themselves");
    // at 4: lanes 0, 1 in range; inactive lanes read 0 and are never touched
    let (o, _) = run_slice(&m, f, &data, vec![Val::S(4), bools(&[1, 1, 0, 0])]);
    assert_eq!(out_lanes(&ret_val(o)), vec![4, 5, 0, 0]);
    let (o, _) = run_slice(&m, f, &data, vec![Val::S(4), bools(&[1, 0, 1, 0])]);
    assert_eq!(trap_kind(&o), Some(PanicKind::Bounds));
    let (o, _) = run_slice(&m, f, &data, vec![Val::S(u64::MAX), bools(&[0, 0, 0, 0])]);
    assert_eq!(out_lanes(&ret_val(o)), vec![0, 0, 0, 0], "no active lane: no access");
    let (m, f) = mem_fn(VecOp::StoreMasked, false);
    let (o, after) = run_slice(&m, f, &data, vec![Val::S(3), bools(&[1, 0, 1, 0])]);
    assert_eq!(o, Outcome::Return(None));
    assert_eq!(after, vec![0, 1, 2, 100, 4, 100]);
    let (o, after) = run_slice(&m, f, &data, vec![Val::S(3), bools(&[1, 0, 1, 1])]);
    assert_eq!(trap_kind(&o), Some(PanicKind::Bounds));
    assert_eq!(after, data, "nothing written on a trap");
}

#[test]
fn aligned_forms_trap_on_misaligned_index() {
    let mut m = Module::new();
    let u = m.types.u32();
    let sl = m.types.intern(TypeKey::Slice { elem: u, align: Some(16) });
    let rs = m.types.ref_(false, sl);
    let us = m.types.usize();
    let k = vk(&mut m, int(false, 32), 4);
    let v = m.types.intern(k);
    let o = Op::Vec(VecOp::LoadAligned);
    let f = define(&mut m, &[0], "t.f", &[rs, us], Some(v), |b, _| {
        let (s, i) = (b.param(0).unwrap(), b.param(1).unwrap());
        let n = b.op(Op::SliceLen, us, &[s.into()]);
        let three = b.int(3);
        let lim = b.op(Op::SubSat, us, &[n.into(), three]);
        b.bounds_check(i, lim);
        let r = b.op(o, v, &[s.into(), i.into()]);
        b.ret(Some(r.into()));
    });
    verify_module(&m).unwrap();
    let data: Vec<u32> = (0..8).collect();
    let (o, _) = run_slice(&m, f, &data, vec![Val::S(4)]);
    assert_eq!(out_lanes(&ret_val(o)), vec![4, 5, 6, 7]);
    let (o, _) = run_slice(&m, f, &data, vec![Val::S(2)]);
    assert_eq!(trap_kind(&o), Some(PanicKind::Bounds));
    // an unaligned slice type is rejected
    let mut m2 = Module::new();
    let u = m2.types.u32();
    let sl = m2.types.slice(u);
    let rs = m2.types.ref_(false, sl);
    let us = m2.types.usize();
    let k = vk(&mut m2, int(false, 32), 4);
    let v = m2.types.intern(k);
    let o = Op::Vec(VecOp::LoadAligned);
    define(&mut m2, &[0], "t.f", &[rs, us], Some(v), |b, _| {
        let (s, i) = (b.param(0).unwrap(), b.param(1).unwrap());
        let r = b.op(o, v, &[s.into(), i.into()]);
        b.ret(Some(r.into()));
    });
    let e = verify_module(&m2).unwrap_err();
    assert!(e[0].msg.contains("aligned"), "{e:?}");
}

/// A gather / scatter of `u32x4` on `&mut [u32]` with index lanes `idx` (any width).
fn gather_scatter_with(op: VecOp, idx: TypeKey) -> (Module, stave_ir::FuncId) {
    let mut m = Module::new();
    let u = m.types.u32();
    let sl = m.types.slice(u);
    let rs = m.types.ref_(true, sl);
    let ik = vk(&mut m, idx, 4);
    let it = m.types.intern(ik);
    let k = vk(&mut m, int(false, 32), 4);
    let v = m.types.intern(k);
    let o = Op::Vec(op);
    let ret = if op == VecOp::Gather { Some(v) } else { None };
    let f = define(&mut m, &[0], "t.f", &[rs, it, v], ret, |b, _| {
        let (s, idx, x) = (b.param(0).unwrap(), b.param(1).unwrap(), b.param(2).unwrap());
        if op == VecOp::Gather {
            let r = b.op(o, v, &[s.into(), idx.into()]);
            b.ret(Some(r.into()));
        } else {
            b.inst(o, None, &[s.into(), idx.into(), x.into()]);
            b.ret(None);
        }
    });
    (m, f)
}

fn gather_scatter(op: VecOp) -> (Module, stave_ir::FuncId) {
    let (m, f) = gather_scatter_with(op, int(false, 16));
    verify_module(&m).unwrap();
    (m, f)
}

#[test]
fn gather_scatter_bounds_and_duplicates() {
    let data: Vec<u32> = (10..16).collect();
    let (m, f) = gather_scatter(VecOp::Gather);
    stave_ir::bounds::audit(&m).unwrap();
    let (o, _) = run_slice(&m, f, &data, vec![lanes(&[5, 0, 5, 2]), lanes(&[0; 4])]);
    assert_eq!(out_lanes(&ret_val(o)), vec![15, 10, 15, 12]);
    let (o, _) = run_slice(&m, f, &data, vec![lanes(&[0, 6, 0, 0]), lanes(&[0; 4])]);
    assert_eq!(trap_kind(&o), Some(PanicKind::Bounds));
    let (o, _) = run_slice(&m, f, &data, vec![lanes(&[0, 0xffff, 0, 0]), lanes(&[0; 4])]);
    assert_eq!(trap_kind(&o), Some(PanicKind::Bounds), "index lanes are zero-extended");
    let (m, f) = gather_scatter(VecOp::Scatter);
    let (o, after) = run_slice(&m, f, &data, vec![lanes(&[1, 3, 1, 1]), lanes(&[7, 8, 9, 20])]);
    assert_eq!(o, Outcome::Return(None));
    assert_eq!(after, vec![10, 20, 12, 8, 14, 15], "duplicate index: the highest lane wins");
    let (o, after) = run_slice(&m, f, &data, vec![lanes(&[0, 1, 2, 6]), lanes(&[1, 2, 3, 4])]);
    assert_eq!(trap_kind(&o), Some(PanicKind::Bounds));
    assert_eq!(after, data, "nothing written on a trap");
}

#[test]
fn gather_scatter_index_types() {
    for op in [VecOp::Gather, VecOp::Scatter] {
        for bits in [8, 16, 32, 64] {
            let (m, _) = gather_scatter_with(op, int(false, bits));
            verify_module(&m).unwrap_or_else(|e| panic!("{op:?} u{bits}: {e:?}"));
            let (m, _) = gather_scatter_with(op, int(true, bits));
            assert!(verify_module(&m).is_err(), "{op:?} i{bits} index accepted");
        }
    }
}

/// A chunk loop `for i = 0; i < len -| 3; i += 4 { load s i }` proves its loads.
#[test]
fn chunk_loop_proof() {
    let mut m = Module::new();
    let u = m.types.u32();
    let sl = m.types.slice(u);
    let rs = m.types.ref_(false, sl);
    let us = m.types.usize();
    let bt = m.types.bool();
    let k = vk(&mut m, int(false, 32), 4);
    let v = m.types.intern(k);
    let load = Op::Vec(VecOp::Load);
    let add = Op::Vec(VecOp::AddWrap);
    let splat = Op::Vec(VecOp::Splat);
    let f = define(&mut m, &[0], "t.f", &[rs], Some(v), |b, _| {
        let s = b.param(0).unwrap();
        let n = b.op(Op::SliceLen, us, &[s.into()]);
        let three = b.int(3);
        let lim = b.op(Op::SubSat, us, &[n.into(), three]);
        let z = b.int(0);
        let acc0 = b.op(splat, v, &[z]);
        let (head, hp) = b.create_block_with(&[us, v]);
        let (body, _) = b.create_block_with(&[]);
        let (exit, _) = b.create_block_with(&[]);
        b.br(head, &[z, acc0.into()]);
        b.switch_to(head);
        let c = b.cmp(Op::Lt, bt, hp[0], lim);
        b.cbr(c, body, &[], exit, &[]);
        b.switch_to(body);
        let x = b.op(load, v, &[s.into(), hp[0].into()]);
        let acc = b.op(add, v, &[hp[1].into(), x.into()]);
        let four = b.int(4);
        let i2 = b.op(Op::AddWrap, us, &[hp[0].into(), four]);
        b.br(head, &[i2.into(), acc.into()]);
        b.switch_to(exit);
        b.ret(Some(hp[1].into()));
    });
    verify_module(&m).unwrap();
    let acc = stave_ir::bounds::audit(&m).unwrap();
    assert_eq!(acc.len(), 1);
    assert_eq!(acc[0].guard, stave_ir::bounds::Guard::Proof(stave_ir::bounds::Proof::ChunkLoop));
    let data: Vec<u32> = (1..=10).collect();
    let (o, _) = run_slice(&m, f, &data, vec![]);
    // chunks [1..4] and [5..8]; 9, 10 are the tail
    assert_eq!(out_lanes(&ret_val(o)), vec![6, 8, 10, 12]);
}

/// Builds a case's (param types, result type).
type Sig = fn(&mut Module) -> (Vec<TypeId>, Option<TypeId>);

#[test]
fn verifier_rejects_mistyped_vector_ops() {
    let cases: Vec<(VecOp, Sig)> = vec![
        // float arithmetic on int lanes
        (VecOp::Add, |m| {
            let t = i32x4(m);
            (vec![t, t], Some(t))
        }),
        // wrapping on float lanes
        (VecOp::AddWrap, |m| {
            let k = vk(m, F32, 4);
            let t = m.types.intern(k);
            (vec![t, t], Some(t))
        }),
        // abs_wrap on unsigned lanes
        (VecOp::AbsWrap, |m| {
            let k = vk(m, int(false, 32), 4);
            let t = m.types.intern(k);
            (vec![t], Some(t))
        }),
        // vec.fma requires float vector lanes
        (VecOp::Fma, |m| {
            let t = i32x4(m);
            (vec![t, t, t], Some(t))
        }),
        (VecOp::Fma, |m| {
            let mt = m.types.intern(mk(32, 4));
            (vec![mt, mt, mt], Some(mt))
        }),
        // compare into a mask of the wrong width
        (VecOp::Lt, |m| {
            let t = i32x4(m);
            let mt = m.types.intern(mk(16, 4));
            (vec![t, t], Some(mt))
        }),
        // select with a mask of another lane count
        (VecOp::Select, |m| {
            let t = i32x4(m);
            let mt = m.types.intern(mk(32, 8));
            (vec![mt, t, t], Some(t))
        }),
        // reduction to the wrong type
        (VecOp::ReduceAddWrap, |m| {
            let t = i32x4(m);
            let u = m.types.u64();
            (vec![t], Some(u))
        }),
        // the plain add reduction takes float lanes only
        (VecOp::ReduceAdd, |m| {
            let t = i32x4(m);
            let i = m.types.i32();
            (vec![t], Some(i))
        }),
        // the wrapping add reduction takes int lanes only
        (VecOp::ReduceAddWrap, |m| {
            let k = vk(m, F32, 4);
            let t = m.types.intern(k);
            let f = m.types.f32();
            (vec![t], Some(f))
        }),
        // the plain prefix sum takes float lanes only
        (VecOp::ScanAdd, |m| {
            let t = i32x4(m);
            (vec![t], Some(t))
        }),
        // the wrapping prefix sum takes int lanes only
        (VecOp::ScanAddWrap, |m| {
            let k = vk(m, F32, 4);
            let t = m.types.intern(k);
            (vec![t], Some(t))
        }),
        // the ordered sum takes float lanes only
        (VecOp::ReduceAddOrdered, |m| {
            let t = i32x4(m);
            let i = m.types.i32();
            (vec![t, i], Some(i))
        }),
        // to_bits of 8 lanes is u8, not u16
        (VecOp::ToBits, |m| {
            let mt = m.types.intern(mk(32, 8));
            let u = m.types.u16();
            (vec![mt], Some(u))
        }),
        // a cast that changes the lane count
        (VecOp::Cast(CastKind::Exact), |m| {
            let t = i32x4(m);
            let k = vk(m, F64, 2);
            let r = m.types.intern(k);
            (vec![t], Some(r))
        }),
    ];
    for (op, build) in cases {
        let mut m = Module::new();
        let (ps, rt) = build(&mut m);
        let o = Op::Vec(op);
        define(&mut m, &[0], "t.f", &ps, rt, |b, _| {
            let ops: Vec<Operand> = b.params().iter().map(|v| (*v).into()).collect();
            let r = b.inst(o, rt, &ops);
            b.ret(r.map(Operand::from));
        });
        assert!(verify_module(&m).is_err(), "{op:?} accepted");
    }
}

#[test]
fn printed_as_ops() {
    let mut m = Module::new();
    let t = i32x4(&mut m);
    let mt = m.types.intern(mk(32, 4));
    let lt = Op::Vec(VecOp::Lt);
    let sel = Op::Vec(VecOp::Select);
    define(&mut m, &[0], "t.f", &[t, t], Some(t), |b, _| {
        let (x, y) = (b.param(0).unwrap(), b.param(1).unwrap());
        let c = b.op(lt, mt, &[x.into(), y.into()]);
        let r = b.op(sel, t, &[c.into(), x.into(), y.into()]);
        b.ret(Some(r.into()));
    });
    m.canonicalize_types().unwrap();
    let text = stave_ir::print_checked(&m).unwrap();
    assert!(text.contains("= vec.lt t"), "{text}");
    assert!(text.contains("= mask.select t"), "{text}");
    assert!(!text.contains("intrinsic."), "{text}");
    let mut names: Vec<&str> = VecOp::ALL.iter().map(|v| v.name()).collect();
    assert!(names.iter().all(|n| n.starts_with("vec.") || n.starts_with("mask.")), "{names:?}");
    names.sort_unstable();
    names.dedup();
    assert_eq!(names.len(), VecOp::ALL.len());
}

#[test]
fn reserved_intrinsic_name_rejected() {
    let mut m = Module::new();
    let t = i32x4(&mut m);
    let id = m.intrinsic("vec.add.wrap");
    define(&mut m, &[0], "t.f", &[t, t], Some(t), |b, _| {
        let ops: Vec<Operand> = b.params().iter().map(|v| (*v).into()).collect();
        let r = b.intrinsic(id, Some(t), &ops);
        b.ret(r.map(Operand::from));
    });
    assert!(verify_module(&m).is_err());
}

/// `vec.load_aligned`, `vec.store_aligned`, `vec.store_stream`, and `mem.store_stream` run only
/// at an address that is a multiple of the size they move; the unaligned forms run anywhere.
#[test]
fn aligned_and_streaming_accesses_fault_off_alignment() {
    // `@t.f(s: &mut [u32 align 16], i)` runs `op` on four lanes at `i`. `None`: a
    // `mem.store_stream` of a `u32x4` (`vector`) or a `u32` at element `i`. Returns the result
    // and the address of the slice's allocation.
    let run = |op: Option<VecOp>, vector: bool, off: u64, i: u64| {
        let mut m = Module::new();
        let u = m.types.u32();
        let sl = m.types.intern(TypeKey::Slice { elem: u, align: Some(16) });
        let rs = m.types.ref_(true, sl);
        let us = m.types.usize();
        let k = vk(&mut m, int(false, 32), 4);
        let v = m.types.intern(k);
        let (pu, pv) = (m.types.ptr(true, u), m.types.ptr(true, v));
        let f = define(&mut m, &[0], "t.f", &[rs, us], None, |b, _| {
            let (s, i) = (b.param(0).unwrap(), b.param(1).unwrap());
            let c = b.int(100);
            match op {
                Some(o) if !o.is_store() => {
                    b.op(Op::Vec(o), v, &[s.into(), i.into()]);
                }
                Some(o) => {
                    let x = b.op(Op::Vec(VecOp::Splat), v, &[c]);
                    b.inst(Op::Vec(o), None, &[s.into(), i.into(), x.into()]);
                }
                None => {
                    let e = b.op(Op::ElemAddr, pu, &[s.into(), i.into()]);
                    if vector {
                        let p = b.cast(CastKind::Exact, pv, e);
                        let x = b.op(Op::Vec(VecOp::Splat), v, &[c]);
                        b.inst(Op::StoreStream, None, &[p.into(), x.into()]);
                    } else {
                        b.inst(Op::StoreStream, None, &[e.into(), c]);
                    }
                }
            }
            b.ret(None);
        });
        let mut it = Interp::new(&m, host(), Config::default()).expect("verify");
        let a = it.mem.alloc(64, 16).unwrap();
        (it.run(f, vec![Val::Pair(a + off, 8), Val::S(i)]), a)
    };
    let vector = [VecOp::LoadAligned, VecOp::StoreAligned, VecOp::StoreStream].map(|o| (Some(o), true, 16));
    for (op, vector, need) in vector.into_iter().chain([(None, true, 16), (None, false, 4)]) {
        for (off, i) in [(0, 0), (0, 4), (16, 0), (4, 0), (8, 4), (2, 0)] {
            let (o, a) = run(op, vector, off, i);
            let addr = a + off + 4 * i;
            let what = format!("{op:?} {vector} +{off} [{i}]: {o:?}");
            if addr % need == 0 {
                assert_eq!(o, Ok(Outcome::Return(None)), "{what}");
            } else {
                assert!(
                    matches!(o, Err(stave_ir::InterpError::MisalignedFault { addr: at, align, .. })
                        if at == addr && align == need),
                    "{what}"
                );
            }
        }
    }
    for op in [VecOp::Load, VecOp::Store] {
        for off in [2, 4, 8] {
            let (o, _) = run(Some(op), true, off, 0);
            assert_eq!(o, Ok(Outcome::Return(None)), "{op:?} +{off}");
        }
    }
}
