//! Every scalar op of the stave-ir op table over edge values, native (qemu) vs the interpreter:
//! integer ops of every width and signedness (trapping, wrapping, saturating, bitwise, shifts,
//! counts, compares, `mul.wide`), with register and constant operands; IEEE f32/f64 ops and
//! compares; the whole `as` family between every pair of scalar types; trap kinds and sites.

mod common;

use common::*;
use stave_ir::arith::{self, CastTy, IntTy};
use stave_ir::{CastKind, FloatBits, FuncBuilder, FuncId, Op, Operand, PanicKind, Site, TypeId};

fn int_ty(p: &Prog, t: TypeId) -> IntTy {
    let tt = p.t;
    let (bits, signed) = if t == tt.u8 {
        (8, false)
    } else if t == tt.u16 {
        (16, false)
    } else if t == tt.u32 {
        (32, false)
    } else if t == tt.u64 || t == tt.usize {
        (64, false)
    } else if t == tt.i8 {
        (8, true)
    } else if t == tt.i16 {
        (16, true)
    } else if t == tt.i32 {
        (32, true)
    } else {
        (64, true)
    };
    IntTy::new(bits, signed)
}

fn edges(it: IntTy) -> Vec<i128> {
    let (min, max) = (it.min(), it.max());
    let mut v =
        vec![0, 1, 2, 3, 7, 100, max, max - 1, max / 2, max / 2 + 1, min, min + 1, min / 2, -1, -2, -100];
    v.push(0x5555_5555_5555_5555 & max);
    v.retain(|x| it.fits(*x));
    v.sort();
    v.dedup();
    v
}

fn cint(b: &mut FuncBuilder, v: i128) -> Operand {
    b.int(v)
}

const BIN: [Op; 14] = [
    Op::Add,
    Op::Sub,
    Op::Mul,
    Op::Div,
    Op::Rem,
    Op::AddWrap,
    Op::SubWrap,
    Op::MulWrap,
    Op::AddSat,
    Op::SubSat,
    Op::MulSat,
    Op::And,
    Op::Or,
    Op::Xor,
];
const CMP: [Op; 6] = [Op::Eq, Op::Ne, Op::Lt, Op::Le, Op::Gt, Op::Ge];
const SHIFT: [Op; 3] = [Op::Shl, Op::Shr, Op::ShlWrap];

/// `fn(a: ty, b: ty) -> rt { op a b }` or, with `rhs`, `fn(a: ty) -> rt { op a rhs }`, or with
/// `lhs`, `fn(b: ty) -> rt { op lhs b }`.
fn bin_fn(
    p: &mut Prog,
    op: Op,
    ty: TypeId,
    bty: TypeId,
    rt: TypeId,
    lhs: Option<i128>,
    rhs: Option<i128>,
) -> FuncId {
    let params: Vec<TypeId> = match (lhs, rhs) {
        (None, None) => vec![ty, bty],
        (None, Some(_)) => vec![ty],
        _ => vec![bty],
    };
    p.func(&format!("t.{op:?}"), &params, Some(rt), |b, _| {
        let (x, y): (Operand, Operand) = match (lhs, rhs) {
            (None, None) => (b.param(0).unwrap().into(), b.param(1).unwrap().into()),
            (None, Some(c)) => (b.param(0).unwrap().into(), cint(b, c)),
            (Some(c), _) => (cint(b, c), b.param(0).unwrap().into()),
        };
        b.set_site(Site(500));
        let r = b.op(op, rt, &[x, y]);
        b.ret(Some(r.into()));
    })
}

fn semantics(op: Op, it: IntTy, a: i128, c: i128) -> Result<(), PanicKind> {
    let (x, y) = (it.wrap(a), it.wrap(c));
    match op {
        Op::Shl | Op::Shr | Op::ShlWrap => arith::int_shift(op, it, x, c).map(|_| ()),
        o if CMP.contains(&o) => Ok(()),
        _ => arith::int_binary(op, it, x, y).map(|_| ()),
    }
}

/// Integer binary ops, compares, and shifts on every int type, register and constant forms;
/// only non-trapping inputs (traps end the program; see `int_traps`).
#[test]
fn int_binary_ops() {
    let mut p = Prog::new();
    let t = p.t;
    let mut drivers = Vec::new();
    for ty in t.ints() {
        let it = int_ty(&p, ty);
        let vals = edges(it);
        let mut calls: Vec<(FuncId, Vec<i128>, TypeId)> = Vec::new();
        let ops: Vec<Op> = BIN.iter().chain(CMP.iter()).chain(SHIFT.iter()).copied().collect();
        for op in ops {
            let rt = if CMP.contains(&op) { t.bool } else { ty };
            let f = bin_fn(&mut p, op, ty, ty, rt, None, None);
            let amounts: Vec<i128> = if SHIFT.contains(&op) {
                let w = i128::from(it.bits);
                [0, 1, 3, w - 1, w, w + 1, 127, -1].into_iter().filter(|x| it.fits(*x)).collect()
            } else {
                vals.clone()
            };
            for &a in &vals {
                for &c in &amounts {
                    if semantics(op, it, a, c).is_ok() {
                        calls.push((f, vec![a, c], rt));
                    }
                }
            }
            // constant right operand (immediate forms), constant left operand
            for &c in [1i128, 3, 4095, 4096, -1, -4095, it.max(), it.min()].iter().filter(|c| it.fits(**c)) {
                let c = if SHIFT.contains(&op) { c.rem_euclid(i128::from(it.bits)) } else { c };
                let f = bin_fn(&mut p, op, ty, ty, rt, None, Some(c));
                for &a in &vals {
                    if semantics(op, it, a, c).is_ok() {
                        calls.push((f, vec![a], rt));
                    }
                }
                if !SHIFT.contains(&op) {
                    let g = bin_fn(&mut p, op, ty, ty, rt, Some(c), None);
                    for &a in &vals {
                        if semantics(op, it, c, a).is_ok() {
                            calls.push((g, vec![a], rt));
                        }
                    }
                }
            }
        }
        // shift amounts of another int type
        let at = if it.bits == 64 { t.u8 } else { t.i64 };
        for op in SHIFT {
            let f = bin_fn(&mut p, op, ty, at, ty, None, None);
            for &a in &vals {
                for c in [0i128, 1, i128::from(it.bits) - 1, i128::from(it.bits), 200, -3] {
                    let ok = int_ty(&p, at).fits(c) && semantics(op, it, a, c).is_ok();
                    if ok {
                        calls.push((f, vec![a, c], ty));
                    }
                }
            }
        }
        let d = p.func("t.drive", &[], None, |b, p| {
            for (f, args, rt) in &calls {
                let ops: Vec<Operand> = args.iter().map(|&a| b.int(a)).collect();
                let r = b.call(*f, Some(*rt), &ops).unwrap();
                p.out(b, r, *rt);
            }
            b.ret(None);
        });
        drivers.push(d);
    }
    p.set_main(|b, _| {
        for d in &drivers {
            b.call(*d, None, &[]);
        }
    });
    let r = check(&p, "intops");
    assert!(r.stdout.len() > 8 * 10_000, "{}", r.stdout.len());
}

/// Unary int ops (neg, not, popcount, clz, ctz) and mul.wide.
#[test]
fn int_unary_ops_and_mul_wide() {
    let mut p = Prog::new();
    let t = p.t;
    let mut calls: Vec<(FuncId, Vec<i128>, TypeId)> = Vec::new();
    for ty in t.ints() {
        let it = int_ty(&p, ty);
        for op in [Op::Neg, Op::Not, Op::Popcount, Op::Clz, Op::Ctz] {
            if op == Op::Neg && !it.signed {
                continue;
            }
            let f = p.func("t.un", &[ty], Some(ty), |b, _| {
                let x = b.param(0).unwrap();
                let r = b.unary(op, ty, x);
                b.ret(Some(r.into()));
            });
            for a in edges(it) {
                if op == Op::Neg && a == it.min() {
                    continue;
                }
                calls.push((f, vec![a], ty));
            }
        }
        let b2 = p.m.types.bool();
        let f = p.func("t.not_bool", &[b2], Some(b2), |b, _| {
            let x = b.param(0).unwrap();
            let r = b.unary(Op::Not, b2, x);
            b.ret(Some(r.into()));
        });
        calls.push((f, vec![0], b2));
        calls.push((f, vec![1], b2));
    }
    for ty in [t.u32, t.u64] {
        let it = int_ty(&p, ty);
        let pair = p.m.types.tuple(vec![ty, ty]);
        let f = p.func("t.wide", &[ty, ty], Some(ty), |b, _| {
            let (x, y) = (b.param(0).unwrap(), b.param(1).unwrap());
            let r = b.binary(Op::MulWide, pair, x, y);
            let z = b.int(0);
            let hi = b.binary(Op::Get, ty, r, z);
            let one = b.int(1);
            let lo = b.binary(Op::Get, ty, r, one);
            let x = b.binary(Op::Xor, ty, hi, lo);
            let k = b.int(3);
            let x = b.binary(Op::ShlWrap, ty, x, k);
            let s = b.binary(Op::AddWrap, ty, x, hi);
            b.ret(Some(s.into()));
        });
        for a in edges(it) {
            for c in edges(it) {
                calls.push((f, vec![a, c], ty));
            }
        }
    }
    p.set_main(|b, p| {
        for (f, args, rt) in &calls {
            let ops: Vec<Operand> = args.iter().map(|&a| b.int(a)).collect();
            let r = b.call(*f, Some(*rt), &ops).unwrap();
            p.out(b, r, *rt);
        }
    });
    check(&p, "unops");
}

/// The first trapping input of each trapping op and int type, one program each; also checks the
/// reported kind and site.
#[test]
fn int_traps() {
    let mut n = 0;
    let base = Prog::new();
    let t = base.t;
    for ty in t.ints() {
        let it = int_ty(&base, ty);
        for op in [Op::Add, Op::Sub, Op::Mul, Op::Div, Op::Rem, Op::Shl, Op::Shr, Op::Neg] {
            if op == Op::Neg && !it.signed {
                continue;
            }
            let vals = edges(it);
            let mut found = Vec::new();
            for &a in &vals {
                if op == Op::Neg {
                    if let Err(k) = arith::int_neg(it, it.wrap(a)) {
                        found.push((a, 0, k));
                    }
                    continue;
                }
                for c in vals.iter().copied().chain([i128::from(it.bits)]) {
                    if !it.fits(c) {
                        continue;
                    }
                    if let Err(k) = semantics(op, it, a, c) {
                        found.push((a, c, k));
                    }
                }
            }
            // a few per op: the first, and one of each kind
            let mut pick: Vec<(i128, i128, PanicKind)> = Vec::new();
            for f in found {
                if !pick.iter().any(|x| x.2 == f.2) {
                    pick.push(f);
                }
            }
            for (a, c, kind) in pick {
                let mut p = Prog::new();
                let f = if op == Op::Neg {
                    p.func("t.neg", &[ty], Some(ty), |b, _| {
                        let x = b.param(0).unwrap();
                        b.set_site(Site(900 + n));
                        let r = b.unary(Op::Neg, ty, x);
                        b.ret(Some(r.into()));
                    })
                } else {
                    p.func("t.op", &[ty, ty], Some(ty), |b, _| {
                        let (x, y) = (b.param(0).unwrap(), b.param(1).unwrap());
                        b.set_site(Site(900 + n));
                        let r = b.binary(op, ty, x, y);
                        b.ret(Some(r.into()));
                    })
                };
                p.set_main(|b, p| {
                    p.mark(b, 7);
                    let mut args = vec![b.int(a)];
                    if op != Op::Neg {
                        args.push(b.int(c));
                    }
                    let r = b.call(f, Some(ty), &args).unwrap();
                    p.out(b, r, ty);
                });
                let r = check(&p, "trap");
                assert_eq!(r.stderr, trap_bytes(kind, 900 + n), "{op:?} {a} {c}");
                n += 1;
            }
        }
    }
    assert!(n > 60, "{n} trap programs");
}

fn f64_edges() -> Vec<f64> {
    vec![
        0.0,
        -0.0,
        1.0,
        -1.0,
        0.5,
        -2.5,
        1.0 / 3.0,
        3.0,
        7.25,
        1e300,
        -1e300,
        f64::MAX,
        f64::MIN_POSITIVE,
        5e-324,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
        9007199254740993.0,
        123456.789,
    ]
}

fn f32_edges() -> Vec<f32> {
    vec![
        0.0,
        -0.0,
        1.0,
        -1.0,
        0.5,
        -2.5,
        1.0 / 3.0,
        3.0,
        7.25,
        3e38,
        -3e38,
        f32::MAX,
        f32::MIN_POSITIVE,
        1e-45,
        f32::INFINITY,
        f32::NEG_INFINITY,
        f32::NAN,
        16777217.0,
        1234.5678,
    ]
}

/// IEEE ops and compares on f32/f64 (register and constant operands), including `rem` (fmod).
#[test]
fn float_ops() {
    let mut p = Prog::new();
    let t = p.t;
    let mut fns = Vec::new();
    for (ty, is64) in [(t.f64, true), (t.f32, false)] {
        for op in
            [Op::Add, Op::Sub, Op::Mul, Op::Div, Op::Rem, Op::Eq, Op::Ne, Op::Lt, Op::Le, Op::Gt, Op::Ge]
        {
            let rt = if CMP.contains(&op) { t.bool } else { ty };
            let f = p.func("t.f", &[ty, ty], Some(rt), |b, _| {
                let (x, y) = (b.param(0).unwrap(), b.param(1).unwrap());
                let r = b.binary(op, rt, x, y);
                b.ret(Some(r.into()));
            });
            let g = p.func("t.fc", &[ty], Some(rt), |b, _| {
                let x = b.param(0).unwrap();
                let c = if is64 { b.f64(1.5) } else { b.f32(1.5) };
                let r = b.binary(op, rt, x, c);
                b.ret(Some(r.into()));
            });
            fns.push((f, g, ty, rt, is64));
        }
        let f = p.func("t.neg", &[ty], Some(ty), |b, _| {
            let x = b.param(0).unwrap();
            let r = b.unary(Op::Neg, ty, x);
            b.ret(Some(r.into()));
        });
        fns.push((f, f, ty, ty, is64));
    }
    p.set_main(|b, p| {
        for &(f, g, ty, rt, is64) in &fns {
            let unary = f == g;
            let xs: Vec<Operand> = if is64 {
                f64_edges().into_iter().map(|x| b.f64(x)).collect()
            } else {
                f32_edges().into_iter().map(|x| b.f32(x)).collect()
            };
            for &x in &xs {
                if unary {
                    let r = b.call(f, Some(ty), &[x]).unwrap();
                    p.out(b, r, ty);
                    continue;
                }
                for &y in &xs {
                    let r = b.call(f, Some(rt), &[x, y]).unwrap();
                    p.out(b, r, rt);
                }
                let r = b.call(g, Some(rt), &[x]).unwrap();
                p.out(b, r, rt);
            }
        }
    });
    check(&p, "floats");
}

fn scalar_tys(p: &Prog) -> Vec<TypeId> {
    let t = p.t;
    let mut v = t.ints().to_vec();
    v.extend([t.f16, t.bf16, t.f32, t.f64, t.bool, t.char]);
    v
}

fn cast_ty(p: &Prog, ty: TypeId) -> CastTy {
    let t = p.t;
    if ty == t.f16 {
        CastTy::Float(FloatBits::F16)
    } else if ty == t.bf16 {
        CastTy::Float(FloatBits::B16)
    } else if ty == t.f32 {
        CastTy::Float(FloatBits::F32)
    } else if ty == t.f64 {
        CastTy::Float(FloatBits::F64)
    } else if ty == t.bool {
        CastTy::Bool
    } else if ty == t.char {
        CastTy::Char
    } else {
        CastTy::Int(int_ty(p, ty))
    }
}

#[derive(Clone, Copy)]
enum In {
    I(i128),
    F16(u16),
    BF16(u16),
    F32(f32),
    F64(f64),
}

fn operand(b: &mut FuncBuilder, x: In) -> Operand {
    match x {
        In::I(v) => b.int(v),
        In::F16(bits) => b.konst(stave_ir::Const::F16(bits)),
        In::BF16(bits) => b.konst(stave_ir::Const::BF16(bits)),
        In::F32(v) => b.f32(v),
        In::F64(v) => b.f64(v),
    }
}

/// Edge inputs of a scalar type.
fn inputs(p: &Prog, ty: TypeId) -> Vec<In> {
    let t = p.t;
    if ty == t.f16 {
        [
            0x0000u16, 0x8000, 0x3c00, 0xbc00, 0x3800, 0xb800, 0x3e00, 0x4100, 0xc100, 0x4300, 0x319a,
            0x5640, 0x7bff, 0xfbff, 0x0001, 0x8001, 0x03ff, 0x0400, 0x7c00, 0xfc00, 0x7e00, 0xfe00, 0x7d00,
            0xfd55, 0x3555, 0x3c01,
        ]
        .into_iter()
        .map(In::F16)
        .collect()
    } else if ty == t.bf16 {
        [
            0x0000u16, 0x8000, 0x3f80, 0xbf80, 0x3f00, 0xbf00, 0x3fc0, 0x4020, 0xc020, 0x4060, 0x3dcc,
            0x437f, 0x4780, 0x4f00, 0x5f00, 0x5f01, 0xdf00, 0x7f7f, 0xff7f, 0x0001, 0x8001, 0x007f, 0x0080,
            0x7f80, 0xff80, 0x7fc0, 0xffc0, 0x7f81, 0xff99, 0x4049,
        ]
        .into_iter()
        .map(In::BF16)
        .collect()
    } else if ty == t.f64 {
        let mut v = f64_edges();
        v.extend([
            2147483647.5,
            2147483648.0,
            -2147483649.0,
            4294967296.0,
            255.5,
            256.0,
            -129.0,
            -128.9,
            1e10,
            9.223_372_036_854_776e18,
            -9.223_372_036_854_776e18,
            1.8446744073709552e19,
            65504.0,
            65519.0,
            65520.0,
            65535.99,
            -0.75,
        ]);
        for bits in [
            0x3ff0_0bff_ffff_ffffu64,
            0x3ff0_0fff_ffff_ffff,
            0x3ff0_2fff_ffff_ffff,
            0x3ff0_1000_0000_0000,
            0x3ff0_3000_0000_0000,
            0x380f_e000_0000_0000,
            0xb80f_e000_0000_0000,
            0x37a0_0000_0000_0000,
            0x3790_0000_0000_0000,
            0x3790_0000_0000_0001,
            0x47ef_e000_0000_0000,
            0x47ef_ffff_ffff_ffff,
            0x3e6f_f800_0000_0000,
        ] {
            v.push(f64::from_bits(bits));
        }
        v.into_iter().map(In::F64).collect()
    } else if ty == t.f32 {
        let mut v = f32_edges();
        v.extend([
            2147483648.0,
            -2147483904.0,
            4294967296.0,
            255.5,
            256.0,
            -129.0,
            9.223372e18,
            1.8446744e19,
            65519.0,
            65520.0,
            -0.75,
        ]);
        for bits in [
            0x0000_8000u32,
            0x8001_8000,
            0x007f_ffff,
            0x7f7f_ffff,
            0xff7f_ffff,
            0x3f80_8000,
            0x3f81_8000,
            0x7f80_0001,
            0xff80_0001,
        ] {
            v.push(f32::from_bits(bits));
        }
        v.into_iter().map(In::F32).collect()
    } else if ty == t.bool {
        vec![In::I(0), In::I(1)]
    } else if ty == t.char {
        [0i128, 97, 255, 0xd7ff, 0xe000, 0x10ffff].into_iter().map(In::I).collect()
    } else {
        let it = int_ty(p, ty);
        let mut v = edges(it);
        v.extend([
            0xd800,
            0xdfff,
            0x10ffff,
            0x110000,
            255,
            256,
            2048,
            2049,
            -2049,
            65504,
            65519,
            65520,
            -65520,
            65535,
            1 << 24,
            (1 << 24) + 1,
            (1 << 53) + 1,
            0x817f_ffff_ffff_fc00u64 as i128,
            0x817f_ffff_ffff_ffffu64 as i128,
            0x8080_0000_0000_0000u64 as i128,
            0x8180_0000_0000_0000u64 as i128,
            0xff80_0000_0000_0000u64 as i128,
            -(1i128 << 55),
            -(1i128 << 56),
        ]);
        v.retain(|x| it.fits(*x));
        v.sort();
        v.dedup();
        v.into_iter().map(In::I).collect()
    }
}

/// Whether the verifier accepts `kind` on the constant `x` (int constants are typed as a 64-bit
/// int by their sign; `as` needs the exact conversion).
fn const_cast_ok(kind: CastKind, x: In, from: CastTy, to: CastTy) -> bool {
    match x {
        In::I(v) => {
            let src = CastTy::Int(IntTy::new(64, v < 0));
            if kind == CastKind::Exact {
                arith::convert(CastKind::Try, src, to, v as u64).is_some()
            } else {
                arith::cast_allowed(kind, src, to)
            }
        }
        _ => arith::cast_allowed(kind, from, to),
    }
}

/// Every allowed `(kind, from, to)` cast over edge inputs, value and constant operands.
#[test]
fn casts() {
    let mut p = Prog::new();
    let tys = scalar_tys(&p);
    let mut fns: Vec<(FuncId, TypeId)> = Vec::new();
    let mut consts_fns: Vec<FuncId> = Vec::new();
    let mut n = 0u32;
    for &from in &tys {
        for &to in &tys {
            for kind in [CastKind::Exact, CastKind::Wrap, CastKind::Sat, CastKind::Round, CastKind::Try] {
                if !arith::cast_allowed(kind, cast_ty(&p, from), cast_ty(&p, to)) {
                    continue;
                }
                // The interpreter has no `bool as bool` (arith::convert yields None for a bool
                // target); the backend compiles it as a move.
                if to == p.t.bool {
                    continue;
                }
                let opt = if kind == CastKind::Try {
                    p.m.record_decl(
                        stave_ir::DeclId(10_000 + n),
                        stave_ir::types::AdtKind::Enum,
                        format!("t.Opt{n}"),
                    );
                    Some(p.m.types.adt(
                        stave_ir::DeclId(10_000 + n),
                        vec![],
                        stave_ir::AdtShape::enumeration(vec![vec![], vec![to]]),
                    ))
                } else {
                    None
                };
                n += 1;
                let f = p.func("t.cast", &[from], None, |b, p| {
                    let x = b.param(0).unwrap();
                    match opt {
                        None => {
                            let r = b.cast(kind, to, x);
                            p.out(b, r, to);
                        }
                        Some(o) => {
                            let r = b.cast(kind, o, x);
                            let tag = b.unary(Op::EnumTag, p.t.u32, r);
                            p.out(b, tag, p.t.u32);
                            let (some, join) = (b.create_block(), b.create_block());
                            b.switch(tag, &[(1, some, &[])], join, &[]);
                            b.switch_to(some);
                            let (one, z) = (b.int(1), b.int(0));
                            let v = b.op(Op::EnumGet, to, &[r.into(), one, z]);
                            p.out(b, v, to);
                            b.br(join, &[]);
                            b.switch_to(join);
                        }
                    }
                    b.ret(None);
                });
                fns.push((f, from));
                // constant-operand form (folded at compile time)
                let (fc, tc) = (cast_ty(&p, from), cast_ty(&p, to));
                let consts: Vec<In> =
                    inputs(&p, from).into_iter().filter(|&x| const_cast_ok(kind, x, fc, tc)).collect();
                let g = p.func("t.castc", &[], None, |b, p| {
                    for &x in &consts {
                        let x = operand(b, x);
                        if let Some(o) = opt {
                            let r = b.cast(kind, o, x);
                            let tag = b.unary(Op::EnumTag, p.t.u32, r);
                            p.out(b, tag, p.t.u32);
                        } else {
                            let r = b.cast(kind, to, x);
                            p.out(b, r, to);
                        }
                    }
                    b.ret(None);
                });
                consts_fns.push(g);
            }
        }
    }
    p.set_main(|b, p| {
        for &(f, from) in &fns {
            for x in inputs(p, from) {
                let x = operand(b, x);
                b.call(f, None, &[x]);
            }
        }
        for &g in &consts_fns {
            b.call(g, None, &[]);
        }
    });
    let r = check(&p, "casts");
    assert!(r.stdout.len() > 8 * 1000);
}

/// Scalar `f16` / `bf16`: exact raw bits on self-casts/select/load/store/aggregates/ABI,
/// materialized and fused branch compares, loops/stack args, and double-rounding bit probes.
#[test]
fn half_scalars_abi_and_precision() {
    let mut p = Prog::new();
    let t = p.t;
    let f16_ref = p.m.types.ref_(true, t.f16);
    let bf16_ref = p.m.types.ref_(true, t.bf16);
    let f32_ref = p.m.types.ref_(true, t.f32);
    let u16_ptr = p.m.types.ptr(false, t.u16);
    let u32_ptr = p.m.types.ptr(false, t.u32);
    let out_raw = |p: &Prog, b: &mut FuncBuilder, v: stave_ir::Value, pr: TypeId| {
        let s = b.slot(pr);
        b.store(s, v);
        let q = b.cast(CastKind::Exact, u16_ptr, s);
        let raw = b.load(t.u16, q);
        p.out(b, raw, t.u16);
    };
    let out_raw32 = |p: &Prog, b: &mut FuncBuilder, v: stave_ir::Value| {
        let s = b.slot(f32_ref);
        b.store(s, v);
        let q = b.cast(CastKind::Exact, u32_ptr, s);
        let raw = b.load(t.u32, q);
        p.out(b, raw, t.u32);
    };
    let tup = p.m.types.tuple(vec![t.u8, t.f16, t.bf16, t.u32]);
    let arr = p.m.types.array(t.bf16, 4);
    p.m.record_decl(stave_ir::DeclId(40_000), stave_ir::types::AdtKind::Enum, "t.HalfEnum");
    let half_en = p.m.types.adt(
        stave_ir::DeclId(40_000),
        vec![],
        stave_ir::AdtShape::enumeration(vec![vec![], vec![t.f16, t.bf16]]),
    );

    // Compares (materialized + fused cbr branch) and exact bit copy / select / aggregates
    let mut cmp_drivers = Vec::new();
    for &(ty, pr, is_bf16) in &[(t.f16, f16_ref, false), (t.bf16, bf16_ref, true)] {
        let cfn = p.func("app.hcmp", &[ty, ty], None, |b, p| {
            let (x, y) = (b.param(0).unwrap(), b.param(1).unwrap());
            for op in CMP {
                let c = b.cmp(op, t.bool, x, y);
                p.out(b, c, t.bool);
                // Fused compare branch (`compare_flags`)
                let (yes, no, join) = (b.create_block(), b.create_block(), b.create_block());
                let cf = b.cmp(op, t.bool, x, y);
                b.cbr(cf, yes, &[], no, &[]);
                b.switch_to(yes);
                p.mark(b, 11);
                b.br(join, &[]);
                b.switch_to(no);
                p.mark(b, 22);
                b.br(join, &[]);
                b.switch_to(join);
            }
            b.ret(None);
        });
        let self_fn = p.func("app.hself", &[ty, ty, t.bool], Some(ty), |b, _| {
            let (x, y, cond) = (b.param(0).unwrap(), b.param(1).unwrap(), b.param(2).unwrap());
            let c1 = b.cast(CastKind::Exact, ty, x);
            let c2 = b.cast(CastKind::Round, ty, c1);
            let sel = b.select(ty, cond, c2, y);
            b.ret(Some(sel.into()));
        });
        let konsts: &[u16] = if is_bf16 {
            &[0x0000, 0x8000, 0x3f80, 0xbf80, 0x0001, 0x7f80, 0xff80, 0x7fc0, 0x7f81, 0xff99]
        } else {
            &[0x0000, 0x8000, 0x3c00, 0xbc00, 0x0001, 0x7c00, 0xfc00, 0x7e00, 0x7d00, 0xfd55]
        };
        let vals = inputs(&p, ty);
        let drive_cmp = p.func("app.hdrive_cmp", &[], None, |b, p| {
            let mk = |b: &mut FuncBuilder, bits: u16| {
                b.konst(if is_bf16 { stave_ir::Const::BF16(bits) } else { stave_ir::Const::F16(bits) })
            };
            for &xb in konsts {
                for &yb in konsts {
                    let (xa, ya) = (mk(b, xb), mk(b, yb));
                    b.call(cfn, None, &[xa, ya]);
                    // Direct constant-constant compare in caller too
                    for op in CMP {
                        let c = b.cmp(op, t.bool, xa, ya);
                        p.out(b, c, t.bool);
                    }
                }
            }
            for w in vals.windows(2) {
                let (xa, ya) = (operand(b, w[0]), operand(b, w[1]));
                for cond in [0i128, 1] {
                    let cc = b.int(cond);
                    let r = b.call(self_fn, Some(ty), &[xa, ya, cc]).unwrap();
                    let s = b.slot(pr);
                    b.store(s, r);
                    let q = b.cast(CastKind::Exact, u16_ptr, s);
                    let raw = b.load(t.u16, q);
                    p.out(b, raw, t.u16);
                }
            }
            b.ret(None);
        });
        cmp_drivers.push(drive_cmp);
    }

    // 15 args mixing ints, f32/f64, and f16/bf16 (stack spill) + loop block-param rotation
    let mut params = vec![t.f16; 6];
    params.extend([t.bf16; 6]);
    params.insert(3, t.f32);
    params.insert(8, t.f64);
    params.insert(11, t.u32);
    let fnty = p.m.types.fn_type(params.clone(), t.f64, stave_target::FeatureSet::EMPTY);
    let abi_fn = p.func("app.habi", &params, Some(t.f64), |b, _| {
        let f3 = b.cast(CastKind::Exact, t.f64, b.param(3).unwrap());
        let f8 = b.param(8).unwrap();
        let u11 = b.cast(CastKind::Exact, t.f64, b.param(11).unwrap());
        let mut acc = b.binary(Op::Add, t.f64, f3, f8);
        acc = b.binary(Op::Add, t.f64, acc, u11);
        for idx in [0usize, 1, 2, 4, 5, 6, 7, 9, 10, 12, 13, 14] {
            let x = b.param(idx).unwrap();
            let w = b.cast(CastKind::Exact, t.f64, x);
            acc = b.binary(Op::Add, t.f64, acc, w);
        }
        b.ret(Some(acc.into()));
    });
    let mut clo_params = params.clone();
    clo_params.push(t.usize);
    let abi_clo = p.func("app.habi_clo", &clo_params, Some(t.f64), |b, _| {
        let args: Vec<Operand> = (0..params.len()).map(|k| b.param(k).unwrap().into()).collect();
        let r = b.call(abi_fn, Some(t.f64), &args).unwrap();
        b.ret(Some(r.into()));
    });
    let bf_to_f32 = p.func("app.bf_to_f32", &[t.bf16], Some(t.f32), |b, _| {
        let x = b.param(0).unwrap();
        let r = b.cast(CastKind::Exact, t.f32, x);
        b.ret(Some(r.into()));
    });
    let bf_to_f16 = p.func("app.bf_to_f16", &[t.bf16], Some(t.f16), |b, _| {
        let x = b.param(0).unwrap();
        let r = b.cast(CastKind::Round, t.f16, x);
        b.ret(Some(r.into()));
    });
    let rot_fn = p.func("app.hrot", &[t.f16, t.f16, t.bf16, t.bf16, t.usize], Some(t.bf16), |b, _| {
        let (a0, a1, b0, b1, n) = (
            b.param(0).unwrap(),
            b.param(1).unwrap(),
            b.param(2).unwrap(),
            b.param(3).unwrap(),
            b.param(4).unwrap(),
        );
        let z = b.int(0);
        let (head, hp) = b.create_block_with(&[t.usize, t.f16, t.f16, t.bf16, t.bf16]);
        let (body, exit) = (b.create_block(), b.create_block());
        b.br(head, &[z, a0.into(), a1.into(), b0.into(), b1.into()]);
        b.switch_to(head);
        let c = b.cmp(Op::Lt, t.bool, hp[0], n);
        b.cbr(c, body, &[], exit, &[]);
        b.switch_to(body);
        let one = b.int(1);
        let i1 = b.binary(Op::AddWrap, t.usize, hp[0], one);
        let m = b.cast(CastKind::Round, t.bf16, hp[1]);
        b.br(head, &[i1.into(), hp[2].into(), hp[1].into(), m.into(), hp[3].into()]);
        b.switch_to(exit);
        b.ret(Some(hp[4].into()));
    });
    let h_probe = p.func("app.pf16", &[t.f64], Some(t.f16), |b, _| {
        let x = b.param(0).unwrap();
        let r = b.cast(CastKind::Round, t.f16, x);
        b.ret(Some(r.into()));
    });
    let bf_probe = p.func("app.pbf16", &[t.f64], Some(t.bf16), |b, _| {
        let x = b.param(0).unwrap();
        let r = b.cast(CastKind::Round, t.bf16, x);
        b.ret(Some(r.into()));
    });
    let u64_probe = p.func("app.pubf", &[t.u64], Some(t.bf16), |b, _| {
        let x = b.param(0).unwrap();
        let r = b.cast(CastKind::Round, t.bf16, x);
        b.ret(Some(r.into()));
    });

    p.set_main(|b, p| {
        for &d in &cmp_drivers {
            b.call(d, None, &[]);
        }
        // Precise single-rounding bit probes printed via raw 16-bit bits
        let f64_to_f16_val = f64::from_bits(0x3ff0_0bff_ffff_ffff);
        let f64_to_bf16_vals = [
            0x3ff0_0fff_ffff_ffffu64,
            0x3ff0_2fff_ffff_ffff,
            0x3ff0_1000_0000_0000,
            0x3ff0_3000_0000_0000,
            0x380f_e000_0000_0000,
            0xb80f_e000_0000_0000,
            0x37a0_0000_0000_0000,
            0x3790_0000_0000_0000,
            0x3790_0000_0000_0001,
        ];
        let v64 = b.f64(f64_to_f16_val);
        let hr = b.call(h_probe, Some(t.f16), &[v64]).unwrap();
        out_raw(p, b, hr, f16_ref);
        for &bits in &f64_to_bf16_vals {
            let arg = b.f64(f64::from_bits(bits));
            let r = b.call(bf_probe, Some(t.bf16), &[arg]).unwrap();
            out_raw(p, b, r, bf16_ref);
        }
        for &u in &[
            0u64,
            0x817f_ffff_ffff_fc00,
            0x817f_ffff_ffff_ffff,
            0x8080_0000_0000_0000,
            0x8180_0000_0000_0000,
            u64::MAX,
        ] {
            let arg = b.int(i128::from(u));
            let r = b.call(u64_probe, Some(t.bf16), &[arg]).unwrap();
            out_raw(p, b, r, bf16_ref);
        }
        // Dynamic bf16 -> f32 / f16 NaN quietening and canonicalization (raw bits)
        for &bits in &[0x0000u16, 0x8000, 0x0001, 0x3f80, 0x7f80, 0xff80, 0x7fc0, 0x7fc1, 0x7f81, 0xff99] {
            let arg = b.konst(stave_ir::Const::BF16(bits));
            let f32v = b.call(bf_to_f32, Some(t.f32), &[arg]).unwrap();
            out_raw32(p, b, f32v);
            let f16v = b.call(bf_to_f16, Some(t.f16), &[arg]).unwrap();
            out_raw(p, b, f16v, f16_ref);
        }
        // Aggregates + memory (tuple, array, enum) carrying raw half floats incl. sNaNs
        let f16_snan = b.konst(stave_ir::Const::F16(0x7d55));
        let bf16_snan = b.konst(stave_ir::Const::BF16(0xff99));
        let bf1 = b.konst(stave_ir::Const::BF16(0x3f80));
        let bf2 = b.konst(stave_ir::Const::BF16(0xc020));
        let bf3 = b.konst(stave_ir::Const::BF16(0x0001));
        let (k9, k42) = (b.int(9), b.int(42));
        let tupv = b.op(Op::Make, tup, &[k9, f16_snan, bf16_snan, k42]);
        let (k0, k1, k2) = (b.int(0), b.int(1), b.int(2));
        let tg1 = b.binary(Op::Get, t.f16, tupv, k1);
        let tg2 = b.binary(Op::Get, t.bf16, tupv, k2);
        out_raw(p, b, tg1, f16_ref);
        out_raw(p, b, tg2, bf16_ref);
        let arrv = b.op(Op::Make, arr, &[bf1, bf2, bf3, bf16_snan]);
        let idx = b.int(3);
        let ag = b.binary(Op::Get, t.bf16, arrv, idx);
        out_raw(p, b, ag, bf16_ref);
        let e1 = b.op(Op::EnumMake, half_en, &[k1, f16_snan, bf16_snan]);
        let eg0 = b.op(Op::EnumGet, t.f16, &[e1.into(), k1, k0]);
        let eg1 = b.op(Op::EnumGet, t.bf16, &[e1.into(), k1, k1]);
        out_raw(p, b, eg0, f16_ref);
        out_raw(p, b, eg1, bf16_ref);
        // Calls with 15 args (direct + indirect CallInd) and block-param rotation
        let zero = b.int(0);
        let fnv = b.fn_make(fnty, abi_clo, zero);
        let mut args = vec![
            b.konst(stave_ir::Const::F16(0x3c00)),
            b.konst(stave_ir::Const::F16(0x4000)),
            b.konst(stave_ir::Const::F16(0x4200)),
            b.f32(1.5),
            b.konst(stave_ir::Const::F16(0x4400)),
            b.konst(stave_ir::Const::F16(0x4500)),
            b.konst(stave_ir::Const::F16(0x4600)),
            b.konst(stave_ir::Const::BF16(0x3f80)),
            b.f64(2.25),
            b.konst(stave_ir::Const::BF16(0x4000)),
            b.konst(stave_ir::Const::BF16(0x4040)),
            b.int(7),
            b.konst(stave_ir::Const::BF16(0x4080)),
            b.konst(stave_ir::Const::BF16(0x40a0)),
            b.konst(stave_ir::Const::BF16(0x40c0)),
        ];
        let r1 = b.call(abi_fn, Some(t.f64), &args).unwrap();
        p.out(b, r1, t.f64);
        let mut ind_args = vec![fnv.into()];
        ind_args.append(&mut args);
        let r2 = b.inst(Op::CallInd, Some(t.f64), &ind_args).unwrap();
        p.out(b, r2, t.f64);
        let (ra0, ra1, rb0, rb1) = (
            b.konst(stave_ir::Const::F16(0x4200)),
            b.konst(stave_ir::Const::F16(0xc400)),
            b.konst(stave_ir::Const::BF16(0x3f80)),
            b.konst(stave_ir::Const::BF16(0x7fc0)),
        );
        for steps in [0i128, 1, 2, 5] {
            let st = b.int(steps);
            let rr = b.call(rot_fn, Some(t.bf16), &[ra0, ra1, rb0, rb1, st]).unwrap();
            p.out(b, rr, t.bf16);
        }
    });
    check(&p, "half_scalars");
}
