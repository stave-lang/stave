//! Integration tests for AVX-512 release `vzeroupper` on wide mask memory accesses, scalar
//! identity casts (`bool`, `f16`, `bf16` including signaling NaN bit preservation), returning
//! bodiless functions in `Term::Ret`, and encoder `Asm.used` cleanliness on rejected VEX, BMI2,
//! VEX-scalar SSE, and `kmov` instructions.

use stave_codegen_x64::enc::{
    Asm, Gpr, KReg, KSize, Mem, PExtr, PInsr, Prec, Rm, Scale, Size, SseOp, VBin, VBinI, VBlendV, VCvtN,
    VExtract, VGather, VLen, VMaskStore, VReg, VRm, VStore, VUn, VUnI, XRm, Xmm, Ymm,
};
use stave_codegen_x64::{Error, Options, compile_module, emit_module, link};
use stave_ir::arith::{self, CastTy, IntTy};
use stave_ir::types::{IntBits, Lanes, TypeKey};
use stave_ir::{
    BufferHost, CastKind, Config, FuncBuilder, InstanceId, Interp, Known, Module, Operand, Outcome,
    SyscallAbi, Val,
};
use stave_obj::{ImageBuilder, Machine};
use stave_target::{Feature, FeatureSet};

fn v4_features() -> FeatureSet {
    FeatureSet::from_features([
        Feature::Sse42,
        Feature::Avx2,
        Feature::Fma,
        Feature::Bmi2,
        Feature::F16c,
        Feature::Avx512f,
        Feature::Avx512bw,
        Feature::Avx512vl,
        Feature::Avx512dq,
        Feature::Avx512cd,
    ])
}

#[test]
fn release_kmask_load_and_store_emit_vzeroupper_when_not_ywide() {
    let mut m = Module::new();
    let m512 = m.types.intern(TypeKey::Mask { width: 32, n: Lanes(16) });
    let pm_mut = m.types.ptr(true, m512);
    let pm_const = m.types.ptr(false, m512);

    // Branch to an exit block before returning: successor entry resets `ydirty = rel && ywide`
    // (`false`), so `ret` cannot emit a compensating `vzeroupper` if `kmask_store` or `kmask_load`
    // forgets to clean.
    let f_narrow = m.declare(InstanceId(vec![1]), "app.copy_mask512", vec![pm_mut, pm_const], None);
    let mut b = FuncBuilder::new(&[pm_mut, pm_const]);
    let exit = b.create_block();
    let (dst, src) = (b.param(0).unwrap(), b.param(1).unwrap());
    let loaded = b.load(m512, src);
    b.store(dst, loaded);
    b.br(exit, &[]);
    b.switch_to(exit);
    b.ret(None);
    assert!(m.define(f_narrow, b.finish().unwrap()));

    let f_load_only = m.declare(InstanceId(vec![2]), "app.load_mask512", vec![pm_const], Some(m512));
    let mut bl = FuncBuilder::new(&[pm_const]);
    let (exit_l, exit_lp) = bl.create_block_with(&[m512]);
    let src_l = bl.param(0).unwrap();
    let loaded_l = bl.load(m512, src_l);
    bl.br(exit_l, &[loaded_l.into()]);
    bl.switch_to(exit_l);
    bl.ret(Some(exit_lp[0].into()));
    assert!(m.define(f_load_only, bl.finish().unwrap()));

    let f_store_only = m.declare(InstanceId(vec![3]), "app.store_mask512", vec![pm_mut, m512], None);
    let mut bs = FuncBuilder::new(&[pm_mut, m512]);
    let exit_s = bs.create_block();
    let (dst_s, mask_in) = (bs.param(0).unwrap(), bs.param(1).unwrap());
    bs.store(dst_s, mask_in);
    bs.br(exit_s, &[]);
    bs.switch_to(exit_s);
    bs.ret(None);
    assert!(m.define(f_store_only, bs.finish().unwrap()));

    let i32_ty = m.types.int(true, IntBits::B32);
    let v256 = m.types.intern(TypeKey::Vec { lane: i32_ty, n: Lanes(8) });
    let f_ywide =
        m.declare(InstanceId(vec![4]), "app.copy_mask512_ywide", vec![pm_mut, pm_const, v256], Some(v256));
    let mut b2 = FuncBuilder::new(&[pm_mut, pm_const, v256]);
    let (dst2, src2, vec_in) = (b2.param(0).unwrap(), b2.param(1).unwrap(), b2.param(2).unwrap());
    let loaded2 = b2.load(m512, src2);
    b2.store(dst2, loaded2);
    b2.ret(Some(vec_in.into()));
    assert!(m.define(f_ywide, b2.finish().unwrap()));

    let opts = Options { release: true, features: v4_features(), ..Options::default() };
    let mut img = ImageBuilder::new(Machine::X86_64, opts.image.clone());
    let emitted = emit_module(&m, &opts, &mut img).expect("emit_module");
    let narrow_sym = emitted.func_syms[f_narrow.index()].unwrap();
    let load_sym = emitted.func_syms[f_load_only.index()].unwrap();
    let store_sym = emitted.func_syms[f_store_only.index()].unwrap();
    let ywide_sym = emitted.func_syms[f_ywide.index()].unwrap();
    img.set_entry(narrow_sym).unwrap();
    let obj = link(img, &emitted).expect("link");
    let vzu = [0xc5u8, 0xf8, 0x77];
    let count_vzu = |sym| obj.func_code(sym).unwrap().code.windows(3).filter(|w| *w == vzu).count();

    assert_eq!(
        count_vzu(narrow_sym),
        2,
        "expected vzeroupper after both 512-bit kmask_load and kmask_store when !ywide"
    );
    assert_eq!(count_vzu(load_sym), 1, "expected vzeroupper after 512-bit kmask_load when !ywide");
    assert_eq!(count_vzu(store_sym), 1, "expected vzeroupper after 512-bit kmask_store when !ywide");
    assert_eq!(
        count_vzu(ywide_sym),
        0,
        "ywide release function returning a wide vector leaves upper halves dirty instead of per-op vzeroupper"
    );
}

#[test]
fn arith_convert_and_x64_identity_casts_preserve_snan_and_bool() {
    assert_eq!(arith::convert(CastKind::Exact, CastTy::Bool, CastTy::Bool, 0), Some(0));
    assert_eq!(arith::convert(CastKind::Exact, CastTy::Bool, CastTy::Bool, 1), Some(1));
    assert_eq!(arith::cast(CastKind::Exact, CastTy::Bool, CastTy::Bool, 1), Ok(Some(1)));
    assert_eq!(arith::cast(CastKind::Wrap, CastTy::Bool, CastTy::Bool, 1), Err(()));
    assert_eq!(arith::cast(CastKind::Exact, CastTy::Int(IntTy::new(32, true)), CastTy::Bool, 0), Err(()));
    assert_eq!(arith::convert(CastKind::Try, CastTy::Int(IntTy::new(64, false)), CastTy::Bool, 0), Some(0));
    assert_eq!(arith::convert(CastKind::Try, CastTy::Int(IntTy::new(64, false)), CastTy::Bool, 1), Some(1));
    assert_eq!(arith::convert(CastKind::Try, CastTy::Int(IntTy::new(64, false)), CastTy::Bool, 2), None);
    assert_eq!(
        arith::convert(CastKind::Try, CastTy::Int(IntTy::new(64, true)), CastTy::Bool, (-1i64) as u64),
        None
    );

    let ir = r#"stave.ir 4 "x86_64-linux-v2" debug checked
decl d0 enum t.OptF16
decl d1 enum t.OptBF16
type t0 int u size
type t1 ptr const t0
type t2 int s size
type t3 int s 32
type t4 bool
type t5 float 16
type t6 float b16
type t7 float 32
type t8 float 64
type t9 adt d0
type t10 adt d1
type t11 int u 32
type t12 int u 16
type t13 int u 64
type t14 ptr mut t13
type t15 ptr mut t5
type t16 ptr mut t6
type t17 ptr mut t7
type t18 ptr mut t8
type t19 ptr const t12
type t20 ptr const t11
type t21 ptr const t13
shape t9 enum | | t5
shape t10 enum | | t6
main @1
fn @0 runtime.start.entry(t1) known {
b0(%0: t1):
  %1 = call t3 @1
  %2 = cast.wrap t0 %1
  %3 = intrinsic.syscall1 t2 231 %2
  unreachable
}
fn @1 app.main() -> t3 {
b0():
  %0 = slot t14
  %1 = call t4 @2 1
  %2 = call t4 @2 0
  %3 = call t5 @3 0x7c01
  %4 = call t6 @4 bf16 0x7f81
  %5 = call t9 @5 0x7c01
  %6 = call t10 @6 bf16 0x7f81
  %7 = call t7 @7 0x7f800001
  %8 = call t8 @8 0x7ff0000000000001
  %9 = enum.tag t11 %5
  %10 = enum.get t5 %5 1 0
  %11 = enum.tag t11 %6
  %12 = enum.get t6 %6 1 0
  br b1(%1, %2, %3, %4, %9, %10, %11, %12, %7, %8)
b1(%13: t4, %14: t4, %15: t5, %16: t6, %17: t11, %18: t5, %19: t11, %20: t6, %21: t7, %22: t8):
  %23 = select t3 %13 10 99
  %24 = select t3 %14 99 20
  %25 = add.wrap t3 %23 %24
  %26 = eq t4 %17 1
  %27 = eq t4 %19 1
  %28 = and t4 %26 %27
  %29 = cast t15 %0
  %30 = cast t19 %0
  store () %29 %15
  %31 = load t12 %30
  %32 = eq t4 %31 31745
  %33 = and t4 %28 %32
  store () %29 %18
  %34 = load t12 %30
  %35 = eq t4 %34 31745
  %36 = and t4 %33 %35
  %37 = cast t16 %0
  store () %37 %16
  %38 = load t12 %30
  %39 = eq t4 %38 32641
  %40 = and t4 %36 %39
  store () %37 %20
  %41 = load t12 %30
  %42 = eq t4 %41 32641
  %43 = and t4 %40 %42
  %44 = cast t17 %0
  %45 = cast t20 %0
  store () %44 %21
  %46 = load t11 %45
  %47 = eq t4 %46 2139095041
  %48 = and t4 %43 %47
  %49 = cast t18 %0
  %50 = cast t21 %0
  store () %49 %22
  %51 = load t13 %50
  %52 = eq t4 %51 9218868437227405313
  %53 = and t4 %48 %52
  %54 = select t3 %53 0 50
  %55 = add.wrap t3 %25 %54
  ret %55
}
fn @2 app.id_bool(t4) -> t4 {
b0(%0: t4):
  %1 = cast t4 %0
  ret %1
}
fn @3 app.id_f16(t5) -> t5 {
b0(%0: t5):
  %1 = cast t5 %0
  %2 = cast.round t5 %1
  ret %2
}
fn @4 app.id_bf16(t6) -> t6 {
b0(%0: t6):
  %1 = cast t6 %0
  %2 = cast.round t6 %1
  ret %2
}
fn @5 app.try_f16(t5) -> t9 {
b0(%0: t5):
  %1 = cast.try t9 %0
  ret %1
}
fn @6 app.try_bf16(t6) -> t10 {
b0(%0: t6):
  %1 = cast.try t10 %0
  ret %1
}
fn @7 app.id_f32(t7) -> t7 {
b0(%0: t7):
  %1 = cast t7 %0
  %2 = cast.round t7 %1
  ret %2
}
fn @8 app.id_f64(t8) -> t8 {
b0(%0: t8):
  %1 = cast t8 %0
  %2 = cast.round t8 %1
  ret %2
}
"#;
    let m = stave_ir::text::read(ir.as_bytes()).expect("valid IR").module;
    stave_ir::verify_module(&m).expect("verifies");

    let mut it = Interp::new(&m, BufferHost::new(SyscallAbi::X86_64), Config::default()).expect("interp");
    assert_eq!(
        it.run(stave_ir::FuncId(3), vec![Val::S(0x7c01)]).unwrap(),
        Outcome::Return(Some(Val::S(0x7c01)))
    );
    assert_eq!(
        it.run(stave_ir::FuncId(4), vec![Val::S(0x7f81)]).unwrap(),
        Outcome::Return(Some(Val::S(0x7f81)))
    );
    assert_eq!(
        it.run(stave_ir::FuncId(5), vec![Val::S(0x7c01)]).unwrap(),
        Outcome::Return(Some(Val::agg(vec![Val::S(1), Val::S(0x7c01)])))
    );
    assert_eq!(
        it.run(stave_ir::FuncId(6), vec![Val::S(0x7f81)]).unwrap(),
        Outcome::Return(Some(Val::agg(vec![Val::S(1), Val::S(0x7f81)])))
    );
    assert_eq!(
        it.run(stave_ir::FuncId(7), vec![Val::S(0x7f80_0001)]).unwrap(),
        Outcome::Return(Some(Val::S(0x7f80_0001)))
    );
    assert_eq!(
        it.run(stave_ir::FuncId(8), vec![Val::S(0x7ff0_0000_0000_0001)]).unwrap(),
        Outcome::Return(Some(Val::S(0x7ff0_0000_0000_0001)))
    );
    assert_eq!(it.run(stave_ir::FuncId(1), vec![]).unwrap(), Outcome::Return(Some(Val::S(30))));

    for release in [false, true] {
        let opts = Options { main: m.main, release, ..Options::default() };
        let elf = compile_module(&m, &opts).expect("compile_module");
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let dir = std::env::temp_dir().join(format!("stave-x64-idcast-{}-{release}", std::process::id()));
            std::fs::create_dir_all(&dir).unwrap();
            let bin = dir.join("id_casts");
            elf.write_file(&bin).unwrap();
            let st = std::process::Command::new(&bin).status().unwrap();
            let _ = std::fs::remove_dir_all(&dir);
            assert_eq!(st.code(), Some(30), "release={release}");
        }
        let _ = elf;
    }
}

#[test]
fn returning_bodiless_fn_is_unsupported_not_internal() {
    let mut m = Module::new();
    let i32_ty = m.types.i32();
    let ptr_ty = m.types.ptr(false, i32_ty);

    let ext1 = m.declare(InstanceId(vec![1]), "app.ext1", vec![], Some(i32_ty));
    m.funcs[ext1.index()].symbol = Some("ext1".into());
    let ext2 = m.declare(InstanceId(vec![2]), "app.ext2", vec![], Some(i32_ty));
    m.funcs[ext2.index()].symbol = Some("ext2".into());

    let bool_ty = m.types.bool();
    let caller = m.declare(InstanceId(vec![3]), "app.ret_ext", vec![bool_ty], Some(ptr_ty));
    let mut b = FuncBuilder::new(&[bool_ty]);
    let cond = b.param(0).unwrap();
    let (b_ret, b_call) = (b.create_block(), b.create_block());
    b.cbr(cond, b_ret, &[], b_call, &[]);
    b.switch_to(b_ret);
    b.ret(Some(Operand::Func(ext1)));
    b.switch_to(b_call);
    let _ = b.call(ext2, Some(i32_ty), &[]);
    b.unreachable();
    assert!(m.define(caller, b.finish().unwrap()));

    let start = m.declare(InstanceId(vec![4]), Known::StartEntry.path(), vec![ptr_ty], None);
    m.funcs[start.index()].known = Some(Known::StartEntry);
    let mut bs = FuncBuilder::new(&[ptr_ty]);
    bs.unreachable();
    assert!(m.define(start, bs.finish().unwrap()));

    let opts = Options { verify: None, ..Options::default() };
    let err = compile_module(&m, &opts).unwrap_err();
    assert_eq!(
        err,
        Error::Unsupported {
            func: Some(caller),
            what: "reference to fn `app.ext1` without a body (extern imports need a C linker)".into(),
        }
    );
}

#[test]
fn rejected_vex_bmi2_vexs_and_kmov_leave_features_empty() {
    let mut a = Asm::new();
    let bad_mem = Mem::index(Gpr::RAX, Gpr::RSP, Scale::S1, 8);
    let bad_vrm = VRm::M(bad_mem);
    let x1 = Xmm::masked(1);
    let y1 = Ymm::masked(1);

    assert!(a.vex_bin(VBin::Fmadd231pd, x1, x1, bad_vrm).is_err());
    assert!(a.vex_un(VUn::Sqrtps, y1, bad_vrm).is_err());
    assert!(a.vex_bin_i(VBinI::Blendps, y1, y1, bad_vrm, 1).is_err());
    assert!(a.vex_un_i(VUnI::Pshufd, y1, bad_vrm, 1).is_err());
    assert!(a.vex_store(VStore::Movups, bad_mem, y1).is_err());
    assert!(a.vex_cvt_n(VCvtN::Cvtpd2ps, x1, bad_vrm, VLen::X256).is_err());
    assert!(a.vex_blendv(VBlendV::Pblendvb, y1, y1, bad_vrm, y1).is_err());
    assert!(a.vex_movd_x(Size::Q, x1, Rm::M(bad_mem)).is_err());
    assert!(a.vex_movd_r(Size::Q, Rm::M(bad_mem), x1).is_err());
    assert!(a.vex_extract(VExtract::Cvtps2ph, XRm::M(bad_mem), y1, 0).is_err());
    assert!(a.vex_maskstore(VMaskStore::Maskmovps, bad_mem, y1, y1).is_err());
    assert!(a.vex_pextr(PExtr::Pextrq, Rm::M(bad_mem), x1, 0).is_err());
    assert!(a.vex_pinsr(PInsr::Pinsrq, x1, x1, Rm::M(bad_mem), 0).is_err());
    assert!(
        a.vex_gather(
            VGather::Gatherdps,
            VReg::Y(y1),
            Some(Gpr::RAX),
            VReg::Y(y1),
            Scale::S4,
            0,
            VReg::Y(Ymm::masked(2)),
        )
        .is_err()
    );
    assert!(
        a.vex_gather(
            VGather::Gatherdps,
            VReg::Y(y1),
            Some(Gpr::RAX),
            VReg::X(x1),
            Scale::S4,
            0,
            VReg::Y(Ymm::masked(2)),
        )
        .is_err()
    );
    assert!(a.pext(Size::Q, Gpr::RAX, Gpr::RCX, Rm::M(bad_mem)).is_err());
    assert!(a.pdep(Size::D, Gpr::RAX, Gpr::RCX, Rm::M(bad_mem)).is_err());
    assert!(a.bzhi(Size::Q, Gpr::RAX, Rm::M(bad_mem), Gpr::RCX).is_err());
    assert!(a.kmov_km(KSize::Q, KReg::masked(1), bad_mem).is_err());
    assert!(a.kmov_mk(KSize::B, bad_mem, KReg::masked(2)).is_err());

    a.set_vex_scalars(true);
    assert!(a.sse(SseOp::Add, Prec::F64, x1, XRm::M(bad_mem)).is_err());
    assert!(a.movs(Prec::F32, x1, XRm::M(bad_mem)).is_err());
    assert!(a.movs_store(Prec::F64, bad_mem, x1).is_err());
    assert!(a.cvtsi2s(Prec::F64, x1, Size::Q, Rm::M(bad_mem)).is_err());

    assert_eq!(a.offset(), 0);
    assert!(a.features().is_empty(), "got {:?}", a.features());
}
