use stave_codegen_x64::enc::{Asm, EOp, ERm, EShiftI, EVL, Ev, Gpr, KReg, Mem};

#[test]
fn evex_rejects_ud_mask_and_zeroing_forms() {
    let mut a = Asm::new();
    let k0 = KReg::masked(0);
    let k1 = KReg::masked(1);
    let m = ERm::M(Mem::base(Gpr::RAX, 0));

    // Byte shifts take no writemask or zeroing on any operand form.
    for op in [EShiftI::Pslldq, EShiftI::Psrldq] {
        for vl in [EVL::L128, EVL::L256, EVL::L512] {
            assert!(a.evex_shift_i(op, vl, 1, ERm::R(2), 1, k1, false).is_err());
            assert!(a.evex_shift_i(op, vl, 1, ERm::R(2), 1, k1, true).is_err());
            assert!(a.evex_shift_i(op, vl, 1, ERm::R(2), 1, k0, true).is_err());
            assert!(a.evex_shift_i(op, vl, 1, m, 1, k1, false).is_err());
            assert!(a.evex_shift_i(op, vl, 1, m, 1, k0, true).is_err());
        }
    }

    // Other packed immediate shifts reject zeroing without a writemask, allow k1+z.
    for &op in EShiftI::ALL {
        if matches!(op, EShiftI::Pslldq | EShiftI::Psrldq) {
            continue;
        }
        assert!(a.evex_shift_i(op, EVL::L128, 1, ERm::R(2), 1, k0, true).is_err());
        assert!(a.evex_shift_i(op, EVL::L256, 1, m, 1, k0, true).is_err());
    }

    // Instructions without writemask support reject both k != k0 and z.
    for op in [
        EOp::Psadbw,
        EOp::MovntpsSt,
        EOp::MovntpdSt,
        EOp::MovntdqSt,
        EOp::Pmovm2b,
        EOp::Pmovm2w,
        EOp::Pmovm2d,
        EOp::Pmovm2q,
        EOp::Pmovb2m,
        EOp::Pmovw2m,
        EOp::Pmovd2m,
        EOp::Pmovq2m,
    ] {
        let rm = if matches!(op, EOp::MovntpsSt | EOp::MovntpdSt | EOp::MovntdqSt) {
            m
        } else {
            ERm::R(2)
        };
        assert!(a.evex(Ev::new(op, EVL::L256, 1, 0, rm).mask(k1, false)).is_err(), "{op:?}");
        assert!(a.evex(Ev::new(op, EVL::L256, 1, 0, rm).mask(k1, true)).is_err(), "{op:?}");
        assert!(a.evex(Ev::new(op, EVL::L256, 1, 0, rm).mask(k0, true)).is_err(), "{op:?}");
    }

    // Compares and stores allow merging writemask but never zeroing.
    for op in [EOp::Cmpps, EOp::Cmppd, EOp::Pcmpeqd, EOp::Pcmpgtq, EOp::Pcmpb, EOp::Ptestmd] {
        assert!(a.evex(Ev::new(op, EVL::L256, 1, 2, ERm::R(3)).mask(k1, true).imm(0)).is_err());
    }
    for op in [
        EOp::Movdqu8St,
        EOp::Movdqu16St,
        EOp::Movdqu32St,
        EOp::Movdqu64St,
        EOp::Movdqa32St,
        EOp::Movdqa64St,
    ] {
        assert!(a.evex(Ev::new(op, EVL::L256, 1, 0, m).mask(k1, true)).is_err());
    }

    // Memory-dest compress / down-convert / extract disallow zeroing; reg-dest allows it.
    for op in [EOp::Pcompressd, EOp::Pcompressq, EOp::Pmovwb, EOp::Pmovsqd, EOp::Extracti64x4] {
        assert!(a.evex(Ev::new(op, EVL::L512, 1, 0, m).mask(k1, true).imm(1)).is_err(), "{op:?}");
    }

    assert_eq!(a.offset(), 0);
    assert!(a.features().is_empty());

    // Valid forms encode cleanly.
    a.evex_shift_i(EShiftI::Pslldq, EVL::L128, 1, ERm::R(2), 1, k0, false).unwrap();
    a.evex_shift_i(EShiftI::Psrldq, EVL::L512, 1, m, 3, k0, false).unwrap();
    a.evex_shift_i(EShiftI::Psllw, EVL::L256, 1, ERm::R(2), 1, k1, true).unwrap();
    a.evex(Ev::new(EOp::Movdqu32St, EVL::L256, 1, 0, m).mask(k1, false)).unwrap();
    a.evex(Ev::new(EOp::Pcompressd, EVL::L512, 1, 0, m).mask(k1, false)).unwrap();
    a.evex(Ev::new(EOp::Pcompressd, EVL::L512, 1, 0, ERm::R(2)).mask(k1, true)).unwrap();
    a.evex(Ev::new(EOp::Extracti64x4, EVL::L512, 1, 0, ERm::R(2)).mask(k1, true).imm(1)).unwrap();
}
