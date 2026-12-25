import Arm64

namespace Arm64Test

open Arm64

theorem llvm_vec_add_x0_x1_16 :
    (decodeInst 0x91004020#32).bind encodeInst = some 0x91004020#32 ∧
    (decodeInst 0x91004020#32).map instName = some "dataProcImm:add_imm" := by
  decide

theorem llvm_vec_add_x0_sp_16 :
    (decodeInst 0x910043e0#32).bind encodeInst = some 0x910043e0#32 ∧
    (decodeInst 0x910043e0#32).map instName = some "dataProcImm:add_imm" := by
  decide

theorem llvm_vec_add_sp_sp_16 :
    (decodeInst 0x910043ff#32).bind encodeInst = some 0x910043ff#32 ∧
    (decodeInst 0x910043ff#32).map instName = some "dataProcImm:add_imm" := by
  decide

theorem llvm_vec_adds_x0_x1_1 :
    (decodeInst 0xb1000420#32).bind encodeInst = some 0xb1000420#32 ∧
    (decodeInst 0xb1000420#32).map instName = some "dataProcImm:adds_imm" := by
  decide

theorem llvm_vec_sub_x0_sp_8 :
    (decodeInst 0xd10023e0#32).bind encodeInst = some 0xd10023e0#32 ∧
    (decodeInst 0xd10023e0#32).map instName = some "dataProcImm:sub_imm" := by
  decide

theorem llvm_vec_subs_x0_x1_1 :
    (decodeInst 0xf1000420#32).bind encodeInst = some 0xf1000420#32 ∧
    (decodeInst 0xf1000420#32).map instName = some "dataProcImm:subs_imm" := by
  decide

theorem llvm_vec_cmp_sp_16 :
    (decodeInst 0xf10043ff#32).bind encodeInst = some 0xf10043ff#32 ∧
    (decodeInst 0xf10043ff#32).map instName = some "dataProcImm:subs_imm" := by
  decide

theorem llvm_vec_cmn_sp_16 :
    (decodeInst 0xb10043ff#32).bind encodeInst = some 0xb10043ff#32 ∧
    (decodeInst 0xb10043ff#32).map instName = some "dataProcImm:adds_imm" := by
  decide

theorem llvm_vec_add_w0_w1_42 :
    (decodeInst 0x1100a820#32).bind encodeInst = some 0x1100a820#32 ∧
    (decodeInst 0x1100a820#32).map instName = some "dataProcImm:add_imm" := by
  decide

theorem llvm_vec_adr_fwd :
    (decodeInst 0x100022a0#32).bind encodeInst = some 0x100022a0#32 ∧
    (decodeInst 0x100022a0#32).map instName = some "dataProcImm:adr" := by
  decide

theorem llvm_vec_adr_back :
    (decodeInst 0x10fff9e0#32).bind encodeInst = some 0x10fff9e0#32 ∧
    (decodeInst 0x10fff9e0#32).map instName = some "dataProcImm:adr" := by
  decide

theorem llvm_vec_adrp_fwd :
    (decodeInst 0x90000020#32).bind encodeInst = some 0x90000020#32 ∧
    (decodeInst 0x90000020#32).map instName = some "dataProcImm:adrp" := by
  decide

theorem llvm_vec_adrp_back :
    (decodeInst 0xb0ffffe0#32).bind encodeInst = some 0xb0ffffe0#32 ∧
    (decodeInst 0xb0ffffe0#32).map instName = some "dataProcImm:adrp" := by
  decide

theorem llvm_vec_and_imm_alt64 :
    (decodeInst 0x9200f020#32).bind encodeInst = some 0x9200f020#32 ∧
    (decodeInst 0x9200f020#32).map instName = some "dataProcImm:and_imm" := by
  decide

theorem llvm_vec_orr_imm_hi_lo :
    (decodeInst 0xb2410420#32).bind encodeInst = some 0xb2410420#32 ∧
    (decodeInst 0xb2410420#32).map instName = some "dataProcImm:orr_imm" := by
  decide

theorem llvm_vec_eor_imm_byte_pat :
    (decodeInst 0xd2009c20#32).bind encodeInst = some 0xd2009c20#32 ∧
    (decodeInst 0xd2009c20#32).map instName = some "dataProcImm:eor_imm" := by
  decide

theorem llvm_vec_ands_imm_w_lo :
    (decodeInst 0x72003c20#32).bind encodeInst = some 0x72003c20#32 ∧
    (decodeInst 0x72003c20#32).map instName = some "dataProcImm:ands_imm" := by
  decide

theorem llvm_vec_movz_x0_42 :
    (decodeInst 0xd2800540#32).bind encodeInst = some 0xd2800540#32 ∧
    (decodeInst 0xd2800540#32).map instName = some "dataProcImm:movz" := by
  decide

theorem llvm_vec_movz_x0_lsl16 :
    (decodeInst 0xd2a24680#32).bind encodeInst = some 0xd2a24680#32 ∧
    (decodeInst 0xd2a24680#32).map instName = some "dataProcImm:movz" := by
  decide

theorem llvm_vec_movn_x0_0 :
    (decodeInst 0x92800000#32).bind encodeInst = some 0x92800000#32 ∧
    (decodeInst 0x92800000#32).map instName = some "dataProcImm:movn" := by
  decide

theorem llvm_vec_movk_x0_lsl32 :
    (decodeInst 0xf2d579a0#32).bind encodeInst = some 0xf2d579a0#32 ∧
    (decodeInst 0xf2d579a0#32).map instName = some "dataProcImm:movk" := by
  decide

theorem llvm_vec_sbfm_x0_x1_8_31 :
    (decodeInst 0x93487c20#32).bind encodeInst = some 0x93487c20#32 ∧
    (decodeInst 0x93487c20#32).map instName = some "dataProcImm:sbfm" := by
  decide

theorem llvm_vec_ubfm_w0_w1_4_15 :
    (decodeInst 0x53043c20#32).bind encodeInst = some 0x53043c20#32 ∧
    (decodeInst 0x53043c20#32).map instName = some "dataProcImm:ubfm" := by
  decide

theorem llvm_vec_extr_x0_x1_x2_16 :
    (decodeInst 0x93c24020#32).bind encodeInst = some 0x93c24020#32 ∧
    (decodeInst 0x93c24020#32).map instName = some "dataProcImm:extr" := by
  decide

theorem llvm_vec_add_x0_x1_x2 :
    (decodeInst 0x8b020020#32).bind encodeInst = some 0x8b020020#32 ∧
    (decodeInst 0x8b020020#32).map instName = some "dataProcReg:add_shifted" := by
  decide

theorem llvm_vec_add_w0_w1_w2 :
    (decodeInst 0x0b020020#32).bind encodeInst = some 0x0b020020#32 ∧
    (decodeInst 0x0b020020#32).map instName = some "dataProcReg:add_shifted" := by
  decide

theorem llvm_vec_add_x0_xzr_x2 :
    (decodeInst 0x8b0203e0#32).bind encodeInst = some 0x8b0203e0#32 ∧
    (decodeInst 0x8b0203e0#32).map instName = some "dataProcReg:add_shifted" := by
  decide

theorem llvm_vec_adds_x0_x1_x2_lsl3 :
    (decodeInst 0xab020c20#32).bind encodeInst = some 0xab020c20#32 ∧
    (decodeInst 0xab020c20#32).map instName = some "dataProcReg:adds_shifted" := by
  decide

theorem llvm_vec_sub_x0_x1_x2_lsr2 :
    (decodeInst 0xcb420820#32).bind encodeInst = some 0xcb420820#32 ∧
    (decodeInst 0xcb420820#32).map instName = some "dataProcReg:sub_shifted" := by
  decide

theorem llvm_vec_subs_x0_x1_x2 :
    (decodeInst 0xeb020020#32).bind encodeInst = some 0xeb020020#32 ∧
    (decodeInst 0xeb020020#32).map instName = some "dataProcReg:subs_shifted" := by
  decide

theorem llvm_vec_add_x0_sp_w2_uxtw3 :
    (decodeInst 0x8b224fe0#32).bind encodeInst = some 0x8b224fe0#32 ∧
    (decodeInst 0x8b224fe0#32).map instName = some "dataProcReg:add_ext" := by
  decide

theorem llvm_vec_add_sp_sp_w2_sxtw2 :
    (decodeInst 0x8b22cbff#32).bind encodeInst = some 0x8b22cbff#32 ∧
    (decodeInst 0x8b22cbff#32).map instName = some "dataProcReg:add_ext" := by
  decide

theorem llvm_vec_and_x0_x1_x2 :
    (decodeInst 0x8a020020#32).bind encodeInst = some 0x8a020020#32 ∧
    (decodeInst 0x8a020020#32).map instName = some "dataProcReg:and_shifted" := by
  decide

theorem llvm_vec_orr_x0_x1_x2 :
    (decodeInst 0xaa020020#32).bind encodeInst = some 0xaa020020#32 ∧
    (decodeInst 0xaa020020#32).map instName = some "dataProcReg:orr_shifted" := by
  decide

theorem llvm_vec_eor_x0_x1_x2 :
    (decodeInst 0xca020020#32).bind encodeInst = some 0xca020020#32 ∧
    (decodeInst 0xca020020#32).map instName = some "dataProcReg:eor_shifted" := by
  decide

theorem llvm_vec_ands_x0_x1_x2 :
    (decodeInst 0xea020020#32).bind encodeInst = some 0xea020020#32 ∧
    (decodeInst 0xea020020#32).map instName = some "dataProcReg:ands_shifted" := by
  decide

theorem llvm_vec_adc_x0_x1_x2 :
    (decodeInst 0x9a020020#32).bind encodeInst = some 0x9a020020#32 ∧
    (decodeInst 0x9a020020#32).map instName = some "dataProcReg:adc" := by
  decide

theorem llvm_vec_sbc_x0_x1_x2 :
    (decodeInst 0xda020020#32).bind encodeInst = some 0xda020020#32 ∧
    (decodeInst 0xda020020#32).map instName = some "dataProcReg:sbc" := by
  decide

theorem llvm_vec_ccmp_x0_x1_0_eq :
    (decodeInst 0xfa410000#32).bind encodeInst = some 0xfa410000#32 ∧
    (decodeInst 0xfa410000#32).map instName = some "dataProcReg:ccmp_reg" := by
  decide

theorem llvm_vec_csel_x0_x1_x2_ne :
    (decodeInst 0x9a821020#32).bind encodeInst = some 0x9a821020#32 ∧
    (decodeInst 0x9a821020#32).map instName = some "dataProcReg:csel" := by
  decide

theorem llvm_vec_csinc_x0_x1_x2_lt :
    (decodeInst 0x9a82b420#32).bind encodeInst = some 0x9a82b420#32 ∧
    (decodeInst 0x9a82b420#32).map instName = some "dataProcReg:csinc" := by
  decide

theorem llvm_vec_madd_x0_x1_x2_x3 :
    (decodeInst 0x9b020c20#32).bind encodeInst = some 0x9b020c20#32 ∧
    (decodeInst 0x9b020c20#32).map instName = some "dataProcReg:madd" := by
  decide

theorem llvm_vec_msub_x0_x1_x2_x3 :
    (decodeInst 0x9b028c20#32).bind encodeInst = some 0x9b028c20#32 ∧
    (decodeInst 0x9b028c20#32).map instName = some "dataProcReg:msub" := by
  decide

theorem llvm_vec_udiv_x0_x1_x2 :
    (decodeInst 0x9ac20820#32).bind encodeInst = some 0x9ac20820#32 ∧
    (decodeInst 0x9ac20820#32).map instName = some "dataProcReg:udiv" := by
  decide

theorem llvm_vec_sdiv_x0_x1_x2 :
    (decodeInst 0x9ac20c20#32).bind encodeInst = some 0x9ac20c20#32 ∧
    (decodeInst 0x9ac20c20#32).map instName = some "dataProcReg:sdiv" := by
  decide

theorem llvm_vec_lslv_x0_x1_x2 :
    (decodeInst 0x9ac22020#32).bind encodeInst = some 0x9ac22020#32 ∧
    (decodeInst 0x9ac22020#32).map instName = some "dataProcReg:lslv" := by
  decide

theorem llvm_vec_rbit_x0_x1 :
    (decodeInst 0xdac00020#32).bind encodeInst = some 0xdac00020#32 ∧
    (decodeInst 0xdac00020#32).map instName = some "dataProcReg:rbit" := by
  decide

theorem llvm_vec_clz_x0_x1 :
    (decodeInst 0xdac01020#32).bind encodeInst = some 0xdac01020#32 ∧
    (decodeInst 0xdac01020#32).map instName = some "dataProcReg:clz" := by
  decide

theorem llvm_vec_crc32b_w0_w1_w2 :
    (decodeInst 0x1ac24020#32).bind encodeInst = some 0x1ac24020#32 ∧
    (decodeInst 0x1ac24020#32).map instName = some "dataProcReg:crc32b" := by
  decide

theorem llvm_vec_crc32x_w0_w1_x2 :
    (decodeInst 0x9ac24c20#32).bind encodeInst = some 0x9ac24c20#32 ∧
    (decodeInst 0x9ac24c20#32).map instName = some "dataProcReg:crc32x" := by
  decide

theorem llvm_vec_b_fwd :
    (decodeInst 0x14000010#32).bind encodeInst = some 0x14000010#32 ∧
    (decodeInst 0x14000010#32).map instName = some "branchSys:b" := by
  decide

theorem llvm_vec_b_back :
    (decodeInst 0x17fffff0#32).bind encodeInst = some 0x17fffff0#32 ∧
    (decodeInst 0x17fffff0#32).map instName = some "branchSys:b" := by
  decide

theorem llvm_vec_bl_fwd :
    (decodeInst 0x94000020#32).bind encodeInst = some 0x94000020#32 ∧
    (decodeInst 0x94000020#32).map instName = some "branchSys:bl" := by
  decide

theorem llvm_vec_b_eq_fwd :
    (decodeInst 0x54000100#32).bind encodeInst = some 0x54000100#32 ∧
    (decodeInst 0x54000100#32).map instName = some "branchSys:b_cond" := by
  decide

theorem llvm_vec_cbz_x0_fwd :
    (decodeInst 0xb4000120#32).bind encodeInst = some 0xb4000120#32 ∧
    (decodeInst 0xb4000120#32).map instName = some "branchSys:cbz" := by
  decide

theorem llvm_vec_cbnz_w0_back :
    (decodeInst 0x35fffee0#32).bind encodeInst = some 0x35fffee0#32 ∧
    (decodeInst 0x35fffee0#32).map instName = some "branchSys:cbnz" := by
  decide

theorem llvm_vec_tbz_x0_32_back :
    (decodeInst 0xb607fe00#32).bind encodeInst = some 0xb607fe00#32 ∧
    (decodeInst 0xb607fe00#32).map instName = some "branchSys:tbz" := by
  decide

theorem llvm_vec_tbz_x0_63_fwd :
    (decodeInst 0xb6f80200#32).bind encodeInst = some 0xb6f80200#32 ∧
    (decodeInst 0xb6f80200#32).map instName = some "branchSys:tbz" := by
  decide

theorem llvm_vec_tbnz_x0_32_fwd :
    (decodeInst 0xb7000200#32).bind encodeInst = some 0xb7000200#32 ∧
    (decodeInst 0xb7000200#32).map instName = some "branchSys:tbnz" := by
  decide

theorem llvm_vec_tbnz_x0_63_back :
    (decodeInst 0xb7fffe00#32).bind encodeInst = some 0xb7fffe00#32 ∧
    (decodeInst 0xb7fffe00#32).map instName = some "branchSys:tbnz" := by
  decide

theorem llvm_vec_br_x0 :
    (decodeInst 0xd61f0000#32).bind encodeInst = some 0xd61f0000#32 ∧
    (decodeInst 0xd61f0000#32).map instName = some "branchSys:br" := by
  decide

theorem llvm_vec_blr_x1 :
    (decodeInst 0xd63f0020#32).bind encodeInst = some 0xd63f0020#32 ∧
    (decodeInst 0xd63f0020#32).map instName = some "branchSys:blr" := by
  decide

theorem llvm_vec_ret_x30 :
    (decodeInst 0xd65f03c0#32).bind encodeInst = some 0xd65f03c0#32 ∧
    (decodeInst 0xd65f03c0#32).map instName = some "branchSys:ret" := by
  decide

theorem llvm_vec_retaa :
    (decodeInst 0xd65f0bff#32).bind encodeInst = some 0xd65f0bff#32 ∧
    (decodeInst 0xd65f0bff#32).map instName = some "branchSys:retaa" := by
  decide

theorem llvm_vec_retab :
    (decodeInst 0xd65f0fff#32).bind encodeInst = some 0xd65f0fff#32 ∧
    (decodeInst 0xd65f0fff#32).map instName = some "branchSys:retab" := by
  decide

theorem llvm_vec_eret :
    (decodeInst 0xd69f03e0#32).bind encodeInst = some 0xd69f03e0#32 ∧
    (decodeInst 0xd69f03e0#32).map instName = some "branchSys:eret" := by
  decide

theorem llvm_vec_eretaa :
    (decodeInst 0xd69f0bff#32).bind encodeInst = some 0xd69f0bff#32 ∧
    (decodeInst 0xd69f0bff#32).map instName = some "branchSys:eretaa" := by
  decide

theorem llvm_vec_eretab :
    (decodeInst 0xd69f0fff#32).bind encodeInst = some 0xd69f0fff#32 ∧
    (decodeInst 0xd69f0fff#32).map instName = some "branchSys:eretab" := by
  decide

theorem llvm_vec_svc_0 :
    (decodeInst 0xd4000001#32).bind encodeInst = some 0xd4000001#32 ∧
    (decodeInst 0xd4000001#32).map instName = some "branchSys:svc" := by
  decide

theorem llvm_vec_hvc_0 :
    (decodeInst 0xd4000002#32).bind encodeInst = some 0xd4000002#32 ∧
    (decodeInst 0xd4000002#32).map instName = some "branchSys:hvc" := by
  decide

theorem llvm_vec_smc_0 :
    (decodeInst 0xd4000003#32).bind encodeInst = some 0xd4000003#32 ∧
    (decodeInst 0xd4000003#32).map instName = some "branchSys:smc" := by
  decide

theorem llvm_vec_brk_0 :
    (decodeInst 0xd4200000#32).bind encodeInst = some 0xd4200000#32 ∧
    (decodeInst 0xd4200000#32).map instName = some "branchSys:brk" := by
  decide

theorem llvm_vec_nop :
    (decodeInst 0xd503201f#32).bind encodeInst = some 0xd503201f#32 ∧
    (decodeInst 0xd503201f#32).map instName = some "branchSys:nop" := by
  decide

theorem llvm_vec_dmb_ish :
    (decodeInst 0xd5033bbf#32).bind encodeInst = some 0xd5033bbf#32 ∧
    (decodeInst 0xd5033bbf#32).map instName = some "branchSys:dmb" := by
  decide

theorem llvm_vec_dmb_ishst :
    (decodeInst 0xd5033abf#32).bind encodeInst = some 0xd5033abf#32 ∧
    (decodeInst 0xd5033abf#32).map instName = some "branchSys:dmb" := by
  decide

theorem llvm_vec_dsb_sy :
    (decodeInst 0xd5033f9f#32).bind encodeInst = some 0xd5033f9f#32 ∧
    (decodeInst 0xd5033f9f#32).map instName = some "branchSys:dsb" := by
  decide

theorem llvm_vec_isb :
    (decodeInst 0xd5033fdf#32).bind encodeInst = some 0xd5033fdf#32 ∧
    (decodeInst 0xd5033fdf#32).map instName = some "branchSys:isb" := by
  decide

theorem llvm_vec_sb :
    (decodeInst 0xd50330ff#32).bind encodeInst = some 0xd50330ff#32 ∧
    (decodeInst 0xd50330ff#32).map instName = some "branchSys:sb" := by
  decide

theorem llvm_vec_csdb :
    (decodeInst 0xd503229f#32).bind encodeInst = some 0xd503229f#32 ∧
    (decodeInst 0xd503229f#32).map instName = some "branchSys:csdb" := by
  decide

theorem llvm_vec_paciasp :
    (decodeInst 0xd503233f#32).bind encodeInst = some 0xd503233f#32 ∧
    (decodeInst 0xd503233f#32).map instName = some "branchSys:paciasp" := by
  decide

theorem llvm_vec_pacibsp :
    (decodeInst 0xd503237f#32).bind encodeInst = some 0xd503237f#32 ∧
    (decodeInst 0xd503237f#32).map instName = some "branchSys:pacibsp" := by
  decide

theorem llvm_vec_autiasp :
    (decodeInst 0xd50323bf#32).bind encodeInst = some 0xd50323bf#32 ∧
    (decodeInst 0xd50323bf#32).map instName = some "branchSys:autiasp" := by
  decide

theorem llvm_vec_autibsp :
    (decodeInst 0xd50323ff#32).bind encodeInst = some 0xd50323ff#32 ∧
    (decodeInst 0xd50323ff#32).map instName = some "branchSys:autibsp" := by
  decide

theorem llvm_vec_pacia_x0_x1 :
    (decodeInst 0xdac10020#32).bind encodeInst = some 0xdac10020#32 ∧
    (decodeInst 0xdac10020#32).map instName = some "branchSys:pacia" := by
  decide

theorem llvm_vec_pacib_x0_x1 :
    (decodeInst 0xdac10420#32).bind encodeInst = some 0xdac10420#32 ∧
    (decodeInst 0xdac10420#32).map instName = some "branchSys:pacib" := by
  decide

theorem llvm_vec_pacda_x0_x1 :
    (decodeInst 0xdac10820#32).bind encodeInst = some 0xdac10820#32 ∧
    (decodeInst 0xdac10820#32).map instName = some "branchSys:pacda" := by
  decide

theorem llvm_vec_pacdb_x0_x1 :
    (decodeInst 0xdac10c20#32).bind encodeInst = some 0xdac10c20#32 ∧
    (decodeInst 0xdac10c20#32).map instName = some "branchSys:pacdb" := by
  decide

theorem llvm_vec_autia_x0_x1 :
    (decodeInst 0xdac11020#32).bind encodeInst = some 0xdac11020#32 ∧
    (decodeInst 0xdac11020#32).map instName = some "branchSys:autia" := by
  decide

theorem llvm_vec_autib_x0_x1 :
    (decodeInst 0xdac11420#32).bind encodeInst = some 0xdac11420#32 ∧
    (decodeInst 0xdac11420#32).map instName = some "branchSys:autib" := by
  decide

theorem llvm_vec_autda_x0_x1 :
    (decodeInst 0xdac11820#32).bind encodeInst = some 0xdac11820#32 ∧
    (decodeInst 0xdac11820#32).map instName = some "branchSys:autda" := by
  decide

theorem llvm_vec_autdb_x0_x1 :
    (decodeInst 0xdac11c20#32).bind encodeInst = some 0xdac11c20#32 ∧
    (decodeInst 0xdac11c20#32).map instName = some "branchSys:autdb" := by
  decide

theorem llvm_vec_paciza_x0 :
    (decodeInst 0xdac123e0#32).bind encodeInst = some 0xdac123e0#32 ∧
    (decodeInst 0xdac123e0#32).map instName = some "branchSys:paciza" := by
  decide

theorem llvm_vec_pacizb_x0 :
    (decodeInst 0xdac127e0#32).bind encodeInst = some 0xdac127e0#32 ∧
    (decodeInst 0xdac127e0#32).map instName = some "branchSys:pacizb" := by
  decide

theorem llvm_vec_autiza_x0 :
    (decodeInst 0xdac133e0#32).bind encodeInst = some 0xdac133e0#32 ∧
    (decodeInst 0xdac133e0#32).map instName = some "branchSys:autiza" := by
  decide

theorem llvm_vec_autizb_x0 :
    (decodeInst 0xdac137e0#32).bind encodeInst = some 0xdac137e0#32 ∧
    (decodeInst 0xdac137e0#32).map instName = some "branchSys:autizb" := by
  decide

theorem llvm_vec_xpaci_x0 :
    (decodeInst 0xdac143e0#32).bind encodeInst = some 0xdac143e0#32 ∧
    (decodeInst 0xdac143e0#32).map instName = some "branchSys:xpaci" := by
  decide

theorem llvm_vec_xpacd_x0 :
    (decodeInst 0xdac147e0#32).bind encodeInst = some 0xdac147e0#32 ∧
    (decodeInst 0xdac147e0#32).map instName = some "branchSys:xpacd" := by
  decide

theorem llvm_vec_bti :
    (decodeInst 0xd503241f#32).bind encodeInst = some 0xd503241f#32 ∧
    (decodeInst 0xd503241f#32).map instName = some "branchSys:bti" := by
  decide

theorem llvm_vec_bti_c :
    (decodeInst 0xd503245f#32).bind encodeInst = some 0xd503245f#32 ∧
    (decodeInst 0xd503245f#32).map instName = some "branchSys:bti_c" := by
  decide

theorem llvm_vec_bti_j :
    (decodeInst 0xd503249f#32).bind encodeInst = some 0xd503249f#32 ∧
    (decodeInst 0xd503249f#32).map instName = some "branchSys:bti_j" := by
  decide

theorem llvm_vec_bti_jc :
    (decodeInst 0xd50324df#32).bind encodeInst = some 0xd50324df#32 ∧
    (decodeInst 0xd50324df#32).map instName = some "branchSys:bti_jc" := by
  decide

theorem llvm_vec_mrs_sctlr_el1 :
    (decodeInst 0xd5381000#32).bind encodeInst = some 0xd5381000#32 ∧
    (decodeInst 0xd5381000#32).map instName = some "branchSys:mrs" := by
  decide

theorem llvm_vec_mrs_sp_el2 :
    (decodeInst 0xd53e4100#32).bind encodeInst = some 0xd53e4100#32 ∧
    (decodeInst 0xd53e4100#32).map instName = some "branchSys:mrs" := by
  decide

theorem llvm_vec_mrs_tpidr_el1 :
    (decodeInst 0xd538d080#32).bind encodeInst = some 0xd538d080#32 ∧
    (decodeInst 0xd538d080#32).map instName = some "branchSys:mrs" := by
  decide

theorem llvm_vec_mrs_currentel :
    (decodeInst 0xd5384240#32).bind encodeInst = some 0xd5384240#32 ∧
    (decodeInst 0xd5384240#32).map instName = some "branchSys:mrs" := by
  decide

theorem llvm_vec_msr_tpidr_el1 :
    (decodeInst 0xd518d080#32).bind encodeInst = some 0xd518d080#32 ∧
    (decodeInst 0xd518d080#32).map instName = some "branchSys:msr_reg" := by
  decide

theorem llvm_vec_tlbi_vmalle1is :
    (decodeInst 0xd508831f#32).bind encodeInst = some 0xd508831f#32 ∧
    (decodeInst 0xd508831f#32).map instName = some "branchSys:tlbi" := by
  decide

theorem llvm_vec_tlbi_vae1is :
    (decodeInst 0xd5088320#32).bind encodeInst = some 0xd5088320#32 ∧
    (decodeInst 0xd5088320#32).map instName = some "branchSys:tlbi" := by
  decide

theorem llvm_vec_tlbi_aside1is :
    (decodeInst 0xd5088340#32).bind encodeInst = some 0xd5088340#32 ∧
    (decodeInst 0xd5088340#32).map instName = some "branchSys:tlbi" := by
  decide

theorem llvm_vec_dc_cvau :
    (decodeInst 0xd50b7b20#32).bind encodeInst = some 0xd50b7b20#32 ∧
    (decodeInst 0xd50b7b20#32).map instName = some "branchSys:dc" := by
  decide

theorem llvm_vec_dc_cvac :
    (decodeInst 0xd50b7a20#32).bind encodeInst = some 0xd50b7a20#32 ∧
    (decodeInst 0xd50b7a20#32).map instName = some "branchSys:dc" := by
  decide

theorem llvm_vec_dc_civac :
    (decodeInst 0xd50b7e20#32).bind encodeInst = some 0xd50b7e20#32 ∧
    (decodeInst 0xd50b7e20#32).map instName = some "branchSys:dc" := by
  decide

theorem llvm_vec_ic_ialluis :
    (decodeInst 0xd508711f#32).bind encodeInst = some 0xd508711f#32 ∧
    (decodeInst 0xd508711f#32).map instName = some "branchSys:ic" := by
  decide

theorem llvm_vec_ic_ivau :
    (decodeInst 0xd50b7520#32).bind encodeInst = some 0xd50b7520#32 ∧
    (decodeInst 0xd50b7520#32).map instName = some "branchSys:ic" := by
  decide

theorem llvm_vec_ldr_x0_x1 :
    (decodeInst 0xf9400020#32).bind encodeInst = some 0xf9400020#32 ∧
    (decodeInst 0xf9400020#32).map instName = some "loadStore:ldr" := by
  decide

theorem llvm_vec_str_x0_x1 :
    (decodeInst 0xf9000020#32).bind encodeInst = some 0xf9000020#32 ∧
    (decodeInst 0xf9000020#32).map instName = some "loadStore:str" := by
  decide

theorem llvm_vec_ldr_w0_x1_4 :
    (decodeInst 0xb9400420#32).bind encodeInst = some 0xb9400420#32 ∧
    (decodeInst 0xb9400420#32).map instName = some "loadStore:ldr" := by
  decide

theorem llvm_vec_ldrb_w0_x1 :
    (decodeInst 0x39400020#32).bind encodeInst = some 0x39400020#32 ∧
    (decodeInst 0x39400020#32).map instName = some "loadStore:ldr" := by
  decide

theorem llvm_vec_ldrh_w0_x1 :
    (decodeInst 0x79400020#32).bind encodeInst = some 0x79400020#32 ∧
    (decodeInst 0x79400020#32).map instName = some "loadStore:ldr" := by
  decide

theorem llvm_vec_ldrsb_x0_x1 :
    (decodeInst 0x39800020#32).bind encodeInst = some 0x39800020#32 ∧
    (decodeInst 0x39800020#32).map instName = some "loadStore:ldr" := by
  decide

theorem llvm_vec_ldr_x0_x1_x2_lsl3 :
    (decodeInst 0xf8627820#32).bind encodeInst = some 0xf8627820#32 ∧
    (decodeInst 0xf8627820#32).map instName = some "loadStore:ldr" := by
  decide

theorem llvm_vec_ldr_lit_x0_fwd :
    (decodeInst 0x58000200#32).bind encodeInst = some 0x58000200#32 ∧
    (decodeInst 0x58000200#32).map instName = some "loadStore:ldr_lit" := by
  decide

theorem llvm_vec_ldrsw_lit_x0_fwd :
    (decodeInst 0x98000200#32).bind encodeInst = some 0x98000200#32 ∧
    (decodeInst 0x98000200#32).map instName = some "loadStore:ldr_lit" := by
  decide

theorem llvm_vec_ldp_x0_x1_x2_16 :
    (decodeInst 0xa9410440#32).bind encodeInst = some 0xa9410440#32 ∧
    (decodeInst 0xa9410440#32).map instName = some "loadStore:ldp" := by
  decide

theorem llvm_vec_ldp_x0_x1_x2_neg16 :
    (decodeInst 0xa97f0440#32).bind encodeInst = some 0xa97f0440#32 ∧
    (decodeInst 0xa97f0440#32).map instName = some "loadStore:ldp" := by
  decide

theorem llvm_vec_stp_x29_x30_sp_pre :
    (decodeInst 0xa9bf7bfd#32).bind encodeInst = some 0xa9bf7bfd#32 ∧
    (decodeInst 0xa9bf7bfd#32).map instName = some "loadStore:stp" := by
  decide

theorem llvm_vec_stp_xzr_xzr_sp_pre :
    (decodeInst 0xa9bf7fff#32).bind encodeInst = some 0xa9bf7fff#32 ∧
    (decodeInst 0xa9bf7fff#32).map instName = some "loadStore:stp" := by
  decide

theorem llvm_vec_ldp_x29_x30_sp_post :
    (decodeInst 0xa8c17bfd#32).bind encodeInst = some 0xa8c17bfd#32 ∧
    (decodeInst 0xa8c17bfd#32).map instName = some "loadStore:ldp" := by
  decide

theorem llvm_vec_ldar_x0_x1 :
    (decodeInst 0xc8dffc20#32).bind encodeInst = some 0xc8dffc20#32 ∧
    (decodeInst 0xc8dffc20#32).map instName = some "loadStore:ldar" := by
  decide

theorem llvm_vec_stlr_x0_x1 :
    (decodeInst 0xc89ffc20#32).bind encodeInst = some 0xc89ffc20#32 ∧
    (decodeInst 0xc89ffc20#32).map instName = some "loadStore:stlr" := by
  decide

theorem llvm_vec_ldapr_x0_x1 :
    (decodeInst 0xf8bfc020#32).bind encodeInst = some 0xf8bfc020#32 ∧
    (decodeInst 0xf8bfc020#32).map instName = some "loadStore:ldapr" := by
  decide

theorem llvm_vec_ldaxr_x0_x1 :
    (decodeInst 0xc85ffc20#32).bind encodeInst = some 0xc85ffc20#32 ∧
    (decodeInst 0xc85ffc20#32).map instName = some "loadStore:ldxr" := by
  decide

theorem llvm_vec_stlxr_w0_x1_x2 :
    (decodeInst 0xc800fc41#32).bind encodeInst = some 0xc800fc41#32 ∧
    (decodeInst 0xc800fc41#32).map instName = some "loadStore:stxr" := by
  decide

theorem llvm_vec_clrex :
    (decodeInst 0xd5033f5f#32).bind encodeInst = some 0xd5033f5f#32 ∧
    (decodeInst 0xd5033f5f#32).map instName = some "loadStore:clrex" := by
  decide

theorem llvm_vec_ldaddal_x0_x1_x2 :
    (decodeInst 0xf8e00041#32).bind encodeInst = some 0xf8e00041#32 ∧
    (decodeInst 0xf8e00041#32).map instName = some "loadStore:ldatomic" := by
  decide

theorem llvm_vec_swpal_x0_x1_x2 :
    (decodeInst 0xf8e08041#32).bind encodeInst = some 0xf8e08041#32 ∧
    (decodeInst 0xf8e08041#32).map instName = some "loadStore:swp" := by
  decide

theorem llvm_vec_casal_x0_x1_x2 :
    (decodeInst 0xc8e0fc41#32).bind encodeInst = some 0xc8e0fc41#32 ∧
    (decodeInst 0xc8e0fc41#32).map instName = some "loadStore:cas" := by
  decide

theorem llvm_vec_caspal_x0_x2_x4 :
    (decodeInst 0x4860fc82#32).bind encodeInst = some 0x4860fc82#32 ∧
    (decodeInst 0x4860fc82#32).map instName = some "loadStore:casp" := by
  decide

theorem llvm_vec_ldr_q0_x1 :
    (decodeInst 0x3dc00020#32).bind encodeInst = some 0x3dc00020#32 ∧
    (decodeInst 0x3dc00020#32).map instName = some "loadStore:ldr_fp" := by
  decide

theorem llvm_vec_str_q0_x1 :
    (decodeInst 0x3d800020#32).bind encodeInst = some 0x3d800020#32 ∧
    (decodeInst 0x3d800020#32).map instName = some "loadStore:str_fp" := by
  decide

theorem llvm_vec_ldp_q0_q1_x0_post :
    (decodeInst 0xacc10400#32).bind encodeInst = some 0xacc10400#32 ∧
    (decodeInst 0xacc10400#32).map instName = some "loadStore:ldp_fp" := by
  decide

theorem llvm_vec_fadd_s0_s1_s2 :
    (decodeInst 0x1e222820#32).bind encodeInst = some 0x1e222820#32 ∧
    (decodeInst 0x1e222820#32).map instName = some "simdFp:fadd" := by
  decide

theorem llvm_vec_fadd_d0_d1_d2 :
    (decodeInst 0x1e622820#32).bind encodeInst = some 0x1e622820#32 ∧
    (decodeInst 0x1e622820#32).map instName = some "simdFp:fadd" := by
  decide

theorem llvm_vec_fsub_d0_d1_d2 :
    (decodeInst 0x1e623820#32).bind encodeInst = some 0x1e623820#32 ∧
    (decodeInst 0x1e623820#32).map instName = some "simdFp:fsub" := by
  decide

theorem llvm_vec_fmul_d0_d1_d2 :
    (decodeInst 0x1e620820#32).bind encodeInst = some 0x1e620820#32 ∧
    (decodeInst 0x1e620820#32).map instName = some "simdFp:fmul" := by
  decide

theorem llvm_vec_fdiv_d0_d1_d2 :
    (decodeInst 0x1e621820#32).bind encodeInst = some 0x1e621820#32 ∧
    (decodeInst 0x1e621820#32).map instName = some "simdFp:fdiv" := by
  decide

theorem llvm_vec_fmadd_d0_d1_d2_d3 :
    (decodeInst 0x1f420c20#32).bind encodeInst = some 0x1f420c20#32 ∧
    (decodeInst 0x1f420c20#32).map instName = some "simdFp:fmadd" := by
  decide

theorem llvm_vec_fcmp_d0_d1 :
    (decodeInst 0x1e612000#32).bind encodeInst = some 0x1e612000#32 ∧
    (decodeInst 0x1e612000#32).map instName = some "simdFp:fcmp" := by
  decide

theorem llvm_vec_fcmp_d0_zero :
    (decodeInst 0x1e602008#32).bind encodeInst = some 0x1e602008#32 ∧
    (decodeInst 0x1e602008#32).map instName = some "simdFp:fcmp" := by
  decide

theorem llvm_vec_fcsel_d0_d1_d2_eq :
    (decodeInst 0x1e620c20#32).bind encodeInst = some 0x1e620c20#32 ∧
    (decodeInst 0x1e620c20#32).map instName = some "simdFp:fcsel" := by
  decide

theorem llvm_vec_scvtf_d0_x1 :
    (decodeInst 0x9e620020#32).bind encodeInst = some 0x9e620020#32 ∧
    (decodeInst 0x9e620020#32).map instName = some "simdFp:scvtf" := by
  decide

theorem llvm_vec_fcvtzs_x0_d1 :
    (decodeInst 0x9e780020#32).bind encodeInst = some 0x9e780020#32 ∧
    (decodeInst 0x9e780020#32).map instName = some "simdFp:fcvtzs" := by
  decide

theorem llvm_vec_dup_8h_v0_w1 :
    (decodeInst 0x4e020c20#32).bind encodeInst = some 0x4e020c20#32 ∧
    (decodeInst 0x4e020c20#32).map instName = some "simdFp:dup_gpr" := by
  decide

theorem llvm_vec_umov_x0_v1_d0 :
    (decodeInst 0x4e083c20#32).bind encodeInst = some 0x4e083c20#32 ∧
    (decodeInst 0x4e083c20#32).map instName = some "simdFp:umov" := by
  decide

theorem llvm_vec_smov_x0_v1_b0 :
    (decodeInst 0x4e012c20#32).bind encodeInst = some 0x4e012c20#32 ∧
    (decodeInst 0x4e012c20#32).map instName = some "simdFp:smov" := by
  decide

theorem llvm_vec_tbl_16b_v0_v1_v0 :
    (decodeInst 0x4e000020#32).bind encodeInst = some 0x4e000020#32 ∧
    (decodeInst 0x4e000020#32).map instName = some "simdFp:tbl" := by
  decide

theorem llvm_vec_tbl_16b_v0_v1_v16 :
    (decodeInst 0x4e100020#32).bind encodeInst = some 0x4e100020#32 ∧
    (decodeInst 0x4e100020#32).map instName = some "simdFp:tbl" := by
  decide

theorem llvm_vec_tbx_16b_v0_v1_v0 :
    (decodeInst 0x4e001020#32).bind encodeInst = some 0x4e001020#32 ∧
    (decodeInst 0x4e001020#32).map instName = some "simdFp:tbx" := by
  decide

theorem llvm_vec_zip1_16b_v0_v1_v0 :
    (decodeInst 0x4e003820#32).bind encodeInst = some 0x4e003820#32 ∧
    (decodeInst 0x4e003820#32).map instName = some "simdFp:zip1" := by
  decide

theorem llvm_vec_uzp1_16b_v0_v1_v0 :
    (decodeInst 0x4e001820#32).bind encodeInst = some 0x4e001820#32 ∧
    (decodeInst 0x4e001820#32).map instName = some "simdFp:uzp1" := by
  decide

theorem llvm_vec_trn1_16b_v0_v1_v0 :
    (decodeInst 0x4e002820#32).bind encodeInst = some 0x4e002820#32 ∧
    (decodeInst 0x4e002820#32).map instName = some "simdFp:trn1" := by
  decide

theorem llvm_vec_addv_16b_b0_v1 :
    (decodeInst 0x4e31b820#32).bind encodeInst = some 0x4e31b820#32 ∧
    (decodeInst 0x4e31b820#32).map instName = some "simdFp:addv" := by
  decide

theorem llvm_vec_aese_v0_v1 :
    (decodeInst 0x4e284820#32).bind encodeInst = some 0x4e284820#32 ∧
    (decodeInst 0x4e284820#32).map instName = some "simdFp:aese" := by
  decide

theorem llvm_vec_aesmc_v0_v1 :
    (decodeInst 0x4e286820#32).bind encodeInst = some 0x4e286820#32 ∧
    (decodeInst 0x4e286820#32).map instName = some "simdFp:aesmc" := by
  decide

theorem llvm_vec_pmull_1q_v0_v1_v2 :
    (decodeInst 0x0ee2e020#32).bind encodeInst = some 0x0ee2e020#32 ∧
    (decodeInst 0x0ee2e020#32).map instName = some "simdFp:pmull" := by
  decide

theorem llvm_vec_ptrue_p0_b :
    (decodeInst 0x2518e3e0#32).bind encodeInst = some 0x2518e3e0#32 ∧
    (decodeInst 0x2518e3e0#32).map instName = some "simdFp:ptrue" := by
  decide

theorem llvm_vec_whilelt_p0_s_x1_x2 :
    (decodeInst 0x25a21420#32).bind encodeInst = some 0x25a21420#32 ∧
    (decodeInst 0x25a21420#32).map instName = some "simdFp:whilelt" := by
  decide

theorem test_decode_add_imm :
    decodeInst 0x91004020#32 = some (.dataProcImm (.addImm true false 16#12 1#5 0#5)) := by
  decide

theorem test_decode_adrp :
    decodeInst 0x90000020#32 = some (.dataProcImm (.adrp 4#21 0#5)) := by
  decide

theorem test_decode_movz :
    decodeInst 0xd2800540#32 = some (.dataProcImm (.movz true 0#2 42#16 0#5)) := by
  decide

theorem test_decode_add_reg :
    decodeInst 0x8b020020#32 =
      some (.dataProcReg (.addShifted true 0#5 1#5 2#5 .lsl 0#6)) := by
  decide

theorem test_decode_subs_reg :
    decodeInst 0xeb020020#32 =
      some (.dataProcReg (.subsShifted true 0#5 1#5 2#5 .lsl 0#6)) := by
  decide

theorem test_decode_udiv :
    decodeInst 0x9ac20820#32 = some (.dataProcReg (.udiv true 0#5 1#5 2#5)) := by
  decide

theorem test_decode_bti_jc :
    decodeInst 0xd50324df#32 = some (.branchSys (.bti .jc)) := by
  decide

theorem test_decode_retab :
    decodeInst 0xd65f0fff#32 = some (.branchSys .retab) := by
  decide

theorem test_decode_eret :
    decodeInst 0xd69f03e0#32 = some (.branchSys .eret) := by
  decide

theorem test_decode_dmb_ish :
    decodeInst 0xd5033bbf#32 = some (.branchSys (.dmb .ish .full)) := by
  decide

theorem test_decode_dsb_sy :
    decodeInst 0xd5033f9f#32 = some (.branchSys (.dsb .sy .full)) := by
  decide

theorem test_decode_clrex :
    decodeInst 0xd5033f5f#32 = some (.loadStore (.clrex 15#4)) := by
  decide

theorem test_decode_ldar_x0_x1 :
    decodeInst 0xc8dffc20#32 = some (.loadStore (.ldar .x64 0#5 1#5)) := by
  decide

theorem test_decode_stlr_x0_x1 :
    decodeInst 0xc89ffc20#32 = some (.loadStore (.stlr .x64 0#5 1#5)) := by
  decide

theorem test_decode_fadd_d0_d1_d2 :
    decodeInst 0x1e622820#32 = some (.simdFp (.fadd .f64 0#5 1#5 2#5)) := by
  decide

theorem test_decode_aesmc :
    decodeInst 0x4e286820#32 = some (.simdFp (.aesmc 0#5 1#5)) := by
  decide

theorem test_decode_rejects_reserved_and_noncanonical :
    decodeInst 0x4ee00820#32 = none ∧
    decodeInst 0x4e060c20#32 = none ∧
    decodeInst 0x6e1e3c20#32 = none ∧
    decodeInst 0x1e7f2008#32 = none ∧
    decodeInst 0xd50b7380#32 = none ∧
    decodeInst 0xd50f7fe0#32 = none ∧
    decodeInst 0xd50f8fe0#32 = none ∧
    decodeInst 0x00000000#32 = none := by
  decide

theorem test_step_add_concrete :
    let st0 : SystemState :=
      { pe := writeGpr64 (writeGpr64 ArchState.init 1#5 19#64) 2#5 23#64 }
    let st1 := stepPe (st0.withCodeWord 0#64 0x8b020020#32)
    readGpr64 st1.pe 0#5 = 42#64 ∧ st1.pe.pc = 4#64 := by
  decide

theorem test_step_il_traps_concrete :
    let p := { PState.default with il := true }
    let st0 : SystemState := { pe := { ArchState.init with pstate := p, pc := 0x1000#64 } }
    let st1 := stepPe st0
    BitVec.extractLsb' 26 6 (readSysReg st1.pe SysRegId.ESR_EL1) = 0x0e#6 ∧
    readSysReg st1.pe SysRegId.ELR_EL1 = 0x1000#64 := by
  decide

theorem test_step_bti_violation_concrete :
    let p := { PState.default with btype := 2#2 }
    let st0 : SystemState := { pe := { ArchState.init with pstate := p, pc := 0#64 } }
    let st1 := stepPe (st0.withCodeWord 0#64 0xd503201f#32)
    BitVec.extractLsb' 26 6 (readSysReg st1.pe SysRegId.ESR_EL1) = 0x0d#6 := by
  decide

theorem test_step_bti_c_accepts_concrete :
    let p := { PState.default with btype := 2#2 }
    let st0 : SystemState := { pe := { ArchState.init with pstate := p, pc := 0#64 } }
    let st1 := stepPe (st0.withCodeWord 0#64 0xd503245f#32)
    st1.pe.pstate.btype = 0#2 ∧ st1.pe.pc = 4#64 := by
  decide

theorem test_step_bti_exempts_brk_concrete :
    let p := { PState.default with btype := 2#2 }
    let st0 : SystemState := { pe := { ArchState.init with pstate := p, pc := 0#64 } }
    let st1 := stepPe (st0.withCodeWord 0#64 0xd4200000#32)
    BitVec.extractLsb' 26 6 (readSysReg st1.pe SysRegId.ESR_EL1) = 0x3c#6 := by
  decide

theorem test_step_two_steps_movz_add :
    let st0 : SystemState :=
      ({ pe := ArchState.init } : SystemState)
        |>.withCodeWord 0#64 0xd2800541#32
        |>.withCodeWord 4#64 0x91002020#32
    let st2 := runSteps 2 st0
    readGpr64 st2.pe 0#5 = 50#64 ∧ st2.pe.pc = 8#64 := by
  decide

theorem test_step_el0_mrs_traps_concrete :
    let p := { PState.default with el := .el0 }
    let st0 : SystemState := { pe := { ArchState.init with pstate := p, pc := 0#64 } }
    let st1 := stepPe (st0.withCodeWord 0#64 0xd5381000#32)
    BitVec.extractLsb' 26 6 (readSysReg st1.pe SysRegId.ESR_EL1) = 0x18#6 := by
  decide

theorem test_step_fpen_matrix_concrete :
    let runAt (el : ExceptionLevel) (fpen : BitVec 2) :=
      let p := { PState.default with el := el }
      let pe0 := writeSysReg { ArchState.init with pstate := p, pc := 0#64 }
        SysRegId.CPACR_EL1 (BitVec.zeroExtend 64 fpen <<< 20)
      stepPe (({ pe := pe0 } : SystemState).withCodeWord 0#64 0x1e222820#32)
    BitVec.extractLsb' 26 6 (readSysReg (runAt .el0 0#2).pe SysRegId.ESR_EL1) = 0x07#6 ∧
    BitVec.extractLsb' 26 6 (readSysReg (runAt .el1 0#2).pe SysRegId.ESR_EL1) = 0x07#6 ∧
    BitVec.extractLsb' 26 6 (readSysReg (runAt .el0 1#2).pe SysRegId.ESR_EL1) = 0x07#6 ∧
    (runAt .el1 1#2).pe.pc = 4#64 ∧
    (runAt .el0 3#2).pe.pc = 4#64 ∧
    (runAt .el1 3#2).pe.pc = 4#64 := by
  decide

theorem test_step_ldr_fp_fpen_traps_concrete :
    let st0 : SystemState := { pe := { ArchState.init with pc := 0#64 } }
    let st1 := stepPe (st0.withCodeWord 0#64 0x3dc00020#32)
    BitVec.extractLsb' 26 6 (readSysReg st1.pe SysRegId.ESR_EL1) = 0x07#6 := by
  decide

theorem test_step_pc_misaligned_concrete :
    let st0 : SystemState := { pe := { ArchState.init with pc := 2#64 } }
    let st1 := stepPe st0
    BitVec.extractLsb' 26 6 (readSysReg st1.pe SysRegId.ESR_EL1) = 0x22#6 ∧
    readSysReg st1.pe SysRegId.FAR_EL1 = 2#64 := by
  decide

theorem test_step_irq_preempts_and_preserves_esr_far :
    let p := { PState.default with i := false }
    let pe0 := writeSysReg (writeSysReg { ArchState.init with pstate := p, pc := 0x2000#64 }
      SysRegId.ESR_EL1 0xdeadbeef#64) SysRegId.FAR_EL1 0xcafebabe#64
    let g : GicState := { GicState.init with
      enabled := fun id => id == 32
      pending := fun id => id == 32
      priority := fun _ => 0x10#8 }
    let st0 : SystemState :=
      { pe := pe0
        gic := g
        pendingIrq := some 32 }
    let st1 := stepPe st0
    st1.pe.pc = 0x280#64 ∧
    st1.gic.active 32 = true ∧
    st1.gic.pending 32 = false ∧
    readSysReg st1.pe SysRegId.ESR_EL1 = 0xdeadbeef#64 ∧
    readSysReg st1.pe SysRegId.FAR_EL1 = 0xcafebabe#64 := by
  decide

theorem test_subs_carry_not_borrow :
    let s1 := writeGpr64 (writeGpr64 ArchState.init 1#5 1#64) 2#5 1#64
    let s2 := writeGpr64 (writeGpr64 ArchState.init 1#5 0#64) 2#5 1#64
    let r1 := execDataProcReg (.subsShifted true 0#5 1#5 2#5 .lsl 0#6) s1
    let r2 := execDataProcReg (.subsShifted true 0#5 1#5 2#5 .lsl 0#6) s2
    (match r1 with | Except.ok s => s.pstate.c && s.pstate.z | _ => false) = true ∧
    (match r2 with | Except.ok s => !s.pstate.c && s.pstate.n | _ => false) = true := by
  decide

theorem test_sp_vs_xzr_and_stp_xzr_sp :
    let s0 := writeSp (writeGpr64 ArchState.init 2#5 77#64) 0x1000#64
    let rAddSp := execDataProcImm (.addImm true false 16#12 31#5 0#5) s0
    let rAddXzr := execDataProcReg (.addShifted true 0#5 31#5 2#5 .lsl 0#6) s0
    let rStp := execLoadStore (flatMemBus) (.stp .x64 31#5 31#5 31#5 (.preIndex 0x7e#7)) s0
    (match rAddSp with | Except.ok s => readGpr64 s 0#5 == 0x1010#64 | _ => false) = true ∧
    (match rAddXzr with | Except.ok s => readGpr64 s 0#5 == 77#64 | _ => false) = true ∧
    (match rStp with | Except.ok s => readSp s == 0xff0#64 | _ => false) = true := by
  decide

theorem test_udiv_sdiv_edge_cases :
    let s0 := writeGpr64 (writeGpr64 ArchState.init 1#5 0x8000000000000000#64) 2#5 0xffffffffffffffff#64
    let sZ := writeGpr64 (writeGpr64 ArchState.init 1#5 42#64) 2#5 0#64
    let ru := execDataProcReg (.udiv true 0#5 1#5 2#5) sZ
    let rs := execDataProcReg (.sdiv true 0#5 1#5 2#5) sZ
    let rm := execDataProcReg (.sdiv true 0#5 1#5 2#5) s0
    (match ru with | Except.ok s => readGpr64 s 0#5 == 0#64 | _ => false) = true ∧
    (match rs with | Except.ok s => readGpr64 s 0#5 == 0#64 | _ => false) = true ∧
    (match rm with | Except.ok s => readGpr64 s 0#5 == 0x8000000000000000#64 | _ => false) = true := by
  decide

theorem test_stxr_polarity_and_str_clears_excl :
    let sBase := writeGpr64 (writeGpr64 ArchState.init 1#5 0x1234#64) 2#5 0x2000#64
    let sExcl := { sBase with excl := { valid := true, addr := 0x2000#64, sizeBytes := 8 } }
    let rOk := execLoadStore flatMemBus (.stxr false .x64 0#5 1#5 2#5) sExcl
    let rFail := execLoadStore flatMemBus (.stxr false .x64 0#5 1#5 2#5) sBase
    let rStr := execLoadStore flatMemBus (.ldstReg false false false .x64 1#5 2#5 (.uimm 0#12)) sExcl
    (match rOk with | Except.ok s => readGpr64 s 0#5 == 0#64 && !s.excl.valid | _ => false) = true ∧
    (match rFail with | Except.ok s => readGpr64 s 0#5 == 1#64 | _ => false) = true ∧
    (match rStr with | Except.ok s => !s.excl.valid | _ => false) = true := by
  decide

theorem test_cas_match_and_mismatch :
    let m0 := MemMap.empty.writeLe64 0x2000#64 0xaa#64
    let sMatch := { writeGpr64 (writeGpr64 (writeGpr64 ArchState.init 0#5 0xaa#64) 1#5 0xbb#64) 2#5 0x2000#64 with mem := m0 }
    let sMiss := { writeGpr64 (writeGpr64 (writeGpr64 ArchState.init 0#5 0x99#64) 1#5 0xbb#64) 2#5 0x2000#64 with mem := m0 }
    let rMatch := execLoadStore flatMemBus (.cas .acqrel .x64 0#5 1#5 2#5) sMatch
    let rMiss := execLoadStore flatMemBus (.cas .acqrel .x64 0#5 1#5 2#5) sMiss
    (match rMatch with | Except.ok s => s.mem.readLe64 0x2000#64 == 0xbb#64 && readGpr64 s 0#5 == 0xaa#64 | _ => false) = true ∧
    (match rMiss with | Except.ok s => s.mem.readLe64 0x2000#64 == 0xaa#64 && readGpr64 s 0#5 == 0xaa#64 | _ => false) = true := by
  decide

theorem test_pac_auth_failure_corrupts_pointer :
    let kLo := 0x0123456789abcdef#64
    let kHi := 0xfedcba9876543210#64
    let signed := signPac kLo kHi 0x4000#64 0x100000#64
    let autOk := authPac .ia kLo kHi 0x4000#64 signed
    let autBad := authPac .ia kLo kHi 0x4000#64 (signed ^^^ 0x0010000000000000#64)
    autOk = 0x100000#64 ∧ autBad != 0x100000#64 := by
  decide

theorem test_eret_illegal_escalation_sets_il :
    let s0 := writeSysReg (writeSysReg { ArchState.init with pstate := { PState.default with el := .el1 } }
      SysRegId.ELR_EL1 0x4000#64) SysRegId.SPSR_EL1 0x08#64
    (match execBranchSys .eret s0 with
     | Except.ok (s1, none) => s1.pstate.il && s1.pstate.el == .el1
     | _ => false) = true := by
  decide

theorem test_step_str_and_stlr_sync_caches :
    let pe0 := writeGpr64 (writeGpr64 ArchState.init 0#5 0xdeadbeef#64) 1#5 0x2000#64
    let stStr := stepPe (({ pe := pe0 } : SystemState).withCodeWord 0#64 0xf9000020#32)
    let stStlr := stepPe (({ pe := pe0 } : SystemState).withCodeWord 0#64 0xc89ffc20#32)
    let stCleaned := applySysEvent stStlr (.dcOp 3#3 10#4 1#3 0x2000#64)
    stStr.pe.mem.readLe64 0x2000#64 = 0xdeadbeef#64 ∧
    (stStr.caches.storeBuf 0).isEmpty = false ∧
    stStlr.caches.dcache 0 0x2000#64 = some (0xef#8, true) ∧
    dmaReadDram stCleaned.caches 0x2000#64 = 0xef#8 := by
  decide

theorem test_step_tlbi_upper_va_and_op1 :
    let eKernel : TlbEntry :=
      { valid := true, vmid := 0#16, asid := 1#16, global := false, isLastLevel := true,
        vaBase := 0xfffff00000001000#64, sizeBytes := 4096, paBase := 0x80000#64,
        ap := 0b01#2, uxn := false, pxn := false, attr := .normalWB }
    let eUser : TlbEntry :=
      { valid := true, vmid := 0#16, asid := 1#16, global := false, isLastLevel := true,
        vaBase := 0x0000000000001000#64, sizeBytes := 4096, paBase := 0x90000#64,
        ap := 0b01#2, uxn := false, pxn := false, attr := .normalWB }
    let st0 : SystemState := { pe := ArchState.init, tlb := { entries := [eKernel, eUser], conflictFault := false } }
    let xt : BitVec 64 := (1#64 <<< 48) ||| ((0xfffff00000001000#64 >>> 12) &&& 0x00000fffffffffff#64)
    let stVae := applySysEvent st0 (.tlbiOp 0#3 3#4 1#3 xt)
    let stEl2 := applySysEvent st0 (.tlbiOp 4#3 3#4 0#3 0#64)
    stVae.tlb.entries = [eUser] ∧ stEl2.tlb.entries = [eKernel, eUser] := by
  decide

theorem test_step_tlb_conflict_faults_translateVa :
    let e1 : TlbEntry :=
      { valid := true, vmid := 0#16, asid := 0#16, global := true, isLastLevel := true,
        vaBase := 0x1000#64, sizeBytes := 4096, paBase := 0x80000#64,
        ap := 0b01#2, uxn := false, pxn := false, attr := .normalWB }
    let e2 : TlbEntry := { e1 with paBase := 0x90000#64 }
    let tlb := tlbInsert (tlbInsert TlbState.empty e1) e2
    let st0 : SystemState := { pe := ArchState.init, vmsaCfg := { mmuEnabled := true }, tlb := tlb }
    (match translateVa st0 ArchState.init 0x1000#64 .read false with
     | Except.error f => BitVec.extractLsb' 0 6 f.iss == 0x30#6
     | Except.ok _ => false) = true := by
  decide

theorem test_vmsa_pan_wxn_and_noncanonical :
    let ctxPan : AccessCtx := { el := .el1, access := .read, unprivileged := false, pan := true, uao := false, wxn := false, mair := 0#64 }
    let ctxWxn : AccessCtx := { el := .el0, access := .exec, unprivileged := false, pan := false, uao := false, wxn := true, mair := 0#64 }
    let tcr : TcrFields := { t0sz := 16#6, t1sz := 16#6, tg0 := .g4k, tg1 := .g4k, ips := 5#3, epd0 := false, epd1 := false, a1 := false, tbi0 := false, tbi1 := false }
    (checkStage1Permissions ctxPan 0b01#2 false false 3 0x4000#64).isSome = true ∧
    (checkStage1Permissions ctxWxn 0b01#2 false false 3 0x4000#64).isSome = true ∧
    isCanonicalVa tcr 0x0001000000000000#64 = false := by
  decide

theorem test_gic_spurious_rwp_and_rpr :
    let g0 : GicState := { GicState.init with
      enabled := fun id => id == 32 || id == 33
      pending := fun id => id == 33
      active := fun id => id == 32
      priority := fun id => if id == 32 then 0x10#8 else 0x80#8 }
    gicCanAck g0 1023 = false ∧
    (gicWriteIcenabler g0 32).rwpPending = true ∧
    (gicDsbSy (gicWriteIcenabler g0 32)).rwpPending = true ∧
    gicCanAck g0 33 = false := by
  decide

theorem test_smmu_bypass_disabled_and_atc_before_sync :
    let s0 : SmmuState :=
      { bypassDisabled := true, gerror := 0#32, steTable := fun _ => none,
        cmdq := [], eventq := [], cfgiEpoch := 0, tlbiEpoch := 0, atcInvEpoch := 0,
        syncEpoch := 0, currentEpoch := 0 }
    let s1 := smmuSubmitCmd (smmuSubmitCmd (smmuSubmitCmd (smmuSubmitCmd s0 (.cfgiSte 1#32)) (.tlbiNhVa 1#32 0x1000#64)) (.atcInv 1#32)) .sync
    let sBad := smmuSubmitCmd (smmuSubmitCmd s0 .sync) (.atcInv 1#32)
    (smmuTranslateDma s0 1#32 0x1000#64).1 = none ∧
    dmaReclaimSafeForSid s1 1#32 true 1 = true ∧
    dmaReclaimSafeForSid sBad 1#32 true 1 = false := by
  decide

theorem test_dc_cvac_after_stlr_and_ic_ivau_full_line :
    let s0 := { LineState.empty with icache := fun _ _ => some 0x11#8 }
    let s1 := publishProdHeadFixed s0 0 0x1000#64 0x99#8
    let s2 := icIvau (dcCvau (stlrByte (stlrByte s0 0 0x1000#64 0xaa#8) 0 0x1003#64 0xbb#8) 0 0x1000#64) 0 0x1000#64
    dmaReadDram s1 0x1000#64 = 0x99#8 ∧
    fetchWord32 s2 0 0x1000#64 = 0xbb0000aa#32 := by
  decide

theorem test_fp_large_exp_diff_and_whilelt_nzcv :
    let (rAdd, _) := fpAdd .f64 false 0x3ff0000000000000#64 0x2b2eff2ed18e8b0b#64
    let (rMadd, _) := fpMadd .f64 false 0x3ff0000000000000#64 0x2b2eff2ed18e8b0b#64 0x3ff0000000000000#64
    let s0 := writeGpr64 (writeGpr64 { ArchState.init with pstate := { PState.default with el := .el1 } } 1#5 0#64) 2#5 4#64
    let s1 := writeSysReg s0 SysRegId.CPACR_EL1 0x330000#64
    rAdd = 0x3ff0000000000000#64 ∧
    rMadd = 0x3ff0000000000000#64 ∧
    (match execSimdFp (.whilelt .s true 0#4 1#5 2#5) s1 with
     | Except.ok s => s.pstate.n && !s.pstate.z && !s.pstate.c
     | Except.error _ => false) = true := by
  decide

theorem test_ldrsw_lit_4byte_and_ldp_fp_same_idx :
    let bus4 : MemBus :=
      { read := fun s addr sz _ _ =>
          if sz > 4 then Except.error (dataAbortFault s addr 0x21#25)
          else Except.ok (readMemLe s.mem addr sz, s)
        write := fun s addr sz val _ _ =>
          Except.ok { s with mem := writeMemLe s.mem addr sz val } }
    let sFp := writeSysReg ArchState.init SysRegId.CPACR_EL1 0x300000#64
    let rLdrsw := execLoadStore bus4 (.ldrLit .sw64 0#5 1#19) { ArchState.init with pc := 0#64 }
    let rLdpFp := execLoadStore flatMemBus (.ldpFp .q128 0#5 1#5 0#5 (.postIndex 0x02#7)) sFp
    (match rLdrsw with | Except.ok _ => true | Except.error _ => false) = true ∧
    (match rLdpFp with | Except.ok s => readGpr64 s 0#5 == 32#64 | Except.error _ => false) = true := by
  decide

theorem test_msr_currentel_faults_and_sp_el2_rw :
    let s0 := writeGpr64 { ArchState.init with pstate := { PState.default with el := .el3 } } 0#5 0x2220#64
    let rRo := execBranchSys (.msrReg SysRegId.CurrentEL 0#5) s0
    let rSp2 := execBranchSys (.msrReg spEl2Id 0#5) s0
    (match rRo with | Except.error _ => true | Except.ok _ => false) = true ∧
    (match rSp2 with | Except.ok (s, _) => readSysRegArch s spEl2Id == 0x2220#64 | Except.error _ => false) = true := by
  decide

end Arm64Test
