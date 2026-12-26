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
    let eGp : TlbEntry :=
      { valid := true, vmid := 0#16, asid := 0#16, global := true, isLastLevel := true,
        vaBase := 0#64, sizeBytes := 4096, paBase := 0#64,
        ap := 0b10#2, uxn := false, pxn := false, attr := .normalWB, el := .el1, gp := true }
    let p0 := writeSysReg { ArchState.init with pstate := p, pc := 0#64 }
      SysRegId.TCR_EL1 (16#64 ||| (16#64 <<< 16) ||| (2#64 <<< 30))
    let st0 : SystemState :=
      { pe := p0
        vmsaCfg := { mmuEnabled := true }
        tlb := { entries := [eGp], conflictFault := false } }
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

theorem test_sshrV_negative_odd_lanes :
    sshrV .b16 0xff#128 1 = 0xff#128 ∧
    sshrV .s4 0xffffffff_fffffffd_00000003_80000001#128 1 = 0xffffffff_fffffffe_00000001_c0000000#128 := by
  decide

theorem test_pac_bit47_and_kernel_bit55 :
    let kLo := 0x0123456789abcdef#64
    let kHi := 0xfedcba9876543210#64
    let user47 := 0x0000ffffabcd1000#64
    let kern55 := 0xffff0000abcd1000#64
    stripPac user47 = user47 ∧
    stripPac kern55 = kern55 ∧
    authPac .ia kLo kHi 0x4000#64 (signPac kLo kHi 0x4000#64 user47) = user47 ∧
    authPac .ia kLo kHi 0x4000#64 (signPac kLo kHi 0x4000#64 kern55) = kern55 := by
  decide

theorem test_step_bti_unguarded_mmu_off_allows_nop :
    let p := { PState.default with btype := 2#2 }
    let st0 : SystemState := { pe := { ArchState.init with pstate := p, pc := 0#64 } }
    let st1 := stepPe (st0.withCodeWord 0#64 0xd503201f#32)
    st1.pe.pc = 4#64 ∧ st1.pe.pstate.btype = 0#2 := by
  decide

theorem test_systemMemBus_cross_page_rw_and_fault_atomic :
    let e0 : TlbEntry :=
      { valid := true, vmid := 0#16, asid := 0#16, global := true, isLastLevel := true,
        vaBase := 0x2000#64, sizeBytes := 4096, paBase := 0x80000#64,
        ap := 0b01#2, uxn := false, pxn := false, attr := .normalWB, el := .el1 }
    let e1 : TlbEntry := { e0 with vaBase := 0x3000#64, paBase := 0x90000#64 }
    let e1Ro : TlbEntry := { e1 with ap := 0b10#2 }
    let pe0 := writeSysReg ArchState.init SysRegId.TCR_EL1 (16#64 ||| (16#64 <<< 16) ||| (2#64 <<< 30))
    let st : SystemState :=
      { pe := pe0
        vmsaCfg := { mmuEnabled := true }
        tlb := { entries := [e0, e1], conflictFault := false } }
    let stRo : SystemState :=
      { pe := pe0
        vmsaCfg := { mmuEnabled := true }
        tlb := { entries := [e0, e1Ro], conflictFault := false } }
    let v : BitVec 128 := 0x1122334455667788#128
    (match (systemMemBus st).write pe0 0x2ffc#64 8 v false false with
     | Except.ok pe1 =>
       pe1.mem.readLe32 0x80ffc#64 == 0x55667788#32 &&
       pe1.mem.readLe32 0x81000#64 == 0#32 &&
       pe1.mem.readLe32 0x90000#64 == 0x11223344#32 &&
       (match (systemMemBus st).read pe1 0x2ffc#64 8 false false with
        | Except.ok (r, _) => r == v
        | Except.error _ => false)
     | Except.error _ => false) = true ∧
    (match (systemMemBus stRo).write pe0 0x2ffc#64 8 v false false with
     | Except.error _ => true
     | Except.ok _ => false) = true := by
  decide

theorem test_smmu_reclaim_per_sid_isolation :
    let s0 : SmmuState :=
      { bypassDisabled := true, gerror := 0#32, steTable := fun _ => none,
        cmdq := [], eventq := [], cfgiEpoch := 0, tlbiEpoch := 0, atcInvEpoch := 0,
        syncEpoch := 0, currentEpoch := 0 }
    let s1 := smmuSubmitCmd (smmuSubmitCmd (smmuSubmitCmd (smmuSubmitCmd s0 (.cfgiSte 7#32)) (.tlbiNhVa 7#32 0x1000#64)) (.atcInv 7#32)) .sync
    let grant := s1.currentEpoch + 1
    let s2 := smmuSubmitCmd (smmuSubmitCmd (smmuSubmitCmd (smmuSubmitCmd s1 (.cfgiSte 9#32)) (.tlbiNhVa 9#32 0x1000#64)) (.atcInv 9#32)) .sync
    dmaReclaimSafeForSid s2 7#32 true grant = false ∧
    dmaReclaimSafeForSid s2 9#32 true grant = true := by
  decide

theorem test_fp_div_nan_rmode_fz_ufc_and_qc :
    let (rSub, _) := fpDiv .f64 false 1#64 0x0018000000000000#64
    let (rInf0, exInf0) := fpDiv .f64 false 0x7ff0000000000000#64 0#64
    let (rNan, _) := fpSub .f64 false 0x3ff0000000000000#64 0x7ff8000000000000#64
    let (rRp, _) := fpAdd .f64 false 0x3ff0000000000000#64 0x3ca0000000000000#64 1#2 false
    let (rFz, exFz) := fpAdd .f64 false 0x0000000000000002#64 0x0000000000000004#64 0#2 true
    let (rTiny, exTiny) := fpMul .f32 false 0x00800000#64 0x3f7fffff#64 0#2 false
    let s0 := writeSysReg ArchState.init SysRegId.CPACR_EL1 0x300000#64
    let s1 := writeVreg (writeVreg s0 1#5 0x7fffffff#128) 2#5 1#128
    rSub = 0x3ca5555555555555#64 ∧
    rInf0 = 0x7ff0000000000000#64 ∧
    exInf0.dzc = false ∧
    rNan = 0x7ff8000000000000#64 ∧
    rRp = 0x3ff0000000000001#64 ∧
    rFz = 0#64 ∧
    exFz.idc = true ∧
    rTiny = 0x00800000#64 ∧
    exTiny.ufc = true ∧
    exTiny.ixc = true ∧
    (match execSimdFp (.sqadd .s4 0#5 1#5 2#5) s1 with
     | Except.ok s => (s.fpsr &&& 0x08000000#32) == 0x08000000#32
     | Except.error _ => false) = true := by
  decide

theorem test_sysreg_access_rights_el0_el1 :
    let el0 := { ArchState.init with pstate := { PState.default with el := .el0 } }
    let el0Uma := writeSysReg el0 SysRegId.SCTLR_EL1 0x200#64
    let el1 := writeGpr64 { ArchState.init with pstate := { PState.default with el := .el1 } } 0#5 7#64
    (match execBranchSys (.msrReg SysRegId.DAIF 0#5) el0 with | Except.error _ => true | _ => false) = true ∧
    (match execBranchSys (.mrs 0#5 SysRegId.DAIF) el0 with | Except.error _ => true | _ => false) = true ∧
    (match execBranchSys (.msrReg SysRegId.CNTFRQ_EL0 0#5) el0 with | Except.error _ => true | _ => false) = true ∧
    (match execBranchSys (.msrReg SysRegId.TPIDRRO_EL0 0#5) el0 with | Except.error _ => true | _ => false) = true ∧
    (match execBranchSys (.mrs 0#5 (SysRegId.ofNats 3 3 3 7 5)) el0 with | Except.error _ => true | _ => false) = true ∧
    (match execBranchSys (.msrImm .daifSet 15#4) el0 with
     | Except.error f => f.iss != 0#25
     | _ => false) = true ∧
    (match execBranchSys (.msrImm .daifSet 15#4) el0Uma with | Except.ok _ => true | _ => false) = true ∧
    (match execBranchSys (.msrReg SysRegId.TPIDRRO_EL0 0#5) el1 with
     | Except.ok (s, _) => readSysRegArch s SysRegId.TPIDRRO_EL0 == 7#64
     | _ => false) = true := by
  decide

theorem test_movSve_encoding_and_decode :
    encodeInst (.simdFp (.movSve .b 0#3 1#5 2#5)) = some 0x0521c041#32 ∧
    decodeInst 0x0521c041#32 = some (.simdFp (.movSve .b 0#3 1#5 2#5)) ∧
    decodeInst 0x0520c041#32 = none := by
  decide

theorem test_translation_sctlr_m_epd1_el2_dci_and_at :
    let eEl1 : TlbEntry :=
      { valid := true, vmid := 0#16, asid := 0#16, global := true, isLastLevel := true,
        vaBase := 0x4000#64, sizeBytes := 4096, paBase := 0x80000#64,
        ap := 0b01#2, uxn := false, pxn := false, attr := .normalWB, el := .el1 }
    let tcrEpd1 := 0x500800010#64
    let pSctlr := writeSysReg (writeSysReg { ArchState.init with pstate := { PState.default with el := .el1 } }
      SysRegId.SCTLR_EL1 1#64) SysRegId.TCR_EL1 tcrEpd1
    let stM : SystemState := { pe := pSctlr }
    let stEpd : SystemState :=
      { pe := writeSysReg pSctlr SysRegId.TCR_EL1 tcrEpd1
        vmsaCfg := { mmuEnabled := true }
        tlb := { entries := [eEl1], conflictFault := false } }
    let stAt := applySysEvent stEpd (.atOp 0#3 8#4 0#3 0x4000#64)
    let stEl2 : SystemState :=
      { pe := { writeSysReg pSctlr SysRegId.SCTLR_EL2 1#64 with pstate := { PState.default with el := .el2 } }
        vmsaCfg := { mmuEnabled := true }
        tlb := { entries := [eEl1], conflictFault := false } }
    let stDc := applySysEvent { stEpd with caches := stlrByte LineState.empty 0 0x80000#64 0x5a#8 }
      (.dcOp 3#3 11#4 1#3 0x4000#64)
    isMmuActive stM pSctlr = true ∧
    (decodeTcrFields tcrEpd1).isSome = true ∧
    (match translateVa stEpd pSctlr 0x4000#64 .read false with
     | Except.ok tr => tr.pa == 0x80000#64
     | Except.error _ => false) = true ∧
    (match translateVa stEl2 stEl2.pe 0x4000#64 .read false with
     | Except.error _ => true
     | Except.ok _ => false) = true ∧
    (readSysReg stAt.pe SysRegId.PAR_EL1 &&& 1#64) = 0#64 ∧
    (readSysReg stAt.pe SysRegId.PAR_EL1 &&& 0x000ffffffffff000#64) = 0x80000#64 ∧
    fetchWord32 (icIvau stDc.caches 0 0x80000#64) 0 0x80000#64 = 0x5a#32 := by
  decide

theorem test_vz_register_aliasing_and_zeroing (hi : BitVec 1920) (lo1 lo2 : BitVec 128) :
    let s0 := writeSysReg (writeGpr64 ArchState.init 0#5 7#64) SysRegId.CPACR_EL1 0x330000#64
    let sFmov := writeFpScalar s0 .f64 0#5 7#64
    let sAdd := writeZreg sFmov 0#5 (addSve 16 .d (ptrue 16 .d 31#5) (readZreg sFmov 0#5) (readZreg sFmov 0#5))
    let sWide := writeZreg s0 0#5 (hi ++ lo1)
    let sNarrow := writeVreg sWide 0#5 lo2
    getZLane .d (readZreg sFmov 0#5) 0 = 7#64 ∧
    (readFpScalar sAdd .f64 0#5).toNat = 14 ∧
    readVreg sWide 0#5 = lo1 ∧
    readVreg sNarrow 0#5 = lo2 ∧
    BitVec.extractLsb' 128 1920 (readZreg sWide 0#5) = hi ∧
    readZreg sNarrow 0#5 = BitVec.zeroExtend 2048 lo2 := by
  dsimp only
  have hm64 : ∀ i, i < 64 → (0xffffffffffffffff#64 : BitVec 64).getLsbD i = true := by
    intro i hi_lt
    exact (by decide : ∀ k : Fin 64, (0xffffffffffffffff#64 : BitVec 64).getLsbD k.val = true) ⟨i, hi_lt⟩
  have hlane : getZLane .d (readZreg (writeFpScalar (writeSysReg (writeGpr64 ArchState.init 0#5 7#64) SysRegId.CPACR_EL1 0x330000#64) .f64 0#5 7#64) 0#5) 0 = 7#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi_lt
    simp only [getZLane, readZreg, writeFpScalar, writeVreg, SveElemSize.elemMask64,
      FpPrec.widthMask, beq_self_eq_true, ↓reduceIte, Nat.zero_mul, BitVec.ushiftRight_zero,
      BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      BitVec.getLsbD_setWidth, hi_lt, decide_true, Bool.true_and, Nat.zero_add,
      show i < 128 by omega, hm64 i hi_lt, Bool.and_true]
  refine ⟨hlane, ?_, ?_, rfl, ?_, ?_⟩
  · have hpt0 : (ptrue 16 .d 31#5).getLsbD 0 = true := by decide
    have hpt8 : (ptrue 16 .d 31#5).getLsbD 8 = true := by decide
    have hbits : ∀ i, i < 64 →
        (readFpScalar
          (writeZreg
            (writeFpScalar (writeSysReg (writeGpr64 ArchState.init 0#5 7#64) SysRegId.CPACR_EL1 0x330000#64) .f64 0#5 7#64)
            0#5
            (addSve 16 .d (ptrue 16 .d 31#5)
              (readZreg (writeFpScalar (writeSysReg (writeGpr64 ArchState.init 0#5 7#64) SysRegId.CPACR_EL1 0x330000#64) .f64 0#5 7#64) 0#5)
              (readZreg (writeFpScalar (writeSysReg (writeGpr64 ArchState.init 0#5 7#64) SysRegId.CPACR_EL1 0x330000#64) .f64 0#5 7#64) 0#5)))
          .f64 0#5).getLsbD i = (14#64 : BitVec 64).getLsbD i := by
      intro i hi_lt
      simp only [readFpScalar, readVreg, writeZreg, FpPrec.widthMask, beq_self_eq_true, ↓reduceIte,
        BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', hi_lt, decide_true, Bool.true_and,
        Nat.zero_add, show i < 128 by omega, hm64 i hi_lt, Bool.and_true]
      unfold addSve
      rw [show sveElemCount 16 .d = 2 by decide]
      unfold buildZLanesAux buildZLanesAux buildZLanesAux
      simp only [SveElemSize.bits, SveElemSize.bytes, SveElemSize.elemMask64,
        show (1 * 8 : Nat) = 8 by omega, show (0 * 8 : Nat) = 0 by omega,
        show (1 * 64 : Nat) = 64 by omega,
        hpt0, hpt8, hlane, ↓reduceIte, BitVec.shiftLeft_zero, BitVec.zero_or,
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        show i < 2048 by omega,
        BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi_lt, decide_true, Bool.true_and,
        hm64 i hi_lt, Bool.and_true]
      rw [show (7#64 : BitVec 64) + 7#64 = 14#64 by decide]
      simp [hi_lt]
    have heq64 :
        readFpScalar
          (writeZreg
            (writeFpScalar (writeSysReg (writeGpr64 ArchState.init 0#5 7#64) SysRegId.CPACR_EL1 0x330000#64) .f64 0#5 7#64)
            0#5
            (addSve 16 .d (ptrue 16 .d 31#5)
              (readZreg (writeFpScalar (writeSysReg (writeGpr64 ArchState.init 0#5 7#64) SysRegId.CPACR_EL1 0x330000#64) .f64 0#5 7#64) 0#5)
              (readZreg (writeFpScalar (writeSysReg (writeGpr64 ArchState.init 0#5 7#64) SysRegId.CPACR_EL1 0x330000#64) .f64 0#5 7#64) 0#5)))
          .f64 0#5 = 14#64 :=
      BitVec.eq_of_getLsbD_eq hbits
    rw [heq64]
    rfl
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi_lt
    simp only [readVreg, writeZreg, beq_self_eq_true, ↓reduceIte,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi_lt, decide_true, Bool.true_and, Nat.zero_add]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi_lt
    simp only [readZreg, writeZreg, beq_self_eq_true, ↓reduceIte,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi_lt, decide_true, Bool.true_and,
      show ¬(128 + i < 128) by omega, ↓reduceIte, show 128 + i - 128 = i by omega]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi_lt
    simp only [readZreg, writeVreg, writeZreg, beq_self_eq_true, ↓reduceIte,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
    by_cases h128 : i < 128
    · simp [h128, hi_lt]
    · simp [h128, hi_lt, show i - 128 < 1920 by omega, show 128 + (i - 128) < 2048 by omega,
        BitVec.getLsbD_of_ge lo2 i (by omega)]

theorem test_tlbi_os_el2_el3_ranges_and_vmalls12e1os :
    let eEl1 : TlbEntry :=
      { valid := true, vmid := 0#16, asid := 0#16, global := true, isLastLevel := true,
        vaBase := 0x2000#64, sizeBytes := 4096, paBase := 0x50000#64,
        ap := 0b01#2, uxn := false, pxn := false, attr := .normalWB, el := .el1 }
    let eEl2 : TlbEntry := { eEl1 with el := .el2 }
    let eEl3 : TlbEntry := { eEl1 with el := .el3 }
    let rVal := (1#64 <<< 46) ||| 2#64
    let st1 : SystemState := { pe := ArchState.init, tlb := { entries := [eEl1], conflictFault := false } }
    let st2 : SystemState := { pe := ArchState.init, tlb := { entries := [eEl2], conflictFault := false } }
    let st3 : SystemState := { pe := ArchState.init, tlb := { entries := [eEl3], conflictFault := false } }
    (applySysEvent st1 (.tlbiOp 0#3 5#4 3#3 rVal)).tlb.entries.isEmpty = true ∧
    (applySysEvent st2 (.tlbiOp 4#3 2#4 1#3 rVal)).tlb.entries.isEmpty = true ∧
    (applySysEvent st2 (.tlbiOp 4#3 5#4 5#3 rVal)).tlb.entries.isEmpty = true ∧
    (applySysEvent st3 (.tlbiOp 6#3 2#4 1#3 rVal)).tlb.entries.isEmpty = true ∧
    (applySysEvent st3 (.tlbiOp 6#3 5#4 5#3 rVal)).tlb.entries.isEmpty = true ∧
    (decodeBranchSys 0xd50c81c0#32).isSome = true ∧
    (applySysEvent st1 (.tlbiOp 4#3 1#4 6#3 0#64)).tlb.entries.isEmpty = true := by
  decide

theorem test_irq_routed_higher_unmasked_and_icc_gic_wiring :
    let g0 : GicState := { GicState.init with
      enabled := fun k => k == 32
      pending := fun k => k == 32
      priority := fun k => if k == 32 then 0x40#8 else 0xff#8
      pmr := 0xf0#8
      eoimode := true }
    let peEl1 := writeSysReg
      { ArchState.init with pstate := { PState.default with el := .el1, i := true } }
      SysRegId.HCR_EL2 (1#64 <<< 4)
    let stIrq : SystemState := { pe := peEl1, gic := g0, pendingIrq := some 32 }
    let peEl1Un := { ArchState.init with pstate := { PState.default with el := .el1, i := true } }
    let stMrsIar := stepPe (({ pe := peEl1Un, gic := g0, pendingIrq := some 32 } : SystemState).withCodeWord 0#64 0xd538cc00#32)
    let stEoir := stepPe (({ pe := writeGpr64 peEl1Un 0#5 32#64, gic := stMrsIar.gic } : SystemState).withCodeWord 0#64 0xd518cc20#32)
    let stDir := stepPe (({ pe := writeGpr64 peEl1Un 0#5 32#64, gic := stEoir.gic } : SystemState).withCodeWord 0#64 0xd518cb20#32)
    pendingIrqFiring stIrq = some (.irq, 32) ∧
    readGpr64 stMrsIar.pe 0#5 = 32#64 ∧
    stMrsIar.gic.active 32 = true ∧
    stEoir.gic.active 32 = true ∧
    gicRunningPriority stEoir.gic = 255 ∧
    stDir.gic.active 32 = false := by
  decide

theorem test_alignment_faults_exclusives_lse2_sp_and_sctlr_a :
    let peUnal := writeGpr64 ArchState.init 1#5 0x2009#64
    let peCross := writeGpr64 ArchState.init 1#5 0x200c#64
    let peSa := writeSysReg (writeSp { ArchState.init with pstate := { PState.default with el := .el1, spSel := true } } 0x2008#64) SysRegId.SCTLR_EL1 (1#64 <<< 3)
    let peA := writeSysReg (writeGpr64 ArchState.init 1#5 0x5001#64) SysRegId.SCTLR_EL1 (1#64 <<< 1)
    let stA : SystemState := { pe := peA }
    (match execLoadStore flatMemBus (.ldxr false .x64 0#5 1#5) peUnal with | Except.error f => f.iss == 0x21#25 | _ => false) = true ∧
    (match execLoadStore flatMemBus (.ldar .x64 0#5 1#5) peCross with | Except.error f => f.iss == 0x21#25 | _ => false) = true ∧
    (match execLoadStore flatMemBus (.ldAtomic .add .acqrel .x64 2#5 0#5 1#5) peCross with | Except.error f => f.iss == 0x61#25 | _ => false) = true ∧
    (match execLoadStore flatMemBus (.ldstReg true false false .x64 0#5 31#5 (.uimm 0#12)) peSa with | Except.error f => f.ec == .ecSpAlign | _ => false) = true ∧
    (match (systemMemBus stA).read peA 0x5001#64 8 false false with | Except.error f => f.iss == 0x21#25 | _ => false) = true := by
  decide

theorem test_smmu_sfm_err_and_explicit_bypass_ste :
    let bypassSte : SteEntry := { valid := true, config := 0b100#3, hasAts := false, iovaToPa := fun _ => none }
    let baseSmmu : SmmuState :=
      { bypassDisabled := true, gerror := 0#32, steTable := fun _ => some bypassSte,
        cmdq := [], eventq := [], cfgiEpoch := 0, tlbiEpoch := 0, atcInvEpoch := 0,
        syncEpoch := 0, currentEpoch := 0 }
    let sCmdqErr : SmmuState := { baseSmmu with gerror := 1#32 }
    let sSfmErr : SmmuState := { baseSmmu with gerror := 0x100#32 }
    (smmuTranslateDma sCmdqErr 1#32 0x1000#64).1 = some 0x1000#64 ∧
    (smmuTranslateDma sSfmErr 1#32 0x1000#64).1 = none := by
  decide

theorem test_ic_at_allocated_encodings_and_pan :
    let eUser : TlbEntry :=
      { valid := true, vmid := 0#16, asid := 0#16, global := true, isLastLevel := true,
        vaBase := 0x4000#64, sizeBytes := 4096, paBase := 0x80000#64,
        ap := 0b01#2, uxn := false, pxn := false, attr := .normalWB, el := .el1 }
    let pPan := writeSysReg
      { ArchState.init with pstate := { PState.default with el := .el1, pan := true } }
      SysRegId.TCR_EL1 0x500800010#64
    let stPan : SystemState :=
      { pe := pPan, vmsaCfg := { mmuEnabled := true }, tlb := { entries := [eUser], conflictFault := false } }
    let stAtR := applySysEvent stPan (.atOp 0#3 8#4 0#3 0x4000#64)
    let stAtRp := applySysEvent stPan (.atOp 0#3 9#4 0#3 0x4000#64)
    decodeBranchSys 0xd50f71e0#32 = none ∧
    decodeBranchSys 0xd50f78e0#32 = none ∧
    (decodeBranchSys 0xd50b7520#32).isSome = true ∧
    (decodeBranchSys 0xd5087900#32).isSome = true ∧
    (readSysReg stAtR.pe SysRegId.PAR_EL1 &&& 1#64) = 0#64 ∧
    (readSysReg stAtRp.pe SysRegId.PAR_EL1 &&& 1#64) = 1#64 := by
  decide

end Arm64Test
