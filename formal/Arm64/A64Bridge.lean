import A64.Syntax
import A64.State
import A64.Decode
import A64.Step
import Arm64.Base
import Arm64.BranchSys
import Arm64.System
import Arm64.Decode
import Arm64.Step

set_option autoImplicit false

namespace Arm64
namespace A64Bridge

def nzcvToArm64 (f : A64.Nzcv) : Arm64.Nzcv :=
  { n := f.n, z := f.z, c := f.c, v := f.v }

def nzcvFromArm64 (f : Arm64.Nzcv) : A64.Nzcv :=
  { n := f.n, z := f.z, c := f.c, v := f.v }

def condToArm64 : A64.Cond → Arm64.Cond
  | .eq => .eq
  | .ne => .ne
  | .hs => .cs
  | .lo => .cc
  | .mi => .mi
  | .pl => .pl
  | .vs => .vs
  | .vc => .vc
  | .hi => .hi
  | .ls => .ls
  | .ge => .ge
  | .lt => .lt
  | .gt => .gt
  | .le => .le
  | .al => .al
  | .nv => .nv

def condFromArm64 : Arm64.Cond → A64.Cond
  | .eq => .eq
  | .ne => .ne
  | .cs => .hs
  | .cc => .lo
  | .mi => .mi
  | .pl => .pl
  | .vs => .vs
  | .vc => .vc
  | .hi => .hi
  | .ls => .ls
  | .ge => .ge
  | .lt => .lt
  | .gt => .gt
  | .le => .le
  | .al => .al
  | .nv => .nv

def sysRegToArm64 (sr : A64.SysReg) : Arm64.SysRegId :=
  let (o0, o1, crn, crm, o2) := sr.toEnc
  { op0 := 2#2 + BitVec.zeroExtend 2 o0
    op1 := o1
    crn := crn
    crm := crm
    op2 := o2 }

def stateMatches (a : A64.State) (p : Arm64.ArchState) : Prop :=
  (∀ i : Fin 31, p.gprs i = a.gprs i) ∧
  Arm64.readSp p = a.sp ∧
  p.pc = a.pc ∧
  Arm64.getNzcv p = nzcvToArm64 a.nzcv

def barrierToSysEvent : A64.BarrierKind → Option Arm64.SysEvent
  | .dmb crm => (Arm64.decodeBarrierCrm crm).map fun (d, k) => .barrier false d k
  | .dsb crm => (Arm64.decodeBarrierCrm crm).map fun (d, k) => .barrier true d k
  | .isb _   => some .instSyncBarrier
  | .csdb    => some .csdbBarrier
  | .sb      => some .specBarrier
  | .ssbb    => some .ssbbBarrier
  | .pssbb   => some .pssbbBarrier

def outsideQToSysEvent : A64.OutsideQ → Option Arm64.SysEvent
  | .barrier kind => barrierToSysEvent kind
  | .tlbOp op1 crm op2 val => some (.tlbiOp op1 crm op2 val)
  | .cacheOp .dc op1 crm op2 val => some (.dcOp op1 crm op2 val)
  | .cacheOp .ic op1 crm op2 val => some (.icOp op1 crm op2 val)
  | .hint .yield => some .hintYield
  | .hint .wfe => some .hintWfe
  | .hint .wfi => some .hintWfi
  | .hint .sev => some .hintSev
  | .hint .sevl => some .hintSevl
  | _ => none

def isSimdFpWord (w : BitVec 32) : Bool :=
  match Arm64.decodeInst w with
  | some (.simdFp _) => true
  | _ => false

theorem nzcv_roundtrip_to_from (f : A64.Nzcv) :
    nzcvFromArm64 (nzcvToArm64 f) = f := by
  cases f
  rfl

theorem nzcv_roundtrip_from_to (f : Arm64.Nzcv) :
    nzcvToArm64 (nzcvFromArm64 f) = f := by
  cases f
  rfl

theorem nzcv_toBitVec_eq (f : A64.Nzcv) :
    (nzcvToArm64 f).toBitVec4 = f.toBitVec := by
  cases f
  rfl

theorem nzcv_ofBitVec_eq (b : BitVec 4) :
    nzcvToArm64 (A64.Nzcv.ofBitVec b) = Arm64.Nzcv.fromBitVec4 b := by
  rfl

theorem cond_roundtrip_to_from (c : A64.Cond) :
    condFromArm64 (condToArm64 c) = c := by
  cases c <;> rfl

theorem cond_roundtrip_from_to (c : Arm64.Cond) :
    condToArm64 (condFromArm64 c) = c := by
  cases c <;> rfl

theorem cond_code_eq (c : A64.Cond) :
    (condToArm64 c).toBits = c.code := by
  cases c <;> rfl

theorem cond_fromBits_eq (b : BitVec 4) :
    condToArm64 (A64.Cond.ofCode b) = Arm64.Cond.fromBits b := by
  have hb : b.toNat < 16 := b.isLt
  match h : b.toNat with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
    simp [A64.Cond.ofCode, Arm64.Cond.fromBits, condToArm64, h]
  | n + 16 => omega

theorem condHolds_equiv (c : A64.Cond) (f : A64.Nzcv) :
    A64.Nzcv.condHolds c f = Arm64.Cond.conditionHolds (condToArm64 c) (nzcvToArm64 f) := by
  cases f with
  | mk n z cc v =>
    cases c <;> cases n <;> cases z <;> cases cc <;> cases v <;> rfl

theorem sysReg_tpidr_el0_eq :
    sysRegToArm64 .tpidr_el0 = Arm64.SysRegId.TPIDR_EL0 := by
  decide

theorem sysReg_tpidrro_el0_eq :
    sysRegToArm64 .tpidrro_el0 = Arm64.SysRegId.TPIDRRO_EL0 := by
  decide

theorem sysReg_tpidr_el1_eq :
    sysRegToArm64 .tpidr_el1 = Arm64.SysRegId.TPIDR_EL1 := by
  decide

theorem sysReg_sctlr_el1_eq :
    sysRegToArm64 .sctlr_el1 = Arm64.SysRegId.SCTLR_EL1 := by
  decide

theorem sysReg_ttbr0_el1_eq :
    sysRegToArm64 .ttbr0_el1 = Arm64.SysRegId.TTBR0_EL1 := by
  decide

theorem sysReg_ttbr1_el1_eq :
    sysRegToArm64 .ttbr1_el1 = Arm64.SysRegId.TTBR1_EL1 := by
  decide

theorem sysReg_tcr_el1_eq :
    sysRegToArm64 .tcr_el1 = Arm64.SysRegId.TCR_EL1 := by
  decide

theorem sysReg_vbar_el1_eq :
    sysRegToArm64 .vbar_el1 = Arm64.SysRegId.VBAR_EL1 := by
  decide

theorem sysReg_toInstrBits_eq (sr : A64.SysReg) :
    let (o0, o1, crn, crm, o2) := sr.toEnc
    (sysRegToArm64 sr).toInstrBits = (o0 ++ o1 ++ crn ++ crm ++ o2) := by
  simp only [sysRegToArm64, Arm64.SysRegId.toInstrBits, Arm64.SysRegId.toBits15]
  rcases sr.toEnc with ⟨o0, o1, crn, crm, o2⟩
  have ho0 : BitVec.extractLsb' 0 1 ((2#2 + BitVec.zeroExtend 2 o0) - 2#2) = o0 := by
    revert o0
    decide
  simp [ho0]

theorem stateMatches_readGpr64 (a : A64.State) (p : Arm64.ArchState) (r : BitVec 5)
    (h : stateMatches a p) :
    Arm64.readGpr64 p r = a.readGpr r .x := by
  rcases h with ⟨hg, _, _, _⟩
  simp only [Arm64.readGpr64, A64.State.readGpr, A64.State.maskWidth]
  split
  · exact hg _
  · rfl

theorem stateMatches_readGpr32 (a : A64.State) (p : Arm64.ArchState) (r : BitVec 5)
    (h : stateMatches a p) :
    BitVec.zeroExtend 64 (Arm64.readGpr32 p r) = a.readGpr r .w := by
  have hg64 := stateMatches_readGpr64 a p r h
  simp only [Arm64.readGpr32, A64.State.readGpr, A64.State.maskWidth] at hg64 ⊢
  by_cases hr : r.toNat < 31
  · simp only [dite_eq_left hr] at hg64 ⊢
    rw [hg64]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi]
  · simp only [dite_eq_right hr] at hg64 ⊢
    rw [hg64]
    decide

theorem stateMatches_readGprOrSp64 (a : A64.State) (p : Arm64.ArchState) (r : BitVec 5)
    (h : stateMatches a p) :
    Arm64.readGprOrSp64 p r = a.readGprSp r .x := by
  rcases h with ⟨hg, hsp, _, _⟩
  simp only [Arm64.readGprOrSp64, A64.State.readGprSp, A64.State.maskWidth]
  split
  · exact hg _
  · exact hsp

theorem stateMatches_writeGpr64 (a : A64.State) (p : Arm64.ArchState)
    (r : BitVec 5) (v : BitVec 64) (h : stateMatches a p) :
    stateMatches (a.writeGpr r .x v) (Arm64.writeGpr64 p r v) := by
  rcases h with ⟨hg, hsp, hpc, hf⟩
  simp only [stateMatches, Arm64.writeGpr64, A64.State.writeGpr, A64.State.maskWidth]
  by_cases hr : r.toNat < 31
  · simp only [dite_eq_left hr, ite_eq_left hr]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i.val = r.toNat
      · have heq : (i == ⟨r.toNat, hr⟩) = true := by
          apply beq_iff_eq.mpr
          exact Fin.ext hi
        simp [heq, hi]
      · have hne : (i == ⟨r.toNat, hr⟩) = false := by
          apply beq_false_of_ne
          intro he
          exact hi (congrArg Fin.val he)
        simp [hne, hi, hg i]
    · simp only [Arm64.readSp] at hsp ⊢
      exact hsp
    · exact hpc
    · exact hf
  · simp only [dite_eq_right hr, ite_eq_right hr]
    exact ⟨hg, hsp, hpc, hf⟩

theorem stateMatches_setNzcv (a : A64.State) (p : Arm64.ArchState) (f : A64.Nzcv)
    (h : stateMatches a p) :
    stateMatches (a.setNzcv f) (Arm64.setNzcv p (nzcvToArm64 f)) := by
  rcases h with ⟨hg, hsp, hpc, _⟩
  refine ⟨hg, hsp, hpc, ?_⟩
  cases f
  rfl

theorem stateMatches_advance (a : A64.State) (p : Arm64.ArchState)
    (h : stateMatches a p) :
    stateMatches (A64.advance a) (Arm64.advancePc p) := by
  rcases h with ⟨hg, hsp, hpc, hf⟩
  refine ⟨hg, hsp, ?_, hf⟩
  simp [A64.advance, A64.State.setPc, Arm64.advancePc, hpc]

theorem nop_bridge_both_decode :
    A64.decode 0xd503201f#32 = some (.hint .nop) ∧
    Arm64.decodeInst 0xd503201f#32 = some (.branchSys .nop) := by
  decide

theorem movz_bridge_both_decode :
    A64.decode 0xd2800540#32 = some (.movWide .movz .x 0#5 42#16 0#2) ∧
    Arm64.decodeInst 0xd2800540#32 = some (.dataProcImm (.movz true 0#2 42#16 0#5)) := by
  decide

theorem eret_bridge_both_decode :
    A64.decode 0xd69f03e0#32 = some .eret ∧
    Arm64.decodeInst 0xd69f03e0#32 = some (.branchSys .eret) := by
  decide

theorem svc_bridge_both_decode :
    A64.decode 0xd4000001#32 = some (.svc 0#16) ∧
    Arm64.decodeInst 0xd4000001#32 = some (.branchSys (.svc 0#16)) := by
  decide

theorem brk_bridge_both_decode :
    A64.decode 0xd4200000#32 = some (.brk 0#16) ∧
    Arm64.decodeInst 0xd4200000#32 = some (.branchSys (.brk 0#16)) := by
  decide

theorem a64_rejects_fadd_simd_fp :
    isSimdFpWord 0x1e212800#32 = true ∧ A64.decode 0x1e212800#32 = none := by
  decide

theorem a64_rejects_neon_add_simd_fp :
    isSimdFpWord 0x4ea18400#32 = true ∧ A64.decode 0x4ea18400#32 = none := by
  decide

theorem a64_dsb_sy_maps_to_gic_drain (st : Arm64.SystemState) :
    outsideQToSysEvent (.barrier (.dsb 0xf#4)) = some (.barrier true .sy .full) ∧
    (Arm64.applySysEvent st (.barrier true .sy .full)).gic = Arm64.gicDsbSy st.gic := by
  exact ⟨by decide, rfl⟩

theorem a64_isb_maps_to_instSyncBarrier :
    outsideQToSysEvent (.barrier (.isb 0xf#4)) = some .instSyncBarrier := by
  decide

theorem a64_tlbi_maps_to_tlbiOp (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) (val : BitVec 64) :
    outsideQToSysEvent (.tlbOp op1 crm op2 val) = some (.tlbiOp op1 crm op2 val) := by
  rfl

theorem a64_dc_maps_to_dcOp (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) (val : BitVec 64) :
    outsideQToSysEvent (.cacheOp .dc op1 crm op2 val) = some (.dcOp op1 crm op2 val) := by
  rfl

theorem a64_ic_maps_to_icOp (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) (val : BitVec 64) :
    outsideQToSysEvent (.cacheOp .ic op1 crm op2 val) = some (.icOp op1 crm op2 val) := by
  rfl

theorem a64_step_eret_asks_eret (s : A64.State)
    (hpc : A64.isAligned s.pc 4 = true)
    (hmem : s.readU32 s.pc = some 0xd69f03e0#32) :
    A64.step s = .ask .eret s := by
  have hdec : A64.decode 0xd69f03e0#32 = some .eret := by decide
  simp [A64.step, hpc, hmem, hdec, A64.execInstr]

theorem stepPe_nop_matches_a64 (a : A64.State) (st : Arm64.SystemState)
    (hmatch : stateMatches a st.pe)
    (ha_align : A64.isAligned a.pc 4 = true)
    (ha_mem : a.readU32 a.pc = some 0xd503201f#32)
    (hirq : Arm64.pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (hno_mmu : Arm64.isMmuActive st st.pe = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (hcode : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = 0xd503201f#32) :
    ∃ a', A64.step a = .next a' ∧ stateMatches a' (Arm64.stepPe st).pe := by
  have ha_dec : A64.decode 0xd503201f#32 = some (.hint .nop) := by decide
  have hp_dec : Arm64.decodeInst 0xd503201f#32 = some (.branchSys .nop) := by decide
  have hp_align : Arm64.isAligned st.pe.pc 4 = true := by
    rw [hmatch.2.2.1]
    exact ha_align
  refine ⟨A64.advance a, ?_, ?_⟩
  · simp [A64.step, ha_align, ha_mem, ha_dec, A64.execInstr]
  · have hstep : (Arm64.stepPe st).pe = Arm64.advancePc st.pe := by
      have htr := Arm64.translateVa_of_no_mmu st st.pe st.pe.pc .exec false hno_mmu
      simp [Arm64.stepPe, hirq, hil, hp_align, htr, hcode, hp_dec, hbtype,
        Arm64.execBranchSys, Arm64.checkIllegalState, Arm64.advancePc]
      cases hpe_eq : st.pe with
      | mk gprs sp0 sp1 sp2 sp3 pc ps v z svl pr ffr fpcr fpsr sr excl mem halt wait =>
        cases hps_eq : ps with
        | mk n zv c v el spsel d a i f pan uao dit tco ssbs il ss btype =>
          rw [hpe_eq, hps_eq] at hbtype hil
          simp_all
    rw [hstep]
    exact stateMatches_advance a st.pe hmatch

theorem stepPe_movz_x0_42_matches_a64 (a : A64.State) (st : Arm64.SystemState)
    (hmatch : stateMatches a st.pe)
    (ha_align : A64.isAligned a.pc 4 = true)
    (ha_mem : a.readU32 a.pc = some 0xd2800540#32)
    (hirq : Arm64.pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (hno_mmu : Arm64.isMmuActive st st.pe = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (hcode : Arm64.fetchWord32 st.caches st.vmsaCfg.coreId st.pe.pc = 0xd2800540#32) :
    ∃ a', A64.step a = .next a' ∧ stateMatches a' (Arm64.stepPe st).pe := by
  have ha_dec : A64.decode 0xd2800540#32 = some (.movWide .movz .x 0#5 42#16 0#2) := by decide
  have hp_dec : Arm64.decodeInst 0xd2800540#32 = some (.dataProcImm (.movz true 0#2 42#16 0#5)) := by decide
  have hp_align : Arm64.isAligned st.pe.pc 4 = true := by
    rw [hmatch.2.2.1]
    exact ha_align
  refine ⟨A64.advance (a.writeGpr 0#5 .x 42#64), ?_, ?_⟩
  · simp [A64.step, ha_align, ha_mem, ha_dec, A64.execInstr]
    rfl
  · have hstep : (Arm64.stepPe st).pe = Arm64.advancePc (Arm64.writeGpr64 st.pe 0#5 42#64) := by
      have htr := Arm64.translateVa_of_no_mmu st st.pe st.pe.pc .exec false hno_mmu
      simp [Arm64.stepPe, hirq, hil, hp_align, htr, hcode, hp_dec, hbtype,
        Arm64.execDataProcImm, Arm64.validMoveWideHw]
      congr 1
      cases hpe_eq : st.pe with
      | mk gprs sp0 sp1 sp2 sp3 pc ps v z svl pr ffr fpcr fpsr sr excl mem halt wait =>
        cases hps_eq : ps with
        | mk n zv c v el spsel d a i f pan uao dit tco ssbs il ss btype =>
          rw [hpe_eq, hps_eq] at hbtype hil
          simp_all
    rw [hstep]
    exact stateMatches_advance _ _ (stateMatches_writeGpr64 a st.pe 0#5 42#64 hmatch)

theorem neon_addV_v16_v17_decode_regression :
    Option.bind (Arm64.encodeSimdFp (.addV .b16 0#5 1#5 16#5)) Arm64.decodeInst =
      some (.simdFp (.addV .b16 0#5 1#5 16#5)) ∧
    Option.bind (Arm64.encodeSimdFp (.addV .b16 0#5 1#5 17#5)) Arm64.decodeInst =
      some (.simdFp (.addV .b16 0#5 1#5 17#5)) ∧
    Option.bind (Arm64.encodeSimdFp (.andV true 0#5 1#5 16#5)) Arm64.decodeInst =
      some (.simdFp (.andV true 0#5 1#5 16#5)) ∧
    Option.bind (Arm64.encodeSimdFp (.cmeq .s4 0#5 1#5 17#5)) Arm64.decodeInst =
      some (.simdFp (.cmeq .s4 0#5 1#5 17#5)) := by
  decide

end A64Bridge
end Arm64
