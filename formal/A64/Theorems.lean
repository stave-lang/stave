import A64.Syntax
import A64.State
import A64.Decode
import A64.Step

namespace A64

theorem step_det (s1 s2 : State) (h : s1 = s2) : step s1 = step s2 := by
  subst h
  rfl

theorem readGpr_zr (s : State) (wd : Width) : s.readGpr Reg.zr wd = 0#64 := by
  unfold State.readGpr Reg.zr
  simp

theorem writeGpr_zr (s : State) (wd : Width) (v : BitVec 64) : s.writeGpr Reg.zr wd v = s := by
  unfold State.writeGpr Reg.zr
  simp

theorem writeGpr_preserves_sp (s : State) (r : Reg) (wd : Width) (v : BitVec 64) :
    (s.writeGpr r wd v).sp = s.sp := by
  unfold State.writeGpr
  split <;> rfl

theorem writeGpr_preserves_pc (s : State) (r : Reg) (wd : Width) (v : BitVec 64) :
    (s.writeGpr r wd v).pc = s.pc := by
  unfold State.writeGpr
  split <;> rfl

theorem writeGpr_preserves_mem (s : State) (r : Reg) (wd : Width) (v : BitVec 64) :
    (s.writeGpr r wd v).mem = s.mem := by
  unfold State.writeGpr
  split <;> rfl

theorem writeGpr_preserves_sysregs (s : State) (r : Reg) (wd : Width) (v : BitVec 64) :
    (s.writeGpr r wd v).sysregs = s.sysregs := by
  unfold State.writeGpr
  split <;> rfl

theorem writeGpr_other (s : State) (r : Reg) (wd : Width) (v : BitVec 64)
    (i : Fin 31) (h : i.val ≠ r.toNat) :
    (s.writeGpr r wd v).gprs i = s.gprs i := by
  unfold State.writeGpr
  split <;> simp [h]

theorem maskWidth_w_upper_zero (v : BitVec 64) :
    (State.maskWidth .w v) >>> 32 = 0#64 := by
  unfold State.maskWidth
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]

theorem writeGpr_w_upper_zero (s : State) (r : Reg) (v : BitVec 64)
    (i : Fin 31) (hi : i.val = r.toNat) :
    (s.writeGpr r .w v).gprs i >>> 32 = 0#64 := by
  unfold State.writeGpr
  have hlt : r.toNat < 31 := by omega
  simp [hlt, hi, maskWidth_w_upper_zero]

theorem readGpr_w_upper_zero (s : State) (r : Reg) :
    s.readGpr r .w >>> 32 = 0#64 := by
  unfold State.readGpr
  split
  · exact maskWidth_w_upper_zero _
  · rfl

theorem writeGprSp_w_upper_zero (s : State) (v : BitVec 64) :
    (s.writeGprSp Reg.sp .w v).sp >>> 32 = 0#64 := by
  unfold State.writeGprSp Reg.sp
  simp [maskWidth_w_upper_zero]

theorem writeGprSp_read_w_upper_zero (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeGprSp r .w v).readGprSp r .x >>> 32 = 0#64 := by
  unfold State.writeGprSp State.readGprSp
  split
  · simp
    exact maskWidth_w_upper_zero v
  · simp
    exact maskWidth_w_upper_zero v

theorem step_unaligned_pc (s : State) (h : s.pc.toNat % 4 ≠ 0) :
    step s = .fault .pcAlign s := by
  unfold step isAligned
  simp [h]

theorem step_unmapped_pc (s : State) (ha : s.pc.toNat % 4 = 0) (hm : s.readU32 s.pc = none) :
    step s = .fault (.memUnmapped s.pc) s := by
  unfold step isAligned
  simp [ha, hm]

theorem step_unknown_word_unmodeled (s : State) (w : BitVec 32)
    (ha : s.pc.toNat % 4 = 0) (hm : s.readU32 s.pc = some w) (hd : decode w = none) (hv : decodeVec w = none)
    (hq : decodeQuad w = none) : step s = .unmodeled w s := by
  unfold step isAligned
  simp [ha, hm, hd, hv, hq]

theorem step_vec (s : State) (w : BitVec 32) (v : VecInstr)
    (ha : s.pc.toNat % 4 = 0) (hm : s.readU32 s.pc = some w) (hd : decode w = none) (hv : decodeVec w = some v) :
    step s = .next (advance (execVec s v)) := by
  unfold step isAligned
  simp [ha, hm, hd, hv]

theorem step_quad (s : State) (w : BitVec 32) (q : QuadInstr)
    (ha : s.pc.toNat % 4 = 0) (hm : s.readU32 s.pc = some w) (hd : decode w = none) (hv : decodeVec w = none)
    (hq : decodeQuad w = some q) : step s = execQuad s q := by
  unfold step isAligned
  simp [ha, hm, hd, hv, hq]

def isBranch : Instr → Bool
  | .b _         => true
  | .bl _        => true
  | .bCond _ _   => true
  | .cbz _ _ _   => true
  | .cbnz _ _ _  => true
  | .tbz _ _ _   => true
  | .tbnz _ _ _  => true
  | .br _        => true
  | .blr _       => true
  | .ret _       => true
  | _            => false

private theorem writeGprSp_pc (s : State) (r : Reg) (wd : Width) (v : BitVec 64) :
    (s.writeGprSp r wd v).pc = s.pc := by
  unfold State.writeGprSp
  split <;> rfl

private theorem writeByte_pc (s : State) (a : BitVec 64) (b : BitVec 8) :
    (s.writeByte a b).pc = s.pc := rfl

private theorem writeMem_pc (s : State) (mw : MemWidth) (a v : BitVec 64) :
    (writeMem s mw a v).pc = s.pc := by
  cases mw <;> simp [writeMem, State.writeU8, State.writeU16, State.writeU32, State.writeU64, writeByte_pc]

private theorem applyWb_pc (s : State) (wb : Option (Reg × BitVec 64)) :
    (applyWb s wb).pc = s.pc := by
  cases wb with
  | none => rfl
  | some p => exact writeGprSp_pc s p.1 .x p.2

private theorem setNzcv_pc (s : State) (f : Nzcv) : (s.setNzcv f).pc = s.pc := rfl

private theorem setPc_pc (s : State) (npc : BitVec 64) : (s.setPc npc).pc = npc := rfl

theorem execInstr_nonbranch_advances_pc (s s' : State) (raw : BitVec 32) (instr : Instr)
    (hnb : isBranch instr = false) (h : execInstr s raw instr = .next s') :
    s'.pc = s.pc + 4#64 := by
  cases instr <;> simp [isBranch] at hnb <;>
    simp only [execInstr] at h
  all_goals
    repeat (first | split at h | contradiction)
  all_goals
    cases h
    try simp [advance, setPc_pc, setNzcv_pc, writeGpr_preserves_pc, writeGprSp_pc, writeMem_pc, applyWb_pc, State.writeSysReg]
    repeat (first | split | rfl | simp [writeGpr_preserves_pc, writeGprSp_pc])

theorem step_nonbranch_advances_pc (s s' : State) (w : BitVec 32) (instr : Instr)
    (ha : s.pc.toNat % 4 = 0) (hm : s.readU32 s.pc = some w) (hd : decode w = some instr)
    (hnb : isBranch instr = false) (hs : step s = .next s') :
    s'.pc = s.pc + 4#64 := by
  unfold step isAligned at hs
  simp [ha, hm, hd] at hs
  exact execInstr_nonbranch_advances_pc s s' w instr hnb hs

theorem barrier_asks (s : State) (raw : BitVec 32) (k : BarrierKind) :
    execInstr s raw (.barrier k) = .ask (.barrier k) s := rfl

theorem barrier_never_next (s : State) (raw : BitVec 32) (k : BarrierKind) :
    (execInstr s raw (.barrier k)).isNext = false := rfl

theorem ldar_asks (s : State) (raw : BitVec 32) (mw : MemWidth) (rt rn : Reg)
    (hsp : rn ≠ Reg.sp ∨ isAligned (s.readGprSp rn .x) 16 = true)
    (hal : isAligned (s.readGprSp rn .x) mw.bytes = true) :
    execInstr s raw (.ldar mw rt rn) =
      .ask (.atomic .load mw .acquire (s.readGprSp rn .x) 0#64 0#64 rt Reg.zr rn) s := by
  unfold execInstr
  rcases hsp with h | h <;> simp [h, hal]

theorem ldar_sp_unaligned_faults (s : State) (raw : BitVec 32) (mw : MemWidth) (rt : Reg)
    (hsp : isAligned s.sp 16 = false) :
    execInstr s raw (.ldar mw rt Reg.sp) = .fault .spAlign s := by
  unfold execInstr State.readGprSp Reg.sp State.maskWidth
  simp [hsp]

theorem ldar_unaligned_faults (s : State) (raw : BitVec 32) (mw : MemWidth) (rt rn : Reg)
    (hsp : rn ≠ Reg.sp ∨ isAligned (s.readGprSp rn .x) 16 = true)
    (hal : isAligned (s.readGprSp rn .x) mw.bytes = false) :
    execInstr s raw (.ldar mw rt rn) = .fault (.memAlign (s.readGprSp rn .x)) s := by
  unfold execInstr
  rcases hsp with h | h <;> simp [h, hal]

theorem stlr_asks (s : State) (raw : BitVec 32) (mw : MemWidth) (rt rn : Reg)
    (hsp : rn ≠ Reg.sp ∨ isAligned (s.readGprSp rn .x) 16 = true)
    (hal : isAligned (s.readGprSp rn .x) mw.bytes = true) :
    execInstr s raw (.stlr mw rt rn) =
      .ask (.atomic .store mw .release (s.readGprSp rn .x) (maskMemWidth mw (s.readGpr rt .x)) 0#64 rt Reg.zr rn) s := by
  unfold execInstr
  rcases hsp with h | h <;> simp [h, hal]

theorem ldaxr_asks (s : State) (raw : BitVec 32) (mw : MemWidth) (rt rn : Reg)
    (hsp : rn ≠ Reg.sp ∨ isAligned (s.readGprSp rn .x) 16 = true)
    (hal : isAligned (s.readGprSp rn .x) mw.bytes = true) :
    execInstr s raw (.ldaxr mw rt rn) =
      .ask (.atomic .ldaxr mw .acquire (s.readGprSp rn .x) 0#64 0#64 rt Reg.zr rn) s := by
  unfold execInstr
  rcases hsp with h | h <;> simp [h, hal]

theorem stlxr_asks (s : State) (raw : BitVec 32) (mw : MemWidth) (rs rt rn : Reg)
    (hsp : rn ≠ Reg.sp ∨ isAligned (s.readGprSp rn .x) 16 = true)
    (hcu1 : rs ≠ rt) (hcu2 : rs ≠ rn ∨ rn = Reg.sp)
    (hal : isAligned (s.readGprSp rn .x) mw.bytes = true) :
    execInstr s raw (.stlxr mw rs rt rn) =
      .ask (.atomic .stlxr mw .release (s.readGprSp rn .x) (maskMemWidth mw (s.readGpr rt .x)) 0#64 rt rs rn) s := by
  unfold execInstr
  rcases hsp with h | h <;> rcases hcu2 with hc | hc
  · simp [h, hcu1, hc, hal]
  · exact absurd hc h
  · simp [h, hcu1, hc, hal]
  · subst hc
    simp [h, hcu1, hal]

theorem clrex_asks (s : State) (raw : BitVec 32) (imm4 : BitVec 4) :
    execInstr s raw (.clrex imm4) = .ask (.clrex imm4) s := rfl

theorem lse_asks (s : State) (raw : BitVec 32) (op : LseOp) (mw : MemWidth)
    (ord : MemOrder) (rs rt rn : Reg)
    (hsp : rn ≠ Reg.sp ∨ isAligned (s.readGprSp rn .x) 16 = true)
    (hal : isAligned (s.readGprSp rn .x) mw.bytes = true) :
    execInstr s raw (.lse op mw ord rs rt rn) =
      .ask (.atomic
        (match op with
         | .ldadd => AtomicOp.ldadd
         | .ldclr => AtomicOp.ldclr
         | .ldeor => AtomicOp.ldeor
         | .ldset => AtomicOp.ldset
         | .swp   => AtomicOp.swp)
        mw ord (s.readGprSp rn .x) (maskMemWidth mw (s.readGpr rs .x)) 0#64 rt rs rn) s := by
  unfold execInstr
  rcases hsp with h | h <;> (simp [h, hal]; cases op <;> rfl)

theorem cas_asks (s : State) (raw : BitVec 32) (mw : MemWidth)
    (ord : MemOrder) (rs rt rn : Reg)
    (hsp : rn ≠ Reg.sp ∨ isAligned (s.readGprSp rn .x) 16 = true)
    (hal : isAligned (s.readGprSp rn .x) mw.bytes = true) :
    execInstr s raw (.cas mw ord rs rt rn) =
      .ask (.atomic .cas mw ord (s.readGprSp rn .x) (maskMemWidth mw (s.readGpr rt .x)) (maskMemWidth mw (s.readGpr rs .x)) rt rs rn) s := by
  unfold execInstr
  rcases hsp with h | h <;> simp [h, hal]

theorem mrs_asks (s : State) (raw : BitVec 32) (rt : Reg) (sr : SysReg)
    (hnzcv : sr ≠ .nzcv) (hblock : sr ≠ .tpidr_el0) :
    execInstr s raw (.mrs rt sr) = .ask (.sysRead sr rt) s := by
  cases sr <;> first | exact absurd rfl hnzcv | exact absurd rfl hblock | rfl

theorem msr_asks (s : State) (raw : BitVec 32) (sr : SysReg) (rt : Reg)
    (hnzcv : sr ≠ .nzcv) :
    execInstr s raw (.msr sr rt) = .ask (.sysWrite sr rt (s.readGpr rt .x)) s := by
  cases sr <;> first | exact absurd rfl hnzcv | rfl

theorem mrs_nzcv_steps (s : State) (raw : BitVec 32) (rt : Reg) :
    execInstr s raw (.mrs rt .nzcv) = .next (advance (s.writeGpr rt .x (s.readSysReg .nzcv))) := rfl

theorem mrs_tpidr_steps (s : State) (raw : BitVec 32) (rt : Reg) :
    execInstr s raw (.mrs rt .tpidr_el0) = .next (advance (s.writeGpr rt .x (s.sysregs .tpidr_el0))) := rfl

theorem msr_nzcv_steps (s : State) (raw : BitVec 32) (rt : Reg) :
    execInstr s raw (.msr .nzcv rt) = .next (advance (s.writeSysReg .nzcv (s.readGpr rt .x))) := rfl

theorem applyOutside_fault (q : OutsideQ) (k : FaultKind) (s : State) :
    applyOutside q (.fault k) s = .fault k s := rfl

theorem applyOutside_sysWrite_reads_back (s : State) (sr : SysReg) (rt : Reg) (v : BitVec 64)
    (hnzcv : sr ≠ .nzcv) :
    match applyOutside (.sysWrite sr rt v) .ok s with
    | .next s' => s'.pc = s.pc + 4#64 ∧ s'.readSysReg sr = v
    | _ => False := by
  unfold applyOutside advance State.setPc State.writeSysReg State.readSysReg
  cases sr <;> simp_all

theorem ldp_same_reg_unmodeled (s : State) (raw : BitVec 32) (wd : Width) (rt : Reg) (addr : PairAddrMode) :
    execInstr s raw (.ldp wd rt rt addr) = .unmodeled raw s := by
  unfold execInstr
  simp

theorem stlxr_alias_unmodeled (s : State) (raw : BitVec 32) (mw : MemWidth) (rs rt rn : Reg)
    (hsp : rn ≠ Reg.sp ∨ isAligned (s.readGprSp rn .x) 16 = true)
    (halias : rs = rt ∨ (rs = rn ∧ rn ≠ Reg.sp)) :
    execInstr s raw (.stlxr mw rs rt rn) = .unmodeled raw s := by
  unfold execInstr
  rcases hsp with h | h <;> rcases halias with rfl | ⟨rfl, hne⟩ <;> simp_all

theorem prfm_misaligned_sp_asks :
    ∃ s : State, s.sp = 8#64 ∧
      execInstr s 0xf98003e0#32 (.prfm 0#5 (.unsignedOff 31#5 0#12)) = .ask (.prefetch 0#5 8#64) s :=
  ⟨{ State.empty with sp := 8#64 }, rfl, rfl⟩

theorem msrImm_asks (s : State) (raw : BitVec 32) (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3) :
    execInstr s raw (.msrImm op1 crm op2) = .ask (.pstateWrite op1 crm op2) s := rfl

theorem cacheOp_asks (s : State) (raw : BitVec 32) (k : CacheOpKind) (op1 : BitVec 3)
    (crm : BitVec 4) (op2 : BitVec 3) (rt : Reg) :
    execInstr s raw (.cacheOp k op1 crm op2 rt) =
      .ask (.cacheOp k op1 crm op2 (s.readGpr rt .x)) s := rfl

theorem tlbOp_asks (s : State) (raw : BitVec 32) (op1 : BitVec 3)
    (crm : BitVec 4) (op2 : BitVec 3) (rt : Reg) :
    execInstr s raw (.tlbOp op1 crm op2 rt) =
      .ask (.tlbOp op1 crm op2 (s.readGpr rt .x)) s := rfl

theorem eret_asks (s : State) (raw : BitVec 32) :
    execInstr s raw .eret = .ask .eret s := rfl

theorem svc_traps (s : State) (raw : BitVec 32) (imm : BitVec 16) :
    execInstr s raw (.svc imm) = .trap (.svc imm) s := rfl

theorem hvc_traps (s : State) (raw : BitVec 32) (imm : BitVec 16) :
    execInstr s raw (.hvc imm) = .trap (.hvc imm) s := rfl

theorem smc_traps (s : State) (raw : BitVec 32) (imm : BitVec 16) :
    execInstr s raw (.smc imm) = .trap (.smc imm) s := rfl

theorem brk_traps (s : State) (raw : BitVec 32) (imm : BitVec 16) :
    execInstr s raw (.brk imm) = .trap (.brk imm) s := rfl

theorem udf_faults (s : State) (raw : BitVec 32) (imm : BitVec 16) :
    execInstr s raw (.udf imm) = .fault (.udf imm) s := rfl

theorem cond_ofCode_code (c : Cond) : Cond.ofCode c.code = c := by
  cases c <;> rfl

theorem shift_ofCode_code (k : ShiftKind) : ShiftKind.ofCode k.code = k := by
  cases k <;> rfl

theorem extend_ofCode_code (e : ExtendKind) : ExtendKind.ofCode e.code = e := by
  cases e <;> rfl

theorem addSubOp_ofCode_code (op : AddSubOp) : AddSubOp.ofCode op.code = op := by
  cases op <;> rfl

theorem logicOp_ofBits_bits (op : LogicOp) :
    LogicOp.ofBits op.bits.1 op.bits.2 = op := by
  cases op <;> rfl

theorem memWidth_ofSizeCode_sizeCode (mw : MemWidth) :
    MemWidth.ofSizeCode mw.sizeCode = mw := by
  cases mw <;> rfl

theorem sysReg_ofEnc_toEnc (sr : SysReg) (hc : sr.isCanonical = true) :
    let (o0, o1, cn, cm, o2) := sr.toEnc
    SysReg.ofEnc o0 o1 cn cm o2 = sr := by
  cases sr with
  | other o0 o1 cn cm o2 =>
    simp [SysReg.isCanonical] at hc
    simp only [SysReg.toEnc]
    generalize ho : SysReg.ofEnc o0 o1 cn cm o2 = res at hc ⊢
    cases res with
    | other a b c d e =>
      unfold SysReg.ofEnc at ho
      split at ho <;> cases ho
      rfl
    | _ => simp at hc
  | _ => rfl

theorem step_nop_example :
    ∃ s s' : State, step s = .next s' ∧ s'.pc = s.pc + 4#64 := by
  let s : State := { State.empty with
    mem := fun a =>
      if a = 0#64 then some 0x1f#8
      else if a = 1#64 then some 0x20#8
      else if a = 2#64 then some 0x03#8
      else if a = 3#64 then some 0xd5#8
      else none }
  refine ⟨s, advance s, ?_, rfl⟩
  have hread : s.readU32 s.pc = some 0xd503_201f#32 := by
    simp [State.readU32, s, State.empty]
  have hdec : decode 0xd503_201f#32 = some (.hint .nop) := by decide
  have hal : isAligned s.pc 4 = true := by decide
  unfold step
  rw [hal, hread]
  dsimp only
  rw [hdec]
  rfl

theorem example_barrier_asks :
    ∃ (s : State) (q : OutsideQ), step s = .ask q s := by
  let s : State := { State.empty with
    mem := fun a =>
      if a = 0#64 then some 0xbf#8
      else if a = 1#64 then some 0x3f#8
      else if a = 2#64 then some 0x03#8
      else if a = 3#64 then some 0xd5#8
      else none }
  refine ⟨s, .barrier (.dmb 15#4), ?_⟩
  have hal : isAligned s.pc 4 = true := by decide
  have hread : s.readU32 s.pc = some 0xd503_3fbf#32 := by
    simp [State.readU32, s, State.empty]
  have hdec : decode 0xd503_3fbf#32 = some (.barrier (.dmb 15#4)) := by decide
  unfold step
  rw [hal, hread]
  dsimp only
  rw [hdec]
  rfl

theorem example_unaligned_pc :
    ∃ s : State, step s = .fault .pcAlign s := by
  refine ⟨{ State.empty with pc := 2#64 }, ?_⟩
  exact step_unaligned_pc _ (by decide)

theorem example_unknown_word :
    ∃ (s : State) (w : BitVec 32), step s = .unmodeled w s := by
  let s : State := { State.empty with
    mem := fun a =>
      if a = 0#64 then some 0xff#8
      else if a = 1#64 then some 0xff#8
      else if a = 2#64 then some 0xff#8
      else if a = 3#64 then some 0xff#8
      else none }
  refine ⟨s, 0xffff_ffff#32, ?_⟩
  exact step_unknown_word_unmodeled s 0xffff_ffff#32 (by decide) (by rfl) (by decide) (by decide) (by decide)

end A64
