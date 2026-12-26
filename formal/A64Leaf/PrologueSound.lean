import A64Leaf.IrSound

set_option autoImplicit false

namespace A64Leaf

theorem except_bind_ok {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {v : β}
    (h : (x >>= f) = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | error e => simp [Bind.bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, by simpa [Bind.bind, Except.bind] using h⟩

theorem code_readU8_eq_mem {c : Code} {a : A64.State} (hL : CodeLoaded c a)
    {addr : BitVec 64} (hin : c.inBounds addr 1 = true) :
    a.mem addr = c.readU8 addr := by
  unfold Code.inBounds at hin
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
  have hi : addr.toNat - c.base.toNat < c.size := by unfold Code.size; omega
  have heq : c.base + BitVec.ofNat 64 (addr.toNat - c.base.toNat) = addr := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := c.base.isLt
    unfold Code.size at hi
    omega
  have := hL (addr.toNat - c.base.toNat) hi
  rw [heq] at this
  exact this

private theorem inBounds_byte {c : Code} {addr : BitVec 64} {len k : Nat}
    (hin : c.inBounds addr len = true) (hk : k < len) :
    c.inBounds (addr + BitVec.ofNat 64 k) 1 = true := by
  unfold Code.inBounds at hin ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hin ⊢
  have hadd : (addr + BitVec.ofNat 64 k).toNat = addr.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hadd]
  omega

theorem code_readU32_eq_state {c : Code} {a : A64.State} (hL : CodeLoaded c a)
    {addr : BitVec 64} (hal : addr.toNat % 4 = 0) (hin : c.inBounds addr 4 = true) :
    a.readU32 addr = c.readU32 addr := by
  have h0 : a.mem addr = c.readU8 addr := code_readU8_eq_mem hL (by simpa using inBounds_byte hin (k := 0) (by decide))
  have h1 : a.mem (addr + 1#64) = c.readU8 (addr + 1#64) := code_readU8_eq_mem hL (inBounds_byte hin (k := 1) (by decide))
  have h2 : a.mem (addr + 2#64) = c.readU8 (addr + 2#64) := code_readU8_eq_mem hL (inBounds_byte hin (k := 2) (by decide))
  have h3 : a.mem (addr + 3#64) = c.readU8 (addr + 3#64) := code_readU8_eq_mem hL (inBounds_byte hin (k := 3) (by decide))
  unfold A64.State.readU32 Code.readU32
  have hb : (addr.toNat % 4 != 0) = false := by simp [hal]
  rw [hb, ite_eq_right (by decide)]
  rw [h0, h1, h2, h3]

theorem code_step_eq_execInstr {c : Code} {a : A64.State} (hL : CodeLoaded c a)
    {w : BitVec 32} {instr : A64.Instr}
    (hal : a.pc.toNat % 4 = 0) (hin : c.inBounds a.pc 4 = true)
    (hdec : c.decodeAt a.pc = some (w, instr)) :
    A64.step a = A64.execInstr a w instr := by
  unfold Code.decodeAt at hdec
  cases hr : c.readU32 a.pc with
  | none => simp [hr] at hdec
  | some w0 =>
    simp only [hr] at hdec
    cases hd : A64.decode w0 with
    | none => simp [hd] at hdec
    | some ins0 =>
      have hp : (w0, ins0) = (w, instr) := by simpa [hd] using hdec
      cases hp
      unfold A64.step A64.isAligned
      have hb : (a.pc.toNat % 4 == 0) = true := by simp [hal]
      rw [hb]
      have hsr : a.readU32 a.pc = some w := by
        rw [code_readU32_eq_state hL hal hin, hr]
      simp [hsr, hd]

private theorem decodeAt_readU32 {c : Code} {pc : BitVec 64} {w : BitVec 32} {ins : A64.Instr}
    (hd : c.decodeAt pc = some (w, ins)) :
    (c.readU32 pc).getD 0#32 = w := by
  unfold Code.decodeAt at hd
  cases hr : c.readU32 pc with
  | none => simp [hr] at hd
  | some w0 =>
    simp only [hr] at hd
    cases hdec : A64.decode w0 with
    | none => simp [hdec] at hd
    | some i0 =>
      have hp : (w0, i0) = (w, ins) := by simpa [hdec] using hd
      cases hp
      rfl

private theorem trapKindCode_of_trapKindOfCode {n : Nat} {k : Ir.TrapKind}
    (h : trapKindOfCode n = some k) : trapKindCode k = n := by
  cases n with
  | zero => cases h; rfl
  | succ n => cases n with
    | zero => cases h; rfl
    | succ n => cases n with
      | zero => cases h; rfl
      | succ n => cases n with
        | zero => cases h; rfl
        | succ n => cases n with
          | zero => cases h; rfl
          | succ n => cases n with
            | zero => cases h; rfl
            | succ n => cases n with
              | zero => cases h; rfl
              | succ n => cases n with
                | zero => cases h; rfl
                | succ n => cases n with
                  | zero => cases h; rfl
                  | succ n => cases n with
                    | zero => cases h; rfl
                    | succ n => simp [trapKindOfCode] at h

theorem decodeTrapStub_brk_spec {c : Code} {tenv : TrapEnv} {stubPc : BitVec 64}
    {imm : BitVec 16} {k : Ir.TrapKind} {site : Option Nat}
    (h : decodeTrapStub c tenv stubPc = some (.brkSite imm k site)) :
    stubPc.toNat % 4 = 0 ∧
    c.inBounds stubPc 4 = true ∧
    c.decodeAt stubPc = some ((c.readU32 stubPc).getD 0#32, .brk imm) ∧
    imm = BitVec.ofNat 16 (0x100 + trapKindCode k) ∧
    tenv.siteAt stubPc = some (k, site) := by
  unfold decodeTrapStub at h
  by_cases hcond : (stubPc.toNat % 4 != 0 || !c.inBounds stubPc 4) = true
  · rw [ite_eq_left hcond] at h; cases h
  · rw [ite_eq_right hcond] at h
    have hal : stubPc.toNat % 4 = 0 := by
      cases hmod : stubPc.toNat % 4 with
      | zero => rfl
      | succ n => exact absurd (by simp [hmod]) hcond
    have hin : c.inBounds stubPc 4 = true := by
      cases hb : c.inBounds stubPc 4
      · exact absurd (by simp [hb]) hcond
      · rfl
    cases hd : c.decodeAt stubPc with
    | none => rw [hd] at h; cases h
    | some p =>
      obtain ⟨w, ins⟩ := p
      rw [hd] at h
      have hread := decodeAt_readU32 hd
      cases ins with
      | brk imm' =>
        dsimp only at h
        by_cases hlt : imm'.toNat < 0x100
        · rw [ite_eq_left hlt] at h; cases h
        · rw [ite_eq_right hlt] at h
          cases hk : trapKindOfCode (imm'.toNat - 0x100) with
          | none => rw [hk] at h; cases h
          | some k' =>
            simp only [hk] at h
            cases hsa : tenv.siteAt stubPc with
            | none => simp [hsa] at h
            | some ks =>
              simp only [hsa] at h
              cases heqk : (ks.1 == k') with
              | true =>
                simp only [heqk, ite_true, Option.some.injEq, TrapStub.brkSite.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                have hcode : trapKindCode k' = imm'.toNat - 0x100 :=
                  trapKindCode_of_trapKindOfCode hk
                have himm : imm' = BitVec.ofNat 16 (0x100 + trapKindCode k') := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_ofNat]
                  have := imm'.isLt
                  omega
                refine ⟨hal, hin, by rw [hread], himm, ?_⟩
                cases ks with
                | mk kf ksnd =>
                  exact congrArg (fun x => some (x, ksnd)) (beq_iff_eq.mp heqk)
              | false => simp only [heqk, Bool.false_eq_true, ite_false] at h; cases h
      | udf _ =>
        dsimp only at h
        split at h
        · cases h
        · cases hsa : tenv.siteAt stubPc <;> simp [hsa] at h
      | _ =>
        dsimp only at h
        cases hh : tenv.handlerPc with
        | none => simp [hh] at h
        | some hpc =>
          simp only [hh] at h
          split at h
          · cases h
          · obtain ⟨_, _, heq⟩ := decodeCallHandlerLoop_eq_some h
            cases heq

theorem decodeTrapStub_udf_spec {c : Code} {tenv : TrapEnv} {stubPc : BitVec 64}
    {imm : BitVec 16} {k : Ir.TrapKind} {site : Option Nat}
    (h : decodeTrapStub c tenv stubPc = some (.udfSite imm k site)) :
    stubPc.toNat % 4 = 0 ∧
    c.inBounds stubPc 4 = true ∧
    c.decodeAt stubPc = some ((c.readU32 stubPc).getD 0#32, .udf imm) ∧
    imm = 0#16 ∧
    tenv.siteAt stubPc = some (k, site) := by
  unfold decodeTrapStub at h
  by_cases hcond : (stubPc.toNat % 4 != 0 || !c.inBounds stubPc 4) = true
  · rw [ite_eq_left hcond] at h; cases h
  · rw [ite_eq_right hcond] at h
    have hal : stubPc.toNat % 4 = 0 := by
      cases hmod : stubPc.toNat % 4 with
      | zero => rfl
      | succ n => exact absurd (by simp [hmod]) hcond
    have hin : c.inBounds stubPc 4 = true := by
      cases hb : c.inBounds stubPc 4
      · exact absurd (by simp [hb]) hcond
      · rfl
    cases hd : c.decodeAt stubPc with
    | none => rw [hd] at h; cases h
    | some p =>
      obtain ⟨w, ins⟩ := p
      rw [hd] at h
      have hread := decodeAt_readU32 hd
      cases ins with
      | brk imm' =>
        dsimp only at h
        split at h
        · cases h
        · cases hk : trapKindOfCode (imm'.toNat - 0x100) with
          | none => simp [hk] at h
          | some _ =>
            simp only [hk] at h
            cases hsa : tenv.siteAt stubPc with
            | none => simp [hsa] at h
            | some _ =>
              simp only [hsa] at h
              split at h <;> cases h
      | udf imm' =>
        dsimp only at h
        by_cases hne : (imm' != 0#16) = true
        · rw [ite_eq_left hne] at h; cases h
        · rw [ite_eq_right hne] at h
          cases hsa : tenv.siteAt stubPc with
          | none => simp [hsa] at h
          | some ks =>
            simp only [hsa, Option.some.injEq, TrapStub.udfSite.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have himm : imm' = 0#16 := by
              cases heq : (imm' == 0#16) with
              | true => exact beq_iff_eq.mp heq
              | false =>
                exfalso
                exact hne (by simp [bne, heq])
            exact ⟨hal, hin, by rw [hread], himm, rfl⟩
      | _ =>
        dsimp only at h
        cases hh : tenv.handlerPc with
        | none => simp [hh] at h
        | some hpc =>
          simp only [hh] at h
          split at h
          · cases h
          · obtain ⟨_, _, heq⟩ := decodeCallHandlerLoop_eq_some h
            cases heq

theorem runTrapStub_brk_sound {c : Code} {tenv : TrapEnv} {stubPc : BitVec 64}
    {imm : BitVec 16} {k : Ir.TrapKind} {site : Option Nat} {a : A64.State}
    (hL : CodeLoaded c a)
    (hpc : a.pc = stubPc)
    (hd : decodeTrapStub c tenv stubPc = some (.brkSite imm k site)) :
    runTrapStub c tenv stubPc a = some (.brk imm a) ∧
    A64.step a = .trap (.brk imm) a ∧
    imm = BitVec.ofNat 16 (0x100 + trapKindCode k) ∧
    tenv.siteAt stubPc = some (k, site) := by
  obtain ⟨hal, hin, hdec, himm, hsite⟩ := decodeTrapStub_brk_spec hd
  have hstep : A64.step a = .trap (.brk imm) a := by
    rw [code_step_eq_execInstr hL (by rw [hpc]; exact hal) (by rw [hpc]; exact hin) (by rw [hpc]; exact hdec)]
    rfl
  refine ⟨?_, hstep, himm, hsite⟩
  unfold runTrapStub
  simp [hpc, hd, hstep]

theorem runTrapStub_udf_sound {c : Code} {tenv : TrapEnv} {stubPc : BitVec 64}
    {imm : BitVec 16} {k : Ir.TrapKind} {site : Option Nat} {a : A64.State}
    (hL : CodeLoaded c a)
    (hpc : a.pc = stubPc)
    (hd : decodeTrapStub c tenv stubPc = some (.udfSite imm k site)) :
    runTrapStub c tenv stubPc a = some (.udf imm a) ∧
    A64.step a = .fault (.udf imm) a ∧
    imm = 0#16 ∧
    tenv.siteAt stubPc = some (k, site) := by
  obtain ⟨hal, hin, hdec, himm, hsite⟩ := decodeTrapStub_udf_spec hd
  have hstep : A64.step a = .fault (.udf imm) a := by
    rw [code_step_eq_execInstr hL (by rw [hpc]; exact hal) (by rw [hpc]; exact hin) (by rw [hpc]; exact hdec)]
    rfl
  refine ⟨?_, hstep, himm, hsite⟩
  unfold runTrapStub
  simp [hpc, hd, hstep]

theorem checkMatchPair_sound_aux {M : Ir.Module} {fm : FrameMode} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {canonInts : List (Nat × Bool × Nat)} {blk : Ir.Bid} {b0HasSetup : Bool}
    {ao : A64Outcome} {io : IrSymOutcome}
    (hOk : checkMatchPair M fm spVarId fpVarId initRegs canonInts blk b0HasSetup ao io = .ok ())
    (ρ : SymEnv) (ha : evalSymCond ρ ao.cond = true) (hi : evalSymCond ρ io.cond = true) :
    0 < ao.steps ∧
    writeListsEq ao.state.writes io.writes = true ∧
    readsCovered ao.state.reads io.reads = true := by
  unfold checkMatchPair at hOk
  have hboth : evalSymCond ρ (normCond (simpAnd ao.cond io.cond)) = true := by
    rw [eval_normCond, eval_simpAnd, ha, hi]; rfl
  have hnu : unsat (normCond (simpAnd ao.cond io.cond)) = false := by
    cases hu : unsat (normCond (simpAnd ao.cond io.cond)) with
    | false => rfl
    | true =>
      have := unsat_sound _ hu ρ
      rw [hboth] at this; cases this
  simp only [hnu, Bool.false_eq_true, ite_false, Bind.bind, Except.bind] at hOk
  by_cases hst : (ao.steps == 0) = true
  · simp [hst] at hOk
  simp only [hst, Bool.false_eq_true, ite_false] at hOk
  have hsteps : 0 < ao.steps := by
    cases hs : ao.steps with
    | zero => exact absurd (by simp [hs]) hst
    | succ n => exact Nat.zero_lt_succ n
  by_cases hwr : (!writeListsEq ao.state.writes io.writes) = true
  · simp [hwr] at hOk
  simp only [hwr, Bool.false_eq_true, ite_false] at hOk
  have hwrite : writeListsEq ao.state.writes io.writes = true := by
    cases hw : writeListsEq ao.state.writes io.writes <;> simp_all
  by_cases hrd : (!readsCovered ao.state.reads io.reads) = true
  · simp [hrd] at hOk
  have hread : readsCovered ao.state.reads io.reads = true := by
    cases hr : readsCovered ao.state.reads io.reads <;> simp_all
  exact ⟨hsteps, hwrite, hread⟩

end A64Leaf
