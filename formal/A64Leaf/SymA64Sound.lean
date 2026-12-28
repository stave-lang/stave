import A64Leaf.SymA64Mem

set_option autoImplicit false

namespace A64Leaf

theorem decode_not_ldrs_x {w : BitVec 32} {wd : A64.Width} {rt : A64.Reg} {addr : A64.AddrMode}
    (h : A64.decode w = some (.ldrs .x wd rt addr)) : False := by
  have h0 : A64.decodeSystem w ≠ some (.ldrs .x wd rt addr) := by
    intro hx; unfold A64.decodeSystem at hx; dsimp only at hx
    repeat (first | cases hx | split at hx)
  have h1 : A64.decodeMoveWide w ≠ some (.ldrs .x wd rt addr) := by
    intro hx; unfold A64.decodeMoveWide at hx; dsimp only at hx
    split at hx <;> try cases hx
    split at hx <;> try cases hx
  have h2 : A64.decodeAddSubImm w ≠ some (.ldrs .x wd rt addr) := by
    intro hx; unfold A64.decodeAddSubImm at hx; dsimp only at hx; cases hx
  have h3 : A64.decodeAddSubReg w ≠ some (.ldrs .x wd rt addr) := by
    intro hx; unfold A64.decodeAddSubReg at hx; dsimp only at hx
    split at hx <;> try cases hx
    split at hx <;> try cases hx
  have h4 : A64.decodeAddSubExt w ≠ some (.ldrs .x wd rt addr) := by
    intro hx; unfold A64.decodeAddSubExt at hx; dsimp only at hx
    split at hx <;> cases hx
  have h5 : A64.decodeLogicImm w ≠ some (.ldrs .x wd rt addr) := by
    intro hx; unfold A64.decodeLogicImm at hx; dsimp only at hx
    split at hx <;> try cases hx
    split at hx <;> try cases hx
  have h6 : A64.decodeLogicReg w ≠ some (.ldrs .x wd rt addr) := by
    intro hx; unfold A64.decodeLogicReg at hx; dsimp only at hx
    repeat (first | cases hx | split at hx)
  have h7 : A64.decodeBitfield w ≠ some (.ldrs .x wd rt addr) := by
    intro hx; unfold A64.decodeBitfield at hx; dsimp only at hx
    split at hx <;> try cases hx
    split at hx <;> try cases hx
    split at hx <;> try cases hx
  have h8 : A64.decodeExtr w ≠ some (.ldrs .x wd rt addr) := by
    intro hx; unfold A64.decodeExtr at hx; dsimp only at hx
    repeat (first | cases hx | split at hx)
  have h9 : A64.decodeDp3 w ≠ some (.ldrs .x wd rt addr) := by
    intro hx; unfold A64.decodeDp3 at hx; dsimp only at hx
    repeat (first | cases hx | split at hx)
  have h10 : A64.decodeDp2 w ≠ some (.ldrs .x wd rt addr) := by
    intro hx; unfold A64.decodeDp2 at hx; dsimp only at hx
    repeat (first | cases hx | split at hx)
  have h11 : A64.decodeDp1 w ≠ some (.ldrs .x wd rt addr) := by
    intro hx; unfold A64.decodeDp1 at hx; dsimp only at hx
    repeat (first | cases hx | split at hx)
  have h12 : A64.decodeCondSel w ≠ some (.ldrs .x wd rt addr) := by
    intro hx; unfold A64.decodeCondSel at hx; dsimp only at hx
    repeat (first | cases hx | split at hx)
  have h13 : A64.decodeCondCmp w ≠ some (.ldrs .x wd rt addr) := by
    intro hx; unfold A64.decodeCondCmp at hx; dsimp only at hx
    repeat (first | cases hx | split at hx)
  have h14 : A64.decodeAtomicExcl w ≠ some (.ldrs .x wd rt addr) := by
    intro hx; unfold A64.decodeAtomicExcl at hx; dsimp only at hx
    repeat (first | cases hx | split at hx)
  have h15 : A64.decodeLse w ≠ some (.ldrs .x wd rt addr) := by
    intro hx; unfold A64.decodeLse at hx; dsimp only at hx
    repeat (first | cases hx | split at hx)
  have h16 : A64.decodeLoadStorePair w ≠ some (.ldrs .x wd rt addr) := by
    intro hx; unfold A64.decodeLoadStorePair at hx; dsimp only at hx
    repeat (first | cases hx | split at hx)
  have h17 : A64.decodeLoadStoreSingle w ≠ some (.ldrs .x wd rt addr) := by
    intro hx; unfold A64.decodeLoadStoreSingle at hx; dsimp only at hx
    split at hx
    · cases hx
    · split at hx
      · split at hx <;> cases hx
      · split at hx
        · cases hx
        · cases hx
        · split at hx
          · cases hx
          · rename_i hne hmw_notx
            simp only [Option.some.injEq, A64.Instr.ldrs.injEq] at hx
            exact hmw_notx (hx.1.symm ▸ rfl)
        · split at hx
          · simp only [Option.some.injEq, A64.Instr.ldrs.injEq] at hx
            have hmw_x : A64.MemWidth.ofSizeCode _ = .x := hx.1
            simp_all
          · simp only [Option.some.injEq, A64.Instr.ldrs.injEq] at hx
            have hmw_x : A64.MemWidth.ofSizeCode _ = .x := hx.1
            simp_all
          · cases hx
  unfold A64.decode at h
  have h0' : A64.decodeSystem w = some (.ldrs .x wd rt addr) → False := h0
  have hd : ∀ (x : A64.Instr), x = .ldrs .x wd rt addr →
      (A64.decodeSystem w ≠ some x ∧ A64.decodeMoveWide w ≠ some x ∧
       A64.decodeAddSubImm w ≠ some x ∧ A64.decodeAddSubReg w ≠ some x ∧
       A64.decodeAddSubExt w ≠ some x ∧ A64.decodeLogicImm w ≠ some x ∧
       A64.decodeLogicReg w ≠ some x ∧ A64.decodeBitfield w ≠ some x ∧
       A64.decodeExtr w ≠ some x ∧ A64.decodeDp3 w ≠ some x ∧
       A64.decodeDp2 w ≠ some x ∧ A64.decodeDp1 w ≠ some x ∧
       A64.decodeCondSel w ≠ some x ∧ A64.decodeCondCmp w ≠ some x ∧
       A64.decodeAtomicExcl w ≠ some x ∧ A64.decodeLse w ≠ some x ∧
       A64.decodeLoadStorePair w ≠ some x ∧ A64.decodeLoadStoreSingle w ≠ some x) := by
    intro x hx; subst hx
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
  have h_ite : ∀ {P : Prop} [Decidable P] {α : Type} {a b : Option α} {x : α},
      (if P then a else b) = some x ↔ (P ∧ a = some x) ∨ (¬P ∧ b = some x) := by
    intro P _ _ a b x; by_cases hp : P <;> simp [hp]
  have h_all := hd (.ldrs .x wd rt addr) rfl
  clear hd h0 h0' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  simp only [beq_iff_eq, h_ite] at h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
  all_goals (
    repeat' (first
      | exact h_all.1 h | exact h_all.2.1 h | exact h_all.2.2.1 h | exact h_all.2.2.2.1 h
      | exact h_all.2.2.2.2.1 h | exact h_all.2.2.2.2.2.1 h | exact h_all.2.2.2.2.2.2.1 h
      | exact h_all.2.2.2.2.2.2.2.1 h | exact h_all.2.2.2.2.2.2.2.2.1 h
      | exact h_all.2.2.2.2.2.2.2.2.2.1 h | exact h_all.2.2.2.2.2.2.2.2.2.2.1 h
      | exact h_all.2.2.2.2.2.2.2.2.2.2.2.1 h | exact h_all.2.2.2.2.2.2.2.2.2.2.2.2.1 h
      | exact h_all.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h | exact h_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
      | exact h_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
      | exact h_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h
      | exact h_all.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h
      | (dsimp only at h; cases h)
      | (rcases h with ⟨_, h⟩ | ⟨_, h⟩)
      | (split at h)))

private theorem symWriteIr_advance (s : SymState) :
    SymWriteIr s.advance.writes = SymWriteIr s.writes := rfl

private theorem symWriteIr_writeGpr (s : SymState) (r : A64.Reg) (wd : A64.Width) (v : SymExpr) :
    SymWriteIr (s.writeGpr r wd v).writes = SymWriteIr s.writes := by
  unfold SymState.writeGpr; split <;> rfl

private theorem memId_writeGpr (s : SymState) (r : A64.Reg) (wd : A64.Width) (v : SymExpr) :
    (s.writeGpr r wd v).memId = s.memId := by
  unfold SymState.writeGpr; split <;> rfl

private theorem wbHasAlias_map_eq (ρ : SymEnv) (rt : A64.Reg) (wb : Option (A64.Reg × SymExpr)) :
    A64.wbHasAlias rt (wb.map (fun p => (p.1, evalSymExpr ρ p.2))) = wbHasAlias rt wb := by
  cases wb <;> rfl

theorem hmw_write_eq (ρ : SymEnv) (mem : BitVec 64 → Option (BitVec 8))
    (mw1 mw2 : A64.MemWidth) (a1 a2 v1 v2 : SymExpr)
    (ha : evalSymExpr ρ a1 = evalSymExpr ρ a2) (hm : mw1 = mw2)
    (hv : writeValEq mw1 v1 v2 = true) :
    applyMemWrite mem mw1 (evalSymExpr ρ a1) (evalSymExpr ρ v1) =
    applyMemWrite mem mw2 (evalSymExpr ρ a2) (evalSymExpr ρ v2) := by
  subst hm
  rw [ha]
  have hveq := writeValEq_eval_eq ρ mw1 v1 v2 hv
  cases mw1 <;> simp only [applyMemWrite] <;> rw [hveq]

private theorem checkMapped_frame_ok {L : Layout} {c : Code} {a : A64.State}
    {addr : BitVec 64} {n : Nat}
    (hOk : L.Ok c) (hFM : FrameMapped L a) (hcont : L.localsSpan.contains addr n = true) :
    A64.checkMapped a addr n = true :=
  frame_bytes_mapped hOk hFM hcont

theorem irMem_write_mapped {L : Layout} {c : Code} {ρ : SymEnv} {a : A64.State} {mid : Nat}
    {addr : BitVec 64} {n : Nat}
    (hOk : L.Ok c)
    (hmir : ∀ p : BitVec 64, L.localsSpan.contains p 1 = false → a.mem p = ρ.memAt mid p)
    (hdisj : ∀ j : Nat, j < n → L.frameSpan.contains (addr + BitVec.ofNat 64 j) 1 = false)
    (hmap : ∀ j : Nat, j < n → ∃ b : BitVec 8, ρ.memAt mid (addr + BitVec.ofNat 64 j) = some b) :
    A64.checkMapped a addr n = true := by
  apply checkMapped_of_mem_exists n
  intro j hj
  have hnot_loc : L.localsSpan.contains (addr + BitVec.ofNat 64 j) 1 = false := by
    cases hl : L.localsSpan.contains (addr + BitVec.ofNat 64 j) 1
    · rfl
    · have hf := localsSpan_sub_frameSpan_ok hOk hl
      rw [hdisj j hj] at hf; cases hf
  obtain ⟨b, hb⟩ := hmap j hj
  exact ⟨b, (hmir _ hnot_loc).trans hb⟩

theorem frame_load_readMem {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {ss : SymState} {a : A64.State}
    {eff : SymExpr} {mw : A64.MemWidth} {signed : Bool} {wd : A64.Width} {v : SymExpr}
    (hOk : L.Ok c)
    (hsp_var : ρ.vars spVarId = L.entrySp)
    (hfp_var : L.frameMode ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hrel : A64FrameRel L c spVarId fpVarId initRegs ρ ss a)
    (hwd : mw = .x → wd = .x)
    (hcl : classifyAddr L.frameMode spVarId fpVarId eff mw.bytes = some .frame)
    (hlook : lookupFrameLoad L.frameMode spVarId fpVarId ss.writes eff mw signed wd = some v) :
    (if signed then A64.readMemSigned a mw wd (evalSymExpr ρ eff)
     else A64.readMem a mw (evalSymExpr ρ eff)) = some (evalSymExpr ρ v) := by
  obtain ⟨locals, hls, ra, hfm, hr, hlo, hhi, hcont⟩ :=
    classifyAddr_frame_spec rfl hOk hsp_var hfp_var hcl
  exact hrel.2.2.2.2.2.2.2.1.load hfm rfl hOk hsp_var (hfp_var (by rw [hfm]; exact nofun)) eff ra mw signed wd v hwd hr (by rw [hfm]; exact hlo) hhi hcont hlook

theorem symStepA64_ldr_sound {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {ss s' : SymState} {a : A64.State}
    {w : BitVec 32} {mw : A64.MemWidth} {rt : A64.Reg} {addr : A64.AddrMode}
    {irRev : List SymWrite} {irReads : List SymRead} {aoReads : List SymRead}
    (hOk : L.Ok c)
    (hsp_var : ρ.vars spVarId = L.entrySp)
    (hfp_var : L.frameMode ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hrel : A64FrameRel L c spVarId fpVarId initRegs ρ ss a)
    (hstep : symStepA64 L.frameMode spVarId fpVarId initRegs ss w (.ldr mw rt addr) = .ok (.next s'))
    (hmem_step : MemIrStepOk L ρ irRev irReads)
    (hread_disj : ∀ r ∈ irReads, ∀ j : Nat, j < r.mw.bytes →
      L.frameSpan.contains (evalSymExpr ρ r.addr + BitVec.ofNat 64 j) 1 = false)
    (hcov : readsCovered aoReads irReads = true)
    (hreads_sub : ∀ r ∈ s'.reads, r ∈ aoReads)
    (hmid_inv : ss.memId = (SymWriteIr ss.writes).length) :
    ∃ a', A64.execInstr a w (.ldr mw rt addr) = .next a' ∧
      A64FrameRel L c spVarId fpVarId initRegs ρ s' a' ∧
      s'.memId = (SymWriteIr s'.writes).length := by
  simp only [symStepA64, isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
  cases hev : symEvalAddr ss mw addr with
  | error e => rw [hev] at hstep; cases hstep
  | ok p =>
    obtain ⟨eff, wb⟩ := p
    rw [hev] at hstep; dsimp only at hstep
    by_cases hwa : wbHasAlias rt wb = true
    · rw [ite_eq_left hwa] at hstep; cases hstep
    rw [ite_eq_right hwa] at hstep
    split at hstep
    · cases hstep
    · rename_i hchk
      have ⟨hal, _, hcl⟩ := eval_symFrameAddrCheck_ok rfl hOk hsp_var hfp_var hrel.2.1 hchk
      have hEA := eval_symEvalAddr ρ ss a hrel.2.1 hrel.2.2.2.1 mw addr eff wb hev (by intro hb; exact hal (by cases addr <;> exact hb))
      have hwa_f : A64.wbHasAlias rt (wb.map (fun p => (p.1, evalSymExpr ρ p.2))) = false := by
        rw [wbHasAlias_map_eq]; cases h : wbHasAlias rt wb <;> simp_all
      cases hlook : lookupFrameLoad L.frameMode spVarId fpVarId ss.writes eff mw false mw.toWidth with
      | none => simp only [hlook] at hstep; cases hstep
      | some v =>
        simp only [hlook] at hstep
        simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
        subst hstep
        have hrm := frame_load_readMem hOk hsp_var hfp_var hrel (fun hm => by subst hm; rfl) hcl hlook
        simp only [Bool.false_eq_true, ite_false] at hrm
        refine ⟨_, ?_, (hrel.applyWb wb).writeGpr_advance rt mw.toWidth v _ rfl, ?_⟩
        · unfold A64.execInstr; rw [hEA]
          simp only [hwa_f, Bool.false_eq_true, ite_false, hrm]
        · simp [SymState.advance, memId_writeGpr, symWriteIr_writeGpr, symApplyWb_memId_eq, symApplyWb_writes_eq, hmid_inv]
    · rename_i hchk
      have ⟨hal, _, _⟩ := eval_symFrameAddrCheck_ok rfl hOk hsp_var hfp_var hrel.2.1 hchk
      have hEA := eval_symEvalAddr ρ ss a hrel.2.1 hrel.2.2.2.1 mw addr eff wb hev (by intro hb; exact hal (by cases addr <;> exact hb))
      have hwa_f : A64.wbHasAlias rt (wb.map (fun p => (p.1, evalSymExpr ρ p.2))) = false := by
        rw [wbHasAlias_map_eq]; cases h : wbHasAlias rt wb <;> simp_all
      simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
      subst hstep
      let rdLog : SymRead := { memId := ss.memId, addr := simpConst eff, mw := mw }
      have hmem_rd : rdLog ∈ aoReads :=
        hreads_sub rdLog (by simp only [SymState.advance, SymState.writeGpr]; split <;> simp [symApplyWb_reads_eq, rdLog])
      obtain ⟨ir, hir, hid, haddr, hmw⟩ := readsCovered_mem hcov hmem_rd
      have haddr' : evalSymExpr ρ eff = evalSymExpr ρ ir.addr :=
        (eval_simpConst ρ eff).symm.trans haddr
      have ⟨_, hrm⟩ := readMem_irMem_eq_sym (signed := false) (wd := mw.toWidth) hOk hrel.2.2.2.2.1 ⟨ir, hir, hid, haddr', hmw⟩ hmem_step.2.2.2.1 hread_disj
      simp only [Bool.false_eq_true, ite_false] at hrm
      refine ⟨_, ?_, ((hrel.applyWb wb).with_reads (rdLog :: (symApplyWb ss wb).reads)).writeGpr_advance rt mw.toWidth _ _ rfl, ?_⟩
      · unfold A64.execInstr; rw [hEA]
        simp only [hwa_f, Bool.false_eq_true, ite_false]
        rw [hrm]
      · simp [SymState.advance, memId_writeGpr, symWriteIr_writeGpr, symApplyWb_memId_eq, symApplyWb_writes_eq, hmid_inv]

theorem symStepA64_ldrs_sound {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {ss s' : SymState} {a : A64.State}
    {w : BitVec 32} {mw : A64.MemWidth} {wd : A64.Width} {rt : A64.Reg} {addr : A64.AddrMode}
    {irRev : List SymWrite} {irReads : List SymRead} {aoReads : List SymRead}
    (hOk : L.Ok c)
    (hnotx : mw ≠ .x)
    (hsp_var : ρ.vars spVarId = L.entrySp)
    (hfp_var : L.frameMode ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hrel : A64FrameRel L c spVarId fpVarId initRegs ρ ss a)
    (hstep : symStepA64 L.frameMode spVarId fpVarId initRegs ss w (.ldrs mw wd rt addr) = .ok (.next s'))
    (hmem_step : MemIrStepOk L ρ irRev irReads)
    (hread_disj : ∀ r ∈ irReads, ∀ j : Nat, j < r.mw.bytes →
      L.frameSpan.contains (evalSymExpr ρ r.addr + BitVec.ofNat 64 j) 1 = false)
    (hcov : readsCovered aoReads irReads = true)
    (hreads_sub : ∀ r ∈ s'.reads, r ∈ aoReads)
    (hmid_inv : ss.memId = (SymWriteIr ss.writes).length) :
    ∃ a', A64.execInstr a w (.ldrs mw wd rt addr) = .next a' ∧
      A64FrameRel L c spVarId fpVarId initRegs ρ s' a' ∧
      s'.memId = (SymWriteIr s'.writes).length := by
  simp only [symStepA64, isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
  cases hev : symEvalAddr ss mw addr with
  | error e => rw [hev] at hstep; cases hstep
  | ok p =>
    obtain ⟨eff, wb⟩ := p
    rw [hev] at hstep; dsimp only at hstep
    by_cases hwa : wbHasAlias rt wb = true
    · rw [ite_eq_left hwa] at hstep; cases hstep
    rw [ite_eq_right hwa] at hstep
    split at hstep
    · cases hstep
    · rename_i hchk
      have ⟨hal, _, hcl⟩ := eval_symFrameAddrCheck_ok rfl hOk hsp_var hfp_var hrel.2.1 hchk
      have hEA := eval_symEvalAddr ρ ss a hrel.2.1 hrel.2.2.2.1 mw addr eff wb hev (by intro hb; exact hal (by cases addr <;> exact hb))
      have hwa_f : A64.wbHasAlias rt (wb.map (fun p => (p.1, evalSymExpr ρ p.2))) = false := by
        rw [wbHasAlias_map_eq]; cases h : wbHasAlias rt wb <;> simp_all
      cases hlook : lookupFrameLoad L.frameMode spVarId fpVarId ss.writes eff mw true wd with
      | none => simp only [hlook] at hstep; cases hstep
      | some v =>
        simp only [hlook] at hstep
        simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
        subst hstep
        have hrm := frame_load_readMem hOk hsp_var hfp_var hrel (fun hm => (hnotx hm).elim) hcl hlook
        simp only [ite_true] at hrm
        refine ⟨_, ?_, (hrel.applyWb wb).writeGpr_advance rt wd v _ rfl, ?_⟩
        · unfold A64.execInstr; rw [hEA]
          simp only [hwa_f, Bool.false_eq_true, ite_false, hrm]
        · simp [SymState.advance, memId_writeGpr, symWriteIr_writeGpr, symApplyWb_memId_eq, symApplyWb_writes_eq, hmid_inv]
    · rename_i hchk
      have ⟨hal, _, _⟩ := eval_symFrameAddrCheck_ok rfl hOk hsp_var hfp_var hrel.2.1 hchk
      have hEA := eval_symEvalAddr ρ ss a hrel.2.1 hrel.2.2.2.1 mw addr eff wb hev (by intro hb; exact hal (by cases addr <;> exact hb))
      have hwa_f : A64.wbHasAlias rt (wb.map (fun p => (p.1, evalSymExpr ρ p.2))) = false := by
        rw [wbHasAlias_map_eq]; cases h : wbHasAlias rt wb <;> simp_all
      simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
      subst hstep
      let rdLog : SymRead := { memId := ss.memId, addr := simpConst eff, mw := mw }
      have hmem_rd : rdLog ∈ aoReads :=
        hreads_sub rdLog (by simp only [SymState.advance, SymState.writeGpr]; split <;> simp [symApplyWb_reads_eq, rdLog])
      obtain ⟨ir, hir, hid, haddr, hmw⟩ := readsCovered_mem hcov hmem_rd
      have haddr' : evalSymExpr ρ eff = evalSymExpr ρ ir.addr :=
        (eval_simpConst ρ eff).symm.trans haddr
      have ⟨_, hrm⟩ := readMem_irMem_eq_sym (signed := true) (wd := wd) hOk hrel.2.2.2.2.1 ⟨ir, hir, hid, haddr', hmw⟩ hmem_step.2.2.2.1 hread_disj
      simp only [ite_true] at hrm
      refine ⟨_, ?_, ((hrel.applyWb wb).with_reads (rdLog :: (symApplyWb ss wb).reads)).writeGpr_advance rt wd _ _ rfl, ?_⟩
      · unfold A64.execInstr; rw [hEA]
        simp only [hwa_f, Bool.false_eq_true, ite_false]
        rw [hrm]
      · simp [SymState.advance, memId_writeGpr, symWriteIr_writeGpr, symApplyWb_memId_eq, symApplyWb_writes_eq, hmid_inv]

theorem symStepA64_str_sound {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {ss s' : SymState} {a : A64.State}
    {w : BitVec 32} {mw : A64.MemWidth} {rt : A64.Reg} {addr : A64.AddrMode}
    {irRev : List SymWrite} {irReads : List SymRead} {aoWrites : List SymWrite}
    (hOk : L.Ok c)
    (hsp_var : ρ.vars spVarId = L.entrySp)
    (hfp_var : L.frameMode ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hrel : A64FrameRel L c spVarId fpVarId initRegs ρ ss a)
    (hstep : symStepA64 L.frameMode spVarId fpVarId initRegs ss w (.str mw rt addr) = .ok (.next s'))
    (hmem_step : MemIrStepOk L ρ irRev irReads)
    (hir_all : ∀ x ∈ irRev, x.space = .irMem)
    (hwrite_code_disj : ∀ x ∈ irRev, ∀ j : Nat, j < x.mw.bytes → ∀ i : Nat, i < c.size →
      c.base + BitVec.ofNat 64 i ≠ evalSymExpr ρ x.addr + BitVec.ofNat 64 j)
    (hmatch : writeListsEq aoWrites irRev = true)
    (hsfx : ∃ pfx, SymWriteIr aoWrites = pfx ++ SymWriteIr s'.writes)
    (hmid_inv : ss.memId = (SymWriteIr ss.writes).length) :
    ∃ a', A64.execInstr a w (.str mw rt addr) = .next a' ∧
      A64FrameRel L c spVarId fpVarId initRegs ρ s' a' ∧
      s'.memId = (SymWriteIr s'.writes).length := by
  simp only [symStepA64, isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
  cases hev : symEvalAddr ss mw addr with
  | error e => rw [hev] at hstep; cases hstep
  | ok p =>
    obtain ⟨eff, wb⟩ := p
    rw [hev] at hstep; dsimp only at hstep
    by_cases hwa : wbHasAlias rt wb = true
    · rw [ite_eq_left hwa] at hstep; cases hstep
    rw [ite_eq_right hwa] at hstep
    split at hstep
    · cases hstep
    · rename_i sp hchk
      have ⟨hal, _, hcl⟩ := eval_symFrameAddrCheck_ok rfl hOk hsp_var hfp_var hrel.2.1 hchk
      have hEA := eval_symEvalAddr ρ ss a hrel.2.1 hrel.2.2.2.1 mw addr eff wb hev (by intro hb; exact hal (by cases addr <;> exact hb))
      simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
      subst hstep
      have hwa_f : A64.wbHasAlias rt (wb.map (fun p => (p.1, evalSymExpr ρ p.2))) = false := by
        rw [wbHasAlias_map_eq]; cases h : wbHasAlias rt wb <;> simp_all
      have hval_eq := hrel.readGpr rt mw.toWidth
      cases sp with
      | frame =>
        obtain ⟨locals, hls, ra, hfm, hr, hlo, hhi, hcont⟩ :=
          classifyAddr_frame_spec rfl hOk hsp_var hfp_var hcl
        have hmapped := frame_bytes_mapped hOk hrel.2.2.2.2.2.2.1 hcont
        have hrel1 := (hrel.applyWb wb).write_frame hOk hsp_var
          (fun l _ hl => hfp_var (by intro hc; rw [hl] at hc; cases hc))
          mw eff (ss.readGpr rt mw.toWidth) ra locals hfm (by rwa [← hfm]) hlo hhi hcont
        refine ⟨_, ?_, hrel1.advance_only, ?_⟩
        · unfold A64.execInstr; rw [hEA]
          simp only [hwa_f, Bool.false_eq_true, ite_false, hmapped, Bool.not_true, hval_eq]
        · simp [SymState.advance, symWriteIr_cons_frame { id := _, space := .frame, addr := _, mw := _, val := _ } _ rfl, symApplyWb_memId_eq, symApplyWb_writes_eq, hmid_inv]
      | irMem =>
        let w0 : SymWrite := { id := ss.memId, space := .irMem, addr := eff, mw := mw, val := ss.readGpr rt mw.toWidth }
        have hsfx' : ∃ pfx, SymWriteIr aoWrites = pfx ++ (w0 :: SymWriteIr ss.writes) := by
          simpa [SymState.advance, w0, symWriteIr_cons_irMem w0 _ rfl, symApplyWb_writes_eq, symApplyWb_memId_eq] using hsfx
        obtain ⟨hm, hwa_addr, hwa_mw, hwa_val⟩ := symWriteIr_next_eq hmatch hir_all hsfx'
        let bw := irRev[irRev.length - 1 - (SymWriteIr ss.writes).length]
        have hnext : ρ.memAt (ss.memId + 1) =
            applyMemWrite (ρ.memAt ss.memId) mw (evalSymExpr ρ eff) (evalSymExpr ρ (ss.readGpr rt mw.toWidth)) := by
          rw [hmid_inv, hmem_step.1 _ hm, hmw_write_eq ρ _ mw bw.mw eff bw.addr _ bw.val hwa_addr hwa_mw hwa_val]
        have hdisj_w : ∀ j : Nat, j < mw.bytes → L.frameSpan.contains (evalSymExpr ρ eff + BitVec.ofNat 64 j) 1 = false := by
          intro j hj
          have := hmem_step.2.1 _ hm j (hwa_mw ▸ hj)
          rwa [← hwa_addr] at this
        have hcode_disj_w : ∀ j : Nat, j < mw.bytes → ∀ i : Nat, i < c.size →
            c.base + BitVec.ofNat 64 i ≠ evalSymExpr ρ eff + BitVec.ofNat 64 j := by
          intro j hj i hi
          have := hwrite_code_disj bw (List.getElem_mem _) j (hwa_mw ▸ hj) i hi
          rwa [← hwa_addr] at this
        have hmapped : A64.checkMapped a (evalSymExpr ρ eff) mw.bytes = true :=
          irMem_write_mapped hOk hrel.2.2.2.2.1 hdisj_w (fun j hj => by
            have ⟨b, hb⟩ := hmem_step.2.2.1 _ hm j (hwa_mw ▸ hj)
            exact ⟨b, by rw [hmid_inv, hwa_addr]; exact hb⟩)
        have hrel1 := (hrel.applyWb wb).write_irMem hOk mw eff (ss.readGpr rt mw.toWidth) (by simpa [symApplyWb_memId_eq] using hnext) hdisj_w hcode_disj_w
        refine ⟨_, ?_, hrel1.advance_only, ?_⟩
        · unfold A64.execInstr; rw [hEA]
          simp only [hwa_f, Bool.false_eq_true, ite_false, hmapped, Bool.not_true, hval_eq]
        · simp [SymState.advance, symWriteIr_cons_irMem { id := _, space := .irMem, addr := _, mw := _, val := _ } _ rfl, symApplyWb_memId_eq, symApplyWb_writes_eq, hmid_inv]

theorem symStepA64_ldp_sound {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {ss s' : SymState} {a : A64.State}
    {w : BitVec 32} {wd : A64.Width} {rt1 rt2 : A64.Reg} {addr : A64.PairAddrMode}
    {irRev : List SymWrite} {irReads : List SymRead} {aoReads : List SymRead}
    (hOk : L.Ok c)
    (hsp_var : ρ.vars spVarId = L.entrySp)
    (hfp_var : L.frameMode ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hrel : A64FrameRel L c spVarId fpVarId initRegs ρ ss a)
    (hstep : symStepA64 L.frameMode spVarId fpVarId initRegs ss w (.ldp wd rt1 rt2 addr) = .ok (.next s'))
    (hmem_step : MemIrStepOk L ρ irRev irReads)
    (hread_disj : ∀ r ∈ irReads, ∀ j : Nat, j < r.mw.bytes →
      L.frameSpan.contains (evalSymExpr ρ r.addr + BitVec.ofNat 64 j) 1 = false)
    (hcov : readsCovered aoReads irReads = true)
    (hreads_sub : ∀ r ∈ s'.reads, r ∈ aoReads)
    (hmid_inv : ss.memId = (SymWriteIr ss.writes).length) :
    ∃ a', A64.execInstr a w (.ldp wd rt1 rt2 addr) = .next a' ∧
      A64FrameRel L c spVarId fpVarId initRegs ρ s' a' ∧
      s'.memId = (SymWriteIr s'.writes).length := by
  simp only [symStepA64, isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
  by_cases hrt_eq : (rt1 == rt2) = true
  · rw [ite_eq_left hrt_eq] at hstep; cases hstep
  rw [ite_eq_right hrt_eq] at hstep
  have hgeneral : ∀ (fm : FrameMode) (eff : SymExpr) (wb : Option (A64.Reg × SymExpr))
      (mw : A64.MemWidth) (off2 : BitVec 64) (base : A64.Reg),
      L.frameMode = fm →
      mw = (match wd with | .w => A64.MemWidth.w | .x => A64.MemWidth.x) →
      off2 = (match wd with | .w => 4#64 | .x => 8#64) →
      base = (match addr with | .off b _ | .preIdx b _ | .postIdx b _ => b) →
      symEvalPairAddr ss wd addr = (eff, wb) →
      (if wbHasAlias rt1 wb || wbHasAlias rt2 wb then Except.error (Refusal.unmodeledA64 ss.pc)
       else
         match symFrameAddrCheck fm spVarId fpVarId ss.pc ss base eff mw.bytes,
               symFrameAddrCheck fm spVarId fpVarId ss.pc ss base (symAddrOffset eff off2) mw.bytes with
         | .ok .frame, .ok .frame =>
           match lookupFrameLoad fm spVarId fpVarId ss.writes eff mw false wd,
                 lookupFrameLoad fm spVarId fpVarId ss.writes (symAddrOffset eff off2) mw false wd with
           | some v1, some v2 =>
             Except.ok (SymA64Step.next (((symApplyWb ss wb).writeGpr rt1 wd v1).writeGpr rt2 wd v2).advance)
           | _, _ => Except.error (Refusal.memAliasUnknown 0 ss.pc)
         | .ok .irMem, .ok .irMem =>
           let v1 := SymExpr.load ss.memId mw false wd eff
           let v2 := SymExpr.load ss.memId mw false wd (symAddrOffset eff off2)
           let r1 : SymRead := { memId := ss.memId, addr := simpConst eff, mw := mw }
           let r2 : SymRead := { memId := ss.memId, addr := simpConst (symAddrOffset eff off2), mw := mw }
           let s1 := symApplyWb ss wb
           Except.ok (SymA64Step.next ((({ s1 with reads := r2 :: r1 :: s1.reads }.writeGpr rt1 wd v1).writeGpr rt2 wd v2)).advance)
         | .error e, _ => Except.error e
         | _, .error e => Except.error e
         | _, _ => Except.error (Refusal.memAliasUnknown 0 ss.pc)) = .ok (.next s') →
      ∃ a', A64.execInstr a w (.ldp wd rt1 rt2 addr) = .next a' ∧
        A64FrameRel L c spVarId fpVarId initRegs ρ s' a' ∧
        s'.memId = (SymWriteIr s'.writes).length := by
    intro fm eff wb mw off2 base hfm_eq hmw_def hoff_def hbase_def hpair hg
    subst hfm_eq
    by_cases hwa : (wbHasAlias rt1 wb || wbHasAlias rt2 wb) = true
    · rw [ite_eq_left hwa] at hg; cases hg
    rw [ite_eq_right hwa] at hg
    have hwa_f : (A64.wbHasAlias rt1 (wb.map (fun p => (p.1, evalSymExpr ρ p.2))) ||
        A64.wbHasAlias rt2 (wb.map (fun p => (p.1, evalSymExpr ρ p.2)))) = false := by
      rw [wbHasAlias_map_eq, wbHasAlias_map_eq]
      cases h1 : wbHasAlias rt1 wb <;> cases h2 : wbHasAlias rt2 wb <;> simp_all
    cases hc1 : symFrameAddrCheck L.frameMode spVarId fpVarId ss.pc ss base eff mw.bytes with
    | error e => rw [hc1] at hg; cases hg
    | ok sp1 =>
      cases hc2 : symFrameAddrCheck L.frameMode spVarId fpVarId ss.pc ss base (symAddrOffset eff off2) mw.bytes with
      | error e => rw [hc1, hc2] at hg; cases sp1 <;> cases hg
      | ok sp2 =>
        rw [hc1, hc2] at hg
        have ⟨hal, _, hcl1⟩ := eval_symFrameAddrCheck_ok rfl hOk hsp_var hfp_var hrel.2.1 hc1
        have ⟨_, _, hcl2⟩ := eval_symFrameAddrCheck_ok rfl hOk hsp_var hfp_var hrel.2.1 hc2
        have hEP := eval_symEvalPairAddr ρ ss a hrel.2.1 hrel.2.2.2.1 wd addr (by
          intro hb; exact hal (by rw [hbase_def]; cases addr <;> exact hb))
        rw [hpair] at hEP
        cases sp1 <;> cases sp2
        · dsimp only at hg
          cases hl1 : lookupFrameLoad L.frameMode spVarId fpVarId ss.writes eff mw false wd with
          | none => rw [hl1] at hg; cases hg
          | some v1 =>
            cases hl2 : lookupFrameLoad L.frameMode spVarId fpVarId ss.writes (symAddrOffset eff off2) mw false wd with
            | none => rw [hl1, hl2] at hg; cases hg
            | some v2 =>
              rw [hl1, hl2] at hg
              simp only [Except.ok.injEq, SymA64Step.next.injEq] at hg
              subst hg
              have hwd_ok : mw = .x → wd = .x := fun hm => by subst hmw_def; cases wd <;> simp at hm ⊢
              have hr1 := frame_load_readMem hOk hsp_var hfp_var hrel hwd_ok hcl1 hl1
              have hr2 := frame_load_readMem hOk hsp_var hfp_var hrel hwd_ok hcl2 hl2
              simp only [Bool.false_eq_true, ite_false] at hr1 hr2
              rw [eval_symAddrOffset] at hr2
              refine ⟨_, ?_, (((hrel.applyWb wb).writeGpr_no_advance rt1 wd v1 _ rfl).writeGpr_no_advance rt2 wd v2 _ rfl).advance_only, ?_⟩
              · unfold A64.execInstr; rw [ite_eq_right hrt_eq, hEP]
                simp only [hwa_f, Bool.false_eq_true, ite_false]
                subst hmw_def hoff_def
                cases wd <;> simp only [hr1, hr2]
              · simp [SymState.advance, memId_writeGpr, symWriteIr_writeGpr, symApplyWb_memId_eq, symApplyWb_writes_eq, hmid_inv]
        · dsimp only at hg; cases hg
        · dsimp only at hg; cases hg
        · dsimp only at hg
          simp only [Except.ok.injEq, SymA64Step.next.injEq] at hg
          subst hg
          let r1 : SymRead := { memId := ss.memId, addr := simpConst eff, mw := mw }
          let r2 : SymRead := { memId := ss.memId, addr := simpConst (symAddrOffset eff off2), mw := mw }
          have hm1 : r1 ∈ aoReads :=
            hreads_sub r1 (by simp only [SymState.advance, SymState.writeGpr]; repeat' (first | split | simp [r1]))
          have hm2 : r2 ∈ aoReads :=
            hreads_sub r2 (by simp only [SymState.advance, SymState.writeGpr]; repeat' (first | split | simp [r2]))
          obtain ⟨ir1, hir1, hid1, ha1, hmw1⟩ := readsCovered_mem hcov hm1
          obtain ⟨ir2, hir2, hid2, ha2, hmw2⟩ := readsCovered_mem hcov hm2
          have ⟨_, hr1⟩ := readMem_irMem_eq_sym (signed := false) (wd := wd) hOk hrel.2.2.2.2.1
            ⟨ir1, hir1, hid1, (eval_simpConst ρ eff).symm.trans ha1, hmw1⟩ hmem_step.2.2.2.1 hread_disj
          have ⟨_, hr2⟩ := readMem_irMem_eq_sym (signed := false) (wd := wd) hOk hrel.2.2.2.2.1
            ⟨ir2, hir2, hid2, (eval_simpConst ρ _).symm.trans ha2, hmw2⟩ hmem_step.2.2.2.1 hread_disj
          simp only [Bool.false_eq_true, ite_false] at hr1 hr2
          rw [eval_symAddrOffset] at hr2
          refine ⟨_, ?_, ((((hrel.applyWb wb).with_reads (r2 :: r1 :: (symApplyWb ss wb).reads)).writeGpr_no_advance rt1 wd _ _ rfl).writeGpr_no_advance rt2 wd _ _ rfl).advance_only, ?_⟩
          · unfold A64.execInstr; rw [ite_eq_right hrt_eq, hEP]
            simp only [hwa_f, Bool.false_eq_true, ite_false]
            cases wd <;> (
              dsimp only [r1, r2] at hr1 hr2
              simp only [hmw_def, hoff_def] at hr1 hr2 ⊢
              rw [hr1, hr2])
          · simp [SymState.advance, memId_writeGpr, symWriteIr_writeGpr, symApplyWb_memId_eq, symApplyWb_writes_eq, hmid_inv]
  by_cases hep_shape : (match L.frameMode, wd, rt1, rt2, addr with
      | .leafFrame _ _, .x, 29#5, 30#5, .postIdx 31#5 _ => true
      | _, _, _, _, _ => false) = true
  · cases hfm : L.frameMode with
    | frameless => simp [hfm] at hep_shape
    | leafFrame locals hls =>
      rw [hfm] at hstep hfp_var hep_shape
      cases wd with
      | w => simp at hep_shape
      | x =>
        cases addr with
        | off _ _ => simp at hep_shape
        | preIdx _ _ => simp at hep_shape
        | postIdx b imm7 =>
          by_cases hcond : rt1 = 29#5 ∧ rt2 = 30#5 ∧ b = 31#5
          · obtain ⟨rfl, rfl, rfl⟩ := hcond
            by_cases hep : (imm7.signExtend 64 == 2#64 && spDeltaWithFp (.leafFrame locals hls) spVarId fpVarId ss.sp == some (-16)) = true
            · simp only [hep, ite_true, Except.ok.injEq, SymA64Step.next.injEq] at hstep
              subst hstep
              simp only [Bool.and_eq_true, beq_iff_eq] at hep
              obtain ⟨himm2, hsp_d⟩ := hep
              have hsp_eval : evalSymExpr ρ ss.sp = L.entrySp + BitVec.ofInt 64 (-16) :=
                spDeltaWithFp_eval hfm hOk hsp_var hfp_var hsp_d
              have hsp_16 : a.sp.toNat % 16 = 0 := by
                rw [hrel.2.1, hsp_eval]
                exact spDelta_mod16_align (layoutOk_sp_align16 hOk) (by decide)
              have hp := layoutOk_leaf_props hOk hfm
              have hsp_eq_fp : a.sp = L.savedFpAddr := by
                rw [hrel.2.1, hsp_eval]
                apply BitVec.eq_of_toNat_eq
                unfold Layout.savedFpAddr
                rw [hfm]
                simp only [FrameMode.locals]
                rw [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_add, BitVec.toNat_ofNat]
                have := hp.2.2.2.1; have := hp.2.2.2.2; omega
              have hsp_add8 : a.sp + 8#64 = L.savedLrAddr := by rw [hsp_eq_fp]; rfl
              have hoff16 : (imm7.signExtend 64 <<< 3) = 16#64 := by rw [himm2]; decide
              have hsp_add16 : a.sp + 16#64 = L.entrySp := by
                rw [hsp_eq_fp]; apply BitVec.eq_of_toNat_eq
                unfold Layout.savedFpAddr; rw [hfm]; simp only [FrameMode.locals]
                rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, show (16#64 : BitVec 64).toNat = 16 from rfl]
                have := hp.2.2.2.1; have := hp.2.2.2.2; omega
              have hepa : A64.evalPairAddr a .x (.postIdx 31#5 imm7) = .ok (a.sp, some (31#5, L.entrySp)) := by
                unfold A64.evalPairAddr A64.isAligned
                simp only [show a.readGprSp 31#5 .x = a.sp from rfl, hsp_16, beq_self_eq_true,
                  Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, hoff16, hsp_add16]
              have ⟨hfp_r, hlr_r⟩ := hrel.2.2.2.2.2.2.2.2 locals hls hfm
              have hr1 : A64.readMem a .x a.sp = some (evalSymExpr ρ (initRegs ⟨29, by decide⟩)) := by
                unfold A64.readMem; rw [hsp_eq_fp]; exact hfp_r
              have hr2 : A64.readMem a .x (a.sp + 8#64) = some (evalSymExpr ρ (initRegs ⟨30, by decide⟩)) := by
                unfold A64.readMem; rw [hsp_add8]; exact hlr_r
              have hsp_rel : A64FrameRel L c spVarId fpVarId initRegs ρ { ss with sp := .var spVarId }
                  (A64.applyWb a (some (31#5, L.entrySp))) := by
                refine ⟨hrel.1, ?_, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2.1,
                  ⟨hrel.2.2.2.2.2.2.1.mapped, hrel.2.2.2.2.2.2.1.block⟩, hrel.2.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2.2⟩
                change (a.writeGprSp 31#5 .x L.entrySp).sp = ρ.vars spVarId
                simp [A64.State.writeGprSp, A64.State.maskWidth, hsp_var]
              refine ⟨_, ?_, ((hsp_rel.writeGpr_no_advance 29#5 .x _ _ rfl).writeGpr_no_advance 30#5 .x _ _ rfl).advance_only, ?_⟩
              · unfold A64.execInstr; rw [ite_eq_right hrt_eq, hepa]
                simp only [show (A64.wbHasAlias 29#5 (some (31#5, L.entrySp)) ||
                  A64.wbHasAlias 30#5 (some (31#5, L.entrySp))) = false from rfl,
                  Bool.false_eq_true, ite_false, hr1, hr2]
              · simp [SymState.advance, memId_writeGpr, symWriteIr_writeGpr, hmid_inv]
            · simp only [hep, Bool.false_eq_true, ite_false] at hstep; cases hstep
          · exfalso
            by_cases h1 : rt1 = 29#5 <;> by_cases h2 : rt2 = 30#5 <;> by_cases h3 : b = 31#5
            · exact hcond ⟨h1, h2, h3⟩
            all_goals simp [h1, h2, h3] at hep_shape
  · cases hpair : symEvalPairAddr ss wd addr with
    | mk eff wb =>
      rw [hpair] at hstep
      cases hfm : L.frameMode with
      | frameless =>
        rw [hfm] at hstep; dsimp only at hstep
        cases wd <;> cases addr <;> exact hgeneral .frameless eff wb _ _ _ hfm rfl rfl rfl hpair hstep
      | leafFrame locals hls =>
        rw [hfm] at hstep hep_shape; dsimp only at hstep
        cases wd with
        | w => cases addr <;> exact hgeneral (.leafFrame locals hls) eff wb _ _ _ hfm rfl rfl rfl hpair hstep
        | x =>
          cases addr with
          | off _ _ =>
            split at hstep
            · exact hgeneral (.leafFrame locals hls) eff wb _ _ _ hfm rfl rfl rfl hpair (by simp_all)
            · exact hgeneral (.leafFrame locals hls) eff wb _ _ _ hfm rfl rfl rfl hpair hstep
          | preIdx _ _ =>
            split at hstep
            · exact hgeneral (.leafFrame locals hls) eff wb _ _ _ hfm rfl rfl rfl hpair (by simp_all)
            · exact hgeneral (.leafFrame locals hls) eff wb _ _ _ hfm rfl rfl rfl hpair hstep
          | postIdx b imm7 =>
            by_cases hcond : rt1 = 29#5 ∧ rt2 = 30#5 ∧ b = 31#5
            · obtain ⟨rfl, rfl, rfl⟩ := hcond
              simp at hep_shape
            · split at hstep
              · rename_i hc; simp_all
              · exact hgeneral (.leafFrame locals hls) eff wb _ _ _ hfm rfl rfl rfl hpair hstep

theorem symStepA64_stp_sound {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {ss s' : SymState} {a : A64.State}
    {w : BitVec 32} {wd : A64.Width} {rt1 rt2 : A64.Reg} {addr : A64.PairAddrMode}
    {irRev : List SymWrite} {irReads : List SymRead} {aoWrites : List SymWrite}
    (hOk : L.Ok c)
    (hsp_var : ρ.vars spVarId = L.entrySp)
    (hfp_var : L.frameMode ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hrel : A64FrameRel L c spVarId fpVarId initRegs ρ ss a)
    (hstep : symStepA64 L.frameMode spVarId fpVarId initRegs ss w (.stp wd rt1 rt2 addr) = .ok (.next s'))
    (hmem_step : MemIrStepOk L ρ irRev irReads)
    (hir_all : ∀ x ∈ irRev, x.space = .irMem)
    (hwrite_code_disj : ∀ x ∈ irRev, ∀ j : Nat, j < x.mw.bytes → ∀ i : Nat, i < c.size →
      c.base + BitVec.ofNat 64 i ≠ evalSymExpr ρ x.addr + BitVec.ofNat 64 j)
    (hmatch : writeListsEq aoWrites irRev = true)
    (hsfx : ∃ pfx, SymWriteIr aoWrites = pfx ++ SymWriteIr s'.writes)
    (hmid_inv : ss.memId = (SymWriteIr ss.writes).length) :
    ∃ a', A64.execInstr a w (.stp wd rt1 rt2 addr) = .next a' ∧
      A64FrameRel L c spVarId fpVarId initRegs ρ s' a' ∧
      s'.memId = (SymWriteIr s'.writes).length := by
  simp only [symStepA64, isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
  cases hpair : symEvalPairAddr ss wd addr with
  | mk eff wb =>
    rw [hpair] at hstep; dsimp only at hstep
    by_cases hwa : (wbHasAlias rt1 wb || wbHasAlias rt2 wb) = true
    · rw [ite_eq_left hwa] at hstep; cases hstep
    rw [ite_eq_right hwa] at hstep
    have hgo : ∀ (mw : A64.MemWidth) (off2 : BitVec 64),
        mw = (match wd with | .w => .w | .x => .x) →
        off2 = (match wd with | .w => 4#64 | .x => 8#64) →
        ∃ a', A64.execInstr a w (.stp wd rt1 rt2 addr) = .next a' ∧
          A64FrameRel L c spVarId fpVarId initRegs ρ s' a' ∧
          s'.memId = (SymWriteIr s'.writes).length := by
      intro mw off2 hmw_def hoff_def
      have hwa_f : (A64.wbHasAlias rt1 (wb.map (fun p => (p.1, evalSymExpr ρ p.2))) ||
          A64.wbHasAlias rt2 (wb.map (fun p => (p.1, evalSymExpr ρ p.2)))) = false := by
        rw [wbHasAlias_map_eq, wbHasAlias_map_eq]
        cases h1 : wbHasAlias rt1 wb <;> cases h2 : wbHasAlias rt2 wb <;> simp_all
      split at hstep
      · rename_i sp1 sp2 hc1 hc2
        by_cases hsp_ne : (sp1 != sp2) = true
        · rw [ite_eq_left hsp_ne] at hstep; cases hstep
        rw [ite_eq_right hsp_ne] at hstep
        have hsp_eq : sp1 = sp2 := by cases sp1 <;> cases sp2 <;> simp_all
        subst hsp_eq
        simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
        subst hstep
        have ⟨hal, _, hcl1⟩ := eval_symFrameAddrCheck_ok rfl hOk hsp_var hfp_var hrel.2.1 hc1
        have ⟨_, _, hcl2⟩ := eval_symFrameAddrCheck_ok rfl hOk hsp_var hfp_var hrel.2.1 hc2
        have hEP := eval_symEvalPairAddr ρ ss a hrel.2.1 hrel.2.2.2.1 wd addr (by
          intro hb; exact hal (by cases addr <;> exact hb))
        rw [hpair] at hEP
        have hv1 := hrel.readGpr rt1 wd
        have hv2 := hrel.readGpr rt2 wd
        cases sp1 with
        | frame =>
          obtain ⟨locals, hls, ra1, hfm, hr1, hlo1, hhi1, hcont1⟩ :=
            classifyAddr_frame_spec rfl hOk hsp_var hfp_var hcl1
          obtain ⟨locals2, hls2, ra2, hfm2, hr2, hlo2, hhi2, hcont2⟩ :=
            classifyAddr_frame_spec rfl hOk hsp_var hfp_var hcl2
          rw [hfm] at hfm2; cases hfm2
          rw [hfm] at hr1 hr2
          cases wd
          · simp only at hhi1 hhi2 hcont1 hcont2 ⊢
            have hmap1 := frame_bytes_mapped hOk hrel.2.2.2.2.2.2.1 hcont1
            have hmap2 := frame_bytes_mapped hOk hrel.2.2.2.2.2.2.1 hcont2
            rw [eval_symAddrOffset] at hmap2 hcont2
            have hrel1 := (hrel.applyWb wb).write_frame hOk hsp_var
              (fun l _ hl => hfp_var (by intro hc; rw [hl] at hc; cases hc))
              mw eff (ss.readGpr rt1 .w) ra1 locals hfm hr1 hlo1
              (by rw [hmw_def]; exact hhi1) (by rw [hmw_def]; exact hcont1)
            have hrel2 := hrel1.write_frame hOk hsp_var
              (fun l _ hl => hfp_var (by intro hc; rw [hl] at hc; cases hc))
              mw (symAddrOffset eff off2) (ss.readGpr rt2 .w) ra2 locals hfm
              (by rw [hoff_def]; exact hr2) hlo2 (by rw [hmw_def]; exact hhi2)
              (by rw [eval_symAddrOffset, hmw_def, hoff_def]; exact hcont2)
            rw [eval_symAddrOffset] at hrel2
            refine ⟨_, ?_, by simpa only [SymState.advance, symApplyWb_memId_eq, symApplyWb_writes_eq, hmw_def, hoff_def, hv1, hv2, Nat.add_zero] using hrel2.advance_only, ?_⟩
            · unfold A64.execInstr; rw [hEP]
              simp only [hwa_f, Bool.false_eq_true, ite_false, hmap1, hmap2, hv1, hv2]
            · simp [SymState.advance, SymWriteIr, symApplyWb_memId_eq, symApplyWb_writes_eq, hmid_inv]
          · simp only at hhi1 hhi2 hcont1 hcont2 ⊢
            have hmap1 := frame_bytes_mapped hOk hrel.2.2.2.2.2.2.1 hcont1
            have hmap2 := frame_bytes_mapped hOk hrel.2.2.2.2.2.2.1 hcont2
            rw [eval_symAddrOffset] at hmap2 hcont2
            have hrel1 := (hrel.applyWb wb).write_frame hOk hsp_var
              (fun l _ hl => hfp_var (by intro hc; rw [hl] at hc; cases hc))
              mw eff (ss.readGpr rt1 .x) ra1 locals hfm hr1 hlo1
              (by rw [hmw_def]; exact hhi1) (by rw [hmw_def]; exact hcont1)
            have hrel2 := hrel1.write_frame hOk hsp_var
              (fun l _ hl => hfp_var (by intro hc; rw [hl] at hc; cases hc))
              mw (symAddrOffset eff off2) (ss.readGpr rt2 .x) ra2 locals hfm
              (by rw [hoff_def]; exact hr2) hlo2 (by rw [hmw_def]; exact hhi2)
              (by rw [eval_symAddrOffset, hmw_def, hoff_def]; exact hcont2)
            rw [eval_symAddrOffset] at hrel2
            refine ⟨_, ?_, by simpa only [SymState.advance, symApplyWb_memId_eq, symApplyWb_writes_eq, hmw_def, hoff_def, hv1, hv2, Nat.add_zero] using hrel2.advance_only, ?_⟩
            · unfold A64.execInstr; rw [hEP]
              simp only [hwa_f, Bool.false_eq_true, ite_false, hmap1, hmap2, hv1, hv2]
            · simp [SymState.advance, SymWriteIr, symApplyWb_memId_eq, symApplyWb_writes_eq, hmid_inv]
        | irMem =>
          let w1 : SymWrite := { id := ss.memId, space := .irMem, addr := eff, mw := mw, val := ss.readGpr rt1 wd }
          let w2 : SymWrite := { id := ss.memId + 1, space := .irMem, addr := symAddrOffset eff off2, mw := mw, val := ss.readGpr rt2 wd }
          have hsfx2 : ∃ pfx, SymWriteIr aoWrites = pfx ++ (w2 :: w1 :: SymWriteIr ss.writes) := by
            obtain ⟨pfx, hp⟩ := hsfx
            refine ⟨pfx, ?_⟩
            rw [hp]
            dsimp only [SymState.advance]
            rw [symApplyWb_memId_eq, symApplyWb_writes_eq]
            simp only [SymWriteIr, List.filter_cons, beq_self_eq_true, ite_true, w1, w2, hmw_def, hoff_def]
            cases wd <;> simp
          have hsfx1 : ∃ pfx, SymWriteIr aoWrites = pfx ++ (w1 :: SymWriteIr ss.writes) := by
            obtain ⟨pfx, hp⟩ := hsfx2; exact ⟨pfx ++ [w2], by simpa [List.append_assoc] using hp⟩
          obtain ⟨hm1, ha1, hmw1, hv1_eq⟩ := symWriteIr_next_eq (w := w1) hmatch hir_all hsfx1
          obtain ⟨hm2, ha2, hmw2, hv2_eq⟩ := symWriteIr_next_eq (w := w2) (sWrites := w1 :: ss.writes) hmatch hir_all (by
            obtain ⟨pfx, hp⟩ := hsfx2
            exact ⟨pfx, by rw [hp]; simp [SymWriteIr, w1]⟩)
          let bw1 := irRev[irRev.length - 1 - (SymWriteIr ss.writes).length]
          let bw2 := irRev[irRev.length - 1 - (SymWriteIr (w1 :: ss.writes)).length]
          have hlen2 : (SymWriteIr (w1 :: ss.writes)).length = ss.memId + 1 := by
            simp [SymWriteIr, w1, hmid_inv]
          have hnext1 : ρ.memAt (ss.memId + 1) =
              applyMemWrite (ρ.memAt ss.memId) mw (evalSymExpr ρ eff) (evalSymExpr ρ (ss.readGpr rt1 wd)) := by
            rw [hmid_inv, hmem_step.1 _ hm1, hmw_write_eq ρ _ mw bw1.mw eff bw1.addr _ bw1.val ha1 hmw1 hv1_eq]
          have hnext2 : ρ.memAt (ss.memId + 1 + 1) =
              applyMemWrite (ρ.memAt (ss.memId + 1)) mw (evalSymExpr ρ (symAddrOffset eff off2)) (evalSymExpr ρ (ss.readGpr rt2 wd)) := by
            have hstep2 := hmem_step.1 (ss.memId + 1) (hlen2 ▸ hm2)
            have hidx : irRev[irRev.length - 1 - (ss.memId + 1)]'(by omega) = bw2 := by
              simp only [bw2, hlen2]
            dsimp only at hstep2
            rw [hidx] at hstep2
            rw [hstep2, hmw_write_eq ρ _ mw bw2.mw (symAddrOffset eff off2) bw2.addr _ bw2.val ha2 hmw2 hv2_eq]
          have hd1 : ∀ j : Nat, j < mw.bytes → L.frameSpan.contains (evalSymExpr ρ eff + BitVec.ofNat 64 j) 1 = false := by
            intro j hj; have := hmem_step.2.1 _ hm1 j (hmw1 ▸ hj); rwa [← ha1] at this
          have hd2 : ∀ j : Nat, j < mw.bytes → L.frameSpan.contains (evalSymExpr ρ (symAddrOffset eff off2) + BitVec.ofNat 64 j) 1 = false := by
            intro j hj; have := hmem_step.2.1 _ hm2 j (hmw2 ▸ hj); rwa [← ha2] at this
          have hc1' : ∀ j : Nat, j < mw.bytes → ∀ i : Nat, i < c.size →
              c.base + BitVec.ofNat 64 i ≠ evalSymExpr ρ eff + BitVec.ofNat 64 j := by
            intro j hj i hi; have := hwrite_code_disj bw1 (List.getElem_mem _) j (hmw1 ▸ hj) i hi; rwa [← ha1] at this
          have hc2' : ∀ j : Nat, j < mw.bytes → ∀ i : Nat, i < c.size →
              c.base + BitVec.ofNat 64 i ≠ evalSymExpr ρ (symAddrOffset eff off2) + BitVec.ofNat 64 j := by
            intro j hj i hi; have := hwrite_code_disj bw2 (List.getElem_mem _) j (hmw2 ▸ hj) i hi; rwa [← ha2] at this
          have hmap1 : A64.checkMapped a (evalSymExpr ρ eff) mw.bytes = true :=
            irMem_write_mapped hOk hrel.2.2.2.2.1 hd1 (fun j hj => by
              have ⟨b, hb⟩ := hmem_step.2.2.1 _ hm1 j (hmw1 ▸ hj)
              exact ⟨b, by rw [hmid_inv, ha1]; exact hb⟩)
          have hmap2 : A64.checkMapped a (evalSymExpr ρ (symAddrOffset eff off2)) mw.bytes = true := by
            apply checkMapped_of_mem_exists mw.bytes; intro j hj
            have hnot_loc : L.localsSpan.contains (evalSymExpr ρ (symAddrOffset eff off2) + BitVec.ofNat 64 j) 1 = false := by
              cases hl : L.localsSpan.contains (evalSymExpr ρ (symAddrOffset eff off2) + BitVec.ofNat 64 j) 1
              · rfl
              · have hf := localsSpan_sub_frameSpan_ok hOk hl; rw [hd2 j hj] at hf; cases hf
            have ⟨b, hb⟩ := hmem_step.2.2.1 (ss.memId + 1) (hlen2 ▸ hm2) j (by
              have hidx_eq : irRev[irRev.length - 1 - (ss.memId + 1)]'(by omega) = bw2 := by simp only [bw2, hlen2]
              rw [hidx_eq]; exact hmw2 ▸ hj)
            have hidx2 : irRev[irRev.length - 1 - (ss.memId + 1)]'(by omega) = bw2 := by
              simp only [bw2, hlen2]
            rw [hidx2] at hb
            have hsome1 : (ρ.memAt (ss.memId + 1) (evalSymExpr ρ (symAddrOffset eff off2) + BitVec.ofNat 64 j)).isSome = true := by
              rw [← ha2] at hb; rw [hb]; rfl
            have hbyte_isSome : (a.mem (evalSymExpr ρ (symAddrOffset eff off2) + BitVec.ofNat 64 j)).isSome = true := by
              rw [hrel.2.2.2.2.1 _ hnot_loc]
              rw [hnext1] at hsome1
              have hne_half : ∀ k : Nat, k < mw.bytes →
                  evalSymExpr ρ (symAddrOffset eff off2) + BitVec.ofNat 64 j ≠ evalSymExpr ρ eff + BitVec.ofNat 64 k := by
                intro k hk heq
                rw [eval_symAddrOffset] at heq
                have hsub : off2 + BitVec.ofNat 64 j = BitVec.ofNat 64 k := by
                  have ht := congrArg BitVec.toNat heq
                  simp only [BitVec.add_assoc] at ht
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht ⊢
                  omega
                have htn := congrArg BitVec.toNat hsub
                cases wd <;> simp [hoff_def, hmw_def, A64.MemWidth.bytes, BitVec.toNat_add, BitVec.toNat_ofNat] at htn hj hk <;> omega
              rw [writeMem_mem_other (ρ.memAt ss.memId) mw (evalSymExpr ρ eff) _ _ hne_half] at hsome1
              exact hsome1
            exact Option.isSome_iff_exists.mp hbyte_isSome
          have hrel1 := (hrel.applyWb wb).write_irMem hOk mw eff (ss.readGpr rt1 wd) (by simpa [symApplyWb_memId_eq] using hnext1) hd1 hc1'
          have hrel2 := hrel1.write_irMem hOk mw (symAddrOffset eff off2) (ss.readGpr rt2 wd) (by simpa [symApplyWb_memId_eq] using hnext2) hd2 hc2'
          rw [eval_symAddrOffset] at hmap2 hrel2
          refine ⟨_, ?_, hrel2.advance_only, ?_⟩
          · unfold A64.execInstr; rw [hEP]
            simp only [hwa_f, Bool.false_eq_true, ite_false]
            cases wd <;> (
              simp only [hmw_def, hoff_def, A64.MemWidth.bytes] at hmap1 hmap2 ⊢
              rw [hmap1, hmap2]
              simp only [hv1, hv2])
          · simp [SymState.advance, SymWriteIr, symApplyWb_memId_eq, symApplyWb_writes_eq, hmid_inv]
      · cases hstep
      · cases hstep
    exact hgo _ _ rfl rfl

theorem symStepA64_ctrl_sound {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {ss s' : SymState} {a : A64.State}
    {w : BitVec 32} {instr : A64.Instr}
    (hrel : A64FrameRel L c spVarId fpVarId initRegs ρ ss a) :
    (∀ target, symStepA64 L.frameMode spVarId fpVarId initRegs ss w instr = .ok (.jump target s') →
      ∃ a', A64.execInstr a w instr = .next a' ∧ a'.pc = target ∧
        A64FrameRel L c spVarId fpVarId initRegs ρ s' a') ∧
    (symStepA64 L.frameMode spVarId fpVarId initRegs ss w instr = .ok (.ret s') →
      ∃ a', A64.execInstr a w instr = .next a' ∧
        a'.pc = evalSymExpr ρ (ss.regs ⟨30, by decide⟩) ∧
        A64FrameRel L c spVarId fpVarId initRegs ρ { s' with pc := a'.pc } a') ∧
    (∀ cond takenPc fallPc,
      symStepA64 L.frameMode spVarId fpVarId initRegs ss w instr = .ok (.branch cond takenPc fallPc s') →
      (evalSymCond ρ cond = true →
        ∃ a', A64.execInstr a w instr = .next a' ∧
          A64FrameRel L c spVarId fpVarId initRegs ρ { s' with pc := takenPc } a') ∧
      (evalSymCond ρ cond = false →
        ∃ a', A64.execInstr a w instr = .next a' ∧
          A64FrameRel L c spVarId fpVarId initRegs ρ { s' with pc := fallPc } a')) := by
  have hleaf_of : ∀ st, symStepA64 L.frameMode spVarId fpVarId initRegs ss w instr = .ok st →
      isLeafA64Instr instr = true := by
    intro st hs; unfold symStepA64 at hs
    cases hl : isLeafA64Instr instr
    · simp [hl] at hs
    · rfl
  have hnot_next : ∀ {st : SymA64Step}, symStepA64 L.frameMode spVarId fpVarId initRegs ss w instr = .ok st →
      (match st with | .next _ => False | _ => True) →
      match instr with
      | .b _ | .bCond _ _ | .cbz _ _ _ | .cbnz _ _ _ | .tbz _ _ _ | .tbnz _ _ _ | .ret _ => True
      | _ => False := by
    intro st hs hnn
    have hl := hleaf_of _ hs
    cases instr with
    | b _ | bCond _ _ | cbz _ _ _ | cbnz _ _ _ | tbz _ _ _ | tbnz _ _ _ | ret _ => trivial
    | ldrLit _ _ _ | ldrswLit _ _ => simp [symStepA64, hl] at hs
    | hint k =>
      cases k <;> simp [symStepA64, isLeafA64Instr] at hl hs
      subst hs; exact hnn
    | mrs rt sr =>
      cases sr <;> simp [symStepA64, isLeafA64Instr] at hl hs
      subst hs; exact hnn
    | movWide _ _ _ _ _ | addSubImm _ _ _ _ _ _ | addSubReg _ _ _ _ _ _ _ | addSubExt _ _ _ _ _ _ _
    | logicReg _ _ _ _ _ _ _ | extr _ _ _ _ _ _ | shiftReg _ _ _ _ _
    | madd _ _ _ _ _ | msub _ _ _ _ _ | smaddl _ _ _ _ | smsubl _ _ _ _
    | umaddl _ _ _ _ | umsubl _ _ _ _ | smulh _ _ _ | umulh _ _ _
    | udiv _ _ _ _ | sdiv _ _ _ _ | condSel _ _ _ _ _ _ | condCmpReg _ _ _ _ _ _ | condCmpImm _ _ _ _ _ _ =>
      simp only [symStepA64, isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hs
      cases hs; exact hnn
    | logicImm _ _ _ _ _ _ _ | bitOp _ _ _ _ =>
      simp only [symStepA64, isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hs
      split at hs <;> (try cases hs)
      exact hnn
    | bitfield _ _ _ _ _ _ _ =>
      simp only [symStepA64, isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hs
      split at hs
      · cases hs
      · split at hs <;> (try cases hs)
        exact hnn
    | ldr _ _ _ | ldrs _ _ _ _ | str _ _ _ =>
      simp only [symStepA64, isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hs
      cases hs_ev : symEvalAddr ss _ _ with
      | error _ => rw [hs_ev] at hs; cases hs
      | ok p =>
        obtain ⟨eff, wb⟩ := p
        rw [hs_ev] at hs; dsimp only at hs
        repeat' (first | cases hs | (simp only [Except.ok.injEq] at hs; subst hs; exact hnn) | split at hs)
        all_goals simp_all
    | ldp _ _ _ _ | stp _ _ _ _ =>
      simp only [symStepA64, isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hs
      cases hs_ev : symEvalPairAddr ss _ _ with
      | mk eff wb =>
        rw [hs_ev] at hs; dsimp only at hs
        repeat' (first | cases hs | (simp only [Except.ok.injEq] at hs; subst hs; exact hnn) | split at hs)
        all_goals simp_all
    | _ => simp [isLeafA64Instr] at hl
  have hsetPc : ∀ (npc : BitVec 64) (nst : Nat),
      A64FrameRel L c spVarId fpVarId initRegs ρ { ss with pc := npc, steps := nst } (a.setPc npc) := fun npc nst =>
    ⟨rfl, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2.1,
     ⟨hrel.2.2.2.2.2.2.1.mapped, hrel.2.2.2.2.2.2.1.block⟩, hrel.2.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro target hs
    have hctrl := hnot_next hs trivial
    cases instr with
    | b imm26 =>
      simp only [symStepA64, isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hs
      simp only [Except.ok.injEq, SymA64Step.jump.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      refine ⟨a.setPc (a.pc + (imm26.signExtend 64 <<< 2)), rfl, by change a.pc + _ = _; rw [hrel.1], ?_⟩
      simpa [SymState.advance, hrel.1] using hsetPc (a.pc + (imm26.signExtend 64 <<< 2)) (ss.steps + 1)
    | bCond _ _ | cbz _ _ _ | cbnz _ _ _ | tbz _ _ _ | tbnz _ _ _ =>
      simp only [symStepA64, isLeafA64Instr] at hs; cases hs
    | ret rn =>
      simp only [symStepA64, isLeafA64Instr] at hs
      by_cases h30 : (rn == A64.Reg.lr) = true <;> simp [h30] at hs
    | _ => cases hctrl
  · intro hs
    have hctrl := hnot_next hs trivial
    cases instr with
    | ret rn =>
      simp only [symStepA64, isLeafA64Instr] at hs
      by_cases h30 : (!rn == A64.Reg.lr) = true
      · simp [h30] at hs
      · have hrn : rn = A64.Reg.lr := by
          cases h : (rn == A64.Reg.lr)
          · simp [h] at h30
          · exact eq_of_beq h
        subst hrn
        simp [A64.Reg.lr] at hs
        subst hs
        have hlr : a.readGpr 30#5 .x = evalSymExpr ρ (ss.regs ⟨30, by decide⟩) := hrel.readGpr 30#5 .x
        refine ⟨a.setPc (a.readGpr 30#5 .x), rfl, hlr, ?_⟩
        exact ⟨rfl, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2.1,
          ⟨hrel.2.2.2.2.2.2.1.mapped, hrel.2.2.2.2.2.2.1.block⟩, hrel.2.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2.2⟩
    | b _ | bCond _ _ | cbz _ _ _ | cbnz _ _ _ | tbz _ _ _ | tbnz _ _ _ =>
      simp only [symStepA64, isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hs; cases hs
    | _ => cases hctrl
  · intro cond takenPc fallPc hs
    have hctrl := hnot_next hs trivial
    cases instr with
    | bCond cc imm19 =>
      simp only [symStepA64, isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hs
      simp only [Except.ok.injEq, SymA64Step.branch.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
      have hc : A64.Nzcv.condHolds cc a.nzcv = evalSymCond ρ (foldCond (normCond (condExpr cc ss.flags))) := by
        rw [eval_foldCond, eval_normCond, eval_condExpr, hrel.2.2.1]
      refine ⟨fun ht => ⟨a.setPc (a.pc + (imm19.signExtend 64 <<< 2)), by unfold A64.execInstr; rw [hc, ht]; rfl, by simpa [SymState.advance, hrel.1] using hsetPc (a.pc + (imm19.signExtend 64 <<< 2)) (ss.steps + 1)⟩,
              fun hf => ⟨a.setPc (a.pc + 4#64), by unfold A64.execInstr; rw [hc, hf]; rfl, by simpa [SymState.advance, hrel.1] using hsetPc (a.pc + 4#64) (ss.steps + 1)⟩⟩
    | cbz wd rt imm19 =>
      simp only [symStepA64, isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hs
      simp only [Except.ok.injEq, SymA64Step.branch.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
      have hc : (a.readGpr rt wd == 0#64) = evalSymCond ρ (.cmp .eq wd (ss.readGpr rt wd) (.const 0#64)) := by
        simp only [evalSymCond, evalSymCmp, evalSymExpr, hrel.readGpr rt wd]
        cases wd
        · have hm : BitVec.setWidth 32 (a.readGpr rt .w) = 0#32 ↔ a.readGpr rt .w = 0#64 := by
            unfold A64.State.readGpr; split <;> (simp only [A64.State.maskWidth]; bv_omega)
          rw [hrel.readGpr rt .w] at hm
          by_cases h0 : evalSymExpr ρ (ss.readGpr rt .w) = 0#64
          · simp [h0]
          · have hsw : ¬(BitVec.setWidth 32 (evalSymExpr ρ (ss.readGpr rt .w)) = 0#32) := fun h => h0 (hm.mp h)
            simp [beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr hsw]
        · rfl
      refine ⟨fun ht => ⟨a.setPc (a.pc + (imm19.signExtend 64 <<< 2)), by unfold A64.execInstr; rw [hc, ht]; rfl, by simpa [SymState.advance, hrel.1] using hsetPc (a.pc + (imm19.signExtend 64 <<< 2)) (ss.steps + 1)⟩,
              fun hf => ⟨a.setPc (a.pc + 4#64), by unfold A64.execInstr; rw [hc, hf]; rfl, by simpa [SymState.advance, hrel.1] using hsetPc (a.pc + 4#64) (ss.steps + 1)⟩⟩
    | cbnz wd rt imm19 =>
      simp only [symStepA64, isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hs
      simp only [Except.ok.injEq, SymA64Step.branch.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
      have hc : (a.readGpr rt wd != 0#64) = evalSymCond ρ (.cmp .ne wd (ss.readGpr rt wd) (.const 0#64)) := by
        simp only [evalSymCond, evalSymCmp, evalSymExpr, hrel.readGpr rt wd]
        cases wd
        · have hm : BitVec.setWidth 32 (a.readGpr rt .w) = 0#32 ↔ a.readGpr rt .w = 0#64 := by
            unfold A64.State.readGpr; split <;> (simp only [A64.State.maskWidth]; bv_omega)
          rw [hrel.readGpr rt .w] at hm
          by_cases h0 : evalSymExpr ρ (ss.readGpr rt .w) = 0#64
          · simp [h0]
          · have hsw : ¬(BitVec.setWidth 32 (evalSymExpr ρ (ss.readGpr rt .w)) = 0#32) := fun h => h0 (hm.mp h)
            simp [bne, beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr hsw]
        · rfl
      refine ⟨fun ht => ⟨a.setPc (a.pc + (imm19.signExtend 64 <<< 2)), by unfold A64.execInstr; rw [hc, ht]; rfl, by simpa [SymState.advance, hrel.1] using hsetPc (a.pc + (imm19.signExtend 64 <<< 2)) (ss.steps + 1)⟩,
              fun hf => ⟨a.setPc (a.pc + 4#64), by unfold A64.execInstr; rw [hc, hf]; rfl, by simpa [SymState.advance, hrel.1] using hsetPc (a.pc + 4#64) (ss.steps + 1)⟩⟩
    | tbz rt b imm14 =>
      simp only [symStepA64, isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hs
      simp only [Except.ok.injEq, SymA64Step.branch.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
      have hc : (!(a.readGpr rt .x).getLsbD b.toNat) = evalSymCond ρ (.not (.bit .x (ss.readGpr rt .x) b.toNat)) := by
        simp only [evalSymCond, hrel.readGpr rt .x]
      refine ⟨fun ht => ⟨a.setPc (a.pc + (imm14.signExtend 64 <<< 2)), by unfold A64.execInstr; rw [hc, ht]; rfl, by simpa [SymState.advance, hrel.1] using hsetPc (a.pc + (imm14.signExtend 64 <<< 2)) (ss.steps + 1)⟩,
              fun hf => ⟨a.setPc (a.pc + 4#64), by unfold A64.execInstr; rw [hc, hf]; rfl, by simpa [SymState.advance, hrel.1] using hsetPc (a.pc + 4#64) (ss.steps + 1)⟩⟩
    | tbnz rt b imm14 =>
      simp only [symStepA64, isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hs
      simp only [Except.ok.injEq, SymA64Step.branch.injEq] at hs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
      have hc : ((a.readGpr rt .x).getLsbD b.toNat) = evalSymCond ρ (.bit .x (ss.readGpr rt .x) b.toNat) := by
        simp only [evalSymCond, hrel.readGpr rt .x]
      refine ⟨fun ht => ⟨a.setPc (a.pc + (imm14.signExtend 64 <<< 2)), by unfold A64.execInstr; rw [hc, ht]; rfl, by simpa [SymState.advance, hrel.1] using hsetPc (a.pc + (imm14.signExtend 64 <<< 2)) (ss.steps + 1)⟩,
              fun hf => ⟨a.setPc (a.pc + 4#64), by unfold A64.execInstr; rw [hc, hf]; rfl, by simpa [SymState.advance, hrel.1] using hsetPc (a.pc + 4#64) (ss.steps + 1)⟩⟩
    | b _ =>
      simp only [symStepA64, isLeafA64Instr] at hs; cases hs
    | ret rn =>
      simp only [symStepA64, isLeafA64Instr] at hs
      by_cases h30 : (rn == A64.Reg.lr) = true <;> simp [h30] at hs
    | _ => cases hctrl

end A64Leaf
