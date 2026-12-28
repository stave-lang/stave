import A64Leaf.SymA64Ops

set_option autoImplicit false

namespace A64Leaf

def A64FrameRel (L : Layout) (c : Code) (spVarId fpVarId : Nat)
    (initRegs : Fin 31 → SymExpr) (ρ : SymEnv) (s : SymState) (a : A64.State) : Prop :=
  a.pc = s.pc ∧
  a.sp = evalSymExpr ρ s.sp ∧
  a.nzcv = evalSymFlags ρ s.flags ∧
  (∀ i : Fin 31, a.gprs i = evalSymExpr ρ (s.regs i)) ∧
  (∀ addr : BitVec 64, L.localsSpan.contains addr 1 = false → a.mem addr = ρ.memAt s.memId addr) ∧
  CodeLoaded c a ∧
  FrameMapped L a ∧
  FrameWritesRel L.frameMode L spVarId fpVarId ρ s.writes a ∧
  (∀ locals, L.frameMode = .leafFrame locals →
    a.readU64 L.savedFpAddr = some (evalSymExpr ρ (initRegs ⟨29, by decide⟩)) ∧
    a.readU64 L.savedLrAddr = some (evalSymExpr ρ (initRegs ⟨30, by decide⟩)))

theorem A64FrameRel.readGpr {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {s : SymState} {a : A64.State}
    (h : A64FrameRel L c spVarId fpVarId initRegs ρ s a) (r : A64.Reg) (wd : A64.Width) :
    a.readGpr r wd = evalSymExpr ρ (s.readGpr r wd) :=
  eqState_readGpr ρ s a h.2.2.2.1 r wd

theorem A64FrameRel.readGprSp {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {s : SymState} {a : A64.State}
    (h : A64FrameRel L c spVarId fpVarId initRegs ρ s a) (r : A64.Reg) (wd : A64.Width) :
    a.readGprSp r wd = evalSymExpr ρ (s.readGprSp r wd) :=
  eqState_readGprSp ρ s a h.2.1 h.2.2.2.1 r wd

theorem A64FrameRel.writeGpr_advance {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {s : SymState} {a : A64.State}
    (h : A64FrameRel L c spVarId fpVarId initRegs ρ s a)
    (r : A64.Reg) (wd : A64.Width) (ve : SymExpr) (va : BitVec 64)
    (hv : va = evalSymExpr ρ ve) :
    A64FrameRel L c spVarId fpVarId initRegs ρ (s.writeGpr r wd ve).advance
      (A64.advance (a.writeGpr r wd va)) := by
  have hg := writeGpr_gprs_eq ρ s a h.2.2.2.1 r wd ve va hv
  have hsp : (a.writeGpr r wd va).sp = a.sp := by unfold A64.State.writeGpr; split <;> rfl
  have hspS : (s.writeGpr r wd ve).sp = s.sp := by unfold SymState.writeGpr; split <;> rfl
  have hnz : (a.writeGpr r wd va).nzcv = a.nzcv := by unfold A64.State.writeGpr; split <;> rfl
  have hnzS : (s.writeGpr r wd ve).flags = s.flags := by unfold SymState.writeGpr; split <;> rfl
  have hmem : (a.writeGpr r wd va).mem = a.mem := by unfold A64.State.writeGpr; split <;> rfl
  have hmid : (s.writeGpr r wd ve).memId = s.memId := by unfold SymState.writeGpr; split <;> rfl
  have hwr : (s.writeGpr r wd ve).writes = s.writes := by unfold SymState.writeGpr; split <;> rfl
  have hpc : (a.writeGpr r wd va).pc = a.pc := by unfold A64.State.writeGpr; split <;> rfl
  have hpcS : (s.writeGpr r wd ve).pc = s.pc := by unfold SymState.writeGpr; split <;> rfl
  refine ⟨?_, ?_, ?_, hg, ?_, ?_, ?_, ?_, ?_⟩
  · change (a.writeGpr r wd va).pc + 4#64 = (s.writeGpr r wd ve).pc + 4#64
    rw [hpc, hpcS, h.1]
  · change (a.writeGpr r wd va).sp = evalSymExpr ρ (s.writeGpr r wd ve).sp
    rw [hsp, hspS, h.2.1]
  · change (a.writeGpr r wd va).nzcv = evalSymFlags ρ (s.writeGpr r wd ve).flags
    rw [hnz, hnzS, h.2.2.1]
  · intro addr hn
    change (a.writeGpr r wd va).mem addr = ρ.memAt (s.writeGpr r wd ve).memId addr
    rw [hmem, hmid]; exact h.2.2.2.2.1 addr hn
  · intro i hi; change (a.writeGpr r wd va).mem _ = _; rw [hmem]; exact h.2.2.2.2.2.1 i hi
  · intro i hi; change ∃ b, (a.writeGpr r wd va).mem _ = some b; rw [hmem]; exact h.2.2.2.2.2.2.1 i hi
  · exact h.2.2.2.2.2.2.2.1 |> fun hf => by
      intro addr ra mw signed wd' e hwd hrel hlo hhi hcont hlook
      have hwreq : (s.writeGpr r wd ve).advance.writes = s.writes := hwr
      rw [hwreq] at hlook
      have hres := hf addr ra mw signed wd' e hwd hrel hlo hhi hcont hlook
      have hbeq : ∀ j : Nat, j < mw.bytes →
          (A64.advance (a.writeGpr r wd va)).mem (evalSymExpr ρ addr + BitVec.ofNat 64 j) =
            a.mem (evalSymExpr ρ addr + BitVec.ofNat 64 j) := fun _ _ => congrFun hmem _
      dsimp only
      rw [readMem_eq_of_bytes_eq _ a mw _ signed wd' hbeq]
      exact hres
  · intro locals hfm
    have ⟨h1, h2⟩ := h.2.2.2.2.2.2.2.2 locals hfm
    have hm' : (A64.advance (a.writeGpr r wd va)).mem = a.mem := hmem
    have hr1 : (A64.advance (a.writeGpr r wd va)).readU64 L.savedFpAddr = a.readU64 L.savedFpAddr := by
      unfold A64.State.readU64 A64.State.readU32; simp only [hm']
    have hr2 : (A64.advance (a.writeGpr r wd va)).readU64 L.savedLrAddr = a.readU64 L.savedLrAddr := by
      unfold A64.State.readU64 A64.State.readU32; simp only [hm']
    exact ⟨hr1.trans h1, hr2.trans h2⟩

theorem A64FrameRel.writeGpr_flags_advance {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {s : SymState} {a : A64.State}
    (h : A64FrameRel L c spVarId fpVarId initRegs ρ s a)
    (r : A64.Reg) (wd : A64.Width) (ve : SymExpr) (va : BitVec 64)
    (hv : va = evalSymExpr ρ ve)
    (flS : Option SymFlags) (flA : Option A64.Nzcv)
    (hfl : flS.map (evalSymFlags ρ) = flA) :
    let s1 := s.writeGpr r wd ve
    let s2 := match flS with | some f => { s1 with flags := f } | none => s1
    let a1 := a.writeGpr r wd va
    let a2 := match flA with | some f => a1.setNzcv f | none => a1
    A64FrameRel L c spVarId fpVarId initRegs ρ s2.advance (A64.advance a2) := by
  have hbase := h.writeGpr_advance r wd ve va hv
  cases flS <;> cases flA <;> simp at hfl
  · exact hbase
  · subst hfl
    obtain ⟨hpc, hsp, _, hg, hmir, hcl, hfm, hfw, hsav⟩ := hbase
    exact ⟨hpc, hsp, rfl, hg, hmir, hcl, hfm, hfw, hsav⟩

theorem A64FrameRel.writeGprSp_flags_advance {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {s : SymState} {a : A64.State}
    (h : A64FrameRel L c spVarId fpVarId initRegs ρ s a)
    (r : A64.Reg) (wd : A64.Width) (ve : SymExpr) (va : BitVec 64)
    (hv : va = evalSymExpr ρ ve)
    (flS : Option SymFlags) (flA : Option A64.Nzcv)
    (hfl : flS.map (evalSymFlags ρ) = flA) :
    let s1 := s.writeGprSp r wd ve
    let s2 := match flS with | some f => { s1 with flags := f } | none => s1
    let a1 := a.writeGprSp r wd va
    let a2 := match flA with | some f => a1.setNzcv f | none => a1
    A64FrameRel L c spVarId fpVarId initRegs ρ s2.advance (A64.advance a2) := by
  have hg := writeGprSp_gprs_eq ρ s a h.2.2.2.1 r wd ve va hv
  have hsp := writeGprSp_sp_eq ρ s a h.2.1 r wd ve va hv
  have hpc : (a.writeGprSp r wd va).pc = a.pc := by unfold A64.State.writeGprSp; dsimp only; split <;> rfl
  have hpcS : (s.writeGprSp r wd ve).pc = s.pc := by unfold SymState.writeGprSp; dsimp only; split <;> rfl
  have hnz : (a.writeGprSp r wd va).nzcv = a.nzcv := by unfold A64.State.writeGprSp; dsimp only; split <;> rfl
  have hnzS : (s.writeGprSp r wd ve).flags = s.flags := by unfold SymState.writeGprSp; dsimp only; split <;> rfl
  have hmem : (a.writeGprSp r wd va).mem = a.mem := by unfold A64.State.writeGprSp; dsimp only; split <;> rfl
  have hmid : (s.writeGprSp r wd ve).memId = s.memId := by unfold SymState.writeGprSp; dsimp only; split <;> rfl
  have hwr : (s.writeGprSp r wd ve).writes = s.writes := by unfold SymState.writeGprSp; dsimp only; split <;> rfl
  have hbase : A64FrameRel L c spVarId fpVarId initRegs ρ (s.writeGprSp r wd ve).advance
      (A64.advance (a.writeGprSp r wd va)) := by
    refine ⟨?_, hsp, ?_, hg, ?_, ?_, ?_, ?_, ?_⟩
    · change (a.writeGprSp r wd va).pc + 4#64 = (s.writeGprSp r wd ve).pc + 4#64
      rw [hpc, hpcS, h.1]
    · change (a.writeGprSp r wd va).nzcv = evalSymFlags ρ (s.writeGprSp r wd ve).flags
      rw [hnz, hnzS, h.2.2.1]
    · intro addr hn
      change (a.writeGprSp r wd va).mem addr = ρ.memAt (s.writeGprSp r wd ve).memId addr
      rw [hmem, hmid]; exact h.2.2.2.2.1 addr hn
    · intro i hi; change (a.writeGprSp r wd va).mem _ = _; rw [hmem]; exact h.2.2.2.2.2.1 i hi
    · intro i hi; change ∃ b, (a.writeGprSp r wd va).mem _ = some b; rw [hmem]; exact h.2.2.2.2.2.2.1 i hi
    · intro addr ra mw signed wd' e hwd hrel hlo hhi hcont hlook
      have hwreq : (s.writeGprSp r wd ve).advance.writes = s.writes := hwr
      rw [hwreq] at hlook
      have hres := h.2.2.2.2.2.2.2.1 addr ra mw signed wd' e hwd hrel hlo hhi hcont hlook
      have hbeq : ∀ j : Nat, j < mw.bytes →
          (A64.advance (a.writeGprSp r wd va)).mem (evalSymExpr ρ addr + BitVec.ofNat 64 j) =
            a.mem (evalSymExpr ρ addr + BitVec.ofNat 64 j) := fun _ _ => congrFun hmem _
      dsimp only
      rw [readMem_eq_of_bytes_eq _ a mw _ signed wd' hbeq]
      exact hres
    · intro locals hfm
      have ⟨h1, h2⟩ := h.2.2.2.2.2.2.2.2 locals hfm
      have hr1 : (A64.advance (a.writeGprSp r wd va)).readU64 L.savedFpAddr = a.readU64 L.savedFpAddr := by
        unfold A64.State.readU64 A64.State.readU32; simp only [A64.advance, A64.State.setPc, hmem]
      have hr2 : (A64.advance (a.writeGprSp r wd va)).readU64 L.savedLrAddr = a.readU64 L.savedLrAddr := by
        unfold A64.State.readU64 A64.State.readU32; simp only [A64.advance, A64.State.setPc, hmem]
      exact ⟨hr1.trans h1, hr2.trans h2⟩
  cases flS <;> cases flA <;> simp at hfl
  · exact hbase
  · subst hfl
    obtain ⟨hpc', hsp', _, hg', hmir', hcl', hfm', hfw', hsav'⟩ := hbase
    exact ⟨hpc', hsp', rfl, hg', hmir', hcl', hfm', hfw', hsav'⟩

theorem A64FrameRel.setNzcv_advance {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {s : SymState} {a : A64.State}
    (h : A64FrameRel L c spVarId fpVarId initRegs ρ s a)
    (flS : SymFlags) (flA : A64.Nzcv) (hfl : evalSymFlags ρ flS = flA) :
    A64FrameRel L c spVarId fpVarId initRegs ρ ({ s with flags := flS }).advance
      (A64.advance (a.setNzcv flA)) := by
  obtain ⟨hpc, hsp, _, hg, hmir, hcl, hfm, hfw, hsav⟩ := h
  exact ⟨by change a.pc + 4#64 = s.pc + 4#64; rw [hpc], hsp, hfl.symm, hg, hmir, hcl, hfm, hfw, hsav⟩

theorem A64FrameRel.advance_only {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {s : SymState} {a : A64.State}
    (h : A64FrameRel L c spVarId fpVarId initRegs ρ s a) :
    A64FrameRel L c spVarId fpVarId initRegs ρ s.advance (A64.advance a) := by
  obtain ⟨hpc, hsp, hnz, hg, hmir, hcl, hfm, hfw, hsav⟩ := h
  exact ⟨by change a.pc + 4#64 = s.pc + 4#64; rw [hpc], hsp, hnz, hg, hmir, hcl, hfm, hfw, hsav⟩

theorem A64FrameRel.setPc_step {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {s : SymState} {a : A64.State}
    (h : A64FrameRel L c spVarId fpVarId initRegs ρ s a) (tgt : BitVec 64) :
    A64FrameRel L c spVarId fpVarId initRegs ρ
      { s with pc := tgt, steps := s.steps + 1 } (a.setPc tgt) := by
  obtain ⟨_, hsp, hnz, hg, hmir, hcl, hfm, hfw, hsav⟩ := h
  exact ⟨rfl, hsp, hnz, hg, hmir, hcl, hfm, hfw, hsav⟩

theorem evalAddSub_eq_sym (ρ : SymEnv) (op : A64.AddSubOp) (wd : A64.Width) (a b : SymExpr) :
    let (resS, flS) := evalAddSubSym op wd a b
    let (resA, flA) := A64.evalAddSub op wd (evalSymExpr ρ a) (evalSymExpr ρ b)
    resA = evalSymExpr ρ resS ∧ flS.map (evalSymFlags ρ) = flA := by
  have hadd_w : (BitVec.ofNat 32 (((evalSymExpr ρ a).setWidth 32).toNat + ((evalSymExpr ρ b).setWidth 32).toNat + 0)).setWidth 64 =
      evalSymExpr ρ (.bin .add .w a b) := by
    simp only [evalSymExpr, evalSymBin, A64.State.maskWidth]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]
  have hadd_x : BitVec.ofNat 64 ((evalSymExpr ρ a).toNat + (evalSymExpr ρ b).toNat + 0) =
      evalSymExpr ρ (.bin .add .x a b) := by
    simp only [evalSymExpr, evalSymBin, A64.State.maskWidth]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, BitVec.toNat_add]
  have hsub_w : (BitVec.ofNat 32 (((evalSymExpr ρ a).setWidth 32).toNat + ((~~~evalSymExpr ρ b).setWidth 32).toNat + 1)).setWidth 64 =
      evalSymExpr ρ (.bin .sub .w a b) := by
    simp only [evalSymExpr, evalSymBin, A64.State.maskWidth]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_not]
    have := (evalSymExpr ρ a).isLt; have := (evalSymExpr ρ b).isLt
    omega
  have hsub_x : BitVec.ofNat 64 ((evalSymExpr ρ a).toNat + (~~~evalSymExpr ρ b).toNat + 1) =
      evalSymExpr ρ (.bin .sub .x a b) := by
    simp only [evalSymExpr, evalSymBin, A64.State.maskWidth]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_not]
    have := (evalSymExpr ρ a).isLt; have := (evalSymExpr ρ b).isLt
    omega
  cases op <;> cases wd
  · exact ⟨by simpa [A64.addWithCarry] using hadd_w, rfl⟩
  · exact ⟨by simpa [A64.addWithCarry] using hadd_x, rfl⟩
  · exact ⟨by simpa [A64.addWithCarry] using hadd_w, congrArg some (by simpa [A64.addWithCarry] using (eval_add_flags_w ρ a b).symm)⟩
  · exact ⟨by simpa [A64.addWithCarry] using hadd_x, congrArg some (by simpa [A64.addWithCarry] using (eval_add_flags_x ρ a b).symm)⟩
  · exact ⟨by simpa [A64.addWithCarry] using hsub_w, rfl⟩
  · exact ⟨by simpa [A64.addWithCarry] using hsub_x, rfl⟩
  · exact ⟨by simpa [A64.addWithCarry] using hsub_w, congrArg some (by simpa [A64.addWithCarry] using (eval_sub_flags_w ρ a b).symm)⟩
  · exact ⟨by simpa [A64.addWithCarry] using hsub_x, congrArg some (by simpa [A64.addWithCarry] using (eval_sub_flags_x ρ a b).symm)⟩

theorem symStepA64_pure_next_sound {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {ss s' : SymState} {a : A64.State}
    {w : BitVec 32} {instr : A64.Instr}
    (hnonmem : match instr with
      | .ldr _ _ _ | .ldrs _ _ _ _ | .str _ _ _ | .ldp _ _ _ _ | .stp _ _ _ _ => False
      | _ => True)
    (hrel : A64FrameRel L c spVarId fpVarId initRegs ρ ss a)
    (hstep : symStepA64 L.frameMode spVarId fpVarId initRegs ss w instr = .ok (.next s')) :
    ∃ a' : A64.State,
      A64.execInstr a w instr = .next a' ∧
      A64FrameRel L c spVarId fpVarId initRegs ρ s' a' := by
  unfold symStepA64 at hstep
  by_cases hleaf : (!isLeafA64Instr instr) = true
  · rw [ite_eq_left hleaf] at hstep; cases hstep
  rw [ite_eq_right hleaf] at hstep
  cases instr with
  | ldr _ _ _ | ldrs _ _ _ _ | str _ _ _ | ldp _ _ _ _ | stp _ _ _ _ => exact hnonmem.elim
  | hint hk =>
    cases hk with
    | nop =>
      simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
      subst hstep
      exact ⟨A64.advance a, rfl, hrel.advance_only⟩
    | _ => simp [isLeafA64Instr] at hleaf
  | movWide op wd rd imm16 hw =>
    simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
    subst hstep
    refine ⟨_, rfl, hrel.writeGpr_advance rd wd _ _ ?_⟩
    cases op with
    | movz => rfl
    | movn => rfl
    | movk =>
      rw [eval_simpConst]
      cases wd <;> simp [evalSymExpr, evalSymBin, hrel.readGpr rd _, A64.State.maskWidth]
  | addSubImm op wd rd rn imm12 sh =>
    simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
    subst hstep
    let be : SymExpr := .const (if sh then imm12.setWidth 64 <<< 12 else imm12.setWidth 64)
    have hfl_add_w := eval_add_flags_w ρ (ss.readGprSp rn .w) be
    have hfl_add_x := eval_add_flags_x ρ (ss.readGprSp rn .x) be
    have hfl_sub_w := eval_sub_flags_w ρ (ss.readGprSp rn .w) be
    have hfl_sub_x := eval_sub_flags_x ρ (ss.readGprSp rn .x) be
    have hadd_w_res : (BitVec.ofNat 32 (((evalSymExpr ρ (ss.readGprSp rn .w)).setWidth 32).toNat + ((evalSymExpr ρ be).setWidth 32).toNat + 0)).setWidth 64 =
        evalSymExpr ρ (.bin .add .w (ss.readGprSp rn .w) be) := by
      apply BitVec.eq_of_toNat_eq; simp [evalSymExpr, evalSymBin, A64.State.maskWidth, BitVec.toNat_ofNat, BitVec.toNat_add]
    have hadd_x_res : BitVec.ofNat 64 ((evalSymExpr ρ (ss.readGprSp rn .x)).toNat + (evalSymExpr ρ be).toNat + 0) =
        evalSymExpr ρ (.bin .add .x (ss.readGprSp rn .x) be) := by
      apply BitVec.eq_of_toNat_eq; simp [evalSymExpr, evalSymBin, A64.State.maskWidth, BitVec.toNat_ofNat, BitVec.toNat_add]
    have hsub_w_res : (BitVec.ofNat 32 (((evalSymExpr ρ (ss.readGprSp rn .w)).setWidth 32).toNat + ((~~~evalSymExpr ρ be).setWidth 32).toNat + 1)).setWidth 64 =
        evalSymExpr ρ (.bin .sub .w (ss.readGprSp rn .w) be) := by
      apply BitVec.eq_of_toNat_eq
      simp only [evalSymExpr, evalSymBin, A64.State.maskWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_not]
      have := (evalSymExpr ρ (ss.readGprSp rn .w)).isLt; have := (evalSymExpr ρ be).isLt; omega
    have hsub_x_res : BitVec.ofNat 64 ((evalSymExpr ρ (ss.readGprSp rn .x)).toNat + (~~~evalSymExpr ρ be).toNat + 1) =
        evalSymExpr ρ (.bin .sub .x (ss.readGprSp rn .x) be) := by
      apply BitVec.eq_of_toNat_eq
      simp only [evalSymExpr, evalSymBin, A64.State.maskWidth, BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_not]
      have := (evalSymExpr ρ (ss.readGprSp rn .x)).isLt; have := (evalSymExpr ρ be).isLt; omega
    cases op <;> cases wd
    · refine ⟨_, ?_, hrel.writeGprSp_flags_advance rd .w _ _ (eval_simpConst ρ _).symm none none rfl⟩
      simp only [A64.execInstr, A64.AddSubOp.setsFlags, A64.evalAddSub, A64.addWithCarry, Bool.false_eq_true, ite_false, hrel.readGprSp rn .w]
      exact congrArg (fun v => A64.StepOut.next (A64.advance (a.writeGprSp rd .w v))) hadd_w_res
    · refine ⟨_, ?_, hrel.writeGprSp_flags_advance rd .x _ _ (eval_simpConst ρ _).symm none none rfl⟩
      simp only [A64.execInstr, A64.AddSubOp.setsFlags, A64.evalAddSub, A64.addWithCarry, Bool.false_eq_true, ite_false, hrel.readGprSp rn .x]
      exact congrArg (fun v => A64.StepOut.next (A64.advance (a.writeGprSp rd .x v))) hadd_x_res
    · refine ⟨_, ?_, hrel.writeGpr_flags_advance rd .w _ _ (eval_simpConst ρ _).symm (some _) (some _) (congrArg some hfl_add_w.symm)⟩
      simp only [A64.execInstr, A64.AddSubOp.setsFlags, A64.evalAddSub, A64.addWithCarry, ite_true, hrel.readGprSp rn .w]
      rw [show (if sh = true then imm12.setWidth 64 <<< 12 else imm12.setWidth 64) = evalSymExpr ρ be from rfl]
      apply congrArg A64.StepOut.next; apply congrArg A64.advance
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero, Int.ofNat_zero, Int.add_zero]
      rw [show (BitVec.ofNat 32 (((evalSymExpr ρ (ss.readGprSp rn .w)).setWidth 32).toNat + ((evalSymExpr ρ be).setWidth 32).toNat)).setWidth 64 =
          evalSymExpr ρ (.bin .add .w (ss.readGprSp rn .w) be) by simpa using hadd_w_res]
      exact congrArg (A64.State.setNzcv _) (by simp)
    · refine ⟨_, ?_, hrel.writeGpr_flags_advance rd .x _ _ (eval_simpConst ρ _).symm (some _) (some _) (congrArg some hfl_add_x.symm)⟩
      simp only [A64.execInstr, A64.AddSubOp.setsFlags, A64.evalAddSub, A64.addWithCarry, ite_true, hrel.readGprSp rn .x]
      rw [show (if sh = true then imm12.setWidth 64 <<< 12 else imm12.setWidth 64) = evalSymExpr ρ be from rfl]
      apply congrArg A64.StepOut.next; apply congrArg A64.advance
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero, Int.ofNat_zero, Int.add_zero]
      rw [show BitVec.ofNat 64 ((evalSymExpr ρ (ss.readGprSp rn .x)).toNat + (evalSymExpr ρ be).toNat) =
          evalSymExpr ρ (.bin .add .x (ss.readGprSp rn .x) be) by simpa using hadd_x_res]
      exact congrArg (A64.State.setNzcv _) (by simp)
    · refine ⟨_, ?_, hrel.writeGprSp_flags_advance rd .w _ _ (eval_simpConst ρ _).symm none none rfl⟩
      simp only [A64.execInstr, A64.AddSubOp.setsFlags, A64.evalAddSub, A64.addWithCarry, Bool.false_eq_true, ite_false, hrel.readGprSp rn .w]
      exact congrArg (fun v => A64.StepOut.next (A64.advance (a.writeGprSp rd .w v))) hsub_w_res
    · refine ⟨_, ?_, hrel.writeGprSp_flags_advance rd .x _ _ (eval_simpConst ρ _).symm none none rfl⟩
      simp only [A64.execInstr, A64.AddSubOp.setsFlags, A64.evalAddSub, A64.addWithCarry, Bool.false_eq_true, ite_false, hrel.readGprSp rn .x]
      exact congrArg (fun v => A64.StepOut.next (A64.advance (a.writeGprSp rd .x v))) hsub_x_res
    · refine ⟨_, ?_, hrel.writeGpr_flags_advance rd .w _ _ (eval_simpConst ρ _).symm (some _) (some _) (congrArg some hfl_sub_w.symm)⟩
      simp only [A64.execInstr, A64.AddSubOp.setsFlags, A64.evalAddSub, A64.addWithCarry, ite_true, hrel.readGprSp rn .w]
      rw [show (if sh = true then imm12.setWidth 64 <<< 12 else imm12.setWidth 64) = evalSymExpr ρ be from rfl]
      congr 2; congr 1
      · exact congrArg (a.writeGpr rd .w) hsub_w_res
    · refine ⟨_, ?_, hrel.writeGpr_flags_advance rd .x _ _ (eval_simpConst ρ _).symm (some _) (some _) (congrArg some hfl_sub_x.symm)⟩
      simp only [A64.execInstr, A64.AddSubOp.setsFlags, A64.evalAddSub, A64.addWithCarry, ite_true, hrel.readGprSp rn .x]
      rw [show (if sh = true then imm12.setWidth 64 <<< 12 else imm12.setWidth 64) = evalSymExpr ρ be from rfl]
      congr 2; congr 1
      · exact congrArg (a.writeGpr rd .x) hsub_x_res
  | addSubReg op wd rd rn rm shift imm6 =>
    simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
    subst hstep
    let be := a64ShiftExpr wd shift (ss.readGpr rm wd) imm6.toNat
    have hsh : A64.applyShift wd shift (evalSymExpr ρ (ss.readGpr rm wd)) imm6.toNat = evalSymExpr ρ be := by
      have hs := eval_a64ShiftExpr ρ wd shift (ss.readGpr rm wd) imm6.toNat
      rw [hs]; cases wd <;> cases shift <;> rfl
    have ⟨hres, hfl⟩ := evalAddSub_eq_sym ρ op wd (ss.readGpr rn wd) be
    have heqA : A64.evalAddSub op wd (a.readGpr rn wd) (A64.applyShift wd shift (a.readGpr rm wd) imm6.toNat) =
        (evalSymExpr ρ (evalAddSubSym op wd (ss.readGpr rn wd) be).1,
         (evalAddSubSym op wd (ss.readGpr rn wd) be).2.map (evalSymFlags ρ)) := by
      rw [hrel.readGpr rn wd, hrel.readGpr rm wd, hsh]
      exact Prod.ext hres hfl.symm
    cases op <;> cases wd <;> dsimp only [evalAddSubSym, Option.map] at heqA ⊢
    all_goals first
      | refine ⟨_, ?_, hrel.writeGpr_flags_advance rd _ _ _ (eval_simpConst ρ _).symm none none rfl⟩
      | refine ⟨_, ?_, hrel.writeGpr_flags_advance rd _ _ _ (eval_simpConst ρ _).symm (some _) (some _) rfl⟩
    all_goals (simp only [A64.execInstr]; rw [heqA])
  | addSubExt op wd rd rn rm ext imm3 =>
    simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
    subst hstep
    let be := a64ExtExpr (ss.readGpr rm wd) ext imm3.toNat
    have hext := eval_a64ExtExpr ρ (ss.readGpr rm wd) ext imm3.toNat
    have hAE : A64.applyExtend (evalSymExpr ρ (ss.readGpr rm wd)) ext imm3.toNat = evalSymExpr ρ be := by
      have himm : imm3.toNat % 64 = imm3.toNat := Nat.mod_eq_of_lt (by have := imm3.isLt; omega)
      rw [hext, himm]; cases ext <;> rfl
    have ⟨hres, hfl⟩ := evalAddSub_eq_sym ρ op wd (ss.readGprSp rn wd) be
    have heqA : A64.evalAddSub op wd (a.readGprSp rn wd) (A64.applyExtend (a.readGpr rm wd) ext imm3.toNat) =
        (evalSymExpr ρ (evalAddSubSym op wd (ss.readGprSp rn wd) be).1,
         (evalAddSubSym op wd (ss.readGprSp rn wd) be).2.map (evalSymFlags ρ)) := by
      rw [hrel.readGprSp rn wd, hrel.readGpr rm wd, hAE]
      exact Prod.ext hres hfl.symm
    cases op <;> cases wd <;>
      dsimp only [evalAddSubSym, Option.map, A64.AddSubOp.setsFlags] at heqA ⊢ <;>
      simp only [Bool.false_eq_true, ite_false, ite_true]
    · refine ⟨_, ?_, hrel.writeGprSp_flags_advance rd .w _ _ (eval_simpConst ρ _).symm none none rfl⟩
      simp only [A64.execInstr, A64.AddSubOp.setsFlags, Bool.false_eq_true, ite_false]; rw [heqA]
    · refine ⟨_, ?_, hrel.writeGprSp_flags_advance rd .x _ _ (eval_simpConst ρ _).symm none none rfl⟩
      simp only [A64.execInstr, A64.AddSubOp.setsFlags, Bool.false_eq_true, ite_false]; rw [heqA]
    · refine ⟨_, ?_, hrel.writeGpr_flags_advance rd .w _ _ (eval_simpConst ρ _).symm (some _) (some _) rfl⟩
      simp only [A64.execInstr, A64.AddSubOp.setsFlags, ite_true]; rw [heqA]
    · refine ⟨_, ?_, hrel.writeGpr_flags_advance rd .x _ _ (eval_simpConst ρ _).symm (some _) (some _) rfl⟩
      simp only [A64.execInstr, A64.AddSubOp.setsFlags, ite_true]; rw [heqA]
    · refine ⟨_, ?_, hrel.writeGprSp_flags_advance rd .w _ _ (eval_simpConst ρ _).symm none none rfl⟩
      simp only [A64.execInstr, A64.AddSubOp.setsFlags, Bool.false_eq_true, ite_false]; rw [heqA]
    · refine ⟨_, ?_, hrel.writeGprSp_flags_advance rd .x _ _ (eval_simpConst ρ _).symm none none rfl⟩
      simp only [A64.execInstr, A64.AddSubOp.setsFlags, Bool.false_eq_true, ite_false]; rw [heqA]
    · refine ⟨_, ?_, hrel.writeGpr_flags_advance rd .w _ _ (eval_simpConst ρ _).symm (some _) (some _) rfl⟩
      simp only [A64.execInstr, A64.AddSubOp.setsFlags, ite_true]; rw [heqA]
    · refine ⟨_, ?_, hrel.writeGpr_flags_advance rd .x _ _ (eval_simpConst ρ _).symm (some _) (some _) rfl⟩
      simp only [A64.execInstr, A64.AddSubOp.setsFlags, ite_true]; rw [heqA]
  | logicImm op wd rd rn n immr imms =>
    dsimp only at hstep
    cases hdm : A64.decodeBitMasks n imms immr true wd with
    | none => rw [hdm] at hstep; cases hstep
    | some p =>
      rw [hdm] at hstep
      simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
      subst hstep
      have hval := eval_evalLogicSym_val ρ op wd (ss.readGpr rn wd) (.const p.1)
      have hfl := eval_evalLogicSym_flags ρ op wd (ss.readGpr rn wd) (.const p.1)
      have heqA : A64.evalLogic op wd (a.readGpr rn wd) p.1 =
          (evalSymExpr ρ (evalLogicSym op wd (ss.readGpr rn wd) (.const p.1)).1,
           (evalLogicSym op wd (ss.readGpr rn wd) (.const p.1)).2.map (evalSymFlags ρ)) := by
        rw [hrel.readGpr rn wd]
        apply Prod.ext
        · cases op <;> exact hval.symm
        · cases op <;> exact hfl.symm
      cases op <;>
        dsimp only [evalLogicSym, Option.map, A64.LogicOp.setsFlags] at heqA ⊢ <;>
        simp only [Bool.false_eq_true, ite_false, ite_true]
      · refine ⟨_, ?_, hrel.writeGprSp_flags_advance rd wd _ _ (eval_simpConst ρ _).symm none none rfl⟩
        simp only [A64.execInstr, hdm, A64.LogicOp.setsFlags, Bool.false_eq_true, ite_false]; rw [heqA]; simp
      · refine ⟨_, ?_, hrel.writeGprSp_flags_advance rd wd _ _ (eval_simpConst ρ _).symm none none rfl⟩
        simp only [A64.execInstr, hdm, A64.LogicOp.setsFlags, Bool.false_eq_true, ite_false]; rw [heqA]; simp
      · refine ⟨_, ?_, hrel.writeGprSp_flags_advance rd wd _ _ (eval_simpConst ρ _).symm none none rfl⟩
        simp only [A64.execInstr, hdm, A64.LogicOp.setsFlags, Bool.false_eq_true, ite_false]; rw [heqA]; simp
      · refine ⟨_, ?_, hrel.writeGpr_flags_advance rd wd _ _ (eval_simpConst ρ _).symm (some _) (some _) rfl⟩
        simp only [A64.execInstr, hdm, A64.LogicOp.setsFlags, ite_true]; rw [heqA]; simp
      · refine ⟨_, ?_, hrel.writeGprSp_flags_advance rd wd _ _ (eval_simpConst ρ _).symm none none rfl⟩
        simp only [A64.execInstr, hdm, A64.LogicOp.setsFlags, Bool.false_eq_true, ite_false]; rw [heqA]; simp
      · refine ⟨_, ?_, hrel.writeGprSp_flags_advance rd wd _ _ (eval_simpConst ρ _).symm none none rfl⟩
        simp only [A64.execInstr, hdm, A64.LogicOp.setsFlags, Bool.false_eq_true, ite_false]; rw [heqA]; simp
      · refine ⟨_, ?_, hrel.writeGprSp_flags_advance rd wd _ _ (eval_simpConst ρ _).symm none none rfl⟩
        simp only [A64.execInstr, hdm, A64.LogicOp.setsFlags, Bool.false_eq_true, ite_false]; rw [heqA]; simp
      · refine ⟨_, ?_, hrel.writeGpr_flags_advance rd wd _ _ (eval_simpConst ρ _).symm (some _) (some _) rfl⟩
        simp only [A64.execInstr, hdm, A64.LogicOp.setsFlags, ite_true]; rw [heqA]; simp
  | logicReg op wd rd rn rm shift imm6 =>
    simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
    subst hstep
    let be := a64ShiftExpr wd shift (ss.readGpr rm wd) imm6.toNat
    have hs := eval_a64ShiftExpr ρ wd shift (ss.readGpr rm wd) imm6.toNat
    have hval := eval_evalLogicSym_val ρ op wd (ss.readGpr rn wd) be
    have hfl := eval_evalLogicSym_flags ρ op wd (ss.readGpr rn wd) be
    have hsh : A64.applyShift wd shift (evalSymExpr ρ (ss.readGpr rm wd)) imm6.toNat = evalSymExpr ρ be := by
      cases wd <;> cases shift <;> exact hs.symm
    have heqA : A64.evalLogic op wd (a.readGpr rn wd) (A64.applyShift wd shift (a.readGpr rm wd) imm6.toNat) =
        (evalSymExpr ρ (evalLogicSym op wd (ss.readGpr rn wd) be).1,
         (evalLogicSym op wd (ss.readGpr rn wd) be).2.map (evalSymFlags ρ)) := by
      rw [hrel.readGpr rn wd, hrel.readGpr rm wd, hsh]
      apply Prod.ext
      · cases op <;> exact hval.symm
      · cases op <;> exact hfl.symm
    cases op <;>
      dsimp only [evalLogicSym, Option.map, A64.LogicOp.setsFlags] at heqA ⊢ <;>
      simp only [Bool.false_eq_true, ite_false, ite_true]
    · refine ⟨_, ?_, hrel.writeGpr_flags_advance rd wd _ _ (eval_simpConst ρ _).symm none none rfl⟩
      simp only [A64.execInstr]; rw [heqA]; simp [be]
    · refine ⟨_, ?_, hrel.writeGpr_flags_advance rd wd _ _ (eval_simpConst ρ _).symm none none rfl⟩
      simp only [A64.execInstr]; rw [heqA]; simp [be]
    · refine ⟨_, ?_, hrel.writeGpr_flags_advance rd wd _ _ (eval_simpConst ρ _).symm none none rfl⟩
      simp only [A64.execInstr]; rw [heqA]; simp [be]
    · refine ⟨_, ?_, hrel.writeGpr_flags_advance rd wd _ _ (eval_simpConst ρ _).symm (some _) (some _) rfl⟩
      simp only [A64.execInstr]; rw [heqA]; simp [be]
    · refine ⟨_, ?_, hrel.writeGpr_flags_advance rd wd _ _ (eval_simpConst ρ _).symm none none rfl⟩
      simp only [A64.execInstr]; rw [heqA]; simp [be]
    · refine ⟨_, ?_, hrel.writeGpr_flags_advance rd wd _ _ (eval_simpConst ρ _).symm none none rfl⟩
      simp only [A64.execInstr]; rw [heqA]; simp [be]
    · refine ⟨_, ?_, hrel.writeGpr_flags_advance rd wd _ _ (eval_simpConst ρ _).symm none none rfl⟩
      simp only [A64.execInstr]; rw [heqA]; simp [be]
    · refine ⟨_, ?_, hrel.writeGpr_flags_advance rd wd _ _ (eval_simpConst ρ _).symm (some _) (some _) rfl⟩
      simp only [A64.execInstr]; rw [heqA]; simp [be]
  | bitfield op wd rd rn n immr imms =>
    dsimp only at hstep
    by_cases hwbad : (wd == .w && (immr.getLsbD 5 || imms.getLsbD 5)) = true
    · rw [ite_eq_left hwbad] at hstep; cases hstep
    rw [ite_eq_right hwbad] at hstep
    cases hdm : A64.decodeBitMasks n imms immr false wd with
    | none => rw [hdm] at hstep; cases hstep
    | some p =>
      rw [hdm] at hstep
      simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
      subst hstep
      simp only [A64.execInstr, hwbad, Bool.false_eq_true, ite_false, hdm]
      refine ⟨_, rfl, hrel.writeGpr_advance rd wd _ _ ?_⟩
      · rw [hrel.readGpr rn wd]
        have hror_eq : A64.applyShift wd .ror (evalSymExpr ρ (ss.readGpr rn wd)) immr.toNat =
            evalSymExpr ρ (a64ShiftExpr wd .ror (ss.readGpr rn wd) immr.toNat) := by
          rw [eval_a64ShiftExpr]; cases wd <;> rfl
        have hror_bv : ∀ (k : Nat), k = immr.toNat → k < wd.bits →
            A64.applyShift wd .ror (evalSymExpr ρ (ss.readGpr rn wd)) immr.toNat =
              evalSymBin .ror wd (evalSymExpr ρ (ss.readGpr rn wd)) (BitVec.ofNat 64 k) := by
          intro k hk hlt
          subst hk
          cases wd with
          | w =>
            change immr.toNat < 32 at hlt
            unfold A64.applyShift evalSymBin
            dsimp only
            have h1 : (A64.State.maskWidth .w (BitVec.ofNat 64 immr.toNat)).toNat % 32 = immr.toNat := by
              simp [A64.State.maskWidth, BitVec.toNat_setWidth]; omega
            rw [h1, Nat.mod_eq_of_lt hlt]
            have hw32 : BitVec.setWidth 32 (A64.State.maskWidth .w (evalSymExpr ρ (ss.readGpr rn .w))) =
                BitVec.setWidth 32 (evalSymExpr ρ (ss.readGpr rn .w)) := by
              apply BitVec.eq_of_getLsbD_eq; intro i hi
              simp [A64.State.maskWidth, hi]
            simp only [hw32]
          | x =>
            change immr.toNat < 64 at hlt
            unfold A64.applyShift evalSymBin
            dsimp only [A64.State.maskWidth]
            have h1 : (BitVec.ofNat 64 immr.toNat).toNat % 64 = immr.toNat := by
              rw [BitVec.toNat_ofNat]; omega
            rw [h1, Nat.mod_eq_of_lt hlt]
        have his_w : wd = .w → imms.toNat < 32 := by
          intro hw; subst hw
          have hnb : imms.getLsbD 5 = false := by
            cases h5 : imms.getLsbD 5 <;> simp_all
          have hlt64 := imms.isLt
          have htb : imms.toNat.testBit 5 = false := hnb
          have : ¬(32 ≤ imms.toNat) := by
            intro hge
            have hdiv : imms.toNat / 32 = 1 := by omega
            have : imms.toNat.testBit 5 = true := by
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow, show (2 ^ 5 : Nat) = 32 from rfl, hdiv]; rfl
            rw [this] at htb; cases htb
          omega
        have hir_w : wd = .w → immr.toNat < 32 := by
          intro hw; subst hw
          have hnb : immr.getLsbD 5 = false := by
            cases h5 : immr.getLsbD 5 <;> simp_all
          have hlt64 := immr.isLt
          have htb : immr.toNat.testBit 5 = false := hnb
          have : ¬(32 ≤ immr.toNat) := by
            intro hge
            have hdiv : immr.toNat / 32 = 1 := by omega
            have : immr.toNat.testBit 5 = true := by
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow, show (2 ^ 5 : Nat) = 32 from rfl, hdiv]; rfl
            rw [this] at htb; cases htb
          omega
        have hror0 : A64.applyShift wd .ror (evalSymExpr ρ (ss.readGpr rn wd)) 0 =
            A64.State.maskWidth wd (evalSymExpr ρ (ss.readGpr rn wd)) := by
          cases wd with
          | w =>
            unfold A64.applyShift; dsimp only; simp [A64.State.maskWidth]
          | x =>
            unfold A64.applyShift; simp [A64.State.maskWidth]
        have hmw_mask : ∀ (v m : BitVec 64),
            A64.State.maskWidth wd v &&& A64.State.maskWidth wd m = v &&& A64.State.maskWidth wd m := by
          intro v m
          cases wd with
          | x => rfl
          | w =>
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            by_cases hlt : i < 32 <;> simp [A64.State.maskWidth, BitVec.getLsbD_setWidth, hlt, hi]
        have hbf_case : ∀ {lhs : BitVec 64} (c : Bool) (e1 e2 : SymExpr),
            (c = true → lhs = evalSymExpr ρ e1) →
            (c = false → lhs = evalSymExpr ρ e2) →
            lhs = evalSymExpr ρ (if c then e1 else e2) := by
          intro lhs c e1 e2 ht hf
          cases c
          · exact hf rfl
          · exact ht rfl
        apply hbf_case
        · intro hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨⟨rfl, hir0⟩, hwm⟩, htm⟩ := hc
          rw [hir0, hwm, htm, hror0, eval_simpConst, hmw_mask]
          exact eval_bitfield_zext_eq wd (evalSymExpr ρ (ss.readGpr rn wd)) imms.toNat his_w
        · intro _
          apply hbf_case
          · intro hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨⟨⟨rfl, hir0⟩, hwm⟩, htm⟩ := hc
            rw [hir0, hwm, htm, hror0, eval_simpConst, hmw_mask]
            exact eval_bitfield_sext_eq wd (evalSymExpr ρ (ss.readGpr rn wd)) imms.toNat his_w
              (fun _ => imms.isLt)
          · intro _
            apply hbf_case
            · intro hc
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
              obtain ⟨⟨⟨⟨rfl, _⟩, hwm⟩, htm⟩, hlt⟩ := hc
              rw [hwm, htm, hror_bv immr.toNat rfl hlt, eval_simpConst]
              have hlsr_eq := eval_bitfield_lsr_eq wd (evalSymExpr ρ (ss.readGpr rn wd)) immr.toNat hlt
              rw [show ∀ (r m fm : BitVec 64),
                  ((0#64 &&& ~~~fm) ||| (r &&& fm)) &&& m = ((0#64 &&& ~~~m) ||| (r &&& m)) &&& fm by
                intro r m fm
                apply BitVec.eq_of_getLsbD_eq; intro i hi
                simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.false_and, Bool.false_or]
                cases r.getLsbD i <;> cases m.getLsbD i <;> cases fm.getLsbD i <;> rfl]
              exact hlsr_eq
            · intro _
              apply hbf_case
              · intro hc
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                obtain ⟨⟨⟨⟨rfl, _⟩, hwm⟩, htm⟩, hlt⟩ := hc
                rw [hwm, htm, hror_bv immr.toNat rfl hlt, eval_simpConst]
                have := eval_bitfield_asr_eq wd (evalSymExpr ρ (ss.readGpr rn wd)) immr.toNat hlt
                have his_eq : imms.toNat = wd.bits - 1 := by omega
                rw [his_eq]
                rw [show ∀ (r m fm : BitVec 64), m &&& fm = m →
                    ((0#64 &&& ~~~fm) ||| (r &&& fm)) &&& m = ((0#64 &&& ~~~m) ||| (r &&& m)) &&& m by
                  intro r m fm hmf
                  apply BitVec.eq_of_getLsbD_eq; intro i hi
                  have hm := congrArg (·.getLsbD i) hmf
                  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero,
                    Bool.false_and, Bool.false_or] at hm ⊢
                  cases hr : r.getLsbD i <;> cases h1 : m.getLsbD i <;> cases h2 : fm.getLsbD i <;> simp_all]
                · exact this
                · apply BitVec.eq_of_getLsbD_eq; intro i hi
                  cases wd with
                  | x =>
                    simp only [A64.State.maskWidth, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
                      hi, decide_true, Bool.not_false, Bool.and_true]
                  | w =>
                    by_cases h32 : i < 32
                    · simp only [A64.State.maskWidth, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
                        BitVec.getLsbD_not, BitVec.getLsbD_zero, h32, hi, decide_true, Bool.true_and,
                        Bool.not_false, Bool.and_true]
                    · simp only [A64.State.maskWidth, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
                        h32, decide_false, Bool.false_and, Bool.and_false]
              · intro _
                apply hbf_case
                · intro hc
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                  obtain ⟨⟨⟨⟨⟨rfl, _⟩, hwm⟩, htm⟩, hpos⟩, hlt⟩ := hc
                  rw [hwm, htm, hror_bv immr.toNat rfl hlt, eval_simpConst]
                  exact eval_bitfield_lsl_eq wd (evalSymExpr ρ (ss.readGpr rn wd)) immr.toNat hpos hlt
                · intro _
                  cases op <;> cases wd <;>
                    simp [eval_simpConst, evalSymExpr, evalSymBin, evalSymCond, hrel.readGpr rd _,
                      hror_eq, A64.State.maskWidth]
                  rfl
  | extr wd rd rn rm _ imms =>
    simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
    subst hstep
    refine ⟨_, rfl, hrel.writeGpr_advance rd wd _ _ ?_⟩
    rw [eval_simpConst]
    simp only [evalSymExpr, evalSymExtr, A64.evalExtr, hrel.readGpr rn wd, hrel.readGpr rm wd]
    cases wd <;> rfl
  | shiftReg op wd rd rn rm =>
    simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
    subst hstep
    refine ⟨_, rfl, hrel.writeGpr_advance rd wd _ _ ?_⟩
    rw [eval_simpConst]
    cases op <;> cases wd <;>
      simp [A64.applyShift, evalSymExpr, evalSymBin, A64.State.maskWidth,
        hrel.readGpr rn _, hrel.readGpr rm _]
  | madd wd rd rn rm ra =>
    simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
    subst hstep
    refine ⟨_, rfl, hrel.writeGpr_advance rd wd _ _ ?_⟩
    rw [eval_simpConst]
    cases wd
    · simp only [evalSymExpr, evalSymBin, A64.State.maskWidth, hrel.readGpr rn .w, hrel.readGpr rm .w, hrel.readGpr ra .w]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_mul]
    · simp [evalSymExpr, evalSymBin, A64.State.maskWidth, hrel.readGpr rn .x, hrel.readGpr rm .x, hrel.readGpr ra .x]
  | msub wd rd rn rm ra =>
    simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
    subst hstep
    refine ⟨_, rfl, hrel.writeGpr_advance rd wd _ _ ?_⟩
    rw [eval_simpConst]
    cases wd
    · simp only [evalSymExpr, evalSymBin, A64.State.maskWidth, hrel.readGpr rn .w, hrel.readGpr rm .w, hrel.readGpr ra .w]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_mul]
      omega
    · simp [evalSymExpr, evalSymBin, A64.State.maskWidth, hrel.readGpr rn .x, hrel.readGpr rm .x, hrel.readGpr ra .x]
  | smaddl rd rn rm ra =>
    simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
    subst hstep
    refine ⟨_, rfl, hrel.writeGpr_advance rd .x _ _ ?_⟩
    rw [eval_simpConst]
    simp [evalSymExpr, evalSymBin, evalSymUn, sextBv, A64.State.maskWidth,
      hrel.readGpr rn .w, hrel.readGpr rm .w, hrel.readGpr ra .x]
  | smsubl rd rn rm ra =>
    simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
    subst hstep
    refine ⟨_, rfl, hrel.writeGpr_advance rd .x _ _ ?_⟩
    rw [eval_simpConst]
    simp [evalSymExpr, evalSymBin, evalSymUn, sextBv, A64.State.maskWidth,
      hrel.readGpr rn .w, hrel.readGpr rm .w, hrel.readGpr ra .x]
  | umaddl rd rn rm ra =>
    simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
    subst hstep
    refine ⟨_, rfl, hrel.writeGpr_advance rd .x _ _ ?_⟩
    rw [eval_simpConst]
    simp [evalSymExpr, evalSymBin, evalSymUn, zextBv, A64.State.maskWidth,
      hrel.readGpr rn .w, hrel.readGpr rm .w, hrel.readGpr ra .x]
  | umsubl rd rn rm ra =>
    simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
    subst hstep
    refine ⟨_, rfl, hrel.writeGpr_advance rd .x _ _ ?_⟩
    rw [eval_simpConst]
    simp [evalSymExpr, evalSymBin, evalSymUn, zextBv, A64.State.maskWidth,
      hrel.readGpr rn .w, hrel.readGpr rm .w, hrel.readGpr ra .x]
  | smulh rd rn rm =>
    simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
    subst hstep
    refine ⟨_, rfl, hrel.writeGpr_advance rd .x _ _ ?_⟩
    rw [eval_simpConst]
    simp [evalSymExpr, evalSymBin, hrel.readGpr rn .x, hrel.readGpr rm .x]
  | umulh rd rn rm =>
    simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
    subst hstep
    refine ⟨_, rfl, hrel.writeGpr_advance rd .x _ _ ?_⟩
    rw [eval_simpConst]
    simp [evalSymExpr, evalSymBin, hrel.readGpr rn .x, hrel.readGpr rm .x]
  | udiv wd rd rn rm =>
    simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
    subst hstep
    refine ⟨_, rfl, hrel.writeGpr_advance rd wd _ _ ?_⟩
    rw [eval_simpConst]
    cases wd <;>
      simp [A64.evalUdiv, evalSymExpr, evalSymBin, A64.State.maskWidth,
        hrel.readGpr rn _, hrel.readGpr rm _]
  | sdiv wd rd rn rm =>
    simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
    subst hstep
    refine ⟨_, rfl, hrel.writeGpr_advance rd wd _ _ ?_⟩
    rw [eval_simpConst]
    cases wd <;>
      simp [A64.evalSdiv, evalSymExpr, evalSymBin, A64.State.maskWidth,
        hrel.readGpr rn _, hrel.readGpr rm _]
  | bitOp op wd rd rn =>
    dsimp only at hstep
    cases hb : evalBitOpSym op wd (ss.readGpr rn wd) with
    | none => rw [hb] at hstep; cases hstep
    | some res =>
      rw [hb] at hstep
      simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
      subst hstep
      cases op <;> cases wd <;> simp [evalBitOpSym] at hb
      all_goals
        subst hb
        refine ⟨_, rfl, hrel.writeGpr_advance rd _ _ _ ?_⟩
        rw [eval_simpConst]
        simp [A64.evalBitOp, A64.byteSwap32, A64.rev16_32, bswap32Bv, rev16Bv32, rbitLoop_eq, clzLoop_eq,
          evalSymExpr, evalSymUn, hrel.readGpr rn _]
  | condSel op wd rd rn rm cond =>
    simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
    subst hstep
    refine ⟨_, rfl, hrel.writeGpr_advance rd wd _ _ ?_⟩
    have hc : A64.Nzcv.condHolds cond a.nzcv = evalSymCond ρ (normCond (simpNot (simpNot (mkCondExpr cond ss.flags)))) := by
      rw [eval_normCond, eval_simpNot, eval_simpNot, Bool.not_not, eval_mkCondExpr, hrel.2.2.1]
    simp only [evalSymExpr, ← hc]
    cases A64.Nzcv.condHolds cond a.nzcv
    · simp only [Bool.false_eq_true, ite_false]
      cases op <;> cases wd
      all_goals
        try simp [eval_simpConst, evalSymExpr, evalSymBin, evalSymUn, A64.State.maskWidth, hrel.readGpr rm _]
        try (apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add])
    · simp only [ite_true, hrel.readGpr rn wd]
  | condCmpReg isSub wd rn rm nzcv cond =>
    simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
    subst hstep
    have hc : evalSymCond ρ (normCond (mkCondExpr cond ss.flags)) = A64.Nzcv.condHolds cond a.nzcv := by
      rw [eval_normCond, eval_mkCondExpr, hrel.2.2.1]
    refine ⟨_, rfl, hrel.setNzcv_advance _ _ ?_⟩
    have htf : evalSymFlags ρ (if isSub then mkSubFlags wd (ss.readGpr rn wd) (ss.readGpr rm wd)
        else mkAddFlags wd (ss.readGpr rn wd) (ss.readGpr rm wd)) =
        (if isSub then (A64.addWithCarry wd (a.readGpr rn wd) (~~~a.readGpr rm wd) true).2
         else (A64.addWithCarry wd (a.readGpr rn wd) (a.readGpr rm wd) false).2) := by
      rw [hrel.readGpr rn wd, hrel.readGpr rm wd]
      cases isSub <;> cases wd
      · simpa [A64.addWithCarry] using (eval_add_flags_w ρ _ _).symm
      · simpa [A64.addWithCarry] using (eval_add_flags_x ρ _ _).symm
      · simpa [A64.addWithCarry] using (eval_sub_flags_w ρ _ _).symm
      · simpa [A64.addWithCarry] using (eval_sub_flags_x ρ _ _).symm
    have hof : evalSymFlags ρ {
      n := if nzcv.getLsbD 3 then .tt else .ff
      z := if nzcv.getLsbD 2 then .tt else .ff
      c := if nzcv.getLsbD 1 then .tt else .ff
      v := if nzcv.getLsbD 0 then .tt else .ff
    } = A64.Nzcv.ofBitVec nzcv := by
      unfold evalSymFlags A64.Nzcv.ofBitVec
      cases nzcv.getLsbD 3 <;> cases nzcv.getLsbD 2 <;> cases nzcv.getLsbD 1 <;> cases nzcv.getLsbD 0 <;> rfl
    simp only [evalSymFlags, eval_simpOr, eval_simpAnd, eval_simpNot, hc]
    cases hb : A64.Nzcv.condHolds cond a.nzcv
    · simp only [Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and]
      exact hof
    · simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
      exact htf
  | condCmpImm isSub wd rn imm5 nzcv cond =>
    simp only [Except.ok.injEq, SymA64Step.next.injEq] at hstep
    subst hstep
    have hc : evalSymCond ρ (normCond (mkCondExpr cond ss.flags)) = A64.Nzcv.condHolds cond a.nzcv := by
      rw [eval_normCond, eval_mkCondExpr, hrel.2.2.1]
    have htf : evalSymFlags ρ (if isSub then mkSubFlags wd (ss.readGpr rn wd) (.const (imm5.setWidth 64))
        else mkAddFlags wd (ss.readGpr rn wd) (.const (imm5.setWidth 64))) =
        (if isSub then (A64.addWithCarry wd (a.readGpr rn wd) (~~~imm5.setWidth 64) true).2
         else (A64.addWithCarry wd (a.readGpr rn wd) (imm5.setWidth 64) false).2) := by
      rw [hrel.readGpr rn wd]
      cases isSub <;> cases wd
      · simp only [Bool.false_eq_true, ite_false, A64.addWithCarry, Nat.add_zero, Int.ofNat_zero, Int.add_zero]
        exact (eval_add_flags_w ρ (ss.readGpr rn .w) (.const (imm5.setWidth 64))).symm
      · simp only [Bool.false_eq_true, ite_false, A64.addWithCarry, Nat.add_zero, Int.ofNat_zero, Int.add_zero]
        exact (eval_add_flags_x ρ (ss.readGpr rn .x) (.const (imm5.setWidth 64))).symm
      · simp only [ite_true, A64.addWithCarry]
        exact (eval_sub_flags_w ρ (ss.readGpr rn .w) (.const (imm5.setWidth 64))).symm
      · simp only [ite_true, A64.addWithCarry]
        exact (eval_sub_flags_x ρ (ss.readGpr rn .x) (.const (imm5.setWidth 64))).symm
    have hof : evalSymFlags ρ {
      n := if nzcv.getLsbD 3 then .tt else .ff
      z := if nzcv.getLsbD 2 then .tt else .ff
      c := if nzcv.getLsbD 1 then .tt else .ff
      v := if nzcv.getLsbD 0 then .tt else .ff
    } = A64.Nzcv.ofBitVec nzcv := by
      unfold evalSymFlags A64.Nzcv.ofBitVec
      cases nzcv.getLsbD 3 <;> cases nzcv.getLsbD 2 <;> cases nzcv.getLsbD 1 <;> cases nzcv.getLsbD 0 <;> rfl
    refine ⟨_, rfl, hrel.setNzcv_advance _ _ ?_⟩
    simp only [evalSymFlags, eval_simpOr, eval_simpAnd, eval_simpNot, hc]
    cases hb : A64.Nzcv.condHolds cond a.nzcv
    · simp only [Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and]
      exact hof
    · simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
      exact htf
  | b _ => simp at hstep
  | bCond _ _ => simp at hstep
  | cbz _ _ _ => simp at hstep
  | cbnz _ _ _ => simp at hstep
  | tbz _ _ _ => simp at hstep
  | tbnz _ _ _ => simp at hstep
  | ret _ =>
    dsimp only at hstep
    split at hstep <;> cases hstep
  | ldrLit _ _ _ => cases hstep
  | ldrswLit _ _ => cases hstep
  | _ => simp [isLeafA64Instr] at hleaf

end A64Leaf