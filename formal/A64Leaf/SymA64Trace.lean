import A64Leaf.SymA64Sound
import A64Leaf.Ones
import A64Leaf.Quad

set_option autoImplicit false

namespace A64Leaf

private theorem memId_writeGpr_eq (s : SymState) (r : A64.Reg) (wd : A64.Width) (v : SymExpr) :
    (s.writeGpr r wd v).memId = s.memId := by
  unfold SymState.writeGpr; split <;> rfl

private theorem symWriteIr_writeGpr_eq (s : SymState) (r : A64.Reg) (wd : A64.Width) (v : SymExpr) :
    SymWriteIr (s.writeGpr r wd v).writes = SymWriteIr s.writes := by
  unfold SymState.writeGpr; split <;> rfl

private theorem symWriteIr_prefix_step {aoWrites w1 w2 : List SymWrite}
    (h1 : ∃ pfx, SymWriteIr aoWrites = pfx ++ SymWriteIr w1)
    (hstep : ∃ mid, SymWriteIr w1 = mid ++ SymWriteIr w2) :
    ∃ pfx, SymWriteIr aoWrites = pfx ++ SymWriteIr w2 := by
  obtain ⟨p1, hp1⟩ := h1
  obtain ⟨p2, hp2⟩ := hstep
  exact ⟨p1 ++ p2, by rw [hp1, hp2, List.append_assoc]⟩

private theorem inBounds_one_of_four {c : Code} {pc : BitVec 64}
    (h : c.inBounds pc 4 = true) : c.inBounds pc 1 = true := by
  unfold Code.inBounds at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨⟨h.1.1, by omega⟩, h.2⟩

private theorem writeGpr_path_eq (s : SymState) (r : A64.Reg) (wd : A64.Width) (v : SymExpr) :
    (s.writeGpr r wd v).path = s.path := by
  unfold SymState.writeGpr; split <;> rfl

private theorem writeGprSp_path_eq (s : SymState) (r : A64.Reg) (wd : A64.Width) (v : SymExpr) :
    (s.writeGprSp r wd v).path = s.path := by
  unfold SymState.writeGprSp; split <;> (dsimp only; split <;> rfl)

private theorem symApplyWb_path_eq (s : SymState) (wb : Option (A64.Reg × SymExpr)) :
    (symApplyWb s wb).path = s.path := by
  cases wb with
  | none => rfl
  | some p => exact writeGprSp_path_eq s p.1 .x p.2

private theorem memId_writeGprSp_eq (s : SymState) (r : A64.Reg) (wd : A64.Width) (v : SymExpr) :
    (s.writeGprSp r wd v).memId = s.memId := by
  unfold SymState.writeGprSp; split <;> (dsimp only; split <;> rfl)

private theorem symWriteIr_writeGprSp_eq (s : SymState) (r : A64.Reg) (wd : A64.Width) (v : SymExpr) :
    SymWriteIr (s.writeGprSp r wd v).writes = SymWriteIr s.writes := by
  unfold SymState.writeGprSp; split <;> (dsimp only; split <;> rfl)

private theorem reads_writeGpr_eq (s : SymState) (r : A64.Reg) (wd : A64.Width) (v : SymExpr) :
    (s.writeGpr r wd v).reads = s.reads := by
  unfold SymState.writeGpr; split <;> rfl

private theorem reads_writeGprSp_eq (s : SymState) (r : A64.Reg) (wd : A64.Width) (v : SymExpr) :
    (s.writeGprSp r wd v).reads = s.reads := by
  unfold SymState.writeGprSp; split <;> (dsimp only; split <;> rfl)

private theorem steps_writeGpr_eq (s : SymState) (r : A64.Reg) (wd : A64.Width) (v : SymExpr) :
    (s.writeGpr r wd v).steps = s.steps := by
  unfold SymState.writeGpr; split <;> rfl

private theorem steps_writeGprSp_eq (s : SymState) (r : A64.Reg) (wd : A64.Width) (v : SymExpr) :
    (s.writeGprSp r wd v).steps = s.steps := by
  unfold SymState.writeGprSp; split <;> (dsimp only; split <;> rfl)

private theorem symStepState_advance (s : SymState) :
    s.advance.path = s.path ∧ SymWriteIr s.advance.writes = SymWriteIr s.writes ∧
    s.advance.memId = s.memId ∧ s.advance.reads = s.reads ∧ s.advance.steps = s.steps + 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem symApplyWb_steps_eq (s : SymState) (wb : Option (A64.Reg × SymExpr)) :
    (symApplyWb s wb).steps = s.steps := by
  cases wb with
  | none => rfl
  | some p => exact steps_writeGprSp_eq s p.1 .x p.2

private def symStepState : SymA64Step → SymState
  | .next x | .jump _ x | .ret x | .branch _ _ _ x => x

theorem symStepA64_path_eq {fm : FrameMode} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ss s' : SymState} {w : BitVec 32} {instr : A64.Instr}
    {st : SymA64Step}
    (hstep : symStepA64 fm spVarId fpVarId initRegs ss w instr = .ok st)
    (hget : st = .next s' ∨ (∃ t, st = .jump t s') ∨ st = .ret s' ∨
      (∃ c t f, st = .branch c t f s')) :
    s'.path = ss.path := by
  have hst_eq : symStepState st = s' := by
    rcases hget with rfl | ⟨_, rfl⟩ | rfl | ⟨_, _, _, rfl⟩ <;> rfl
  unfold symStepA64 at hstep
  by_cases hleaf : (!isLeafA64Instr instr) = true
  · rw [ite_eq_left hleaf] at hstep; cases hstep
  rw [ite_eq_right hleaf] at hstep
  have hl : isLeafA64Instr instr = true := by
    cases h : isLeafA64Instr instr <;> simp [h] at hleaf ⊢
  cases instr with
  | hint k =>
    cases k <;> simp [isLeafA64Instr] at hl hstep
    rw [← hstep] at hst_eq; subst hst_eq; rfl
  | mrs rt sr =>
    cases sr <;> simp [isLeafA64Instr] at hl hstep
    rw [← hstep] at hst_eq; subst hst_eq
    simp only [symStepState, SymState.advance, writeGpr_path_eq]
  | ldrLit _ _ _ | ldrswLit _ _ => simp [isLeafA64Instr] at hl hstep
  | movWide _ _ _ _ _ | addSubImm _ _ _ _ _ _ | addSubReg _ _ _ _ _ _ _ | addSubExt _ _ _ _ _ _ _
  | logicReg _ _ _ _ _ _ _ | extr _ _ _ _ _ _ | shiftReg _ _ _ _ _
  | madd _ _ _ _ _ | msub _ _ _ _ _ | smaddl _ _ _ _ | smsubl _ _ _ _
  | umaddl _ _ _ _ | umsubl _ _ _ _ | smulh _ _ _ | umulh _ _ _
  | udiv _ _ _ _ | sdiv _ _ _ _ | condSel _ _ _ _ _ _ | condCmpReg _ _ _ _ _ _ | condCmpImm _ _ _ _ _ _
  | b _ | bCond _ _ | cbz _ _ _ | cbnz _ _ _ | tbz _ _ _ | tbnz _ _ _ =>
    simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false, Except.ok.injEq] at hstep
    rw [← hstep] at hst_eq; subst hst_eq
    all_goals (simp only [symStepState, SymState.advance, writeGpr_path_eq, writeGprSp_path_eq]; repeat' (first | split | simp only [writeGpr_path_eq, writeGprSp_path_eq] | rfl))
  | logicImm _ _ _ _ _ _ _ | bitOp _ _ _ _ =>
    simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
    split at hstep
    · cases hstep
    · simp only [Except.ok.injEq] at hstep
      rw [← hstep] at hst_eq; subst hst_eq
      simp only [symStepState, SymState.advance, writeGpr_path_eq, writeGprSp_path_eq]
      repeat' (first | split | simp only [writeGpr_path_eq, writeGprSp_path_eq] | rfl)
  | bitfield _ _ _ _ _ _ _ =>
    simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · simp only [Except.ok.injEq] at hstep
        rw [← hstep] at hst_eq; subst hst_eq
        simp only [symStepState, SymState.advance, writeGpr_path_eq]
  | ret rn =>
    simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
    by_cases h30 : (rn == A64.Reg.lr) = true
    · simp only [h30, ite_true, Except.ok.injEq] at hstep; rw [← hstep] at hst_eq; subst hst_eq; rfl
    · simp [h30] at hstep
  | ldr _ _ _ | ldrs _ _ _ _ | str _ _ _ =>
    simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
    cases hs_ev : symEvalAddr ss _ _ with
    | error _ => rw [hs_ev] at hstep; cases hstep
    | ok p =>
      obtain ⟨eff, wb⟩ := p; rw [hs_ev] at hstep; dsimp only at hstep
      repeat' (first
        | (simp only [Except.ok.injEq] at hstep; rw [← hstep] at hst_eq; subst hst_eq; simp only [symStepState, SymState.advance, writeGpr_path_eq, symApplyWb_path_eq])
        | split at hstep
        | cases hstep)
  | ldp _ _ _ _ | stp _ _ _ _ =>
    simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
    cases hs_ev : symEvalPairAddr ss _ _ with
    | mk eff wb =>
      rw [hs_ev] at hstep; dsimp only at hstep
      repeat' (first
        | (simp only [Except.ok.injEq] at hstep; rw [← hstep] at hst_eq; subst hst_eq; simp only [symStepState, SymState.advance, writeGpr_path_eq, symApplyWb_path_eq])
        | split at hstep
        | cases hstep)
  | _ => simp [isLeafA64Instr] at hl

theorem symStepA64_writes_monotone {fm : FrameMode} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ss s' : SymState} {w : BitVec 32} {instr : A64.Instr}
    {st : SymA64Step}
    (hstep : symStepA64 fm spVarId fpVarId initRegs ss w instr = .ok st)
    (hget : st = .next s' ∨ (∃ t, st = .jump t s') ∨ st = .ret s' ∨
      (∃ c t f, st = .branch c t f s')) :
    (∃ pfx, SymWriteIr s'.writes = pfx ++ SymWriteIr ss.writes) ∧
    (s'.memId = (SymWriteIr s'.writes).length ↔ ss.memId = (SymWriteIr ss.writes).length) ∧
    (∀ r ∈ ss.reads, r ∈ s'.reads) ∧
    s'.steps = ss.steps + 1 := by
  have hst_eq : symStepState st = s' := by
    rcases hget with rfl | ⟨_, rfl⟩ | rfl | ⟨_, _, _, rfl⟩ <;> rfl
  unfold symStepA64 at hstep
  by_cases hleaf : (!isLeafA64Instr instr) = true
  · rw [ite_eq_left hleaf] at hstep; cases hstep
  rw [ite_eq_right hleaf] at hstep
  have hl : isLeafA64Instr instr = true := by
    cases h : isLeafA64Instr instr <;> simp [h] at hleaf ⊢
  cases instr with
  | hint k =>
    cases k <;> simp [isLeafA64Instr] at hl hstep
    rw [← hstep] at hst_eq; subst hst_eq
    exact ⟨⟨[], rfl⟩, Iff.rfl, fun _ h => h, rfl⟩
  | mrs rt sr =>
    cases sr <;> simp [isLeafA64Instr] at hl hstep
    rw [← hstep] at hst_eq; subst hst_eq
    simp only [symStepState, SymState.advance, SymState.writeGpr]
    split <;> exact ⟨⟨[], rfl⟩, Iff.rfl, fun _ h => h, rfl⟩
  | ldrLit _ _ _ | ldrswLit _ _ => simp [isLeafA64Instr] at hl hstep
  | movWide _ _ _ _ _ | addSubImm _ _ _ _ _ _ | addSubReg _ _ _ _ _ _ _ | addSubExt _ _ _ _ _ _ _
  | logicReg _ _ _ _ _ _ _ | extr _ _ _ _ _ _ | shiftReg _ _ _ _ _
  | madd _ _ _ _ _ | msub _ _ _ _ _ | smaddl _ _ _ _ | smsubl _ _ _ _
  | umaddl _ _ _ _ | umsubl _ _ _ _ | smulh _ _ _ | umulh _ _ _
  | udiv _ _ _ _ | sdiv _ _ _ _ | condSel _ _ _ _ _ _ | condCmpReg _ _ _ _ _ _ | condCmpImm _ _ _ _ _ _ =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, Except.ok.injEq] at hstep
    rw [← hstep] at hst_eq
    refine ⟨⟨[], ?_⟩, ?_, ?_, ?_⟩
    all_goals subst hst_eq
    all_goals (simp only [symStepState, SymState.advance, symWriteIr_writeGpr_eq, symWriteIr_writeGprSp_eq,
      memId_writeGpr_eq, memId_writeGprSp_eq, reads_writeGpr_eq, reads_writeGprSp_eq,
      steps_writeGpr_eq, steps_writeGprSp_eq, List.nil_append, iff_self]; repeat' (first | split | simp only [symWriteIr_writeGpr_eq, symWriteIr_writeGprSp_eq,
        memId_writeGpr_eq, memId_writeGprSp_eq, reads_writeGpr_eq, reads_writeGprSp_eq,
        steps_writeGpr_eq, steps_writeGprSp_eq, List.nil_append, iff_self]))
    all_goals exact fun _ h => h
  | logicImm _ _ _ _ _ _ _ | bitOp _ _ _ _ =>
    simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
    split at hstep
    · cases hstep
    · simp only [Except.ok.injEq] at hstep
      rw [← hstep] at hst_eq
      subst hst_eq
      refine ⟨⟨[], ?_⟩, ?_, ?_, ?_⟩
      · simp only [symStepState, SymState.advance, symWriteIr_writeGpr_eq, symWriteIr_writeGprSp_eq, List.nil_append]
        repeat' (first | split | simp only [symWriteIr_writeGpr_eq, symWriteIr_writeGprSp_eq, List.nil_append])
      · simp only [symStepState, SymState.advance, symWriteIr_writeGpr_eq, symWriteIr_writeGprSp_eq, memId_writeGpr_eq, memId_writeGprSp_eq]
        repeat' (first | split | simp only [symWriteIr_writeGpr_eq, symWriteIr_writeGprSp_eq, memId_writeGpr_eq, memId_writeGprSp_eq])
      · intro r h
        rw [show (symStepState _).reads = ss.reads from by
          simp only [symStepState, SymState.advance, reads_writeGpr_eq, reads_writeGprSp_eq]
          repeat' (first | split | simp only [reads_writeGpr_eq, reads_writeGprSp_eq])]
        exact h
      · simp only [symStepState, SymState.advance, steps_writeGpr_eq, steps_writeGprSp_eq]
        repeat' (first | split | simp only [steps_writeGpr_eq, steps_writeGprSp_eq])
  | bitfield _ _ _ _ _ _ _ =>
    simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · cases hstep
      · simp only [Except.ok.injEq] at hstep
        rw [← hstep] at hst_eq
        subst hst_eq
        exact ⟨⟨[], by simp only [symStepState, SymState.advance, symWriteIr_writeGpr_eq, List.nil_append]⟩,
          by simp only [symStepState, SymState.advance, symWriteIr_writeGpr_eq, memId_writeGpr_eq],
          fun r h => by simp only [symStepState, SymState.advance, reads_writeGpr_eq]; exact h,
          by simp only [symStepState, SymState.advance, steps_writeGpr_eq]⟩
  | b _ | bCond _ _ | cbz _ _ _ | cbnz _ _ _ | tbz _ _ _ | tbnz _ _ _ =>
    simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false, Except.ok.injEq] at hstep
    rw [← hstep] at hst_eq; subst hst_eq
    exact ⟨⟨[], rfl⟩, Iff.rfl, fun _ h => h, rfl⟩
  | ret rn =>
    simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
    by_cases h30 : (rn == A64.Reg.lr) = true
    · simp only [h30, ite_true, Except.ok.injEq] at hstep; rw [← hstep] at hst_eq; subst hst_eq
      exact ⟨⟨[], rfl⟩, Iff.rfl, fun _ h => h, rfl⟩
    · simp [h30] at hstep
  | ldr mw rt addr =>
    simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
    cases hev : symEvalAddr ss mw addr with
    | error _ => rw [hev] at hstep; cases hstep
    | ok p =>
      obtain ⟨eff, wb⟩ := p; rw [hev] at hstep; dsimp only at hstep
      have hwb_st : (symApplyWb ss wb).steps = ss.steps := symApplyWb_steps_eq ss wb
      repeat' (first
        | (simp only [Except.ok.injEq] at hstep; rw [← hstep] at hst_eq; subst hst_eq;
           exact ⟨⟨[], by simp only [symStepState, SymState.advance, symWriteIr_writeGpr_eq, symApplyWb_writes_eq, List.nil_append]⟩,
             by simp only [symStepState, SymState.advance, memId_writeGpr_eq, symWriteIr_writeGpr_eq, symApplyWb_memId_eq, symApplyWb_writes_eq],
             fun r hr => by simp only [symStepState, SymState.advance, reads_writeGpr_eq, symApplyWb_reads_eq, List.mem_cons]; first | exact hr | exact Or.inr hr,
             by simp only [symStepState, SymState.advance, steps_writeGpr_eq, hwb_st]⟩)
        | split at hstep
        | cases hstep)
  | ldrs mw wd rt addr =>
    simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
    cases hev : symEvalAddr ss mw addr with
    | error _ => rw [hev] at hstep; cases hstep
    | ok p =>
      obtain ⟨eff, wb⟩ := p; rw [hev] at hstep; dsimp only at hstep
      have hwb_st : (symApplyWb ss wb).steps = ss.steps := symApplyWb_steps_eq ss wb
      repeat' (first
        | (simp only [Except.ok.injEq] at hstep; rw [← hstep] at hst_eq; subst hst_eq;
           exact ⟨⟨[], by simp only [symStepState, SymState.advance, symWriteIr_writeGpr_eq, symApplyWb_writes_eq, List.nil_append]⟩,
             by simp only [symStepState, SymState.advance, memId_writeGpr_eq, symWriteIr_writeGpr_eq, symApplyWb_memId_eq, symApplyWb_writes_eq],
             fun r hr => by simp only [symStepState, SymState.advance, reads_writeGpr_eq, symApplyWb_reads_eq, List.mem_cons]; first | exact hr | exact Or.inr hr,
             by simp only [symStepState, SymState.advance, steps_writeGpr_eq, hwb_st]⟩)
        | split at hstep
        | cases hstep)
  | str mw rt addr =>
    simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
    cases hev : symEvalAddr ss mw addr with
    | error _ => rw [hev] at hstep; cases hstep
    | ok p =>
      obtain ⟨eff, wb⟩ := p; rw [hev] at hstep; dsimp only at hstep
      have hwb_st : (symApplyWb ss wb).steps = ss.steps := symApplyWb_steps_eq ss wb
      split at hstep
      · cases hstep
      · split at hstep
        · cases hstep
        · rename_i sp _
          simp only [Except.ok.injEq] at hstep; rw [← hstep] at hst_eq; subst hst_eq
          cases sp
          · exact ⟨⟨[], by simp [symStepState, SymState.advance, SymWriteIr, symApplyWb_writes_eq]⟩,
              by simp [symStepState, SymState.advance, SymWriteIr, symApplyWb_memId_eq, symApplyWb_writes_eq],
              fun r hr => by simp only [symStepState, SymState.advance, symApplyWb_reads_eq]; exact hr,
              by simp only [symStepState, SymState.advance, hwb_st]⟩
          · exact ⟨⟨[{ id := ss.memId, space := .irMem, addr := eff, mw := mw, val := ss.readGpr rt mw.toWidth }],
                by simp [symStepState, SymState.advance, SymWriteIr, symApplyWb_writes_eq]⟩,
              by simp [symStepState, SymState.advance, SymWriteIr, symApplyWb_memId_eq, symApplyWb_writes_eq],
              fun r hr => by simp only [symStepState, SymState.advance, symApplyWb_reads_eq]; exact hr,
              by simp only [symStepState, SymState.advance, hwb_st]⟩
  | ldp wd rt1 rt2 addr =>
    simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
    split at hstep
    · cases hstep
    · split at hstep
      · split at hstep
        · simp only [Except.ok.injEq] at hstep; rw [← hstep] at hst_eq; subst hst_eq
          exact ⟨⟨[], by simp only [symStepState, SymState.advance, symWriteIr_writeGpr_eq, List.nil_append]⟩,
            by simp only [symStepState, SymState.advance, memId_writeGpr_eq, symWriteIr_writeGpr_eq],
            fun r hr => by simp only [symStepState, SymState.advance, reads_writeGpr_eq]; exact hr,
            by simp only [symStepState, SymState.advance, steps_writeGpr_eq]⟩
        · cases hstep
      · cases hpair : symEvalPairAddr ss wd addr with
        | mk eff wb =>
          rw [hpair] at hstep; dsimp only at hstep
          have hwb_st : (symApplyWb ss wb).steps = ss.steps := symApplyWb_steps_eq ss wb
          repeat' (first
            | (simp only [Except.ok.injEq] at hstep; rw [← hstep] at hst_eq; subst hst_eq;
               exact ⟨⟨[], by simp only [symStepState, SymState.advance, symWriteIr_writeGpr_eq, symApplyWb_writes_eq, List.nil_append]⟩,
                 by simp only [symStepState, SymState.advance, memId_writeGpr_eq, symWriteIr_writeGpr_eq, symApplyWb_memId_eq, symApplyWb_writes_eq],
                 fun r hr => by simp only [symStepState, SymState.advance, reads_writeGpr_eq, symApplyWb_reads_eq, List.mem_cons]; first | exact hr | exact Or.inr hr | exact Or.inr (Or.inr hr),
                 by simp only [symStepState, SymState.advance, steps_writeGpr_eq, hwb_st]⟩)
            | split at hstep
            | cases hstep)
  | stp wd rt1 rt2 addr =>
    simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
    cases hpair : symEvalPairAddr ss wd addr with
    | mk eff wb =>
      rw [hpair] at hstep; dsimp only at hstep
      have hwb_st : (symApplyWb ss wb).steps = ss.steps := symApplyWb_steps_eq ss wb
      split at hstep
      · cases hstep
      · split at hstep
        · rename_i sp1 sp2 _ _
          split at hstep
          · cases hstep
          · simp only [Except.ok.injEq] at hstep; rw [← hstep] at hst_eq; subst hst_eq
            have hsp : sp1 = sp2 := by cases sp1 <;> cases sp2 <;> simp_all
            subst hsp
            cases sp1
            · exact ⟨⟨[], by simp [symStepState, SymState.advance, SymWriteIr, symApplyWb_writes_eq]⟩,
                by simp [symStepState, SymState.advance, SymWriteIr, symApplyWb_memId_eq, symApplyWb_writes_eq],
                fun r hr => by simp only [symStepState, SymState.advance, symApplyWb_reads_eq]; exact hr,
                by simp only [symStepState, SymState.advance, hwb_st]⟩
            · exact ⟨⟨[_, _], by
                  simp only [symStepState, SymState.advance, SymWriteIr, symApplyWb_writes_eq, List.filter_cons, beq_self_eq_true, ite_true, List.cons_append, List.nil_append]
                  rfl⟩,
                by simp only [symStepState, SymState.advance, SymWriteIr, symApplyWb_memId_eq, symApplyWb_writes_eq, List.filter_cons, beq_self_eq_true, ite_true, List.length_cons]; omega,
                fun r hr => by simp only [symStepState, SymState.advance, symApplyWb_reads_eq]; exact hr,
                by simp only [symStepState, SymState.advance, hwb_st]⟩
        · cases hstep
        · cases hstep
  | _ => simp [isLeafA64Instr] at hl

theorem symStepA64_next_sound {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {ss s' : SymState} {a : A64.State}
    {w : BitVec 32} {instr : A64.Instr}
    {irRev : List SymWrite} {irReads : List SymRead}
    {aoWrites : List SymWrite} {aoReads : List SymRead}
    (hdec : A64.decode w = some instr)
    (hOk : L.Ok c)
    (hsp_var : ρ.vars spVarId = L.entrySp)
    (hfp_var : L.frameMode ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hrel : A64FrameRel L c spVarId fpVarId initRegs ρ ss a)
    (hstep : symStepA64 L.frameMode spVarId fpVarId initRegs ss w instr = .ok (.next s'))
    (hmem_step : MemIrStepOk L ρ irRev irReads)
    (hir_all : ∀ x ∈ irRev, x.space = .irMem)
    (hwrite_code_disj : ∀ x ∈ irRev, ∀ j : Nat, j < x.mw.bytes → ∀ i : Nat, i < c.size →
      c.base + BitVec.ofNat 64 i ≠ evalSymExpr ρ x.addr + BitVec.ofNat 64 j)
    (hread_disj : ∀ r ∈ irReads, ∀ j : Nat, j < r.mw.bytes →
      L.frameSpan.contains (evalSymExpr ρ r.addr + BitVec.ofNat 64 j) 1 = false)
    (hmatch : writeListsEq aoWrites irRev = true)
    (hcov : readsCovered aoReads irReads = true)
    (hsfx : ∃ pfx, SymWriteIr aoWrites = pfx ++ SymWriteIr s'.writes)
    (hreads_sub : ∀ r ∈ s'.reads, r ∈ aoReads)
    (hmid_inv : ss.memId = (SymWriteIr ss.writes).length)
    (hmrs : ∀ r, instr = .mrs r .tpidr_el0 → L.x28 = none) :
    ∃ a', A64.execInstr a w instr = .next a' ∧
      A64FrameRel L c spVarId fpVarId initRegs ρ s' a' ∧
      s'.memId = (SymWriteIr s'.writes).length := by
  have ⟨_, hmid_iff, _, _⟩ := symStepA64_writes_monotone hstep (.inl rfl)
  cases instr with
  | ldr mw rt addr =>
    exact symStepA64_ldr_sound hOk hsp_var hfp_var hrel hstep hmem_step hread_disj hcov hreads_sub hmid_inv
  | ldrs mw wd rt addr =>
    have hnotx : mw ≠ .x := fun hm => by subst hm; exact decode_not_ldrs_x hdec
    exact symStepA64_ldrs_sound hOk hnotx hsp_var hfp_var hrel hstep hmem_step hread_disj hcov hreads_sub hmid_inv
  | str mw rt addr =>
    exact symStepA64_str_sound hOk hsp_var hfp_var hrel hstep hmem_step hir_all hwrite_code_disj hmatch hsfx hmid_inv
  | ldp wd rt1 rt2 addr =>
    exact symStepA64_ldp_sound hOk hsp_var hfp_var hrel hstep hmem_step hread_disj hcov hreads_sub hmid_inv
  | stp wd rt1 rt2 addr =>
    exact symStepA64_stp_sound hOk hsp_var hfp_var hrel hstep hmem_step hir_all hwrite_code_disj hmatch hsfx hmid_inv
  | _ =>
    obtain ⟨a', hx, hrel'⟩ := symStepA64_pure_next_sound trivial hrel hmem_step.2.2.2.2 hmrs hstep
    exact ⟨a', hx, hrel', hmid_iff.mpr hmid_inv⟩

inductive A64SymTrace (c : Code) (tenv : TrapEnv) (fm : FrameMode)
    (spVarId fpVarId : Nat) (initRegs : Fin 31 → SymExpr) (cuts : List CutSpec)
    : SymState → A64Outcome → Prop where
  | stub {ss : SymState} {stub : TrapStub}
      (hdec : decodeTrapStub c tenv ss.pc = some stub)
      (hpos : ss.steps ≠ 0) :
      A64SymTrace c tenv fm spVarId fpVarId initRegs cuts ss
        { cond := ss.path, steps := ss.steps, state := ss, end_ := .atStub ss.pc stub }
  | cut {ss : SymState} {cs : CutSpec}
      (hnostub : decodeTrapStub c tenv ss.pc = none)
      (hcut : cuts.find? (fun x => x.pc == ss.pc) = some cs)
      (hpos : ss.steps ≠ 0) :
      A64SymTrace c tenv fm spVarId fpVarId initRegs cuts ss
        { cond := ss.path, steps := ss.steps, state := ss, end_ := .atCut cs }
  | ret {ss s' : SymState} {w : BitVec 32} {instr : A64.Instr}
      (hnostub : decodeTrapStub c tenv ss.pc = none)
      (hin : c.inBounds ss.pc 4 = true)
      (hdec : c.decodeAt ss.pc = some (w, instr))
      (hstep : symStepA64 fm spVarId fpVarId initRegs ss w instr = .ok (.ret s')) :
      A64SymTrace c tenv fm spVarId fpVarId initRegs cuts ss
        { cond := ss.path, steps := s'.steps, state := s', end_ := .ret }
  | next {ss s' : SymState} {w : BitVec 32} {instr : A64.Instr} {ao : A64Outcome}
      (hnostub : decodeTrapStub c tenv ss.pc = none)
      (hin : c.inBounds ss.pc 4 = true)
      (hdec : c.decodeAt ss.pc = some (w, instr))
      (hstep : symStepA64 fm spVarId fpVarId initRegs ss w instr = .ok (.next s'))
      (htail : A64SymTrace c tenv fm spVarId fpVarId initRegs cuts s' ao) :
      A64SymTrace c tenv fm spVarId fpVarId initRegs cuts ss ao
  | ones {ss s' : SymState} {ao : A64Outcome}
      (hstep : onesStep c tenv ss = some s')
      (htail : A64SymTrace c tenv fm spVarId fpVarId initRegs cuts s' ao) :
      A64SymTrace c tenv fm spVarId fpVarId initRegs cuts ss ao
  | quad {ss s' : SymState} {ao : A64Outcome}
      (hstep : quadStep fm spVarId fpVarId c tenv ss = some (.ok s'))
      (htail : A64SymTrace c tenv fm spVarId fpVarId initRegs cuts s' ao) :
      A64SymTrace c tenv fm spVarId fpVarId initRegs cuts ss ao
  | jump {ss s' : SymState} {w : BitVec 32} {instr : A64.Instr} {target : BitVec 64} {ao : A64Outcome}
      (hnostub : decodeTrapStub c tenv ss.pc = none)
      (hin : c.inBounds ss.pc 4 = true)
      (hdec : c.decodeAt ss.pc = some (w, instr))
      (hstep : symStepA64 fm spVarId fpVarId initRegs ss w instr = .ok (.jump target s'))
      (htail : A64SymTrace c tenv fm spVarId fpVarId initRegs cuts s' ao) :
      A64SymTrace c tenv fm spVarId fpVarId initRegs cuts ss ao
  | branchTrue {ss s' : SymState} {w : BitVec 32} {instr : A64.Instr}
      {cond : SymCond} {takenPc fallPc : BitVec 64} {ao : A64Outcome}
      (hnostub : decodeTrapStub c tenv ss.pc = none)
      (hin : c.inBounds ss.pc 4 = true)
      (hdec : c.decodeAt ss.pc = some (w, instr))
      (hstep : symStepA64 fm spVarId fpVarId initRegs ss w instr = .ok (.branch cond takenPc fallPc s'))
      (htail : A64SymTrace c tenv fm spVarId fpVarId initRegs cuts
        { s' with pc := takenPc, path := normCond (simpAnd ss.path cond) } ao) :
      A64SymTrace c tenv fm spVarId fpVarId initRegs cuts ss ao
  | branchFalse {ss s' : SymState} {w : BitVec 32} {instr : A64.Instr}
      {cond : SymCond} {takenPc fallPc : BitVec 64} {ao : A64Outcome}
      (hnostub : decodeTrapStub c tenv ss.pc = none)
      (hin : c.inBounds ss.pc 4 = true)
      (hdec : c.decodeAt ss.pc = some (w, instr))
      (hstep : symStepA64 fm spVarId fpVarId initRegs ss w instr = .ok (.branch cond takenPc fallPc s'))
      (htail : A64SymTrace c tenv fm spVarId fpVarId initRegs cuts
        { s' with pc := fallPc, path := normCond (simpAnd ss.path (simpNot cond)) } ao) :
      A64SymTrace c tenv fm spVarId fpVarId initRegs cuts ss ao

theorem A64SymTrace.cond_implies {c : Code} {tenv : TrapEnv} {fm : FrameMode}
    {spVarId fpVarId : Nat} {initRegs : Fin 31 → SymExpr} {cuts : List CutSpec}
    {ss : SymState} {ao : A64Outcome} {ρ : SymEnv}
    (htr : A64SymTrace c tenv fm spVarId fpVarId initRegs cuts ss ao)
    (hao : evalSymCond ρ ao.cond = true) :
    evalSymCond ρ ss.path = true := by
  induction htr with
  | stub _ _ | cut _ _ _ | ret _ _ _ _ => exact hao
  | next _ _ _ hstep _ ih =>
    rw [← symStepA64_path_eq hstep (.inl rfl)]; exact ih hao
  | ones hstep _ ih => rw [← (onesStep_same hstep).1]; exact ih hao
  | quad hstep _ ih => rw [← (quadStep_same hstep).1]; exact ih hao
  | jump _ _ _ hstep _ ih =>
    rw [← symStepA64_path_eq hstep (.inr (.inl ⟨_, rfl⟩))]; exact ih hao
  | branchTrue _ _ _ _ _ ih =>
    have h := ih hao
    simp only [eval_normCond, eval_simpAnd, Bool.and_eq_true] at h
    exact h.1
  | branchFalse _ _ _ _ _ ih =>
    have h := ih hao
    simp only [eval_normCond, eval_simpAnd, Bool.and_eq_true] at h
    exact h.1

theorem A64SymTrace.writes_reads_monotone {c : Code} {tenv : TrapEnv} {fm : FrameMode}
    {spVarId fpVarId : Nat} {initRegs : Fin 31 → SymExpr} {cuts : List CutSpec}
    {ss : SymState} {ao : A64Outcome}
    (htr : A64SymTrace c tenv fm spVarId fpVarId initRegs cuts ss ao) :
    (∃ pfx, SymWriteIr ao.state.writes = pfx ++ SymWriteIr ss.writes) ∧
    (∀ r ∈ ss.reads, r ∈ ao.state.reads) ∧
    ao.steps = ao.state.steps ∧
    ss.steps ≤ ao.steps := by
  induction htr with
  | stub _ _ => exact ⟨⟨[], rfl⟩, fun _ h => h, rfl, Nat.le_refl _⟩
  | cut _ _ _ => exact ⟨⟨[], rfl⟩, fun _ h => h, rfl, Nat.le_refl _⟩
  | ret _ _ _ hstep =>
    have ⟨hw, _, hr, hst⟩ := symStepA64_writes_monotone hstep (.inr (.inr (.inl rfl)))
    exact ⟨hw, hr, rfl, by dsimp only; rw [hst]; omega⟩
  | next _ _ _ hstep _ ih =>
    have ⟨hw, _, hr, hst⟩ := symStepA64_writes_monotone hstep (.inl rfl)
    exact ⟨symWriteIr_prefix_step ih.1 hw, fun r h => ih.2.1 r (hr r h), ih.2.2.1, by have := ih.2.2.2; omega⟩
  | ones hstep _ ih =>
    obtain ⟨_, hw, hr, _, hst⟩ := onesStep_same hstep
    rw [hw, hr] at ih
    exact ⟨ih.1, ih.2.1, ih.2.2.1, by have := ih.2.2.2; omega⟩
  | quad hstep _ ih =>
    obtain ⟨_, hst, hr, hw, _⟩ := quadStep_same hstep
    exact ⟨symWriteIr_prefix_step ih.1 hw, fun r h => ih.2.1 r (hr r h), ih.2.2.1, by have := ih.2.2.2; omega⟩
  | jump _ _ _ hstep _ ih =>
    have ⟨hw, _, hr, hst⟩ := symStepA64_writes_monotone hstep (.inr (.inl ⟨_, rfl⟩))
    exact ⟨symWriteIr_prefix_step ih.1 hw, fun r h => ih.2.1 r (hr r h), ih.2.2.1, by have := ih.2.2.2; omega⟩
  | branchTrue _ _ _ hstep _ ih =>
    have ⟨hw, _, hr, hst⟩ := symStepA64_writes_monotone hstep (.inr (.inr (.inr ⟨_, _, _, rfl⟩)))
    exact ⟨symWriteIr_prefix_step ih.1 hw, fun r h => ih.2.1 r (hr r h), ih.2.2.1, by rw [hst] at ih; have := ih.2.2.2; omega⟩
  | branchFalse _ _ _ hstep _ ih =>
    have ⟨hw, _, hr, hst⟩ := symStepA64_writes_monotone hstep (.inr (.inr (.inr ⟨_, _, _, rfl⟩)))
    exact ⟨symWriteIr_prefix_step ih.1 hw, fun r h => ih.2.1 r (hr r h), ih.2.2.1, by rw [hst] at ih; have := ih.2.2.2; omega⟩

theorem runA64Paths_exists_trace {cfg : CheckConfig} {c : Code} {tenv : TrapEnv} {fm : FrameMode}
    {spVarId fpVarId : Nat} {initRegs : Fin 31 → SymExpr} {cuts : List CutSpec} {blk : Ir.Bid}
    {fuel : Nat} {ss : SymState} {allowEntryCut : Bool} {outs : List A64Outcome} {ρ : SymEnv}
    (hrun : runA64Paths cfg c tenv fm spVarId fpVarId initRegs cuts blk fuel ss allowEntryCut = .ok outs)
    (hpath : evalSymCond ρ ss.path = true) :
    ∃ ao ∈ outs, evalSymCond ρ ao.cond = true ∧
      A64SymTrace c tenv fm spVarId fpVarId initRegs cuts ss ao := by
  induction fuel generalizing ss allowEntryCut outs with
  | zero => simp [runA64Paths] at hrun
  | succ n ih =>
    unfold runA64Paths at hrun
    cases hstub : decodeTrapStub c tenv ss.pc with
    | some stub =>
      rw [hstub] at hrun; dsimp only at hrun
      by_cases h0 : (ss.steps == 0) = true
      · rw [ite_eq_left h0] at hrun; cases hrun
      rw [ite_eq_right h0] at hrun; simp only [Except.ok.injEq] at hrun; subst hrun
      exact ⟨_, List.mem_singleton_self _, hpath, .stub hstub (by intro hz; simp [hz] at h0)⟩
    | none =>
      rw [hstub] at hrun; dsimp only at hrun
      have hbody : (if !c.inBounds ss.pc 4 then Except.error (Refusal.badCodeBounds ss.pc)
          else match c.decodeAt ss.pc with
            | none =>
              match onesStep c tenv ss with
              | some s' => runA64Paths cfg c tenv fm spVarId fpVarId initRegs cuts blk n s' false
              | none =>
                match quadStep fm spVarId fpVarId c tenv ss with
                | some (.ok s') => runA64Paths cfg c tenv fm spVarId fpVarId initRegs cuts blk n s' false
                | some (.error e) => .error e
                | none => match c.readU32 ss.pc with | some w => .error (.decodeFailed ss.pc w) | none => .error (.badCodeBounds ss.pc)
            | some (w, instr) =>
              match symStepA64 fm spVarId fpVarId initRegs ss w instr with
              | .error e => .error e
              | .ok (.next s') => runA64Paths cfg c tenv fm spVarId fpVarId initRegs cuts blk n s' false
              | .ok (.jump target s') => if !c.inBounds target 4 then .error (.badBranchTarget blk ss.pc target) else runA64Paths cfg c tenv fm spVarId fpVarId initRegs cuts blk n s' false
              | .ok (.ret s') => .ok [{ cond := ss.path, steps := s'.steps, state := s', end_ := .ret }]
              | .ok (.branch cond takenPc fallPc s') =>
                let tc := normCond (simpAnd ss.path cond)
                let fc := normCond (simpAnd ss.path (simpNot cond))
                match (if unsat tc then .ok [] else if !c.inBounds takenPc 4 then .error (.badBranchTarget blk ss.pc takenPc) else runA64Paths cfg c tenv fm spVarId fpVarId initRegs cuts blk n { s' with pc := takenPc, path := tc } false),
                      (if unsat fc then .ok [] else if !c.inBounds fallPc 4 then .error (.badBranchTarget blk ss.pc fallPc) else runA64Paths cfg c tenv fm spVarId fpVarId initRegs cuts blk n { s' with pc := fallPc, path := fc } false) with
                | .ok xs, .ok ys => .ok (xs ++ ys)
                | .error e, _ => .error e
                | _, .error e => .error e) = .ok outs →
          ∃ ao ∈ outs, evalSymCond ρ ao.cond = true ∧
            A64SymTrace c tenv fm spVarId fpVarId initRegs cuts ss ao := by
        intro hb
        by_cases hin : c.inBounds ss.pc 4 = true
        · simp only [hin, Bool.not_true, Bool.false_eq_true, ite_false] at hb
          cases hdec : c.decodeAt ss.pc with
          | none =>
            rw [hdec] at hb
            dsimp only at hb
            cases ho : onesStep c tenv ss with
            | some s' =>
              rw [ho] at hb
              obtain ⟨ao, hmem, hac, htr⟩ := ih hb (by rw [(onesStep_same ho).1]; exact hpath)
              exact ⟨ao, hmem, hac, .ones ho htr⟩
            | none =>
              rw [ho] at hb
              dsimp only at hb
              cases hq : quadStep fm spVarId fpVarId c tenv ss with
              | some st =>
                rw [hq] at hb
                cases st with
                | error _ => cases hb
                | ok s' =>
                  obtain ⟨ao, hmem, hac, htr⟩ := ih hb (by rw [(quadStep_same hq).1]; exact hpath)
                  exact ⟨ao, hmem, hac, .quad hq htr⟩
              | none =>
                rw [hq] at hb
                dsimp only at hb
                cases hr : c.readU32 ss.pc <;> rw [hr] at hb <;> cases hb
          | some p =>
            obtain ⟨w, instr⟩ := p; rw [hdec] at hb; dsimp only at hb
            cases hs : symStepA64 fm spVarId fpVarId initRegs ss w instr with
            | error _ => rw [hs] at hb; cases hb
            | ok st =>
              rw [hs] at hb
              cases st with
              | next s' =>
                have hp' : evalSymCond ρ s'.path = true := by
                  rw [symStepA64_path_eq hs (.inl rfl)]; exact hpath
                obtain ⟨ao, hmem, hac, htr⟩ := ih hb hp'
                exact ⟨ao, hmem, hac, .next hstub hin hdec hs htr⟩
              | jump target s' =>
                by_cases htin : c.inBounds target 4 = true
                · simp only [htin, Bool.not_true, Bool.false_eq_true, ite_false] at hb
                  have hp' : evalSymCond ρ s'.path = true := by
                    rw [symStepA64_path_eq hs (.inr (.inl ⟨target, rfl⟩))]; exact hpath
                  obtain ⟨ao, hmem, hac, htr⟩ := ih hb hp'
                  exact ⟨ao, hmem, hac, .jump hstub hin hdec hs htr⟩
                · simp [htin] at hb
              | ret s' =>
                simp only [Except.ok.injEq] at hb; subst hb
                exact ⟨_, List.mem_singleton_self _, hpath, .ret hstub hin hdec hs⟩
              | branch cond takenPc fallPc s' =>
                dsimp only at hb
                cases ht : (if unsat (normCond (simpAnd ss.path cond)) then Except.ok []
                  else if !c.inBounds takenPc 4 then .error (.badBranchTarget blk ss.pc takenPc)
                  else runA64Paths cfg c tenv fm spVarId fpVarId initRegs cuts blk n
                    { s' with pc := takenPc, path := normCond (simpAnd ss.path cond) } false) with
                | error _ => rw [ht] at hb; cases hb
                | ok xs =>
                  cases hf : (if unsat (normCond (simpAnd ss.path (simpNot cond))) then Except.ok []
                    else if !c.inBounds fallPc 4 then .error (.badBranchTarget blk ss.pc fallPc)
                    else runA64Paths cfg c tenv fm spVarId fpVarId initRegs cuts blk n
                      { s' with pc := fallPc, path := normCond (simpAnd ss.path (simpNot cond)) } false) with
                  | error _ => rw [ht, hf] at hb; cases hb
                  | ok ys =>
                    rw [ht, hf] at hb; simp only [Except.ok.injEq] at hb; subst hb
                    cases hcv : evalSymCond ρ cond with
                    | true =>
                      have htc : evalSymCond ρ (normCond (simpAnd ss.path cond)) = true := by
                        rw [eval_normCond, eval_simpAnd, hpath, hcv]; rfl
                      by_cases hu : unsat (normCond (simpAnd ss.path cond)) = true
                      · have := unsat_sound _ hu ρ; rw [htc] at this; cases this
                      · simp only [hu, Bool.false_eq_true, ite_false] at ht
                        by_cases htin : c.inBounds takenPc 4 = true
                        · simp only [htin, Bool.not_true, Bool.false_eq_true, ite_false] at ht
                          obtain ⟨ao, hmem, hac, htr⟩ := ih ht htc
                          exact ⟨ao, List.mem_append_left _ hmem, hac, .branchTrue hstub hin hdec hs htr⟩
                        · simp [htin] at ht
                    | false =>
                      have hfc : evalSymCond ρ (normCond (simpAnd ss.path (simpNot cond))) = true := by
                        rw [eval_normCond, eval_simpAnd, eval_simpNot, hpath, hcv]; rfl
                      by_cases hu : unsat (normCond (simpAnd ss.path (simpNot cond))) = true
                      · have := unsat_sound _ hu ρ; rw [hfc] at this; cases this
                      · simp only [hu, Bool.false_eq_true, ite_false] at hf
                        by_cases hfin : c.inBounds fallPc 4 = true
                        · simp only [hfin, Bool.not_true, Bool.false_eq_true, ite_false] at hf
                          obtain ⟨ao, hmem, hac, htr⟩ := ih hf hfc
                          exact ⟨ao, List.mem_append_right _ hmem, hac, .branchFalse hstub hin hdec hs htr⟩
                        · simp [hfin] at hf
        · simp [hin] at hb
      cases allowEntryCut with
      | true => exact hbody hrun
      | false =>
        cases hc : cuts.find? (fun x => x.pc == ss.pc) with
        | none => rw [hc] at hrun; exact hbody hrun
        | some cs =>
          rw [hc] at hrun
          by_cases h0 : (ss.steps == 0) = true
          · simp [h0] at hrun
          · simp only [h0, Bool.false_eq_true, ite_false, Except.ok.injEq] at hrun; subst hrun
            exact ⟨_, List.mem_singleton_self _, hpath, .cut hstub hc (by intro hz; simp [hz] at h0)⟩

theorem replayA64Trace_sound {L : Layout} {c : Code} {tenv : TrapEnv}
    {spVarId fpVarId : Nat} {initRegs : Fin 31 → SymExpr} {cuts : List CutSpec}
    {ρ : SymEnv} {exitLr : BitVec 64} {ss : SymState} {a : A64.State} {ao : A64Outcome}
    {irRev : List SymWrite} {irReads : List SymRead}
    (hOk : L.Ok c) (hmute : Mac.Mute L c)
    (hsp_var : ρ.vars spVarId = L.entrySp)
    (hfp_var : L.frameMode ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hrel : A64FrameRel L c spVarId fpVarId initRegs ρ ss a)
    (htr : A64SymTrace c tenv L.frameMode spVarId fpVarId initRegs cuts ss ao)
    (hao_cond : evalSymCond ρ ao.cond = true)
    (hmem_step : MemIrStepOk L ρ irRev irReads)
    (hir_all : ∀ x ∈ irRev, x.space = .irMem)
    (hwrite_code_disj : ∀ x ∈ irRev, ∀ j : Nat, j < x.mw.bytes → ∀ i : Nat, i < c.size →
      c.base + BitVec.ofNat 64 i ≠ evalSymExpr ρ x.addr + BitVec.ofNat 64 j)
    (hread_disj : ∀ r ∈ irReads, ∀ j : Nat, j < r.mw.bytes →
      L.frameSpan.contains (evalSymExpr ρ r.addr + BitVec.ofNat 64 j) 1 = false)
    (hmatch : writeListsEq ao.state.writes irRev = true)
    (hcov : readsCovered ao.state.reads irReads = true)
    (hmid_inv : ss.memId = (SymWriteIr ss.writes).length) :
    ∃ a',
      A64StepsUntil (leafStop c tenv exitLr) (ao.steps - ss.steps) a a' ∧
      a'.pc = (match ao.end_ with | .ret => evalSymExpr ρ (ao.state.regs ⟨30, by decide⟩) | _ => ao.state.pc) ∧
      A64FrameRel L c spVarId fpVarId initRegs ρ { ao.state with pc := a'.pc } a' ∧
      ss.steps ≤ ao.steps := by
  have hcode_stop : ∀ {s0 : SymState} {a0 : A64.State},
      A64FrameRel L c spVarId fpVarId initRegs ρ s0 a0 →
      decodeTrapStub c tenv s0.pc = none →
      c.inBounds s0.pc 4 = true →
      ¬ leafStop c tenv exitLr a0 := by
    intro s0 a0 hr hns hin hstop
    rcases hstop with ⟨h, hnot_exit⟩ | h
    · rw [hr.1] at h
      have h1 := inBounds_one_of_four hin
      rw [h, hnot_exit] at h1; cases h1
    · rw [hr.1, hns] at h; cases h
  have hstep_code : ∀ {s0 : SymState} {a0 : A64.State} {w : BitVec 32} {instr : A64.Instr},
      A64FrameRel L c spVarId fpVarId initRegs ρ s0 a0 →
      c.inBounds s0.pc 4 = true →
      c.decodeAt s0.pc = some (w, instr) →
      A64.step a0 = A64.execInstr a0 w instr := by
    intro s0 a0 w instr hr hin hdec
    have hpc_al : a0.pc.toNat % 4 = 0 := by
      rw [hr.1]
      unfold Code.decodeAt Code.readU32 at hdec
      by_cases hm : (s0.pc.toNat % 4 != 0) = true
      · simp [hm] at hdec
      · cases h : (s0.pc.toNat % 4 == 0)
        · simp [bne, h] at hm
        · exact eq_of_beq h
    exact code_step_eq_execInstr hr.2.2.2.2.2.1 hpc_al (by rw [hr.1]; exact hin) (by rw [hr.1]; exact hdec)
  have hdec_eq : ∀ {pc : BitVec 64} {w : BitVec 32} {instr : A64.Instr},
      c.decodeAt pc = some (w, instr) → A64.decode w = some instr := by
    intro pc w instr hd
    unfold Code.decodeAt at hd
    cases hr : c.readU32 pc with
    | none => rw [hr] at hd; cases hd
    | some w' =>
      rw [hr] at hd; dsimp only [Bind.bind, Option.bind] at hd
      cases hd' : A64.decode w' with
      | none => rw [hd'] at hd; cases hd
      | some i' =>
        rw [hd'] at hd
        simp only [Pure.pure, Option.some.injEq, Prod.mk.injEq] at hd
        rw [← hd.1, ← hd.2]
        exact hd'
  induction htr generalizing a with
  | @stub ss stub _ _ =>
    have heq : { ss with pc := a.pc } = ss := by cases ss; simp [hrel.1]
    exact ⟨a, by simp only [Nat.sub_self]; exact .zero, hrel.1, by rw [heq]; exact hrel, Nat.le_refl _⟩
  | @cut ss cs _ _ _ =>
    have heq : { ss with pc := a.pc } = ss := by cases ss; simp [hrel.1]
    exact ⟨a, by simp only [Nat.sub_self]; exact .zero, hrel.1, by rw [heq]; exact hrel, Nat.le_refl _⟩
  | @ret ss s' w instr hnostub hin hdec hstep =>
    have ⟨_, _, _, hst_inc⟩ := symStepA64_writes_monotone hstep (.inr (.inr (.inl rfl)))
    have hregs30 : s'.regs ⟨30, by decide⟩ = ss.regs ⟨30, by decide⟩ := by
      unfold symStepA64 at hstep
      by_cases hleaf : (!isLeafA64Instr instr) = true
      · rw [ite_eq_left hleaf] at hstep; cases hstep
      rw [ite_eq_right hleaf] at hstep
      cases instr with
      | ret rn =>
        simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
        by_cases h30 : (rn == A64.Reg.lr) = true
        · simp only [h30, ite_true, Except.ok.injEq, SymA64Step.ret.injEq] at hstep
          subst hstep; rfl
        · simp [h30] at hstep
      | hint k => cases k <;> simp [isLeafA64Instr] at hstep
      | mrs rt sr => cases sr <;> simp [isLeafA64Instr] at hstep
      | logicImm _ _ _ _ _ _ _ | bitOp _ _ _ _ =>
        simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
        split at hstep <;> cases hstep
      | bitfield _ _ _ _ _ _ _ =>
        simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
        split at hstep
        · cases hstep
        · split at hstep <;> cases hstep
      | ldr _ _ _ | ldrs _ _ _ _ | str _ _ _ =>
        simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
        cases hev : symEvalAddr ss _ _ with
        | error _ => rw [hev] at hstep; cases hstep
        | ok p => obtain ⟨_, _⟩ := p; rw [hev] at hstep; dsimp only at hstep; repeat' (first | split at hstep | cases hstep)
      | ldp _ _ _ _ | stp _ _ _ _ =>
        simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hstep
        cases hev : symEvalPairAddr ss _ _ with
        | mk _ _ => rw [hev] at hstep; dsimp only at hstep; repeat' (first | split at hstep | cases hstep)
      | _ => simp [isLeafA64Instr] at hstep
    obtain ⟨a', hx, hpc', hrel'⟩ := (symStepA64_ctrl_sound hrel).2.1 hstep
    have hns := hcode_stop hrel hnostub hin
    have hst := (hstep_code hrel hin hdec).trans hx
    refine ⟨a', ?_, by rw [hpc', hregs30], hrel', by dsimp only; omega⟩
    have hsub : s'.steps - ss.steps = 1 := by omega
    rw [hsub]; exact .succ hns hst .zero
  | @next ss s' w instr ao hnostub hin hdec hstep htail ih =>
    have ⟨_, _, _, hst_inc⟩ := symStepA64_writes_monotone hstep (.inl rfl)
    have ⟨hsfx', hreads', _, hle'⟩ := htail.writes_reads_monotone
    obtain ⟨a1, hx, hrel1, hmid1⟩ := symStepA64_next_sound (hdec_eq hdec) hOk hsp_var hfp_var hrel hstep
      hmem_step hir_all hwrite_code_disj hread_disj hmatch hcov hsfx' hreads' hmid_inv (hmute.at hdec)
    obtain ⟨a_end, hsteps, hpc_end, hrel_end, _⟩ := ih hrel1 hao_cond hmatch hcov hmid1
    have hns := hcode_stop hrel hnostub hin
    have hst := (hstep_code hrel hin hdec).trans hx
    refine ⟨a_end, ?_, hpc_end, hrel_end, by omega⟩
    have hsub : ao.steps - ss.steps = (ao.steps - s'.steps) + 1 := by omega
    rw [hsub]; exact .succ hns hst hsteps
  | @ones ss s' ao hstep htail ih =>
    obtain ⟨_, hw, _, hm, hst⟩ := onesStep_same hstep
    have ⟨_, _, _, hle'⟩ := htail.writes_reads_monotone
    obtain ⟨a1, hx, hrel1⟩ := onesStep_sound hrel hstep
    obtain ⟨a_end, hsteps, hpc_end, hrel_end, _⟩ := ih hrel1 hao_cond hmatch hcov (by rw [hm, hw]; exact hmid_inv)
    refine ⟨a_end, ?_, hpc_end, hrel_end, by omega⟩
    have hsub : ao.steps - ss.steps = 4 + (ao.steps - s'.steps) := by omega
    rw [hsub]; exact hx.trans hsteps
  | @quad ss s' ao hstep htail ih =>
    obtain ⟨_, hst, _, _, _⟩ := quadStep_same hstep
    have ⟨hsfx', hreads', _, hle'⟩ := htail.writes_reads_monotone
    obtain ⟨a1, hx, hrel1, hmid1⟩ := quadStep_sound hOk hsp_var hfp_var hrel hstep
      hmem_step hir_all hwrite_code_disj hread_disj hmatch hcov hsfx' hreads' hmid_inv
    obtain ⟨a_end, hsteps, hpc_end, hrel_end, _⟩ := ih hrel1 hao_cond hmatch hcov hmid1
    refine ⟨a_end, ?_, hpc_end, hrel_end, by omega⟩
    have hsub : ao.steps - ss.steps = 2 + (ao.steps - s'.steps) := by omega
    rw [hsub]; exact hx.trans hsteps
  | @jump ss s' w instr target ao hnostub hin hdec hstep htail ih =>
    have ⟨_, hmid_iff, _, hst_inc⟩ := symStepA64_writes_monotone hstep (.inr (.inl ⟨target, rfl⟩))
    obtain ⟨a1, hx, _, hrel1⟩ := (symStepA64_ctrl_sound hrel).1 target hstep
    have ⟨_, _, _, hle'⟩ := htail.writes_reads_monotone
    obtain ⟨a_end, hsteps, hpc_end, hrel_end, _⟩ := ih hrel1 hao_cond hmatch hcov (hmid_iff.mpr hmid_inv)
    have hns := hcode_stop hrel hnostub hin
    have hst := (hstep_code hrel hin hdec).trans hx
    refine ⟨a_end, ?_, hpc_end, hrel_end, by omega⟩
    have hsub : ao.steps - ss.steps = (ao.steps - s'.steps) + 1 := by omega
    rw [hsub]; exact .succ hns hst hsteps
  | @branchTrue ss s' w instr cond takenPc fallPc ao hnostub hin hdec hstep htail ih =>
    have ⟨_, hmid_iff, _, hst_inc⟩ := symStepA64_writes_monotone hstep (.inr (.inr (.inr ⟨cond, takenPc, fallPc, rfl⟩)))
    have htc := htail.cond_implies hao_cond
    simp only [eval_normCond, eval_simpAnd, Bool.and_eq_true] at htc
    have ⟨_, _, _, hle'⟩ := htail.writes_reads_monotone
    dsimp only at hle'
    obtain ⟨a1, hx, hrel1⟩ := ((symStepA64_ctrl_sound hrel).2.2 cond takenPc fallPc hstep).1 htc.2
    obtain ⟨a_end, hsteps, hpc_end, hrel_end, _⟩ := ih hrel1 hao_cond hmatch hcov (hmid_iff.mpr hmid_inv)
    have hns := hcode_stop hrel hnostub hin
    have hst := (hstep_code hrel hin hdec).trans hx
    refine ⟨a_end, ?_, hpc_end, hrel_end, by omega⟩
    have hsub : ao.steps - ss.steps = (ao.steps - s'.steps) + 1 := by omega
    rw [hsub]; exact .succ hns hst hsteps
  | @branchFalse ss s' w instr cond takenPc fallPc ao hnostub hin hdec hstep htail ih =>
    have ⟨_, hmid_iff, _, hst_inc⟩ := symStepA64_writes_monotone hstep (.inr (.inr (.inr ⟨cond, takenPc, fallPc, rfl⟩)))
    have hfc := htail.cond_implies hao_cond
    simp only [eval_normCond, eval_simpAnd, eval_simpNot, Bool.and_eq_true, Bool.not_eq_true'] at hfc
    have ⟨_, _, _, hle'⟩ := htail.writes_reads_monotone
    dsimp only at hle'
    obtain ⟨a1, hx, hrel1⟩ := ((symStepA64_ctrl_sound hrel).2.2 cond takenPc fallPc hstep).2 hfc.2
    obtain ⟨a_end, hsteps, hpc_end, hrel_end, _⟩ := ih hrel1 hao_cond hmatch hcov (hmid_iff.mpr hmid_inv)
    have hns := hcode_stop hrel hnostub hin
    have hst := (hstep_code hrel hin hdec).trans hx
    refine ⟨a_end, ?_, hpc_end, hrel_end, by omega⟩
    have hsub : ao.steps - ss.steps = (ao.steps - s'.steps) + 1 := by omega
    rw [hsub]; exact .succ hns hst hsteps

theorem runPrologueSpills_sound {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {entryPc : BitVec 64} {fuel : Nat}
    {ρ : SymEnv} {ss sPost : SymState} {a : A64.State}
    (hOk : L.Ok c) (hmute : Mac.Mute L c)
    (hsp_var : ρ.vars spVarId = L.entrySp)
    (hfp_var : L.frameMode ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hthr : Homes L ρ.vars)
    (hrel : A64FrameRel L c spVarId fpVarId initRegs ρ ss a)
    (hmem0 : ss.memId = 0)
    (hw_empty : SymWriteIr ss.writes = [])
    (hr_empty : ss.reads = [])
    (hrun : runPrologueSpills c L.frameMode spVarId fpVarId initRegs entryPc fuel ss = .ok sPost) :
    ∃ (k : Nat) (aPost : A64.State),
      A64StepsUntil (fun _ => False) k a aPost ∧
      A64FrameRel L c spVarId fpVarId initRegs ρ sPost aPost ∧
      sPost.pc = entryPc ∧
      sPost.memId = 0 ∧
      SymWriteIr sPost.writes = [] ∧
      sPost.reads = [] ∧
      sPost.sp = ss.sp ∧
      sPost.regs ⟨29, by decide⟩ = ss.regs ⟨29, by decide⟩ ∧
      sPost.regs ⟨30, by decide⟩ = ss.regs ⟨30, by decide⟩ := by
  induction fuel generalizing ss a with
  | zero =>
    unfold runPrologueSpills at hrun
    by_cases hne : (ss.pc != entryPc) = true
    · simp [hne] at hrun
    · simp [hne] at hrun; subst hrun
      have heq : ss.pc = entryPc := by
        cases h : (ss.pc == entryPc)
        · simp [bne, h] at hne
        · exact eq_of_beq h
      exact ⟨0, a, .zero, hrel, heq, hmem0, hw_empty, hr_empty, rfl, rfl, rfl⟩
  | succ n ih =>
    unfold runPrologueSpills at hrun
    by_cases heq : (ss.pc == entryPc) = true
    · rw [ite_eq_left heq] at hrun; simp only [Except.ok.injEq] at hrun; subst hrun
      exact ⟨0, a, .zero, hrel, eq_of_beq heq, hmem0, hw_empty, hr_empty, rfl, rfl, rfl⟩
    rw [ite_eq_right heq] at hrun
    by_cases hin : c.inBounds ss.pc 4 = true
    · simp only [hin, Bool.not_true, Bool.false_eq_true, ite_false] at hrun
      cases hdec : c.decodeAt ss.pc with
      | none => rw [hdec] at hrun; cases hrun
      | some p =>
        obtain ⟨w, instr⟩ := p; rw [hdec] at hrun; dsimp only at hrun
        by_cases hal_i : isAllowedPrologueSetup instr = true
        · simp only [hal_i, Bool.not_true, Bool.false_eq_true, ite_false] at hrun
          cases hs : symStepA64 L.frameMode spVarId fpVarId initRegs ss w instr with
          | error _ => rw [hs] at hrun; cases hrun
          | ok st =>
            rw [hs] at hrun
            cases st with
            | next s' =>
              by_cases hm_ok : s'.memId = ss.memId
              · by_cases hsp_ok : s'.sp = ss.sp
                · by_cases hfp_ok : s'.regs ⟨29, by decide⟩ = ss.regs ⟨29, by decide⟩
                  · by_cases hlr_ok : s'.regs ⟨30, by decide⟩ = ss.regs ⟨30, by decide⟩
                    · have hm_eq := hm_ok; have hsp_eq := hsp_ok; have hfp_eq := hfp_ok; have hlr_eq := hlr_ok
                      simp only [hm_ok, hsp_ok, hfp_ok, hlr_ok, beq_self_eq_true, Bool.and_self,
                        Bool.not_true, Bool.false_eq_true, ite_false, bne_self_eq_false, Bool.or_false] at hrun
                      have hdec_w : A64.decode w = some instr := by
                        unfold Code.decodeAt at hdec
                        cases hr : c.readU32 ss.pc with
                        | none => rw [hr] at hdec; cases hdec
                        | some w' =>
                          rw [hr] at hdec; dsimp only [Bind.bind, Option.bind] at hdec
                          cases hd' : A64.decode w' with
                          | none => rw [hd'] at hdec; cases hdec
                          | some i' =>
                            rw [hd'] at hdec; simp only [Pure.pure, Option.some.injEq, Prod.mk.injEq] at hdec
                            rw [← hdec.1, ← hdec.2]; exact hd'
                      have hmid_inv : ss.memId = (SymWriteIr ss.writes).length := by rw [hmem0, hw_empty]; rfl
                      have ⟨_, hmid_iff, _, _⟩ := symStepA64_writes_monotone hs (.inl rfl)
                      have hlen' : (SymWriteIr s'.writes).length = 0 := by
                        have := hmid_iff.mpr hmid_inv; rw [hm_eq, hmem0] at this; exact this.symm
                      have hw' : SymWriteIr s'.writes = [] := List.eq_nil_of_length_eq_zero hlen'
                      have hreads_eq : s'.reads = ss.reads := by
                        unfold symStepA64 at hs
                        cases instr with
                        | hint k => cases k <;> simp [isAllowedPrologueSetup, isLeafA64Instr] at hal_i hs; subst hs; rfl
                        | str mw rt addr =>
                          simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hs
                          cases hev : symEvalAddr ss mw addr with
                          | error _ => rw [hev] at hs; cases hs
                          | ok q =>
                            obtain ⟨eff, wb⟩ := q; rw [hev] at hs; dsimp only at hs
                            split at hs
                            · cases hs
                            · split at hs
                              · cases hs
                              · simp only [Except.ok.injEq, SymA64Step.next.injEq] at hs
                                subst hs; exact symApplyWb_reads_eq ss wb
                        | stp wd rt1 rt2 addr =>
                          simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hs
                          cases addr with
                          | off base imm7 =>
                            dsimp only [symEvalPairAddr, wbHasAlias, symApplyWb] at hs
                            simp only [Bool.or_self, Bool.false_eq_true, ite_false] at hs
                            split at hs
                            · split at hs
                              · cases hs
                              · simp only [Except.ok.injEq, SymA64Step.next.injEq] at hs
                                subst hs; rfl
                            · cases hs
                            · cases hs
                          | _ => simp [isAllowedPrologueSetup] at hal_i
                        | logicReg _ _ _ _ _ _ _ | addSubImm _ _ _ _ _ _ =>
                          simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false,
                            Except.ok.injEq, SymA64Step.next.injEq] at hs
                          subst hs
                          simp only [SymState.advance, reads_writeGpr_eq, reads_writeGprSp_eq]
                          repeat' (first | split | simp only [reads_writeGpr_eq, reads_writeGprSp_eq])
                        | bitfield _ _ _ _ _ _ _ =>
                          simp only [isLeafA64Instr, Bool.not_true, Bool.false_eq_true, ite_false] at hs
                          split at hs
                          · cases hs
                          · split at hs
                            · cases hs
                            · simp only [Except.ok.injEq, SymA64Step.next.injEq] at hs
                              subst hs; exact reads_writeGpr_eq ss _ _ _
                        | _ => simp [isAllowedPrologueSetup] at hal_i
                      have hreads_sub_nil : ∀ r ∈ s'.reads, r ∈ ss.reads := fun r hr => by rw [← hreads_eq]; exact hr
                      have hms_empty : MemIrStepOk L ρ [] [] :=
                        ⟨fun k hk => by simp at hk, fun k hk => by simp at hk,
                         fun k hk => by simp at hk, fun r hr => by simp at hr, hthr⟩
                      have hmatch_empty : writeListsEq s'.writes [] = true := by
                        unfold writeListsEq; simp [show s'.writes.filter (fun w => w.space == .irMem) = [] from hw']
                      have hcov_empty : readsCovered s'.reads [] = true := by
                        rw [hreads_eq, hr_empty]; rfl
                      have hread_empty : ∀ r ∈ s'.reads, r ∈ ([] : List SymRead) := fun r hr => by
                        have hcov_e := hcov_empty
                        unfold readsCovered at hcov_e
                        have := List.all_eq_true.mp hcov_e r hr
                        simp at this
                      obtain ⟨a1, hx, hrel1, _⟩ := symStepA64_next_sound hdec_w hOk hsp_var hfp_var hrel hs
                        hms_empty (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
                        hmatch_empty hcov_empty ⟨[], by simp [SymWriteIr]⟩ (fun _ h => h) hmid_inv (hmute.at hdec)
                      have hpc_al : a.pc.toNat % 4 = 0 := by
                        rw [hrel.1]; unfold Code.decodeAt Code.readU32 at hdec
                        by_cases hm : (ss.pc.toNat % 4 != 0) = true
                        · simp [hm] at hdec
                        · cases h : (ss.pc.toNat % 4 == 0)
                          · simp [bne, h] at hm
                          · exact eq_of_beq h
                      have hst := (code_step_eq_execInstr hrel.2.2.2.2.2.1 hpc_al (by rw [hrel.1]; exact hin) (by rw [hrel.1]; exact hdec)).trans hx
                      obtain ⟨k, aPost, hsteps, hrelP, hpcP, hmemP, hwP, hrP, hspP, hfpP, hlrP⟩ :=
                        ih hrel1 (hm_eq.trans hmem0) hw' (hreads_eq.trans hr_empty) hrun
                      exact ⟨k + 1, aPost, .succ (fun f => f) hst hsteps, hrelP, hpcP, hmemP, hwP, hrP,
                        hspP.trans hsp_eq, hfpP.trans hfp_eq, hlrP.trans hlr_eq⟩
                    · dsimp only at hrun; rw [if_neg (by intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hlr_ok h.2)] at hrun; cases hrun
                  · dsimp only at hrun; rw [if_neg (by intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hfp_ok h.1.2)] at hrun; cases hrun
                · dsimp only at hrun; rw [if_neg (by intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hsp_ok h.1.1.2)] at hrun; cases hrun
              · dsimp only at hrun; rw [if_neg (by intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hm_ok h.1.1.1)] at hrun; cases hrun
            | _ => cases hrun
        · simp [hal_i] at hrun
    · simp [hin] at hrun

private theorem evalMovImmW_step (a : A64.State) (w : BitVec 32) (instr : A64.Instr)
    (cur : Option (BitVec 32)) (rd : A64.Reg) (nv : BitVec 32)
    (happ : applyMovImmW cur instr = some (rd, nv))
    (hcur : ∀ pv, cur = some pv → (a.readGpr rd .w).setWidth 32 = pv)
    (hcur_rd : rd = 0#5 ∨ rd = 1#5) :
    isMovImmW01 instr = true ∧
    ∃ a', A64.execInstr a w instr = .next a' ∧
      a'.pc = a.pc + 4#64 ∧
      a'.readGpr rd .w = nv.setWidth 64 ∧
      (∀ r : A64.Reg, r ≠ rd → r.toNat < 31 → a'.readGpr r .w = a.readGpr r .w) := by
  cases instr with
  | movWide op wd rd' imm16 hw =>
    cases wd <;> simp [applyMovImmW] at happ
    obtain ⟨h01, happ'⟩ := happ
    have h01' : rd' = 0#5 ∨ rd' = 1#5 := by
      by_cases h0 : rd' = 0#5
      · exact Or.inl h0
      · exact Or.inr (h01 h0)
    have hneq : (rd' != 0#5 && rd' != 1#5) = false := by
      rcases h01' with rfl | rfl <;> rfl
    have hrd_eq : rd' = rd := by cases op <;> (try cases cur) <;> simp_all
    subst hrd_eq
    have his : isMovImmW01 (.movWide op .w rd' imm16 hw) = true := by
      unfold isMovImmW01; rcases h01' with rfl | rfl <;> rfl
    have hlt : rd'.toNat < 31 := by rcases h01' with rfl | rfl <;> decide
    refine ⟨his, ?_⟩
    cases op with
    | movz =>
      simp only [Option.some.injEq, Prod.mk.injEq] at happ'
      have hnv : nv = imm16.setWidth 32 <<< (hw.toNat * 16) := happ'.2.symm
      subst hnv
      let sh := hw.toNat * 16
      let res := A64.State.maskWidth .w (imm16.setWidth 64 <<< sh)
      refine ⟨A64.advance (a.writeGpr rd' .w res), rfl, ?_, ?_, ?_⟩
      · unfold A64.advance A64.State.setPc A64.State.writeGpr; simp [hlt]
      · unfold A64.advance A64.State.setPc A64.State.writeGpr A64.State.readGpr
        simp only [hlt, dite_true, res, A64.State.maskWidth]
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
        by_cases h32 : i < 32
        · by_cases hsh : i < hw.toNat * 16 <;> simp [sh, h32, hsh, show i < 64 by omega, show i - hw.toNat * 16 < 32 by omega]
        · simp [sh, h32]
      · intro r hrne hrlt
        unfold A64.advance A64.State.setPc A64.State.writeGpr A64.State.readGpr
        have hne_val : r.toNat ≠ rd'.toNat := fun he => hrne (BitVec.eq_of_toNat_eq he)
        simp [hlt, hrlt, hne_val]
    | movn =>
      simp only [Option.some.injEq, Prod.mk.injEq] at happ'
      have hnv : nv = ~~~(imm16.setWidth 32 <<< (hw.toNat * 16)) := happ'.2.symm
      subst hnv
      let sh := hw.toNat * 16
      let res := A64.State.maskWidth .w (~~~(imm16.setWidth 64 <<< sh))
      refine ⟨A64.advance (a.writeGpr rd' .w res), rfl, ?_, ?_, ?_⟩
      · unfold A64.advance A64.State.setPc A64.State.writeGpr; simp [hlt]
      · unfold A64.advance A64.State.setPc A64.State.writeGpr A64.State.readGpr
        simp only [hlt, dite_true, res, A64.State.maskWidth]
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
        by_cases h32 : i < 32
        · by_cases hsh : i < hw.toNat * 16 <;> simp [sh, h32, hsh, show i < 64 by omega, show i - hw.toNat * 16 < 32 by omega]
        · simp [sh, h32]
      · intro r hrne hrlt
        unfold A64.advance A64.State.setPc A64.State.writeGpr A64.State.readGpr
        have hne_val : r.toNat ≠ rd'.toNat := fun he => hrne (BitVec.eq_of_toNat_eq he)
        simp [hlt, hrlt, hne_val]
    | movk =>
      cases cur with
      | none => cases happ'
      | some pv =>
        simp only [Option.some.injEq, Prod.mk.injEq] at happ'
        have hnv : nv = (pv &&& ~~~(0xffff#32 <<< (hw.toNat * 16))) ||| (imm16.setWidth 32 <<< (hw.toNat * 16)) := happ'.2.symm
        subst hnv
        have hpv := hcur pv rfl
        let sh := hw.toNat * 16
        let res := A64.State.maskWidth .w ((a.readGpr rd' .w &&& ~~~(0xffff#64 <<< sh)) ||| (imm16.setWidth 64 <<< sh))
        refine ⟨A64.advance (a.writeGpr rd' .w res), rfl, ?_, ?_, ?_⟩
        · unfold A64.advance A64.State.setPc A64.State.writeGpr; simp [hlt]
        · unfold A64.advance A64.State.setPc A64.State.writeGpr A64.State.readGpr
          simp only [hlt, dite_true, res, A64.State.maskWidth]
          unfold A64.State.readGpr at hpv
          simp only [hlt, dite_true, A64.State.maskWidth] at hpv
          rw [← hpv]
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
          unfold A64.State.readGpr
          simp only [hlt, dite_true, A64.State.maskWidth]
          have h65 : ∀ j : Nat, j < 32 → (65535#64).getLsbD j = (65535#32).getLsbD j := fun j hj => by
            simp [BitVec.getLsbD, hj, show j < 64 by omega]
          by_cases h32 : i < 32
          · by_cases hsh : i < hw.toNat * 16
            · simp [sh, h32, hsh, show i < 64 by omega]
            · simp [sh, h32, hsh, show i < 64 by omega, show i - hw.toNat * 16 < 32 by omega, show i - hw.toNat * 16 < 64 by omega, h65]
          · simp [sh, h32]
        · intro r hrne hrlt
          unfold A64.advance A64.State.setPc A64.State.writeGpr A64.State.readGpr
          have hne_val : r.toNat ≠ rd'.toNat := fun he => hrne (BitVec.eq_of_toNat_eq he)
          simp [hlt, hrlt, hne_val]
  | logicImm op wd rd' rn n immr imms =>
    cases op <;> cases wd <;> simp [applyMovImmW] at happ
    obtain ⟨⟨h01, hzr⟩, happ'⟩ := happ
    cases hdm : A64.decodeBitMasks n imms immr true .w with
    | none => rw [hdm] at happ'; cases happ'
    | some p =>
      rw [hdm] at happ'; simp only [Option.some.injEq, Prod.mk.injEq] at happ'
      obtain ⟨rfl, rfl⟩ := happ'
      have h01' : rd' = 0#5 ∨ rd' = 1#5 := by
        by_cases h0 : rd' = 0#5
        · exact Or.inl h0
        · exact Or.inr (h01 h0)
      have his : isMovImmW01 (.logicImm .orr .w rd' rn n immr imms) = true := by
        unfold isMovImmW01; rw [hzr, hdm]; rcases h01' with rfl | rfl <;> rfl
      have hlt : rd'.toNat < 31 := by rcases h01' with rfl | rfl <;> decide
      have hne31 : rd' ≠ 31#5 := by rcases h01' with rfl | rfl <;> decide
      refine ⟨his, A64.advance (a.writeGprSp rd' .w (A64.State.maskWidth .w p.1)),
          by simp [A64.execInstr, hdm, hzr, A64.Reg.zr, A64.LogicOp.setsFlags, A64.evalLogic, A64.State.readGpr],
          by simp [A64.advance, A64.State.setPc, A64.State.writeGprSp, A64.State.writeGpr, hlt, hne31], ?_, ?_⟩
      · simp [A64.advance, A64.State.setPc, A64.State.writeGprSp, A64.State.writeGpr,
          A64.State.readGpr, A64.State.maskWidth, hlt, hne31]
      · intro r hrne hrlt
        have hne_val : r.toNat ≠ rd'.toNat := fun he => hrne (BitVec.eq_of_toNat_eq he)
        simp [A64.advance, A64.State.setPc, A64.State.writeGprSp, A64.State.writeGpr,
          A64.State.readGpr, hlt, hrlt, hne_val, hne31]
  | _ => simp [applyMovImmW] at happ

theorem decodeCallHandlerLoop_runMovsAndBl {c : Code} {hpc : BitVec 64} {fuel : Nat}
    {a : A64.State} {w0 w1 : Option (BitVec 32)} {k : Ir.TrapKind} {s : Nat}
    (hL : CodeLoaded c a)
    (hdec : decodeCallHandlerLoop c hpc fuel a.pc w0 w1 = some (.callHandler hpc k s))
    (hw0 : ∀ pv, w0 = some pv → (a.readGpr 0#5 .w).setWidth 32 = pv)
    (hw1 : ∀ pv, w1 = some pv → (a.readGpr 1#5 .w).setWidth 32 = pv) :
    ∃ a', runMovsAndBl fuel a = some a' ∧
      a'.pc = hpc ∧
      (a'.readGpr 0#5 .w).setWidth 32 = BitVec.ofNat 32 (trapKindCode k) ∧
      (a'.readGpr 1#5 .w).setWidth 32 = BitVec.ofNat 32 s := by
  induction fuel generalizing a w0 w1 with
  | zero => cases hdec
  | succ n ih =>
    unfold decodeCallHandlerLoop at hdec
    by_cases hin : c.inBounds a.pc 4 = true
    · simp only [hin, Bool.not_true, Bool.false_eq_true, ite_false] at hdec
      cases hd : c.decodeAt a.pc with
      | none => rw [hd] at hdec; cases hdec
      | some p =>
        obtain ⟨w, instr⟩ := p; rw [hd] at hdec
        have hpc_al : a.pc.toNat % 4 = 0 := by
          unfold Code.decodeAt Code.readU32 at hd
          by_cases hm : (a.pc.toNat % 4 != 0) = true
          · simp [hm] at hd
          · cases h : (a.pc.toNat % 4 == 0)
            · simp [bne, h] at hm
            · exact eq_of_beq h
        have hru : a.readU32 a.pc = some w := by
          unfold Code.decodeAt at hd
          cases hr : c.readU32 a.pc with
          | none => rw [hr] at hd; cases hd
          | some w' =>
            rw [hr] at hd; dsimp only [Bind.bind, Option.bind] at hd
            cases hd' : A64.decode w' with
            | none => rw [hd'] at hd; cases hd
            | some i' =>
              rw [hd'] at hd; simp only [Pure.pure, Option.some.injEq, Prod.mk.injEq] at hd
              rw [← hd.1]; exact (code_readU32_eq_state hL hpc_al hin).trans hr
        have hdw : A64.decode w = some instr := by
          unfold Code.decodeAt at hd
          cases hr : c.readU32 a.pc with
          | none => rw [hr] at hd; cases hd
          | some w' =>
            rw [hr] at hd; dsimp only [Bind.bind, Option.bind] at hd
            cases hd' : A64.decode w' with
            | none => rw [hd'] at hd; cases hd
            | some i' =>
              rw [hd'] at hd; simp only [Pure.pure, Option.some.injEq, Prod.mk.injEq] at hd
              rw [← hd.1, ← hd.2]; exact hd'
        have hal4 : A64.isAligned a.pc 4 = true := by
          unfold A64.isAligned; simp [hpc_al]
        by_cases hbl : ∃ imm26, instr = .bl imm26
        · obtain ⟨imm26, rfl⟩ := hbl
          by_cases ht : (a.pc + (imm26.signExtend 64 <<< 2) != hpc) = true
          · simp [ht] at hdec
          simp only [ht, Bool.false_eq_true, ite_false] at hdec
          have htarget : a.pc + (imm26.signExtend 64 <<< 2) = hpc := by
            cases h : (a.pc + (imm26.signExtend 64 <<< 2) == hpc)
            · simp [bne, h] at ht
            · exact eq_of_beq h
          cases w0 with
          | none => cases hdec
          | some kBv =>
            cases w1 with
            | none => cases hdec
            | some sBv =>
              dsimp only at hdec
              cases hk : trapKindOfCode kBv.toNat with
              | none => rw [hk] at hdec; cases hdec
              | some k' =>
                rw [hk] at hdec
                simp only [Option.some.injEq, TrapStub.callHandler.injEq] at hdec
                obtain ⟨_, rfl, rfl⟩ := hdec
                refine ⟨(a.writeGpr A64.Reg.lr .x (a.pc + 4#64)).setPc (a.pc + (imm26.signExtend 64 <<< 2)),
                  ?_, by simpa [A64.State.setPc, A64.State.writeGpr] using htarget, ?_, ?_⟩
                · unfold runMovsAndBl; simp [hal4, hru, hdw, A64.execInstr]
                · have h0 := hw0 kBv rfl
                  have hkb : kBv = BitVec.ofNat 32 (trapKindCode k') := by
                    unfold trapKindOfCode at hk
                    split at hk <;> cases hk <;> (apply BitVec.eq_of_toNat_eq; simp [trapKindCode, *])
                  rw [← hkb]
                  simpa [A64.State.setPc, A64.State.writeGpr, A64.State.readGpr, A64.Reg.lr] using h0
                · have h1 := hw1 sBv rfl
                  have hsb : sBv = BitVec.ofNat 32 sBv.toNat := by apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt sBv.isLt]
                  rw [← hsb]
                  simpa [A64.State.setPc, A64.State.writeGpr, A64.State.readGpr, A64.Reg.lr] using h1
        · have hstep_info : ∃ rd nv, (rd = 0#5 ∨ rd = 1#5) ∧
              applyMovImmW (if rd == 0#5 then w0 else if rd == 1#5 then w1 else none) instr = some (rd, nv) ∧
              decodeCallHandlerLoop c hpc n (a.pc + 4#64)
                (if rd == 0#5 then some nv else w0) (if rd == 1#5 then some nv else w1) = some (.callHandler hpc k s) := by
            cases instr with
            | movWide op wd rd imm16 hw =>
              simp only at hdec
              cases wd
              · cases happ : applyMovImmW (if rd == 0#5 then w0 else if rd == 1#5 then w1 else none) (.movWide op .w rd imm16 hw) with
                | none => simp only [happ] at hdec; cases hdec
                | some p =>
                  simp only [happ] at hdec
                  have hinfo : (rd = 0#5 ∨ rd = 1#5) ∧ p.1 = rd := by
                    cases op with
                    | movz | movn =>
                      simp only [applyMovImmW] at happ
                      split at happ
                      · cases happ
                      · rename_i hneg
                        simp only [Option.some.injEq] at happ
                        have h01' : rd = 0#5 ∨ rd = 1#5 := by
                          by_cases h0 : rd = 0#5
                          · exact Or.inl h0
                          · exact Or.inr (by simp [h0] at hneg; exact hneg)
                        exact ⟨h01', by rw [← happ]⟩
                    | movk =>
                      simp only [applyMovImmW] at happ
                      split at happ
                      · cases happ
                      · rename_i hneg
                        cases hcur_opt : (if rd == 0#5 then w0 else if rd == 1#5 then w1 else none) with
                        | none => rw [hcur_opt] at happ; cases happ
                        | some pv =>
                          rw [hcur_opt] at happ; simp only [Option.some.injEq] at happ
                          have h01' : rd = 0#5 ∨ rd = 1#5 := by
                            by_cases h0 : rd = 0#5
                            · exact Or.inl h0
                            · exact Or.inr (by simp [h0] at hneg; exact hneg)
                          exact ⟨h01', by rw [← happ]⟩
                  obtain ⟨h01, hp1⟩ := hinfo
                  refine ⟨rd, p.2, h01, by rw [show p = (rd, p.2) from Prod.ext hp1 rfl] at happ; exact happ, by rw [hp1] at hdec; exact hdec⟩
              · cases hdec
            | logicImm op wd rd rn nb immr imms =>
              simp only at hdec
              cases op <;> cases wd <;> (try cases hdec)
              cases happ : applyMovImmW (if rd == 0#5 then w0 else if rd == 1#5 then w1 else none) (.logicImm .orr .w rd rn nb immr imms) with
              | none => simp only [happ] at hdec; cases hdec
              | some p =>
                simp only [happ] at hdec
                have hinfo : (rd = 0#5 ∨ rd = 1#5) ∧ p.1 = rd := by
                  simp only [applyMovImmW] at happ
                  split at happ
                  · cases happ
                  · cases hdm : A64.decodeBitMasks nb imms immr true .w with
                    | none => rw [hdm] at happ; cases happ
                    | some q =>
                      rw [hdm] at happ; simp only [Option.some.injEq] at happ
                      rename_i hneg
                      have h01' : rd = 0#5 ∨ rd = 1#5 := by
                        by_cases h0 : rd = 0#5
                        · exact Or.inl h0
                        · exact Or.inr (by simp [h0] at hneg; exact hneg.1)
                      exact ⟨h01', by rw [← happ]⟩
                obtain ⟨h01, hp1⟩ := hinfo
                refine ⟨rd, p.2, h01, by rw [show p = (rd, p.2) from Prod.ext hp1 rfl] at happ; exact happ, by rw [hp1] at hdec; exact hdec⟩
            | bl imm26 => exact absurd ⟨imm26, rfl⟩ hbl
            | _ => simp only at hdec; cases hdec
          obtain ⟨rd, nv, h01, happ, htail⟩ := hstep_info
          have hcur : ∀ pv, (if rd == 0#5 then w0 else if rd == 1#5 then w1 else none) = some pv →
              (a.readGpr rd .w).setWidth 32 = pv := by
            intro pv hp; rcases h01 with rfl | rfl
            · simp at hp; exact hw0 pv hp
            · simp at hp; exact hw1 pv hp
          obtain ⟨his, a1, hx, hpc1, hreg1, hoth1⟩ := evalMovImmW_step a w instr _ rd nv happ hcur h01
          have hL1 : CodeLoaded c a1 := by
            intro i hi; rw [← hL i hi]
            cases instr with
            | movWide op wd _ _ _ =>
              cases wd <;> simp [isMovImmW01] at his
              cases op <;> (simp [A64.execInstr] at hx; subst hx; simp only [A64.advance, A64.State.setPc, A64.State.writeGpr]; split <;> rfl)
            | logicImm op wd _ rn _ _ _ =>
              cases op <;> cases wd <;> simp [isMovImmW01] at his
              simp only [A64.execInstr, his.2] at hx
              cases hdm : A64.decodeBitMasks _ _ _ true .w <;> rw [hdm] at hx
              · cases hx
              · dsimp only at hx; cases hx
                simp only [A64.advance, A64.State.setPc, A64.State.writeGprSp, A64.State.writeGpr]
                repeat' (first | split | rfl)
            | _ => simp [isMovImmW01] at his
          have hw0' : ∀ pv, (if rd == 0#5 then some nv else w0) = some pv → (a1.readGpr 0#5 .w).setWidth 32 = pv := by
            intro pv hp; rcases h01 with rfl | rfl
            · simp at hp; subst hp; rw [hreg1]; apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt nv.isLt]
            · simp at hp; rw [hoth1 0#5 (by decide) (by decide)]; exact hw0 pv hp
          have hw1' : ∀ pv, (if rd == 1#5 then some nv else w1) = some pv → (a1.readGpr 1#5 .w).setWidth 32 = pv := by
            intro pv hp; rcases h01 with rfl | rfl
            · simp at hp; rw [hoth1 1#5 (by decide) (by decide)]; exact hw1 pv hp
            · simp at hp; subst hp; rw [hreg1]; apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt nv.isLt]
          obtain ⟨a_end, hrun_end, hpc_end, hk_end, hs_end⟩ := ih hL1 (by rw [hpc1]; exact htail) hw0' hw1'
          refine ⟨a_end, ?_, hpc_end, hk_end, hs_end⟩
          unfold runMovsAndBl
          simp only [hal4, hru, hdw, Bool.not_true, Bool.false_eq_true, ite_false]
          cases instr with
          | bl imm26 => exact absurd ⟨imm26, rfl⟩ hbl
          | _ => simp [his, hx, hrun_end]
    · simp [hin] at hdec

theorem runTrapStub_callHandler_sound {L : Layout} {c : Code} {tenv : TrapEnv}
    {a0 a : A64.State} {m' : Ir.Mem} {stubPc hpc : BitVec 64} {k : Ir.TrapKind} {sNat : Nat}
    (hdec : decodeTrapStub c tenv stubPc = some (.callHandler hpc k sNat))
    (ha_pc : a.pc = stubPc)
    (hs_lt : sNat < 2 ^ 32)
    (hsp : (L.entrySp.toNat : Int) + L.frameMode.bodySpDelta = (a.sp.toNat : Int))
    (hcs : CalleeSavedTrapOk L a0 a)
    (hmOk : m'.Ok) (hdisj : DisjointMem L m')
    (hL : CodeLoaded c a) (hMT : CodeMatchesText c m')
    (hFM : FrameMapped L a) (hMA : MemAgree m' a) :
    ∃ aTerm,
      runTrapStub c tenv stubPc a = some aTerm ∧
      TrapRel tenv L c a0 k (some sNat) m' aTerm := by
  have hch_inv : tenv.handlerPc = some hpc ∧
      decodeCallHandlerLoop c hpc maxStubMovs stubPc none none = some (.callHandler hpc k sNat) := by
    unfold decodeTrapStub at hdec
    by_cases hbad : (stubPc.toNat % 4 != 0 || !c.inBounds stubPc 4) = true
    · simp [hbad] at hdec
    simp only [hbad, Bool.false_eq_true, ite_false] at hdec
    cases hd : c.decodeAt stubPc with
    | none => rw [hd] at hdec; cases hdec
    | some p =>
      obtain ⟨ws, instrs⟩ := p
      rw [hd] at hdec
      cases instrs with
      | brk imm =>
        simp only at hdec
        by_cases h1 : imm.toNat < 0x100
        · rw [if_pos h1] at hdec; cases hdec
        rw [if_neg h1] at hdec
        cases ht : trapKindOfCode (imm.toNat - 0x100) with
        | none => rw [ht] at hdec; cases hdec
        | some k' =>
          rw [ht] at hdec
          cases hs' : tenv.siteAt stubPc with
          | none => rw [hs'] at hdec; cases hdec
          | some q =>
            rw [hs'] at hdec
            dsimp only at hdec
            split at hdec <;> cases hdec
      | udf imm =>
        simp only at hdec
        by_cases h1 : (imm != 0#16) = true
        · rw [if_pos h1] at hdec; cases hdec
        rw [if_neg h1] at hdec
        cases hs' : tenv.siteAt stubPc with
        | none => rw [hs'] at hdec; cases hdec
        | some q => rw [hs'] at hdec; cases hdec
      | _ =>
        dsimp only at hdec
        cases hhp : tenv.handlerPc with
        | none => rw [hhp] at hdec; cases hdec
        | some hpc' =>
          rw [hhp] at hdec; dsimp only at hdec
          by_cases hba : c.inBounds hpc' 1 = true
          · rw [if_pos hba] at hdec; cases hdec
          · rw [if_neg hba] at hdec
            obtain ⟨k', s', heq⟩ := decodeCallHandlerLoop_eq_some hdec
            cases heq
            exact ⟨rfl, hdec⟩
  have hhpc : tenv.handlerPc = some hpc := hch_inv.1
  have hloop : decodeCallHandlerLoop c hpc maxStubMovs a.pc none none = some (.callHandler hpc k sNat) := by
    rw [ha_pc]; exact hch_inv.2
  obtain ⟨a', hrun, hpc', hk', hs'⟩ := decodeCallHandlerLoop_runMovsAndBl hL hloop
    (fun _ h => by cases h) (fun _ h => by cases h)
  have hsp' : a'.sp = a.sp := runMovsAndBl_preserves_sp _ _ _ hrun
  have hmem' : a'.mem = a.mem := runMovsAndBl_preserves_mem _ _ _ hrun
  have hcs' : CalleeSavedTrapOk L a0 a' := by
    intro r hr
    have hprev := hcs r hr
    have hr_not01 : r.toNat ≠ 0 ∧ r.toNat ≠ 1 ∧ r.toNat ≠ 30 := by
      simp [calleeSavedNoLr] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hr_lt : r.toNat < 31 := by
      simp [calleeSavedNoLr] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hreq : readReg a' r = readReg a r := by
      unfold readReg A64.State.readGpr
      simp only [hr_lt, dite_true]
      rw [runMovsAndBl_preserves_other_gpr _ _ _ ⟨r.toNat, hr_lt⟩ hr_not01.1 hr_not01.2.1 hr_not01.2.2 hrun]
    have hfp_eq : a'.readU64 L.savedFpAddr = a.readU64 L.savedFpAddr := by
      unfold A64.State.readU64 A64.State.readU32; simp only [hmem']
    cases hfm : L.frameMode
    · rw [hfm] at hprev; rwa [hreq]
    · rw [hfm] at hprev
      by_cases hfp : (r == A64.Reg.fp) = true
      · simp only [hfp, ite_true] at hprev ⊢
        rw [hfp_eq, show readReg a' A64.Reg.fp = readReg a A64.Reg.fp from by
          have : r = A64.Reg.fp := eq_of_beq hfp; subst this; exact hreq]
        exact hprev
      · simp only [hfp, Bool.false_eq_true, ite_false] at hprev ⊢
        rw [hreq]
        refine hprev.imp id fun ⟨addr, h1, h2⟩ => ⟨addr, h1, ?_⟩
        rw [← h2]
        unfold A64.State.readU64 A64.State.readU32
        simp only [hmem']
  have hL' : CodeLoaded c a' := fun i hi => by rw [hmem']; exact hL i hi
  have hFM' : FrameMapped L a' := ⟨fun i hi => by rw [hmem']; exact hFM i hi,
    by rw [runMovsAndBl_preserves_sysregs _ _ _ hrun]; exact hFM.block⟩
  have hMA' : MemAgree m' a' := fun r hr i hi => by simp only [hmem']; exact hMA r hr i hi
  let kBv := (a'.readGpr 0#5 .w).setWidth 32
  let sBv := (a'.readGpr 1#5 .w).setWidth 32
  refine ⟨.callTrap hpc kBv sBv a', ?_, hmOk, hdisj, hhpc, hpc', hk', ?_, ?_, by rw [hsp']; exact hsp, hcs', ⟨sNat, rfl, hs_lt, hs'⟩, hL', hMT, hFM', hMA'⟩
  · unfold runTrapStub
    rw [if_neg (by simp [ha_pc]), hdec]
    dsimp only
    rw [hrun]
    dsimp only
    simp [hpc', kBv, sBv]
  · change a'.readGpr 0#5 .w = ((a'.readGpr 0#5 .w).setWidth 32).setWidth 64
    unfold A64.State.readGpr; simp only [show (0#5 : A64.Reg).toNat < 31 by decide, dite_true, A64.State.maskWidth]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · change a'.readGpr 1#5 .w = ((a'.readGpr 1#5 .w).setWidth 32).setWidth 64
    unfold A64.State.readGpr; simp only [show (1#5 : A64.Reg).toNat < 31 by decide, dite_true, A64.State.maskWidth]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

end A64Leaf
