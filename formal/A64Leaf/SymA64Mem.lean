import A64Leaf.SymA64Pure

set_option autoImplicit false

namespace A64Leaf

def SymWriteIr (ws : List SymWrite) : List SymWrite :=
  ws.filter (fun w => w.space == .irMem)

theorem symWriteIr_cons_frame (w : SymWrite) (ws : List SymWrite) (h : w.space = .frame) :
    SymWriteIr (w :: ws) = SymWriteIr ws := by
  simp [SymWriteIr, h]

theorem symWriteIr_cons_irMem (w : SymWrite) (ws : List SymWrite) (h : w.space = .irMem) :
    SymWriteIr (w :: ws) = w :: SymWriteIr ws := by
  simp [SymWriteIr, h]

theorem span_disjoint_ne {s1 s2 : Span} {x y : BitVec 64}
    (hdisj : Span.disjoint s1 s2 = true)
    (h1 : s1.contains x 1 = true) (h2 : s2.contains y 1 = true) : x ≠ y := by
  intro heq; subst heq
  unfold Span.disjoint at hdisj
  unfold Span.contains at h1 h2
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hdisj h1 h2
  omega

theorem layoutOk_codeSpan {L : Layout} {c : Code} (h : L.Ok c) :
    L.codeSpan = ⟨c.base, c.size⟩ := h.1

theorem layoutOk_code_fits {L : Layout} {c : Code} (h : L.Ok c) :
    L.codeSpan.fits64 = true := h.2.2.1

theorem layoutOk_frame_fits {L : Layout} {c : Code} (h : L.Ok c) :
    L.frameSpan.fits64 = true := h.2.2.2.1

theorem layoutOk_code_frame_disj {L : Layout} {c : Code} (h : L.Ok c) :
    L.codeSpan.disjoint L.frameSpan = true := h.2.2.2.2.2.1

theorem layoutOk_sp_align16 {L : Layout} {c : Code} (h : L.Ok c) :
    L.entrySp.toNat % 16 = 0 := h.2.2.2.2.2.2.2.2.1

theorem layoutOk_leaf_props {L : Layout} {c : Code} {locals : Nat}
    (h : L.Ok c) (hfm : L.frameMode = .leafFrame locals) :
    locals % 16 = 0 ∧
    locals ≤ 4096 ∧
    L.frameSpan.size = 16 + locals ∧
    L.frameSpan.base.toNat + 16 + locals = L.entrySp.toNat ∧
    16 + locals ≤ L.entrySp.toNat := by
  have hm := h.2.2.2.2.2.2.2.2.2.2
  rw [hfm] at hm
  exact hm

theorem localsSpan_sub_frameSpan_ok {L : Layout} {c : Code} {addr : BitVec 64} {n : Nat}
    (hOk : L.Ok c) (h : L.localsSpan.contains addr n = true) :
    L.frameSpan.contains addr n = true := by
  unfold Span.contains Layout.localsSpan at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have hle : L.frameMode.locals ≤ L.frameSpan.size := by
    cases hfm : L.frameMode with
    | frameless => simp [FrameMode.locals]
    | leafFrame l =>
      have hp := layoutOk_leaf_props hOk hfm
      simp [FrameMode.locals, hp.2.2.1]
  omega

theorem codeSpan_contains_byte {L : Layout} {c : Code} (hOk : L.Ok c)
    {i : Nat} (hi : i < c.size) :
    L.codeSpan.contains (c.base + BitVec.ofNat 64 i) 1 = true := by
  have hcs := layoutOk_codeSpan hOk
  have hcf := layoutOk_code_fits hOk
  rw [hcs] at hcf ⊢
  unfold Span.fits64 at hcf
  unfold Span.contains
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hcf ⊢
  have hto : (c.base + BitVec.ofNat 64 i).toNat = c.base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hto]; omega

theorem frame_contains_byte_of_range {L : Layout} {c : Code} {addr : BitVec 64} {n j : Nat}
    (hOk : L.Ok c) (h : L.frameSpan.contains addr n = true) (hj : j < n) :
    L.frameSpan.contains (addr + BitVec.ofNat 64 j) 1 = true := by
  have _ := hOk
  unfold Span.contains at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have hto : (addr + BitVec.ofNat 64 j).toNat = addr.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hto]; omega

theorem locals_contains_byte_of_range {L : Layout} {c : Code} {addr : BitVec 64} {n j : Nat}
    (hOk : L.Ok c) (h : L.localsSpan.contains addr n = true) (hj : j < n) :
    L.localsSpan.contains (addr + BitVec.ofNat 64 j) 1 = true := by
  have _ := hOk
  unfold Span.contains Layout.localsSpan at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have hto : (addr + BitVec.ofNat 64 j).toNat = addr.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hto]; omega

theorem savedFp_not_in_locals {L : Layout} {c : Code} {locals k : Nat}
    (hOk : L.Ok c) (hfm : L.frameMode = .leafFrame locals) (hk : k < 8) :
    L.localsSpan.contains (L.savedFpAddr + BitVec.ofNat 64 k) 1 = false := by
  have hp := layoutOk_leaf_props hOk hfm
  have hff := layoutOk_frame_fits hOk
  unfold Span.fits64 at hff
  unfold Span.contains Layout.localsSpan Layout.savedFpAddr
  rw [hfm]
  simp only [FrameMode.locals, decide_eq_true_eq] at hff ⊢
  have hto : (L.frameSpan.base + BitVec.ofNat 64 locals + BitVec.ofNat 64 k).toNat =
      L.frameSpan.base.toNat + locals + k := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simp only [hto, show ¬(L.frameSpan.base.toNat + locals + k + 1 ≤ L.frameSpan.base.toNat + locals) by omega,
    decide_false, Bool.and_false, Bool.false_and]

theorem savedLr_not_in_locals {L : Layout} {c : Code} {locals k : Nat}
    (hOk : L.Ok c) (hfm : L.frameMode = .leafFrame locals) (hk : k < 8) :
    L.localsSpan.contains (L.savedLrAddr + BitVec.ofNat 64 k) 1 = false := by
  have hp := layoutOk_leaf_props hOk hfm
  have hff := layoutOk_frame_fits hOk
  unfold Span.fits64 at hff
  unfold Span.contains Layout.localsSpan Layout.savedLrAddr Layout.savedFpAddr
  rw [hfm]
  simp only [FrameMode.locals, decide_eq_true_eq] at hff ⊢
  have hto : (L.frameSpan.base + BitVec.ofNat 64 locals + 8#64 + BitVec.ofNat 64 k).toNat =
      L.frameSpan.base.toNat + locals + 8 + k := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change (((L.frameSpan.base.toNat + locals % 2^64) % 2^64 + 8 % 2^64) % 2^64 + k % 2^64) % 2^64 = _
    omega
  simp only [hto, show ¬(L.frameSpan.base.toNat + locals + 8 + k + 1 ≤ L.frameSpan.base.toNat + locals) by omega,
    decide_false, Bool.and_false, Bool.false_and]

theorem savedFp_in_frame {L : Layout} {c : Code} {locals k : Nat}
    (hOk : L.Ok c) (hfm : L.frameMode = .leafFrame locals) (hk : k < 8) :
    L.frameSpan.contains (L.savedFpAddr + BitVec.ofNat 64 k) 1 = true := by
  have hp := layoutOk_leaf_props hOk hfm
  have hff := layoutOk_frame_fits hOk
  unfold Span.fits64 at hff
  unfold Span.contains Layout.savedFpAddr
  rw [hfm]
  simp only [FrameMode.locals, decide_eq_true_eq, Bool.and_eq_true] at hff ⊢
  have hto : (L.frameSpan.base + BitVec.ofNat 64 locals + BitVec.ofNat 64 k).toNat =
      L.frameSpan.base.toNat + locals + k := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  change (decide (L.frameSpan.base.toNat ≤ (L.frameSpan.base + BitVec.ofNat 64 locals + BitVec.ofNat 64 k).toNat) = true ∧
    decide ((L.frameSpan.base + BitVec.ofNat 64 locals + BitVec.ofNat 64 k).toNat + 1 ≤ L.frameSpan.base.toNat + L.frameSpan.size) = true) ∧
    decide ((L.frameSpan.base + BitVec.ofNat 64 locals + BitVec.ofNat 64 k).toNat + 1 ≤ 2 ^ 64) = true
  simp only [hto, hp.2.2.1, decide_eq_true_eq]; exact ⟨⟨by omega, by omega⟩, by omega⟩

theorem savedLr_in_frame {L : Layout} {c : Code} {locals k : Nat}
    (hOk : L.Ok c) (hfm : L.frameMode = .leafFrame locals) (hk : k < 8) :
    L.frameSpan.contains (L.savedLrAddr + BitVec.ofNat 64 k) 1 = true := by
  have hp := layoutOk_leaf_props hOk hfm
  have hff := layoutOk_frame_fits hOk
  unfold Span.fits64 at hff
  unfold Span.contains Layout.savedLrAddr Layout.savedFpAddr
  rw [hfm]
  simp only [FrameMode.locals, decide_eq_true_eq, Bool.and_eq_true] at hff ⊢
  have hto : (L.frameSpan.base + BitVec.ofNat 64 locals + 8#64 + BitVec.ofNat 64 k).toNat =
      L.frameSpan.base.toNat + locals + 8 + k := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change (((L.frameSpan.base.toNat + locals % 2^64) % 2^64 + 8 % 2^64) % 2^64 + k % 2^64) % 2^64 = _
    omega
  change (decide (L.frameSpan.base.toNat ≤ (L.frameSpan.base + BitVec.ofNat 64 locals + 8#64 + BitVec.ofNat 64 k).toNat) = true ∧
    decide ((L.frameSpan.base + BitVec.ofNat 64 locals + 8#64 + BitVec.ofNat 64 k).toNat + 1 ≤ L.frameSpan.base.toNat + L.frameSpan.size) = true) ∧
    decide ((L.frameSpan.base + BitVec.ofNat 64 locals + 8#64 + BitVec.ofNat 64 k).toNat + 1 ≤ 2 ^ 64) = true
  simp only [hto, hp.2.2.1, decide_eq_true_eq]; exact ⟨⟨by omega, by omega⟩, by omega⟩

theorem readU64_eq_of_bytes_eq (base : BitVec 64) (s1 s2 : A64.State)
    (heq : ∀ k : Nat, k < 8 → s1.mem (base + BitVec.ofNat 64 k) = s2.mem (base + BitVec.ofNat 64 k)) :
    s1.readU64 base = s2.readU64 base := by
  have h0 : s1.mem base = s2.mem base := by simpa using heq 0 (by decide)
  have h1' : s1.mem (base + 1#64) = s2.mem (base + 1#64) := heq 1 (by decide)
  have h2' : s1.mem (base + 2#64) = s2.mem (base + 2#64) := heq 2 (by decide)
  have h3' : s1.mem (base + 3#64) = s2.mem (base + 3#64) := heq 3 (by decide)
  have h4' : s1.mem (base + 4#64) = s2.mem (base + 4#64) := heq 4 (by decide)
  have h5' : s1.mem (base + 4#64 + 1#64) = s2.mem (base + 4#64 + 1#64) := by
    rw [BitVec.add_assoc, show (4#64 + 1#64 : BitVec 64) = 5#64 from rfl]; exact heq 5 (by decide)
  have h6' : s1.mem (base + 4#64 + 2#64) = s2.mem (base + 4#64 + 2#64) := by
    rw [show base + 4#64 + 2#64 = base + 6#64 from by rw [BitVec.add_assoc]; rfl]; exact heq 6 (by decide)
  have h7' : s1.mem (base + 4#64 + 3#64) = s2.mem (base + 4#64 + 3#64) := by
    rw [show base + 4#64 + 3#64 = base + 7#64 from by rw [BitVec.add_assoc]; rfl]; exact heq 7 (by decide)
  unfold A64.State.readU64 A64.State.readU32
  simp only [h0, h1', h2', h3', h4', h5', h6', h7']

theorem eval_symAddrOffset (ρ : SymEnv) (base : SymExpr) (off : BitVec 64) :
    evalSymExpr ρ (symAddrOffset base off) = evalSymExpr ρ base + off := by
  unfold symAddrOffset
  rw [eval_simpConst]
  simp [evalSymExpr, evalSymBin, A64.State.maskWidth]

private theorem eval_checkSp_ok {ρ : SymEnv} {ss : SymState} {a : A64.State}
    (hsp : a.sp = evalSymExpr ρ ss.sp)
    (hg : ∀ i : Fin 31, a.gprs i = evalSymExpr ρ (ss.regs i))
    (base : A64.Reg)
    (hb : base = 31#5 → a.sp.toNat % 16 = 0) :
    (if base == A64.Reg.sp && !A64.isAligned (a.readGprSp base .x) 16 then
      Except.error A64.FaultKind.spAlign
    else Except.ok (a.readGprSp base .x)) = .ok (evalSymExpr ρ (ss.readGprSp base .x)) := by
  have hrS := eqState_readGprSp ρ ss a hsp hg
  by_cases h31 : base = 31#5
  · subst h31
    have hsp16 : a.sp.toNat % 16 = 0 := hb rfl
    have hr : a.readGprSp 31#5 .x = a.sp := rfl
    have hal' : A64.isAligned a.sp 16 = true := by unfold A64.isAligned; simp [hsp16]
    rw [ite_eq_right (by rw [hr]; simp [A64.Reg.sp, hal'])]
    exact congrArg Except.ok (hrS 31#5 .x)
  · have hne : (base == A64.Reg.sp) = false := beq_false_of_ne h31
    rw [ite_eq_right (by simp [hne])]
    exact congrArg Except.ok (hrS base .x)

theorem eval_symEvalAddr (ρ : SymEnv) (ss : SymState) (a : A64.State)
    (hsp : a.sp = evalSymExpr ρ ss.sp)
    (hg : ∀ i : Fin 31, a.gprs i = evalSymExpr ρ (ss.regs i))
    (mw : A64.MemWidth) (addr : A64.AddrMode)
    (eff : SymExpr) (wb : Option (A64.Reg × SymExpr))
    (hev : symEvalAddr ss mw addr = .ok (eff, wb))
    (hal : (match addr with
      | .unsignedOff b _ | .unscaledOff b _ | .preIdx b _ | .postIdx b _ | .regOff b _ _ _ => b) = 31#5 →
      a.sp.toNat % 16 = 0) :
    A64.evalAddr a mw addr = .ok (evalSymExpr ρ eff, wb.map (fun p => (p.1, evalSymExpr ρ p.2))) := by
  have hrG := eqState_readGpr ρ ss a hg
  have hrS := eqState_readGprSp ρ ss a hsp hg
  have hcheckSp : ∀ (base : A64.Reg),
      (base = 31#5 → a.sp.toNat % 16 = 0) →
      (if base == A64.Reg.sp && !A64.isAligned (a.readGprSp base .x) 16 then
        Except.error A64.FaultKind.spAlign
      else Except.ok (a.readGprSp base .x)) = .ok (evalSymExpr ρ (ss.readGprSp base .x)) := by
    intro base hb
    by_cases h31 : base = 31#5
    · subst h31
      have hsp16 : a.sp.toNat % 16 = 0 := hb rfl
      have hr : a.readGprSp 31#5 .x = a.sp := rfl
      rw [hr]
      have hal' : A64.isAligned a.sp 16 = true := by unfold A64.isAligned; simp [hsp16]
      rw [ite_eq_right (by simp [A64.Reg.sp, hal'])]
      exact congrArg Except.ok (hrS 31#5 .x)
    · have hne : (base == A64.Reg.sp) = false := beq_false_of_ne h31
      rw [ite_eq_right (by simp [hne])]
      exact congrArg Except.ok (hrS base .x)
  cases addr with
  | unsignedOff base imm12 =>
    simp only [symEvalAddr, Except.ok.injEq, Prod.mk.injEq] at hev
    obtain ⟨rfl, rfl⟩ := hev
    unfold A64.evalAddr; dsimp only
    have h := eval_checkSp_ok hsp hg base hal
    simp only [Bool.true_and, h]; simp [eval_symAddrOffset]
  | unscaledOff base imm9 =>
    simp only [symEvalAddr, Except.ok.injEq, Prod.mk.injEq] at hev
    obtain ⟨rfl, rfl⟩ := hev
    unfold A64.evalAddr; dsimp only
    have h := eval_checkSp_ok hsp hg base hal
    simp only [Bool.true_and, h]; simp [eval_symAddrOffset]
  | preIdx base imm9 =>
    simp only [symEvalAddr, Except.ok.injEq, Prod.mk.injEq] at hev
    obtain ⟨rfl, rfl⟩ := hev
    unfold A64.evalAddr; dsimp only
    have h := eval_checkSp_ok hsp hg base hal
    simp only [Bool.true_and, h]; simp [eval_symAddrOffset]
  | postIdx base imm9 =>
    simp only [symEvalAddr, Except.ok.injEq, Prod.mk.injEq] at hev
    obtain ⟨rfl, rfl⟩ := hev
    unfold A64.evalAddr; dsimp only
    have h := eval_checkSp_ok hsp hg base hal
    simp only [Bool.true_and, h]; simp [eval_symAddrOffset]
  | regOff base idx ext scaled =>
    simp only [symEvalAddr, Except.ok.injEq, Prod.mk.injEq] at hev
    obtain ⟨rfl, rfl⟩ := hev
    unfold A64.evalAddr; dsimp only
    have h := eval_checkSp_ok hsp hg base hal
    simp only [Bool.true_and, h]
    have hext := eval_a64ExtExpr ρ (ss.readGpr idx .x) ext (if scaled then mw.scale else 0)
    have hsh : (if scaled then mw.scale else 0) % 64 = (if scaled then mw.scale else 0) := by
      cases scaled <;> cases mw <;> decide
    have hAE : A64.applyExtend (a.readGpr idx .x) ext (if scaled then mw.scale else 0) =
        evalSymExpr ρ (a64ExtExpr (ss.readGpr idx .x) ext (if scaled then mw.scale else 0)) := by
      rw [hrG idx .x, hext, hsh]; cases ext <;> rfl
    simp [eval_simpConst, evalSymExpr, evalSymBin, A64.State.maskWidth, hAE]

theorem eval_symEvalPairAddr (ρ : SymEnv) (ss : SymState) (a : A64.State)
    (hsp : a.sp = evalSymExpr ρ ss.sp)
    (hg : ∀ i : Fin 31, a.gprs i = evalSymExpr ρ (ss.regs i))
    (wd : A64.Width) (addr : A64.PairAddrMode)
    (hal : (match addr with | .off b _ | .preIdx b _ | .postIdx b _ => b) = 31#5 →
      a.sp.toNat % 16 = 0) :
    let (eff, wb) := symEvalPairAddr ss wd addr
    A64.evalPairAddr a wd addr = .ok (evalSymExpr ρ eff, wb.map (fun p => (p.1, evalSymExpr ρ p.2))) := by
  have hrS := eqState_readGprSp ρ ss a hsp hg
  have hcheckSp : ∀ (base : A64.Reg),
      (base = 31#5 → a.sp.toNat % 16 = 0) →
      (if base == A64.Reg.sp && !A64.isAligned (a.readGprSp base .x) 16 then
        Except.error A64.FaultKind.spAlign
      else Except.ok (a.readGprSp base .x)) = .ok (evalSymExpr ρ (ss.readGprSp base .x)) := by
    intro base hb
    by_cases h31 : base = 31#5
    · subst h31
      have hsp16 : a.sp.toNat % 16 = 0 := hb rfl
      have hr : a.readGprSp 31#5 .x = a.sp := rfl
      rw [hr]
      have hal' : A64.isAligned a.sp 16 = true := by unfold A64.isAligned; simp [hsp16]
      rw [ite_eq_right (by simp [A64.Reg.sp, hal'])]
      exact congrArg Except.ok (hrS 31#5 .x)
    · have hne : (base == A64.Reg.sp) = false := beq_false_of_ne h31
      rw [ite_eq_right (by simp [hne])]
      exact congrArg Except.ok (hrS base .x)
  cases addr with
  | off base imm7 =>
    unfold symEvalPairAddr A64.evalPairAddr; dsimp only
    have h := eval_checkSp_ok hsp hg base hal
    rw [show (if (base == A64.Reg.sp && !A64.isAligned (a.readGprSp base .x) 16) = true then
      Except.error A64.FaultKind.spAlign else Except.ok (a.readGprSp base .x)) = _ from h]
    cases wd <;> simp [eval_symAddrOffset]
  | preIdx base imm7 =>
    unfold symEvalPairAddr A64.evalPairAddr; dsimp only
    have h := eval_checkSp_ok hsp hg base hal
    rw [show (if (base == A64.Reg.sp && !A64.isAligned (a.readGprSp base .x) 16) = true then
      Except.error A64.FaultKind.spAlign else Except.ok (a.readGprSp base .x)) = _ from h]
    cases wd <;> simp [eval_symAddrOffset]
  | postIdx base imm7 =>
    unfold symEvalPairAddr A64.evalPairAddr; dsimp only
    have h := eval_checkSp_ok hsp hg base hal
    rw [show (if (base == A64.Reg.sp && !A64.isAligned (a.readGprSp base .x) 16) = true then
      Except.error A64.FaultKind.spAlign else Except.ok (a.readGprSp base .x)) = _ from h]
    cases wd <;> simp [eval_symAddrOffset]

theorem eval_symFrameSpace_ok {fm : FrameMode} {L : Layout} {c : Code}
    {spVarId fpVarId : Nat} {ρ : SymEnv} {pc : BitVec 64} {ss : SymState} {a : A64.State}
    {base : A64.Reg} {addr : SymExpr} {nbytes : Nat} {sp : SymSpace}
    (hfm : L.frameMode = fm)
    (hOk : L.Ok c)
    (hsp_var : ρ.vars spVarId = L.entrySp)
    (hfp_var : fm ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hsp_eq : a.sp = evalSymExpr ρ ss.sp)
    (hchk : symFrameSpace fm spVarId fpVarId pc ss base addr nbytes = .ok sp) :
    (base = 31#5 → a.sp.toNat % 16 = 0) ∧
    touchesSavedFpLr fm spVarId fpVarId addr nbytes = false ∧
    classifyAddr fm spVarId fpVarId addr nbytes = some sp := by
  unfold symFrameSpace at hchk
  by_cases h31 : base = 31#5
  · subst h31
    rw [ite_eq_left (by rfl)] at hchk
    cases hd : spDeltaWithFp fm spVarId fpVarId ss.sp with
    | none => rw [hd] at hchk; cases hchk
    | some d =>
      rw [hd] at hchk; dsimp only at hchk
      by_cases hmod : (d % 16 != 0) = true
      · rw [ite_eq_left hmod] at hchk; cases hchk
      rw [ite_eq_right hmod] at hchk
      have hdm : d % 16 = 0 := by cases hm : (d % 16 == 0) <;> simp_all
      have hsp_eval : evalSymExpr ρ ss.sp = L.entrySp + BitVec.ofInt 64 d :=
        spDeltaWithFp_eval hfm hOk hsp_var hfp_var hd
      have halign : a.sp.toNat % 16 = 0 := by
        rw [hsp_eq, hsp_eval]
        exact spDelta_mod16_align (layoutOk_sp_align16 hOk) hdm
      by_cases ht : touchesSavedFpLr fm spVarId fpVarId addr nbytes = true
      · rw [ite_eq_left ht] at hchk; cases hchk
      rw [ite_eq_right ht] at hchk
      have ht' : touchesSavedFpLr fm spVarId fpVarId addr nbytes = false := by
        cases hc : touchesSavedFpLr fm spVarId fpVarId addr nbytes <;> simp_all
      cases hcl : classifyAddr fm spVarId fpVarId addr nbytes with
      | none => rw [hcl] at hchk; cases hchk
      | some s' =>
        rw [hcl] at hchk; cases hchk
        exact ⟨fun _ => halign, ht', rfl⟩
  · have hne : (base == A64.Reg.sp) = false := beq_false_of_ne h31
    rw [ite_eq_right (by simp [hne])] at hchk
    by_cases ht : touchesSavedFpLr fm spVarId fpVarId addr nbytes = true
    · rw [ite_eq_left ht] at hchk; cases hchk
    rw [ite_eq_right ht] at hchk
    have ht' : touchesSavedFpLr fm spVarId fpVarId addr nbytes = false := by
      cases hc : touchesSavedFpLr fm spVarId fpVarId addr nbytes <;> simp_all
    cases hcl : classifyAddr fm spVarId fpVarId addr nbytes with
    | none => rw [hcl] at hchk; cases hchk
    | some s' =>
      rw [hcl] at hchk; cases hchk
      exact ⟨fun he => (h31 he).elim, ht', rfl⟩

theorem symFrameAddrCheck_space {fm : FrameMode} {spVarId fpVarId : Nat} {pc : BitVec 64} {ss : SymState}
    {base : A64.Reg} {addr : SymExpr} {nbytes : Nat} {sp : SymSpace}
    (hchk : symFrameAddrCheck fm spVarId fpVarId pc ss base addr nbytes = .ok sp) :
    symFrameSpace fm spVarId fpVarId pc ss base addr nbytes = .ok sp ∧
      (sp = .frame → atOrAboveSp fm spVarId fpVarId ss.sp addr = true) := by
  unfold symFrameAddrCheck at hchk
  cases hs : symFrameSpace fm spVarId fpVarId pc ss base addr nbytes with
  | error e => rw [hs] at hchk; cases hchk
  | ok s' =>
    rw [hs] at hchk
    cases s' with
    | irMem => cases hchk; exact ⟨rfl, fun h => by cases h⟩
    | frame =>
      dsimp only at hchk
      by_cases ha : atOrAboveSp fm spVarId fpVarId ss.sp addr = true
      · rw [ite_eq_left ha] at hchk; cases hchk; exact ⟨rfl, fun _ => ha⟩
      · rw [ite_eq_right ha] at hchk; cases hchk

theorem eval_symFrameAddrCheck_ok {fm : FrameMode} {L : Layout} {c : Code}
    {spVarId fpVarId : Nat} {ρ : SymEnv} {pc : BitVec 64} {ss : SymState} {a : A64.State}
    {base : A64.Reg} {addr : SymExpr} {nbytes : Nat} {sp : SymSpace}
    (hfm : L.frameMode = fm)
    (hOk : L.Ok c)
    (hsp_var : ρ.vars spVarId = L.entrySp)
    (hfp_var : fm ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hsp_eq : a.sp = evalSymExpr ρ ss.sp)
    (hchk : symFrameAddrCheck fm spVarId fpVarId pc ss base addr nbytes = .ok sp) :
    (base = 31#5 → a.sp.toNat % 16 = 0) ∧
    touchesSavedFpLr fm spVarId fpVarId addr nbytes = false ∧
    classifyAddr fm spVarId fpVarId addr nbytes = some sp :=
  eval_symFrameSpace_ok hfm hOk hsp_var hfp_var hsp_eq (symFrameAddrCheck_space hchk).1

theorem classifyAddr_frame_spec {fm : FrameMode} {L : Layout} {c : Code}
    {spVarId fpVarId : Nat} {ρ : SymEnv} {addr : SymExpr} {nbytes : Nat}
    (hfm : L.frameMode = fm) (hOk : L.Ok c)
    (hsp_var : ρ.vars spVarId = L.entrySp)
    (hfp_var : fm ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hcl : classifyAddr fm spVarId fpVarId addr nbytes = some .frame) :
    ∃ locals ra,
      fm = .leafFrame locals ∧
      frameAddrRel fm spVarId fpVarId addr = some ra ∧
      -((16 + locals : Nat) : Int) ≤ ra ∧
      ra + (nbytes : Int) ≤ -16 ∧
      L.localsSpan.contains (evalSymExpr ρ addr) nbytes = true := by
  have hcont := classifyAddr_frame_contains hfm hOk hsp_var hfp_var hcl
  unfold classifyAddr at hcl
  cases fm with
  | frameless => cases hcl
  | leafFrame locals =>
    cases hr : frameAddrRel (.leafFrame locals) spVarId fpVarId addr with
    | none => rw [hr] at hcl; cases hcl
    | some ra =>
      rw [hr] at hcl; dsimp only at hcl
      by_cases hcond : (decide (-((16 + locals : Nat) : Int) ≤ ra) && decide (ra + (nbytes : Int) ≤ -16)) = true
      · rw [ite_eq_left hcond] at hcl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact ⟨locals, ra, rfl, rfl, hcond.1, hcond.2, hcont⟩
      · rw [ite_eq_right hcond] at hcl; cases hcl

theorem symFrameAddrCheck_not_below_sp {fm : FrameMode} {L : Layout} {c : Code}
    {spVarId fpVarId : Nat} {ρ : SymEnv} {pc : BitVec 64} {ss : SymState} {a : A64.State}
    {base : A64.Reg} {addr : SymExpr} {nbytes : Nat}
    (hfm : L.frameMode = fm)
    (hOk : L.Ok c)
    (hsp_var : ρ.vars spVarId = L.entrySp)
    (hfp_var : fm ≠ .frameless → ρ.vars fpVarId = L.savedFpAddr)
    (hsp_eq : a.sp = evalSymExpr ρ ss.sp)
    (hchk : symFrameAddrCheck fm spVarId fpVarId pc ss base addr nbytes = .ok .frame) :
    a.sp.toNat ≤ (evalSymExpr ρ addr).toNat := by
  obtain ⟨hs, hab⟩ := symFrameAddrCheck_space hchk
  have hab := hab rfl
  obtain ⟨_, _, hcl⟩ := eval_symFrameSpace_ok hfm hOk hsp_var hfp_var hsp_eq hs
  obtain ⟨locals, ra, hlf, hra, hlo, hhi, _⟩ := classifyAddr_frame_spec hfm hOk hsp_var hfp_var hcl
  subst hlf
  unfold atOrAboveSp at hab
  dsimp only at hab
  cases hd : frameAddrRel (.leafFrame locals) spVarId fpVarId ss.sp with
  | none => rw [hd] at hab; cases hab
  | some d =>
    rw [hd, hra] at hab
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
    have hfp := hfp_var (by intro h; cases h)
    have hesp := frameAddrRel_eval rfl hfm hOk hsp_var hfp hd
    have hea := frameAddrRel_eval rfl hfm hOk hsp_var hfp hra
    have hm := hOk.2.2.2.2.2.2.2.2.2.2
    rw [hfm] at hm
    have h16 := hm.2.2.2.2
    have hfb := hm.2.2.2.1
    have hlt := L.entrySp.isLt
    rw [hsp_eq, hesp, hea, BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_add, BitVec.toNat_ofInt]
    omega

theorem writeValEq_eval_eq (ρ : SymEnv) (mw : A64.MemWidth) (v1 v2 : SymExpr)
    (h : writeValEq mw v1 v2 = true) :
    match mw with
    | .x => evalSymExpr ρ v1 = evalSymExpr ρ v2
    | .w => (evalSymExpr ρ v1).setWidth 32 = (evalSymExpr ρ v2).setWidth 32
    | .h => (evalSymExpr ρ v1).setWidth 16 = (evalSymExpr ρ v2).setWidth 16
    | .b => (evalSymExpr ρ v1).setWidth 8 = (evalSymExpr ρ v2).setWidth 8 := by
  cases mw with
  | x =>
    have heq : simpConst v1 = simpConst v2 := eq_of_beq h
    calc evalSymExpr ρ v1 = evalSymExpr ρ (simpConst v1) := (eval_simpConst ρ v1).symm
      _ = evalSymExpr ρ (simpConst v2) := congrArg (evalSymExpr ρ) heq
      _ = evalSymExpr ρ v2 := eval_simpConst ρ v2
  | w =>
    have hv := congrArg (evalSymExpr ρ) (eq_of_beq h)
    rw [eval_simpConst, eval_simpConst] at hv
    change (zextBv 32 (evalSymExpr ρ v1)) = (zextBv 32 (evalSymExpr ρ v2)) at hv
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (·.getLsbD i) hv
    simpa [zextBv, BitVec.getLsbD_setWidth, hi, show i < 64 by omega] using hb
  | h =>
    have hv := congrArg (evalSymExpr ρ) (eq_of_beq h)
    rw [eval_simpConst, eval_simpConst] at hv
    change (zextBv 16 (evalSymExpr ρ v1)) = (zextBv 16 (evalSymExpr ρ v2)) at hv
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (·.getLsbD i) hv
    simpa [zextBv, BitVec.getLsbD_setWidth, hi, show i < 64 by omega] using hb
  | b =>
    have hv := congrArg (evalSymExpr ρ) (eq_of_beq h)
    rw [eval_simpConst, eval_simpConst] at hv
    change (zextBv 8 (evalSymExpr ρ v1)) = (zextBv 8 (evalSymExpr ρ v2)) at hv
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (·.getLsbD i) hv
    simpa [zextBv, BitVec.getLsbD_setWidth, hi, show i < 64 by omega] using hb

private theorem zip_all_get {α β : Type} {f : α × β → Bool} :
    ∀ (xs : List α) (ys : List β) (k : Nat),
      xs.length = ys.length →
      (xs.zip ys).all f = true →
      (hx : k < xs.length) →
      (hy : k < ys.length) →
      f (xs[k], ys[k]) = true
  | [], [], _, _, _, hx, _ => by cases hx
  | _ :: _, _ :: _, 0, _, hall, _, _ => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    exact hall.1
  | _ :: xs, _ :: ys, k + 1, hlen, hall, hx, hy => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    exact zip_all_get xs ys k (by simpa using hlen) hall.2 (by simpa using hx) (by simpa using hy)

theorem writeListsEq_spec {ρ : SymEnv} {ws1 ws2 : List SymWrite}
    (h : writeListsEq ws1 ws2 = true) :
    (SymWriteIr ws1).length = (SymWriteIr ws2).length ∧
    ∀ (k : Nat) (h1 : k < (SymWriteIr ws1).length) (h2 : k < (SymWriteIr ws2).length),
      evalSymExpr ρ (SymWriteIr ws1)[k].addr = evalSymExpr ρ (SymWriteIr ws2)[k].addr ∧
      (SymWriteIr ws1)[k].mw = (SymWriteIr ws2)[k].mw ∧
      writeValEq (SymWriteIr ws1)[k].mw (SymWriteIr ws1)[k].val (SymWriteIr ws2)[k].val = true := by
  unfold writeListsEq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hlen, hall⟩ := h
  refine ⟨hlen, fun k h1 h2 => ?_⟩
  have hk := zip_all_get (SymWriteIr ws1) (SymWriteIr ws2) k hlen hall h1 h2
  simp only [Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨ha, hmw⟩, hv⟩ := hk
  refine ⟨?_, hmw, hv⟩
  calc evalSymExpr ρ (SymWriteIr ws1)[k].addr = evalSymExpr ρ (simpConst (SymWriteIr ws1)[k].addr) := (eval_simpConst ρ _).symm
    _ = evalSymExpr ρ (simpConst (SymWriteIr ws2)[k].addr) := congrArg (evalSymExpr ρ) ha
    _ = evalSymExpr ρ (SymWriteIr ws2)[k].addr := eval_simpConst ρ _

theorem readsCovered_mem {ρ : SymEnv} {aReads irReads : List SymRead}
    (h : readsCovered aReads irReads = true)
    {ar : SymRead} (har : ar ∈ aReads) :
    ∃ ir ∈ irReads,
      ar.memId = ir.memId ∧
      evalSymExpr ρ ar.addr = evalSymExpr ρ ir.addr ∧
      ar.mw = ir.mw := by
  unfold readsCovered at h
  rw [List.all_eq_true] at h
  have hr := h ar har
  rw [List.any_eq_true] at hr
  obtain ⟨ir, hir, hc⟩ := hr
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hid, ha⟩, hmw⟩ := hc
  refine ⟨ir, hir, hid, ?_, hmw⟩
  calc evalSymExpr ρ ar.addr = evalSymExpr ρ (simpConst ar.addr) := (eval_simpConst ρ _).symm
    _ = evalSymExpr ρ (simpConst ir.addr) := congrArg (evalSymExpr ρ) ha
    _ = evalSymExpr ρ ir.addr := eval_simpConst ρ _

def MemIrStepOk (L : Layout) (ρ : SymEnv) (irRev : List SymWrite) (irReads : List SymRead) : Prop :=
  (∀ (k : Nat) (hk : k < irRev.length),
    let w := irRev[irRev.length - 1 - k]
    ρ.memAt (k + 1) = applyMemWrite (ρ.memAt k) w.mw (evalSymExpr ρ w.addr) (evalSymExpr ρ w.val)) ∧
  (∀ (k : Nat) (hk : k < irRev.length) (j : Nat), j < (irRev[irRev.length - 1 - k]).mw.bytes →
    L.frameSpan.contains (evalSymExpr ρ (irRev[irRev.length - 1 - k]).addr + BitVec.ofNat 64 j) 1 = false) ∧
  (∀ (k : Nat) (hk : k < irRev.length) (j : Nat), j < (irRev[irRev.length - 1 - k]).mw.bytes →
    ∃ b : BitVec 8, ρ.memAt k (evalSymExpr ρ (irRev[irRev.length - 1 - k]).addr + BitVec.ofNat 64 j) = some b) ∧
  (∀ r ∈ irReads, ∀ j : Nat, j < r.mw.bytes →
    ∃ b : BitVec 8, ρ.memAt r.memId (evalSymExpr ρ r.addr + BitVec.ofNat 64 j) = some b)

theorem symWriteIr_next_eq {ρ : SymEnv} {sWrites aoWrites irRev : List SymWrite}
    {w : SymWrite}
    (hmatch : writeListsEq aoWrites irRev = true)
    (hir_all : ∀ x ∈ irRev, x.space = .irMem)
    (hsfx : ∃ pfx, SymWriteIr aoWrites = pfx ++ (w :: SymWriteIr sWrites)) :
    let m := (SymWriteIr sWrites).length
    ∃ hm : m < irRev.length,
      let b := irRev[irRev.length - 1 - m]
      evalSymExpr ρ w.addr = evalSymExpr ρ b.addr ∧
      w.mw = b.mw ∧
      writeValEq w.mw w.val b.val = true := by
  intro m
  have ⟨hlen, hget⟩ := writeListsEq_spec (ρ := ρ) hmatch
  have hir_eq : SymWriteIr irRev = irRev :=
    List.filter_eq_self.mpr (fun x hx => beq_iff_eq.mpr (hir_all x hx))
  rw [hir_eq] at hlen
  obtain ⟨pfx, hp⟩ := hsfx
  have hlen_ao : (SymWriteIr aoWrites).length = pfx.length + (m + 1) := by
    rw [hp, List.length_append, List.length_cons]
  have hm : m < irRev.length := by omega
  refine ⟨hm, ?_⟩
  let idx := pfx.length
  have h1 : idx < (SymWriteIr aoWrites).length := by omega
  have h2 : idx < (SymWriteIr irRev).length := by rw [hir_eq]; omega
  have hres := hget idx h1 h2
  have ha_eq : (SymWriteIr aoWrites)[idx] = w := by
    have : (SymWriteIr aoWrites)[idx]'h1 = (pfx ++ w :: SymWriteIr sWrites)[idx]'(by rw [← hp]; exact h1) := by
      simp [hp]
    rw [this, List.getElem_append_right (Nat.le_refl pfx.length)]
    simp
  have hidx_eq : idx = irRev.length - 1 - m := by omega
  have hb_eq : (SymWriteIr irRev)[idx] = irRev[irRev.length - 1 - m] := by
    simp [hir_eq, hidx_eq]
  rw [ha_eq, hb_eq] at hres
  exact hres

theorem checkMapped_of_mem_exists {s : A64.State} {addr : BitVec 64} :
    ∀ (n : Nat),
      (∀ j : Nat, j < n → ∃ b : BitVec 8, s.mem (addr + BitVec.ofNat 64 j) = some b) →
      A64.checkMapped s addr n = true
  | 0, _ => rfl
  | n + 1, h => by
    unfold A64.checkMapped
    obtain ⟨b0, hb0⟩ := h 0 (Nat.zero_lt_succ n)
    have h0 : s.mem addr = some b0 := by simpa using hb0
    rw [h0, Option.isSome_some, Bool.true_and]
    apply checkMapped_of_mem_exists (addr := addr + 1#64) n
    intro j hj
    obtain ⟨bj, hbj⟩ := h (j + 1) (Nat.succ_lt_succ hj)
    refine ⟨bj, ?_⟩
    have heq : (addr + 1#64) + BitVec.ofNat 64 j = addr + BitVec.ofNat 64 (j + 1) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rw [heq]; exact hbj

theorem checkMapped_eq_of_mem_eq {s1 s2 : A64.State} (h : s1.mem = s2.mem) :
    ∀ (n : Nat) (p : BitVec 64), A64.checkMapped s1 p n = A64.checkMapped s2 p n
  | 0, _ => rfl
  | n + 1, p => by
    unfold A64.checkMapped
    rw [h, checkMapped_eq_of_mem_eq h n (p + 1#64)]

theorem writeMem_preserves_frameMapped_aux {L : Layout} {a : A64.State}
    (hFM : FrameMapped L a) (mw : A64.MemWidth) (addr val : BitVec 64) :
    FrameMapped L (A64.writeMem a mw addr val) := by
  have hbyte : ∀ (mem : BitVec 64 → Option (BitVec 8)) (p q : BitVec 64) (b : BitVec 8),
      (mem p).isSome = true → (applyByteAt mem q b p).isSome = true := by
    intro mem p q b hs; unfold applyByteAt; by_cases he : p = q <;> simp [he, hs]
  intro i hi
  obtain ⟨b, hb⟩ := hFM i hi
  have hs0 : (a.mem (L.frameSpan.base + BitVec.ofNat 64 i)).isSome = true := by rw [hb]; rfl
  apply Option.isSome_iff_exists.mp
  rw [writeMem_mem_eq]
  cases mw with
  | b => exact hbyte _ _ _ _ hs0
  | h => exact hbyte _ _ _ _ (hbyte _ _ _ _ hs0)
  | w => exact hbyte _ _ _ _ (hbyte _ _ _ _ (hbyte _ _ _ _ (hbyte _ _ _ _ hs0)))
  | x =>
    exact hbyte _ _ _ _ (hbyte _ _ _ _ (hbyte _ _ _ _ (hbyte _ _ _ _
      (hbyte _ _ _ _ (hbyte _ _ _ _ (hbyte _ _ _ _ (hbyte _ _ _ _ hs0)))))))

theorem writeMem_preserves_codeLoaded_aux {c : Code} {a : A64.State}
    (hCL : CodeLoaded c a)
    (mw : A64.MemWidth) (addr val : BitVec 64)
    (hdisj : ∀ j : Nat, j < mw.bytes → ∀ i : Nat, i < c.size →
      c.base + BitVec.ofNat 64 i ≠ addr + BitVec.ofNat 64 j) :
    CodeLoaded c (A64.writeMem a mw addr val) := by
  intro i hi
  rw [writeMem_mem_eq, writeMem_mem_other a.mem mw addr val _ (fun j hj => hdisj j hj i hi)]
  exact hCL i hi

theorem A64FrameRel.applyWb {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {s : SymState} {a : A64.State}
    (h : A64FrameRel L c spVarId fpVarId initRegs ρ s a)
    (wb : Option (A64.Reg × SymExpr)) :
    A64FrameRel L c spVarId fpVarId initRegs ρ (symApplyWb s wb)
      (A64.applyWb a (wb.map (fun p => (p.1, evalSymExpr ρ p.2)))) := by
  cases wb with
  | none => exact h
  | some p =>
    obtain ⟨r, ve⟩ := p
    dsimp only [symApplyWb, A64.applyWb, Option.map]
    have hg := writeGprSp_gprs_eq ρ s a h.2.2.2.1 r .x ve (evalSymExpr ρ ve) rfl
    have hsp := writeGprSp_sp_eq ρ s a h.2.1 r .x ve (evalSymExpr ρ ve) rfl
    have hpc : (a.writeGprSp r .x (evalSymExpr ρ ve)).pc = a.pc := by
      unfold A64.State.writeGprSp; dsimp only; split <;> rfl
    have hpcS : (s.writeGprSp r .x ve).pc = s.pc := by
      unfold SymState.writeGprSp; dsimp only; split <;> rfl
    have hnz : (a.writeGprSp r .x (evalSymExpr ρ ve)).nzcv = a.nzcv := by
      unfold A64.State.writeGprSp; dsimp only; split <;> rfl
    have hnzS : (s.writeGprSp r .x ve).flags = s.flags := by
      unfold SymState.writeGprSp; dsimp only; split <;> rfl
    have hmem : (a.writeGprSp r .x (evalSymExpr ρ ve)).mem = a.mem := by
      unfold A64.State.writeGprSp; dsimp only; split <;> rfl
    have hmid : (s.writeGprSp r .x ve).memId = s.memId := by
      unfold SymState.writeGprSp; dsimp only; split <;> rfl
    have hwr : (s.writeGprSp r .x ve).writes = s.writes := by
      unfold SymState.writeGprSp; dsimp only; split <;> rfl
    refine ⟨by rw [hpc, hpcS, h.1], hsp, by rw [hnz, hnzS, h.2.2.1], hg,
      by intro addr hn; rw [hmem, hmid]; exact h.2.2.2.2.1 addr hn,
      by intro i hi; rw [hmem]; exact h.2.2.2.2.2.1 i hi,
      by intro i hi; rw [hmem]; exact h.2.2.2.2.2.2.1 i hi, ?_, ?_⟩
    · intro addr ra mw signed wd' e hwd hrel hlo hhi hcont hlook
      rw [hwr] at hlook
      have hres := h.2.2.2.2.2.2.2.1 addr ra mw signed wd' e hwd hrel hlo hhi hcont hlook
      dsimp only at hres ⊢
      rw [readMem_eq_of_bytes_eq _ a mw _ signed wd' (fun _ _ => congrFun hmem _)]
      exact hres
    · intro locals hfm
      have ⟨h1, h2⟩ := h.2.2.2.2.2.2.2.2 locals hfm
      exact ⟨(readU64_eq_of_bytes_eq L.savedFpAddr _ a (fun _ _ => congrFun hmem _)).trans h1,
             (readU64_eq_of_bytes_eq L.savedLrAddr _ a (fun _ _ => congrFun hmem _)).trans h2⟩

theorem A64FrameRel.writeGpr_no_advance {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {s : SymState} {a : A64.State}
    (h : A64FrameRel L c spVarId fpVarId initRegs ρ s a)
    (r : A64.Reg) (wd : A64.Width) (ve : SymExpr) (va : BitVec 64)
    (hv : va = evalSymExpr ρ ve) :
    A64FrameRel L c spVarId fpVarId initRegs ρ (s.writeGpr r wd ve) (a.writeGpr r wd va) := by
  have hg := writeGpr_gprs_eq ρ s a h.2.2.2.1 r wd ve va hv
  have hpc : (a.writeGpr r wd va).pc = a.pc := by unfold A64.State.writeGpr; dsimp only; split <;> rfl
  have hpcS : (s.writeGpr r wd ve).pc = s.pc := by unfold SymState.writeGpr; dsimp only; split <;> rfl
  have hsp : (a.writeGpr r wd va).sp = a.sp := by unfold A64.State.writeGpr; dsimp only; split <;> rfl
  have hspS : (s.writeGpr r wd ve).sp = s.sp := by unfold SymState.writeGpr; dsimp only; split <;> rfl
  have hnz : (a.writeGpr r wd va).nzcv = a.nzcv := by unfold A64.State.writeGpr; dsimp only; split <;> rfl
  have hnzS : (s.writeGpr r wd ve).flags = s.flags := by unfold SymState.writeGpr; dsimp only; split <;> rfl
  have hmem : (a.writeGpr r wd va).mem = a.mem := by unfold A64.State.writeGpr; dsimp only; split <;> rfl
  have hmid : (s.writeGpr r wd ve).memId = s.memId := by unfold SymState.writeGpr; dsimp only; split <;> rfl
  have hwr : (s.writeGpr r wd ve).writes = s.writes := by unfold SymState.writeGpr; dsimp only; split <;> rfl
  refine ⟨by rw [hpc, hpcS, h.1], by rw [hsp, hspS, h.2.1], by rw [hnz, hnzS, h.2.2.1], hg,
    by intro addr hn; rw [hmem, hmid]; exact h.2.2.2.2.1 addr hn,
    by intro i hi; rw [hmem]; exact h.2.2.2.2.2.1 i hi,
    by intro i hi; rw [hmem]; exact h.2.2.2.2.2.2.1 i hi, ?_, ?_⟩
  · intro addr ra mw signed wd' e hwd hrel hlo hhi hcont hlook
    rw [hwr] at hlook
    have hres := h.2.2.2.2.2.2.2.1 addr ra mw signed wd' e hwd hrel hlo hhi hcont hlook
    dsimp only at hres ⊢
    rw [readMem_eq_of_bytes_eq _ a mw _ signed wd' (fun _ _ => congrFun hmem _)]
    exact hres
  · intro locals hfm
    have ⟨h1, h2⟩ := h.2.2.2.2.2.2.2.2 locals hfm
    exact ⟨(readU64_eq_of_bytes_eq L.savedFpAddr _ a (fun _ _ => congrFun hmem _)).trans h1,
           (readU64_eq_of_bytes_eq L.savedLrAddr _ a (fun _ _ => congrFun hmem _)).trans h2⟩

theorem A64FrameRel.with_reads {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {s : SymState} {a : A64.State}
    (h : A64FrameRel L c spVarId fpVarId initRegs ρ s a) (rs : List SymRead) :
    A64FrameRel L c spVarId fpVarId initRegs ρ { s with reads := rs } a := h

theorem A64FrameRel.write_frame {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {s : SymState} {a : A64.State}
    (h : A64FrameRel L c spVarId fpVarId initRegs ρ s a)
    (hOk : L.Ok c)
    (hsp_var : ρ.vars spVarId = L.entrySp)
    (hfp_var : ∀ locals, L.frameMode = .leafFrame locals → ρ.vars fpVarId = L.savedFpAddr)
    (mw : A64.MemWidth) (addr val : SymExpr) (ra : Int) (locals : Nat)
    (hfm : L.frameMode = .leafFrame locals)
    (hrel : frameAddrRel (.leafFrame locals) spVarId fpVarId addr = some ra)
    (hlo : -((16 + locals : Nat) : Int) ≤ ra)
    (hhi : ra + (mw.bytes : Int) ≤ -16)
    (hcont : L.localsSpan.contains (evalSymExpr ρ addr) mw.bytes = true) :
    let w : SymWrite := { id := s.memId, space := .frame, addr := addr, mw := mw, val := val }
    A64FrameRel L c spVarId fpVarId initRegs ρ
      { s with writes := w :: s.writes }
      (A64.writeMem a mw (evalSymExpr ρ addr) (evalSymExpr ρ val)) := by
  intro w
  have hbyte_loc : ∀ j : Nat, j < mw.bytes →
      L.localsSpan.contains (evalSymExpr ρ addr + BitVec.ofNat 64 j) 1 = true := fun j hj =>
    locals_contains_byte_of_range hOk hcont hj
  have hdisj_code : ∀ j : Nat, j < mw.bytes → ∀ i : Nat, i < c.size →
      c.base + BitVec.ofNat 64 i ≠ evalSymExpr ρ addr + BitVec.ofNat 64 j := fun j hj i hi =>
    span_disjoint_ne (layoutOk_code_frame_disj hOk) (codeSpan_contains_byte hOk hi)
      (localsSpan_sub_frameSpan_ok hOk (hbyte_loc j hj))
  refine ⟨by rw [writeMem_preserves_pc]; exact h.1,
    by rw [writeMem_preserves_sp]; exact h.2.1,
    by rw [writeMem_preserves_nzcv]; exact h.2.2.1,
    by intro i; rw [writeMem_preserves_gprs]; exact h.2.2.2.1 i,
    ?_,
    writeMem_preserves_codeLoaded_aux h.2.2.2.2.2.1 mw _ _ hdisj_code,
    writeMem_preserves_frameMapped_aux h.2.2.2.2.2.2.1 mw _ _,
    ?_, ?_⟩
  · intro p hn
    rw [writeMem_mem_eq, writeMem_mem_other a.mem mw _ _ p (fun j hj heq => by
      subst heq; rw [hbyte_loc j hj] at hn; cases hn)]
    exact h.2.2.2.2.1 p hn
  · exact FrameWritesRel.cons_frame hfm rfl hOk hsp_var (hfp_var locals hfm) rfl (by rw [hfm]; exact hrel) hlo hhi h.2.2.2.2.2.2.2.1
  · intro locals' hfm'
    have hloc_eq : locals' = locals := by rw [hfm] at hfm'; cases hfm'; rfl
    subst hloc_eq
    have ⟨h1, h2⟩ := h.2.2.2.2.2.2.2.2 locals' hfm
    have hm_fp : ∀ k : Nat, k < 8 →
        (A64.writeMem a mw (evalSymExpr ρ addr) (evalSymExpr ρ val)).mem (L.savedFpAddr + BitVec.ofNat 64 k) =
          a.mem (L.savedFpAddr + BitVec.ofNat 64 k) := fun k hk => by
      rw [writeMem_mem_eq]
      exact writeMem_mem_other _ mw _ _ _ (fun j hj heq => by
        have ht := hbyte_loc j hj
        rw [← heq, savedFp_not_in_locals hOk hfm hk] at ht; cases ht)
    have hm_lr : ∀ k : Nat, k < 8 →
        (A64.writeMem a mw (evalSymExpr ρ addr) (evalSymExpr ρ val)).mem (L.savedLrAddr + BitVec.ofNat 64 k) =
          a.mem (L.savedLrAddr + BitVec.ofNat 64 k) := fun k hk => by
      rw [writeMem_mem_eq]
      exact writeMem_mem_other _ mw _ _ _ (fun j hj heq => by
        have ht := hbyte_loc j hj
        rw [← heq, savedLr_not_in_locals hOk hfm hk] at ht; cases ht)
    exact ⟨(readU64_eq_of_bytes_eq L.savedFpAddr _ a hm_fp).trans h1,
           (readU64_eq_of_bytes_eq L.savedLrAddr _ a hm_lr).trans h2⟩

theorem A64FrameRel.write_irMem {L : Layout} {c : Code} {spVarId fpVarId : Nat}
    {initRegs : Fin 31 → SymExpr} {ρ : SymEnv} {s : SymState} {a : A64.State}
    (h : A64FrameRel L c spVarId fpVarId initRegs ρ s a)
    (hOk : L.Ok c)
    (mw : A64.MemWidth) (addr val : SymExpr)
    (hmem_next : ρ.memAt (s.memId + 1) = applyMemWrite (ρ.memAt s.memId) mw (evalSymExpr ρ addr) (evalSymExpr ρ val))
    (hdisj : ∀ j : Nat, j < mw.bytes → L.frameSpan.contains (evalSymExpr ρ addr + BitVec.ofNat 64 j) 1 = false)
    (hcode_disj : ∀ j : Nat, j < mw.bytes → ∀ i : Nat, i < c.size →
      c.base + BitVec.ofNat 64 i ≠ evalSymExpr ρ addr + BitVec.ofNat 64 j) :
    let w : SymWrite := { id := s.memId, space := .irMem, addr := addr, mw := mw, val := val }
    A64FrameRel L c spVarId fpVarId initRegs ρ
      { s with memId := s.memId + 1, writes := w :: s.writes }
      (A64.writeMem a mw (evalSymExpr ρ addr) (evalSymExpr ρ val)) := by
  intro w
  have hnot_loc : ∀ j : Nat, j < mw.bytes →
      L.localsSpan.contains (evalSymExpr ρ addr + BitVec.ofNat 64 j) 1 = false := by
    intro j hj
    cases hl : L.localsSpan.contains (evalSymExpr ρ addr + BitVec.ofNat 64 j) 1
    · rfl
    · have hf := localsSpan_sub_frameSpan_ok hOk hl
      rw [hdisj j hj] at hf; cases hf
  have hframe_same : ∀ p : BitVec 64, L.frameSpan.contains p 1 = true →
      (A64.writeMem a mw (evalSymExpr ρ addr) (evalSymExpr ρ val)).mem p = a.mem p := by
    intro p hp
    rw [writeMem_mem_eq]
    exact writeMem_mem_other a.mem mw _ _ p (fun j hj heq => by subst heq; rw [hdisj j hj] at hp; cases hp)
  have applyMemWrite_eq_at : ∀ (m1 m2 : BitVec 64 → Option (BitVec 8)) (p : BitVec 64),
      (∀ k : Nat, k < mw.bytes → m1 (evalSymExpr ρ addr + BitVec.ofNat 64 k) = m2 (evalSymExpr ρ addr + BitVec.ofNat 64 k)) →
      m1 p = m2 p →
      applyMemWrite m1 mw (evalSymExpr ρ addr) (evalSymExpr ρ val) p =
      applyMemWrite m2 mw (evalSymExpr ρ addr) (evalSymExpr ρ val) p := by
    intro m1 m2 p hm hp
    by_cases hh : ∃ j : Nat, j < mw.bytes ∧ p = evalSymExpr ρ addr + BitVec.ofNat 64 j
    · obtain ⟨j, hj, rfl⟩ := hh
      cases mw with
      | b =>
        unfold applyMemWrite applyByteAt
        by_cases he : evalSymExpr ρ addr + BitVec.ofNat 64 j = evalSymExpr ρ addr
        · simp [he]
        · simp [he, hp]
      | h =>
        unfold applyMemWrite
        exact applyByteAt_eq_of_mem_eq (applyByteAt_eq_of_mem_eq hp)
      | w =>
        unfold applyMemWrite
        exact applyByteAt_eq_of_mem_eq (applyByteAt_eq_of_mem_eq (applyByteAt_eq_of_mem_eq
          (applyByteAt_eq_of_mem_eq hp)))
      | x =>
        unfold applyMemWrite
        exact applyByteAt_eq_of_mem_eq (applyByteAt_eq_of_mem_eq (applyByteAt_eq_of_mem_eq (applyByteAt_eq_of_mem_eq
          (applyByteAt_eq_of_mem_eq (applyByteAt_eq_of_mem_eq (applyByteAt_eq_of_mem_eq
            (applyByteAt_eq_of_mem_eq hp)))))))
    · have hne : ∀ j : Nat, j < mw.bytes → p ≠ evalSymExpr ρ addr + BitVec.ofNat 64 j :=
        fun j hj he => hh ⟨j, hj, he⟩
      rw [writeMem_mem_other m1 mw _ _ p hne, writeMem_mem_other m2 mw _ _ p hne]
      exact hp
  refine ⟨by rw [writeMem_preserves_pc]; exact h.1,
    by rw [writeMem_preserves_sp]; exact h.2.1,
    by rw [writeMem_preserves_nzcv]; exact h.2.2.1,
    by intro i; rw [writeMem_preserves_gprs]; exact h.2.2.2.1 i,
    ?_,
    writeMem_preserves_codeLoaded_aux h.2.2.2.2.2.1 mw _ _ hcode_disj,
    writeMem_preserves_frameMapped_aux h.2.2.2.2.2.2.1 mw _ _,
    ?_, ?_⟩
  · intro p hn
    rw [writeMem_mem_eq, hmem_next]
    exact applyMemWrite_eq_at a.mem (ρ.memAt s.memId) p
      (fun k hk => h.2.2.2.2.1 _ (hnot_loc k hk)) (h.2.2.2.2.1 p hn)
  · exact FrameWritesRel.cons_irMem (w := w) rfl
      (fun p hp => hframe_same p (localsSpan_sub_frameSpan_ok hOk hp))
      h.2.2.2.2.2.2.2.1
  · intro locals hfm
    have ⟨h1, h2⟩ := h.2.2.2.2.2.2.2.2 locals hfm
    have hm_fp : ∀ k : Nat, k < 8 →
        (A64.writeMem a mw (evalSymExpr ρ addr) (evalSymExpr ρ val)).mem (L.savedFpAddr + BitVec.ofNat 64 k) =
          a.mem (L.savedFpAddr + BitVec.ofNat 64 k) := fun k hk =>
      hframe_same _ (savedFp_in_frame hOk hfm hk)
    have hm_lr : ∀ k : Nat, k < 8 →
        (A64.writeMem a mw (evalSymExpr ρ addr) (evalSymExpr ρ val)).mem (L.savedLrAddr + BitVec.ofNat 64 k) =
          a.mem (L.savedLrAddr + BitVec.ofNat 64 k) := fun k hk =>
      hframe_same _ (savedLr_in_frame hOk hfm hk)
    exact ⟨(readU64_eq_of_bytes_eq L.savedFpAddr _ a hm_fp).trans h1,
           (readU64_eq_of_bytes_eq L.savedLrAddr _ a hm_lr).trans h2⟩

theorem readMem_irMem_eq_sym {L : Layout} {c : Code} {ρ : SymEnv} {a : A64.State} {mid : Nat}
    {irReads : List SymRead} {addr : SymExpr} {mw : A64.MemWidth} {signed : Bool} {wd : A64.Width}
    (hOk : L.Ok c)
    (hmir : ∀ p : BitVec 64, L.localsSpan.contains p 1 = false → a.mem p = ρ.memAt mid p)
    (hcov : ∃ ir ∈ irReads, mid = ir.memId ∧ evalSymExpr ρ addr = evalSymExpr ρ ir.addr ∧ mw = ir.mw)
    (hinit : ∀ r ∈ irReads, ∀ j : Nat, j < r.mw.bytes →
      ∃ b : BitVec 8, ρ.memAt r.memId (evalSymExpr ρ r.addr + BitVec.ofNat 64 j) = some b)
    (hdisj : ∀ r ∈ irReads, ∀ j : Nat, j < r.mw.bytes →
      L.frameSpan.contains (evalSymExpr ρ r.addr + BitVec.ofNat 64 j) 1 = false) :
    A64.checkMapped a (evalSymExpr ρ addr) mw.bytes = true ∧
    (if signed then A64.readMemSigned a mw wd (evalSymExpr ρ addr)
     else A64.readMem a mw (evalSymExpr ρ addr)) =
      some (evalSymExpr ρ (.load mid mw signed wd addr)) := by
  obtain ⟨ir, hir, rfl, haddr, rfl⟩ := hcov
  have hnot_loc : ∀ j : Nat, j < ir.mw.bytes →
      L.localsSpan.contains (evalSymExpr ρ addr + BitVec.ofNat 64 j) 1 = false := by
    intro j hj
    cases hl : L.localsSpan.contains (evalSymExpr ρ addr + BitVec.ofNat 64 j) 1
    · rfl
    · have hf := localsSpan_sub_frameSpan_ok hOk hl
      rw [haddr, hdisj ir hir j hj] at hf; cases hf
  have hbytes : ∀ j : Nat, j < ir.mw.bytes →
      a.mem (evalSymExpr ρ addr + BitVec.ofNat 64 j) =
        ρ.memAt ir.memId (evalSymExpr ρ addr + BitVec.ofNat 64 j) := fun j hj =>
    hmir _ (hnot_loc j hj)
  have hex : ∀ j : Nat, j < ir.mw.bytes →
      ∃ b : BitVec 8, a.mem (evalSymExpr ρ addr + BitVec.ofNat 64 j) = some b := by
    intro j hj
    obtain ⟨b, hb⟩ := hinit ir hir j hj
    refine ⟨b, ?_⟩
    rw [hbytes j hj, haddr]; exact hb
  refine ⟨checkMapped_of_mem_exists ir.mw.bytes hex, ?_⟩
  have hst_eq := readMem_eq_of_bytes_eq a { a with mem := ρ.memAt ir.memId } ir.mw
    (evalSymExpr ρ addr) signed wd hbytes
  rw [hst_eq]
  have hfn := readMemFromFn_eq_readMem { a with mem := ρ.memAt ir.memId } (ρ.memAt ir.memId) ir.mw
    signed wd (evalSymExpr ρ addr) (fun _ _ => rfl)
  rw [← hfn]
  have hsome : ∃ v, readMemFromFn (ρ.memAt ir.memId) ir.mw signed wd (evalSymExpr ρ addr) = some v := by
    rw [hfn, ← hst_eq]
    cases hm : ir.mw with
    | b =>
      obtain ⟨b0, hb0⟩ := hinit ir hir 0 (by rw [hm]; decide)
      have hb0' : a.mem (evalSymExpr ρ addr) = some b0 := by
        simpa [haddr] using (hbytes 0 (by rw [hm]; decide)).trans (by rw [← haddr] at hb0; exact hb0)
      cases signed <;> simp [A64.readMem, A64.readMemSigned, A64.State.readU8, hb0']
    | h =>
      obtain ⟨b0, hb0⟩ := hinit ir hir 0 (by rw [hm]; decide)
      obtain ⟨b1, hb1⟩ := hinit ir hir 1 (by rw [hm]; decide)
      have hb0' : a.mem (evalSymExpr ρ addr) = some b0 := by
        simpa [haddr] using (hbytes 0 (by rw [hm]; decide)).trans (by rw [← haddr] at hb0; exact hb0)
      have hb1' : a.mem (evalSymExpr ρ addr + 1#64) = some b1 := by
        simpa [haddr] using (hbytes 1 (by rw [hm]; decide)).trans (by rw [← haddr] at hb1; exact hb1)
      cases signed <;> simp [A64.readMem, A64.readMemSigned, A64.State.readU16, hb0', hb1']
    | w =>
      obtain ⟨b0, hb0⟩ := hinit ir hir 0 (by rw [hm]; decide)
      obtain ⟨b1, hb1⟩ := hinit ir hir 1 (by rw [hm]; decide)
      obtain ⟨b2, hb2⟩ := hinit ir hir 2 (by rw [hm]; decide)
      obtain ⟨b3, hb3⟩ := hinit ir hir 3 (by rw [hm]; decide)
      have hb0' : a.mem (evalSymExpr ρ addr) = some b0 := by simpa [haddr] using (hbytes 0 (by rw [hm]; decide)).trans (by rw [← haddr] at hb0; exact hb0)
      have hb1' : a.mem (evalSymExpr ρ addr + 1#64) = some b1 := by simpa [haddr] using (hbytes 1 (by rw [hm]; decide)).trans (by rw [← haddr] at hb1; exact hb1)
      have hb2' : a.mem (evalSymExpr ρ addr + 2#64) = some b2 := by simpa [haddr] using (hbytes 2 (by rw [hm]; decide)).trans (by rw [← haddr] at hb2; exact hb2)
      have hb3' : a.mem (evalSymExpr ρ addr + 3#64) = some b3 := by simpa [haddr] using (hbytes 3 (by rw [hm]; decide)).trans (by rw [← haddr] at hb3; exact hb3)
      cases signed <;> simp [A64.readMem, A64.readMemSigned, A64.State.readU32, hb0', hb1', hb2', hb3']
    | x =>
      obtain ⟨b0, hb0⟩ := hinit ir hir 0 (by rw [hm]; decide)
      obtain ⟨b1, hb1⟩ := hinit ir hir 1 (by rw [hm]; decide)
      obtain ⟨b2, hb2⟩ := hinit ir hir 2 (by rw [hm]; decide)
      obtain ⟨b3, hb3⟩ := hinit ir hir 3 (by rw [hm]; decide)
      obtain ⟨b4, hb4⟩ := hinit ir hir 4 (by rw [hm]; decide)
      obtain ⟨b5, hb5⟩ := hinit ir hir 5 (by rw [hm]; decide)
      obtain ⟨b6, hb6⟩ := hinit ir hir 6 (by rw [hm]; decide)
      obtain ⟨b7, hb7⟩ := hinit ir hir 7 (by rw [hm]; decide)
      have hb0' : a.mem (evalSymExpr ρ addr) = some b0 := by simpa [haddr] using (hbytes 0 (by rw [hm]; decide)).trans (by rw [← haddr] at hb0; exact hb0)
      have hb1' : a.mem (evalSymExpr ρ addr + 1#64) = some b1 := by simpa [haddr] using (hbytes 1 (by rw [hm]; decide)).trans (by rw [← haddr] at hb1; exact hb1)
      have hb2' : a.mem (evalSymExpr ρ addr + 2#64) = some b2 := by simpa [haddr] using (hbytes 2 (by rw [hm]; decide)).trans (by rw [← haddr] at hb2; exact hb2)
      have hb3' : a.mem (evalSymExpr ρ addr + 3#64) = some b3 := by simpa [haddr] using (hbytes 3 (by rw [hm]; decide)).trans (by rw [← haddr] at hb3; exact hb3)
      have hb4' : a.mem (evalSymExpr ρ addr + 4#64) = some b4 := by simpa [haddr] using (hbytes 4 (by rw [hm]; decide)).trans (by rw [← haddr] at hb4; exact hb4)
      have hb5' : a.mem (evalSymExpr ρ addr + 4#64 + 1#64) = some b5 := by
        rw [show evalSymExpr ρ addr + 4#64 + 1#64 = evalSymExpr ρ addr + 5#64 from by rw [BitVec.add_assoc]; rfl]
        simpa [haddr] using (hbytes 5 (by rw [hm]; decide)).trans (by rw [← haddr] at hb5; exact hb5)
      have hb6' : a.mem (evalSymExpr ρ addr + 4#64 + 2#64) = some b6 := by
        rw [show evalSymExpr ρ addr + 4#64 + 2#64 = evalSymExpr ρ addr + 6#64 from by rw [BitVec.add_assoc]; rfl]
        simpa [haddr] using (hbytes 6 (by rw [hm]; decide)).trans (by rw [← haddr] at hb6; exact hb6)
      have hb7' : a.mem (evalSymExpr ρ addr + 4#64 + 3#64) = some b7 := by
        rw [show evalSymExpr ρ addr + 4#64 + 3#64 = evalSymExpr ρ addr + 7#64 from by rw [BitVec.add_assoc]; rfl]
        simpa [haddr] using (hbytes 7 (by rw [hm]; decide)).trans (by rw [← haddr] at hb7; exact hb7)
      cases signed <;> simp [A64.readMem, A64.readMemSigned, A64.State.readU64, A64.State.readU32,
        hb0', hb1', hb2', hb3', hb4', hb5', hb6', hb7']
  obtain ⟨v, hv⟩ := hsome
  rw [hv]; simp only [evalSymExpr, hv, Option.getD_some]

theorem frame_bytes_mapped {L : Layout} {c : Code} {a : A64.State} {addr : BitVec 64} {n : Nat}
    (hOk : L.Ok c) (hFM : FrameMapped L a) (hcont : L.localsSpan.contains addr n = true) :
    A64.checkMapped a addr n = true := by
  apply checkMapped_of_mem_exists n
  intro j hj
  have hf := localsSpan_sub_frameSpan_ok hOk (locals_contains_byte_of_range hOk hcont hj)
  unfold Span.contains at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  have hidx : (addr + BitVec.ofNat 64 j).toNat - L.frameSpan.base.toNat < L.frameSpan.size := by omega
  obtain ⟨b, hb⟩ := hFM _ hidx
  refine ⟨b, ?_⟩
  have heq : L.frameSpan.base + BitVec.ofNat 64 ((addr + BitVec.ofNat 64 j).toNat - L.frameSpan.base.toNat) =
      addr + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    have hff := layoutOk_frame_fits hOk; unfold Span.fits64 at hff; simp only [decide_eq_true_eq] at hff
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [heq] at hb; exact hb

theorem symApplyWb_memId_eq (s : SymState) (wb : Option (A64.Reg × SymExpr)) :
    (symApplyWb s wb).memId = s.memId := by
  cases wb with | none => rfl | some q => unfold symApplyWb SymState.writeGprSp; dsimp only; split <;> rfl

theorem symApplyWb_writes_eq (s : SymState) (wb : Option (A64.Reg × SymExpr)) :
    (symApplyWb s wb).writes = s.writes := by
  cases wb with | none => rfl | some q => unfold symApplyWb SymState.writeGprSp; dsimp only; split <;> rfl

theorem symApplyWb_reads_eq (s : SymState) (wb : Option (A64.Reg × SymExpr)) :
    (symApplyWb s wb).reads = s.reads := by
  cases wb with | none => rfl | some q => unfold symApplyWb SymState.writeGprSp; dsimp only; split <;> rfl

theorem applyWb_mem_eq (a : A64.State) (wb : Option (A64.Reg × BitVec 64)) :
    (A64.applyWb a wb).mem = a.mem := by
  cases wb with | none => rfl | some q => unfold A64.applyWb A64.State.writeGprSp; dsimp only; split <;> rfl

end A64Leaf
