import A64Run.ValI

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

theorem shlE_ev (ρ : Env) (w : Width) (e : E) (k : Nat) : (shlE e k).ev ρ w = e.ev ρ w <<< k := by
  unfold shlE
  split
  · rename_i h
    rw [h, BitVec.shiftLeft_zero]
  · rfl

theorem of64_shl (w : Width) (v : BitVec 64) (k : Nat) : of64 w (v <<< k) = of64 w v <<< k := by
  cases w
  · show (v <<< k).setWidth 32 = v.setWidth 32 <<< k
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
      show i < 64 by omega, show i - k < 32 by omega]
  · rfl

theorem zext_and {n : Nat} (v : BitVec n) (j : Nat) :
    v &&& BitVec.ofNat n (2 ^ j - 1) = (v.setWidth j).setWidth n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, BitVec.getLsbD_setWidth, hi,
    decide_true, Bool.true_and]
  exact Bool.and_comm _ _

theorem sext_shift {n : Nat} (v : BitVec n) (j : Nat) (hj : j ≤ n) (h0 : 0 < j) :
    (v <<< (n - j)).sshiftRight (n - j) = (v.setWidth j).signExtend n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : (v <<< (n - j)).msb = (v.setWidth j).msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    simp only [show n - 1 < n by omega, show j - 1 < j by omega, show ¬ n - 1 < n - j by omega, decide_true, decide_false,
      Bool.not_false, Bool.true_and]
    congr 1
    omega
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, hm]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, show ¬ n ≤ i by omega, decide_true, decide_false,
    Bool.not_false, Bool.true_and]
  by_cases h : i < j
  · simp only [h, show n - j + i < n by omega, show ¬ n - j + i < n - j by omega, decide_true, decide_false, Bool.not_false,
      Bool.true_and, ite_true]
    congr 1
    omega
  · simp only [h, show ¬ n - j + i < n by omega, ite_false]

theorem low_of (w : Width) (v : BitVec 64) (j : Nat) (hj : j ≤ 32) : (of64 w v).setWidth j = v.setWidth j := by
  cases w
  · show (v.setWidth 32).setWidth j = _
    rw [BitVec.setWidth_setWidth_of_le _ hj]
  · rfl

theorem of64_zext (w : Width) {j : Nat} (_ : j ≤ 32) (v : BitVec j) : of64 w (v.setWidth 64) = v.setWidth w.bits := by
  cases w
  · show (v.setWidth 64).setWidth 32 = v.setWidth 32
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]
  · rfl

theorem of64_sext (w : Width) {j : Nat} (_ : j ≤ 32) (v : BitVec j) : of64 w (v.signExtend 64) = v.signExtend w.bits := by
  cases w
  · show (v.signExtend 64).setWidth 32 = v.signExtend 32
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, show i < 64 by omega, decide_true, Bool.true_and]
  · rfl

theorem narrow_ok {ρ : Env} {w : Width} {e : E} {v : BitVec 64} (x : ExtendKind) (k : Nat)
    (h : (widen w e).ev ρ w = of64 w (zx .w (v.setWidth 32))) (hx : w = .x → isNarrow x = true) :
    of64 w ((priv_step% applyExtend) v x k) = (shlE (narrowE w (widen w e) x) k).ev ρ w := by
  rw [shlE_ev]
  priv_delta applyExtend
  dsimp only
  rw [of64_shl]
  congr 1
  have hb : 32 ≤ w.bits := by cases w <;> decide
  have hl (j : Nat) (hj : j ≤ 32) : ((widen w e).ev ρ w).setWidth j = v.setWidth j := by
    rw [h, low_of _ _ _ hj]
    show ((v.setWidth 32).setWidth 64).setWidth j = _
    rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_setWidth_of_le _ hj]
  have ones (j : Nat) (hj : j ≤ 32) : of64 w ((v.setWidth j).setWidth 64) =
      (widen w e).ev ρ w &&& BitVec.ofNat w.bits (2 ^ j - 1) := by
    rw [zext_and, hl j hj, of64_zext w hj]
  have sgn (j : Nat) (hj : j ≤ 32) (h0 : 0 < j) : of64 w ((v.setWidth j).signExtend 64) =
      ((widen w e).ev ρ w <<< (w.bits - j)).sshiftRight (w.bits - j) := by
    rw [sext_shift _ _ (by omega) h0, hl j hj, of64_sext w hj]
  cases x
  case uxtb => exact ones 8 (by decide)
  case uxth => exact ones 16 (by decide)
  case sxtb => exact sgn 8 (by decide) (by decide)
  case sxth => exact sgn 16 (by decide) (by decide)
  all_goals
    cases w with
    | x => cases hx rfl
    | w =>
      dsimp only [narrowE]
      rw [h]
      first
      | rfl
      | exact (of64_zx .w (v.setWidth 32)).symm
      | exact ((of64_sext .w (by decide) (v.setWidth 32)).trans (BitVec.signExtend_eq _)).trans (of64_zx .w (v.setWidth 32)).symm

theorem awc_low (a b : BitVec 64) (c : Bool) :
    (priv_step% addWithCarry) .w a b c = (priv_step% addWithCarry) .w a ((b.setWidth 32).setWidth 64) c := by
  priv_delta addWithCarry
  dsimp only
  rw [show ((b.setWidth 32).setWidth 64).setWidth 32 = b.setWidth 32 from of64_zx .w (b.setWidth 32)]

theorem addSub_mask (op : AddSubOp) (w : Width) (a b : BitVec 64) :
    evalAddSub op w a b = evalAddSub op w a (zx w (of64 w b)) := by
  cases w
  · have h1 : (priv_step% addWithCarry) .w a b false = (priv_step% addWithCarry) .w a (zx .w (of64 .w b)) false := awc_low a b false
    have h2 : (priv_step% addWithCarry) .w a (~~~b) true = (priv_step% addWithCarry) .w a (~~~(zx .w (of64 .w b))) true := by
      rw [awc_low, awc_low a (~~~(zx .w (of64 .w b)))]
      congr 2
      have h3 := of64_not .w b
      have h4 := of64_not .w (zx .w (of64 .w b))
      rw [of64_zx] at h4
      exact h3.trans h4.symm
    cases op <;> simp only [evalAddSub, h1, h2]
  · rfl

theorem widen_ev (ρ : Env) (w : Width) (e : E) : (widen w e).ev ρ w = of64 w (zx .w (e.ev ρ .w)) := by
  cases w
  · exact (of64_zx .w _).symm
  · exact mkLow_ev ρ e

theorem formI_ext {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    {op : AddSubOp} {w : Width} {rd rn rm : Reg} {x : ExtendKind} {k : BitVec 3} {v : VI}
    (h : formI st (.addSubExt op w rd rn rm x k) = some v) : ValOk ρ s (.addSubExt op w rd rn rm x k) v := by
  simp only [formI] at h
  split at h
  · cases h
  · rename_i hc
    simp only [not_or, not_and] at hc
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, e, he, rfl⟩ := h
    intro raw
    have he' : (widen w e).ev ρ w = of64 w (zx .w ((s.readGpr rm w).setWidth 32)) := by
      rw [widen_ev]
      congr 2
      have h1 := rdE_ok hr he
      have h2 := congrArg (of64 .w) h1
      rw [of64_zx, readGpr_eq, of64_zx] at h2
      rw [← h2]
      show (gpr s rm.toNat).setWidth 32 = (s.readGpr rm w).setWidth 32
      rw [readGpr_eq]
      cases w
      · exact (of64_zx .w _).symm
      · rfl
    have hx : w = .x → isNarrow x = true := fun hw => by
      have := hc.2.2 hw
      rwa [Bool.not_eq_false] at this
    obtain ⟨nz, h1, h2⟩ := addSub_ok (s := s) op w _ (zx w (of64 w ((priv_step% applyExtend) (s.readGpr rm w) x k.toNat))) a
      (shlE (narrowE w (widen w e) x) k.toNat) (rdE_ok hr ha) (congrArg (zx w) (narrow_ok x k.toNat he' hx)) rd
    refine ⟨nz, ?_, h2⟩
    refine Eq.trans ?_ (congrArg StepOut.next h1)
    rw [← addSub_mask]
    show StepOut.next (advance (match (evalAddSub op w (s.readGprSp rn w) _).2 with
      | some f => (if op.setsFlags = true then _ else _ : State).setNzcv f
      | none => (if op.setsFlags = true then _ else _ : State))) = _
    rw [readGprSp_eq s rn w hc.1]
    cases hf : op.setsFlags
    · rw [writeGprSp_eq _ _ _ _ (fun c => hc.2.1 c hf)]
      rfl
    · rfl

theorem shlE_x (ρ : Env) (e : E) (k : Nat) : ev64 ρ (shlE e k) = ev64 ρ e <<< k := by
  unfold shlE
  split
  · rename_i h
    subst h
    exact (BitVec.shiftLeft_zero _).symm
  · rfl

def ptrV (bt : BitVec 64) (ρ : Env) (p : Nat × Nat × E) : BitVec 64 :=
  bt + BitVec.ofNat 64 p.1 + ev64 ρ p.2.2 <<< p.2.1

theorem lit0_shl (ρ : Env) (s : Nat) : ev64 ρ (.lit 0) <<< s = 0#64 := by
  show (0#64) <<< s = 0#64
  exact BitVec.zero_shiftLeft _

theorem ptrE_ev (ρ : Env) (p : Nat × Nat × E) (bt : BitVec 64) : ptrV bt ρ p = bt + ev64 ρ (ptrE p) := by
  unfold ptrE ptrV
  rw [show ev64 ρ (E.trim (.bin .add (.lit p.1) (shlE p.2.2 p.2.1))) = BitVec.ofNat 64 p.1 + ev64 ρ (shlE p.2.2 p.2.1) from
    trim_ev ρ _ .x, shlE_x, BitVec.add_assoc]

theorem ptrRead {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase) {r : Reg}
    {p : Nat × Nat × E} (hp : ptrOf st r = some p) : r ≠ 31#5 ∧ s.readGpr r .x = ptrV bt ρ p := by
  unfold ptrOf at hp
  split at hp
  · cases hp
  · rename_i h31
    refine ⟨h31, ?_⟩
    rw [readGpr_eq]
    have hv := (hr r.toNat (toNat_lt h31)).1
    split at hp
    · rename_i k heq
      cases hp
      rw [heq] at hv
      show _ = bt + BitVec.ofNat 64 k + ev64 ρ (.lit 0) <<< 0
      rw [lit0_shl, BitVec.add_zero]
      exact hv
    · rename_i k p e heq
      cases hp
      rw [heq] at hv
      exact hv
    · cases hp

theorem formI_diff {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    {rd rn rm : Reg} {k : BitVec 6} {v : VI} (h : formI st (.addSubReg .sub .x rd rn rm .lsl k) = some v) :
    ValOk ρ s (.addSubReg .sub .x rd rn rm .lsl k) v := by
  simp only [formI] at h
  split at h
  · rename_i p q hp hq
    split at h
    · rename_i hk
      subst hk
      cases h
      refine valOk_keep (s.readGpr rn .x - s.readGpr rm .x) (fun raw => ?_) ?_
      · have h4 : (priv_step% applyShift) .x .lsl (s.readGpr rm .x) 0 = s.readGpr rm .x := BitVec.shiftLeft_zero _
        exact congrArg (fun x => StepOut.next (advance (s.writeGpr rd .x x)))
          ((congrArg (fun x => ((priv_step% addWithCarry) .x (s.readGpr rn .x) (~~~x) true).1) h4).trans
            (congrArg Prod.fst (awc_sub .x (s.readGpr rn .x) (s.readGpr rm .x))))
      · rw [(ptrRead hr hp).2, (ptrRead hr hq).2, ptrE_ev, ptrE_ev]
        show bt + ev64 ρ (ptrE p) - (bt + ev64 ρ (ptrE q)) = ev64 ρ (ptrE p) - ev64 ρ (ptrE q)
        rw [← BitVec.sub_sub, BitVec.add_comm bt, BitVec.add_sub_cancel]
    · cases h
  · cases h

theorem and_wide (x y : BitVec 64) (h : x = (x.setWidth 32).setWidth 64) : x &&& y = x &&& (y.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [h]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32 <;> simp [h32]

theorem and_cap (x y : BitVec 64) {b k : Nat} (h : x.toNat < 2 ^ b) (hk : b + k ≤ 32) :
    x &&& y >>> k = x &&& ((y.setWidth 32).setWidth 64) >>> k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  by_cases hb : i < b
  · rw [decide_eq_true (show k + i < 64 by omega), decide_eq_true (show k + i < 32 by omega), Bool.true_and, Bool.true_and]
  · rw [show x.getLsbD i = false from Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))),
      Bool.false_and, Bool.false_and]

theorem andLow_ok {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase) {rn rm : Reg} {e : E}
    (h : andLow (rdE st rn .x) (rdE st rn .w) (rdE st rm .x) (rdE st rm .w) = some e) :
    s.readGpr rn .x &&& s.readGpr rm .x = e.ev ρ .x := by
  have lo {r : Reg} {a : E} (ha : rdE st r .w = some a) : (s.readGpr r .x).setWidth 32 = a.ev ρ .w := by
    have h1 := congrArg (of64 .w) (rdE_ok hr ha)
    rw [readGpr_eq, of64_zx, of64_zx] at h1
    rw [readGpr_eq]
    exact h1
  have up {r : Reg} {a : E} (ha : rdE st r .x = some a) (hw : a.isW = true) :
      s.readGpr r .x = ((s.readGpr r .x).setWidth 32).setWidth 64 := by
    have h1 : s.readGpr r .x = a.ev ρ .x := rdE_ok hr ha
    have h2 : a.ev ρ .x = (a.ev ρ .w).setWidth 64 := isW_ev ρ a hw
    rw [h1, h2]
    exact (congrArg (BitVec.setWidth 64) (of64_zx .w (a.ev ρ .w))).symm
  unfold andLow at h
  split at h
  · rename_i a ha _
    split at h
    · rename_i hw
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨b, hb, rfl⟩ := h
      rw [and_wide _ _ (up ha hw), lo hb, show s.readGpr rn .x = a.ev ρ .x from rdE_ok hr ha]
      rfl
    · cases h
  · rename_i b _ hb
    split at h
    · rename_i hw
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨a, ha, rfl⟩ := h
      rw [BitVec.and_comm, and_wide _ _ (up hb hw), lo ha, show s.readGpr rm .x = b.ev ρ .x from rdE_ok hr hb]
      exact BitVec.and_comm _ _
    · cases h
  · cases h

theorem formI_and {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    {op : LogicOp} {rd rn rm : Reg} {sh : ShiftKind} {k : BitVec 6} {v : VI}
    (h : formI st (.logicReg op .x rd rn rm sh k) = some v) : ValOk ρ s (.logicReg op .x rd rn rm sh k) v := by
  simp only [formI] at h
  split at h
  · rename_i hc
    obtain ⟨hop, rfl⟩ := hc
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    intro raw
    have hs : (priv_step% applyShift) .x sh (s.readGpr rm .x) (0#6).toNat = s.readGpr rm .x := by
      exact (shift_eq .x sh (s.readGpr rm .x) 0).trans rfl
    have hv : logRaw op (of64 .x (s.readGpr rn .x)) (of64 .x ((priv_step% applyShift) .x sh (s.readGpr rm .x) (0#6).toNat)) = e.ev ρ .x := by
      rw [hs, ← andLow_ok hr he]
      rcases hop with rfl | rfl <;> rfl
    obtain ⟨nz, h1, h2⟩ := logic_ok (s := s) op .x _ _ _ hv rd
    exact ⟨nz, Eq.trans rfl (congrArg StepOut.next h1), h2⟩
  · split at h
    · rename_i hc
      obtain ⟨hop, rfl, hn31⟩ := hc
      split at h
      · rename_i b a c hb ha hc
        split at h
        · rename_i hbk
          cases h
          intro raw
          have h64 : k.toNat < 64 := k.isLt
          have hx : s.readGpr rn .x = a.ev ρ .x := rdE_ok hr ha
          have hlt : (s.readGpr rn .x).toNat < 2 ^ b := by
            rw [readGpr_eq]
            exact (hr rn.toNat (toNat_lt hn31)).2.2 b hb
          have hs : (priv_step% applyShift) .x .lsr (s.readGpr rm .x) k.toNat = s.readGpr rm .x >>> k.toNat := by
            refine (shift_eq .x .lsr (s.readGpr rm .x) k.toNat).trans ?_
            show (if k.toNat % Width.x.bits = 0 then s.readGpr rm .x else evShi .lsr (s.readGpr rm .x) (k.toNat % Width.x.bits)) = _
            rw [show k.toNat % Width.x.bits = k.toNat from Nat.mod_eq_of_lt h64]
            split
            · rename_i h0
              rw [h0, BitVec.ushiftRight_zero]
            · rfl
          have hlo : (s.readGpr rm .x).setWidth 32 = c.ev ρ .w := by
            have h1 := congrArg (of64 .w) (rdE_ok hr hc)
            rw [readGpr_eq, of64_zx, of64_zx] at h1
            rw [readGpr_eq]
            exact h1
          have hv : logRaw op (of64 .x (s.readGpr rn .x)) (of64 .x ((priv_step% applyShift) .x .lsr (s.readGpr rm .x) k.toNat)) =
              (E.bin .and a (.shi .lsr (.low c) k.toNat)).ev ρ .x := by
            have h1 : s.readGpr rn .x &&& s.readGpr rm .x >>> k.toNat = s.readGpr rn .x &&& ((s.readGpr rm .x).setWidth 32).setWidth 64 >>> k.toNat :=
              and_cap _ _ hlt hbk
            rw [hs]
            refine Eq.trans ?_ (h1.trans (by rw [hx, hlo]; rfl))
            rcases hop with rfl | rfl <;> rfl
          obtain ⟨nz, h1, h2⟩ := logic_ok (s := s) op .x _ _ _ hv rd
          exact ⟨nz, Eq.trans rfl (congrArg StepOut.next h1), h2⟩
        · cases h
      · cases h
    · cases h

theorem formI_sound {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    {i : Instr} {v : VI} (h : formI st i = some v) : ValOk ρ s i v := by
  cases i with
  | addSubExt op w rd rn rm x k => exact formI_ext hr h
  | addSubReg op w rd rn rm sh k =>
    cases op <;> cases w <;> cases sh <;> first | cases h | exact formI_diff hr h
  | logicReg op w rd rn rm sh k =>
    cases w
    · cases h
    · exact formI_and hr h
  | _ => cases h

theorem valF_sound {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    (hf : FlagsOk ρ st.fl s) {i : Instr} {v : VI} (h : valF st i = some v) : ValOk ρ s i v := by
  unfold valF at h
  split at h
  · cases h
    rename_i h
    exact valI_sound hr hf h
  · exact formI_sound hr h

end A64Run
