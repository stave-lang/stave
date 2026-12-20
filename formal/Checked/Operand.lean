import Checked.Facts

/-! # Operands: what `vo`, `pair` and `le_goal` promise about the values they read -/

namespace Checked

open W128

theorem evalArgs_cons {fn : Fn} {σ : Env} {a : Opnd} {as : List Opnd} {xs : List Val}
    (h : evalArgs fn σ (a :: as) = some xs) :
    ∃ x ys, xs = x :: ys ∧ evalO fn σ a = some x ∧ evalArgs fn σ as = some ys := by
  unfold evalArgs at h
  rw [List.mapM_cons] at h
  cases ha : evalO fn σ a with
  | none => rw [ha] at h; cases h
  | some x =>
    rw [ha] at h
    cases hs : List.mapM (evalO fn σ) as with
    | none => rw [hs] at h; cases h
    | some ys => rw [hs] at h; cases h; exact ⟨x, ys, rfl, rfl, hs⟩

theorem evalArgs_nil {fn : Fn} {σ : Env} {xs : List Val} (h : evalArgs fn σ [] = some xs) : xs = [] := by
  unfold evalArgs at h; simp at h; exact h

theorem evalArgs_one {fn : Fn} {σ : Env} {a : Opnd} {xs : List Val} (h : evalArgs fn σ [a] = some xs) :
    ∃ x, xs = [x] ∧ evalO fn σ a = some x := by
  obtain ⟨x, ys, rfl, h1, h2⟩ := evalArgs_cons h
  rw [evalArgs_nil h2]; exact ⟨x, rfl, h1⟩

theorem evalArgs_two {fn : Fn} {σ : Env} {a b : Opnd} {xs : List Val} (h : evalArgs fn σ [a, b] = some xs) :
    ∃ x y, xs = [x, y] ∧ evalO fn σ a = some x ∧ evalO fn σ b = some y := by
  obtain ⟨x, ys, rfl, h1, h2⟩ := evalArgs_cons h
  obtain ⟨y, rfl, h3⟩ := evalArgs_one h2
  exact ⟨x, y, rfl, h1, h3⟩

theorem leGoal_spec {a b : ValOff} {sub1 : W128} {g : Goal} (h : leGoal a b sub1 = .ok g) :
    g.a = a.n ∧ g.b = b.n ∧ g.w.toInt = b.k.toInt - a.k.toInt - sub1.toInt := by
  unfold leGoal at h
  obtain ⟨d, hd, h⟩ := E.bind_ok h
  obtain ⟨w2, hw, h⟩ := E.bind_ok h
  cases h
  have e1 := addSub_ok hd; have e2 := addSub_ok hw
  simp at e1 e2
  exact ⟨rfl, rfl, by rw [e2, e1]⟩

/-- The value an operand denotes, as a node plus a constant. -/
def Denotes (fn : Fn) (σ : Env) (o : Opnd) (p : ValOff) (lo hi : Int) : Prop :=
  ∀ x, evalO fn σ o = some x → ∃ z, x = .int z ∧ z = nodeInt σ p.n + p.k.toInt ∧ lo ≤ z ∧ z ≤ hi

theorem Denotes.mono {fn : Fn} {σ : Env} {o : Opnd} {p : ValOff} {lo hi lo' hi' : Int}
    (h : Denotes fn σ o p lo hi) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : Denotes fn σ o p lo' hi' := by
  intro x hx
  obtain ⟨z, h3, h4, h5, h6⟩ := h x hx
  exact ⟨z, h3, h4, by omega, by omega⟩

section
variable {cx : Cx} {σ : Env}

theorem denotes_val {id : Nat} (hT : Typed cx.prog σ) (ht : (cx.intTyOf id).1 = true) :
    Denotes cx.fn σ (.val id) ⟨nodeVal id, zero⟩ (loZ (cx.intTyOf id).2.1 (cx.intTyOf id).2.2)
      (hiZ (cx.intTyOf id).2.1 (cx.intTyOf id).2.2) := by
  intro x hx
  simp only [evalO] at hx
  obtain ⟨z, rfl, h1, h2⟩ := intTyOf_val hT ht hx
  exact ⟨z, rfl, by rw [nodeInt_val σ hx, zero_toInt]; simp, h1, h2⟩

theorem denotes_const {o : Opnd} {c : W128} (hk : cx.kst o = some c) :
    Denotes cx.fn σ o ⟨NZERO, c⟩ c.toInt c.toInt := by
  intro x hx
  rw [evalO_konst hk] at hx; cases hx
  exact ⟨c.toInt, rfl, by rw [nodeInt_NZERO]; simp, Int.le_refl _, Int.le_refl _⟩

theorem kst_bound {o : Opnd} {c : W128} (hk : cx.kst o = some c) : -(2 ^ 64 : Int) ≤ c.toInt ∧ c.toInt ≤ 2 ^ 64 := by
  obtain ⟨_, _, _, h1, h2⟩ := konst_spec hk; exact ⟨h1, h2⟩

theorem intTyOf_bounds {id : Nat} (ht : (cx.intTyOf id).1 = true) :
    -(2 ^ 63 : Int) ≤ loZ (cx.intTyOf id).2.1 (cx.intTyOf id).2.2 ∧ hiZ (cx.intTyOf id).2.1 (cx.intTyOf id).2.2 ≤ 2 ^ 64 - 1 ∧
    ((cx.intTyOf id).2.1 = false → loZ (cx.intTyOf id).2.1 (cx.intTyOf id).2.2 = 0) :=
  width_bounds _ (intTyOf_width id ht)

/-- `vo`: a typed int value or an in-range constant. -/
theorem vo_spec (hT : Typed cx.prog σ) {o : Opnd} {chkT sgn : Bool} {bits : Nat} {p : ValOff}
    (hb : chkT = true → bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) (h : cx.vo o chkT sgn bits = .ok p) :
    (-(2 ^ 64 : Int) ≤ p.k.toInt ∧ p.k.toInt ≤ 2 ^ 64) ∧
    (chkT = true → Denotes cx.fn σ o p (loZ sgn bits) (hiZ sgn bits)) ∧
    (chkT = false → Denotes cx.fn σ o p 0 (2 ^ 64)) ∧ Denotes cx.fn σ o p (-(2 ^ 64)) (2 ^ 64) := by
  cases o with
  | val id =>
    unfold Cx.vo at h
    simp only at h
    by_cases hc : ((cx.intTyOf id).1 && (if chkT then (cx.intTyOf id).2.1 == sgn && (cx.intTyOf id).2.2 == bits
        else !(cx.intTyOf id).2.1)) = true
    · rw [iteT hc] at h; cases h
      simp only [Bool.and_eq_true] at hc
      have ⟨l1, l2, l3⟩ := intTyOf_bounds hc.1
      have hd := denotes_val (cx := cx) (σ := σ) hT hc.1
      refine ⟨by rw [zero_toInt]; omega, ?_, ?_, hd.mono (by omega) (by omega)⟩
      · intro e; rw [e] at hc; simp at hc
        rw [← hc.2.1, ← hc.2.2]; exact hd
      · intro e; rw [e] at hc; simp at hc
        exact hd.mono (by rw [l3 hc.2]; exact Int.le_refl _) (by omega)
    · rw [iteF hc] at h; cases h
  | const k =>
    unfold Cx.vo at h
    simp only at h
    cases hk : cx.kst (.const k) with
    | none => rw [hk] at h; cases h
    | some c =>
      rw [hk] at h
      simp only at h
      by_cases hc : (if chkT then fits sgn bits c else !c.negBit) = true
      · rw [iteT hc] at h; cases h
        have ⟨l1, l2⟩ := kst_bound hk
        have hd := denotes_const (σ := σ) hk
        refine ⟨⟨l1, l2⟩, ?_, ?_, hd.mono l1 l2⟩
        · intro e; rw [e] at hc; simp at hc
          have := (fits_iff sgn bits (hb e) c).mp hc
          exact hd.mono this.1 this.2
        · intro e; rw [e] at hc; simp at hc
          have := (negBit_false_iff c).mp hc
          exact hd.mono this l2
      · rw [iteF hc] at h; cases h
  | func g => simp [Cx.vo, Cx.kst, konst] at h
  | str _ => simp [Cx.vo, Cx.kst, konst] at h
  | type => simp [Cx.vo, Cx.kst, konst] at h

theorem uOp_spec (hT : Typed cx.prog σ) {o : Opnd} {p : ValOff} (h : cx.uOp o = .ok p) :
    (-(2 ^ 64 : Int) ≤ p.k.toInt ∧ p.k.toInt ≤ 2 ^ 64) ∧ Denotes cx.fn σ o p 0 (2 ^ 64) := by
  have := vo_spec (σ := σ) hT (by simp) h
  exact ⟨this.1, this.2.2.1 rfl⟩

theorem tOp_spec (hT : Typed cx.prog σ) {o : Opnd} {sgn : Bool} {bits : Nat} {p : ValOff}
    (hb : bits = 8 ∨ bits = 16 ∨ bits = 32 ∨ bits = 64) (h : cx.tOp o sgn bits = .ok p) :
    (-(2 ^ 64 : Int) ≤ p.k.toInt ∧ p.k.toInt ≤ 2 ^ 64) ∧ Denotes cx.fn σ o p (loZ sgn bits) (hiZ sgn bits) ∧
    Denotes cx.fn σ o p (-(2 ^ 64)) (2 ^ 64) := by
  have := vo_spec (σ := σ) hT (fun _ => hb) h
  exact ⟨this.1, this.2.1 rfl, this.2.2.2⟩

theorem typedOp_uOp {o : Opnd} {top : W128} {p : ValOff} (h : cx.typedOp o top = .ok p) : cx.uOp o = .ok p := by
  unfold Cx.typedOp at h
  obtain ⟨v, hv, h⟩ := E.bind_ok h
  split at h
  · cases h
  · cases h; exact hv

/-! ## `pair` -/

theorem opndInfo_cases (o : Opnd) :
    (∃ id, o = .val id ∧ (cx.intTyOf id).1 = true ∧
        cx.opndInfo o = (2, (cx.intTyOf id).2.1, (cx.intTyOf id).2.2, zero)) ∨
    (∃ c, cx.kst o = some c ∧ cx.opndInfo o = (1, false, 0, c)) ∨ (∃ s b c, cx.opndInfo o = (0, s, b, c)) := by
  unfold Cx.opndInfo
  cases o with
  | val id =>
    simp only
    by_cases ht : (cx.intTyOf id).1 = true
    · rw [iteT ht]; exact .inl ⟨id, rfl, ht, rfl⟩
    · rw [iteF ht]; exact .inr (.inr ⟨_, _, _, rfl⟩)
  | _ =>
    simp only
    split
    · rename_i c hc; exact .inr (.inl ⟨c, hc, rfl⟩)
    · exact .inr (.inr ⟨_, _, _, rfl⟩)

/-- `pair`: both operands are ints of one type (a constant fits the other operand's type);
`unsigned` says both are non-negative. -/
theorem pair_spec (hT : Typed cx.prog σ) {x y : Opnd} {px py : ValOff} {ut : Bool}
    (h : cx.pair x y = .ok (px, py, ut)) :
    (-(2 ^ 64 : Int) ≤ px.k.toInt ∧ px.k.toInt ≤ 2 ^ 64) ∧ (-(2 ^ 64 : Int) ≤ py.k.toInt ∧ py.k.toInt ≤ 2 ^ 64) ∧
    Denotes cx.fn σ x px (-(2 ^ 64)) (2 ^ 64) ∧ Denotes cx.fn σ y py (-(2 ^ 64)) (2 ^ 64) ∧
    (ut = true → Denotes cx.fn σ x px 0 (2 ^ 64) ∧ Denotes cx.fn σ y py 0 (2 ^ 64)) := by
  unfold Cx.pair at h
  rcases opndInfo_cases (cx := cx) x with ⟨id1, rfl, ht1, hix⟩ | ⟨c1, hk1, hix⟩ | ⟨s1, b1, c1, hix⟩ <;>
  rcases opndInfo_cases (cx := cx) y with ⟨id2, rfl, ht2, hiy⟩ | ⟨c2, hk2, hiy⟩ | ⟨s2, b2, c2, hiy⟩ <;>
  rw [hix, hiy] at h <;> simp only [Cx.vidOf] at h
  -- both typed
  · by_cases hm : ((cx.intTyOf id1).2.1 != (cx.intTyOf id2).2.1 || (cx.intTyOf id1).2.2 != (cx.intTyOf id2).2.2) = true
    · rw [iteT hm] at h; cases h
    · rw [iteF hm] at h
      cases h
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hm
      have ⟨l1, u1, z1⟩ := intTyOf_bounds ht1
      have ⟨l2, u2, z2⟩ := intTyOf_bounds ht2
      have d1 := denotes_val (σ := σ) hT ht1
      have d2 := denotes_val (σ := σ) hT ht2
      refine ⟨by rw [zero_toInt]; omega, by rw [zero_toInt]; omega, d1.mono (by omega) (by omega),
        d2.mono (by omega) (by omega), ?_⟩
      intro hu; simp at hu
      refine ⟨d1.mono (by rw [z1 hu]; exact Int.le_refl _) (by omega), d2.mono ?_ (by omega)⟩
      rw [z2 (hm.1 ▸ hu)]; exact Int.le_refl _
  -- typed, constant
  · by_cases hf : (!fits (cx.intTyOf id1).2.1 (cx.intTyOf id1).2.2 c2) = true
    · rw [iteT hf] at h; cases h
    · rw [iteF hf] at h
      cases h
      simp at hf
      have hw := intTyOf_width id1 ht1
      have hr := (fits_iff _ _ hw c2).mp hf
      have ⟨l1, u1, z1⟩ := intTyOf_bounds ht1
      have d1 := denotes_val (σ := σ) hT ht1
      have d2 := denotes_const (σ := σ) hk2
      have kb := kst_bound hk2
      refine ⟨by rw [zero_toInt]; omega, kb, d1.mono (by omega) (by omega), d2.mono kb.1 kb.2, ?_⟩
      intro hu; simp at hu
      refine ⟨d1.mono (by rw [z1 hu]; exact Int.le_refl _) (by omega), d2.mono ?_ kb.2⟩
      have := hr.1; rw [z1 hu] at this; exact this
  · cases h
  -- constant, typed
  · by_cases hf : (!fits (cx.intTyOf id2).2.1 (cx.intTyOf id2).2.2 c1) = true
    · rw [iteT hf] at h; cases h
    · rw [iteF hf] at h
      cases h
      simp at hf
      have hw := intTyOf_width id2 ht2
      have hr := (fits_iff _ _ hw c1).mp hf
      have ⟨l2, u2, z2⟩ := intTyOf_bounds ht2
      have d2 := denotes_val (σ := σ) hT ht2
      have d1 := denotes_const (σ := σ) hk1
      have kb := kst_bound hk1
      refine ⟨kb, by rw [zero_toInt]; omega, d1.mono kb.1 kb.2, d2.mono (by omega) (by omega), ?_⟩
      intro hu; simp at hu
      refine ⟨d1.mono ?_ kb.2, d2.mono (by rw [z2 hu]; exact Int.le_refl _) (by omega)⟩
      have := hr.1; rw [z2 hu] at this; exact this
  -- two constants
  · cases h
    have k1 := kst_bound hk1; have k2 := kst_bound hk2
    exact ⟨k1, k2, (denotes_const hk1).mono k1.1 k1.2, (denotes_const hk2).mono k2.1 k2.2, by simp⟩
  all_goals cases h

end

end Checked
