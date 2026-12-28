import IrWf.Loaded
set_option autoImplicit false

namespace Ir.Wf

variable {T : Types} {r : Array Nat}

theorem val_ok {t : Ty} {z : Int} (h : num T t = true) (hz : (T.key t).it.fits z = true) : T.ok t ((T.key t).val z) := by
  unfold num at h
  unfold Types.ok Types.depth Types.has
  cases hk : T.key t <;> simp only [hk] at h hz ⊢ <;> try cases h
  case int s w => exact hz
  case bool => rfl
  case char =>
    rw [IT.fits_iff] at hz
    simp only [Key.it, IT.lo, IT.hi] at hz
    simp only [Key.val, Bool.and_eq_true, decide_eq_true_eq]
    simp at hz
    omega

theorem bool_ok {t : Ty} (h : T.key t = .bool) (b : Bool) : T.ok t (.bool b) := by
  unfold Types.ok Types.depth Types.has
  rw [h]

theorem int_fits {t : Ty} {v : Val} (h : num T t = true) (hv : T.ok t v) : (T.key t).it.fits v.toInt = true := by
  unfold num at h
  unfold Types.ok Types.depth Types.has at hv
  cases hk : T.key t <;> simp only [hk] at h hv ⊢ <;> try cases h
  case int s w => cases v <;> simp only at hv <;> first | exact hv | cases hv
  case bool => cases v <;> simp only at hv <;> first | (rename_i b; cases b <;> rfl) | cases hv
  case char =>
    cases v <;> simp only at hv <;> try cases hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    rw [IT.fits_iff]
    simp [Key.it, IT.lo, IT.hi, Val.toInt]
    omega

theorem addr_ok {t : Ty} (h : thin T t = true) (a : Word) : T.ok t (.addr a) := by
  unfold thin at h
  unfold Types.ok Types.depth Types.has
  cases hk : T.key t <;> simp only [hk] at h ⊢ <;> first | exact h | cases h

theorem fat_ok {t : Ty} (h : fat T t = true) (a n : Word) : T.ok t (.fat a n) := by
  unfold fat at h
  unfold Types.ok Types.depth Types.has
  cases hk : T.key t <;> simp only [hk] at h ⊢ <;> first | exact h | cases h

theorem code_ok {t : Ty} (h : code T t = true) (a n : Word) : T.ok t (.code a n) := by
  unfold code at h
  unfold Types.ok Types.depth Types.has
  cases hk : T.key t <;> simp only [hk] at h ⊢ <;> cases h

theorem ok_fat {t : Ty} {v : Val} (h : fat T t = true) (hv : T.ok t v) : ∃ a n, v = .fat a n := by
  unfold fat at h
  unfold Types.ok Types.depth Types.has at hv
  cases hk : T.key t <;> simp only [hk] at h hv <;> try cases h
  all_goals cases v <;> simp only at hv <;> first | exact ⟨_, _, rfl⟩ | cases hv | (rw [h] at hv; cases hv)

theorem ok_code {t : Ty} {v : Val} (h : code T t = true) (hv : T.ok t v) : ∃ a n, v = .code a n := by
  unfold code at h
  unfold Types.ok Types.depth Types.has at hv
  cases hk : T.key t <;> simp only [hk] at h hv <;> try cases h
  cases v <;> simp only at hv <;> first | exact ⟨_, _, rfl⟩ | cases hv

theorem word_num {t : Ty} (h : word T t = true) : ∃ w, T.key t = .int false w ∧ w.bits = 64 := by
  unfold word at h
  split at h
  · rename_i w hk; exact ⟨w, hk, eq_of_beq h⟩
  · cases h

theorem word_ok {t : Ty} (h : word T t = true) (z : Int) : T.ok t (.int ((IT.mk false 64).wrap z)) := by
  obtain ⟨w, hk, hb⟩ := word_num h
  unfold Types.ok Types.depth Types.has
  rw [hk]
  show (IT.mk false w.bits).fits _ = true
  rw [hb]
  exact IT.fits_wrap (by decide) z

theorem word_nat {t : Ty} (h : word T t = true) (a : Word) : T.ok t (.int a.toNat) := by
  obtain ⟨w, hk, hb⟩ := word_num h
  unfold Types.ok Types.depth Types.has
  rw [hk]
  show (IT.mk false w.bits).fits _ = true
  rw [hb, IT.fits_iff]
  have := a.isLt
  simp [IT.lo, IT.hi]
  omega

theorem word_or_thin {t : Ty} (h : (word T t || thin T t) = true) (a : Word) : T.ok t ((T.key t).val a.toNat) := by
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · obtain ⟨w, hk, _⟩ := word_num h
    have := word_nat h a
    rw [hk]
    exact this
  · have := addr_ok h (BitVec.ofInt 64 a.toNat)
    unfold thin at h
    cases hk : T.key t <;> simp only [hk] at h <;> first | exact this | cases h

theorem half_ok {t : Ty} (h : T.key t = .int false .w32) (a : BitVec 32) : T.ok t ((T.key t).val a.toNat) := by
  unfold Types.ok Types.depth Types.has
  rw [h]
  show (IT.mk false 32).fits _ = true
  rw [IT.fits_iff]
  have := a.isLt
  simp [IT.lo, IT.hi]
  omega

theorem holds_ok {t : Ty} {z : Int} (h : T.holds t z = true) : num T t = true ∧ (T.key t).it.fits z = true := by
  unfold Types.holds at h
  unfold num
  cases hk : T.key t <;> simp only [hk] at h ⊢
  case char =>
    refine ⟨rfl, ?_⟩
    rw [IT.fits_iff]
    simp only [isChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [Key.it, IT.lo, IT.hi]
    omega
  all_goals exact Bool.and_eq_true _ _ ▸ h

theorem holds_int {t : Ty} {z : Int} (h : T.holds t z = true) : ((T.key t).val z).toInt = z := by
  obtain ⟨h1, h2⟩ := holds_ok h
  unfold num at h1
  cases hk : T.key t <;> simp only [hk] at h1 h2 ⊢ <;> try cases h1
  · rfl
  · rw [IT.fits_iff] at h2
    simp [Key.it, IT.lo, IT.hi] at h2
    have : z = 0 ∨ z = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  · rfl

theorem option_ok (S : Sane T r) {t : Ty} (hs : solid r t = true) (h : optional T t = true) (z : Option Int)
    (hz : ∀ x, z = some x → (T.payload t).fits x = true) : T.ok t (T.option t z) := by
  unfold optional at h
  cases hk : T.key t <;> simp only [hk] at h <;> try cases h
  cases hsh : T.shape t <;> simp only [hsh] at h
  · cases h
  rename_i vs
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hr : sums T t = true := by simp [sums, hk, hsh]
  have hv : variants T t = vs := by simp [variants, hsh]
  have hc := count_lt S hs hr
  rw [hv] at hc
  rw [ok_sum S hs hr, hv]
  unfold Types.option
  simp only [hsh]
  cases z with
  | none =>
    refine ⟨_, _, rfl, ?_⟩
    have : (vs.findIdx? (·.isEmpty)).isSome := by rw [List.findIdx?_isSome]; exact h2
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp this
    rw [hi]
    obtain ⟨hl, he, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    have : vs[i] = [] := List.isEmpty_iff.mp he
    simp only [Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, this]
    exact ⟨by omega, rfl, by simp⟩
  | some z =>
    have : (vs.findIdx? (·.length == 1)).isSome := by rw [List.findIdx?_isSome]; exact h1
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp this
    simp only [hi]
    refine ⟨_, _, rfl, ?_⟩
    obtain ⟨hl, he, hb⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp (eq_of_beq he)
    have hp : T.part t = T.key u := by
      unfold Types.part
      simp only [hsh]
      have : vs.find? (·.length == 1) = some vs[i] :=
        List.find?_eq_some_iff_getElem.mpr ⟨he, i, hl, rfl, fun j hj => by simpa using hb j hj⟩
      rw [this]
      simp [hu]
    have : vs.getD i [] = [u] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, ← hu]; rfl
    rw [this]
    refine ⟨by omega, rfl, fun j a b ha hb => ?_⟩
    cases j with
    | zero =>
      cases ha; cases hb
      have := hz z rfl
      unfold Types.payload at this
      rw [hp] at this h3
      exact val_ok h3 this
    | succ j => cases ha

end Ir.Wf
