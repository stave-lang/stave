import IrWf.Typing
set_option autoImplicit false

namespace Ir.Wf

theorem IT.fits_iff {t : IT} {z : Int} : t.fits z = true ↔ t.lo ≤ z ∧ z ≤ t.hi := by simp [IT.fits]

theorem IT.half {t : IT} (h : 0 < t.bits) : ∃ p : Nat, 0 < p ∧ 2 ^ (t.bits - 1) = p ∧ 2 ^ t.bits = 2 * p := by
  refine ⟨2 ^ (t.bits - 1), Nat.two_pow_pos _, rfl, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, t.bits = n + 1 := ⟨t.bits - 1, by omega⟩
  rw [hn, Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm]

theorem IT.span {t : IT} (h : 0 < t.bits) : ∃ p : Nat, 0 < p ∧ (2 : Int) ^ (t.bits - 1) = p ∧ (2 : Int) ^ t.bits = 2 * p ∧
    2 ^ (t.bits - 1) = p ∧ 2 ^ t.bits = 2 * p := by
  obtain ⟨p, h1, h2, h3⟩ := IT.half h
  exact ⟨p, h1, by exact_mod_cast h2, by exact_mod_cast h3, h2, h3⟩

theorem IT.around {t : IT} (h : 0 < t.bits) : t.lo ≤ 0 ∧ 0 ≤ t.hi := by
  obtain ⟨p, h1, h2, h3, _, _⟩ := IT.span h
  unfold IT.lo IT.hi
  rw [h2, h3]
  split <;> omega

theorem IT.fits_zero {t : IT} (h : 0 < t.bits) : t.fits 0 = true := IT.fits_iff.mpr (IT.around h)

theorem IT.fits_wrap {t : IT} (h : 0 < t.bits) (z : Int) : t.fits (t.wrap z) = true := by
  obtain ⟨p, h1, h2, h3, h4, h5⟩ := IT.span h
  rw [IT.fits_iff]
  unfold IT.wrap IT.lo IT.hi IT.rep
  rw [h2, h3, h4, h5]
  have a : 0 ≤ z % ((2 * p : Nat) : Int) := Int.emod_nonneg _ (by omega)
  have b : z % ((2 * p : Nat) : Int) < (2 * p : Nat) := Int.emod_lt_of_pos _ (by omega)
  generalize z % ((2 * p : Nat) : Int) = y at a b
  cases t.signed
  · simp only [Bool.false_eq_true, false_and, ite_false]; omega
  · simp only [true_and, ite_true]; split <;> omega

theorem IT.fits_clamp {t : IT} (h : 0 < t.bits) (z : Int) : t.fits (t.clamp z) = true := by
  have := IT.around h
  rw [IT.fits_iff]
  unfold IT.clamp
  omega

theorem IT.fits_toward {t : IT} {a z : Int} (ha : t.fits a = true) (h : 0 < t.bits) (hz : (0 ≤ z ∧ z ≤ a) ∨ (a ≤ z ∧ z ≤ 0)) :
    t.fits z = true := by
  have := IT.around h
  rw [IT.fits_iff] at ha ⊢
  omega

theorem tmod_toward (a b : Int) : (0 ≤ a.tmod b ∧ a.tmod b ≤ a) ∨ (a ≤ a.tmod b ∧ a.tmod b ≤ 0) := by
  have h : (a.tmod b).natAbs ≤ a.natAbs := by rw [Int.natAbs_tmod]; exact Nat.mod_le _ _
  rcases Int.le_total 0 a with k | k
  · have := Int.tmod_nonneg b k
    omega
  · have := Int.tmod_nonneg b (show 0 ≤ -a by omega)
    rw [Int.neg_tmod] at this
    omega

theorem shr_toward (a : Int) (k : Nat) : (0 ≤ a / 2 ^ k ∧ a / 2 ^ k ≤ a) ∨ (a ≤ a / 2 ^ k ∧ a / 2 ^ k ≤ 0) := by
  have hp : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  rcases Int.le_total 0 a with h | h
  · exact .inl ⟨Int.ediv_nonneg h (by omega), Int.ediv_le_self _ h⟩
  · refine .inr ⟨?_, ?_⟩
    · rw [Int.le_ediv_iff_mul_le hp]
      have := Int.mul_le_mul_of_nonpos_left h (show (1 : Int) ≤ 2 ^ k by omega)
      omega
    · have : a / 2 ^ k ≤ 0 / 2 ^ k := Int.ediv_le_ediv hp h
      simpa using this

theorem Arith.run_fits {t : IT} (h : 0 < t.bits) {o : Arith} {a b z : Int} (ha : t.fits a = true)
    (hr : o.run t a b = .ok z) : t.fits z = true := by
  have keep : ∀ {x}, t.keep x = .ok z → t.fits z = true := by
    intro x hx
    unfold IT.keep at hx
    split at hx
    · rename_i hf; cases hx; exact hf
    · cases hx
  cases o <;> simp only [Arith.run] at hr
  case rem =>
    split at hr
    · cases hr
    · split at hr
      · cases hr; exact IT.fits_toward ha h (tmod_toward a b)
      · cases hr
  case div =>
    split at hr
    · cases hr
    · exact keep hr
  case shl =>
    split at hr
    · cases hr; exact IT.fits_wrap h _
    · cases hr
  case shr =>
    split at hr
    · cases hr; exact IT.fits_toward ha h (shr_toward a _)
    · cases hr
  all_goals exact keep hr

theorem Key.it_pos (k : Key) : 0 < k.it.bits := by
  cases k with
  | int s w => cases w <;> exact Nat.succ_pos _
  | _ => exact Nat.succ_pos _

theorem Key.few {k : Key} (h : k.isInt = true) {n : Nat} (hn : n ≤ k.it.bits) : k.it.fits n = true := by
  rw [IT.fits_iff]
  cases k with
  | int s w => cases s <;> cases w <;> simp only [Key.it, IntW.bits, IT.lo, IT.hi] at hn ⊢ <;> simp <;> omega
  | bool => simp only [Key.it, IT.lo, IT.hi] at hn ⊢; simp; omega
  | char => simp only [Key.it, IT.lo, IT.hi] at hn ⊢; simp; omega
  | _ => cases h

theorem bitsOf_length (n x : Nat) : (bitsOf n x).length = n := by simp [bitsOf]

theorem Total.int_fits {k : Key} (h : k.isInt = true) {o : Total} {a b : Int} (ha : k.it.fits a = true)
    (ho : o ∉ [Total.lt, .le, .gt, .ge]) : k.it.fits (o.int k.it a b) = true := by
  have hp := Key.it_pos k
  cases o <;> simp only [Total.int] <;> try exact IT.fits_wrap hp _
  all_goals try exact IT.fits_clamp hp _
  all_goals try exact IT.fits_zero hp
  case shrWrap => exact IT.fits_toward ha hp (shr_toward a _)
  case popcount => exact Key.few h (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (bitsOf_length _ _)))
  case clz =>
    exact Key.few h (Nat.le_trans (List.takeWhile_prefix _).length_le (by rw [List.length_reverse]; exact Nat.le_of_eq (bitsOf_length _ _)))
  case ctz => exact Key.few h (Nat.le_trans (List.takeWhile_prefix _).length_le (Nat.le_of_eq (bitsOf_length _ _)))
  all_goals exact absurd (by simp) ho

end Ir.Wf
